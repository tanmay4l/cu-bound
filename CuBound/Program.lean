import Svm.Spec.Loader.Elf
import Svm.Spec.Sbpf.Decode
import Svm.Spec.Sbpf.Vm
import Svm.Spec.Sbpf.Murmur3

/-!
# Loading a program

The ELF loader and the instruction decoder are the model's (`Svm.Elf.load`, `Svm.decode`), so the analysis sees
exactly the instructions the VM executes, at the same program counters.
-/

namespace CuBound

open Svm

/-- Every syscall name the model's registry can register (`Svm.registeredSyscalls` with every feature on), used to
    name the keys of `call` instructions. -/
def syscallNames : List String :=
  ["abort", "sol_panic_", "sol_alloc_free_", "sol_log_", "sol_log_64_", "sol_log_compute_units_", "sol_log_pubkey",
   "sol_create_program_address", "sol_try_find_program_address", "sol_sha256", "sol_keccak256",
   "sol_secp256k1_recover", "sol_sha512", "sol_get_clock_sysvar", "sol_get_epoch_schedule_sysvar",
   "sol_get_rent_sysvar", "sol_get_last_restart_slot", "sol_get_sysvar", "sol_get_epoch_stake", "sol_memcpy_",
   "sol_memmove_", "sol_memcmp_", "sol_memset_", "sol_invoke_signed_c", "sol_invoke_signed_rust",
   "sol_set_return_data", "sol_get_return_data", "sol_log_data", "sol_get_processed_sibling_instruction",
   "sol_get_stack_height", "sol_get_epoch_rewards_sysvar", "sol_curve_validate_point", "sol_curve_group_op",
   "sol_curve_multiscalar_mul", "sol_curve_decompress", "sol_curve_pairing_map", "sol_alt_bn128_group_op",
   "sol_alt_bn128_compression", "sol_big_mod_exp", "sol_poseidon"]

/-- The syscall a `call` key names, if any. -/
def syscallName? (key : UInt32) : Option String :=
  syscallNames.find? (symbolKey · == key)

/-- A loaded program: its version, its text as instruction words, and its entry point. -/
structure Code where
  version : SbpfVersion
  text : Array UInt64
  entry : Nat
  /-- The most accounts the input holds: the runtime's limit (`maxInstrAccounts`, 255) unless told less. -/
  maxAccounts : Nat := 255
  /-- The read-only region the VM maps (`Executor`: `image.extract 0 rodataSz`), never written. -/
  rodata : ByteArray := .empty
  /-- Subtracted from a `callx` address before dividing by 8 (`Elf.Loaded.toProgram`). -/
  textOff : Nat := 0

/-- Load an ELF with the model's loader. -/
def Code.load (bytes : ByteArray) : Except String Code := do
  let cfg : Elf.Config :=
    { rejectBroken := false, minVersion := 0, maxVersion := 4, isSyscall := fun k => (syscallName? k).isSome }
  match Elf.load cfg bytes with
  | .error e => throw s!"the loader rejects this ELF (error code {e.code})"
  | .ok l =>
    return { version := l.version, text := l.textWords, entry := l.entryPc,
             rodata := l.image.extract 0 l.rodataSz,
             textOff := if l.version.lowerRodataVaddr then 0 else l.textOff }

/-- `sz` bytes (little-endian) of the read-only region at virtual address `addr`, as `Memory.translate` maps it:
    region 0 from sBPF v3, region 1 before. `none` outside it. -/
def Code.readRo (c : Code) (addr : UInt64) (sz : Nat) : Option UInt64 :=
  let region := (addr >>> 32).toNat
  let off := (addr &&& 0xffffffff).toNat
  if region != (if c.version.lowerRodataVaddr then 0 else 1) || off + sz > c.rodata.size then none
  else some ((List.range sz).foldr (fun i acc => (acc <<< 8) ||| (c.rodata.get! (off + i)).toUInt64) 0)

/-- Where a `callx` to `vaddr` goes (`Vm.lean`: region 1, `((vaddr &&& 0xffffffff) - textOff) / 8`), if in the text. -/
def Code.callxTarget (c : Code) (vaddr : UInt64) : Option Nat :=
  let target := ((vaddr &&& 0xffffffff) - UInt64.ofNat c.textOff).toNat / 8
  if (vaddr >>> 32).toNat != 1 || target ≥ c.text.size then none else some target

/-- The instruction at `pc`, decoded as the VM decodes it. -/
def Code.instr? (c : Code) (pc : Nat) : Option Instr := do
  let w ← c.text[pc]?
  decode c.version (RawInstr.ofWord w)

end CuBound
