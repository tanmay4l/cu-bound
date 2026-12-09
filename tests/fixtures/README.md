# Fixtures

`falcon_verifier_lean.so` and `falcon_guard_lean.so` are the build outputs of falcon-lean (private repository) at
commit `e436dd0` (sha256 below), the same code deployed on Devnet as the verifier
`6Sq8H75LVtFwJRx7Ahf8JX8rAf9kwpp6Uo3ZNGvK5Gbq` and the guard `4mFX3xLwiEb8jCj7ZSfm3KoVukB9L2wxrSwrdDa5WxJs`.
`scripts/check.sh` expects fixed bounds for them, so they are kept here rather than rebuilt.

```
e3d7704402b06cfadc756f4657ac08917397028fdf63540fef235851fd5a6325  falcon_verifier_lean.so
0035cec6138ae78a38d354eba4f728c816a4d94a8e52f1f2cf5431dca03898e6  falcon_guard_lean.so
```

The counter ELF is fetched by `scripts/counter.sh` from Toly's lean-svm, whose proofs give its compute.
