# Pure-Kernel Lean 4 Proofs of `R_5(6, 6) >= 87` and `R_4(6, 6) >= 685`

Companion Lean 4 formalization for [doi:10.5281/zenodo.24918814](https://doi.org/10.5281/zenodo.24918814) (Matt Van Horn, December 6, 2026).

- `HypergraphRamsey.R5_6_6_ge_87`: Proves `R_5(6, 6) >= 87` via an explicit `AGL(1, 83) + 3` coloring on `Fin 86` (new lower bound improving Whetstone Math's Dec 4 2026 bound of 86 and Lysenstoen's Nov 18 2026 bound of 84).
- `HypergraphRamsey.R4_6_6_ge_685`: Proves `R_4(6, 6) >= 685` via an explicit `PGL(2, 683)` coloring on `Fin 684` (matching Katsutoshi Hashimoto's Nov 23 2026 `PSL(2, 683)` bound with strictly stronger full `PGL` symmetry).

Zero external dependencies (no Mathlib), zero `sorry` in `Solution`, zero `native_decide` / `Lean.ofReduceBool`. Only standard axioms `[propext, Quot.sound, Classical.choice]`.

## Build and Verify

```bash
lake build
lake env leanchecker Solution
```
