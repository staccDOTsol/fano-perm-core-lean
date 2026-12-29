> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# fano-perm-core-lean

Standalone, zero-import Lean `v4.37.1` formalization of the cyclic difference-set family `I + P_n + P_n^3` (with `n = 7` the Fano plane `PG(2,2)`), its all-`n >= 7` `C_4`-freeness, kernel-verified exact permanents (`24`, `33`, `45`), Araujo-Balogh-Wang vs Bregman comparison, and direct-sum sharpness from:

- M. Fazeel Anwar, *"Perfect matchings in quadrilateral-free graphs and graphs with cyclic structure"*, `arXiv:2612.45270v1` (December 28, 2026).

Author: Jarett Dunn (`@staccoverflow`). License: MIT.

## Scope

This file formalizes the cyclic family, exact permanents, and comparison inequalities with zero external dependencies (`0` imports, `0` `set_option`, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`):

- `cycMat n` (`I + P_n + P_n^3`): offset distinctness for `n >= 4` (`offsets_distinct`), entry characterization (`cycMat_eq_true_iff`), and **unconditional all-`n >= 7` `C_4`-freeness** (`cycMat_no_2x2_all_ge_7`).
- Exact 3-regularity of the Fano plane (`fano_3_regular`, `21` ones total).
- Zero-axiom kernel-reduced exact permanents via structurally recursive backtracking (`permGo` / `permCyc`): `fano_perm_eq_24` (`n = 7`, `per = 24`), `mobius_kantor_perm_eq_33` (`n = 8`, `per = 33`), `cyc9_perm_eq_45` (`n = 9`, `per = 45`).
- Exact bound comparisons: `abw_strictly_beats_bregman` (`24^3 < 6^7`), `cyc_7_8_9_vs_abw` (`24^7 = 24^7`, `33^7 < 24^8`, `45^7 < 24^9`), and direct-sum sharpness (`fano_direct_sum_equality`, `fano_direct_sum_ones`).

It does not formalize the general proof of the Araujo-Balogh-Wang upper bound `per(A) <= 24^(n/7)` for arbitrary `2x2`-free binary matrices.

## Theorems and Axioms

Verified with `lean -DautoImplicit=false FanoPermCore.lean` on Lean `v4.37.1` (`0` errors, `0` warnings).

| Theorem (`FanoPermCore.*`) | Axioms |
| --- | --- |
| `fano_3_regular` | none (`0` axioms) |
| `fano_perm_eq_24` | none (`0` axioms) |
| `mobius_kantor_perm_eq_33` | none (`0` axioms) |
| `cyc9_perm_eq_45` | none (`0` axioms) |
| `abw_strictly_beats_bregman` | none (`0` axioms) |
| `cyc_7_8_9_vs_abw` | none (`0` axioms) |
| `fano_direct_sum_equality` | `[propext]` |
| `offsets_distinct` | `[propext, Classical.choice, Quot.sound]` |
| `cycMat_eq_true_iff` | `[propext, Classical.choice, Quot.sound]` |
| `cycMat_no_2x2_all_ge_7` | `[propext, Classical.choice, Quot.sound]` |
| `fano_direct_sum_ones` | `[propext, Classical.choice, Quot.sound]` |

## Reproduce

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false FanoPermCore.lean
sha256sum -c SHA256SUMS.txt
```
