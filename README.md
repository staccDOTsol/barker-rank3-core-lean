> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# barker-rank3-core-lean

Standalone, zero-import Lean `4.37.1` formalization of the exact algebraic rank-3 witness positivity, marginal-refinement splitting, exponential-convexity contradiction (`1 <= 27/32`), sharp integer threshold (`t = 5`), and qubit RK-modulus curvature inequality from **arXiv:2612.45218v1** (Umekawa, Ono, and Wen, *"Every pair of non-classical systems is entangleable: Barker's conjecture in infinite dimensions"*, December 28, 2026).

- **Author / Maintainer:** Jarett Dunn (`@staccoverflow`)
- **License:** MIT
- **Dependencies:** None (zero Mathlib, zero `Std`, zero `import` statements, zero `set_option`)
- **Lean Version:** `leanprover/lean4:v4.37.1` (`-DautoImplicit=false`)
- **Hygiene:** zero `sorry`, zero `native_decide`, zero custom axioms; `barker_final_constant_27_32` uses **zero axioms** and remaining `7/8` use only `[propext, Classical.choice, Quot.sound]`.

## Honest Scope

This file formalizes the exact **elementary algebraic and inequality core over `Int`** from arXiv:2612.45218v1:

- Section 1 (`omega_nonneg_of_quad_bounds`): cleared-denominator positivity of the rank-3 witness `omega_n = rhoA * rhoB + sigmaA * sigmaB + (1/2) * deltaA * deltaB` from `deltaA^2 <= 4 * rhoA * sigmaA` and `deltaB^2 <= 4 * rhoB * sigmaB`, proved purely by squaring (zero `sqrt`).
- Section 2 (`split_delta_identity`, `split_delta_domination`): exact marginal-refinement identity `2 * (d1 + d2) = (dB1 - dB2) * dA` and domination bounds `-(wb2 + rB * rA) <= d1 <= wb2 + rB * rA`, `-(wb1 + sB * sA) <= d2 <= wb1 + sB * sA`.
- Section 3 (`barker_convexity_step`, `barker_final_constant_27_32`, `barker_sharp_integer_threshold`):
  - Exact triangle + convexity step at `(-2*log t, -log t, +log t)`.
  - Exact identity `2/3 + (2/3)/64 + (1/3)/8 + 1/8 = 81/96 = 27/32 < 1` for the paper's `t = 8`.
  - Sharp integer threshold: `t = 4` gives `25/24 > 1` (fails), `t = 5` gives `24/25 < 1` (succeeds), and `2*t^2 + 4*t + 2 < 3*t^2` holds for all `t >= 5`.
- Section 4 (`qubit_rk_curvature`): cleared-denominator form of `Delta_{sigma_x, I_2, sigma_z}(t) = 1 - sqrt(1 - t^2) >= t^2/2` (`Example ex:qubit-RK`).

It does **not** formalize the infinite-dimensional Banach/AOU-space functional analysis, Frechet differentiability, Rademacher's theorem, or the OMIN-OMAX equivalence over `Real`/`Complex`.

## Theorems & Axiom Footprints

| Theorem | Axioms |
| --- | --- |
| `BarkerRank3Core.barker_final_constant_27_32` | none (`0` axioms) |
| `BarkerRank3Core.int_sq_nonneg` | `[propext, Classical.choice, Quot.sound]` |
| `BarkerRank3Core.omega_nonneg_of_quad_bounds` | `[propext, Classical.choice, Quot.sound]` |
| `BarkerRank3Core.split_delta_identity` | `[propext, Classical.choice, Quot.sound]` |
| `BarkerRank3Core.split_delta_domination` | `[propext, Classical.choice, Quot.sound]` |
| `BarkerRank3Core.barker_convexity_step` | `[propext, Classical.choice, Quot.sound]` |
| `BarkerRank3Core.barker_sharp_integer_threshold` | `[propext, Classical.choice, Quot.sound]` |
| `BarkerRank3Core.qubit_rk_curvature` | `[propext, Classical.choice, Quot.sound]` |

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false BarkerRank3Core.lean
shasum -a 256 -c SHA256SUMS.txt
```
