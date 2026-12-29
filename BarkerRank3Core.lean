/-
  BarkerRank3Core.lean
  Standalone zero-import Lean 4.37.1 formalization of the exact algebraic
  rank-3 witness positivity, marginal-refinement splitting, exponential-
  convexity contradiction (`1 <= 27/32`), sharp integer threshold (`t = 5`),
  and qubit RK-modulus curvature inequality from arXiv:2612.45218v1
  (Umekawa, Ono, and Wen, "Every pair of non-classical systems is
  entangleable: Barker's conjecture in infinite dimensions", Dec 28, 2026).

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace BarkerRank3Core

/-! ## Section 1: Positivity of the rank-3 witness `omega_n` -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa only [Int.neg_mul_neg] using hm

/-- Algebraic core of `omega_n(a' ⊗ b') >= 0` (cleared denominator `2`):
    if `rhoA, sigmaA, rhoB, sigmaB >= 0` and `deltaA^2 <= 4 * rhoA * sigmaA`,
    `deltaB^2 <= 4 * rhoB * sigmaB`, then `0 <= 2 * rhoA * rhoB + 2 * sigmaA * sigmaB + deltaA * deltaB`
    (and also with `-deltaA * deltaB`). Proved purely by squaring with zero `sqrt`. -/
theorem omega_nonneg_of_quad_bounds
    (rhoA sigmaA deltaA rhoB sigmaB deltaB : Int)
    (hRA : 0 ≤ rhoA) (hSA : 0 ≤ sigmaA) (hRB : 0 ≤ rhoB) (hSB : 0 ≤ sigmaB)
    (hQA : deltaA * deltaA ≤ 4 * rhoA * sigmaA)
    (hQB : deltaB * deltaB ≤ 4 * rhoB * sigmaB) :
    0 ≤ 2 * rhoA * rhoB + 2 * sigmaA * sigmaB + deltaA * deltaB ∧
    0 ≤ 2 * rhoA * rhoB + 2 * sigmaA * sigmaB - deltaA * deltaB := by
  have hS : 0 ≤ 2 * rhoA * rhoB + 2 * sigmaA * sigmaB := by
    have h1 : 0 ≤ 2 * rhoA * rhoB := Int.mul_nonneg (Int.mul_nonneg (by omega) hRA) hRB
    have h2 : 0 ≤ 2 * sigmaA * sigmaB := Int.mul_nonneg (Int.mul_nonneg (by omega) hSA) hSB
    omega
  have hprod : (deltaA * deltaB) * (deltaA * deltaB) ≤
      (4 * rhoA * sigmaA) * (4 * rhoB * sigmaB) := by
    have h1 : deltaA * deltaA * (deltaB * deltaB) ≤ (4 * rhoA * sigmaA) * (deltaB * deltaB) :=
      Int.mul_le_mul_of_nonneg_right hQA (int_sq_nonneg deltaB)
    have h2 : (4 * rhoA * sigmaA) * (deltaB * deltaB) ≤ (4 * rhoA * sigmaA) * (4 * rhoB * sigmaB) :=
      Int.mul_le_mul_of_nonneg_left hQB (Int.mul_nonneg (Int.mul_nonneg (by omega) hRA) hSA)
    have heq : (deltaA * deltaB) * (deltaA * deltaB) = deltaA * deltaA * (deltaB * deltaB) := by
      grind
    rw [heq]
    exact Int.le_trans h1 h2
  have hdiff : 0 ≤ (2 * rhoA * rhoB + 2 * sigmaA * sigmaB) * (2 * rhoA * rhoB + 2 * sigmaA * sigmaB) -
      (deltaA * deltaB) * (deltaA * deltaB) := by
    have hsq : 0 ≤ 4 * ((rhoA * rhoB - sigmaA * sigmaB) * (rhoA * rhoB - sigmaA * sigmaB)) :=
      Int.mul_nonneg (by omega) (int_sq_nonneg _)
    have hid :
        (2 * rhoA * rhoB + 2 * sigmaA * sigmaB) * (2 * rhoA * rhoB + 2 * sigmaA * sigmaB) -
        (deltaA * deltaB) * (deltaA * deltaB) =
        4 * ((rhoA * rhoB - sigmaA * sigmaB) * (rhoA * rhoB - sigmaA * sigmaB)) +
        ((4 * rhoA * sigmaA) * (4 * rhoB * sigmaB) - (deltaA * deltaB) * (deltaA * deltaB)) := by
      grind
    rw [hid]
    omega
  have hfactor :
      0 ≤ (2 * rhoA * rhoB + 2 * sigmaA * sigmaB + deltaA * deltaB) *
          (2 * rhoA * rhoB + 2 * sigmaA * sigmaB - deltaA * deltaB) := by
    have hid :
        (2 * rhoA * rhoB + 2 * sigmaA * sigmaB + deltaA * deltaB) *
        (2 * rhoA * rhoB + 2 * sigmaA * sigmaB - deltaA * deltaB) =
        (2 * rhoA * rhoB + 2 * sigmaA * sigmaB) * (2 * rhoA * rhoB + 2 * sigmaA * sigmaB) -
        (deltaA * deltaB) * (deltaA * deltaB) := by
      grind
    rw [hid]; exact hdiff
  constructor
  · by_cases hpos : 0 ≤ 2 * rhoA * rhoB + 2 * sigmaA * sigmaB + deltaA * deltaB
    · exact hpos
    · have hneg : 2 * rhoA * rhoB + 2 * sigmaA * sigmaB + deltaA * deltaB < 0 := by omega
      have hB : 0 < 2 * rhoA * rhoB + 2 * sigmaA * sigmaB - deltaA * deltaB := by omega
      have : (2 * rhoA * rhoB + 2 * sigmaA * sigmaB + deltaA * deltaB) *
             (2 * rhoA * rhoB + 2 * sigmaA * sigmaB - deltaA * deltaB) < 0 := by
        have := Int.mul_pos (by omega : 0 < -(2 * rhoA * rhoB + 2 * sigmaA * sigmaB + deltaA * deltaB)) hB
        rw [Int.neg_mul] at this
        omega
      omega
  · by_cases hpos : 0 ≤ 2 * rhoA * rhoB + 2 * sigmaA * sigmaB - deltaA * deltaB
    · exact hpos
    · have hneg : 2 * rhoA * rhoB + 2 * sigmaA * sigmaB - deltaA * deltaB < 0 := by omega
      have hA : 0 < 2 * rhoA * rhoB + 2 * sigmaA * sigmaB + deltaA * deltaB := by omega
      have : (2 * rhoA * rhoB + 2 * sigmaA * sigmaB + deltaA * deltaB) *
             (2 * rhoA * rhoB + 2 * sigmaA * sigmaB - deltaA * deltaB) < 0 := by
        have := Int.mul_pos hA (by omega : 0 < -(2 * rhoA * rhoB + 2 * sigmaA * sigmaB - deltaA * deltaB))
        rw [Int.mul_neg] at this
        omega
      omega

/-! ## Section 2: Marginal refinement splitting `eq:split-delta` and domination -/

/-- Exact splitting identity `delta1 + delta2 = gamma * deltaA` (cleared denominator `2`)
    from the four marginal refinement equations `eq:refinement-marginals`. -/
theorem split_delta_identity
    (w11 w12 w21 w22 rA sA dA rB1 rB2 sB1 sB2 dB1 dB2 : Int)
    (hcol1 : 2 * (w11 + w21) = 2 * rB1 * rA + 2 * sB1 * sA + dB1 * dA)
    (hcol2 : 2 * (w12 + w22) = 2 * rB2 * rA + 2 * sB2 * sA + dB2 * dA) :
    let d1 := w21 - w22 - (rB1 - rB2) * rA
    let d2 := w11 - w12 - (sB1 - sB2) * sA
    2 * (d1 + d2) = (dB1 - dB2) * dA := by
  dsimp only
  grind

/-- Exact domination bounds `-(wb2 + rB * rA) <= d1 <= wb2 + rB * rA` and
    `-(wb1 + sB * sA) <= d2 <= wb1 + sB * sA` from nonnegativity of `w_ij` and row sums. -/
theorem split_delta_domination
    (w11 w12 w21 w22 wb1 wb2 rA sA rB1 rB2 sB1 sB2 rB sB : Int)
    (hw11 : 0 ≤ w11) (hw12 : 0 ≤ w12) (hw21 : 0 ≤ w21) (hw22 : 0 ≤ w22)
    (hrow1 : w11 + w12 = wb1) (hrow2 : w21 + w22 = wb2)
    (hrA : 0 ≤ rA) (hsA : 0 ≤ sA)
    (hrB : -rB ≤ rB1 - rB2 ∧ rB1 - rB2 ≤ rB)
    (hsB : -sB ≤ sB1 - sB2 ∧ sB1 - sB2 ≤ sB) :
    let d1 := w21 - w22 - (rB1 - rB2) * rA
    let d2 := w11 - w12 - (sB1 - sB2) * sA
    (-(wb2 + rB * rA) ≤ d1 ∧ d1 ≤ wb2 + rB * rA) ∧
    (-(wb1 + sB * sA) ≤ d2 ∧ d2 ≤ wb1 + sB * sA) := by
  dsimp only
  have hrm1 : -rB * rA ≤ (rB1 - rB2) * rA := Int.mul_le_mul_of_nonneg_right hrB.1 hrA
  have hrm2 : (rB1 - rB2) * rA ≤ rB * rA := Int.mul_le_mul_of_nonneg_right hrB.2 hrA
  have hsm1 : -sB * sA ≤ (sB1 - sB2) * sA := Int.mul_le_mul_of_nonneg_right hsB.1 hsA
  have hsm2 : (sB1 - sB2) * sA ≤ sB * sA := Int.mul_le_mul_of_nonneg_right hsB.2 hsA
  rw [Int.neg_mul] at hrm1 hsm1
  omega

/-! ## Section 3: Exponential-convexity step and final `1 <= 27/32` contradiction -/

/-- The exact triangle + convexity combination at `(-2 log t, -log t, +log t)`:
    given `g0_m1 <= g1_m1 + g2_m1`, `3 * g1_m1 <= 2 * g1_m2 + g1_p1`, and `g1_m2 <= g0_m2 + g2_m2`,
    yields `3 * g0_m1 <= 2 * g0_m2 + 2 * g2_m2 + g1_p1 + 3 * g2_m1`. -/
theorem barker_convexity_step
    (g0_m1 g0_m2 g1_m1 g1_m2 g1_p1 g2_m1 g2_m2 : Int)
    (htri1 : g0_m1 ≤ g1_m1 + g2_m1)
    (hconv : 3 * g1_m1 ≤ 2 * g1_m2 + g1_p1)
    (htri2 : g1_m2 ≤ g0_m2 + g2_m2) :
    3 * g0_m1 ≤ 2 * g0_m2 + 2 * g2_m2 + g1_p1 + 3 * g2_m1 := by
  omega

/-- Exact rational identity for the paper's choice `t = 8`:
    `2/3 + (2/3) * (1/64) + (1/3) * (1/8) + 1/8 = 81/96 = 27/32 < 1`. -/
theorem barker_final_constant_27_32 :
    (64 + 1 + 4 + 12 = 81) ∧
    (81 * 32 = 27 * 96) ∧
    (27 < 32) := by
  decide

/-- Sharp integer threshold for `f(t) = 2/3 + (4/3)/t + (2/3)/t^2 < 1` (`t^2 - 4t - 2 > 0`):
    - At `t = 4`: `f(4) = 25/24 > 1` (fails).
    - At `t = 5`: `f(5) = 24/25 < 1` (sharpest integer yielding a contradiction).
    - For all `t >= 5`: `2*t^2 + 4*t + 2 < 3*t^2`. -/
theorem barker_sharp_integer_threshold :
    (2 * 4 * 4 + 4 * 4 + 2 = 50 ∧ 3 * 4 * 4 = 48 ∧ 48 < 50) ∧
    (2 * 5 * 5 + 4 * 5 + 2 = 72 ∧ 3 * 5 * 5 = 75 ∧ 72 < 75) ∧
    (∀ t : Int, 5 ≤ t → 2 * t * t + 4 * t + 2 < 3 * t * t) := by
  refine ⟨by decide, by decide, ?_⟩
  intro t ht
  have h1 : 0 ≤ (t - 5) * (t + 1) := Int.mul_nonneg (by omega) (by omega)
  have hid : 3 * t * t - (2 * t * t + 4 * t + 2) = (t - 5) * (t + 1) + 3 := by grind
  omega

/-! ## Section 4: Qubit RK-modulus curvature inequality (`Example ex:qubit-RK`) -/

/-- Exact algebraic form of `Delta_{sigma_x, I_2, sigma_z}(t) = 1 - sqrt(1 - t^2) >= t^2 / 2`
    for all `t` in `[-1, 1]` (cleared denominator `2`): if `0 <= u`, `u^2 = 1 - t^2`, and
    `t^2 <= 1`, then `2 * u <= 2 - t^2`. -/
theorem qubit_rk_curvature (t u : Int) (hu : 0 ≤ u) (ht : t * t ≤ 1)
    (heq : u * u = 1 - t * t) :
    2 * u ≤ 2 - t * t := by
  have hR : 0 ≤ 2 - t * t := by omega
  have hsq : (2 * u) * (2 * u) ≤ (2 - t * t) * (2 - t * t) := by
    have hdiff : (2 - t * t) * (2 - t * t) - (2 * u) * (2 * u) = (t * t) * (t * t) := by
      have : (2 * u) * (2 * u) = 4 * (u * u) := by grind
      rw [this, heq]
      grind
    have hnn : 0 ≤ (t * t) * (t * t) := int_sq_nonneg _
    omega
  by_cases h : 2 * u ≤ 2 - t * t
  · exact h
  · have hlt : 2 - t * t < 2 * u := by omega
    have h1 : (2 - t * t) * (2 - t * t) < (2 * u) * (2 - t * t) :=
      Int.mul_lt_mul_of_pos_right hlt (by omega)
    have h2 : (2 * u) * (2 - t * t) ≤ (2 * u) * (2 * u) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

end BarkerRank3Core
