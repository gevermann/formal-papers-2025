module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamanth Sreekanth, "Contraction Mapping:
   Case Studies", arXiv:2512.01050 (v1), https://arxiv.org/abs/2512.01050v1. Dedicated to the
   public domain (2025) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see Section 4(b) of
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2512_01050.PicardLindelof
public import Papers.arxiv_2512_01050.HyperbolicSplitting
public import Papers.arxiv_2512_01050.PerkoHolderBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases

/-!
# Compiling Counterexamples for Section 1 and Section 2 Statement Discrepancies

This module provides self-contained, compiling Lean 4 counterexamples on genuine carriers
(satisfying all standing assumptions of Shamanth Sreekanth, *"Contraction Mapping: Case Studies"*,
`arXiv:2512.01050v1`) for every statement discrepancy documented in
`Papers.arxiv_2512_01050.PicardIterates`, `Papers.arxiv_2512_01050.PicardLindelof`,
`Papers.arxiv_2512_01050.HyperbolicSplitting`, and
`Papers.arxiv_2512_01050.PerkoHolderBounds`.

## Main declarations

* `Papers.arxiv_2512_01050.contraction_erratum_max_without_abs`: Section 1, line 146 —
  defining `M = max_{(x, y) ∈ R} f(x, y)` without absolute values yields `M = -2 < 0` and
  `min a (b / M) = -1 / 2 < 0` for `f(x, y) = -2`, whereas `picardMaxAbs` gives `M = 2` and
  `h = 1 / 2 > 0`.
* `Papers.arxiv_2512_01050.contraction_erratum_iterate_index_shift`: Section 1, lines 302–312 —
  for `f(x, y) = 1` (`L = 0`, `M = 1`) at `n = 0` and `x = 1 / 2`,
  `|φ₁(1 / 2) - φ₀(1 / 2)| = 1 / 2`, whereas the unshifted `n = 0` bound evaluates to `0`, and
  the repaired bound `L^0 M |x - x₀|^1 / 1!` holds with equality.
* `Papers.arxiv_2512_01050.contraction_erratum_strict_euclid_sum_ineq`: Section 2, line 590 —
  at `(y₀, z₀) = ((1 : ℝ), (0 : ℝ))`, `√(‖y₀‖² + ‖z₀‖²) = ‖y₀‖ + ‖z₀‖ = 1` (equality holds
  whenever either component is zero; strict inequality holds iff both are nonzero).
* `Papers.arxiv_2512_01050.contraction_erratum_higher_iterate_outside_ball`: Section 2, line 646 —
  even when `Y` and `Z` vanish outside `‖y‖² + ‖z‖² ≤ 1` (hence on `2 < ‖y‖ + ‖z‖`),
  `perkoPsiIter B C Y Z 1 (3, 0) = 0` while `perkoPsiIter B C Y Z 2 (3, 0) ≠ 0`.
* `Papers.arxiv_2512_01050.contraction_erratum_hurwitz_exp_norm_and_steepness`: Section 2,
  lines 542–548, 598–607, 676, and 690–693 — a Hurwitz-stable `2 × 2` Jordan block `P` with
  `1 < ‖exp P‖` in the standard Euclidean operator norm, together with an expanding linear map
  `C x = 2 x` (`c = ‖C⁻¹‖ = 1 / 2 < 1`, `‖C‖ = 2`) where `‖C 1‖ = 2 > c ‖1‖` and the unadjusted
  steepness formula gives `1 / 2 < 1` while `perkoSteepness = 1`.

## Source correspondence

* Section 1, line 146 (`M = \max_{(x,y) \in R} f(x,y)`, `h = \min(a, b/M)`):
  `Papers.arxiv_2512_01050.contraction_erratum_max_without_abs`.
* Section 1, Equation `(4)` (`\label{finalform}`, lines 302–312):
  `Papers.arxiv_2512_01050.contraction_erratum_iterate_index_shift`.
* Section 2, Equation `(7)` (line 590):
  `Papers.arxiv_2512_01050.contraction_erratum_strict_euclid_sum_ineq`.
* Section 2, line 646 (outer-region constancy of `ψ_k` for `k ≥ 2`):
  `Papers.arxiv_2512_01050.contraction_erratum_higher_iterate_outside_ball`.
* Section 2, lines 542–548, Equation `(8)` (lines 598–607), Equation `(12)` (line 676), and
  lines 690–693: `Papers.arxiv_2512_01050.contraction_erratum_hurwitz_exp_norm_and_steepness`.

## Formalization Notes

See `README.md#formalization-notes` for full prose explanations and repaired theorem references.
-/

@[expose] public section

namespace Papers.arxiv_2512_01050

open NormedSpace Polynomial Set
open scoped InnerProductSpace Matrix

/-! ### Erratum 1: Maximum without absolute value in the Picard step size -/

/-- **Erratum 1 counterexample (`arXiv:2512.01050v1`, Section 1, line 146).**
For `f(x, y) = -2` on `D = ℝ²` around `(0, 0)` with `a = 1`, `b = 1` (which satisfies every
standing hypothesis of Section 1), taking `M = sup_{(x, y) ∈ R} f(x, y)` without absolute values
yields `M = -2 < 0` and `min a (b / M) = -1 / 2 < 0`, whereas the repaired bound
`picardMaxAbs f 0 0 1 1` equals `2` and `picardStep 1 1 (picardMaxAbs f 0 0 1 1) = 1 / 2 > 0`. -/
theorem contraction_erratum_max_without_abs :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -2
    ContinuousOn f D ∧ IsYLipschitzOn f D ∧ euclid2 0 0 ∈ interior D ∧
      picardRect 0 0 1 1 ⊆ D ∧
      sSup (f '' picardRect 0 0 1 1) = -2 ∧
      min (1 : ℝ) (1 / sSup (f '' picardRect 0 0 1 1)) = -(1 / 2) ∧
      picardMaxAbs f 0 0 1 1 = 2 ∧
      picardStep 1 1 (picardMaxAbs f 0 0 1 1) = 1 / 2 := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ -2
  have hR_ne : (picardRect 0 0 1 1).Nonempty := nonempty_picardRect zero_le_one zero_le_one
  have hsSup_f : sSup (f '' picardRect 0 0 1 1) = -2 := by
    have himg : f '' picardRect 0 0 1 1 = {-2} := hR_ne.image_const (-2)
    rw [himg, csSup_singleton]
  have hM_abs : picardMaxAbs f 0 0 1 1 = 2 := by
    rw [picardMaxAbs_def]
    have hfn : (fun p ↦ |f p|) = fun _ ↦ (2 : ℝ) := funext fun _ ↦ by dsimp [f]; norm_num
    have himg : (fun p ↦ |f p|) '' picardRect 0 0 1 1 = {2} := by
      rw [hfn]; exact hR_ne.image_const 2
    rw [himg, csSup_singleton]
  refine ⟨continuousOn_const, ?_, by simp, subset_univ _, hsSup_f, ?_, hM_abs, ?_⟩
  · exact isYLipschitzOn_iff.mpr ⟨1, zero_lt_one,
      isYLipschitzOnWith_iff.mpr fun _ _ _ _ _ ↦ by norm_num⟩
  · rw [hsSup_f]; norm_num
  · rw [hM_abs, picardStep_of_pos (by norm_num)]; norm_num

/-! ### Erratum 2: Index shift and `L = 0` division in the Picard factorial bound -/

/-- **Erratum 2 counterexample (`arXiv:2512.01050v1`, Section 1, lines 302–312, Equation `(4)`).**
For `f(x, y) = 1` (`L = 0`, `M = 1`) on `D = ℝ²` around `(0, 0)` with `a = 1`, `b = 1` at `n = 0`
and `x = 1 / 2`, `|φ₁(1 / 2) - φ₀(1 / 2)| = 1 / 2 > 0`, whereas the source's unshifted `n = 0`
formulas `L ^ (0 - 1) * M * (x - x₀) ^ 0 / 0!` and `(M / L) * ((L * h) ^ 0 / 0!)` both evaluate
to `0`, while the repaired bound `L ^ 0 * M * |x - x₀| ^ 1 / 1!` equals `1 / 2`. -/
theorem contraction_erratum_iterate_index_shift :
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let L : ℝ := 0
    ContinuousOn f D ∧ IsYLipschitzOnWith f D L ∧ (0 : ℝ) ≤ L ∧
      euclid2 0 0 ∈ interior D ∧ picardRect 0 0 1 1 ⊆ D ∧
      picardMaxAbs f 0 0 1 1 = 1 ∧
      picardStep 1 1 (picardMaxAbs f 0 0 1 1) = 1 ∧
      (1 / 2 : ℝ) ∈ Icc (0 - picardStep 1 1 (picardMaxAbs f 0 0 1 1))
        (0 + picardStep 1 1 (picardMaxAbs f 0 0 1 1)) ∧
      |picardIterate f 0 0 1 (1 / 2) - picardIterate f 0 0 0 (1 / 2)| = 1 / 2 ∧
      L ^ ((0 : ℤ) - 1) * picardMaxAbs f 0 0 1 1 *
        ((1 / 2 : ℝ) - 0) ^ (0 : ℕ) / (Nat.factorial 0 : ℝ) = 0 ∧
      (picardMaxAbs f 0 0 1 1 / L) *
        ((L * picardStep 1 1 (picardMaxAbs f 0 0 1 1)) ^ (0 : ℕ) / (Nat.factorial 0 : ℝ)) = 0 ∧
      L ^ (0 : ℕ) * picardMaxAbs f 0 0 1 1 *
        |(1 / 2 : ℝ) - 0| ^ (0 + 1) / (Nat.factorial (0 + 1) : ℝ) = 1 / 2 := by
  let D : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
  let L : ℝ := 0
  have hR_ne : (picardRect 0 0 1 1).Nonempty := nonempty_picardRect zero_le_one zero_le_one
  have hM : picardMaxAbs f 0 0 1 1 = 1 := by
    rw [picardMaxAbs_def]
    have hfn : (fun p ↦ |f p|) = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by dsimp [f]; norm_num
    have himg : (fun p ↦ |f p|) '' picardRect 0 0 1 1 = {1} := by
      rw [hfn]; exact hR_ne.image_const 1
    rw [himg, csSup_singleton]
  have hh : picardStep 1 1 (picardMaxAbs f 0 0 1 1) = 1 := by
    rw [hM, picardStep_of_pos zero_lt_one, div_one, min_self]
  refine ⟨continuousOn_const, ?_, le_rfl, by simp, subset_univ _, hM, hh, ?_, ?_, ?_, ?_, ?_⟩
  · exact isYLipschitzOnWith_iff.mpr fun _ _ _ _ _ ↦ by norm_num
  · rw [hh]; constructor <;> norm_num
  · rw [picardIterate_succ, picardIterate_zero, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · dsimp [L]; rw [hM]; norm_num [Nat.factorial]
  · dsimp [L]; rw [hM, picardStep_of_pos zero_lt_one]; norm_num [Nat.factorial]
  · dsimp [L]; rw [hM]; norm_num [Nat.factorial]

/-! ### Erratum 3: Strict versus non-strict Euclidean-sum inequality -/

/-- **Erratum 3 counterexample (`arXiv:2512.01050v1`, Section 2, line 590).**
At `(y₀, z₀) = ((1 : ℝ), (0 : ℝ))` (with `y₀ ≠ 0`),
`√(‖y₀‖ ^ 2 + ‖z₀‖ ^ 2) = ‖y₀‖ + ‖z₀‖ = 1`, refuting the strict inequality
`√(|y₀|² + |z₀|²) < |y₀| + |z₀|` asserted on line 590. In general, equality holds whenever
`y = 0` or `z = 0`, and strict inequality holds iff `y ≠ 0 ∧ z ≠ 0`
(`sqrt_norm_sq_add_lt_add_norm_iff`). -/
theorem contraction_erratum_strict_euclid_sum_ineq :
    ((1 : ℝ) ≠ 0) ∧
      √(‖(1 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = ‖(1 : ℝ)‖ + ‖(0 : ℝ)‖ ∧
      ¬ (√(‖(1 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) < ‖(1 : ℝ)‖ + ‖(0 : ℝ)‖) ∧
      (∀ {Es Eu : Type*} [NormedAddCommGroup Es] [NormedAddCommGroup Eu] (y : Es) (z : Eu),
        (y = 0 ∨ z = 0 → √(‖y‖ ^ 2 + ‖z‖ ^ 2) = ‖y‖ + ‖z‖) ∧
          (√(‖y‖ ^ 2 + ‖z‖ ^ 2) < ‖y‖ + ‖z‖ ↔ y ≠ 0 ∧ z ≠ 0)) := by
  refine ⟨one_ne_zero, by norm_num, by norm_num, fun y z ↦ ⟨fun h0 ↦ ?_,
    sqrt_norm_sq_add_lt_add_norm_iff y z⟩⟩
  rcases h0 with rfl | rfl
  · simp [Real.sqrt_sq (norm_nonneg z)]
  · simp [Real.sqrt_sq (norm_nonneg y)]

/-! ### Erratum 4: Higher Perko iterates outside the cutoff ball -/

/-- **Erratum 4 counterexample (`arXiv:2512.01050v1`, Section 2, line 646).**
Specializes `exists_perkoPsiIter_two_ne_snd_of_two_mul_lt` on `ℝ × ℝ` (`s₀ = 1`): even when `Y`
and `Z` vanish outside `‖y‖ ^ 2 + ‖z‖ ^ 2 ≤ 1` (hence on `2 < ‖y‖ + ‖z‖`), the point `(3, 0)`
satisfies `2 < ‖(3 : ℝ)‖ + ‖(0 : ℝ)‖` and `perkoPsiIter B C Y Z 1 (3, 0) = 0`, yet at `k = 2`
the stable contraction `B` pulls `(3, 0)` into the support of `Z`, giving
`perkoPsiIter B C Y Z 2 (3, 0) ≠ 0`. -/
theorem contraction_erratum_higher_iterate_outside_ball :
    ∃ (B C : ℝ ≃L[ℝ] ℝ) (Y Z : ℝ × ℝ → ℝ),
      ‖(B : ℝ →L[ℝ] ℝ)‖ < 1 ∧ ‖(C.symm : ℝ →L[ℝ] ℝ)‖ < 1 ∧
      (∀ y z : ℝ, (1 : ℝ) ^ 2 < ‖y‖ ^ 2 + ‖z‖ ^ 2 → Y (y, z) = 0 ∧ Z (y, z) = 0) ∧
      (∀ y z : ℝ, 2 * (1 : ℝ) < ‖y‖ + ‖z‖ → Y (y, z) = 0 ∧ Z (y, z) = 0) ∧
      2 * (1 : ℝ) < ‖(3 : ℝ)‖ + ‖(0 : ℝ)‖ ∧
      perkoPsiIter B C Y Z 1 (3, 0) = (0 : ℝ) ∧
      perkoPsiIter B C Y Z 2 (3, 0) ≠ (0 : ℝ) := by
  obtain ⟨B, C, Y, Z, hB, hC, hsupp, hgt, hne2⟩ := exists_perkoPsiIter_two_ne_snd_of_two_mul_lt
  have hsupp2 : ∀ y z : ℝ, 2 * (1 : ℝ) < ‖y‖ + ‖z‖ → Y (y, z) = 0 ∧ Z (y, z) = 0 := fun y z hyz ↦
    ⟨apply_eq_zero_of_two_mul_lt_add_norm zero_lt_one (fun a b h ↦ (hsupp a b h).1) hyz,
     apply_eq_zero_of_two_mul_lt_add_norm zero_lt_one (fun a b h ↦ (hsupp a b h).2) hyz⟩
  exact ⟨B, C, Y, Z, hB, hC, hsupp, hsupp2, hgt,
    perkoPsiIter_one_eq_snd_of_two_mul_lt B C Y (fun y z h ↦ (hsupp2 y z h).2) hgt, hne2⟩

/-! ### Erratum 5: Unadapted Hurwitz exponential norm and Perko steepness ratio -/

/-- **Erratum 5 counterexample (`arXiv:2512.01050v1`, Section 2, lines 542–548, 598–607, 676,
and 690–693).**
- **(5a)** The upper-triangular `2 × 2` Jordan block `P` with diagonal `-1` and superdiagonal `10`
  has characteristic polynomial `(X + 1)^2` and is Hurwitz stable (`P.IsHurwitzStable`), yet in
  the standard Euclidean operator norm `exp P` maps `(0, 1)` to `(10 e⁻¹, e⁻¹)` of norm `> 3 > 1`,
  so `1 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp P)‖`.
- **(5b)** For the expanding linear automorphism `C x = 2 x` on `ℝ`, `c := ‖C⁻¹‖ = 1 / 2 < 1` and
  `‖C‖ = 2`, so at `z = 1`, `‖C 1‖ = 2 > c * ‖1‖`; moreover, for `a = 1 / 4`, `b = 1 / 4`,
  `c = 1 / 2`, and `δ = 1 / 2`, the unadjusted steepness expression `c * (2 * max a (max b c)) ^ δ`
  equals `1 / 2 < 1`, whereas the true inductive ratio `perkoSteepness a b c ‖C‖ δ` equals `1`. -/
theorem contraction_erratum_hurwitz_exp_norm_and_steepness :
    let P : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 ∧ j = 0 then (-1 : ℝ)
        else if i = 0 ∧ j = 1 then 10
        else if i = 1 ∧ j = 1 then -1
        else 0
    let C : ℝ ≃L[ℝ] ℝ :=
      ContinuousLinearEquiv.equivOfInverse (2 • ContinuousLinearMap.id ℝ ℝ)
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
        (fun x ↦ by simp) (fun x ↦ by simp)
    let a : ℝ := 1 / 4
    let b : ℝ := 1 / 4
    let c : ℝ := ‖(C.symm : ℝ →L[ℝ] ℝ)‖
    let δ : ℝ := 1 / 2
    P.charpoly = (Polynomial.X + 1) ^ 2 ∧
      P.IsHurwitzStable ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp P) (euclid2 0 1) =
        euclid2 (10 * Real.exp (-1)) (Real.exp (-1)) ∧
      3 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp P) (euclid2 0 1)‖ ∧
      1 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp P)‖ ∧
      c = 1 / 2 ∧ c < 1 ∧ ‖(C : ℝ →L[ℝ] ℝ)‖ = 2 ∧
      ‖C (1 : ℝ)‖ = 2 ∧ c * ‖(1 : ℝ)‖ < ‖C (1 : ℝ)‖ ∧
      c * (2 * max a (max b c)) ^ δ = 1 / 2 ∧
      perkoSteepness a b c ‖(C : ℝ →L[ℝ] ℝ)‖ δ = 1 := by
  let P : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 ∧ j = 0 then (-1 : ℝ)
      else if i = 0 ∧ j = 1 then 10
      else if i = 1 ∧ j = 1 then -1
      else 0
  let N : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (10 : ℝ) else 0
  have hchar : P.charpoly = (Polynomial.X + 1) ^ 2 := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    have h00 : P 0 0 = -1 := rfl
    have h01 : P 0 1 = 10 := rfl
    have h10 : P 1 0 = 0 := rfl
    have h11 : P 1 1 = -1 := rfl
    rw [h00, h01, h10, h11]
    have htr : (-1 : ℝ) + -1 = -2 := by norm_num
    have hdet : (-1 : ℝ) * -1 - 10 * 0 = 1 := by norm_num
    rw [htr, hdet]
    simp only [map_neg, map_ofNat, map_one]
    ring
  have hP_hurw : P.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff, hchar]
    intro z hz
    simp only [map_pow, map_add, aeval_X, map_one, pow_eq_zero_iff'] at hz
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_left hz.1
    rw [hz1]; norm_num
  have hP_eq : P = (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + N := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, N]
  have hN_sq : N ^ 2 = 0 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply]
  have hexpP : NormedSpace.exp P = Real.exp (-1) • ((1 : Matrix (Fin 2) (Fin 2) ℝ) + N) := by
    have hcomm : Commute ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) N :=
      (Commute.one_left N).smul_left (-1)
    have hdiag :
        (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal fun _ : Fin 2 ↦ (-1 : ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hexp1 :
        NormedSpace.exp ((-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = Real.exp (-1) • 1 := by
      rw [hdiag, Matrix.exp_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Real.exp_eq_exp_ℝ]
    have hexpN : NormedSpace.exp N = 1 + N := by
      rw [NormedSpace.exp_eq_tsum ℚ]
      dsimp only
      rw [tsum_eq_sum (s := Finset.range 2)]
      · simp [Finset.sum_range_succ]
      · intro n hn
        have hn2 : 2 ≤ n := Nat.succ_le_of_lt (by simpa [Finset.mem_range] using hn)
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
        rw [pow_add, hN_sq, mul_zero, smul_zero]
    rw [hP_eq, Matrix.exp_add_of_commute _ _ hcomm, hexp1, hexpN, smul_mul_assoc, one_mul]
  have heval : Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp P) (euclid2 0 1) =
      euclid2 (10 * Real.exp (-1)) (Real.exp (-1)) := by
    apply PiLp.ext; intro i; fin_cases i
    · simp [hexpP, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct, N]; ring
    · simp [hexpP, Matrix.toEuclideanCLM_apply, Matrix.mulVec, dotProduct, N]
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) = euclid2 0 0 :=
    PiLp.ext fun i ↦ by fin_cases i <;> rfl
  have hnorm_e1 : ‖euclid2 0 1‖ = 1 := by
    rw [← dist_zero_right, hzero, dist_euclid2]; norm_num
  have hnorm_vec : 3 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp P) (euclid2 0 1)‖ := by
    rw [heval, ← dist_zero_right, hzero, dist_euclid2, Real.lt_sqrt (by norm_num)]
    have hexp_gt : 1 / (3 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    nlinarith [sq_nonneg (Real.exp (-1))]
  have hnorm_op : 1 < ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp P)‖ := by
    have hle := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp P)) (euclid2 0 1)
    rw [hnorm_e1, mul_one] at hle
    linarith
  let C : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.equivOfInverse (2 • ContinuousLinearMap.id ℝ ℝ)
      ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      (fun x ↦ by simp) (fun x ↦ by simp)
  have hc : ‖(C.symm : ℝ →L[ℝ] ℝ)‖ = 1 / 2 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_) ?_
    · change ‖(1 / 2 : ℝ) * x‖ ≤ (1 / 2 : ℝ) * ‖x‖
      rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
    · have h1 := ContinuousLinearMap.unit_le_opNorm (C.symm : ℝ →L[ℝ] ℝ) (1 : ℝ) (by simp)
      simpa [C] using h1
  have hCnorm : ‖(C : ℝ →L[ℝ] ℝ)‖ = 2 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_) ?_
    · have hCx : (C : ℝ →L[ℝ] ℝ) x = 2 * x := by simp [C]
      rw [hCx, norm_mul, Real.norm_of_nonneg (by norm_num)]
    · have h1 := ContinuousLinearMap.unit_le_opNorm (C : ℝ →L[ℝ] ℝ) (1 : ℝ) (by simp)
      simpa [C] using h1
  have hC1 : ‖C (1 : ℝ)‖ = 2 := by simp [C]
  refine ⟨hchar, hP_hurw, heval, hnorm_vec, hnorm_op, hc, by linarith, hCnorm, hC1, ?_, ?_, ?_⟩
  · rw [hc, hC1]; norm_num
  · rw [hc]; norm_num
  · rw [perkoSteepness_def, hc, hCnorm]
    have hmax : (2 * max (2 * (1 / 4 : ℝ)) (max (1 / 4) 2)) = 4 := by norm_num
    rw [hmax, ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    norm_num

end Papers.arxiv_2512_01050
