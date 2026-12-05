module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lehavi, Brian Osserman, "A polynomial
   formula for the perspective four points problem", arXiv:2501.13058v2,
   https://arxiv.org/abs/2501.13058, DOI: https://doi.org/10.1007/s11263-025-02660-8. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2501_13058.Geometry
public import Papers.arxiv_2501_13058.Elimination

import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perspective Four-Point Algorithm and Correctness (Section 3)

Formalization of Section 3, Corollary 5.4, and Remark 6.3 of David Lehavi and Brian Osserman,
*A polynomial formula for the perspective four points problem* (`arXiv:2501.13058v2`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* Steps 1–3 (`quadPoly`, `candidateDepthSqFinset`): quadratic elimination polynomials `Qᵢ(x)`,
  nonvanishing from `evalLinearSlope ≠ 0`, `card ≤ 2`, and quadratic-discriminant roots.
* Step 4 (`signedDepth`, `candidateDepthTuplesFinset`): sign assignment from `⟪pOrig i, pOrig 3⟫`
  yielding a candidate finset of size at most `16`.
* Step 5 & Remark 6.3 (`incidenceError`, `incidenceError_eq_abs_dist_sq_diff`):
  incidence residual, zero characterization (`SatisfiesIncidence`), and identification with the
  six squared-distance discrepancies `|‖zOrig i • pOrig i - zOrig j • pOrig j‖² - ‖P i - P j‖²|`.
* Step 6 & Corollary 5.4 (`algorithm_recovers_depths`): existence and
  uniqueness of the zero-error minimizer, recovery of positive depths `zOrig i > 0` with
  `T (P i) = zOrig i • pOrig i`, rigid realizability from zero error, and early rejection.
-/

public section

namespace Papers.arxiv_2501_13058

open scoped RealInnerProductSpace LinearAlgebra.Projectivization

/-! ### 1. Quadratic polynomials `Qᵢ` and candidate squared depths (Steps 1–3) -/

/-- Univariate quadratic elimination polynomial
`Qᵢ(x) = X_{i,2} x² + X_{i,1} x + X_{i,0} ∈ ℝ[X]` in `x = zᵢ²`. -/
noncomputable def quadPoly (a c b d : Fin 3 → ℝ) (i : Fin 4) : Polynomial ℝ :=
  Polynomial.C (evalCoeff i 2 a c b d) * Polynomial.X ^ 2 +
    Polynomial.C (evalCoeff i 1 a c b d) * Polynomial.X +
    Polynomial.C (evalCoeff i 0 a c b d)

/-- Definitional unfolding of `quadPoly`. -/
theorem quadPoly_def (a c b d : Fin 3 → ℝ) (i : Fin 4) :
    quadPoly a c b d i =
      Polynomial.C (evalCoeff i 2 a c b d) * Polynomial.X ^ 2 +
        Polynomial.C (evalCoeff i 1 a c b d) * Polynomial.X +
        Polynomial.C (evalCoeff i 0 a c b d) := by rfl

/-- Evaluation of `quadPoly a c b d i` at `x : ℝ`. -/
@[simp, grind =]
theorem quadPoly_eval (a c b d : Fin 3 → ℝ) (i : Fin 4) (x : ℝ) :
    (quadPoly a c b d i).eval x =
      evalCoeff i 2 a c b d * x ^ 2 + evalCoeff i 1 a c b d * x +
        evalCoeff i 0 a c b d := by rw [quadPoly_def]; simp

/-- The degree-2 coefficient of `quadPoly a c b d i` equals `evalCoeff i 2 a c b d`. -/
@[simp]
theorem quadPoly_coeff_two (a c b d : Fin 3 → ℝ) (i : Fin 4) :
    (quadPoly a c b d i).coeff 2 = evalCoeff i 2 a c b d := by rw [quadPoly_def]; simp

/-- The degree-1 coefficient of `quadPoly a c b d i` equals `evalCoeff i 1 a c b d`. -/
@[simp]
theorem quadPoly_coeff_one (a c b d : Fin 3 → ℝ) (i : Fin 4) :
    (quadPoly a c b d i).coeff 1 = evalCoeff i 1 a c b d := by rw [quadPoly_def]; simp

/-- The degree-0 coefficient of `quadPoly a c b d i` equals `evalCoeff i 0 a c b d`. -/
@[simp]
theorem quadPoly_coeff_zero (a c b d : Fin 3 → ℝ) (i : Fin 4) :
    (quadPoly a c b d i).coeff 0 = evalCoeff i 0 a c b d := by rw [quadPoly_def]; simp

/-- The univariate polynomial `quadPoly a c b d i` has `natDegree ≤ 2`. -/
theorem quadPoly_natDegree_le_two (a c b d : Fin 3 → ℝ) (i : Fin 4) :
    (quadPoly a c b d i).natDegree ≤ 2 := by
  rw [quadPoly_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_add_le _ _).trans (max_le
      (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_C]))
      (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_C]))))
    (by simp [Polynomial.natDegree_C]))

/-- Nonvanishing of `evalLinearSlope i a c b d` implies `quadPoly` is nonzero (since
`evalCoeff i 2 = 0` and `evalCoeff i 1 = 0` force `evalLinearSlope = 0`). -/
theorem quadPoly_ne_zero_of_linearSlope_ne_zero {a c b d : Fin 3 → ℝ} {i : Fin 4}
    (hslope : evalLinearSlope i a c b d ≠ 0) : quadPoly a c b d i ≠ 0 := by
  intro hq
  have hc2 : evalCoeff i 2 a c b d = 0 := by
    rw [← quadPoly_coeff_two a c b d i, hq, Polynomial.coeff_zero]
  have hc1 : evalCoeff i 1 a c b d = 0 := by
    rw [← quadPoly_coeff_one a c b d i, hq, Polynomial.coeff_zero]
  apply hslope; rw [evalLinearSlope_def, hc2, hc1]; ring

/-- Nonvanishing of `evalCoeff i 2 a c b d` implies `quadPoly` is nonzero. -/
theorem quadPoly_ne_zero_of_coeff_two_ne_zero {a c b d : Fin 3 → ℝ} {i : Fin 4}
    (hc2 : evalCoeff i 2 a c b d ≠ 0) : quadPoly a c b d i ≠ 0 :=
  fun hq ↦ hc2 (by rw [← quadPoly_coeff_two a c b d i, hq, Polynomial.coeff_zero])

private lemma satisfiesIncidence_to_fin3_eqs {a c b d : Fin 3 → ℝ} {z : Fin 4 → ℝ}
    (h : SatisfiesIncidence a c b d z) :
    (∀ i : Fin 3, b (i + 1) * z (i + 1).castSucc ^ 2 + b (i + 2) * z (i + 2).castSucc ^ 2 -
        2 * d i * z (i + 1).castSucc * z (i + 2).castSucc = a i) ∧
      (∀ i : Fin 3, z 3 ^ 2 + b i * z i.castSucc ^ 2 - 2 * z i.castSucc * z 3 = c i) :=
  ⟨fun i ↦ by simpa only [cyclicNext_def, cyclicPrev_def] using (h.1 i).symm,
    fun i ↦ (h.2 i).symm⟩

/-- Every solution `z` of `SatisfiesIncidence a c b d z` satisfies
`(quadPoly a c b d i).eval (z i ^ 2) = 0` for all `i : Fin 4`. -/
theorem eval_quadPoly_eq_zero_of_satisfiesIncidence {a c b d : Fin 3 → ℝ} {z : Fin 4 → ℝ}
    (h : SatisfiesIncidence a c b d z) (i : Fin 4) :
    (quadPoly a c b d i).eval (z i ^ 2) = 0 := by
  rcases satisfiesIncidence_to_fin3_eqs h with ⟨h1, h2⟩
  rw [quadPoly_eval, show (z i ^ 2) ^ 2 = z i ^ 4 by ring]
  exact eval_quadPoly_eq_zero a c b d z h1 h2 i

/-- Under `∀ i, evalLinearSlope i a c b d ≠ 0`, any two solutions `z₁, z₂` of
`SatisfiesIncidence a c b d` have identical squared depths `z₁ i ^ 2 = z₂ i ^ 2`. -/
theorem sq_eq_of_satisfiesIncidence {a c b d : Fin 3 → ℝ} {z₁ z₂ : Fin 4 → ℝ}
    (hgen : ∀ i : Fin 4, evalLinearSlope i a c b d ≠ 0)
    (h1 : SatisfiesIncidence a c b d z₁) (h2 : SatisfiesIncidence a c b d z₂) (i : Fin 4) :
    z₁ i ^ 2 = z₂ i ^ 2 := by
  rcases satisfiesIncidence_to_fin3_eqs h1 with ⟨ha1, hc1⟩
  rcases satisfiesIncidence_to_fin3_eqs h2 with ⟨ha2, hc2⟩
  have hmul : evalLinearSlope i a c b d * (z₁ i ^ 2 - z₂ i ^ 2) = 0 := by
    linear_combination
      eval_linearElim_eq_zero a c b d z₁ ha1 hc1 i - eval_linearElim_eq_zero a c b d z₂ ha2 hc2 i
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (hgen i))

/-- Finite set of nonnegative real roots of `quadPoly a c b d i` (Step 3). -/
noncomputable def candidateDepthSqFinset (a c b d : Fin 3 → ℝ) (i : Fin 4) : Finset ℝ :=
  (quadPoly a c b d i).roots.toFinset.filter (0 ≤ ·)

/-- Definitional unfolding of `candidateDepthSqFinset`. -/
theorem candidateDepthSqFinset_def (a c b d : Fin 3 → ℝ) (i : Fin 4) :
    candidateDepthSqFinset a c b d i =
      (quadPoly a c b d i).roots.toFinset.filter (0 ≤ ·) := by rfl

/-- Every element of `candidateDepthSqFinset a c b d i` is nonnegative and a root of `quadPoly`. -/
theorem nonneg_and_eval_eq_zero_of_mem_candidateDepthSqFinset {a c b d : Fin 3 → ℝ} {i : Fin 4}
    {x : ℝ} (hx : x ∈ candidateDepthSqFinset a c b d i) :
    0 ≤ x ∧ (quadPoly a c b d i).eval x = 0 := by
  rw [candidateDepthSqFinset_def, Finset.mem_filter, Multiset.mem_toFinset,
    Polynomial.mem_roots'] at hx
  exact ⟨hx.2, hx.1.2⟩

/-- Characterization of `candidateDepthSqFinset a c b d i` when `quadPoly a c b d i ≠ 0`. -/
theorem mem_candidateDepthSqFinset_iff {a c b d : Fin 3 → ℝ} {i : Fin 4}
    (hq : quadPoly a c b d i ≠ 0) {x : ℝ} :
    x ∈ candidateDepthSqFinset a c b d i ↔ 0 ≤ x ∧ (quadPoly a c b d i).eval x = 0 := by
  rw [candidateDepthSqFinset_def, Finset.mem_filter, Multiset.mem_toFinset,
    Polynomial.mem_roots hq, Polynomial.IsRoot.def, and_comm]

/-- Each `candidateDepthSqFinset a c b d i` has cardinality at most `2`. -/
theorem candidateDepthSqFinset_card_le_two (a c b d : Fin 3 → ℝ) (i : Fin 4) :
    (candidateDepthSqFinset a c b d i).card ≤ 2 := by
  rw [candidateDepthSqFinset_def]
  exact ((Finset.card_filter_le _ _).trans (Multiset.toFinset_card_le _)).trans
    ((Polynomial.card_roots' _).trans (quadPoly_natDegree_le_two a c b d i))

/-- Quadratic-formula characterization of roots of `quadPoly a c b d i` when
`c₂ = evalCoeff i 2 a c b d ≠ 0` and the discriminant `c₁² - 4 c₂ c₀` is nonnegative. -/
theorem quadPoly_eval_eq_zero_iff_discrim {a c b d : Fin 3 → ℝ} {i : Fin 4}
    (hc2 : evalCoeff i 2 a c b d ≠ 0)
    (hΔ : 0 ≤ evalCoeff i 1 a c b d ^ 2 -
      4 * evalCoeff i 2 a c b d * evalCoeff i 0 a c b d) (x : ℝ) :
    (quadPoly a c b d i).eval x = 0 ↔
      let c2 := evalCoeff i 2 a c b d
      let c1 := evalCoeff i 1 a c b d
      let c0 := evalCoeff i 0 a c b d
      x = (-c1 + Real.sqrt (c1 ^ 2 - 4 * c2 * c0)) / (2 * c2) ∨
        x = (-c1 - Real.sqrt (c1 ^ 2 - 4 * c2 * c0)) / (2 * c2) := by
  rw [quadPoly_eval, sq]
  exact quadratic_eq_zero_iff hc2 (by rw [discrim, Real.mul_self_sqrt hΔ]) x

/-- Quadratic-formula characterization of `candidateDepthSqFinset a c b d i` when `c₂ ≠ 0` and the
discriminant is nonnegative. -/
theorem mem_candidateDepthSqFinset_iff_discrim {a c b d : Fin 3 → ℝ} {i : Fin 4}
    (hc2 : evalCoeff i 2 a c b d ≠ 0)
    (hΔ : 0 ≤ evalCoeff i 1 a c b d ^ 2 -
      4 * evalCoeff i 2 a c b d * evalCoeff i 0 a c b d) (x : ℝ) :
    x ∈ candidateDepthSqFinset a c b d i ↔
      let c2 := evalCoeff i 2 a c b d
      let c1 := evalCoeff i 1 a c b d
      let c0 := evalCoeff i 0 a c b d
      0 ≤ x ∧ (x = (-c1 + Real.sqrt (c1 ^ 2 - 4 * c2 * c0)) / (2 * c2) ∨
        x = (-c1 - Real.sqrt (c1 ^ 2 - 4 * c2 * c0)) / (2 * c2)) := by
  rw [mem_candidateDepthSqFinset_iff (quadPoly_ne_zero_of_coeff_two_ne_zero hc2),
    quadPoly_eval_eq_zero_iff_discrim hc2 hΔ]

/-- If the discriminant `c₁² - 4 c₂ c₀` is negative, `candidateDepthSqFinset a c b d i` is empty. -/
theorem candidateDepthSqFinset_eq_empty_of_discrim_neg {a c b d : Fin 3 → ℝ} {i : Fin 4}
    (hΔ : evalCoeff i 1 a c b d ^ 2 -
      4 * evalCoeff i 2 a c b d * evalCoeff i 0 a c b d < 0) :
    candidateDepthSqFinset a c b d i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx
  have hev := (nonneg_and_eval_eq_zero_of_mem_candidateDepthSqFinset hx).2
  rw [quadPoly_eval, sq] at hev
  refine quadratic_ne_zero_of_discrim_ne_sq (fun s hs ↦ ?_) x hev
  have hsq := sq_nonneg s; rw [discrim] at hs; linarith

/-! ### 2. Sign assignment and the 16 candidate depth tuples (Step 4) -/

/-- Signed rotated-canvas depth `zᵢ = ±√α` matching the sign of `⟪pOrig i, pOrig 3⟫`
(giving `+√α` when `i = 3`). -/
noncomputable def signedDepth (pOrig : Fin 4 → Euc3) (i : Fin 4) (α : ℝ) : ℝ :=
  (if 0 ≤ ⟪pOrig i, pOrig 3⟫ then (1 : ℝ) else -1) * Real.sqrt α

/-- Definitional unfolding of `signedDepth`. -/
theorem signedDepth_def (pOrig : Fin 4 → Euc3) (i : Fin 4) (α : ℝ) :
    signedDepth pOrig i α =
      (if 0 ≤ ⟪pOrig i, pOrig 3⟫ then (1 : ℝ) else -1) * Real.sqrt α := by rfl

/-- Squaring `signedDepth pOrig i α` recovers `α` whenever `0 ≤ α`. -/
theorem signedDepth_sq (pOrig : Fin 4 → Euc3) (i : Fin 4) {α : ℝ} (hα : 0 ≤ α) :
    signedDepth pOrig i α ^ 2 = α := by
  rw [signedDepth_def]; split_ifs
  · rw [one_mul, Real.sq_sqrt hα]
  · rw [neg_one_mul, neg_sq, Real.sq_sqrt hα]

/-- For `i = 3`, `signedDepth pOrig 3 α = Real.sqrt α`. -/
theorem signedDepth_three (pOrig : Fin 4 → Euc3) (α : ℝ) :
    signedDepth pOrig 3 α = Real.sqrt α := by
  have hpos : 0 ≤ ⟪pOrig 3, pOrig 3⟫ := real_inner_self_nonneg
  rw [signedDepth_def, ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), one_mul]

/-- If `⟪pOrig i, pOrig 3⟫ * z > 0`, then `signedDepth pOrig i (z ^ 2) = z`. -/
theorem signedDepth_of_mul_pos {pOrig : Fin 4 → Euc3} {i : Fin 4} {z : ℝ}
    (hz : 0 < ⟪pOrig i, pOrig 3⟫ * z) : signedDepth pOrig i (z ^ 2) = z := by
  rw [signedDepth_def, Real.sqrt_sq_eq_abs]
  rcases lt_trichotomy ⟪pOrig i, pOrig 3⟫ 0 with hneg | hzero | hpos
  · have hz_neg : z < 0 := neg_of_mul_pos_right hz hneg.le
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hneg)), abs_of_nonpos hz_neg.le]; ring
  · rw [hzero, zero_mul] at hz; exact absurd hz (lt_irrefl 0)
  · have hz_pos : 0 < z := pos_of_mul_pos_right hz hpos.le
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos.le h), abs_of_nonneg hz_pos.le, one_mul]

/-- Finite set of up to `16` candidate rotated-canvas depth quadruples `(z₀, z₁, z₂, z₃)`
produced by Step 4 of Section 3. -/
noncomputable def candidateDepthTuplesFinset (P pOrig : Fin 4 → Euc3) : Finset (Fin 4 → ℝ) :=
  Fintype.piFinset fun i ↦
    (candidateDepthSqFinset (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) i).image
      (signedDepth pOrig i)

/-- Definitional unfolding of `candidateDepthTuplesFinset`. -/
theorem candidateDepthTuplesFinset_def (P pOrig : Fin 4 → Euc3) :
    candidateDepthTuplesFinset P pOrig =
      Fintype.piFinset fun i ↦
        (candidateDepthSqFinset (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) i).image
          (signedDepth pOrig i) := by rfl

/-- Membership characterization for `candidateDepthTuplesFinset P pOrig`. -/
theorem mem_candidateDepthTuplesFinset_iff {P pOrig : Fin 4 → Euc3} {z : Fin 4 → ℝ} :
    z ∈ candidateDepthTuplesFinset P pOrig ↔
      ∃ α : Fin 4 → ℝ,
        (∀ i : Fin 4,
          α i ∈ candidateDepthSqFinset (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) i) ∧
        z = fun i ↦ signedDepth pOrig i (α i) := by
  rw [candidateDepthTuplesFinset_def, Fintype.mem_piFinset]; simp only [Finset.mem_image]
  constructor
  · intro h; choose α hα using h; exact ⟨α, fun i ↦ (hα i).1, funext fun i ↦ (hα i).2.symm⟩
  · rintro ⟨α, hα, rfl⟩ i; exact ⟨α i, hα i, rfl⟩

/-- The candidate set `candidateDepthTuplesFinset P pOrig` has cardinality at most `16`. -/
theorem candidateDepthTuplesFinset_card_le (P pOrig : Fin 4 → Euc3) :
    (candidateDepthTuplesFinset P pOrig).card ≤ 16 := by
  rw [candidateDepthTuplesFinset_def, Fintype.card_piFinset]
  exact (Finset.prod_le_prod fun i _ ↦
    (Finset.card_image_le).trans (candidateDepthSqFinset_card_le_two _ _ _ _ i)).trans
    (by norm_num)

/-! ### 3. Incidence error and squared-distance discrepancy (Step 5 & Remark 6.3) -/

/-- Total absolute residual of the six quadratic incidence equations (3)
(Step 5 of Section 3 and Remark 6.3). -/
noncomputable def incidenceError (a c b d : Fin 3 → ℝ) (z : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 3,
    (|b (cyclicNext i) * z (cyclicNext i).castSucc ^ 2 +
        b (cyclicPrev i) * z (cyclicPrev i).castSucc ^ 2 -
        2 * d i * z (cyclicNext i).castSucc * z (cyclicPrev i).castSucc - a i| +
     |z 3 ^ 2 + b i * z i.castSucc ^ 2 - 2 * z i.castSucc * z 3 - c i|)

/-- Definitional unfolding of `incidenceError`. -/
theorem incidenceError_def (a c b d : Fin 3 → ℝ) (z : Fin 4 → ℝ) :
    incidenceError a c b d z =
      ∑ i : Fin 3,
        (|b (cyclicNext i) * z (cyclicNext i).castSucc ^ 2 +
            b (cyclicPrev i) * z (cyclicPrev i).castSucc ^ 2 -
            2 * d i * z (cyclicNext i).castSucc * z (cyclicPrev i).castSucc - a i| +
         |z 3 ^ 2 + b i * z i.castSucc ^ 2 - 2 * z i.castSucc * z 3 - c i|) := by rfl

/-- The incidence error `incidenceError a c b d z` is always nonnegative. -/
theorem incidenceError_nonneg (a c b d : Fin 3 → ℝ) (z : Fin 4 → ℝ) :
    0 ≤ incidenceError a c b d z := by
  rw [incidenceError_def]
  exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- `incidenceError a c b d z = 0` holds if and only if `SatisfiesIncidence a c b d z`. -/
theorem incidenceError_eq_zero_iff (a c b d : Fin 3 → ℝ) (z : Fin 4 → ℝ) :
    incidenceError a c b d z = 0 ↔ SatisfiesIncidence a c b d z := by
  rw [incidenceError_def, satisfiesIncidence_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))]
  simp only [Finset.mem_univ, true_implies]
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩,
    fun ⟨h1, h2⟩ i ↦ by rw [← h1 i, ← h2 i, sub_self, sub_self, abs_zero, add_zero]⟩
  · exact (sub_eq_zero.mp (abs_eq_zero.mp
      ((add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp (h i)).1)).symm
  · exact (sub_eq_zero.mp (abs_eq_zero.mp
      ((add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).mp (h i)).2)).symm

/-- Simultaneous sign negation of `z` preserves `incidenceError`. -/
theorem incidenceError_neg (a c b d : Fin 3 → ℝ) (z : Fin 4 → ℝ) :
    incidenceError a c b d (-z) = incidenceError a c b d z := by
  simp only [incidenceError_def, Pi.neg_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 2 <;> ring

private lemma norm_sub_smul_sq_inner (z₁ z₂ : ℝ) (p₁ p₂ : Euc3) :
    ‖z₁ • p₁ - z₂ • p₂‖ ^ 2 =
      z₁ ^ 2 * ⟪p₁, p₁⟫ + z₂ ^ 2 * ⟪p₂, p₂⟫ - 2 * (z₁ * z₂) * ⟪p₁, p₂⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm p₂ p₁]
  ring

private lemma norm_sub_originalCanvasDepth_cyclic {pOrig : Fin 4 → Euc3}
    (hno : ∀ k : Fin 4, ⟪pOrig k, pOrig 3⟫ ≠ 0) (z : Fin 4 → ℝ) (i : Fin 3) :
    let w := originalCanvasDepth pOrig z
    let j := (cyclicNext i).castSucc
    let k := (cyclicPrev i).castSucc
    ‖w j • pOrig j - w k • pOrig k‖ ^ 2 =
      canvasB pOrig (cyclicNext i) * z j ^ 2 + canvasB pOrig (cyclicPrev i) * z k ^ 2 -
        2 * canvasD pOrig i * z j * z k := by
  intro w j k
  have hnsq : ‖pOrig 3‖ ^ 2 = ⟪pOrig 3, pOrig 3⟫ := (real_inner_self_eq_norm_sq _).symm
  rw [norm_sub_smul_sq_inner, canvasB_def, canvasB_def, canvasD_def, lineRatioB_def,
    lineRatioB_def, lineRatioD_def]
  simp only [w, originalCanvasDepth_def]; dsimp only [j, k]; rw [← hnsq]
  field_simp [hno (cyclicNext i).castSucc, hno (cyclicPrev i).castSucc]

private lemma norm_sub_originalCanvasDepth_apex {pOrig : Fin 4 → Euc3}
    (hno : ∀ k : Fin 4, ⟪pOrig k, pOrig 3⟫ ≠ 0) (z : Fin 4 → ℝ) (i : Fin 3) :
    let w := originalCanvasDepth pOrig z
    ‖w i.castSucc • pOrig i.castSucc - w 3 • pOrig 3‖ ^ 2 =
      z 3 ^ 2 + canvasB pOrig i * z i.castSucc ^ 2 - 2 * z i.castSucc * z 3 := by
  intro w
  have hnsq : ‖pOrig 3‖ ^ 2 = ⟪pOrig 3, pOrig 3⟫ := (real_inner_self_eq_norm_sq _).symm
  have hn3 : ‖pOrig 3‖ ≠ 0 := fun h0 ↦ hno 3 (by rw [← hnsq, h0]; ring)
  rw [norm_sub_smul_sq_inner, canvasB_def, lineRatioB_def]
  simp only [w, originalCanvasDepth_def]; rw [← hnsq]
  field_simp [hno i.castSucc, hno 3, hn3]; ring

/-- Remark 6.3 (cyclic-sum form): `incidenceError` equals the sum over the six
edges of the absolute differences between the squared distances of the selected ray points
`originalCanvasDepth pOrig z i • pOrig i` and the given 3D points `P i`. -/
theorem incidenceError_eq_abs_dist_sq_diff (P pOrig : Fin 4 → Euc3)
    (hno : ∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0) (z : Fin 4 → ℝ) :
    let zOrig := originalCanvasDepth pOrig z
    incidenceError (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) z =
      ∑ i : Fin 3,
        (|‖zOrig (cyclicNext i).castSucc • pOrig (cyclicNext i).castSucc -
            zOrig (cyclicPrev i).castSucc • pOrig (cyclicPrev i).castSucc‖ ^ 2 -
          ‖P (cyclicNext i).castSucc - P (cyclicPrev i).castSucc‖ ^ 2| +
         |‖zOrig i.castSucc • pOrig i.castSucc - zOrig 3 • pOrig 3‖ ^ 2 -
          ‖P i.castSucc - P 3‖ ^ 2|) := by
  intro zOrig; rw [incidenceError_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← norm_sub_originalCanvasDepth_cyclic hno z i,
    ← norm_sub_originalCanvasDepth_apex hno z i, ptsA_def, ptsC_def]

/-- Remark 6.3 (all-pairs form): `incidenceError` equals the sum over all six
pairs `i < j` in `Fin 4` of `|‖zOrig i • pOrig i - zOrig j • pOrig j‖² - ‖P i - P j‖²|`. -/
theorem incidenceError_eq_sum_lt_abs_dist_sq_diff (P pOrig : Fin 4 → Euc3)
    (hno : ∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0) (z : Fin 4 → ℝ) :
    let zOrig := originalCanvasDepth pOrig z
    incidenceError (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) z =
      ∑ i : Fin 4, ∑ j ∈ Finset.Ioi i,
        |‖zOrig i • pOrig i - zOrig j • pOrig j‖ ^ 2 - ‖P i - P j‖ ^ 2| := by
  intro zOrig
  rw [incidenceError_eq_abs_dist_sq_diff P pOrig hno z, Fin.sum_univ_three, Fin.sum_univ_four,
    show Finset.Ioi (0 : Fin 4) = {1, 2, 3} from by decide,
    show Finset.Ioi (1 : Fin 4) = {2, 3} from by decide,
    show Finset.Ioi (2 : Fin 4) = {3} from by decide,
    show Finset.Ioi (3 : Fin 4) = ∅ from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton, Finset.sum_empty]
  simp only [cyclicNext_zero, cyclicNext_one, cyclicNext_two,
    cyclicPrev_zero, cyclicPrev_one, cyclicPrev_two]
  rw [show (0 : Fin 3).castSucc = 0 from rfl, show (1 : Fin 3).castSucc = 1 from rfl,
    show (2 : Fin 3).castSucc = 2 from rfl,
    norm_sub_rev (zOrig 2 • pOrig 2) (zOrig 0 • pOrig 0), norm_sub_rev (P 2) (P 0)]; ring

/-- Remark 6.3 for normalized canvas points `p` (`IsOnCanvas (p i)` and
`p 3 = opticalAxis`): `incidenceError` equals the sum over `i < j` of
`|‖z i • p i - z j • p j‖² - ‖P i - P j‖²|`. -/
theorem incidenceError_eq_abs_dist_sq_diff_normalized (P p : Fin 4 → Euc3)
    (hp : ∀ i : Fin 4, IsOnCanvas (p i)) (hp3 : p 3 = opticalAxis) (z : Fin 4 → ℝ) :
    incidenceError (ptsA P) (ptsC P) (canvasB p) (canvasD p) z =
      ∑ i : Fin 4, ∑ j ∈ Finset.Ioi i,
        |‖z i • p i - z j • p j‖ ^ 2 - ‖P i - P j‖ ^ 2| := by
  have hno : ∀ i : Fin 4, ⟪p i, p 3⟫ ≠ 0 := fun i ↦ by
    rw [hp3, (hp i).inner_opticalAxis]; exact one_ne_zero
  have horig : ∀ i : Fin 4, originalCanvasDepth p z i = z i := fun i ↦ by
    rw [originalCanvasDepth_def, hp3, norm_opticalAxis, (hp i).inner_opticalAxis, div_one, one_mul]
  simpa only [horig] using incidenceError_eq_sum_lt_abs_dist_sq_diff P p hno z

/-! ### 4. Correctness of the algorithm (Step 6 & Corollary 5.4) -/

/-- Corollary 5.4: Given 3D points `P`, `z = 1` canvas points `pOrig`
non-orthogonal to `pOrig 3`, a rigid transformation `T` placing each `T (P i)` on the positive ray
through `pOrig i` (`(T (P i)) 2 > 0`), and `∀ i, evalLinearSlope i a c b d ≠ 0`:
1. `candidateDepthTuplesFinset P pOrig` has cardinality at most `16`;
2. there exists a unique `zbar ∈ candidateDepthTuplesFinset P pOrig` with
   `incidenceError a c b d zbar = 0`, and every other candidate `w` satisfies `0 < incidenceError`;
3. `zOrig := originalCanvasDepth pOrig zbar` satisfies `zOrig i > 0` and
   `T (P i) = zOrig i • pOrig i` (uniquely). -/
theorem algorithm_recovers_depths (P pOrig : Fin 4 → Euc3)
    (hpOrig : ∀ i : Fin 4, IsOnCanvas (pOrig i))
    (hno : ∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0)
    (T : Euc3 ≃ᵃⁱ[ℝ] Euc3)
    (hTmem : ∀ i : Fin 4, ∃ lam : ℝ, T (P i) = lam • pOrig i)
    (hfront : ∀ i : Fin 4, 0 < (T (P i)) 2)
    (hgen : ∀ i : Fin 4,
      evalLinearSlope i (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) ≠ 0) :
    let a := ptsA P
    let c := ptsC P
    let b := canvasB pOrig
    let d := canvasD pOrig
    let cand := candidateDepthTuplesFinset P pOrig
    cand.card ≤ 16 ∧
      ∃ zbar ∈ cand,
        incidenceError a c b d zbar = 0 ∧
        (∀ w ∈ cand, w ≠ zbar → 0 < incidenceError a c b d w) ∧
        (∀ i : Fin 4, 0 < originalCanvasDepth pOrig zbar i) ∧
        (∀ i : Fin 4, T (P i) = originalCanvasDepth pOrig zbar i • pOrig i) ∧
        (∀ (i : Fin 4) (lam : ℝ),
          T (P i) = lam • pOrig i → lam = originalCanvasDepth pOrig zbar i) := by
  intro a c b d cand
  refine ⟨candidateDepthTuplesFinset_card_le P pOrig, ?_⟩
  let L : Fin 4 → ℙ ℝ Euc3 := fun i ↦ Projectivization.mk ℝ (pOrig i) (hpOrig i).ne_zero
  have hnoL : IsNonOrthogonalLines L := fun i ↦
    (nonOrthogonalLine_mk_iff (hpOrig i).ne_zero (hpOrig 3).ne_zero).mpr (hno i)
  have hTne : ∀ i : Fin 4, T (P i) ≠ 0 := fun i h0 ↦ by
    have hpos := hfront i; simp [h0] at hpos
  have hTmemL : ∀ i : Fin 4, T (P i) ∈ (L i).submodule := fun i ↦ by
    rcases hTmem i with ⟨lam, hlam⟩
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℝ (pOrig i) (hpOrig i).ne_zero
    rw [(L i).submodule_eq, Submodule.mem_span_singleton]
    refine ⟨lam * (u : ℝ)⁻¹, ?_⟩
    have hu' : (u : ℝ) • pOrig i = (L i).rep := hu
    rw [← hu', smul_smul, mul_assoc, inv_mul_cancel₀ u.ne_zero, mul_one, hlam]
  obtain ⟨R, hR3⟩ := exists_oriented_rotation_opticalAxis (pOrig 3) (hpOrig 3).ne_zero
  rcases hTmem 3 with ⟨lam3, hT3⟩
  have ⟨hR3_line, hz3_pos⟩ :=
    rotated_depth_three_pos_of_front (hpOrig 3) T hT3 (hfront 3) R hR3
  let zbar : Fin 4 → ℝ := fun i ↦ (R (T (P i))) 2
  have hrot := rotated_depths_satisfiesIncidence P L hnoL T hTne hTmemL R hR3_line
  have hinc : SatisfiesIncidence a c b d zbar := by
    have hb : linesB L = b :=
      funext fun i ↦ (canvasB_eq_linesB pOrig (fun k ↦ (hpOrig k).ne_zero) i).symm
    have hd : linesD L = d :=
      funext fun i ↦ (canvasD_eq_linesD pOrig (fun k ↦ (hpOrig k).ne_zero) i).symm
    simpa only [hb, hd] using hrot.2.2
  have hsign : ∀ i : Fin 4, signedDepth pOrig i (zbar i ^ 2) = zbar i := fun i ↦
    signedDepth_of_mul_pos
      (rotated_depth_sign_eq P pOrig hpOrig hno T hTmem hfront R hR3_line hz3_pos i)
  have hzbar_mem : zbar ∈ cand := by
    rw [mem_candidateDepthTuplesFinset_iff]
    refine ⟨fun i ↦ zbar i ^ 2, fun i ↦ ?_, funext fun i ↦ (hsign i).symm⟩
    rw [mem_candidateDepthSqFinset_iff (quadPoly_ne_zero_of_linearSlope_ne_zero (hgen i))]
    exact ⟨sq_nonneg _, eval_quadPoly_eq_zero_of_satisfiesIncidence hinc i⟩
  have hspec := originalCanvasDepth_spec P pOrig hpOrig hno T hTmem (hfront 3) R hR3_line hz3_pos
  refine ⟨zbar, hzbar_mem, (incidenceError_eq_zero_iff a c b d zbar).mpr hinc, ?_, ?_, hspec.1, ?_⟩
  · intro w hw hne
    refine lt_of_le_of_ne (incidenceError_nonneg a c b d w) fun herr0 ↦ ?_
    have hw_inc : SatisfiesIncidence a c b d w :=
      (incidenceError_eq_zero_iff a c b d w).mp herr0.symm
    rw [mem_candidateDepthTuplesFinset_iff] at hw; rcases hw with ⟨α, hα, rfl⟩
    apply hne; funext i
    have hsq_eq := sq_eq_of_satisfiesIncidence hgen hw_inc hinc i
    rw [signedDepth_sq pOrig i
      (nonneg_and_eval_eq_zero_of_mem_candidateDepthSqFinset (hα i)).1] at hsq_eq
    rw [hsq_eq, hsign i]
  · intro i; rw [← hspec.2 i]; exact hfront i
  · intro i lam hlam
    have h2 := congrArg (fun v : Euc3 ↦ v 2) hlam
    change (T (P i)) 2 = lam * pOrig i 2 at h2
    rw [(hpOrig i : pOrig i 2 = 1), mul_one, hspec.2 i] at h2; exact h2.symm

/-- Converse realizability (Remark 6.3 & Proposition 4.1):
any depth tuple `z` with `incidenceError (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) z = 0`
induces original-canvas points `zOrig i • pOrig i` congruent to `P` via a rigid transformation. -/
theorem exists_rigid_of_incidenceError_eq_zero (P pOrig : Fin 4 → Euc3)
    (hno : ∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0) (z : Fin 4 → ℝ)
    (herr : incidenceError (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) z = 0) :
    let zOrig := originalCanvasDepth pOrig z
    ∃ T : Euc3 ≃ᵃⁱ[ℝ] Euc3, ∀ i : Fin 4, T (P i) = zOrig i • pOrig i := by
  intro zOrig; have hsum := herr
  rw [incidenceError_eq_sum_lt_abs_dist_sq_diff P pOrig hno z] at hsum
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg
    fun _ _ ↦ abs_nonneg _)).mp hsum
  have hlt : ∀ i : Fin 4, ∀ j ∈ Finset.Ioi i,
      |‖zOrig i • pOrig i - zOrig j • pOrig j‖ ^ 2 - ‖P i - P j‖ ^ 2| = 0 := fun i j hj ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp (h1 i (Finset.mem_univ i)) j hj
  refine tetrahedron_determined_up_to_rigid_of_dist_sq_eq _ _ fun i j ↦ ?_
  simp only [dist_eq_norm]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (sub_eq_zero.mp (abs_eq_zero.mp (hlt i j (Finset.mem_Ioi.mpr hij)))).symm
  · simp
  · have habs := hlt j i (Finset.mem_Ioi.mpr hij)
    rw [norm_sub_rev (zOrig j • pOrig j) (zOrig i • pOrig i), norm_sub_rev (P j) (P i)] at habs
    exact (sub_eq_zero.mp (abs_eq_zero.mp habs)).symm

/-- Early configuration rejection (Remark 6.3): under the hypotheses of
`algorithm_recovers_depths`, if every candidate in `candidateDepthTuplesFinset P pOrig` has
strictly positive `incidenceError`, then no rigid transformation aligns `P` onto the positive rays
along `pOrig`. -/
theorem not_exists_rigid_pos_of_forall_incidenceError_pos (P pOrig : Fin 4 → Euc3)
    (hpOrig : ∀ i : Fin 4, IsOnCanvas (pOrig i))
    (hno : ∀ i : Fin 4, ⟪pOrig i, pOrig 3⟫ ≠ 0)
    (hgen : ∀ i : Fin 4,
      evalLinearSlope i (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) ≠ 0)
    (hpos : ∀ w ∈ candidateDepthTuplesFinset P pOrig,
      0 < incidenceError (ptsA P) (ptsC P) (canvasB pOrig) (canvasD pOrig) w) :
    ¬ ∃ T : Euc3 ≃ᵃⁱ[ℝ] Euc3,
      (∀ i : Fin 4, ∃ lam : ℝ, T (P i) = lam • pOrig i) ∧ (∀ i : Fin 4, 0 < (T (P i)) 2) := by
  rintro ⟨T, hTmem, hfront⟩
  obtain ⟨_, zbar, hmem, _⟩ := algorithm_recovers_depths P pOrig hpOrig hno T hTmem hfront hgen
  linarith [hpos zbar hmem]

end Papers.arxiv_2501_13058
