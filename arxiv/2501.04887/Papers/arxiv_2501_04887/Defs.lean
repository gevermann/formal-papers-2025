module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zi Li Lim, "Uniform nonlinear Szemer\'{e}di
   theorem for corners in finite fields", arXiv:2501.04887v1, https://arxiv.org/abs/2501.04887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.RatFuncSum
public import PaperLib.Dynamics.NilfactorGowers.SubgroupBoxNorm
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Core Definitions for Uniform Nonlinear Szemerédi Theorem for Corners

This module establishes the foundational definitions and basic algebraic/analytic identities for
formalizing Zi Li Lim's uniform nonlinear Szemerédi theorem for corners over finite fields:

- Integer polynomial fraction representations `ratNum`, `ratDen` of rational functions
  `P ∈ RatFunc ℚ`, prime-field non-pole loci `ratNonPole`, and evaluations `ratEval`.
- Counting-measure `l²` norm `l2Norm`, uniform-measure `L²`/`L⁴` norms `L2Norm`/`L⁴Norm`,
  pointwise `1`-boundedness `IsOneBounded`, two-dimensional discrete Fourier transform `fourier2`,
  multiplicative difference operator `diffOp`, directional Gowers norms `u2Vert`, `u2Horiz`,
  `u1Horiz`, and the corner counting operator `cornerOp` and main term `cornerMainTerm`.
- The 16-variable Roth variety for corners `rothVarietyFinset` and its point count
  `rothVarietyCard`.
-/

@[expose] public section

namespace Papers.arxiv_2501_04887

open Finset
open scoped BigOperators Polynomial

/-! ### 1. Rational functions over `ℚ` and prime-field reductions -/

section RationalFunctions

/-- Common denominator of all rational coefficients of `P.num` and `P.denom`. -/
noncomputable def ratClearDenom (P : RatFunc ℚ) : ℕ :=
  (P.num.support.lcm fun i ↦ (P.num.coeff i).den).lcm
    (P.denom.support.lcm fun j ↦ (P.denom.coeff j).den)

/-- Positivity of `ratClearDenom P`. -/
theorem ratClearDenom_pos (P : RatFunc ℚ) : 0 < ratClearDenom P := by
  classical
  refine Nat.pos_of_ne_zero (Nat.lcm_ne_zero ?_ ?_) <;>
    exact Finset.lcm_ne_zero_iff.mpr fun i _ ↦ Rat.den_nz _

/-- Integer polynomial obtained by multiplying `q : ℚ[X]` by `M : ℕ` when all coefficient
denominators divide `M`. -/
noncomputable def clearPolyCoeffs (M : ℕ) (q : ℚ[X]) : ℤ[X] :=
  ∑ i ∈ q.support, Polynomial.monomial i (((M / (q.coeff i).den : ℕ) : ℤ) * (q.coeff i).num)

private lemma map_clearPolyCoeffs {M : ℕ} (q : ℚ[X])
    (hdvd : ∀ i ∈ q.support, (q.coeff i).den ∣ M) :
    (clearPolyCoeffs M q).map (Int.castRingHom ℚ) = Polynomial.C (M : ℚ) * q := by
  classical
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  simp only [clearPolyCoeffs, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finsupp.single_apply]
  by_cases hi : i ∈ q.support
  · rw [Finset.sum_eq_single i (fun j _ hne ↦ ite_eq_right fun h ↦ absurd h hne)
      (fun h ↦ absurd hi h)]
    simp only [ite_true, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
    have hd : (q.coeff i).den ∣ M := hdvd i hi
    have hden_ne : ((q.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
    rw [Nat.cast_div hd hden_ne]
    calc ((M : ℚ) / ((q.coeff i).den : ℚ)) * ((q.coeff i).num : ℚ)
        = (M : ℚ) * (((q.coeff i).num : ℚ) / ((q.coeff i).den : ℚ)) := by ring
      _ = (M : ℚ) * q.coeff i := by rw [Rat.num_div_den]
  · rw [Finset.sum_eq_zero (fun j hj ↦ ite_eq_right fun hji ↦ by subst hji; exact hi hj)]
    rw [Polynomial.notMem_support_iff.mp hi, mul_zero, map_zero]

/-- Integer numerator polynomial of `P : RatFunc ℚ` obtained by clearing rational denominators
of `P.num` and `P.denom` simultaneously. -/
noncomputable def ratNum (P : RatFunc ℚ) : ℤ[X] :=
  clearPolyCoeffs (ratClearDenom P) P.num

/-- Integer denominator polynomial of `P : RatFunc ℚ` obtained by clearing rational denominators
of `P.num` and `P.denom` simultaneously. -/
noncomputable def ratDen (P : RatFunc ℚ) : ℤ[X] :=
  clearPolyCoeffs (ratClearDenom P) P.denom

/-- Definitional expansion of `ratNum`. -/
theorem ratNum_def (P : RatFunc ℚ) :
    ratNum P = clearPolyCoeffs (ratClearDenom P) P.num := rfl

/-- Definitional expansion of `ratDen`. -/
theorem ratDen_def (P : RatFunc ℚ) :
    ratDen P = clearPolyCoeffs (ratClearDenom P) P.denom := rfl

/-- Base change of `ratNum P` to `ℚ[X]` equals `C (ratClearDenom P) * P.num`. -/
theorem map_ratNum_eq (P : RatFunc ℚ) :
    (ratNum P).map (Int.castRingHom ℚ) = Polynomial.C (ratClearDenom P : ℚ) * P.num := by
  refine map_clearPolyCoeffs P.num fun i hi ↦ ?_
  exact (Finset.dvd_lcm hi).trans (Nat.dvd_lcm_left _ _)

/-- Base change of `ratDen P` to `ℚ[X]` equals `C (ratClearDenom P) * P.denom`. -/
theorem map_ratDen_eq (P : RatFunc ℚ) :
    (ratDen P).map (Int.castRingHom ℚ) = Polynomial.C (ratClearDenom P : ℚ) * P.denom := by
  refine map_clearPolyCoeffs P.denom fun j hj ↦ ?_
  exact (Finset.dvd_lcm hj).trans (Nat.dvd_lcm_right _ _)

/-- The integer denominator `ratDen P` is nonzero. -/
theorem ratDen_ne_zero (P : RatFunc ℚ) : ratDen P ≠ 0 := by
  intro h0
  have hmap := map_ratDen_eq P
  rw [h0, Polynomial.map_zero] at hmap
  have hM : (ratClearDenom P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ratClearDenom_pos P).ne'
  have hc0 : Polynomial.C (ratClearDenom P : ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hM
  exact mul_ne_zero hc0 P.denom_ne_zero hmap.symm

/-- Representation `P = ratNum P / ratDen P` inside `RatFunc ℚ`. -/
theorem algebraMap_ratNum_div_ratDen (P : RatFunc ℚ) :
    algebraMap ℚ[X] (RatFunc ℚ) ((ratNum P).map (Int.castRingHom ℚ)) /
      algebraMap ℚ[X] (RatFunc ℚ) ((ratDen P).map (Int.castRingHom ℚ)) = P := by
  rw [map_ratNum_eq, map_ratDen_eq, map_mul, map_mul]
  have hM : algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C (ratClearDenom P : ℚ)) ≠ 0 := by
    rw [RatFunc.algebraMap_C]
    intro h0
    exact (Nat.cast_ne_zero.mpr (ratClearDenom_pos P).ne')
      (RatFunc.C_injective (h0.trans (map_zero RatFunc.C).symm))
  rw [mul_div_mul_left _ _ hM]
  exact P.num_div_denom

/-- If `P : RatFunc ℚ` is non-constant, then `ratNum P` and `ratDen P` are `ℚ`-linearly
independent upon base change to `ℚ[X]`. -/
theorem ratNum_ratDen_linearIndependent (P : RatFunc ℚ) (hP : ¬ ∃ c : ℚ, P = RatFunc.C c) :
    LinearIndependent ℚ
      ![(ratNum P).map (Int.castRingHom ℚ), (ratDen P).map (Int.castRingHom ℚ)] := by
  have hden_ne : (ratDen P).map (Int.castRingHom ℚ) ≠ 0 := by
    rw [map_ratDen_eq]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (ratClearDenom_pos P).ne'))
      P.denom_ne_zero
  rw [Polynomial.linearIndependent_two_iff_not_exists_C_mul_map (L := ℚ) hden_ne]
  intro c hc
  refine hP ⟨c, ?_⟩
  have hc' : (ratNum P).map (Int.castRingHom ℚ) =
      Polynomial.C c * (ratDen P).map (Int.castRingHom ℚ) := by
    simpa [Polynomial.map_id] using hc
  have hP_eq := algebraMap_ratNum_div_ratDen P
  rw [hc', map_mul, RatFunc.algebraMap_C] at hP_eq
  have hden_rf : algebraMap ℚ[X] (RatFunc ℚ) ((ratDen P).map (Int.castRingHom ℚ)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero hden_ne
  rw [mul_div_cancel_right₀ _ hden_rf] at hP_eq
  exact hP_eq.symm

private lemma algebraMap_rat_eq_C (q : ℚ) : algebraMap ℚ (RatFunc ℚ) q = RatFunc.C q := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ), Polynomial.algebraMap_eq,
    RatFunc.algebraMap_C]

/-- If `P, Q, 1` are `ℚ`-linearly independent in `RatFunc ℚ`, then `P` is non-constant. -/
theorem not_exists_C_of_linearIndependent {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) : ¬ ∃ c : ℚ, P = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have h0 : (![1, 0, -c] : Fin 3 → ℚ) 0 = 0 := by
    refine Fintype.linearIndependent_iff.mp hPQ ![1, 0, -c] ?_ 0
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def,
      algebraMap_rat_eq_C, hc, map_one, one_mul, map_zero, zero_mul, add_zero, map_neg,
      mul_one, add_neg_cancel]
  simp at h0

/-- If `P, Q, 1` are `ℚ`-linearly independent in `RatFunc ℚ`, then `Q` is non-constant. -/
theorem not_exists_C_snd_of_linearIndependent {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) : ¬ ∃ c : ℚ, Q = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have h1 : (![0, 1, -c] : Fin 3 → ℚ) 1 = 0 := by
    refine Fintype.linearIndependent_iff.mp hPQ ![0, 1, -c] ?_ 1
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def,
      algebraMap_rat_eq_C, hc, map_zero, zero_mul, zero_add, map_one, one_mul, map_neg,
      mul_one, add_neg_cancel]
  simp at h1

/-- If `P, Q, 1` are `ℚ`-linearly independent in `RatFunc ℚ`, then the cleared cross polynomials
`a*d, c*b, b*d` in `ℤ[X]` become `ℚ`-linearly independent in `ℚ[X]`. -/
theorem cleared_triple_linearIndependent {P Q : RatFunc ℚ}
    (hPQ : LinearIndependent ℚ ![P, Q, (1 : RatFunc ℚ)]) :
    LinearIndependent ℚ
      (fun i : Fin 3 ↦
        ((![ratNum P * ratDen Q, ratNum Q * ratDen P, ratDen P * ratDen Q] i).map
          (Int.castRingHom ℚ))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hdenP : algebraMap ℚ[X] (RatFunc ℚ) ((ratDen P).map (Int.castRingHom ℚ)) ≠ 0 := by
    apply RatFunc.algebraMap_ne_zero
    rw [map_ratDen_eq]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (ratClearDenom_pos P).ne'))
      P.denom_ne_zero
  have hdenQ : algebraMap ℚ[X] (RatFunc ℚ) ((ratDen Q).map (Int.castRingHom ℚ)) ≠ 0 := by
    apply RatFunc.algebraMap_ne_zero
    rw [map_ratDen_eq]
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (ratClearDenom_pos Q).ne'))
      Q.denom_ne_zero
  have hmap := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hg
  rw [Fin.sum_univ_three] at hmap
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Polynomial.map_mul,
    Polynomial.smul_eq_C_mul, map_add, map_mul, RatFunc.algebraMap_C, map_zero] at hmap
  have hdiv :
      (RatFunc.C (g 0) *
          (algebraMap ℚ[X] (RatFunc ℚ) ((ratNum P).map (Int.castRingHom ℚ)) *
            algebraMap ℚ[X] (RatFunc ℚ) ((ratDen Q).map (Int.castRingHom ℚ))) +
        RatFunc.C (g 1) *
          (algebraMap ℚ[X] (RatFunc ℚ) ((ratNum Q).map (Int.castRingHom ℚ)) *
            algebraMap ℚ[X] (RatFunc ℚ) ((ratDen P).map (Int.castRingHom ℚ))) +
        RatFunc.C (g 2) *
          (algebraMap ℚ[X] (RatFunc ℚ) ((ratDen P).map (Int.castRingHom ℚ)) *
            algebraMap ℚ[X] (RatFunc ℚ) ((ratDen Q).map (Int.castRingHom ℚ)))) /
        (algebraMap ℚ[X] (RatFunc ℚ) ((ratDen P).map (Int.castRingHom ℚ)) *
          algebraMap ℚ[X] (RatFunc ℚ) ((ratDen Q).map (Int.castRingHom ℚ))) = 0 := by
    rw [hmap, zero_div]
  refine Fintype.linearIndependent_iff.mp hPQ g ?_
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Algebra.smul_def,
    algebraMap_rat_eq_C, mul_one]
  have hP_eq := algebraMap_ratNum_div_ratDen P
  have hQ_eq := algebraMap_ratNum_div_ratDen Q
  rw [← hP_eq, ← hQ_eq, ← hdiv]
  field_simp [hdenP, hdenQ]

/-- Reduction of `ratNum P` modulo `p`. -/
noncomputable def ratModNum (P : RatFunc ℚ) (p : ℕ) : (ZMod p)[X] :=
  (ratNum P).map (Int.castRingHom (ZMod p))

/-- Reduction of `ratDen P` modulo `p`. -/
noncomputable def ratModDen (P : RatFunc ℚ) (p : ℕ) : (ZMod p)[X] :=
  (ratDen P).map (Int.castRingHom (ZMod p))

/-- Definitional expansion of `ratModNum`. -/
theorem ratModNum_def (P : RatFunc ℚ) (p : ℕ) :
    ratModNum P p = (ratNum P).map (Int.castRingHom (ZMod p)) := rfl

/-- Definitional expansion of `ratModDen`. -/
theorem ratModDen_def (P : RatFunc ℚ) (p : ℕ) :
    ratModDen P p = (ratDen P).map (Int.castRingHom (ZMod p)) := rfl

/-- Non-pole predicate `ratDen P (y) ≠ 0` in `ZMod p`. -/
noncomputable def ratNonPole (P : RatFunc ℚ) (p : ℕ) (y : ZMod p) : Prop :=
  (ratModDen P p).eval y ≠ 0

/-- Definitional characterization of `ratNonPole`. -/
@[grind =]
theorem ratNonPole_iff (P : RatFunc ℚ) (p : ℕ) (y : ZMod p) :
    ratNonPole P p y ↔ (ratModDen P p).eval y ≠ 0 := Iff.rfl

/-- Decidability of `ratNonPole` over `ZMod p`. -/
noncomputable instance instDecidableRatNonPole (P : RatFunc ℚ) (p : ℕ) (y : ZMod p) :
    Decidable (ratNonPole P p y) :=
  inferInstanceAs (Decidable ((ratModDen P p).eval y ≠ 0))

/-- Evaluation of `P : RatFunc ℚ` at `y : ZMod p` as
`(ratModNum P p).eval y / (ratModDen P p).eval y`. -/
noncomputable def ratEval (P : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (y : ZMod p) : ZMod p :=
  (ratModNum P p).eval y / (ratModDen P p).eval y

/-- Definitional expansion of `ratEval`. -/
theorem ratEval_def (P : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (y : ZMod p) :
    ratEval P p y = (ratModNum P p).eval y / (ratModDen P p).eval y := rfl

/-- Finite set of common non-poles of `P` and `Q` in `ZMod p`. -/
noncomputable def nonPoleFinset (P Q : RatFunc ℚ) (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.filter fun y ↦ ratNonPole P p y ∧ ratNonPole Q p y

/-- Membership characterization for `nonPoleFinset`. -/
@[simp, grind =]
theorem mem_nonPoleFinset_iff (P Q : RatFunc ℚ) (p : ℕ) [NeZero p] (y : ZMod p) :
    y ∈ nonPoleFinset P Q p ↔ ratNonPole P p y ∧ ratNonPole Q p y := by
  simp [nonPoleFinset]

end RationalFunctions

/-! ### 2. Analytic norms, Fourier transform, difference operator, and Gowers norms -/

section AnalyticDefs

/-- Counting-measure `l²` norm `‖f‖_{l²} = (∑ x, ‖f x‖²)^{1/2}`. -/
noncomputable def l2Norm {α : Type*} [Fintype α] (f : α → ℂ) : ℝ :=
  Real.sqrt (∑ x : α, ‖f x‖ ^ 2)

/-- Definitional expansion of `l2Norm`. -/
theorem l2Norm_def {α : Type*} [Fintype α] (f : α → ℂ) :
    l2Norm f = Real.sqrt (∑ x : α, ‖f x‖ ^ 2) := rfl

/-- Nonnegativity of `l2Norm`. -/
theorem l2Norm_nonneg {α : Type*} [Fintype α] (f : α → ℂ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

/-- Squared `l2Norm`. -/
@[simp, grind =]
theorem l2Norm_sq {α : Type*} [Fintype α] (f : α → ℂ) :
    l2Norm f ^ 2 = ∑ x : α, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Uniform-measure `L²` norm `‖f‖₂ = (𝔼 x, ‖f x‖²)^{1/2}`. -/
noncomputable def L2Norm {α : Type*} [Fintype α] (f : α → ℂ) : ℝ :=
  Real.sqrt (𝔼 x : α, ‖f x‖ ^ 2)

/-- Definitional expansion of `L2Norm`. -/
theorem L2Norm_def {α : Type*} [Fintype α] (f : α → ℂ) :
    L2Norm f = Real.sqrt (𝔼 x : α, ‖f x‖ ^ 2) := rfl

/-- Nonnegativity of `L2Norm`. -/
theorem L2Norm_nonneg {α : Type*} [Fintype α] (f : α → ℂ) : 0 ≤ L2Norm f :=
  Real.sqrt_nonneg _

/-- Squared `L2Norm`. -/
@[simp, grind =]
theorem L2Norm_sq {α : Type*} [Fintype α] (f : α → ℂ) :
    L2Norm f ^ 2 = 𝔼 x : α, ‖f x‖ ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)

/-- Uniform-measure `L⁴` norm `‖f‖₄ = (𝔼 x, ‖f x‖⁴)^{1/4}`. -/
noncomputable def L4Norm {α : Type*} [Fintype α] (f : α → ℂ) : ℝ :=
  (𝔼 x : α, ‖f x‖ ^ 4) ^ ((1 : ℝ) / 4)

/-- Definitional expansion of `L4Norm`. -/
theorem L4Norm_def {α : Type*} [Fintype α] (f : α → ℂ) :
    L4Norm f = (𝔼 x : α, ‖f x‖ ^ 4) ^ ((1 : ℝ) / 4) := rfl

/-- Nonnegativity of `L4Norm`. -/
theorem L4Norm_nonneg {α : Type*} [Fintype α] (f : α → ℂ) : 0 ≤ L4Norm f :=
  Real.rpow_nonneg (Finset.expect_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4) _

/-- Fourth power of `L4Norm`. -/
@[simp, grind =]
theorem L4Norm_pow_four {α : Type*} [Fintype α] (f : α → ℂ) :
    L4Norm f ^ 4 = 𝔼 x : α, ‖f x‖ ^ 4 := by
  rw [L4Norm_def, show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow (Finset.expect_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4)
      (by norm_num)]

/-- Pointwise `1`-boundedness predicate `∀ x, ‖f x‖ ≤ 1`. -/
def IsOneBounded {α : Type*} (f : α → ℂ) : Prop :=
  ∀ x : α, ‖f x‖ ≤ 1

/-- Characterization of `IsOneBounded`. -/
@[grind =]
theorem isOneBounded_iff {α : Type*} (f : α → ℂ) :
    IsOneBounded f ↔ ∀ x : α, ‖f x‖ ≤ 1 := Iff.rfl

/-- `L2Norm` of a `1`-bounded function is at most `1`. -/
theorem L2Norm_le_one {α : Type*} [Fintype α] [Nonempty α] {f : α → ℂ}
    (hf : IsOneBounded f) : L2Norm f ≤ 1 := by
  rw [L2Norm_def]
  refine Real.sqrt_le_one.mpr ?_
  exact Finset.expect_le Finset.univ_nonempty fun x _ ↦ pow_le_one₀ (norm_nonneg _) (hf x)

/-- `L4Norm` of a `1`-bounded function is at most `1`. -/
theorem L4Norm_le_one {α : Type*} [Fintype α] [Nonempty α] {f : α → ℂ}
    (hf : IsOneBounded f) : L4Norm f ≤ 1 := by
  rw [L4Norm_def]
  refine (Real.rpow_le_rpow (Finset.expect_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) 4)
    (Finset.expect_le Finset.univ_nonempty fun x _ ↦ pow_le_one₀ (norm_nonneg _) (hf x))
    (by norm_num)).trans_eq (Real.one_rpow _)

/-- Two-dimensional discrete Fourier transform on `(ZMod p)²`:
`f̂(ξ) = 𝔼_{x} f(x) e_p(-ξ · x)`. -/
noncomputable def fourier2 {p : ℕ} [NeZero p] (f : ZMod p × ZMod p → ℂ)
    (ξ : ZMod p × ZMod p) : ℂ :=
  𝔼 x : ZMod p × ZMod p, f x * (ZMod.stdAddChar (-(ξ.1 * x.1 + ξ.2 * x.2)) : ℂ)

/-- Definitional expansion of `fourier2`. -/
theorem fourier2_def {p : ℕ} [NeZero p] (f : ZMod p × ZMod p → ℂ) (ξ : ZMod p × ZMod p) :
    fourier2 f ξ =
      𝔼 x : ZMod p × ZMod p, f x * (ZMod.stdAddChar (-(ξ.1 * x.1 + ξ.2 * x.2)) : ℂ) := rfl

/-- Discrete difference operator `Δ_h g(x) = g(x) * conj (g (x + h))`. -/
noncomputable def diffOp {G : Type*} [Add G] (h : G) (g : G → ℂ) (x : G) : ℂ :=
  g x * starRingEnd ℂ (g (x + h))

/-- Definitional expansion of `diffOp`. -/
theorem diffOp_def {G : Type*} [Add G] (h : G) (g : G → ℂ) (x : G) :
    diffOp h g x = g x * starRingEnd ℂ (g (x + h)) := rfl

/-- Relation between `diffOp` and `AddCommGroup.mulDeriv`. -/
theorem diffOp_eq_conj_mulDeriv {G : Type*} [Add G] (h : G) (g : G → ℂ) (x : G) :
    diffOp h g x = starRingEnd ℂ (AddCommGroup.mulDeriv h g x) := by
  simp [diffOp_def, AddCommGroup.mulDeriv_apply, mul_comm]

/-- Directional vertical Gowers `U²(0 × 𝔽_p)` norm on `(ZMod p)²`. -/
noncomputable def u2Vert (p : ℕ) [NeZero p] (f : ZMod p × ZMod p → ℂ) : ℝ :=
  AddCommGroup.subgroupBoxNorm
    (fun _ : Fin 2 ↦ AddSubgroup.prod (⊥ : AddSubgroup (ZMod p)) (⊤ : AddSubgroup (ZMod p))) f

/-- Directional horizontal Gowers `U²(𝔽_p × 0)` norm on `(ZMod p)²`. -/
noncomputable def u2Horiz (p : ℕ) [NeZero p] (f : ZMod p × ZMod p → ℂ) : ℝ :=
  AddCommGroup.subgroupBoxNorm
    (fun _ : Fin 2 ↦ AddSubgroup.prod (⊤ : AddSubgroup (ZMod p)) (⊥ : AddSubgroup (ZMod p))) f

/-- Directional horizontal Gowers `U¹(𝔽_p × 0)` norm on `(ZMod p)²`. -/
noncomputable def u1Horiz (p : ℕ) [NeZero p] (f : ZMod p × ZMod p → ℂ) : ℝ :=
  AddCommGroup.subgroupBoxNorm
    (fun _ : Fin 1 ↦ AddSubgroup.prod (⊤ : AddSubgroup (ZMod p)) (⊥ : AddSubgroup (ZMod p))) f

/-- Nonnegativity of `u2Vert`. -/
theorem u2Vert_nonneg (p : ℕ) [NeZero p] (f : ZMod p × ZMod p → ℂ) : 0 ≤ u2Vert p f :=
  AddCommGroup.subgroupBoxNorm_nonneg (by decide) _ f

/-- Nonnegativity of `u2Horiz`. -/
theorem u2Horiz_nonneg (p : ℕ) [NeZero p] (f : ZMod p × ZMod p → ℂ) : 0 ≤ u2Horiz p f :=
  AddCommGroup.subgroupBoxNorm_nonneg (by decide) _ f

/-- `u2Vert p f ≤ 1` when `f` is `1`-bounded. -/
theorem u2Vert_le_one {p : ℕ} [NeZero p] {f : ZMod p × ZMod p → ℂ} (hf : IsOneBounded f) :
    u2Vert p f ≤ 1 :=
  AddCommGroup.subgroupBoxNorm_le_one_of_norm_le_one (by decide) _ hf

/-- `u2Horiz p f ≤ 1` when `f` is `1`-bounded. -/
theorem u2Horiz_le_one {p : ℕ} [NeZero p] {f : ZMod p × ZMod p → ℂ} (hf : IsOneBounded f) :
    u2Horiz p f ≤ 1 :=
  AddCommGroup.subgroupBoxNorm_le_one_of_norm_le_one (by decide) _ hf

/-- Swapping coordinates turns `u2Vert` into `u2Horiz`. -/
theorem u2Vert_swap (p : ℕ) [NeZero p] (f : ZMod p × ZMod p → ℂ) :
    u2Vert p (fun x ↦ f (x.2, x.1)) = u2Horiz p f := by
  have h1 : 0 ≤ u2Vert p (fun x ↦ f (x.2, x.1)) := u2Vert_nonneg p _
  have h2 : 0 ≤ u2Horiz p f := u2Horiz_nonneg p f
  have hpow : u2Vert p (fun x ↦ f (x.2, x.1)) ^ (2 ^ 2) = u2Horiz p f ^ (2 ^ 2) := by
    rw [u2Vert, u2Horiz, AddCommGroup.subgroupBoxNorm_prod_bot_top_pow (by decide),
      AddCommGroup.subgroupBoxNorm_prod_top_bot_pow (by decide)]
  exact (pow_left_inj₀ h1 h2 (by decide : 2 ^ 2 ≠ 0)).mp hpow

/-- Corner counting operator
`𝔼_{x₁, x₂, y ≠ poles} f₀(x₁, x₂) f₁(x₁ + P(y), x₂) f₂(x₁, x₂ + Q(y))`. -/
noncomputable def cornerOp (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ) : ℂ :=
  ((p : ℂ) ^ 3)⁻¹ *
    ∑ x₁ : ZMod p, ∑ x₂ : ZMod p, ∑ y ∈ nonPoleFinset P Q p,
      f₀ (x₁, x₂) * f₁ (x₁ + ratEval P p y, x₂) * f₂ (x₁, x₂ + ratEval Q p y)

/-- Definitional expansion of `cornerOp`. -/
theorem cornerOp_def (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ) :
    cornerOp P Q p f₀ f₁ f₂ = ((p : ℂ) ^ 3)⁻¹ *
      ∑ x₁ : ZMod p, ∑ x₂ : ZMod p, ∑ y ∈ nonPoleFinset P Q p,
        f₀ (x₁, x₂) * f₁ (x₁ + ratEval P p y, x₂) * f₂ (x₁, x₂ + ratEval Q p y) := rfl

/-- Expectation-normalized form of `cornerOp`. -/
theorem cornerOp_eq_expect (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ) :
    cornerOp P Q p f₀ f₁ f₂ =
      𝔼 x₁ : ZMod p, 𝔼 x₂ : ZMod p, (p : ℂ)⁻¹ * ∑ y ∈ nonPoleFinset P Q p,
        f₀ (x₁, x₂) * f₁ (x₁ + ratEval P p y, x₂) * f₂ (x₁, x₂ + ratEval Q p y) := by
  rw [cornerOp_def]
  simp only [Finset.expect_univ, NNRat.smul_def, NNRat.cast_inv, NNRat.cast_natCast,
    Fintype.card_eq_nat_card, Nat.card_zmod, ← Finset.mul_sum]
  ring

/-- Main term `𝔼_{x₁, x₂} (f₀(x₁, x₂) * (𝔼_a f₁(a, x₂)) * (𝔼_b f₂(x₁, b)))` in the corner
counting asymptotic. -/
noncomputable def cornerMainTerm {p : ℕ} [NeZero p] (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ) : ℂ :=
  𝔼 x₁ : ZMod p, 𝔼 x₂ : ZMod p,
    f₀ (x₁, x₂) * (𝔼 a : ZMod p, f₁ (a, x₂)) * (𝔼 b : ZMod p, f₂ (x₁, b))

/-- Definitional expansion of `cornerMainTerm`. -/
theorem cornerMainTerm_def {p : ℕ} [NeZero p] (f₀ f₁ f₂ : ZMod p × ZMod p → ℂ) :
    cornerMainTerm f₀ f₁ f₂ = 𝔼 x₁ : ZMod p, 𝔼 x₂ : ZMod p,
      f₀ (x₁, x₂) * (𝔼 a : ZMod p, f₁ (a, x₂)) * (𝔼 b : ZMod p, f₂ (x₁, b)) := rfl

end AnalyticDefs

/-! ### 3. The Roth variety for corners -/

section RothVariety

/-- Predicate characterizing points `y : Fin 16 → ZMod p` (`y i` corresponding to the `(i + 1)`-th
coordinate) lying on the Roth variety `Y(𝔽_p)` associated to `P, Q : RatFunc ℚ` (excluding poles
of `P` and `Q`). -/
def IsOnRothVariety (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] (y : Fin 16 → ZMod p) : Prop :=
  (∀ i : Fin 16, ratNonPole P p (y i) ∧ ratNonPole Q p (y i)) ∧
    ratEval P p (y 0) - ratEval P p (y 2) - ratEval P p (y 8) + ratEval P p (y 10) = 0 ∧
    ratEval P p (y 1) - ratEval P p (y 3) - ratEval P p (y 9) + ratEval P p (y 11) = 0 ∧
    ratEval P p (y 4) - ratEval P p (y 6) - ratEval P p (y 12) + ratEval P p (y 14) = 0 ∧
    ratEval P p (y 5) - ratEval P p (y 7) - ratEval P p (y 13) + ratEval P p (y 15) = 0 ∧
    ratEval Q p (y 0) - ratEval Q p (y 1) - ratEval Q p (y 8) + ratEval Q p (y 9) = 0 ∧
    ratEval Q p (y 2) - ratEval Q p (y 6) - ratEval Q p (y 10) + ratEval Q p (y 14) = 0 ∧
    ratEval Q p (y 3) - ratEval Q p (y 7) - ratEval Q p (y 11) + ratEval Q p (y 15) = 0 ∧
    ratEval Q p (y 4) - ratEval Q p (y 5) - ratEval Q p (y 12) + ratEval Q p (y 13) = 0 ∧
    ratEval P p (y 8) - ratEval P p (y 9) - ratEval P p (y 10) + ratEval P p (y 11) -
      ratEval P p (y 12) + ratEval P p (y 13) + ratEval P p (y 14) - ratEval P p (y 15) = 0 ∧
    ratEval Q p (y 8) - ratEval Q p (y 9) - ratEval Q p (y 10) + ratEval Q p (y 11) -
      ratEval Q p (y 12) + ratEval Q p (y 13) + ratEval Q p (y 14) - ratEval Q p (y 15) = 0

/-- Decidability of `IsOnRothVariety` over `ZMod p`. -/
noncomputable instance instDecidableIsOnRothVariety (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] :
    DecidablePred (IsOnRothVariety P Q p) := by
  intro y
  unfold IsOnRothVariety
  infer_instance

/-- The finite set `Y(𝔽_p)` of `𝔽_p`-points of the Roth variety for corners associated to `P, Q`. -/
noncomputable def rothVarietyFinset (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] :
    Finset (Fin 16 → ZMod p) :=
  Finset.univ.filter (IsOnRothVariety P Q p)

/-- Cardinality `|Y(𝔽_p)|` of the `𝔽_p`-points of the Roth variety. -/
noncomputable def rothVarietyCard (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] : ℕ :=
  (rothVarietyFinset P Q p).card

/-- Membership characterization for `rothVarietyFinset`. -/
@[simp, grind =]
theorem mem_rothVarietyFinset_iff (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime]
    (y : Fin 16 → ZMod p) :
    y ∈ rothVarietyFinset P Q p ↔ IsOnRothVariety P Q p y := by
  simp [rothVarietyFinset]

/-- Symmetry of `IsOnRothVariety` under swapping `P` and `Q` (via an involutive coordinate
permutation on `Fin 16`). -/
def rothSwapPerm : Equiv.Perm (Fin 16) :=
  { toFun := fun i : Fin 16 ↦
      match i.1 with
      | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 6 | 4 => 7 | 5 => 5 | 6 => 3 | 7 => 4
      | 8 => 8 | 9 => 10 | 10 => 9 | 11 => 14 | 12 => 15 | 13 => 13 | 14 => 11 | _ => 12
    invFun := fun i : Fin 16 ↦
      match i.1 with
      | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 6 | 4 => 7 | 5 => 5 | 6 => 3 | 7 => 4
      | 8 => 8 | 9 => 10 | 10 => 9 | 11 => 14 | 12 => 15 | 13 => 13 | 14 => 11 | _ => 12
    left_inv := fun i ↦ by fin_cases i <;> rfl
    right_inv := fun i ↦ by fin_cases i <;> rfl }

private lemma isOnRothVariety_comp_swap {P Q : RatFunc ℚ} {p : ℕ} [Fact p.Prime]
    {y : Fin 16 → ZMod p} (hy : IsOnRothVariety P Q p y) :
    IsOnRothVariety Q P p (y ∘ rothSwapPerm) := by
  rcases hy with ⟨hnp, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨fun i ↦ (hnp (rothSwapPerm i)).symm, ?_⟩
  have s0 : rothSwapPerm 0 = 0 := rfl
  have s1 : rothSwapPerm 1 = 2 := rfl
  have s2 : rothSwapPerm 2 = 1 := rfl
  have s3 : rothSwapPerm 3 = 6 := rfl
  have s4 : rothSwapPerm 4 = 7 := rfl
  have s5 : rothSwapPerm 5 = 5 := rfl
  have s6 : rothSwapPerm 6 = 3 := rfl
  have s7 : rothSwapPerm 7 = 4 := rfl
  have s8 : rothSwapPerm 8 = 8 := rfl
  have s9 : rothSwapPerm 9 = 10 := rfl
  have s10 : rothSwapPerm 10 = 9 := rfl
  have s11 : rothSwapPerm 11 = 14 := rfl
  have s12 : rothSwapPerm 12 = 15 := rfl
  have s13 : rothSwapPerm 13 = 13 := rfl
  have s14 : rothSwapPerm 14 = 11 := rfl
  have s15 : rothSwapPerm 15 = 12 := rfl
  simp only [Function.comp_apply, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
    s14, s15]
  exact ⟨h5, h6, by linear_combination -h7, by linear_combination -h8, h1, h2,
    by linear_combination -h3, by linear_combination -h4, by linear_combination h10,
    by linear_combination h9⟩

/-- Swapping `P` and `Q` preserves `rothVarietyCard`. -/
theorem rothVarietyCard_swap (P Q : RatFunc ℚ) (p : ℕ) [Fact p.Prime] :
    rothVarietyCard Q P p = rothVarietyCard P Q p := by
  unfold rothVarietyCard rothVarietyFinset
  refine Finset.card_bij (fun y _ ↦ y ∘ rothSwapPerm) ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, isOnRothVariety_comp_swap hy.2⟩
  · intro y₁ _ y₂ _ h
    ext i
    have hi := congr_fun h (rothSwapPerm i)
    have hinv : rothSwapPerm (rothSwapPerm i) = i := by fin_cases i <;> rfl
    simpa [hinv] using hi
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨y ∘ rothSwapPerm, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      isOnRothVariety_comp_swap hy.2⟩, ?_⟩
    ext i
    have hinv : rothSwapPerm (rothSwapPerm i) = i := by fin_cases i <;> rfl
    simpa using congrArg y hinv

end RothVariety

end Papers.arxiv_2501_04887
