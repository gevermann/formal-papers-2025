module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sameer Chavan, Shailesh Trivedi, "Wold-type
   decomposition for left-invertible weighted shifts on a rootless directed tree",
   arXiv:2501.01296, https://arxiv.org/abs/2501.01296, DOI:
   https://doi.org/10.4064/sm250201-5-12. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Star.Unitary
public import PaperLib.Analysis.Fredholm.SemiWeylSpectra
public import PaperLib.Analysis.NormaloidOperator.Hyponormal
public import Papers.arxiv_2501_01296.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum

/-!
# Operator-Theoretic Foundations for Left-Invertible and $m$-Concave Operators

This module establishes the general Hilbert-space operator theory used in Chavan and Trivedi's
study of Wold-type decompositions for left-invertible weighted shifts on rootless directed trees.

## Main declarations

* Closed-subspace orthogonal decomposition: `orthogonal_eq_sup_inf_of_le`,
  `isOrtho_orthogonal_inf_orthogonal`.
* Left-invertibility and Cauchy dual API: `IsLeftInvertible.exists_lower_bound`,
  `IsLeftInvertible.isUnit_adjoint_comp_self`, `IsLeftInvertible.adjoint_comp_cauchyDual`,
  `IsLeftInvertible.cauchyDual_adjoint_comp`, `IsLeftInvertible.cauchyDual_isLeftInvertible`,
  `IsLeftInvertible.cauchyDual_cauchyDual`, `IsLeftInvertible.cauchyDual_adjoint_comp_cauchyDual`,
  `IsLeftInvertible.pow`, `IsLeftInvertible.isClosed_range_pow`,
  `IsLeftInvertible.isClosed_hyperrange`, `IsLeftInvertible.surjective_restrict_hyperrange`,
  `IsNormIncreasing.isLeftInvertible`, `IsNormIncreasing.norm_cauchyDual_le`,
  `IsNormIncreasing.opNorm_cauchyDual_le_one`.
* Shimorin duality between wandering subspace property and analyticity of the Cauchy dual:
  `cyclicSpan_ker_adjoint_orthogonal_eq_hyperrange_cauchyDual`,
  `hasWanderingSubspaceProperty_iff_isAnalytic_cauchyDual`,
  `hasWoldTypeDecomposition_iff_hasWanderingSubspaceProperty_of_isAnalytic`,
  `mapsTo_cauchyDual_orthogonal_cyclicSpan_ker_adjoint`.
* Quadratic-form characterizations of $\Delta_{m, T}$, $m$-concavity, and $m$-expansivity:
  `isSelfAdjoint_deltaOp`, `re_inner_deltaOp_self`, `isNormIncreasing_iff_isMExpansion_one`,
  `isMConcave_iff_forall`, `isMExpansion_iff_forall`, `isMConcave_of_isMIsometry`,
  `isMExpansion_of_isMIsometry`.
* Spectral bound and Shimorin's reducing hyper-range theorem for norm-increasing $m$-concave
  operators: `spectrum_subset_closedUnitBall_of_isMConcave`,
  `isometry_of_isUnit_isNormIncreasing_isMConcave`,
  `isReducing_hyperrange_of_isNormIncreasing_isMConcave`,
  `mem_unitary_iff_isometry_and_surjective`, `IsAnalytic.eq_zero_of_apply_eq_smul`,
  `IsAnalytic.not_mem_pointSpectrum_of_ne_zero`.

## Source correspondence

Corresponds to the operator-theoretic preliminaries of Section 1, Lemma 4.3 (`general-fact`),
and the cited results of Shimorin (`[S2001, Proposition 2.7]` and `[S2001, Proposition 3.4]`)
used in Section 4 and the Appendix of Sameer Chavan and Shailesh Trivedi, *Wold-type decomposition
for left-invertible weighted shifts on a rootless directed tree*, `arXiv:2501.01296`.
All results are proved under standard Lean axioms.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2501_01296

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Orthogonal decomposition of nested closed subspaces (Lemma 4.3) -/

/-- For nested closed subspaces `K ≤ L` of a Hilbert space,
`Kᗮ = Lᗮ ⊔ (L ⊓ Kᗮ)`. -/
theorem orthogonal_eq_sup_inf_of_le [CompleteSpace H] {K L : Submodule ℂ H}
    (_hK : IsClosed (K : Set H)) (hL : IsClosed (L : Set H)) (hKL : K ≤ L) :
    Kᗮ = Lᗮ ⊔ (L ⊓ Kᗮ) := by
  have : CompleteSpace L := hL.completeSpace_coe
  apply le_antisymm
  · intro h hh
    have hmem : h ∈ L ⊔ Lᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
      trivial
    rcases Submodule.mem_sup.mp hmem with ⟨y, hyL, x, hxL, rfl⟩
    have hyK : y ∈ Kᗮ := by
      intro k hk
      have hkx : ⟪k, x⟫_ℂ = 0 := hxL k (hKL hk)
      have hkyx : ⟪k, y + x⟫_ℂ = 0 := hh k hk
      rw [inner_add_right, hkx, add_zero] at hkyx
      exact hkyx
    rw [add_comm]
    exact Submodule.mem_sup.mpr ⟨x, hxL, y, ⟨hyL, hyK⟩, rfl⟩
  · exact sup_le (Submodule.orthogonal_le hKL) inf_le_right

/-- The subspaces `Lᗮ` and `L ⊓ Kᗮ` are mutually orthogonal. -/
theorem isOrtho_orthogonal_inf_orthogonal {K L : Submodule ℂ H} :
    Lᗮ.IsOrtho (L ⊓ Kᗮ) := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  exact inner_eq_zero_symm.mp (hu v hv.1)

/-! ### Left-invertibility and Cauchy dual API -/

/-- Helper: `(T.toLinearMap ^ n) x = (T ^ n) x`. -/
private theorem coe_pow_apply (T : H →L[ℂ] H) (n : ℕ) (x : H) :
    (T.toLinearMap ^ n) x = (T ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, ih]
    rfl

/-- Helper: `(T.adjoint ^ n) = (T ^ n).adjoint`. -/
private theorem adjoint_pow [CompleteSpace H] (T : H →L[ℂ] H) (n : ℕ) :
    T.adjoint ^ n = (T ^ n).adjoint := by
  rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]

/-- Helper: `Complex.re ⟪x, x⟫_ℂ = ‖x‖ ^ 2`. -/
private theorem re_inner_self_eq_norm_sq (x : H) :
    Complex.re ⟪x, x⟫_ℂ = ‖x‖ ^ 2 := by
  simpa using inner_self_eq_norm_sq (𝕜 := ℂ) x

/-- Helper: `‖(T ^ k) x‖ ≤ ‖T‖ ^ k * ‖x‖`. -/
private theorem norm_pow_apply_le (T : H →L[ℂ] H) (k : ℕ) (x : H) :
    ‖(T ^ k) x‖ ≤ ‖T‖ ^ k * ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ‖(T ^ (k + 1)) x‖ = ‖T ((T ^ k) x)‖ := by rw [pow_succ']; rfl
      _ ≤ ‖T‖ * ‖(T ^ k) x‖ := T.le_opNorm _
      _ ≤ ‖T‖ * (‖T‖ ^ k * ‖x‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg T)
      _ = ‖T‖ ^ (k + 1) * ‖x‖ := by rw [pow_succ', mul_assoc]

/-- Helper: a bijective continuous linear endomorphism of a Banach space is a unit. -/
private theorem isUnit_of_bijective [CompleteSpace H] {A : H →L[ℂ] H}
    (hinj : Function.Injective A) (hsurj : Function.Surjective A) :
    IsUnit A := by
  let e : H ≃L[ℂ] H :=
    ContinuousLinearEquiv.ofBijective A
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap, ?_, ?_⟩, ?_⟩
  · ext x; exact e.apply_symm_apply x
  · ext x; exact e.symm_apply_apply x
  · ext x; rfl

/-- A left-invertible operator is bounded below by a positive constant. -/
theorem IsLeftInvertible.exists_lower_bound {T : H →L[ℂ] H} (hT : T.IsLeftInvertible) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ ‖T x‖ := by
  rcases (ContinuousLinearMap.isLeftInvertible_iff T).mp hT with ⟨L, hL⟩
  refine ⟨(‖L‖ + 1)⁻¹, inv_pos.mpr (by positivity), fun x ↦ ?_⟩
  have h1 : ‖x‖ ≤ (‖L‖ + 1) * ‖T x‖ := by
    have hx : L (T x) = x := by
      simpa using DFunLike.congr_fun hL x
    calc
      ‖x‖ = ‖L (T x)‖ := by rw [hx]
      _ ≤ ‖L‖ * ‖T x‖ := L.le_opNorm (T x)
      _ ≤ (‖L‖ + 1) * ‖T x‖ := by nlinarith [norm_nonneg (T x)]
  rw [inv_mul_le_iff₀ (by positivity)]
  exact h1

/-- Helper: a bounded operator with a positive lower bound is left-invertible. -/
private theorem isLeftInvertible_of_lower_bound [CompleteSpace H] {T : H →L[ℂ] H} {c : ℝ}
    (hc : 0 < c) (hbound : ∀ x : H, c * ‖x‖ ≤ ‖T x‖) :
    T.IsLeftInvertible := by
  rw [ContinuousLinearMap.isLeftInvertible_iff_injective_and_isClosed_range]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h0 : c * ‖x - y‖ ≤ 0 := by
      have := hbound (x - y)
      rwa [map_sub, hxy, sub_self, norm_zero] at this
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h0 hc))
  · rw [← isSeqClosed_iff_isClosed]
    intro u y hu hlim
    choose x hx using hu
    have hu_eq : ∀ n, u n = T (x n) := fun n ↦ (hx n).symm
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases (Metric.cauchySeq_iff.mp hlim.cauchySeq) (c * ε) (mul_pos hc hε) with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdist : c * ‖x m - x n‖ ≤ ‖T (x m) - T (x n)‖ := by
        simpa [map_sub] using hbound (x m - x n)
      have hlt : ‖T (x m) - T (x n)‖ < c * ε := by
        simpa [dist_eq_norm, hu_eq] using hN m hm n hn
      rw [dist_eq_norm]
      nlinarith
    rcases cauchySeq_tendsto_of_complete hcauchy with ⟨x₀, hx₀⟩
    have hTx : Tendsto (fun n ↦ T (x n)) atTop (𝓝 (T x₀)) :=
      T.continuous.continuousAt.tendsto.comp hx₀
    have heq : T x₀ = y := tendsto_nhds_unique hTx (hlim.congr hu_eq)
    exact ⟨x₀, heq⟩

/-- For a left-invertible operator `T`, `T† ∘L T` is a unit in `H →L[ℂ] H`. -/
theorem IsLeftInvertible.isUnit_adjoint_comp_self [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : T.IsLeftInvertible) :
    IsUnit (T.adjoint ∘L T) := by
  rcases IsLeftInvertible.exists_lower_bound hT with ⟨c, hc, hbound⟩
  set A : H →L[ℂ] H := T.adjoint ∘L T
  have hA_bound : ∀ x : H, c ^ 2 * ‖x‖ ≤ ‖A x‖ := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have h1 : c ^ 2 * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
        have hsq : (c * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 :=
          sq_le_sq' (by nlinarith [norm_nonneg x, norm_nonneg (T x)]) (hbound x)
        linarith [mul_pow c ‖x‖ 2]
      have h2 : ‖T x‖ ^ 2 = Complex.re ⟪A x, x⟫_ℂ := by
        change ‖T x‖ ^ 2 = Complex.re ⟪T.adjoint (T x), x⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_left, re_inner_self_eq_norm_sq]
      have h3 : Complex.re ⟪A x, x⟫_ℂ ≤ ‖A x‖ * ‖x‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm (A x) x)
      nlinarith
  have hA_left : A.IsLeftInvertible :=
    isLeftInvertible_of_lower_bound (pow_pos hc 2) hA_bound
  have hA_inj : Function.Injective A := hA_left.injective
  have hA_closed : IsClosed (A.range : Set H) :=
    ((ContinuousLinearMap.isLeftInvertible_iff_injective_and_isClosed_range A).mp hA_left).2
  have hA_adj : A.adjoint = A := by
    simp [A, ContinuousLinearMap.adjoint_comp]
  have hA_surj : Function.Surjective A := by
    have horth : A.rangeᗮ = ⊥ := by
      ext y
      simp only [Submodule.mem_orthogonal, Submodule.mem_bot]
      constructor
      · intro hy
        have hAy : A y = 0 := by
          apply ext_inner_left ℂ
          intro z
          rw [inner_zero_right, ← hA_adj, ContinuousLinearMap.adjoint_inner_right]
          exact hy (A z) ⟨z, rfl⟩
        exact hA_inj (hAy.trans (map_zero A).symm)
      · rintro rfl u _
        exact inner_zero_right u
    have hrange : A.range = ⊤ := by
      have : CompleteSpace A.range := hA_closed.completeSpace_coe
      rw [← A.range.orthogonal_orthogonal, horth, Submodule.bot_orthogonal_eq_top]
    intro y
    have hy : y ∈ A.range := by rw [hrange]; trivial
    exact hy
  exact isUnit_of_bijective hA_inj hA_surj

/-- `T† ∘L T' = 1` for a left-invertible operator `T`. -/
theorem IsLeftInvertible.adjoint_comp_cauchyDual [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : T.IsLeftInvertible) :
    T.adjoint ∘L cauchyDual T = 1 := by
  rw [cauchyDual_def, ← ContinuousLinearMap.comp_assoc]
  exact Ring.mul_inverse_cancel (T.adjoint ∘L T) (IsLeftInvertible.isUnit_adjoint_comp_self hT)

/-- `(T')† ∘L T = 1` for a left-invertible operator `T`. -/
theorem IsLeftInvertible.cauchyDual_adjoint_comp [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : T.IsLeftInvertible) :
    (cauchyDual T).adjoint ∘L T = 1 := by
  have h := congrArg star (IsLeftInvertible.adjoint_comp_cauchyDual hT)
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint, star_mul, star_star,
    star_one] at h
  exact h

/-- The Cauchy dual of a left-invertible operator is left-invertible. -/
theorem IsLeftInvertible.cauchyDual_isLeftInvertible [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : T.IsLeftInvertible) :
    (cauchyDual T).IsLeftInvertible := by
  rw [ContinuousLinearMap.isLeftInvertible_iff]
  exact ⟨T.adjoint, IsLeftInvertible.adjoint_comp_cauchyDual hT⟩

/-- `(T')† ∘L T' = (T† ∘L T)⁻¹` for a left-invertible operator `T`. -/
theorem IsLeftInvertible.cauchyDual_adjoint_comp_cauchyDual [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : T.IsLeftInvertible) :
    (cauchyDual T).adjoint ∘L cauchyDual T = Ring.inverse (T.adjoint ∘L T) := by
  set A : H →L[ℂ] H := T.adjoint ∘L T
  set B : H →L[ℂ] H := Ring.inverse A
  have hU : IsUnit A := IsLeftInvertible.isUnit_adjoint_comp_self hT
  have hAB : A * B = 1 := Ring.mul_inverse_cancel A hU
  have hA_star : star A = A := by
    change star (star T * T) = star T * T
    rw [star_mul, star_star]
  have hB_star : star B = B := by
    have h1 : star B * A = 1 := by
      have h := congrArg star hAB
      simpa [hA_star] using h
    calc
      star B = star B * (A * B) := by rw [hAB, mul_one]
      _ = (star B * A) * B := (mul_assoc _ _ _).symm
      _ = B := by rw [h1, one_mul]
  rw [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint, cauchyDual_def,
    ← ContinuousLinearMap.mul_def, star_mul, hB_star, mul_assoc]
  have hmid : star T * (T * B) = A * B := by
    rw [← mul_assoc]
    rfl
  rw [hmid, hAB, mul_one]

/-- The Cauchy dual is an involution on left-invertible operators: `(T')' = T`. -/
theorem IsLeftInvertible.cauchyDual_cauchyDual [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : T.IsLeftInvertible) :
    cauchyDual (cauchyDual T) = T := by
  set A : H →L[ℂ] H := T.adjoint ∘L T
  have hU : IsUnit A := IsLeftInvertible.isUnit_adjoint_comp_self hT
  have hinv : Ring.inverse (Ring.inverse A) = A := by
    rcases hU with ⟨u, hu⟩
    rw [← hu]
    simp
  rw [cauchyDual_def (cauchyDual T), IsLeftInvertible.cauchyDual_adjoint_comp_cauchyDual hT,
    hinv, cauchyDual_def, ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
    mul_assoc, Ring.inverse_mul_cancel A hU, mul_one]

/-- Every power of a left-invertible operator is left-invertible. -/
theorem IsLeftInvertible.pow {T : H →L[ℂ] H} (hT : T.IsLeftInvertible) (n : ℕ) :
    (T ^ n).IsLeftInvertible := by
  induction n with
  | zero =>
    rw [pow_zero, ContinuousLinearMap.isLeftInvertible_iff]
    exact ⟨1, ContinuousLinearMap.comp_id _⟩
  | succ n ih =>
    rw [pow_succ']
    exact hT.comp ih

/-- Every power of a left-invertible operator has closed range. -/
theorem IsLeftInvertible.isClosed_range_pow {T : H →L[ℂ] H} (hT : T.IsLeftInvertible) (n : ℕ) :
    IsClosed
      ((LinearMap.range ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) := by
  rcases (ContinuousLinearMap.isLeftInvertible_iff (T ^ n)).mp (IsLeftInvertible.pow hT n) with
    ⟨L, hL⟩
  have hli : Function.LeftInverse (L : H → H) ((T ^ n : H →L[ℂ] H) : H → H) := fun x ↦ by
    simpa using DFunLike.congr_fun hL x
  exact hli.isClosed_range L.continuous (T ^ n).continuous

/-- The hyper-range of a left-invertible operator is closed. -/
theorem IsLeftInvertible.isClosed_hyperrange {T : H →L[ℂ] H} (hT : T.IsLeftInvertible) :
    IsClosed (T.hyperrange : Set H) := by
  rw [ContinuousLinearMap.hyperrange_def]
  have hset :
      ((⨅ n : ℕ, LinearMap.range (T.toLinearMap ^ n) : Submodule ℂ H) : Set H) =
        ⋂ n : ℕ, ((LinearMap.range ((T ^ n : H →L[ℂ] H) : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) := by
    ext x
    simp only [SetLike.mem_coe, Submodule.mem_iInf, Set.mem_iInter, LinearMap.mem_range,
      ContinuousLinearMap.coe_coe]
    refine forall_congr' fun n ↦ exists_congr fun y ↦ ?_
    rw [coe_pow_apply]
  rw [hset]
  exact isClosed_iInter (fun n ↦ IsLeftInvertible.isClosed_range_pow hT n)

/-- A left-invertible operator restricts to a surjection on its hyper-range. -/
theorem IsLeftInvertible.surjective_restrict_hyperrange {T : H →L[ℂ] H}
    (hT : T.IsLeftInvertible) :
    Function.Surjective (T.restrict (fun _ hx ↦ T.mapsTo_hyperrange hx)) := by
  rintro ⟨x, hx⟩
  rcases (ContinuousLinearMap.mem_hyperrange_iff.mp hx) 1 with ⟨y, hy⟩
  rw [pow_one] at hy
  have hy_mem : y ∈ T.hyperrange := by
    rw [ContinuousLinearMap.mem_hyperrange_iff]
    intro n
    rcases (ContinuousLinearMap.mem_hyperrange_iff.mp hx) (n + 1) with ⟨z, hz⟩
    refine ⟨z, hT.injective ?_⟩
    calc
      T ((T ^ n) z) = (T ^ (n + 1)) z := by rw [pow_succ']; rfl
      _ = x := hz
      _ = T y := hy.symm
  exact ⟨⟨y, hy_mem⟩, Subtype.ext hy⟩

/-- Every norm-increasing operator on a Hilbert space is left-invertible. -/
theorem IsNormIncreasing.isLeftInvertible [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsNormIncreasing T) :
    T.IsLeftInvertible :=
  isLeftInvertible_of_lower_bound zero_lt_one (fun x ↦ by simpa using isNormIncreasing_iff.mp hT x)

/-- The Cauchy dual of a norm-increasing operator is a contraction pointwise. -/
theorem IsNormIncreasing.norm_cauchyDual_le [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsNormIncreasing T) (x : H) :
    ‖cauchyDual T x‖ ≤ ‖x‖ := by
  have hL : T.IsLeftInvertible := hT.isLeftInvertible
  set y : H := Ring.inverse (T.adjoint ∘L T) x
  have hTx : cauchyDual T x = T y := by
    rw [cauchyDual_def]
    rfl
  have hAdj : T.adjoint (T y) = x := by
    have h := DFunLike.congr_fun (IsLeftInvertible.adjoint_comp_cauchyDual hL) x
    simpa [hTx] using h
  have hsq : ‖T y‖ ^ 2 ≤ ‖x‖ * ‖T y‖ := by
    calc
      ‖T y‖ ^ 2 = Complex.re ⟪T y, T y⟫_ℂ := (re_inner_self_eq_norm_sq (T y)).symm
      _ = Complex.re ⟪T.adjoint (T y), y⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_left]
      _ = Complex.re ⟪x, y⟫_ℂ := by rw [hAdj]
      _ ≤ ‖x‖ * ‖y‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm x y)
      _ ≤ ‖x‖ * ‖T y‖ := mul_le_mul_of_nonneg_left (isNormIncreasing_iff.mp hT y) (norm_nonneg x)
  rw [hTx]
  by_cases h0 : ‖T y‖ = 0
  · rw [h0]; exact norm_nonneg x
  · have hpos : 0 < ‖T y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- The Cauchy dual of a norm-increasing operator has operator norm at most `1`. -/
theorem IsNormIncreasing.opNorm_cauchyDual_le_one [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsNormIncreasing T) :
    ‖cauchyDual T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x ↦ ?_)
  simpa using hT.norm_cauchyDual_le x

/-! ### Shimorin duality (Proposition 2.7 of [S2001]) -/

/-- Helper: `T' (T† x) = x` for `x ∈ range T`. -/
private theorem cauchyDual_adjoint_apply_of_mem_range [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : T.IsLeftInvertible) {x : H} (hx : x ∈ LinearMap.range (T : H →ₗ[ℂ] H)) :
    cauchyDual T (T.adjoint x) = x := by
  rcases hx with ⟨u, rfl⟩
  have hBA := Ring.inverse_mul_cancel (T.adjoint ∘L T)
    (IsLeftInvertible.isUnit_adjoint_comp_self hT)
  calc
    cauchyDual T (T.adjoint (T u))
        = T ((Ring.inverse (T.adjoint ∘L T) * (T.adjoint ∘L T)) u) := by
          rw [cauchyDual_def]; rfl
    _ = T u := by rw [hBA]; rfl

/-- Helper: for left-invertible `T`, `(ker T†)ᗮ = range T`. -/
private theorem ker_adjoint_orthogonal_eq_range [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : T.IsLeftInvertible) :
    (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H))ᗮ = LinearMap.range (T : H →ₗ[ℂ] H) := by
  have hclosed : IsClosed ((LinearMap.range (T : H →ₗ[ℂ] H) : Submodule ℂ H) : Set H) := by
    simpa [pow_one] using IsLeftInvertible.isClosed_range_pow hT 1
  have hker : LinearMap.ker (T.adjoint : H →ₗ[ℂ] H) = (LinearMap.range (T : H →ₗ[ℂ] H))ᗮ := by
    ext v
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal,
      LinearMap.mem_range]
    constructor
    · rintro hv _ ⟨u, rfl⟩
      rw [← ContinuousLinearMap.adjoint_inner_right, hv, inner_zero_right]
    · intro hv
      apply ext_inner_left ℂ
      intro u
      rw [inner_zero_right, ContinuousLinearMap.adjoint_inner_right]
      exact hv (T u) ⟨u, rfl⟩
  have : CompleteSpace (LinearMap.range (T : H →ₗ[ℂ] H)) := hclosed.completeSpace_coe
  rw [hker, Submodule.orthogonal_orthogonal]

/-- Shimorin [S2001, Proposition 2.7]: for a left-invertible operator `T`,
`([ker T†]_T)ᗮ = (T')^∞(H)`. -/
theorem cyclicSpan_ker_adjoint_orthogonal_eq_hyperrange_cauchyDual [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : T.IsLeftInvertible) :
    (cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H)))ᗮ = (cauchyDual T).hyperrange := by
  ext x
  rw [ContinuousLinearMap.mem_hyperrange_iff]
  constructor
  · intro hx n
    have hmem_range : ∀ k : ℕ, (T.adjoint ^ k) x ∈ LinearMap.range (T : H →ₗ[ℂ] H) := by
      intro k
      rw [← ker_adjoint_orthogonal_eq_range hT]
      intro v hv
      have hv_span : (T ^ k) v ∈ cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H)) := by
        rw [cyclicSpan_def]
        apply Submodule.le_topologicalClosure
        refine Submodule.mem_iSup_of_mem k ?_
        exact ⟨v, hv, coe_pow_apply T k v⟩
      have h0 : ⟪(T ^ k) v, x⟫_ℂ = 0 := hx ((T ^ k) v) hv_span
      rwa [← ContinuousLinearMap.adjoint_inner_right, ← adjoint_pow] at h0
    refine ⟨(T.adjoint ^ n) x, ?_⟩
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        (cauchyDual T ^ (n + 1)) ((T.adjoint ^ (n + 1)) x)
            = (cauchyDual T ^ n) (cauchyDual T (T.adjoint ((T.adjoint ^ n) x))) := by
              rw [pow_succ, pow_succ']; rfl
        _ = (cauchyDual T ^ n) ((T.adjoint ^ n) x) := by
              rw [cauchyDual_adjoint_apply_of_mem_range hT (hmem_range n)]
        _ = x := ih
  · intro hx
    have hpow_cancel : ∀ (k : ℕ) (y : H),
        (T.adjoint ^ k) ((cauchyDual T ^ (k + 1)) y) = cauchyDual T y := by
      intro k y
      induction k with
      | zero => simp
      | succ k ihk =>
        calc
          (T.adjoint ^ (k + 1)) ((cauchyDual T ^ (k + 2)) y)
              = (T.adjoint ^ k) ((T.adjoint ∘L cauchyDual T) ((cauchyDual T ^ (k + 1)) y)) := by
                rw [pow_succ, pow_succ']; rfl
          _ = (T.adjoint ^ k) ((cauchyDual T ^ (k + 1)) y) := by
                rw [IsLeftInvertible.adjoint_comp_cauchyDual hT]; rfl
          _ = cauchyDual T y := ihk
    have horth : ∀ n : ℕ, ∀ v ∈ LinearMap.ker (T.adjoint : H →ₗ[ℂ] H), ⟪(T ^ n) v, x⟫_ℂ = 0 := by
      intro n v hv
      rcases hx (n + 1) with ⟨y, rfl⟩
      calc
        ⟪(T ^ n) v, (cauchyDual T ^ (n + 1)) y⟫_ℂ
            = ⟪v, (T.adjoint ^ n) ((cauchyDual T ^ (n + 1)) y)⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_right, ← adjoint_pow]
        _ = ⟪v, cauchyDual T y⟫_ℂ := by rw [hpow_cancel n y]
        _ = ⟪v, T (Ring.inverse (T.adjoint ∘L T) y)⟫_ℂ := by rw [cauchyDual_def]; rfl
        _ = ⟪T.adjoint v, Ring.inverse (T.adjoint ∘L T) y⟫_ℂ := by
              rw [ContinuousLinearMap.adjoint_inner_left]
        _ = 0 := by
              have hv0 : T.adjoint v = 0 := hv
              rw [hv0, inner_zero_left]
    have hle : (⨆ n : ℕ, (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H)).map (T.toLinearMap ^ n)) ≤
        (Submodule.span ℂ {x})ᗮ := by
      refine iSup_le fun n ↦ ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, coe_pow_apply]
      exact horth n v hv
    have hclos : cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H)) ≤
        (Submodule.span ℂ {x})ᗮ := by
      rw [cyclicSpan_def]
      exact Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
    intro u hu
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hclos hu)

/-- A left-invertible operator has the wandering subspace property if and only if its Cauchy dual
is analytic. -/
theorem hasWanderingSubspaceProperty_iff_isAnalytic_cauchyDual [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : T.IsLeftInvertible) :
    HasWanderingSubspaceProperty T ↔ IsAnalytic (cauchyDual T) := by
  rw [hasWanderingSubspaceProperty_iff, isAnalytic_iff,
    ← cyclicSpan_ker_adjoint_orthogonal_eq_hyperrange_cauchyDual hT]
  set M := cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H))
  have hMclosed : IsClosed (M : Set H) := by
    rw [show M = cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H)) from rfl, cyclicSpan_def]
    exact Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hMclosed.completeSpace_coe
  constructor
  · intro h
    rw [h, Submodule.top_orthogonal_eq_bot]
  · intro h
    rw [← M.orthogonal_orthogonal, h, Submodule.bot_orthogonal_eq_top]

/-- For an analytic operator, having a Wold-type decomposition is equivalent to having the
wandering subspace property. -/
theorem hasWoldTypeDecomposition_iff_hasWanderingSubspaceProperty_of_isAnalytic [CompleteSpace H]
    {T : H →L[ℂ] H} (hA : IsAnalytic T) :
    HasWoldTypeDecomposition T ↔ HasWanderingSubspaceProperty T := by
  have hbot : T.hyperrange = ⊥ := isAnalytic_iff.mp hA
  rw [hasWoldTypeDecomposition_iff, hasWanderingSubspaceProperty_iff]
  constructor
  · rintro ⟨_, _, _, _, hsup⟩
    rwa [hbot, bot_sup_eq] at hsup
  · intro hW
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hbot]; exact Submodule.isReducing_bot
    · intro x y
      have hx : (x : H) = 0 := by rw [← Submodule.mem_bot (R := ℂ), ← hbot]; exact x.2
      have hy : (y : H) = 0 := by rw [← Submodule.mem_bot (R := ℂ), ← hbot]; exact y.2
      have hxy : x = y := Subtype.ext (hx.trans hy.symm)
      subst hxy
      simp
    · intro y
      have hy : (y : H) = 0 := by rw [← Submodule.mem_bot (R := ℂ), ← hbot]; exact y.2
      refine ⟨0, Subtype.ext ?_⟩
      simp [hy]
    · rw [hbot, Submodule.isOrtho_iff_le]
      exact bot_le
    · rw [hbot, bot_sup_eq, hW]

/-- `([ker T†]_T)ᗮ` is invariant under the Cauchy dual `T'`. -/
theorem mapsTo_cauchyDual_orthogonal_cyclicSpan_ker_adjoint [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : T.IsLeftInvertible) :
    ∀ x ∈ (cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H)))ᗮ,
      cauchyDual T x ∈ (cyclicSpan T (LinearMap.ker (T.adjoint : H →ₗ[ℂ] H)))ᗮ := by
  rw [cyclicSpan_ker_adjoint_orthogonal_eq_hyperrange_cauchyDual hT]
  exact fun _ hx ↦ (cauchyDual T).mapsTo_hyperrange hx

/-! ### Quadratic form characterizations of `deltaOp`, `IsMConcave`, `IsMExpansion` -/

/-- The $m$-th difference operator `deltaOp m T` is self-adjoint. -/
theorem isSelfAdjoint_deltaOp [CompleteSpace H] (m : ℕ) (T : H →L[ℂ] H) :
    IsSelfAdjoint (deltaOp m T) := by
  rw [IsSelfAdjoint, deltaOp_def, star_smul,
    (ContinuousLinearMap.isSelfAdjoint_aglerDefect m T).star_eq]
  simp

/-- The quadratic form of `deltaOp m T` evaluates to
`∑_{k=0}^m (-1)^k * C(m, k) * ‖T^k x‖^2`. -/
theorem re_inner_deltaOp_self [CompleteSpace H] (m : ℕ) (T : H →L[ℂ] H) (x : H) :
    Complex.re ⟪deltaOp m T x, x⟫_ℂ =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ‖(T ^ k) x‖ ^ 2 := by
  rw [deltaOp_eq_sum, FunLike.coe_sum, Finset.sum_apply, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, inner_smul_left]
  have hconj : (starRingEnd ℂ) ((-1 : ℂ) ^ k * (Nat.choose m k : ℂ)) =
      (((-1 : ℝ) ^ k * (Nat.choose m k : ℝ) : ℝ) : ℂ) := by
    simp
  rw [hconj, Complex.re_ofReal_mul]
  congr 1
  change Complex.re ⟪(T.adjoint ^ k) ((T ^ k) x), x⟫_ℂ = ‖(T ^ k) x‖ ^ 2
  rw [adjoint_pow, ContinuousLinearMap.adjoint_inner_left, re_inner_self_eq_norm_sq]

/-- Helper: a self-adjoint operator on a complex Hilbert space is positive iff
`0 ≤ re ⟪A x, x⟫` for all `x`. -/
private theorem isPositive_iff_re_inner_nonneg [CompleteSpace H] {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) :
    A.IsPositive ↔ ∀ x : H, 0 ≤ Complex.re ⟪A x, x⟫_ℂ := by
  have hsymm : (A : H →ₗ[ℂ] H).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  rw [ContinuousLinearMap.isPositive_iff]
  refine ⟨fun h x ↦ (Complex.le_def.mp (h.2 x)).1, fun h ↦ ⟨hsymm, fun x ↦ ?_⟩⟩
  rw [Complex.le_def]
  refine ⟨h x, ?_⟩
  have heq : ⟪A x, x⟫_ℂ = ⟪x, A x⟫_ℂ := hsymm x x
  have him : -(⟪A x, x⟫_ℂ).im = (⟪A x, x⟫_ℂ).im := by
    have h1 := congrArg Complex.im (inner_conj_symm (A x) x)
    rw [Complex.conj_im, ← heq] at h1
    exact h1
  simpa using (show (⟪A x, x⟫_ℂ).im = 0 by linarith).symm

/-- `T` is `m`-concave iff `(-1)^m * ∑_{k=0}^m (-1)^k C(m, k) ‖T^k x‖^2 ≤ 0` for all `x`. -/
theorem isMConcave_iff_forall [CompleteSpace H] (m : ℕ) (T : H →L[ℂ] H) :
    IsMConcave m T ↔
      ∀ x : H, (-1 : ℝ) ^ m *
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ‖(T ^ k) x‖ ^ 2 ≤ 0 := by
  rw [isMConcave_iff_deltaOp]
  have hself : IsSelfAdjoint (-(((-1 : ℂ) ^ m) • deltaOp m T)) := by
    rw [IsSelfAdjoint, star_neg, star_smul, (isSelfAdjoint_deltaOp m T).star_eq]
    simp
  rw [isPositive_iff_re_inner_nonneg hself]
  refine forall_congr' fun x ↦ ?_
  have hre :
      Complex.re ⟪(-(((-1 : ℂ) ^ m) • deltaOp m T)) x, x⟫_ℂ =
        -((-1 : ℝ) ^ m *
          ∑ k ∈ Finset.range (m + 1),
            (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ‖(T ^ k) x‖ ^ 2) := by
    rw [FunLike.coe_neg, Pi.neg_apply, FunLike.coe_smul, Pi.smul_apply,
      inner_neg_left, inner_smul_left, Complex.neg_re]
    have hconj : (starRingEnd ℂ) ((-1 : ℂ) ^ m) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by simp
    rw [hconj, Complex.re_ofReal_mul, re_inner_deltaOp_self]
  rw [hre]
  constructor <;> intro h <;> linarith

/-- `T` is an `m`-expansion iff `∑_{k=0}^m (-1)^k C(m, k) ‖T^k x‖^2 ≤ 0` for all `x`. -/
theorem isMExpansion_iff_forall [CompleteSpace H] (m : ℕ) (T : H →L[ℂ] H) :
    IsMExpansion m T ↔
      ∀ x : H,
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ‖(T ^ k) x‖ ^ 2 ≤ 0 := by
  rw [isMExpansion_iff]
  have hself : IsSelfAdjoint (-deltaOp m T) := (isSelfAdjoint_deltaOp m T).neg
  rw [isPositive_iff_re_inner_nonneg hself]
  refine forall_congr' fun x ↦ ?_
  rw [FunLike.coe_neg, Pi.neg_apply, inner_neg_left, Complex.neg_re,
    re_inner_deltaOp_self]
  constructor <;> intro h <;> linarith

/-- `T` is norm-increasing iff `T` is a `1`-expansion. -/
theorem isNormIncreasing_iff_isMExpansion_one [CompleteSpace H] (T : H →L[ℂ] H) :
    IsNormIncreasing T ↔ IsMExpansion 1 T := by
  rw [isNormIncreasing_iff, isMExpansion_iff_forall]
  refine forall_congr' fun x ↦ ?_
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, pow_one, Nat.choose_one_right,
    one_apply_eq_self]
  constructor <;> intro h <;> nlinarith [norm_nonneg x, norm_nonneg (T x)]

/-- Every `m`-isometry (in the canonical sense `ContinuousLinearMap.IsMIsometry`) is
`m`-concave. -/
theorem isMConcave_of_isMIsometry [CompleteSpace H] {m : ℕ} {T : H →L[ℂ] H}
    (h : T.IsMIsometry m) :
    IsMConcave m T := by
  rw [isMConcave_iff, (ContinuousLinearMap.isMIsometry_iff m T).mp h, neg_zero]
  exact (isPositive_iff_re_inner_nonneg (IsSelfAdjoint.zero _)).mpr (by simp)

/-- Every `m`-isometry (in the canonical sense `ContinuousLinearMap.IsMIsometry`) is an
`m`-expansion. -/
theorem isMExpansion_of_isMIsometry [CompleteSpace H] {m : ℕ} {T : H →L[ℂ] H}
    (h : T.IsMIsometry m) :
    IsMExpansion m T := by
  rw [isMExpansion_iff, (deltaOp_eq_zero_iff_isMIsometry m T).mpr h, neg_zero]
  exact (isPositive_iff_re_inner_nonneg (IsSelfAdjoint.zero _)).mpr (by simp)

/-! ### Finite differences, spectral bound, and Shimorin [S2001, Proposition 3.4] -/

/-- The `m`-th forward difference of a `ℕ`-indexed real sequence. -/
private def iterDiff : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, a, n => a n
  | m + 1, a, n => iterDiff m a (n + 1) - iterDiff m a n

private theorem iterDiff_succ_shift (m : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    iterDiff (m + 1) a n = iterDiff m (fun k ↦ a (k + 1) - a k) n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [iterDiff, ih (n + 1), ih n]
    rfl

private theorem iterDiff_eq_sum (m : ℕ) (a : ℕ → ℝ) (n : ℕ) :
    iterDiff m a n =
      (-1 : ℝ) ^ m *
        ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * a (n + k) := by
  induction m generalizing n with
  | zero => simp [iterDiff]
  | succ m ih =>
    rw [iterDiff, ih (n + 1), ih n]
    have hsplit :
        ∑ k ∈ Finset.range (m + 2), (-1 : ℝ) ^ k * (Nat.choose (m + 1) k : ℝ) * a (n + k) =
          (∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * a (n + k)) -
            (∑ k ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * a (n + 1 + k)) := by
      rw [Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        one_mul, add_zero]
      have hterm :
          ∑ k ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (k + 1) * (Nat.choose (m + 1) (k + 1) : ℝ) * a (n + (k + 1)) =
            (∑ k ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ (k + 1) * (Nat.choose m k : ℝ) * a (n + 1 + k)) +
              ∑ k ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) * a (n + (k + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
        have hidx : n + (k + 1) = n + 1 + k := by omega
        rw [hidx]
        ring
      rw [hterm]
      have h1 :
          ∑ k ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (k + 1) * (Nat.choose m k : ℝ) * a (n + 1 + k) =
            -(∑ k ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * a (n + 1 + k)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [pow_succ]; ring
      have h2 :
          (∑ k ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (k + 1) * (Nat.choose m (k + 1) : ℝ) * a (n + (k + 1))) + a n =
            ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * a (n + k) := by
        rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m), Nat.cast_zero,
          mul_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
          one_mul, add_zero]
      linarith
    rw [hsplit, pow_succ]
    ring

private theorem sum_range_choose_eq (n j : ℕ) :
    ∑ k ∈ Finset.range n, (Nat.choose k j : ℝ) = (Nat.choose n (j + 1) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add, add_comm]

private theorem le_newton_sum_of_iterDiff_nonpos (m : ℕ) (a : ℕ → ℝ)
    (h : ∀ n : ℕ, iterDiff m a n ≤ 0) :
    ∀ n : ℕ, a n ≤ ∑ j ∈ Finset.range m, (Nat.choose n j : ℝ) * iterDiff j a 0 := by
  induction m generalizing a with
  | zero =>
    intro n
    simpa [iterDiff] using h n
  | succ m ih =>
    intro n
    let b : ℕ → ℝ := fun k ↦ a (k + 1) - a k
    have hb : ∀ k : ℕ, iterDiff m b k ≤ 0 := fun k ↦ by
      rw [← iterDiff_succ_shift]
      exact h k
    have hstep := ih b hb
    have htele : a n = a 0 + ∑ k ∈ Finset.range n, b k := by
      have ht := Finset.sum_range_sub a n
      linarith
    calc
      a n = a 0 + ∑ k ∈ Finset.range n, b k := htele
      _ ≤ a 0 + ∑ k ∈ Finset.range n,
            ∑ j ∈ Finset.range m, (Nat.choose k j : ℝ) * iterDiff j b 0 := by
          gcongr with k _
          exact hstep k
      _ = a 0 + ∑ j ∈ Finset.range m,
            (∑ k ∈ Finset.range n, (Nat.choose k j : ℝ)) * iterDiff j b 0 := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
      _ = a 0 + ∑ j ∈ Finset.range m, (Nat.choose n (j + 1) : ℝ) * iterDiff (j + 1) a 0 := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sum_range_choose_eq, iterDiff_succ_shift]
      _ = ∑ j ∈ Finset.range (m + 1), (Nat.choose n j : ℝ) * iterDiff j a 0 := by
          rw [Finset.sum_range_succ']
          simp [iterDiff, add_comm]

private theorem choose_le_pow_succ (n j : ℕ) : (Nat.choose n j : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ j := by
  exact_mod_cast (Nat.choose_le_pow n j).trans (Nat.pow_le_pow_left (Nat.le_succ n) j)

/-- Helper: polynomial operator-norm bound on `‖T ^ n‖` for an `m`-concave operator `T`. -/
private theorem opNorm_pow_le_of_isMConcave [CompleteSpace H] {m : ℕ} {T : H →L[ℂ] H}
    (hC : IsMConcave m T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖T ^ n‖ ≤ C * ((n + 1 : ℝ) ^ m) := by
  have hC_all := (isMConcave_iff_forall m T).mp hC
  let M : ℝ := ∑ j ∈ Finset.range m, (1 + ‖T‖ ^ 2) ^ j
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ by positivity
  refine ⟨Real.sqrt M, Real.sqrt_nonneg M, fun n ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let a : ℕ → ℝ := fun k ↦ ‖(T ^ k) x‖ ^ 2
  have hdiff : ∀ k : ℕ, iterDiff m a k ≤ 0 := by
    intro k
    rw [iterDiff_eq_sum]
    have hkx := hC_all ((T ^ k) x)
    have hterm :
        ∀ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * a (k + j) =
            (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * ‖(T ^ j) ((T ^ k) x)‖ ^ 2 := by
      intro j _
      dsimp only [a]
      rw [Nat.add_comm k j, pow_add]
      rfl
    rw [Finset.sum_congr rfl hterm]
    exact hkx
  have ha_le : a n ≤ ∑ j ∈ Finset.range m, (Nat.choose n j : ℝ) * iterDiff j a 0 :=
    le_newton_sum_of_iterDiff_nonpos m a hdiff n
  have hiter_le : ∀ j : ℕ, iterDiff j a 0 ≤ (1 + ‖T‖ ^ 2) ^ j * ‖x‖ ^ 2 := by
    intro j
    rw [iterDiff_eq_sum]
    have hzero :
        (-1 : ℝ) ^ j *
            ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * a (0 + k) =
          (-1 : ℝ) ^ j *
            ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * a k := by
      simp only [zero_add]
    rw [hzero]
    calc
      (-1 : ℝ) ^ j *
          ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * a k
          ≤ |(-1 : ℝ) ^ j *
              ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * a k| :=
            le_abs_self _
      _ = |∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * a k| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ ≤ ∑ k ∈ Finset.range (j + 1),
            |(-1 : ℝ) ^ k * (Nat.choose j k : ℝ) * a k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range (j + 1), (Nat.choose j k : ℝ) * ‖(T ^ k) x‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (sq_nonneg _)]
      _ ≤ ∑ k ∈ Finset.range (j + 1),
            (Nat.choose j k : ℝ) * ((‖T‖ ^ 2) ^ k * ‖x‖ ^ 2) := by
            gcongr with k _
            have h1 : ‖(T ^ k) x‖ ≤ ‖T‖ ^ k * ‖x‖ := norm_pow_apply_le T k x
            have h2 : ‖(T ^ k) x‖ ^ 2 ≤ (‖T‖ ^ k * ‖x‖) ^ 2 :=
              sq_le_sq' (by nlinarith [norm_nonneg ((T ^ k) x), norm_nonneg T, norm_nonneg x]) h1
            have hpow_eq : (‖T‖ ^ k * ‖x‖) ^ 2 = (‖T‖ ^ 2) ^ k * ‖x‖ ^ 2 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
            linarith
      _ = (∑ k ∈ Finset.range (j + 1), (Nat.choose j k : ℝ) * (‖T‖ ^ 2) ^ k) * ‖x‖ ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (1 + ‖T‖ ^ 2) ^ j * ‖x‖ ^ 2 := by
            rw [add_comm 1 (‖T‖ ^ 2), add_pow]
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, mul_comm]
  have hsq : ‖(T ^ n) x‖ ^ 2 ≤ (Real.sqrt M * ((n + 1 : ℝ) ^ m) * ‖x‖) ^ 2 := by
    have h1 : a n ≤ M * ((n + 1 : ℝ) ^ m) * ‖x‖ ^ 2 := by
      calc
        a n ≤ ∑ j ∈ Finset.range m, (Nat.choose n j : ℝ) * iterDiff j a 0 := ha_le
        _ ≤ ∑ j ∈ Finset.range m,
              ((n + 1 : ℝ) ^ m) * ((1 + ‖T‖ ^ 2) ^ j * ‖x‖ ^ 2) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_lt : j ≤ m := le_of_lt (Finset.mem_range.mp hj)
            have hch : (Nat.choose n j : ℝ) ≤ (n + 1 : ℝ) ^ m := by
              calc
                (Nat.choose n j : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ j := choose_le_pow_succ n j
                _ = (n + 1 : ℝ) ^ j := by push_cast; rfl
                _ ≤ (n + 1 : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hj_lt
            calc
              (Nat.choose n j : ℝ) * iterDiff j a 0
                  ≤ (Nat.choose n j : ℝ) * ((1 + ‖T‖ ^ 2) ^ j * ‖x‖ ^ 2) :=
                    mul_le_mul_of_nonneg_left (hiter_le j) (Nat.cast_nonneg _)
              _ ≤ ((n + 1 : ℝ) ^ m) * ((1 + ‖T‖ ^ 2) ^ j * ‖x‖ ^ 2) :=
                    mul_le_mul_of_nonneg_right hch (by positivity)
        _ = M * ((n + 1 : ℝ) ^ m) * ‖x‖ ^ 2 := by
            simp only [M, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hpow_le_sq : (n + 1 : ℝ) ^ m ≤ ((n + 1 : ℝ) ^ m) ^ 2 := by
      have hge : (1 : ℝ) ≤ (n + 1 : ℝ) ^ m := one_le_pow₀ (by linarith)
      nlinarith
    calc
      ‖(T ^ n) x‖ ^ 2 = a n := rfl
      _ ≤ M * ((n + 1 : ℝ) ^ m) * ‖x‖ ^ 2 := h1
      _ ≤ M * ((n + 1 : ℝ) ^ m) ^ 2 * ‖x‖ ^ 2 := by gcongr
      _ = (Real.sqrt M * ((n + 1 : ℝ) ^ m) * ‖x‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hM_nonneg]
  have hnonneg : 0 ≤ Real.sqrt M * ((n + 1 : ℝ) ^ m) * ‖x‖ := by positivity
  nlinarith [norm_nonneg ((T ^ n) x)]

/-- The spectrum of an `m`-concave operator (`1 ≤ m`) is contained in the closed unit disc. -/
theorem spectrum_subset_closedUnitBall_of_isMConcave [CompleteSpace H] {m : ℕ} (hm : 1 ≤ m)
    {T : H →L[ℂ] H} (hC : IsMConcave m T) :
    ∀ z ∈ spectrum ℂ T, ‖z‖ ≤ 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  intro z hz
  by_contra hgt
  push Not at hgt
  have hz_pos : 0 < ‖z‖ := zero_lt_one.trans hgt
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  rcases opNorm_pow_le_of_isMConcave hC with ⟨C, hC_nonneg, hpow_bound⟩
  let r : ℝ := ‖z‖⁻¹
  have hr_nonneg : 0 ≤ r := inv_nonneg.mpr hz_pos.le
  have hr_lt_one : r < 1 := inv_lt_one_of_one_lt₀ hgt
  have hsum_dom : Summable (fun n : ℕ ↦ r * C * ((n + 1 : ℝ) ^ (d + 1)) * r ^ n) := by
    have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (d + 1)) * r ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one (d + 1) (by rwa [Real.norm_of_nonneg hr_nonneg])
    have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ (d + 1)) * r ^ (n + 1)) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ (d + 1)) * r ^ n) 1).mpr h1
    refine (hshift.mul_left C).congr fun n ↦ ?_
    push_cast
    rw [pow_succ']
    ring
  let term : ℕ → (H →L[ℂ] H) := fun n ↦ (z⁻¹ ^ (n + 1)) • (T ^ n)
  have hterm_norm : ∀ n : ℕ, ‖term n‖ ≤ r * C * ((n + 1 : ℝ) ^ (d + 1)) * r ^ n := by
    intro n
    rw [norm_smul, norm_pow, norm_inv]
    calc
      r ^ (n + 1) * ‖T ^ n‖ ≤ r ^ (n + 1) * (C * ((n + 1 : ℝ) ^ (d + 1))) :=
        mul_le_mul_of_nonneg_left (hpow_bound n) (by positivity)
      _ = r * C * ((n + 1 : ℝ) ^ (d + 1)) * r ^ n := by rw [pow_succ']; ring
  have hsummable : Summable term := Summable.of_norm_bounded hsum_dom hterm_norm
  let R : H →L[ℂ] H := ∑' n : ℕ, term n
  have htend_rem : Tendsto (fun N : ℕ ↦ (z⁻¹ ^ N) • (T ^ N)) atTop (𝓝 0) := by
    have h0' : Tendsto (fun N : ℕ ↦ C * ((N + 1 : ℝ) ^ (d + 1)) * r ^ N) atTop (𝓝 0) := by
      have hne : r ≠ 0 := inv_ne_zero hz_pos.ne'
      have h := hsum_dom.tendsto_atTop_zero.const_mul r⁻¹
      simp only [mul_zero] at h
      refine h.congr fun N ↦ ?_
      field_simp [hne]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) h0'
    rw [norm_smul, norm_pow, norm_inv]
    calc
      r ^ N * ‖T ^ N‖ ≤ r ^ N * (C * ((N + 1 : ℝ) ^ (d + 1))) :=
        mul_le_mul_of_nonneg_left (hpow_bound N) (by positivity)
      _ = C * ((N + 1 : ℝ) ^ (d + 1)) * r ^ N := by ring
  let A : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) z - T
  have hA_eq : A = z • (1 : H →L[ℂ] H) - T := by
    simp [A, Algebra.algebraMap_eq_smul_one]
  have hpartial_left :
      ∀ N : ℕ, A * (∑ n ∈ Finset.range N, term n) = 1 - (z⁻¹ ^ N) • (T ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, hA_eq, sub_mul, smul_mul_assoc, one_mul]
      dsimp only [term]
      rw [smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul,
        mul_smul_comm, ← pow_succ' T N]
      abel
  have hpartial_right :
      ∀ N : ℕ, (∑ n ∈ Finset.range N, term n) * A = 1 - (z⁻¹ ^ N) • (T ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih, hA_eq, mul_sub, mul_smul_comm, mul_one]
      dsimp only [term]
      rw [smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul,
        smul_mul_assoc, ← pow_succ T N]
      abel
  have hAR : A * R = 1 := by
    have h1 : Tendsto (fun N : ℕ ↦ A * ∑ n ∈ Finset.range N, term n) atTop (𝓝 (A * R)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.comp
        hsummable.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ ↦ (1 : H →L[ℂ] H) - (z⁻¹ ^ N) • (T ^ N)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub htend_rem
    exact tendsto_nhds_unique h1 (h2.congr fun N ↦ (hpartial_left N).symm)
  have hRA : R * A = 1 := by
    have h1 : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, term n) * A) atTop (𝓝 (R * A)) :=
      (continuous_id.mul continuous_const).continuousAt.tendsto.comp
        hsummable.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ ↦ (1 : H →L[ℂ] H) - (z⁻¹ ^ N) • (T ^ N)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub htend_rem
    exact tendsto_nhds_unique h1 (h2.congr fun N ↦ (hpartial_right N).symm)
  exact hz ⟨⟨A, R, hAR, hRA⟩, rfl⟩

/-- The `m`-th forward difference of a `ℤ`-indexed real sequence. -/
private def iterDiffZ : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0, a, k => a k
  | m + 1, a, k => iterDiffZ m a (k + 1) - iterDiffZ m a k

private theorem iterDiffZ_eq_sum (m : ℕ) (a : ℤ → ℝ) (k : ℤ) :
    iterDiffZ m a k =
      (-1 : ℝ) ^ m *
        ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * a (k + j) := by
  have hshift : ∀ r : ℕ, iterDiffZ r a k = iterDiff r (fun n : ℕ ↦ a (k + n)) 0 := by
    intro r
    induction r generalizing k with
    | zero => simp [iterDiffZ, iterDiff]
    | succ r ih =>
      rw [iterDiffZ, ih (k + 1), ih k, iterDiff]
      congr 1
      clear ih
      suffices ∀ (s : ℕ) (n : ℕ),
          iterDiff s (fun t : ℕ ↦ a (k + 1 + t)) n = iterDiff s (fun t : ℕ ↦ a (k + t)) (n + 1) by
        exact this r 0
      intro s
      induction s with
      | zero =>
        intro n
        simp only [iterDiff]
        congr 1
        omega
      | succ s ihs =>
        intro n
        simp only [iterDiff, ihs]
  rw [hshift m, iterDiff_eq_sum]
  simp

/-- Discrete Liouville lemma: any nonnegative monotone `ℤ`-indexed sequence with nonpositive
`m`-th forward difference (`1 ≤ m`) is constant. -/
private theorem const_of_nonneg_monotone_iterDiffZ_nonpos {m : ℕ} (hm : 1 ≤ m) (a : ℤ → ℝ)
    (h0 : ∀ k : ℤ, 0 ≤ a k) (hmono : ∀ k : ℤ, a k ≤ a (k + 1))
    (hdiff : ∀ k : ℤ, iterDiffZ m a k ≤ 0) :
    ∀ k : ℤ, a (k + 1) = a k := by
  have hanti : Antitone (fun n : ℕ ↦ a (-(n : ℤ))) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have h1 := hmono (-(n + 1 : ℤ))
    have hidx : -(n + 1 : ℤ) + 1 = -(n : ℤ) := by omega
    rwa [hidx] at h1
  have hbdd : BddBelow (Set.range (fun n : ℕ ↦ a (-(n : ℤ)))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 _⟩
  let L : ℝ := ⨅ n : ℕ, a (-(n : ℤ))
  have htend0 : Tendsto (fun n : ℕ ↦ a (-(n : ℤ))) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti hbdd
  have htend : ∀ k : ℤ, Tendsto (fun n : ℕ ↦ a (k - (n : ℤ))) atTop (𝓝 L) := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using htend0
    | succ i ih =>
      rw [← tendsto_add_atTop_iff_nat 1]
      refine ih.congr fun n ↦ ?_
      congr 1
      omega
    | pred i ih =>
      have h1 := (tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ a (-(i : ℤ) - (n : ℤ))) 1).mpr ih
      refine h1.congr fun n ↦ ?_
      congr 1
      omega
  have htend_diff : ∀ j : ℕ, 1 ≤ j →
      ∀ k : ℤ, Tendsto (fun n : ℕ ↦ iterDiffZ j a (k - (n : ℤ))) atTop (𝓝 0) := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · intro k
        have hsub : Tendsto (fun n : ℕ ↦ a (k + 1 - (n : ℤ)) - a (k - (n : ℤ))) atTop
            (𝓝 (L - L)) := (htend (k + 1)).sub (htend k)
        rw [sub_self] at hsub
        refine hsub.congr fun n ↦ ?_
        simp only [iterDiffZ]
        congr 2
        omega
      · intro k
        have hsub : Tendsto
            (fun n : ℕ ↦ iterDiffZ j a (k + 1 - (n : ℤ)) - iterDiffZ j a (k - (n : ℤ)))
            atTop (𝓝 (0 - 0)) := (ih hjpos (k + 1)).sub (ih hjpos k)
        rw [sub_self] at hsub
        refine hsub.congr fun n ↦ ?_
        simp only [iterDiffZ]
        congr 2
        omega
  have hdesc : ∀ j : ℕ, 1 ≤ j → (∀ k : ℤ, iterDiffZ (j + 1) a k ≤ 0) →
      ∀ k : ℤ, iterDiffZ j a k ≤ 0 := by
    intro j hj hjp k
    have hle : ∀ n : ℕ, iterDiffZ j a k ≤ iterDiffZ j a (k - (n : ℤ)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        have hstep := hjp (k - ((n + 1 : ℕ) : ℤ))
        simp only [iterDiffZ] at hstep
        have hidx : k - ((n + 1 : ℕ) : ℤ) + 1 = k - (n : ℤ) := by omega
        rw [hidx] at hstep
        linarith
    exact ge_of_tendsto' (htend_diff j hj k) hle
  have h1 : ∀ k : ℤ, iterDiffZ 1 a k ≤ 0 := by
    clear h0 hmono hanti hbdd htend0 htend
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact hdiff
      · exact ih hmpos (hdesc m hmpos hdiff)
  intro k
  have hle := h1 k
  simp only [iterDiffZ] at hle
  linarith [hmono k]

/-- Shimorin [S2001, Proposition 3.4] (invertible case): an invertible, norm-increasing,
`m`-concave operator (`1 ≤ m`) is an isometry. -/
theorem isometry_of_isUnit_isNormIncreasing_isMConcave [CompleteSpace H] {m : ℕ} (hm : 1 ≤ m)
    {T : H →L[ℂ] H} (hU : IsUnit T) (hNI : IsNormIncreasing T) (hC : IsMConcave m T) :
    Isometry T := by
  rcases hU with ⟨u, hu⟩
  have hC_all := (isMConcave_iff_forall m T).mp hC
  refine AddMonoidHomClass.isometry_of_norm T fun x ↦ ?_
  let a : ℤ → ℝ := fun k ↦ ‖((u ^ k : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) x‖ ^ 2
  have h0 : ∀ k : ℤ, 0 ≤ a k := fun k ↦ sq_nonneg _
  have hmono : ∀ k : ℤ, a k ≤ a (k + 1) := by
    intro k
    have hstep : (((u ^ (k + 1) : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) x) =
        T (((u ^ k : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) x) := by
      rw [add_comm k 1, zpow_one_add, Units.val_mul, hu]
      rfl
    have hn : ‖((u ^ k : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) x‖ ≤
        ‖((u ^ (k + 1) : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) x‖ := by
      rw [hstep]
      exact isNormIncreasing_iff.mp hNI _
    exact sq_le_sq' (by linarith [norm_nonneg (((u ^ k : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) x)]) hn
  have hdiff : ∀ k : ℤ, iterDiffZ m a k ≤ 0 := by
    intro k
    rw [iterDiffZ_eq_sum]
    have hkx := hC_all (((u ^ k : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) x)
    have hterm :
        ∀ j ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * a (k + j) =
            (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) *
              ‖(T ^ j) (((u ^ k : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) x)‖ ^ 2 := by
      intro j _
      dsimp only [a]
      have hpow : (((u ^ (k + (j : ℤ)) : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) x) =
          (T ^ j) (((u ^ k : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) x) := by
        rw [add_comm k (j : ℤ), zpow_add, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, hu]
        rfl
      rw [hpow]
    rw [Finset.sum_congr rfl hterm]
    exact hkx
  have hconst := const_of_nonneg_monotone_iterDiffZ_nonpos hm a h0 hmono hdiff 0
  have ha0 : a 0 = ‖x‖ ^ 2 := by simp [a]
  have ha1 : a 1 = ‖T x‖ ^ 2 := by simp [a, hu]
  rw [zero_add, ha1, ha0] at hconst
  nlinarith [norm_nonneg (T x), norm_nonneg x]

/-- Shimorin [S2001, Proposition 3.4]: for a norm-increasing `m`-concave operator (`1 ≤ m`),
its hyper-range reduces `T` and `T` restricts to an isometry on `T.hyperrange`. -/
theorem isReducing_hyperrange_of_isNormIncreasing_isMConcave [CompleteSpace H] {m : ℕ}
    (hm : 1 ≤ m) {T : H →L[ℂ] H} (hNI : IsNormIncreasing T) (hC : IsMConcave m T) :
    T.hyperrange.IsReducing (T : Module.End ℂ H) ∧
      Isometry (T.restrict (fun _ hx ↦ T.mapsTo_hyperrange hx)) := by
  have hL : T.IsLeftInvertible := hNI.isLeftInvertible
  have hclosed : IsClosed (T.hyperrange : Set H) := IsLeftInvertible.isClosed_hyperrange hL
  have : CompleteSpace T.hyperrange := hclosed.completeSpace_coe
  let S : T.hyperrange →L[ℂ] T.hyperrange := T.restrict (fun _ hx ↦ T.mapsTo_hyperrange hx)
  have hS_inj : Function.Injective S := fun x y hxy ↦
    Subtype.ext (hL.injective (congrArg Subtype.val hxy))
  have hS_surj : Function.Surjective S := IsLeftInvertible.surjective_restrict_hyperrange hL
  have hS_unit : IsUnit S := isUnit_of_bijective hS_inj hS_surj
  have hS_NI : IsNormIncreasing S :=
    isNormIncreasing_iff.mpr fun x ↦ isNormIncreasing_iff.mp hNI x.1
  have hS_pow : ∀ (k : ℕ) (x : T.hyperrange), ((S ^ k) x : H) = (T ^ k) x.1 := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ']
      exact (congrArg T (ih x) : T ((S ^ k) x).1 = T ((T ^ k) x.1))
  have hS_C : IsMConcave m S := by
    rw [isMConcave_iff_forall]
    intro x
    have hTx := (isMConcave_iff_forall m T).mp hC x.1
    have hterm :
        ∀ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ‖(S ^ k) x‖ ^ 2 =
            (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ‖(T ^ k) x.1‖ ^ 2 := by
      intro k _
      congr 2
      exact congrArg norm (hS_pow k x)
    rw [Finset.sum_congr rfl hterm]
    exact hTx
  have hS_iso : Isometry S :=
    isometry_of_isUnit_isNormIncreasing_isMConcave hm hS_unit hS_NI hS_C
  refine ⟨?_, hS_iso⟩
  rw [Submodule.isReducing_iff]
  refine ⟨fun _ hx ↦ T.mapsTo_hyperrange hx, ?_⟩
  intro y hy w hw
  rcases hS_surj ⟨w, hw⟩ with ⟨⟨z, hz⟩, hTz⟩
  have hTz_eq : T z = w := congrArg Subtype.val hTz
  rw [← hTz_eq]
  have hzy : ⟪z, y⟫_ℂ = 0 := hy z hz
  have hnorm_Tz : ‖T z‖ = ‖z‖ := by
    have h0 := hS_iso.dist_eq ⟨z, hz⟩ 0
    simpa [dist_eq_norm, S] using h0
  by_contra hne
  set c : ℂ := ⟪T z, T y⟫_ℂ
  have hc_pos : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  let M : ℝ := |‖T y‖ ^ 2 - ‖y‖ ^ 2| + 1
  have hM_pos : 0 < M := by positivity
  let r : ℝ := M⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hM_pos
  let t : ℂ := ((-r : ℝ) : ℂ) * starRingEnd ℂ c
  have hLHS : ‖z + t • y‖ ^ 2 = ‖z‖ ^ 2 + ‖t‖ ^ 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), inner_smul_right, hzy, mul_zero, map_zero, mul_zero, add_zero,
      norm_smul, mul_pow]
  have hRHS : ‖T (z + t • y)‖ ^ 2 =
      ‖z‖ ^ 2 + 2 * Complex.re (t * c) + ‖t‖ ^ 2 * ‖T y‖ ^ 2 := by
    rw [map_add, map_smul, norm_add_sq (𝕜 := ℂ), hnorm_Tz, inner_smul_right, norm_smul, mul_pow]
    rfl
  have hineq : ‖z + t • y‖ ^ 2 ≤ ‖T (z + t • y)‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (z + t • y), norm_nonneg (T (z + t • y))])
      (isNormIncreasing_iff.mp hNI (z + t • y))
  rw [hLHS, hRHS] at hineq
  have htc : Complex.re (t * c) = -r * ‖c‖ ^ 2 := by
    dsimp only [t]
    rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  have htnorm : ‖t‖ ^ 2 = r ^ 2 * ‖c‖ ^ 2 := by
    dsimp only [t]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr_pos,
      RCLike.norm_conj, mul_pow]
  have hbound : 2 * r * ‖c‖ ^ 2 ≤ r ^ 2 * ‖c‖ ^ 2 * (‖T y‖ ^ 2 - ‖y‖ ^ 2) := by
    rw [htc, htnorm] at hineq
    linarith
  have h2 : 2 ≤ r * (‖T y‖ ^ 2 - ‖y‖ ^ 2) := by
    have hr_c : 0 < r * ‖c‖ ^ 2 := mul_pos hr_pos hc_pos
    nlinarith
  have hlt1 : r * (‖T y‖ ^ 2 - ‖y‖ ^ 2) < 1 := by
    calc
      r * (‖T y‖ ^ 2 - ‖y‖ ^ 2) ≤ r * |‖T y‖ ^ 2 - ‖y‖ ^ 2| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hr_pos.le
      _ < r * M := mul_lt_mul_of_pos_left (by simp [M]) hr_pos
      _ = 1 := inv_mul_cancel₀ hM_pos.ne'
  linarith

/-- An operator on a complex Hilbert space is unitary iff it is a surjective isometry. -/
theorem mem_unitary_iff_isometry_and_surjective [CompleteSpace H] (U : H →L[ℂ] H) :
    U ∈ unitary (H →L[ℂ] H) ↔ Isometry U ∧ Function.Surjective U := by
  rw [Unitary.mem_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨AddMonoidHomClass.isometry_of_norm U fun x ↦ ?_, fun y ↦ ?_⟩
    · have hsq : ‖U x‖ ^ 2 = ‖x‖ ^ 2 := by
        calc
          ‖U x‖ ^ 2 = Complex.re ⟪U x, U x⟫_ℂ := (re_inner_self_eq_norm_sq (U x)).symm
          _ = Complex.re ⟪(star U * U) x, x⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint]
            change Complex.re ⟪U x, U x⟫_ℂ = Complex.re ⟪U.adjoint (U x), x⟫_ℂ
            rw [ContinuousLinearMap.adjoint_inner_left]
          _ = Complex.re ⟪x, x⟫_ℂ := by rw [h1]; rfl
          _ = ‖x‖ ^ 2 := re_inner_self_eq_norm_sq x
      nlinarith [norm_nonneg (U x), norm_nonneg x]
    · refine ⟨(star U) y, ?_⟩
      simpa using DFunLike.congr_fun h2 y
  · rintro ⟨hiso, hsurj⟩
    let Uli : H →ₗᵢ[ℂ] H :=
      { toLinearMap := U.toLinearMap
        norm_map' := fun x ↦ by simpa [dist_eq_norm] using hiso.dist_eq x 0 }
    have h1 : star U * U = 1 := by
      ext x
      apply ext_inner_right ℂ
      intro y
      rw [ContinuousLinearMap.star_eq_adjoint]
      change ⟪U.adjoint (U x), y⟫_ℂ = ⟪x, y⟫_ℂ
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact Uli.inner_map_map x y
    have h2 : U * star U = 1 := by
      ext y
      rcases hsurj y with ⟨x, rfl⟩
      have hx : (star U * U) x = x := by simpa using DFunLike.congr_fun h1 x
      change U ((star U) (U x)) = U x
      exact congrArg U hx
    exact ⟨h1, h2⟩

/-- An analytic operator has no nonzero eigenvectors. -/
theorem IsAnalytic.eq_zero_of_apply_eq_smul {T : H →L[ℂ] H} (hA : IsAnalytic T)
    {μ : ℂ} (hμ : μ ≠ 0) {x : H} (hx : T x = μ • x) :
    x = 0 := by
  have hpow : ∀ n : ℕ, (T ^ n) x = (μ ^ n) • x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hx, smul_smul, pow_succ]
  have hmem : x ∈ T.hyperrange := by
    rw [ContinuousLinearMap.mem_hyperrange_iff]
    intro n
    refine ⟨(μ⁻¹ ^ n) • x, ?_⟩
    rw [map_smul, hpow n, smul_smul, ← mul_pow, inv_mul_cancel₀ hμ, one_pow, one_smul]
  rw [isAnalytic_iff.mp hA, Submodule.mem_bot] at hmem
  exact hmem

/-- An analytic operator has no nonzero eigenvalues in its point spectrum. -/
theorem IsAnalytic.not_mem_pointSpectrum_of_ne_zero {T : H →L[ℂ] H} (hA : IsAnalytic T)
    {μ : ℂ} (hμ : μ ≠ 0) :
    μ ∉ ContinuousLinearMap.pointSpectrum ℂ T := by
  rw [ContinuousLinearMap.mem_pointSpectrum_iff]
  intro hker
  rw [ne_eq, Submodule.eq_bot_iff] at hker
  apply hker
  intro x hx
  have hTx : T x = μ • x := sub_eq_zero.mp (by simpa using hx)
  exact hA.eq_zero_of_apply_eq_smul hμ hTx

end Papers.arxiv_2501_01296
