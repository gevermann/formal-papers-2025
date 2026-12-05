module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Papers.arxiv_2510_15546.FormBounds

import Mathlib.Tactic.FinCases

/-!
# Uniformly Elliptic Weight Similarity and Intended-Domain Witness

Formalizes the uniformly elliptic weight similarity in the single fixed unweighted space
`skewL2Subspace` (`0 < c_k ≤ m_k(σ) ≤ C_k < ∞`) and the concrete non-vacuous witness on
`triangleFlagComplex` from Section 4.3 (`sec:normalization`) of Ennaceur and Jadlaoui
(`arXiv:2510.15546`).

## Main declarations

* `Papers.arxiv_2510_15546`: `weightSqrtOp`, `weightInvSqrtOp`, `weightSqrtOp_apply`,
  `weightInvSqrtOp_apply`, `isSelfAdjoint_weightSqrtOp`, `isPositive_weightSqrtOp`,
  `opNorm_weightSqrtOp_le`, `isSelfAdjoint_weightInvSqrtOp`, `isPositive_weightInvSqrtOp`,
  `opNorm_weightInvSqrtOp_le`, `weightSqrtCLE`, `weightSqrtCLE_apply`, `weightSqrtCLE_symm_apply`,
  `weightedToUnweightedIdCLE`, `weightedToUnweightedIdCLE_def`,
  `weightedToUnweightedIdCLE_apply`, `weightedToUnweightedIdCLE_symm_apply`,
  `unweightedToCochain_weightedToUnweightedIdCLE`, `elliptic_similarity_unweighted`,
  `elliptic_similarity_bounded`, `triangleFlagComplex_normalization_witness`.

## Source correspondence

Corresponds to `0712_v26.tex`:
* `\label{lem:elliptic-similarity}`: `weightSqrtOp`, `weightInvSqrtOp`,
  `opNorm_weightSqrtOp_le`, `opNorm_weightInvSqrtOp_le`, `weightSqrtCLE`,
  `weightedToUnweightedIdCLE`, `elliptic_similarity_unweighted`, `elliptic_similarity_bounded`.
* Concrete non-degenerate `2`-simplicial witness: `triangleFlagComplex_normalization_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2510_15546

/-! ### 1. Uniformly elliptic weight similarity -/

section EllipticSimilarity

variable {V : Type*} {n : ℕ}

private lemma skew_diag_memℓp {G : SimpleGraph V} {k : ℕ} (w : OrderedClique G k → ℝ)
    {M : ℝ} (hw : ∀ x, |w x| ≤ M) (u : skewL2Subspace G k) :
    Memℓp (fun x ↦ (w x : ℂ) * u.1 x) 2 ∧
      (∑' x, ‖(w x : ℂ) * u.1 x‖ ^ 2) ≤ (M * ‖u‖) ^ 2 := by
  have hu_sum : Summable fun x ↦ ‖u.1 x‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp u.1).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hu_tsum : ∑' x, ‖u.1 x‖ ^ 2 = ‖u‖ ^ 2 := by
    change ∑' x, ‖u.1 x‖ ^ 2 = ‖u.1‖ ^ 2
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u.1).symm
  have hpt : ∀ x, ‖(w x : ℂ) * u.1 x‖ ^ 2 ≤ M ^ 2 * ‖u.1 x‖ ^ 2 := fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw x) 2) (sq_nonneg _)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt (hu_sum.mul_left (M ^ 2))
  refine ⟨(memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
      (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum), ?_⟩
  exact (hsum.tsum_le_tsum hpt (hu_sum.mul_left (M ^ 2))).trans_eq
    (by rw [tsum_mul_left, hu_tsum, mul_pow])

private theorem isSelfAdjoint_skewDiag_of_apply {G : SimpleGraph V} {k : ℕ}
    (T : skewL2Subspace G k →L[ℂ] skewL2Subspace G k) (w : OrderedClique G k → ℝ)
    (hT : ∀ u x, (T u).1 x = (w x : ℂ) * u.1 x) : IsSelfAdjoint T := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦ ?_
  change ⟪(T u).1, v.1⟫_ℂ = ⟪u.1, (T v).1⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; refine tsum_congr fun x ↦ ?_
  change ⟪(T u).1 x, v.1 x⟫_ℂ = ⟪u.1 x, (T v).1 x⟫_ℂ
  rw [hT u x, hT v x, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

private theorem isPositive_skewDiag_of_apply {G : SimpleGraph V} {k : ℕ}
    (T : skewL2Subspace G k →L[ℂ] skewL2Subspace G k) (w : OrderedClique G k → ℝ)
    (hT : ∀ u x, (T u).1 x = (w x : ℂ) * u.1 x) (hw_nn : ∀ x, 0 ≤ w x) :
    T.IsPositive := by
  refine ContinuousLinearMap.isPositive_def'.mpr
    ⟨isSelfAdjoint_skewDiag_of_apply T w hT, fun u ↦ ?_⟩
  have hre : RCLike.re ⟪(T u).1, u.1⟫_ℂ =
      ∑' x, RCLike.reCLM ⟪(T u).1 x, u.1 x⟫_ℂ := by
    change RCLike.reCLM ⟪(T u).1, u.1⟫_ℂ = _
    rw [lp.inner_eq_tsum]
    exact RCLike.reCLM.map_tsum (lp.summable_inner (T u).1 u.1)
  change 0 ≤ RCLike.re ⟪(T u).1, u.1⟫_ℂ
  rw [hre]; refine tsum_nonneg fun x ↦ ?_
  have hterm : ⟪(T u).1 x, u.1 x⟫_ℂ = ((w x * ‖u.1 x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hT u x, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    calc u.1 x * ((w x : ℂ) * (starRingEnd ℂ) (u.1 x))
        = (w x : ℂ) * (‖u.1 x‖ : ℂ) ^ 2 := by rw [← Complex.mul_conj']; ring
      _ = ((w x * ‖u.1 x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hterm]; exact mul_nonneg (hw_nn x) (sq_nonneg _)

/-- Bounded weight operator `M_k^{1/2}` on unweighted `skewL2Subspace` when `m_k ≤ C_k`. -/
def weightSqrtOp (S : WeightedFlagComplex V n) (k : ℕ) {C_k : ℝ}
    (hC : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k, S.weightOnUnoriented s ≤ C_k) :
    skewL2Subspace S.graph.toSimpleGraph k →L[ℂ] skewL2Subspace S.graph.toSimpleGraph k :=
  let w : OrderedClique S.graph.toSimpleGraph k → ℝ := fun x ↦ Real.sqrt (S.weightOnClique x)
  have hw : ∀ x, |w x| ≤ Real.sqrt C_k := fun x ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((S.weightOnUnoriented_toUnoriented_eq x).symm.trans_le
      (hC x.toUnoriented))
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨⟨fun x ↦ (w x : ℂ) * u.1 x, (skew_diag_memℓp w hw u).1⟩,
        fun x π ↦ by
          have hu : u.1 (x.permute π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * u.1 x := u.2 x π
          change (w (x.permute π) : ℂ) * u.1 (x.permute π) =
            ((Equiv.Perm.sign π : ℤ) : ℂ) * ((w x : ℂ) * u.1 x)
          dsimp only [w]
          rw [S.weightOnClique_permute, hu]; ring⟩
      map_add' := fun u v ↦ by
        ext x
        change (w x : ℂ) * (u + v).1 x = (w x : ℂ) * u.1 x + (w x : ℂ) * v.1 x
        simp [mul_add]
      map_smul' := fun c u ↦ by
        ext x
        change (w x : ℂ) * (c • u).1 x = c * ((w x : ℂ) * u.1 x)
        simp [mul_left_comm] }
    (Real.sqrt C_k) fun u ↦ by
      refine (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg C_k) (norm_nonneg _))).mp ?_
      have hts : ‖(⟨fun x ↦ (w x : ℂ) * u.1 x, (skew_diag_memℓp w hw u).1⟩ :
          lp (fun _ : OrderedClique S.graph.toSimpleGraph k ↦ ℂ) 2)‖ ^ 2 =
          ∑' x, ‖(w x : ℂ) * u.1 x‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
            (⟨fun x ↦ (w x : ℂ) * u.1 x, (skew_diag_memℓp w hw u).1⟩ :
              lp (fun _ : OrderedClique S.graph.toSimpleGraph k ↦ ℂ) 2)
      exact hts.trans_le (skew_diag_memℓp w hw u).2

/-- Bounded inverse weight operator `M_k^{-1/2}` on unweighted `skewL2Subspace` when
`0 < c_k ≤ m_k`. -/
def weightInvSqrtOp (S : WeightedFlagComplex V n) (k : ℕ) {c_k : ℝ} (hc_pos : 0 < c_k)
    (hc : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k, c_k ≤ S.weightOnUnoriented s) :
    skewL2Subspace S.graph.toSimpleGraph k →L[ℂ] skewL2Subspace S.graph.toSimpleGraph k :=
  let w : OrderedClique S.graph.toSimpleGraph k → ℝ := fun x ↦ (Real.sqrt (S.weightOnClique x))⁻¹
  have hw : ∀ x, |w x| ≤ (Real.sqrt c_k)⁻¹ := fun x ↦ by
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_anti₀ (Real.sqrt_pos.mpr hc_pos) (Real.sqrt_le_sqrt
      ((hc x.toUnoriented).trans (S.weightOnUnoriented_toUnoriented_eq x).le))
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨⟨fun x ↦ (w x : ℂ) * u.1 x, (skew_diag_memℓp w hw u).1⟩,
        fun x π ↦ by
          have hu : u.1 (x.permute π) = ((Equiv.Perm.sign π : ℤ) : ℂ) * u.1 x := u.2 x π
          change (w (x.permute π) : ℂ) * u.1 (x.permute π) =
            ((Equiv.Perm.sign π : ℤ) : ℂ) * ((w x : ℂ) * u.1 x)
          dsimp only [w]
          rw [S.weightOnClique_permute, hu]; ring⟩
      map_add' := fun u v ↦ by
        ext x
        change (w x : ℂ) * (u + v).1 x = (w x : ℂ) * u.1 x + (w x : ℂ) * v.1 x
        simp [mul_add]
      map_smul' := fun c u ↦ by
        ext x
        change (w x : ℂ) * (c • u).1 x = c * ((w x : ℂ) * u.1 x)
        simp [mul_left_comm] }
    (Real.sqrt c_k)⁻¹ fun u ↦ by
      refine (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c_k)) (norm_nonneg _))).mp ?_
      have hts : ‖(⟨fun x ↦ (w x : ℂ) * u.1 x, (skew_diag_memℓp w hw u).1⟩ :
          lp (fun _ : OrderedClique S.graph.toSimpleGraph k ↦ ℂ) 2)‖ ^ 2 =
          ∑' x, ‖(w x : ℂ) * u.1 x‖ ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
            (⟨fun x ↦ (w x : ℂ) * u.1 x, (skew_diag_memℓp w hw u).1⟩ :
              lp (fun _ : OrderedClique S.graph.toSimpleGraph k ↦ ℂ) 2)
      exact hts.trans_le (skew_diag_memℓp w hw u).2

@[simp] theorem weightSqrtOp_apply (S : WeightedFlagComplex V n) (k : ℕ) {C_k : ℝ}
    (hC : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k, S.weightOnUnoriented s ≤ C_k)
    (u : skewL2Subspace S.graph.toSimpleGraph k) (x : OrderedClique S.graph.toSimpleGraph k) :
    (weightSqrtOp S k hC u).1 x = (Real.sqrt (S.weightOnClique x) : ℂ) * u.1 x := by rfl

@[simp] theorem weightInvSqrtOp_apply (S : WeightedFlagComplex V n) (k : ℕ) {c_k : ℝ}
    (hc_pos : 0 < c_k)
    (hc : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k, c_k ≤ S.weightOnUnoriented s)
    (u : skewL2Subspace S.graph.toSimpleGraph k) (x : OrderedClique S.graph.toSimpleGraph k) :
    (weightInvSqrtOp S k hc_pos hc u).1 x =
      (((Real.sqrt (S.weightOnClique x))⁻¹ : ℝ) : ℂ) * u.1 x := by rfl

theorem isSelfAdjoint_weightSqrtOp (S : WeightedFlagComplex V n) (k : ℕ) {C_k : ℝ}
    (hC : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k, S.weightOnUnoriented s ≤ C_k) :
    IsSelfAdjoint (weightSqrtOp S k hC) :=
  isSelfAdjoint_skewDiag_of_apply _ _ (weightSqrtOp_apply S k hC)

theorem isPositive_weightSqrtOp (S : WeightedFlagComplex V n) (k : ℕ) {C_k : ℝ}
    (hC : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k, S.weightOnUnoriented s ≤ C_k) :
    (weightSqrtOp S k hC).IsPositive :=
  isPositive_skewDiag_of_apply _ _ (weightSqrtOp_apply S k hC) fun _ ↦ Real.sqrt_nonneg _

theorem opNorm_weightSqrtOp_le (S : WeightedFlagComplex V n) (k : ℕ) {C_k : ℝ}
    (hC : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k, S.weightOnUnoriented s ≤ C_k) :
    ‖weightSqrtOp S k hC‖ ≤ Real.sqrt C_k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C_k) fun u ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C_k) (norm_nonneg _))).mp ?_
  have hts : ‖(weightSqrtOp S k hC u).1‖ ^ 2 =
      ∑' x, ‖(weightSqrtOp S k hC u).1 x‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (weightSqrtOp S k hC u).1
  change ‖(weightSqrtOp S k hC u).1‖ ^ 2 ≤ _
  rw [hts]
  simp_rw [weightSqrtOp_apply]
  exact (skew_diag_memℓp _ (fun x ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((S.weightOnUnoriented_toUnoriented_eq x).symm.trans_le
      (hC x.toUnoriented))) u).2

theorem isSelfAdjoint_weightInvSqrtOp (S : WeightedFlagComplex V n) (k : ℕ) {c_k : ℝ}
    (hc_pos : 0 < c_k)
    (hc : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k, c_k ≤ S.weightOnUnoriented s) :
    IsSelfAdjoint (weightInvSqrtOp S k hc_pos hc) :=
  isSelfAdjoint_skewDiag_of_apply _ _ (weightInvSqrtOp_apply S k hc_pos hc)

theorem isPositive_weightInvSqrtOp (S : WeightedFlagComplex V n) (k : ℕ) {c_k : ℝ}
    (hc_pos : 0 < c_k)
    (hc : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k, c_k ≤ S.weightOnUnoriented s) :
    (weightInvSqrtOp S k hc_pos hc).IsPositive :=
  isPositive_skewDiag_of_apply _ _ (weightInvSqrtOp_apply S k hc_pos hc) fun _ ↦
    inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem opNorm_weightInvSqrtOp_le (S : WeightedFlagComplex V n) (k : ℕ) {c_k : ℝ}
    (hc_pos : 0 < c_k)
    (hc : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k, c_k ≤ S.weightOnUnoriented s) :
    ‖weightInvSqrtOp S k hc_pos hc‖ ≤ (Real.sqrt c_k)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg c_k)) fun u ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c_k)) (norm_nonneg _))).mp ?_
  have hts : ‖(weightInvSqrtOp S k hc_pos hc u).1‖ ^ 2 =
      ∑' x, ‖(weightInvSqrtOp S k hc_pos hc u).1 x‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        (weightInvSqrtOp S k hc_pos hc u).1
  change ‖(weightInvSqrtOp S k hc_pos hc u).1‖ ^ 2 ≤ _
  rw [hts]
  simp_rw [weightInvSqrtOp_apply]
  exact (skew_diag_memℓp _ (fun x ↦ by
    rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    exact inv_anti₀ (Real.sqrt_pos.mpr hc_pos) (Real.sqrt_le_sqrt
      ((hc x.toUnoriented).trans (S.weightOnUnoriented_toUnoriented_eq x).le))) u).2

/-- Boundedly invertible continuous linear equivalence `M_k^{1/2}` on unweighted
`skewL2Subspace`. -/
def weightSqrtCLE (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) {c_k C_k : ℝ}
    (hc_pos : 0 < c_k)
    (hbounds : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k,
      c_k ≤ S.weightOnUnoriented s ∧ S.weightOnUnoriented s ≤ C_k) :
    skewL2Subspace S.graph.toSimpleGraph k ≃L[ℂ] skewL2Subspace S.graph.toSimpleGraph k :=
  { toFun := weightSqrtOp S k fun s ↦ (hbounds s).2
    invFun := weightInvSqrtOp S k hc_pos fun s ↦ (hbounds s).1
    map_add' := (weightSqrtOp S k fun s ↦ (hbounds s).2).map_add
    map_smul' := (weightSqrtOp S k fun s ↦ (hbounds s).2).map_smul
    left_inv := fun u ↦ by
      ext x
      have hpos : Real.sqrt (S.weightOnClique x) ≠ 0 :=
        (Real.sqrt_pos.mpr (S.weightOnClique_pos hk x)).ne'
      change (weightInvSqrtOp S k hc_pos (fun s ↦ (hbounds s).1)
        (weightSqrtOp S k (fun s ↦ (hbounds s).2) u)).1 x = u.1 x
      rw [weightInvSqrtOp_apply, weightSqrtOp_apply, ← mul_assoc, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hpos, Complex.ofReal_one, one_mul]
    right_inv := fun u ↦ by
      ext x
      have hpos : Real.sqrt (S.weightOnClique x) ≠ 0 :=
        (Real.sqrt_pos.mpr (S.weightOnClique_pos hk x)).ne'
      change (weightSqrtOp S k (fun s ↦ (hbounds s).2)
        (weightInvSqrtOp S k hc_pos (fun s ↦ (hbounds s).1) u)).1 x = u.1 x
      rw [weightSqrtOp_apply, weightInvSqrtOp_apply, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hpos, Complex.ofReal_one, one_mul]
    continuous_toFun := (weightSqrtOp S k fun s ↦ (hbounds s).2).continuous
    continuous_invFun := (weightInvSqrtOp S k hc_pos fun s ↦ (hbounds s).1).continuous }

@[simp] theorem weightSqrtCLE_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    {c_k C_k : ℝ} (hc_pos : 0 < c_k)
    (hbounds : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k,
      c_k ≤ S.weightOnUnoriented s ∧ S.weightOnUnoriented s ≤ C_k)
    (u : skewL2Subspace S.graph.toSimpleGraph k) :
    weightSqrtCLE S k hk hc_pos hbounds u =
      weightSqrtOp S k (fun s ↦ (hbounds s).2) u := by rfl

@[simp] theorem weightSqrtCLE_symm_apply (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    {c_k C_k : ℝ} (hc_pos : 0 < c_k)
    (hbounds : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k,
      c_k ≤ S.weightOnUnoriented s ∧ S.weightOnUnoriented s ≤ C_k)
    (u : skewL2Subspace S.graph.toSimpleGraph k) :
    (weightSqrtCLE S k hk hc_pos hbounds).symm u =
      weightInvSqrtOp S k hc_pos (fun s ↦ (hbounds s).1) u := by rfl

/-- Cochain-level identity equivalence `WeightedL2Cochain S k hk ≃L[ℂ] skewL2Subspace`
identifying elements with the same underlying cochain (`M_k^{-1/2}` as a topological isomorphism
onto unweighted `ℓ²`). -/
def weightedToUnweightedIdCLE (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n) {c_k C_k : ℝ}
    (hc_pos : 0 < c_k)
    (hbounds : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k,
      c_k ≤ S.weightOnUnoriented s ∧ S.weightOnUnoriented s ≤ C_k) :
    WeightedL2Cochain S k hk ≃L[ℂ] skewL2Subspace S.graph.toSimpleGraph k :=
  (unweightedToWeightedEquiv S k hk).symm.toContinuousLinearEquiv.trans
    (weightSqrtCLE S k hk hc_pos hbounds).symm

theorem weightedToUnweightedIdCLE_def (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    {c_k C_k : ℝ} (hc_pos : 0 < c_k)
    (hbounds : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k,
      c_k ≤ S.weightOnUnoriented s ∧ S.weightOnUnoriented s ≤ C_k) :
    weightedToUnweightedIdCLE S k hk hc_pos hbounds =
      (unweightedToWeightedEquiv S k hk).symm.toContinuousLinearEquiv.trans
        (weightSqrtCLE S k hk hc_pos hbounds).symm := by rfl

theorem weightedToUnweightedIdCLE_apply (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) {c_k C_k : ℝ} (hc_pos : 0 < c_k)
    (hbounds : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k,
      c_k ≤ S.weightOnUnoriented s ∧ S.weightOnUnoriented s ≤ C_k)
    (f : WeightedL2Cochain S k hk) :
    weightedToUnweightedIdCLE S k hk hc_pos hbounds f =
      (weightSqrtCLE S k hk hc_pos hbounds).symm ((unweightedToWeightedEquiv S k hk).symm f) := by
  rfl

theorem weightedToUnweightedIdCLE_symm_apply (S : WeightedFlagComplex V n) (k : ℕ)
    (hk : k ≤ n) {c_k C_k : ℝ} (hc_pos : 0 < c_k)
    (hbounds : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k,
      c_k ≤ S.weightOnUnoriented s ∧ S.weightOnUnoriented s ≤ C_k)
    (u : skewL2Subspace S.graph.toSimpleGraph k) :
    (weightedToUnweightedIdCLE S k hk hc_pos hbounds).symm u =
      unweightedToWeightedEquiv S k hk (weightSqrtCLE S k hk hc_pos hbounds u) := by
  rfl

@[simp] theorem unweightedToCochain_weightedToUnweightedIdCLE (S : WeightedFlagComplex V n)
    (k : ℕ) (hk : k ≤ n) {c_k C_k : ℝ} (hc_pos : 0 < c_k)
    (hbounds : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k,
      c_k ≤ S.weightOnUnoriented s ∧ S.weightOnUnoriented s ≤ C_k)
    (f : WeightedL2Cochain S k hk) :
    unweightedToCochain (weightedToUnweightedIdCLE S k hk hc_pos hbounds f) = f.toCochain := by
  ext x
  have hsqrt : (Real.sqrt (S.weightOnClique x) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (S.weightOnClique_pos hk x)).ne'
  rw [unweightedToCochain_def, weightedToUnweightedIdCLE_apply, weightSqrtCLE_symm_apply,
    weightInvSqrtOp_apply, Complex.ofReal_inv]
  change ((Real.sqrt (S.weightOnClique x))⁻¹ : ℂ) * f.toSkewLp.1 x *
    (Real.sqrt ((k + 1).factorial) : ℂ) = f.toCochain x
  rw [toSkewLp_apply_eq_sqrt_mul_toCochain f x, Real.sqrt_div (S.weightOnClique_nonneg x),
    Complex.ofReal_div]
  have hfac : (Real.sqrt ((k + 1).factorial) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
  field_simp [hsqrt, hfac]

/-- Within the single fixed space `skewL2Subspace S.graph.toSimpleGraph k`, the cochain-level
transport of `\Delta_k^{\mathrm{F}}` is conjugated to `\widetilde{\Delta}_k` by `M_k^{\pm 1/2}`,
with quantitative bounds `‖M_k^{1/2}‖ ≤ √C_k` and `‖M_k^{-1/2}‖ ≤ (√c_k)⁻¹`, identical spectra,
and intertwined semigroups. -/
theorem elliptic_similarity_unweighted (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) {c_k C_k : ℝ} (hc_pos : 0 < c_k)
    (hbounds : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k,
      c_k ≤ S.weightOnUnoriented s ∧ S.weightOnUnoriented s ≤ C_k) :
    let J := weightedToUnweightedIdCLE S k hk hc_pos hbounds
    let Mhalf := weightSqrtOp S k fun s ↦ (hbounds s).2
    let Minvhalf := weightInvSqrtOp S k hc_pos fun s ↦ (hbounds s).1
    ‖Mhalf‖ ≤ Real.sqrt C_k ∧ ‖Minvhalf‖ ≤ (Real.sqrt c_k)⁻¹ ∧
      (∀ u : (normHodgeBlockOpF S k hk hdeg).domain,
        ∃ hu : J.symm (Minvhalf u.1) ∈ (weightedHodgeBlockOpF S k hk hdeg).domain,
          normHodgeBlockOpF S k hk hdeg u =
            Mhalf (J (weightedHodgeBlockOpF S k hk hdeg ⟨J.symm (Minvhalf u.1), hu⟩))) ∧
      (normHodgeBlockOpF S k hk hdeg).spectrum = (weightedHodgeBlockOpF S k hk hdeg).spectrum ∧
      (∀ (t : ℝ≥0) (u : skewL2Subspace S.graph.toSimpleGraph k),
        normHodgeBlockSemigroup S k hk hdeg t u =
          Mhalf (J (weightedHodgeBlockSemigroup S k hk hdeg t (J.symm (Minvhalf u))))) := by
  intro J Mhalf Minvhalf
  have hJM : ∀ f : WeightedL2Cochain S k hk,
      Mhalf (J f) = (unweightedToWeightedEquiv S k hk).symm f := by
    intro f
    dsimp only [Mhalf, J]
    rw [weightedToUnweightedIdCLE_apply, ← weightSqrtCLE_apply S k hk hc_pos hbounds,
      ContinuousLinearEquiv.apply_symm_apply]
  have hJM_symm : ∀ u : skewL2Subspace S.graph.toSimpleGraph k,
      J.symm (Minvhalf u) = unweightedToWeightedEquiv S k hk u := by
    intro u
    dsimp only [J, Minvhalf]
    rw [weightedToUnweightedIdCLE_symm_apply, ← weightSqrtCLE_symm_apply S k hk hc_pos hbounds,
      ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨opNorm_weightSqrtOp_le S k fun s ↦ (hbounds s).2,
    opNorm_weightInvSqrtOp_le S k hc_pos fun s ↦ (hbounds s).1, fun u ↦ ?_,
    spectrum_normHodgeBlockOpF S k hk hdeg, fun t u ↦ ?_⟩
  · have hu' : u.1 ∈ (LinearPMap.unitaryConj (unweightedToWeightedEquiv S k hk).symm
        (weightedHodgeBlockOpF S k hk hdeg)).domain :=
      (unitaryConj_weightedHodgeBlockOpF S k hk hdeg).symm ▸ u.2
    have hu_w : unweightedToWeightedEquiv S k hk u.1 ∈
        (weightedHodgeBlockOpF S k hk hdeg).domain :=
      LinearPMap.mem_unitaryConj_domain_iff.mp hu'
    refine ⟨(hJM_symm u.1).symm ▸ hu_w, ?_⟩
    rw [hJM]
    have hcongr : (weightedHodgeBlockOpF S k hk hdeg)
          ⟨J.symm (Minvhalf u.1), (hJM_symm u.1).symm ▸ hu_w⟩ =
        (weightedHodgeBlockOpF S k hk hdeg) ⟨unweightedToWeightedEquiv S k hk u.1, hu_w⟩ :=
      congr_arg (weightedHodgeBlockOpF S k hk hdeg) (Subtype.ext (hJM_symm u.1))
    rw [hcongr]
    have heq := unitaryConj_weightedHodgeBlockOpF S k hk hdeg
    have happ : ∀ (A B : skewL2Subspace S.graph.toSimpleGraph k →ₗ.[ℂ]
        skewL2Subspace S.graph.toSimpleGraph k) (h : A = B) (x : B.domain),
        B x = A ⟨x.1, h.symm ▸ x.2⟩ := by rintro _ B rfl _; rfl
    rw [happ _ _ heq u, LinearPMap.unitaryConj_apply]; rfl
  · rw [hJM, hJM_symm, normHodgeBlockSemigroup_eq_conj]

/-- Bounded-regime operator similarity `M_k^{1/2} (J \Delta_k J^{-1}) M_k^{-1/2} =
\widetilde{\Delta}_k` inside `skewL2Subspace →L[ℂ] skewL2Subspace`. -/
theorem elliptic_similarity_bounded (S : WeightedFlagComplex V n) (k : ℕ) (hk : k ≤ n)
    (hdeg : S.HasFiniteUpDegrees) (hdn : HasBoundedRawDownDeg S k) (hup : HasBoundedRawUpDeg S k)
    {c_k C_k : ℝ} (hc_pos : 0 < c_k)
    (hbounds : ∀ s : UnorientedSimplex S.graph.toSimpleGraph k,
      c_k ≤ S.weightOnUnoriented s ∧ S.weightOnUnoriented s ≤ C_k) :
    let J := weightedToUnweightedIdCLE S k hk hc_pos hbounds
    let Mhalf := weightSqrtOp S k fun s ↦ (hbounds s).2
    let Minvhalf := weightInvSqrtOp S k hc_pos fun s ↦ (hbounds s).1
    normHodgeBoundedOp S k hk hdeg hdn hup =
      Mhalf ∘L (J : _ →L[ℂ] _) ∘L weightedHodgeBoundedOp S k hk hdeg hdn hup ∘L
        (J.symm : _ →L[ℂ] _) ∘L Minvhalf := by
  intro J Mhalf Minvhalf
  have hJM : ∀ f : WeightedL2Cochain S k hk,
      Mhalf (J f) = (unweightedToWeightedEquiv S k hk).symm f := fun f ↦ by
    dsimp only [Mhalf, J]
    rw [weightedToUnweightedIdCLE_apply, ← weightSqrtCLE_apply S k hk hc_pos hbounds,
      ContinuousLinearEquiv.apply_symm_apply]
  have hJM_symm : ∀ w : skewL2Subspace S.graph.toSimpleGraph k,
      J.symm (Minvhalf w) = unweightedToWeightedEquiv S k hk w := fun w ↦ by
    dsimp only [J, Minvhalf]
    rw [weightedToUnweightedIdCLE_symm_apply, ← weightSqrtCLE_symm_apply S k hk hc_pos hbounds,
      ContinuousLinearEquiv.apply_symm_apply]
  ext u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [hJM_symm, weightedHodgeBoundedOp_apply, LinearIsometryEquiv.symm_apply_apply, hJM,
    LinearIsometryEquiv.symm_apply_apply]

end EllipticSimilarity

/-! ### 2. Intended-domain witness on `triangleFlagComplex` -/

section IntendedWitness

/-- Non-vacuous intended-domain witness on `triangleFlagComplex`: computes exact degrees
`D_0^\uparrow = D_1^\downarrow = 4`, `D_1^\uparrow = D_2^\downarrow = 3`, `D_0^\downarrow = 0`,
`D_2^\uparrow = 0`, verifies non-zero normalized Hodge block action, operator norm bounds,
spectral inclusion, and elliptic similarity with `c_k = C_k = 1`. -/
theorem triangleFlagComplex_normalization_witness :
    downDeg triangleFlagComplex 0 = 0 ∧
    upDeg triangleFlagComplex 0 = 4 ∧
    downDeg triangleFlagComplex 1 = 4 ∧
    upDeg triangleFlagComplex 1 = 3 ∧
    downDeg triangleFlagComplex 2 = 3 ∧
    upDeg triangleFlagComplex 2 = 0 ∧
    ∃ (hdn1 : HasBoundedRawDownDeg triangleFlagComplex 1)
      (hup1 : HasBoundedRawUpDeg triangleFlagComplex 1)
      (hbounds : ∀ s : UnorientedSimplex triangleFlagComplex.graph.toSimpleGraph 1,
        1 ≤ triangleFlagComplex.weightOnUnoriented s ∧
          triangleFlagComplex.weightOnUnoriented s ≤ 1)
      (u : compactUnweightedSkewCore triangleFlagComplex 1 (by omega)),
      normHodgeBoundedOp triangleFlagComplex 1 (by omega)
        hasFiniteUpDegrees_triangleFlagComplex hdn1 hup1 u.1 ≠ 0 ∧
      ‖normHodgeBoundedOp triangleFlagComplex 1 (by omega)
        hasFiniteUpDegrees_triangleFlagComplex hdn1 hup1‖ ≤ 7 ∧
      spectrum ℝ (normHodgeBoundedOp triangleFlagComplex 1 (by omega)
        hasFiniteUpDegrees_triangleFlagComplex hdn1 hup1) ⊆ Set.Icc 0 7 ∧
      let J := weightedToUnweightedIdCLE triangleFlagComplex 1 (by omega) zero_lt_one hbounds
      let Mhalf := weightSqrtOp triangleFlagComplex 1 fun s ↦ (hbounds s).2
      let Minvhalf := weightInvSqrtOp triangleFlagComplex 1 zero_lt_one fun s ↦ (hbounds s).1
      normHodgeBoundedOp triangleFlagComplex 1 (by omega)
        hasFiniteUpDegrees_triangleFlagComplex hdn1 hup1 =
        Mhalf ∘L (J : _ →L[ℂ] _) ∘L
          weightedHodgeBoundedOp triangleFlagComplex 1 (by omega)
            hasFiniteUpDegrees_triangleFlagComplex hdn1 hup1 ∘L
          (J.symm : _ →L[ℂ] _) ∘L Minvhalf := by
  let G := triangleFlagComplex.graph.toSimpleGraph
  have hadj : ∀ {a b : Fin 3}, a ≠ b → G.Adj a b := fun {a b} hab ↦ by
    change (WeightedGraph.unit (⊤ : SimpleGraph (Fin 3))).toSimpleGraph.Adj a b
    rwa [WeightedGraph.unit_toSimpleGraph, SimpleGraph.top_adj]
  have hraw0 : ∀ x : OrderedClique G 0, rawUpDegreeAt triangleFlagComplex x = 2 := fun x ↦ by
    rw [rawUpDegreeAt_zero_eq_normalizedDegree, WeightedGraph.normalizedDegree_def]
    have hm0 : triangleFlagComplex.graph.m₀ (x.1 0) = 1 := rfl
    rw [hm0, inv_one, one_mul, tsum_fintype]
    have hval : ∀ y : Fin 3, triangleFlagComplex.graph.m₁ (x.1 0) y =
        if x.1 0 = y then 0 else 1 := fun y ↦ by
      by_cases h : x.1 0 = y
      · subst h; simp
      · simp only [h, ↓reduceIte]
        exact WeightedGraph.unit_m₁_of_adj (by simpa [SimpleGraph.top_adj] using h)
    simp_rw [hval]
    generalize hx0 : x.1 0 = v
    fin_cases v <;> simp [Fin.sum_univ_three] <;> norm_num
  have hraw1 : ∀ x : OrderedClique G 1, rawUpDegreeAt triangleFlagComplex x = 1 := fun x ↦ by
    rw [rawUpDegreeAt_def, triangleFlagComplex.faceDegree_def]
    have hwx : triangleFlagComplex.weightOnClique x = 1 :=
      WeightedFlagComplex.unit_weightOnClique (by omega) (by omega) x
    rw [hwx, inv_one, one_mul]
    have huniq : ∃! z : Fin 3, z ∈ commonNeighbors G x := by
      have hne : x.1 0 ≠ x.1 1 := x.injective.ne (by decide)
      have hfin1 : ∀ a b : Fin 3, a ≠ b → a ≠ -(a + b) ∧ b ≠ -(a + b) := by decide
      have hfin2 : ∀ a b z : Fin 3, a ≠ b → a ≠ z → b ≠ z → z = -(a + b) := by decide
      have hne01 := hfin1 (x.1 0) (x.1 1) hne
      refine ⟨-(x.1 0 + x.1 1), fun j ↦ ?_, fun z hz ↦
        hfin2 (x.1 0) (x.1 1) z hne (hz 0).ne (hz 1).ne⟩
      fin_cases j
      · exact hadj hne01.1
      · exact hadj hne01.2
    obtain ⟨z₀, hz₀, hzu⟩ := huniq
    rw [tsum_eq_single ⟨z₀, hz₀⟩ fun z hz ↦ (hz (Subtype.ext (hzu z.1 z.2))).elim]
    exact WeightedFlagComplex.unit_weightOnClique (by omega) (by omega) _
  have hup0 : upDeg triangleFlagComplex 0 = 4 := by
    rw [upDeg_def, rawUpDeg_def, ite_eq_left (by omega : 0 < 2)]
    have hne : Nonempty (OrderedClique G 0) :=
      ⟨⟨fun _ ↦ 0, fun i j hij ↦ (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim⟩⟩
    have hrng : Set.range (rawUpDegreeAt triangleFlagComplex (m := 0)) = {2} := by
      ext r; simp only [Set.mem_range, hraw0, exists_const, Set.mem_singleton_iff, eq_comm]
    rw [hrng, csSup_singleton]; norm_num
  have hup1 : upDeg triangleFlagComplex 1 = 3 := by
    rw [upDeg_def, rawUpDeg_def, ite_eq_left (by omega : 1 < 2)]
    have hne : Nonempty (OrderedClique G 1) :=
      ⟨⟨![0, 1], fun i j hij ↦ hadj (by fin_cases i <;> fin_cases j <;> simp_all)⟩⟩
    have hrng : Set.range (rawUpDegreeAt triangleFlagComplex (m := 1)) = {1} := by
      ext r; simp only [Set.mem_range, hraw1, exists_const, Set.mem_singleton_iff, eq_comm]
    rw [hrng, csSup_singleton]; norm_num
  have hdn1_val : downDeg triangleFlagComplex 1 = 4 := by
    rw [downDeg_succ_eq_upDeg triangleFlagComplex (by omega : 0 + 1 ≤ 2), hup0]
  have hdn2_val : downDeg triangleFlagComplex 2 = 3 := by
    rw [downDeg_succ_eq_upDeg triangleFlagComplex (by omega : 1 + 1 ≤ 2), hup1]
  have hdn1 : HasBoundedRawDownDeg triangleFlagComplex 1 :=
    (hasBoundedRawDownDeg_succ_iff triangleFlagComplex (by omega : 0 + 1 ≤ 2)).mpr
      ((hasBoundedRawUpDeg_def _ _).mpr fun _ ↦ ⟨2, by rintro _ ⟨x, rfl⟩; rw [hraw0 x]⟩)
  have hup1_bd : HasBoundedRawUpDeg triangleFlagComplex 1 :=
    (hasBoundedRawUpDeg_def _ _).mpr fun _ ↦ ⟨1, by rintro _ ⟨x, rfl⟩; rw [hraw1 x]⟩
  have hbounds : ∀ s : UnorientedSimplex G 1,
      1 ≤ triangleFlagComplex.weightOnUnoriented s ∧
        triangleFlagComplex.weightOnUnoriented s ≤ 1 := fun s ↦ by
    rcases OrderedClique.toUnoriented_surjective G 1 s with ⟨x, rfl⟩
    have hx1 : triangleFlagComplex.weightOnClique x = 1 :=
      WeightedFlagComplex.unit_weightOnClique (by omega) (by omega) x
    rw [WeightedFlagComplex.weightOnUnoriented_toUnoriented_eq, hx1]
    exact ⟨le_rfl, le_rfl⟩
  let e₀₁ : OrderedClique G 1 :=
    ⟨![0, 1], fun i j hij ↦ hadj (by fin_cases i <;> fin_cases j <;> simp_all)⟩
  let u : compactUnweightedSkewCore triangleFlagComplex 1 (by omega) :=
    ⟨unweightedL2OfCompact triangleFlagComplex (by omega) (skewIndicator G 1 e₀₁)
        (isSkewCochain_skewIndicator e₀₁) (finite_support_skewIndicator e₀₁),
      unweightedL2OfCompact_mem_compactUnweightedSkewCore triangleFlagComplex (by omega) _ _ _⟩
  have hnz : normHodgeBoundedOp triangleFlagComplex 1 (by omega)
      hasFiniteUpDegrees_triangleFlagComplex hdn1 hup1_bd u.1 ≠ 0 := by
    intro h0
    have hinner := inner_normHodgeBoundedOp triangleFlagComplex 1 (by omega)
      hasFiniteUpDegrees_triangleFlagComplex hdn1 hup1_bd u u
    rw [h0, inner_zero_right] at hinner
    have hre : (normHodgeBlockForm triangleFlagComplex 1 (by omega)
        hasFiniteUpDegrees_triangleFlagComplex u u).re = 0 := by
      rw [← hinner, Complex.zero_re]
    rw [normHodgeBlockForm_eq_add, Complex.add_re,
      normDownBlockForm_succ_self triangleFlagComplex 0 (by omega) u] at hre
    have hup_nn := normUpBlockForm_nonneg triangleFlagComplex 1 (by omega)
      hasFiniteUpDegrees_triangleFlagComplex u
    have hdn_zero : codifferentialWeighted triangleFlagComplex 0 (by omega)
        (unweightedToWeightedEquiv triangleFlagComplex 1 (by omega) u.1)
        (mem_compactUnweightedSkewCore_iff_weighted.mp u.2) = 0 := by
      have hsq : ‖codifferentialWeighted triangleFlagComplex 0 (by omega)
          (unweightedToWeightedEquiv triangleFlagComplex 1 (by omega) u.1)
          (mem_compactUnweightedSkewCore_iff_weighted.mp u.2)‖ ^ 2 ≤ 0 := by
        linarith
      exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (codifferentialWeighted
        triangleFlagComplex 0 (by omega)
          (unweightedToWeightedEquiv triangleFlagComplex 1 (by omega) u.1)
          (mem_compactUnweightedSkewCore_iff_weighted.mp u.2))]) (norm_nonneg _))
    let v₀ : OrderedClique G 0 :=
      ⟨fun _ ↦ 0, fun i j hij ↦ (hij (by rw [Fin.eq_zero i, Fin.eq_zero j])).elim⟩
    have hv0_eval := congr_fun (congr_arg WeightedL2Cochain.toCochain hdn_zero) v₀
    rw [WeightedL2Cochain.toCochain_zero, toCochain_codifferentialWeighted,
      codifferential_def] at hv0_eval
    have hwv0 : triangleFlagComplex.weightOnClique v₀ = 1 :=
      WeightedFlagComplex.unit_weightOnClique (by omega) (by omega) v₀
    have hz1 : (1 : Fin 3) ∈ commonNeighbors G v₀ := fun j ↦ by
      rw [Fin.eq_zero j]; exact hadj (by decide)
    have hz2 : (2 : Fin 3) ∈ commonNeighbors G v₀ := fun j ↦ by
      rw [Fin.eq_zero j]; exact hadj (by decide)
    have hts : ∑' z : { z : Fin 3 // z ∈ commonNeighbors G v₀ },
        (triangleFlagComplex.weightOnClique (v₀.insertAt 0 z.1 z.2) : ℂ) *
          (unweightedToWeightedEquiv triangleFlagComplex 1 (by omega) u.1).toCochain
            (v₀.insertAt 0 z.1 z.2) = -1 := by
      classical
      have hfin_eq : (Finset.univ : Finset { z : Fin 3 // z ∈ commonNeighbors G v₀ }) =
          {⟨1, hz1⟩, ⟨2, hz2⟩} := by
        ext ⟨z, hz⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          Subtype.mk.injEq, true_iff]
        have h0 : (0 : Fin 3) ≠ z := (hz 0).ne
        fin_cases z <;> simp_all
      rw [tsum_fintype, hfin_eq, Finset.sum_pair (by simp)]
      have hterm_val : ∀ z : { z : Fin 3 // z ∈ commonNeighbors G v₀ },
          (triangleFlagComplex.weightOnClique (v₀.insertAt 0 z.1 z.2) : ℂ) *
            (unweightedToWeightedEquiv triangleFlagComplex 1 (by omega) u.1).toCochain
              (v₀.insertAt 0 z.1 z.2) =
            skewIndicator G 1 e₀₁ (v₀.insertAt 0 z.1 z.2) := fun z ↦ by
        have hwz : triangleFlagComplex.weightOnClique (v₀.insertAt 0 z.1 z.2) = 1 :=
          WeightedFlagComplex.unit_weightOnClique (by omega) (by omega) _
        rw [unweightedToWeightedEquiv_toCochain, hwz, Real.sqrt_one, Complex.ofReal_one,
          one_mul, div_one]
        exact congr_fun (unweightedToCochain_unweightedL2OfCompact triangleFlagComplex (by omega)
          (skewIndicator G 1 e₀₁) (isSkewCochain_skewIndicator e₀₁)
          (finite_support_skewIndicator e₀₁)) _
      rw [hterm_val ⟨1, hz1⟩, hterm_val ⟨2, hz2⟩]
      have hswap : v₀.insertAt 0 1 hz1 = e₀₁.permute (Equiv.swap 0 1) := by
        ext i; fin_cases i <;> rfl
      have hsi1 : skewIndicator G 1 e₀₁ (v₀.insertAt 0 1 hz1) = -1 := by
        rw [hswap, isSkewCochain_skewIndicator e₀₁ e₀₁ (Equiv.swap 0 1), skewIndicator_self,
          Equiv.Perm.sign_swap (by decide)]; simp
      have hsi2 : skewIndicator G 1 e₀₁ (v₀.insertAt 0 2 hz2) = 0 := by
        rw [skewIndicator_def]
        refine Finset.sum_eq_zero fun π _ ↦ ?_
        have hne : v₀.insertAt 0 2 hz2 ≠ e₀₁.permute π := fun heq ↦ by
          have h0 := congr_arg (fun y : OrderedClique G 1 ↦ y.1 0) heq
          change (2 : Fin 3) = e₀₁.1 (π 0) at h0
          generalize hpi : π 0 = i at h0
          fin_cases i <;> simp [e₀₁] at h0
        simp [hne]
      rw [hsi1, hsi2, add_zero]
    rw [hwv0, Complex.ofReal_one, inv_one, one_mul, hts] at hv0_eval
    norm_num at hv0_eval
  have hnorm_le := opNorm_normHodgeBoundedOp_le triangleFlagComplex 1 (by omega)
    hasFiniteUpDegrees_triangleFlagComplex hdn1 hup1_bd
  have hspec := spectrum_real_normHodgeBoundedOp_subset_Icc triangleFlagComplex 1 (by omega)
    hasFiniteUpDegrees_triangleFlagComplex hdn1 hup1_bd
  rw [hdn1_val, hup1] at hnorm_le hspec
  refine ⟨downDeg_zero _, hup0, hdn1_val, hup1, hdn2_val, upDeg_top _, hdn1, hup1_bd, hbounds, u,
    hnz, by linarith, fun r hr ↦ by have h := hspec hr; exact ⟨h.1, by linarith [h.2]⟩, ?_⟩
  exact elliptic_similarity_bounded triangleFlagComplex 1 (by omega)
    hasFiniteUpDegrees_triangleFlagComplex hdn1 hup1_bd zero_lt_one hbounds

end IntendedWitness

end Papers.arxiv_2510_15546

end
