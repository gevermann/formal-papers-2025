/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Fan, Ailing Yan, Xianchao Xiu, Wanquan
   Liu, "Robust sparse phase retrieval: statistical guarantee, optimality theory and convergent
   algorithm", arXiv:2505.23273, https://arxiv.org/abs/2505.23273, DOI:
   https://doi.org/10.1088/1361-6420/ae5e02. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_23273.SpectralGapKL

import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Support-Restriction Operators and Restricted Stationarity for Algorithm 1

This module formalizes the support-restriction and zero-extension operators, quadratic submatrices,
block projections, exact objective identification, and fixed-point stationarity bridge used in the
proof of Theorem 5.6 (`\label{conv-who}`, `IP2025.tex`,
lines 1373–1495):

1. **Real support restriction (`realRestrictSupp`, `realExtendSupp`, `realSuppQuadMat`,
   `realSuppBlockProj`)**: restriction to $\Gamma = \mathrm{signalSupport}\;\mathbf{x}^*$,
   quadratic submatrices $\mathbf{B}_i^{\Gamma\Gamma} = \mathbf{a}_{i\Gamma}
   \mathbf{a}_{i\Gamma}^\top$, orthogonal 1-block projections $\mathbf{D}_{r\Gamma}$
   (`c_block = 1/2`), objective identification (`restrictedObjective_realSupp_eq`), and gradient
   bridge (`restrictedObjGrad_realRestrictSupp_eq`).
2. **Complex-lift support restriction (`complexLiftRestrictSupp`, `complexLiftExtendSupp`,
   `complexLiftSuppQuadMat`, `complexLiftSuppBlockProj`)**: restriction of the lifted real vector
   $\tilde{\mathbf{x}} \in \mathbb{R}^{2p}$ to $\tilde{\Gamma} = \Gamma \cup (p + \Gamma)$,
   quadratic submatrices $\mathbf{A}_i^{\tilde{\Gamma}\tilde{\Gamma}}$, orthogonal 2-block
   projections $\mathbf{W}_{r\tilde{\Gamma}}$ (`c_block = 1`), objective identification
   (`restrictedObjective_complexLiftSupp_eq`), and gradient bridge
   (`restrictedObjGrad_complexLiftRestrictSupp_eq`).

## Main declarations

* `Papers.«arxiv-2505.23273».realRestrictSupp`
* `Papers.«arxiv-2505.23273».realExtendSupp`
* `Papers.«arxiv-2505.23273».realSuppQuadMat`
* `Papers.«arxiv-2505.23273».realSuppBlockProj`
* `Papers.«arxiv-2505.23273».complexLiftRestrictSupp`
* `Papers.«arxiv-2505.23273».complexLiftExtendSupp`
* `Papers.«arxiv-2505.23273».complexLiftSuppQuadMat`
* `Papers.«arxiv-2505.23273».complexLiftSuppBlockProj`

## Source correspondence

Anchored to `IP2025.tex` (Section 5.3, lines 1373–1495):

* Lines 1373–1377, 1398–1420, 1456–1463: `realRestrictSupp`, `realExtendSupp`, `realSuppQuadMat`,
  `realSuppBlockProj`, and `restrictedObjGrad_realRestrictSupp_eq`.
* Lines 1379–1390, 1465–1470: `complexLiftRestrictSupp`, `complexLiftExtendSupp`,
  `complexLiftSuppQuadMat`, `complexLiftSuppBlockProj`, and
  `restrictedObjGrad_complexLiftRestrictSupp_eq`.
-/

public section

open Filter MeasureTheory Set VariationalAnalysis
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology Real

namespace Papers.arxiv_2505_23273

/-- Canonical equivalence between a finite support `Γ : Finset (Fin p)` and `Fin Γ.card`. -/
@[expose] noncomputable def suppEquiv {p : ℕ} (Γ : Finset (Fin p)) : ↥Γ ≃ Fin Γ.card :=
  (Fintype.equivFin ↥Γ).trans (finCongr (Fintype.card_coe Γ))

/-! ### 1. Real Support-Restriction Operators and Stationarity -/

section RealSupportRestriction

/-- Coordinate restriction $\mathbf{x}_{\Gamma} \in \mathbb{R}^{|\Gamma|}$ to a support set
$\Gamma \subseteq \{0, \dots, p - 1\}$ (`IP2025.tex`, line 1398). -/
@[expose] noncomputable def realRestrictSupp {p : ℕ} (Γ : Finset (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin Γ.card) :=
  WithLp.toLp 2 fun r ↦ x ((suppEquiv Γ).symm r).1

/-- Coordinate evaluation of `realRestrictSupp`. -/
@[simp] theorem realRestrictSupp_apply {p : ℕ} (Γ : Finset (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) (r : Fin Γ.card) :
    realRestrictSupp Γ x r = x ((suppEquiv Γ).symm r).1 := rfl

/-- Zero-extension $\mathbb{R}^{|\Gamma|} \to \mathbb{R}^p$ supported on $\Gamma$. -/
@[expose] noncomputable def realExtendSupp {p : ℕ} (Γ : Finset (Fin p))
    (w : EuclideanSpace ℝ (Fin Γ.card)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun j ↦ if hj : j ∈ Γ then w (suppEquiv Γ ⟨j, hj⟩) else 0

/-- Coordinate evaluation of `realExtendSupp`. -/
@[simp] theorem realExtendSupp_apply {p : ℕ} (Γ : Finset (Fin p))
    (w : EuclideanSpace ℝ (Fin Γ.card)) (j : Fin p) :
    realExtendSupp Γ w j = if hj : j ∈ Γ then w (suppEquiv Γ ⟨j, hj⟩) else 0 := rfl

/-- Support-restricted quadratic measurement matrix
$\mathbf{B}_i^{\Gamma\Gamma} = \mathbf{a}_{i\Gamma}\mathbf{a}_{i\Gamma}^\top$
(`lines 1388, 1401`). -/
@[expose] noncomputable def realSuppQuadMat {p : ℕ} (Γ : Finset (Fin p))
    (a : EuclideanSpace ℝ (Fin p)) : Matrix (Fin Γ.card) (Fin Γ.card) ℝ :=
  Matrix.of fun r c ↦
    a ((suppEquiv Γ).symm r).1 * a ((suppEquiv Γ).symm c).1

/-- Entrywise evaluation of `realSuppQuadMat`. -/
@[simp] theorem realSuppQuadMat_apply {p : ℕ} (Γ : Finset (Fin p))
    (a : EuclideanSpace ℝ (Fin p)) (r c : Fin Γ.card) :
    realSuppQuadMat Γ a r c = a ((suppEquiv Γ).symm r).1 * a ((suppEquiv Γ).symm c).1 := rfl

/-- Coordinate projection $\mathbf{D}_{r\Gamma} : \mathbb{R}^{|\Gamma|} \to \mathbb{R}^1$
(`line 1459`). -/
@[expose] noncomputable def realSuppBlockProj {p : ℕ} (Γ : Finset (Fin p)) (r : Fin Γ.card) :
    EuclideanSpace ℝ (Fin Γ.card) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 fun _ ↦ w r
      map_add' := fun u v ↦ by ext _; simp
      map_smul' := fun c u ↦ by ext _; simp }

/-- Pointwise evaluation of `realSuppBlockProj`. -/
@[simp] theorem realSuppBlockProj_apply {p : ℕ} (Γ : Finset (Fin p)) (r : Fin Γ.card)
    (w : EuclideanSpace ℝ (Fin Γ.card)) :
    realSuppBlockProj Γ r w = WithLp.toLp 2 fun _ ↦ w r := rfl

private lemma sum_sdiff_eq_zero_of_not_mem {p : ℕ} (Γ : Finset (Fin p)) (f : Fin p → ℝ)
    (hf : ∀ j : Fin p, j ∉ Γ → f j = 0) :
    ∑ j ∈ Finset.univ \ Γ, f j = 0 :=
  Finset.sum_eq_zero fun j hj ↦ hf j (Finset.mem_sdiff.1 hj).2

/-- Each support-restricted real quadratic matrix `realSuppQuadMat Γ a` is symmetric. -/
theorem isSymm_realSuppQuadMat {p : ℕ} (Γ : Finset (Fin p)) (a : EuclideanSpace ℝ (Fin p)) :
    (realSuppQuadMat Γ a).IsSymm := by
  ext r c
  simp [realSuppQuadMat, mul_comm]

/-- Zero-extending a support-restricted vector recovers `x` whenever `signalSupport x ⊆ Γ`. -/
lemma realExtendSupp_realRestrictSupp_of_support_subset {p : ℕ}
    {Γ : Finset (Fin p)} {x : EuclideanSpace ℝ (Fin p)} (hx : signalSupport x ⊆ Γ) :
    realExtendSupp Γ (realRestrictSupp Γ x) = x := by
  ext j
  simp only [realExtendSupp, realRestrictSupp, WithLp.ofLp_toLp]
  split_ifs with hj
  · simp
  · by_contra hne
    exact hj (hx (mem_signalSupport.2 (Ne.symm hne)))

/-- Zero-extension `realExtendSupp Γ` is an isometric embedding. -/
lemma norm_realExtendSupp_sub {p : ℕ} (Γ : Finset (Fin p))
    (w₁ w₂ : EuclideanSpace ℝ (Fin Γ.card)) :
    ‖realExtendSupp Γ w₁ - realExtendSupp Γ w₂‖ = ‖w₁ - w₂‖ := by
  have hsq : ‖realExtendSupp Γ w₁ - realExtendSupp Γ w₂‖ ^ 2 = ‖w₁ - w₂‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hsplit : ∑ j : Fin p, ‖(realExtendSupp Γ w₁ - realExtendSupp Γ w₂) j‖ ^ 2 =
        ∑ j ∈ Γ, ‖(realExtendSupp Γ w₁ - realExtendSupp Γ w₂) j‖ ^ 2 +
          ∑ j ∈ Finset.univ \ Γ, ‖(realExtendSupp Γ w₁ - realExtendSupp Γ w₂) j‖ ^ 2 :=
      (Finset.sum_sdiff (Finset.subset_univ Γ)).symm.trans (add_comm _ _)
    have hout : ∑ j ∈ Finset.univ \ Γ, ‖(realExtendSupp Γ w₁ - realExtendSupp Γ w₂) j‖ ^ 2 = 0 :=
      sum_sdiff_eq_zero_of_not_mem Γ _ fun j hnot ↦ by simp [realExtendSupp, hnot]
    rw [hsplit, hout, add_zero, ← Finset.sum_coe_sort Γ]
    refine Fintype.sum_equiv (suppEquiv Γ) _ _ fun x ↦ ?_
    simp [realExtendSupp, x.2]
  have h1 : 0 ≤ ‖realExtendSupp Γ w₁ - realExtendSupp Γ w₂‖ := norm_nonneg _
  have h2 : 0 ≤ ‖w₁ - w₂‖ := norm_nonneg _
  nlinarith

private lemma inner_realExtendSupp_eq {p : ℕ} (Γ : Finset (Fin p))
    (a : EuclideanSpace ℝ (Fin p)) (w : EuclideanSpace ℝ (Fin Γ.card)) :
    ⟪a, realExtendSupp Γ w⟫_ℝ =
      ∑ r : Fin Γ.card, a ((suppEquiv Γ).symm r).1 * w r := by
  rw [PiLp.inner_apply]
  have hsplit : ∑ j : Fin p, ⟪a j, (realExtendSupp Γ w) j⟫_ℝ =
      ∑ j ∈ Γ, ⟪a j, (realExtendSupp Γ w) j⟫_ℝ +
        ∑ j ∈ Finset.univ \ Γ, ⟪a j, (realExtendSupp Γ w) j⟫_ℝ :=
    (Finset.sum_sdiff (Finset.subset_univ Γ)).symm.trans (add_comm _ _)
  have hout : ∑ j ∈ Finset.univ \ Γ, ⟪a j, (realExtendSupp Γ w) j⟫_ℝ = 0 :=
    sum_sdiff_eq_zero_of_not_mem Γ _ fun j hnot ↦ by simp [realExtendSupp, hnot]
  rw [hsplit, hout, add_zero, ← Finset.sum_coe_sort Γ]
  refine Fintype.sum_equiv (suppEquiv Γ) _ _ fun x ↦ ?_
  simp [realExtendSupp, x.2, RCLike.inner_apply, mul_comm]

/-- Quadratic form identity for `realSuppQuadMat Γ a`. -/
lemma quadForm_realSuppQuadMat_eq {p : ℕ} (Γ : Finset (Fin p))
    (a : EuclideanSpace ℝ (Fin p)) (w : EuclideanSpace ℝ (Fin Γ.card)) :
    w.ofLp ⬝ᵥ (realSuppQuadMat Γ a *ᵥ w.ofLp) = ‖⟪a, realExtendSupp Γ w⟫_ℝ‖ ^ 2 := by
  rw [inner_realExtendSupp_eq, Real.norm_eq_abs, sq_abs, sq]
  simp only [dotProduct, Matrix.mulVec, realSuppQuadMat, Matrix.of_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  ring

private lemma realSuppBlockProj_adjoint_apply {p : ℕ} (Γ : Finset (Fin p))
    (r : Fin Γ.card) (y : EuclideanSpace ℝ (Fin 1)) (r' : Fin Γ.card) :
    ((realSuppBlockProj Γ r).adjoint y) r' = if r' = r then y 0 else 0 := by
  have hinner : ⟪(realSuppBlockProj Γ r).adjoint y, EuclideanSpace.single r' (1 : ℝ)⟫_ℝ =
      ⟪y, realSuppBlockProj Γ r (EuclideanSpace.single r' (1 : ℝ))⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one] at hinner
  have hlhs : ∑ i : Fin Γ.card,
      ((EuclideanSpace.single r' (1 : ℝ)).ofLp i) * ((realSuppBlockProj Γ r).adjoint y).ofLp i =
      ((realSuppBlockProj Γ r).adjoint y) r' := by
    rw [Finset.sum_eq_single r']
    · simp
    · intro b _ hb
      simp [hb]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ r'))
  rw [hlhs] at hinner
  rw [hinner]
  by_cases hrr : r' = r
  · subst hrr
    simp [realSuppBlockProj]
  · simp [realSuppBlockProj, hrr, Ne.symm hrr]

/-- Distinct coordinate projections `realSuppBlockProj Γ r` have orthogonal adjoint ranges. -/
lemma realSuppBlockProj_orth_cross {p : ℕ} (Γ : Finset (Fin p))
    (r₁ r₂ : Fin Γ.card) (hne : r₁ ≠ r₂) (y₁ y₂ : EuclideanSpace ℝ (Fin 1)) :
    ⟪(realSuppBlockProj Γ r₁).adjoint y₁, (realSuppBlockProj Γ r₂).adjoint y₂⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, realSuppBlockProj_adjoint_apply]
  split_ifs with h1 h2
  · exact False.elim (hne (h2.symm.trans h1))
  · simp
  · simp
  · simp

/-- The adjoint of `realSuppBlockProj Γ r` is an isometry. -/
lemma realSuppBlockProj_adjoint_isometry {p : ℕ} (Γ : Finset (Fin p))
    (r : Fin Γ.card) (y : EuclideanSpace ℝ (Fin 1)) :
    ‖(realSuppBlockProj Γ r).adjoint y‖ = ‖y‖ := by
  have hsq : ‖(realSuppBlockProj Γ r).adjoint y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
      Finset.sum_eq_single r]
    · simp [realSuppBlockProj_adjoint_apply]
    · intro b _ hb
      simp [realSuppBlockProj_adjoint_apply, hb]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ r))
  have h1 : 0 ≤ ‖(realSuppBlockProj Γ r).adjoint y‖ := norm_nonneg _
  have h2 : 0 ≤ ‖y‖ := norm_nonneg _
  nlinarith

/-- Sum-of-squares bound for `realSuppBlockProj Γ`. -/
lemma realSuppBlockProj_sum_sq {p : ℕ} (Γ : Finset (Fin p))
    (v : EuclideanSpace ℝ (Fin Γ.card)) :
    ∑ r : Fin Γ.card, ‖realSuppBlockProj Γ r v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
  rfl

/-- Contraction factor `c_block = 1/2` for 1-dimensional blocks. -/
lemma realSuppBlockProj_block_bound {s : ℕ} (_r : Fin s)
    (y z : EuclideanSpace ℝ (Fin 1)) (hy : y ≠ 0) :
    ‖z - (3 * ⟪y, z⟫_ℝ / (2 * ‖y‖ ^ 2)) • y‖ ≤ (1 / 2 : ℝ) * ‖z‖ := by
  have hy0 : y 0 ≠ 0 := by
    intro h0
    apply hy
    ext i
    fin_cases i
    exact h0
  simp only [PiLp.norm_eq_of_L2, Fin.sum_univ_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs]
  have hid : z 0 - 3 * (z 0 * y 0) / (2 * y 0 ^ 2) * y 0 = -(1 / 2 : ℝ) * z 0 := by
    field_simp [hy0]
    ring
  rw [hid, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Exact equality between `restrictedObjective` on `Γ` and `huberPRObjective` at
`realExtendSupp Γ w`. -/
lemma restrictedObjective_realSupp_eq {n p : ℕ} (α lam : ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    (Γ : Finset (Fin p)) (w : EuclideanSpace ℝ (Fin Γ.card)) :
    restrictedObjective α lam (fun i ↦ realSuppQuadMat Γ (a i)) b (realSuppBlockProj Γ) w =
      huberPRObjective α lam a b (realExtendSupp Γ w) := by
  rw [restrictedObjective_def, restrictedLoss_def, restrictedReg_def,
    huberPRObjective_def, huberPRLoss_def, halfNormPow_def]
  simp only [quadForm_realSuppQuadMat_eq]
  congr 2
  have hsplit : ∑ j : Fin p, Real.sqrt ‖realExtendSupp Γ w j‖ =
      ∑ j ∈ Γ, Real.sqrt ‖realExtendSupp Γ w j‖ +
        ∑ j ∈ Finset.univ \ Γ, Real.sqrt ‖realExtendSupp Γ w j‖ :=
    (Finset.sum_sdiff (Finset.subset_univ Γ)).symm.trans (add_comm _ _)
  have hout : ∑ j ∈ Finset.univ \ Γ, Real.sqrt ‖realExtendSupp Γ w j‖ = 0 :=
    sum_sdiff_eq_zero_of_not_mem Γ _ fun j hnot ↦ by simp [realExtendSupp, hnot]
  rw [hsplit, hout, add_zero, ← Finset.sum_coe_sort Γ]
  symm
  refine Fintype.sum_equiv (suppEquiv Γ) _ _ fun x ↦ ?_
  have hnorm : ‖realSuppBlockProj Γ (suppEquiv Γ x) w‖ = ‖realExtendSupp Γ w x.1‖ := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp [realSuppBlockProj, realExtendSupp, x.2, Real.sqrt_sq_eq_abs]
  rw [hnorm, Real.sqrt_eq_rpow]

/-- Exact gradient bridge on the support $\Gamma = \mathrm{signalSupport}\;\mathbf{y}$ from the
real proximal-gradient fixed-point inclusion (`IP2025.tex`, lines 1456–1463). -/
lemma restrictedObjGrad_realRestrictSupp_eq {n p : ℕ}
    {α lam τ : ℝ} (_hα : 0 < α) (hlam : 0 < lam) (hτ : 0 < τ)
    (a : Fin n → EuclideanSpace ℝ (Fin p)) (b : Fin n → ℝ)
    {y x : EuclideanSpace ℝ (Fin p)}
    (hfp : ∀ j : Fin p,
      y j ∈ halfThreshSet (2 * lam * τ) ((x - (2 * τ) • huberPRGrad α a b x) j)) :
    let Γ := signalSupport y
    restrictedObjGrad α lam (fun i ↦ realSuppQuadMat Γ (a i)) b (realSuppBlockProj Γ)
      (realRestrictSupp Γ y) =
    realRestrictSupp Γ
      (2 • (huberPRGrad α a b y - huberPRGrad α a b x) - τ⁻¹ • (y - x)) := by
  intro Γ
  have hy_ext : realExtendSupp Γ (realRestrictSupp Γ y) = y :=
    realExtendSupp_realRestrictSupp_of_support_subset (Finset.Subset.refl Γ)
  ext r
  let j : Fin p := ((suppEquiv Γ).symm r).1
  have hj_mem : j ∈ Γ := ((suppEquiv Γ).symm r).2
  have hyj_ne : y j ≠ 0 := mem_signalSupport.1 hj_mem
  have hgrad1 :
      restrictedLossGrad α (fun i ↦ realSuppQuadMat Γ (a i)) b (realRestrictSupp Γ y) r =
        2 * huberPRGrad α a b y j := by
    rw [restrictedLossGrad_def, huberPRGrad_def]
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      RCLike.ofReal_real_eq_id, id_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [quadForm_realSuppQuadMat_eq, hy_ext, ofLp_euclideanCLMToMatrix_symm_apply]
    have hmv : (realSuppQuadMat Γ (a i) *ᵥ (realRestrictSupp Γ y).ofLp) r =
        a i j * ⟪a i, y⟫_ℝ := by
      have hy_id : realRestrictSupp Γ (realExtendSupp Γ (realRestrictSupp Γ y)) =
          realRestrictSupp Γ y := by rw [hy_ext]
      rw [← hy_ext, inner_realExtendSupp_eq, hy_id]
      simp only [Matrix.mulVec, dotProduct, realSuppQuadMat, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [j]
      ring
    rw [hmv]
    ring
  have hgrad2 :
      restrictedRegGrad (realSuppBlockProj Γ) (realRestrictSupp Γ y) r =
        (1 / (2 * |y j| ^ ((3 : ℝ) / 2))) * y j := by
    rw [restrictedRegGrad_def]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      realSuppBlockProj_adjoint_apply]
    rw [Finset.sum_eq_single r]
    · have hnorm : ‖realSuppBlockProj Γ r (realRestrictSupp Γ y)‖ = |y j| := by
        rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
        simp [realSuppBlockProj, realRestrictSupp, Real.sqrt_sq_eq_abs, j]
      rw [hnorm]
      simp [realSuppBlockProj, realRestrictSupp, j]
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ r))
  set zj : ℝ := (x - (2 * τ) • huberPRGrad α a b x) j
  have hmin_all : ∀ u : ℝ,
      ‖y j - zj‖ ^ 2 + (2 * lam * τ) * Real.sqrt ‖y j‖ ≤
        ‖u - zj‖ ^ 2 + (2 * lam * τ) * Real.sqrt ‖u‖ :=
    (isGlobalMin_scalar_halfReg_iff (by positivity : 0 < 2 * lam * τ) zj (y j)).2 (hfp j)
  let f : ℝ → ℝ := fun u ↦ (u - zj) ^ 2 + (2 * lam * τ) * |u| ^ ((1 : ℝ) / 2)
  have hf_min : IsLocalMin f (y j) := by
    refine Filter.Eventually.of_forall fun u ↦ ?_
    have h := hmin_all u
    simpa [f, Real.norm_eq_abs, Real.sqrt_eq_rpow] using h
  have hf_deriv : HasDerivAt f
      (2 * (y j - zj) + (2 * lam * τ) * ((1 / (2 * |y j| ^ ((3 : ℝ) / 2))) * y j)) (y j) := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (u - zj) ^ 2) (2 * (y j - zj)) (y j) := by
      refine (((hasDerivAt_id (y j)).sub_const zj).pow 2).congr_deriv ?_
      simp [mul_comm]
    have habs_pos : 0 < |y j| := abs_pos.2 hyj_ne
    have habs_deriv : HasDerivAt abs (y j / |y j|) (y j) := by
      rcases lt_or_gt_of_ne hyj_ne with hneg | hpos
      · have hev : abs =ᶠ[𝓝 (y j)] fun u : ℝ ↦ -u :=
          Filter.Eventually.mono (isOpen_Iio.mem_nhds hneg) fun u (hu : u < 0) ↦ abs_of_neg hu
        refine ((hasDerivAt_id (y j)).neg.congr_of_eventuallyEq hev).congr_deriv ?_
        rw [abs_of_neg hneg]
        field_simp [hneg.ne]
      · have hev : abs =ᶠ[𝓝 (y j)] fun u : ℝ ↦ u :=
          Filter.Eventually.mono (isOpen_Ioi.mem_nhds hpos) fun u (hu : 0 < u) ↦ abs_of_pos hu
        refine ((hasDerivAt_id (y j)).congr_of_eventuallyEq hev).congr_deriv ?_
        rw [abs_of_pos hpos]
        field_simp [hpos.ne']
    have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2))
        ((1 / (2 : ℝ)) * |y j| ^ ((1 : ℝ) / 2 - 1)) |y j| :=
      Real.hasDerivAt_rpow_const (Or.inl habs_pos.ne')
    have h2 : HasDerivAt (fun u : ℝ ↦ (2 * lam * τ) * |u| ^ ((1 : ℝ) / 2))
        ((2 * lam * τ) * ((1 / (2 * |y j| ^ ((3 : ℝ) / 2))) * y j)) (y j) := by
      refine ((hrpow.comp (y j) habs_deriv).const_mul (2 * lam * τ)).congr_deriv ?_
      have hpow_eq : |y j| ^ ((1 : ℝ) / 2 - 1) * (y j / |y j|) =
          y j / |y j| ^ ((3 : ℝ) / 2) := by
        have hneg : |y j| ^ (-(1 / 2 : ℝ)) = (|y j| ^ ((1 : ℝ) / 2))⁻¹ :=
          Real.rpow_neg habs_pos.le ((1 : ℝ) / 2)
        have h32 : |y j| ^ ((3 : ℝ) / 2) = |y j| ^ ((1 : ℝ) / 2) * |y j| := by
          rw [show (3 : ℝ) / 2 = (1 : ℝ) / 2 + 1 by norm_num, Real.rpow_add habs_pos,
            Real.rpow_one]
        rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num, hneg, h32]
        field_simp [habs_pos.ne']
      calc (2 * lam * τ) * ((1 / (2 : ℝ)) * |y j| ^ ((1 : ℝ) / 2 - 1) * (y j / |y j|))
          = (2 * lam * τ) * ((1 / (2 : ℝ)) * (|y j| ^ ((1 : ℝ) / 2 - 1) * (y j / |y j|))) := by ring
        _ = (2 * lam * τ) * ((1 / (2 : ℝ)) * (y j / |y j| ^ ((3 : ℝ) / 2))) := by rw [hpow_eq]
        _ = (2 * lam * τ) * ((1 / (2 * |y j| ^ ((3 : ℝ) / 2))) * y j) := by ring
    exact h1.add h2
  have hstat0 : 2 * (y j - zj) +
      (2 * lam * τ) * ((1 / (2 * |y j| ^ ((3 : ℝ) / 2))) * y j) = 0 :=
    hf_min.hasDerivAt_eq_zero hf_deriv
  have hstat_scaled : 2 * huberPRGrad α a b x j + τ⁻¹ * (y j - x j) +
      lam * ((1 / (2 * |y j| ^ ((3 : ℝ) / 2))) * y j) = 0 := by
    have hdiv : (2 * (y j - zj) +
        (2 * lam * τ) * ((1 / (2 * |y j| ^ ((3 : ℝ) / 2))) * y j)) / (2 * τ) = 0 := by
      rw [hstat0, zero_div]
    dsimp only [zj] at hdiv
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hdiv
    have h2τ : 2 * τ ≠ 0 := by positivity
    field_simp [hτ.ne', h2τ] at hdiv ⊢
    linarith
  rw [restrictedObjGrad_def]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hgrad1, hgrad2,
    realRestrictSupp_apply, PiLp.sub_apply]
  rw [two_smul]
  dsimp only [j] at hstat_scaled ⊢
  linarith

end RealSupportRestriction

/-! ### 2. Complex-Lift Support-Restriction Operators and Stationarity -/

section ComplexSupportRestriction

/-- Lifted real coordinate restriction $\tilde{\mathbf{x}}_{\tilde{\Gamma}} \in
\mathbb{R}^{2|\Gamma|}$ to $\tilde{\Gamma} = \Gamma \cup (p + \Gamma)$ (`IP2025.tex`,
line 1390). -/
@[expose] noncomputable def complexLiftRestrictSupp {p : ℕ} (Γ : Finset (Fin p))
    (u : EuclideanSpace ℝ (Fin (p + p))) : EuclideanSpace ℝ (Fin (Γ.card + Γ.card)) :=
  WithLp.toLp 2 fun idx ↦
    Fin.addCases
      (fun r ↦ u (Fin.castAdd p ((suppEquiv Γ).symm r).1))
      (fun r ↦ u (Fin.natAdd p ((suppEquiv Γ).symm r).1))
      idx

/-- Coordinate evaluation of `complexLiftRestrictSupp`. -/
@[simp] theorem complexLiftRestrictSupp_apply {p : ℕ} (Γ : Finset (Fin p))
    (u : EuclideanSpace ℝ (Fin (p + p))) (idx : Fin (Γ.card + Γ.card)) :
    complexLiftRestrictSupp Γ u idx =
      Fin.addCases
        (fun r ↦ u (Fin.castAdd p ((suppEquiv Γ).symm r).1))
        (fun r ↦ u (Fin.natAdd p ((suppEquiv Γ).symm r).1))
        idx := rfl

/-- Zero-extension $\mathbb{R}^{2|\Gamma|} \to \mathbb{R}^{2p}$ supported on $\tilde{\Gamma}$. -/
@[expose] noncomputable def complexLiftExtendSupp {p : ℕ} (Γ : Finset (Fin p))
    (w : EuclideanSpace ℝ (Fin (Γ.card + Γ.card))) : EuclideanSpace ℝ (Fin (p + p)) :=
  WithLp.toLp 2 fun idx ↦
    Fin.addCases
      (fun j ↦ if hj : j ∈ Γ then w (Fin.castAdd Γ.card (suppEquiv Γ ⟨j, hj⟩)) else 0)
      (fun j ↦ if hj : j ∈ Γ then w (Fin.natAdd Γ.card (suppEquiv Γ ⟨j, hj⟩)) else 0)
      idx

/-- Coordinate evaluation of `complexLiftExtendSupp`. -/
@[simp] theorem complexLiftExtendSupp_apply {p : ℕ} (Γ : Finset (Fin p))
    (w : EuclideanSpace ℝ (Fin (Γ.card + Γ.card))) (idx : Fin (p + p)) :
    complexLiftExtendSupp Γ w idx =
      Fin.addCases
        (fun j ↦ if hj : j ∈ Γ then w (Fin.castAdd Γ.card (suppEquiv Γ ⟨j, hj⟩)) else 0)
        (fun j ↦ if hj : j ∈ Γ then w (Fin.natAdd Γ.card (suppEquiv Γ ⟨j, hj⟩)) else 0)
        idx := rfl

/-- Support-restricted $2|\Gamma| \times 2|\Gamma|$ real-lifted quadratic measurement matrix
$\mathbf{A}_i^{\tilde{\Gamma}\tilde{\Gamma}}$ (`lines 1388–1390`). -/
@[expose] noncomputable def complexLiftSuppQuadMat {p : ℕ} (Γ : Finset (Fin p))
    (a : EuclideanSpace ℂ (Fin p)) :
    Matrix (Fin (Γ.card + Γ.card)) (Fin (Γ.card + Γ.card)) ℝ :=
  Matrix.of fun r₁ r₂ ↦
    Fin.addCases
      (fun j ↦ Fin.addCases
        (fun k ↦ complexLiftQuadMat a
          (Fin.castAdd p ((suppEquiv Γ).symm j).1)
          (Fin.castAdd p ((suppEquiv Γ).symm k).1))
        (fun k ↦ complexLiftQuadMat a
          (Fin.castAdd p ((suppEquiv Γ).symm j).1)
          (Fin.natAdd p ((suppEquiv Γ).symm k).1)) r₂)
      (fun j ↦ Fin.addCases
        (fun k ↦ complexLiftQuadMat a
          (Fin.natAdd p ((suppEquiv Γ).symm j).1)
          (Fin.castAdd p ((suppEquiv Γ).symm k).1))
        (fun k ↦ complexLiftQuadMat a
          (Fin.natAdd p ((suppEquiv Γ).symm j).1)
          (Fin.natAdd p ((suppEquiv Γ).symm k).1)) r₂)
      r₁

/-- Entrywise evaluation of `complexLiftSuppQuadMat`. -/
@[simp] theorem complexLiftSuppQuadMat_apply {p : ℕ} (Γ : Finset (Fin p))
    (a : EuclideanSpace ℂ (Fin p)) (r₁ r₂ : Fin (Γ.card + Γ.card)) :
    complexLiftSuppQuadMat Γ a r₁ r₂ =
      Fin.addCases
        (fun j ↦ Fin.addCases
          (fun k ↦ complexLiftQuadMat a
            (Fin.castAdd p ((suppEquiv Γ).symm j).1)
            (Fin.castAdd p ((suppEquiv Γ).symm k).1))
          (fun k ↦ complexLiftQuadMat a
            (Fin.castAdd p ((suppEquiv Γ).symm j).1)
            (Fin.natAdd p ((suppEquiv Γ).symm k).1)) r₂)
        (fun j ↦ Fin.addCases
          (fun k ↦ complexLiftQuadMat a
            (Fin.natAdd p ((suppEquiv Γ).symm j).1)
            (Fin.castAdd p ((suppEquiv Γ).symm k).1))
          (fun k ↦ complexLiftQuadMat a
            (Fin.natAdd p ((suppEquiv Γ).symm j).1)
            (Fin.natAdd p ((suppEquiv Γ).symm k).1)) r₂)
        r₁ := rfl

/-- Coordinate $2 \times 2|\Gamma|$ block projection $\mathbf{W}_{r\tilde{\Gamma}}$
(`lines 1466–1468`). -/
@[expose] noncomputable def complexLiftSuppBlockProj {p : ℕ} (Γ : Finset (Fin p))
    (r : Fin Γ.card) :
    EuclideanSpace ℝ (Fin (Γ.card + Γ.card)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ WithLp.toLp 2 ![w (Fin.castAdd Γ.card r), w (Fin.natAdd Γ.card r)]
      map_add' := fun u v ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun c u ↦ by ext k; fin_cases k <;> simp }

/-- Pointwise evaluation of `complexLiftSuppBlockProj`. -/
@[simp] theorem complexLiftSuppBlockProj_apply {p : ℕ} (Γ : Finset (Fin p))
    (r : Fin Γ.card) (w : EuclideanSpace ℝ (Fin (Γ.card + Γ.card))) :
    complexLiftSuppBlockProj Γ r w =
      WithLp.toLp 2 ![w (Fin.castAdd Γ.card r), w (Fin.natAdd Γ.card r)] := rfl

private lemma fin_addCases_addNat {n : ℕ} {α : Sort*} (f g : Fin n → α)
    (r : Fin n) : Fin.addCases f g (r.addNat n) = g r := by
  rw [← Fin.natAdd_eq_addNat, Fin.addCases_right]

/-- Each support-restricted lifted quadratic matrix `complexLiftSuppQuadMat Γ a` is symmetric. -/
theorem isSymm_complexLiftSuppQuadMat {p : ℕ} (Γ : Finset (Fin p))
    (a : EuclideanSpace ℂ (Fin p)) :
    (complexLiftSuppQuadMat Γ a).IsSymm := by
  ext r₁ r₂
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) r₁ <;>
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) r₂ <;>
    simp only [Matrix.transpose_apply, complexLiftSuppQuadMat, Matrix.of_apply,
      Fin.addCases_left, Fin.addCases_right, complexLiftQuadMat_apply] <;>
    ring

/-- Zero-extending a lifted support-restricted vector recovers `complexToRealVec x` whenever
`signalSupport x ⊆ Γ`. -/
lemma complexLiftExtendSupp_complexLiftRestrictSupp_of_support_subset {p : ℕ}
    {Γ : Finset (Fin p)} {x : EuclideanSpace ℂ (Fin p)} (hx : signalSupport x ⊆ Γ) :
    complexLiftExtendSupp Γ (complexLiftRestrictSupp Γ (complexToRealVec x)) =
      complexToRealVec x := by
  ext idx
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) idx
  · simp only [complexLiftExtendSupp, complexLiftRestrictSupp, WithLp.ofLp_toLp,
      Fin.addCases_left, complexToRealVec_castAdd]
    split_ifs with hj
    · simp
    · have h0 : x j = 0 := by
        by_contra hne
        exact hj (hx (mem_signalSupport.2 hne))
      simp [h0]
  · simp only [complexLiftExtendSupp, complexLiftRestrictSupp, WithLp.ofLp_toLp,
      Fin.addCases_right, complexToRealVec_natAdd]
    split_ifs with hj
    · simp
    · have h0 : x j = 0 := by
        by_contra hne
        exact hj (hx (mem_signalSupport.2 hne))
      simp [h0]

/-- Zero-extension `complexLiftExtendSupp Γ` is an isometric embedding. -/
lemma norm_complexLiftExtendSupp_sub {p : ℕ} (Γ : Finset (Fin p))
    (w₁ w₂ : EuclideanSpace ℝ (Fin (Γ.card + Γ.card))) :
    ‖complexLiftExtendSupp Γ w₁ - complexLiftExtendSupp Γ w₂‖ = ‖w₁ - w₂‖ := by
  have hsq : ‖complexLiftExtendSupp Γ w₁ - complexLiftExtendSupp Γ w₂‖ ^ 2 = ‖w₁ - w₂‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add, Fin.sum_univ_add]
    have hpart : ∀ (f : Fin p → ℝ) (g : Fin Γ.card → ℝ),
        (∀ j, f j = if hj : j ∈ Γ then g (suppEquiv Γ ⟨j, hj⟩) else 0) →
        ∑ j : Fin p, f j ^ 2 = ∑ r : Fin Γ.card, g r ^ 2 := fun f g hfg ↦ by
      have hsplit : ∑ j : Fin p, f j ^ 2 =
          ∑ j ∈ Γ, f j ^ 2 + ∑ j ∈ Finset.univ \ Γ, f j ^ 2 :=
        (Finset.sum_sdiff (Finset.subset_univ Γ)).symm.trans (add_comm _ _)
      have hout : ∑ j ∈ Finset.univ \ Γ, f j ^ 2 = 0 :=
        sum_sdiff_eq_zero_of_not_mem Γ _ fun j hnot ↦ by simp [hfg j, hnot]
      rw [hsplit, hout, add_zero, ← Finset.sum_coe_sort Γ]
      refine Fintype.sum_equiv (suppEquiv Γ) _ _ fun x ↦ ?_
      simp [hfg x.1, x.2]
    congr 1
    · refine hpart _ _ fun j ↦ ?_
      by_cases hj : j ∈ Γ <;> simp [complexLiftExtendSupp, hj]
    · refine hpart _ _ fun j ↦ ?_
      by_cases hj : j ∈ Γ <;> simp [complexLiftExtendSupp, fin_addCases_addNat, hj]
  have h1 : 0 ≤ ‖complexLiftExtendSupp Γ w₁ - complexLiftExtendSupp Γ w₂‖ := norm_nonneg _
  have h2 : 0 ≤ ‖w₁ - w₂‖ := norm_nonneg _
  nlinarith

private lemma quadForm_complexLiftSuppQuadMat_eq {p : ℕ} (Γ : Finset (Fin p))
    (a : EuclideanSpace ℂ (Fin p)) (w : EuclideanSpace ℝ (Fin (Γ.card + Γ.card))) :
    w.ofLp ⬝ᵥ (complexLiftSuppQuadMat Γ a *ᵥ w.ofLp) =
      ‖⟪a, realToComplexVec (complexLiftExtendSupp Γ w)⟫_ℂ‖ ^ 2 := by
  rw [normSq_inner_complex_eq_quadForm, complexToRealVec_realToComplexVec]
  let u := complexLiftExtendSupp Γ w
  have hsum_row : ∀ r₁ : Fin (p + p),
      (∑ s₁ : Fin (p + p), u r₁ * complexLiftQuadMat a r₁ s₁ * u s₁) =
        ∑ r : Fin Γ.card,
          (u r₁ * complexLiftQuadMat a r₁ (Fin.castAdd p ((suppEquiv Γ).symm r).1) *
            w (Fin.castAdd Γ.card r) +
           u r₁ * complexLiftQuadMat a r₁ (Fin.natAdd p ((suppEquiv Γ).symm r).1) *
            w (Fin.natAdd Γ.card r)) := fun r₁ ↦ by
    rw [Fin.sum_univ_add]
    have hhalf : ∀ (emb : Fin p → Fin (p + p)) (emb_s : Fin Γ.card → Fin (Γ.card + Γ.card)),
        (∀ j, u (emb j) = if hj : j ∈ Γ then w (emb_s (suppEquiv Γ ⟨j, hj⟩)) else 0) →
        (∑ j : Fin p, u r₁ * complexLiftQuadMat a r₁ (emb j) * u (emb j)) =
          ∑ r : Fin Γ.card,
            u r₁ * complexLiftQuadMat a r₁ (emb ((suppEquiv Γ).symm r).1) * w (emb_s r) := by
      intro emb emb_s hemb
      have hsp : ∑ j : Fin p, u r₁ * complexLiftQuadMat a r₁ (emb j) * u (emb j) =
          ∑ j ∈ Γ, u r₁ * complexLiftQuadMat a r₁ (emb j) * u (emb j) +
            ∑ j ∈ Finset.univ \ Γ, u r₁ * complexLiftQuadMat a r₁ (emb j) * u (emb j) :=
        (Finset.sum_sdiff (Finset.subset_univ Γ)).symm.trans (add_comm _ _)
      have hout :
          ∑ j ∈ Finset.univ \ Γ, u r₁ * complexLiftQuadMat a r₁ (emb j) * u (emb j) = 0 :=
        sum_sdiff_eq_zero_of_not_mem Γ _ fun j hnot ↦ by simp [hemb j, hnot]
      rw [hsp, hout, add_zero, ← Finset.sum_coe_sort Γ]
      refine Fintype.sum_equiv (suppEquiv Γ) _ _ fun x ↦ ?_
      simp [hemb x.1, x.2]
    rw [hhalf (Fin.castAdd p) (Fin.castAdd Γ.card)
          (fun j ↦ by simp [u, complexLiftExtendSupp]),
        hhalf (Fin.natAdd p) (Fin.natAdd Γ.card)
          (fun j ↦ by simp [u, complexLiftExtendSupp, fin_addCases_addNat]),
        ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun r₁ _ ↦ hsum_row r₁, Fin.sum_univ_add]
  have houter : ∀ (emb : Fin p → Fin (p + p)) (emb_s : Fin Γ.card → Fin (Γ.card + Γ.card)),
      (∀ j, u (emb j) = if hj : j ∈ Γ then w (emb_s (suppEquiv Γ ⟨j, hj⟩)) else 0) →
      (∑ j : Fin p, ∑ r : Fin Γ.card,
        (u (emb j) * complexLiftQuadMat a (emb j) (Fin.castAdd p ((suppEquiv Γ).symm r).1) *
          w (Fin.castAdd Γ.card r) +
         u (emb j) * complexLiftQuadMat a (emb j) (Fin.natAdd p ((suppEquiv Γ).symm r).1) *
          w (Fin.natAdd Γ.card r))) =
        ∑ q : Fin Γ.card, ∑ r : Fin Γ.card,
          (w (emb_s q) *
              complexLiftQuadMat a (emb ((suppEquiv Γ).symm q).1)
                (Fin.castAdd p ((suppEquiv Γ).symm r).1) *
              w (Fin.castAdd Γ.card r) +
           w (emb_s q) *
              complexLiftQuadMat a (emb ((suppEquiv Γ).symm q).1)
                (Fin.natAdd p ((suppEquiv Γ).symm r).1) *
              w (Fin.natAdd Γ.card r)) := by
    intro emb emb_s hemb
    have hsp := (Finset.sum_sdiff (Finset.subset_univ Γ)
      (f := fun j : Fin p ↦ ∑ r : Fin Γ.card,
        (u (emb j) * complexLiftQuadMat a (emb j) (Fin.castAdd p ((suppEquiv Γ).symm r).1) *
          w (Fin.castAdd Γ.card r) +
         u (emb j) * complexLiftQuadMat a (emb j) (Fin.natAdd p ((suppEquiv Γ).symm r).1) *
          w (Fin.natAdd Γ.card r)))).symm.trans (add_comm _ _)
    have hout : ∑ j ∈ Finset.univ \ Γ, ∑ r : Fin Γ.card,
        (u (emb j) * complexLiftQuadMat a (emb j) (Fin.castAdd p ((suppEquiv Γ).symm r).1) *
          w (Fin.castAdd Γ.card r) +
         u (emb j) * complexLiftQuadMat a (emb j) (Fin.natAdd p ((suppEquiv Γ).symm r).1) *
          w (Fin.natAdd Γ.card r)) = 0 :=
      sum_sdiff_eq_zero_of_not_mem Γ _ fun j hnot ↦ Finset.sum_eq_zero fun r _ ↦ by
        simp [hemb j, hnot]
    rw [hsp, hout, add_zero, ← Finset.sum_coe_sort Γ]
    refine Fintype.sum_equiv (suppEquiv Γ) _ _ fun x ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    simp [hemb x.1, x.2]
  rw [houter (Fin.castAdd p) (Fin.castAdd Γ.card)
        (fun j ↦ by simp [u, complexLiftExtendSupp]),
      houter (Fin.natAdd p) (Fin.natAdd Γ.card)
        (fun j ↦ by simp [u, complexLiftExtendSupp, fin_addCases_addNat])]
  rw [dotProduct, Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun q _ ↦ ?_
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [complexLiftSuppQuadMat_apply, Fin.addCases_left, Fin.addCases_left,
      complexLiftSuppQuadMat_apply, Fin.addCases_left, Fin.addCases_right]
    ring
  · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [complexLiftSuppQuadMat_apply, Fin.addCases_right, Fin.addCases_left,
      complexLiftSuppQuadMat_apply, Fin.addCases_right, Fin.addCases_right]
    ring

private lemma complexLiftSuppBlockProj_adjoint_apply {p : ℕ} (Γ : Finset (Fin p))
    (r : Fin Γ.card) (y : EuclideanSpace ℝ (Fin 2)) (idx : Fin (Γ.card + Γ.card)) :
    ((complexLiftSuppBlockProj Γ r).adjoint y) idx =
      Fin.addCases
        (fun r' ↦ if r' = r then y 0 else 0)
        (fun r' ↦ if r' = r then y 1 else 0)
        idx := by
  have hinner : ⟪(complexLiftSuppBlockProj Γ r).adjoint y,
      EuclideanSpace.single idx (1 : ℝ)⟫_ℝ =
      ⟪y, complexLiftSuppBlockProj Γ r (EuclideanSpace.single idx (1 : ℝ))⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two] at hinner
  have hlhs : ∑ i : Fin (Γ.card + Γ.card),
      ((EuclideanSpace.single idx (1 : ℝ)).ofLp i) *
        ((complexLiftSuppBlockProj Γ r).adjoint y).ofLp i =
      ((complexLiftSuppBlockProj Γ r).adjoint y) idx := by
    rw [Finset.sum_eq_single idx]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ idx))
  rw [hlhs] at hinner
  rw [hinner]
  refine Fin.addCases (fun r' ↦ ?_) (fun r' ↦ ?_) idx
  · have hne : Fin.natAdd Γ.card r ≠ Fin.castAdd Γ.card r' := by
      intro h; simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h; omega
    simp only [complexLiftSuppBlockProj_apply, Fin.addCases_left, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.single_apply, Fin.castAdd_inj, hne, ↓reduceIte]
    by_cases hrr : r' = r
    · simp [hrr]
    · simp [hrr, Ne.symm hrr]
  · have hne : Fin.castAdd Γ.card r ≠ Fin.natAdd Γ.card r' := by
      intro h; simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h; omega
    simp only [complexLiftSuppBlockProj_apply, Fin.addCases_right, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.single_apply, Fin.natAdd_inj, hne, ↓reduceIte]
    by_cases hrr : r' = r
    · simp [hrr]
    · simp [hrr, Ne.symm hrr]

/-- Distinct 2-block projections `complexLiftSuppBlockProj Γ r` have orthogonal adjoint ranges. -/
lemma complexLiftSuppBlockProj_orth_cross {p : ℕ} (Γ : Finset (Fin p))
    (r₁ r₂ : Fin Γ.card) (hne : r₁ ≠ r₂) (y₁ y₂ : EuclideanSpace ℝ (Fin 2)) :
    ⟪(complexLiftSuppBlockProj Γ r₁).adjoint y₁,
      (complexLiftSuppBlockProj Γ r₂).adjoint y₂⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_add]
  have h0 : ∀ emb : Fin Γ.card → Fin (Γ.card + Γ.card),
      (∀ r' y, ((complexLiftSuppBlockProj Γ r₁).adjoint y) (emb r') = if r' = r₁ then y 0 else 0) ∨
      (∀ r' y, ((complexLiftSuppBlockProj Γ r₁).adjoint y) (emb r') = if r' = r₁ then y 1 else 0) →
      (∀ r' y, ((complexLiftSuppBlockProj Γ r₂).adjoint y) (emb r') = if r' = r₂ then y 0 else 0) ∨
      (∀ r' y, ((complexLiftSuppBlockProj Γ r₂).adjoint y) (emb r') = if r' = r₂ then y 1 else 0) →
      ∑ r' : Fin Γ.card,
        ⟪((complexLiftSuppBlockProj Γ r₁).adjoint y₁) (emb r'),
          ((complexLiftSuppBlockProj Γ r₂).adjoint y₂) (emb r')⟫_ℝ = 0 := by
    intro emb h1 h2
    refine Finset.sum_eq_zero fun r' _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1 r' y₁, h2 r' y₂]; split_ifs with c1 c2
      · exact False.elim (hne (c2.symm.trans c1))
      · simp
      · simp
      · simp
    · rw [h1 r' y₁, h2 r' y₂]; split_ifs with c1 c2
      · exact False.elim (hne (c2.symm.trans c1))
      · simp
      · simp
      · simp
    · rw [h1 r' y₁, h2 r' y₂]; split_ifs with c1 c2
      · exact False.elim (hne (c2.symm.trans c1))
      · simp
      · simp
      · simp
    · rw [h1 r' y₁, h2 r' y₂]; split_ifs with c1 c2
      · exact False.elim (hne (c2.symm.trans c1))
      · simp
      · simp
      · simp
  have hl := h0 (Fin.castAdd Γ.card)
    (Or.inl fun r' y ↦ by simp [complexLiftSuppBlockProj_adjoint_apply])
    (Or.inl fun r' y ↦ by simp [complexLiftSuppBlockProj_adjoint_apply])
  have hr := h0 (Fin.natAdd Γ.card)
    (Or.inr fun r' y ↦ by rw [complexLiftSuppBlockProj_adjoint_apply, Fin.addCases_right])
    (Or.inr fun r' y ↦ by rw [complexLiftSuppBlockProj_adjoint_apply, Fin.addCases_right])
  linarith

/-- The adjoint of `complexLiftSuppBlockProj Γ r` is an isometry. -/
lemma complexLiftSuppBlockProj_adjoint_isometry {p : ℕ} (Γ : Finset (Fin p))
    (r : Fin Γ.card) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖(complexLiftSuppBlockProj Γ r).adjoint y‖ = ‖y‖ := by
  have hsq : ‖(complexLiftSuppBlockProj Γ r).adjoint y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add, Fin.sum_univ_two,
      Finset.sum_eq_single r, Finset.sum_eq_single r]
    · simp [complexLiftSuppBlockProj_adjoint_apply, fin_addCases_addNat]
    · intro b _ hb
      simp [complexLiftSuppBlockProj_adjoint_apply, fin_addCases_addNat, hb]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ r))
    · intro b _ hb; simp [complexLiftSuppBlockProj_adjoint_apply, hb]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ r))
  have h1 : 0 ≤ ‖(complexLiftSuppBlockProj Γ r).adjoint y‖ := norm_nonneg _
  have h2 : 0 ≤ ‖y‖ := norm_nonneg _
  nlinarith

/-- Sum-of-squares bound for `complexLiftSuppBlockProj Γ`. -/
lemma complexLiftSuppBlockProj_sum_sq {p : ℕ} (Γ : Finset (Fin p))
    (v : EuclideanSpace ℝ (Fin (Γ.card + Γ.card))) :
    ∑ r : Fin Γ.card, ‖complexLiftSuppBlockProj Γ r v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [complexLiftSuppBlockProj]

/-- Contraction factor `c_block = 1` for 2-dimensional complex-lift blocks. -/
lemma complexLiftSuppBlockProj_block_bound {s : ℕ} (_r : Fin s)
    (y z : EuclideanSpace ℝ (Fin 2)) (hy : y ≠ 0) :
    ‖z - (3 * ⟪y, z⟫_ℝ / (2 * ‖y‖ ^ 2)) • y‖ ≤ 1 * ‖z‖ := by
  have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hy)
  have hsq : ‖z - (3 * ⟪y, z⟫_ℝ / (2 * ‖y‖ ^ 2)) • y‖ ^ 2 ≤ (1 * ‖z‖) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, mul_pow, sq_abs]
    have halg : ‖z‖ ^ 2 - 2 * (3 * ⟪y, z⟫_ℝ / (2 * ‖y‖ ^ 2) * ⟪z, y⟫_ℝ) +
        (3 * ⟪y, z⟫_ℝ / (2 * ‖y‖ ^ 2)) ^ 2 * ‖y‖ ^ 2 =
        ‖z‖ ^ 2 - (3 / 4 : ℝ) * (⟪y, z⟫_ℝ ^ 2 / ‖y‖ ^ 2) := by
      rw [real_inner_comm z y]
      field_simp [hy_pos.ne']
      ring
    rw [halg]
    have hnn : 0 ≤ (3 / 4 : ℝ) * (⟪y, z⟫_ℝ ^ 2 / ‖y‖ ^ 2) := by positivity
    linarith [show (1 * ‖z‖) ^ 2 = ‖z‖ ^ 2 by ring]
  have h1 : 0 ≤ ‖z - (3 * ⟪y, z⟫_ℝ / (2 * ‖y‖ ^ 2)) • y‖ := norm_nonneg _
  have h2 : 0 ≤ 1 * ‖z‖ := by positivity
  nlinarith

/-- Exact equality between `restrictedObjective` on $\tilde{\Gamma}$ and `huberPRObjective` at
`realToComplexVec (complexLiftExtendSupp Γ w)`. -/
lemma restrictedObjective_complexLiftSupp_eq {n p : ℕ} (α lam : ℝ)
    (a : Fin n → EuclideanSpace ℂ (Fin p)) (b : Fin n → ℝ)
    (Γ : Finset (Fin p)) (w : EuclideanSpace ℝ (Fin (Γ.card + Γ.card))) :
    restrictedObjective α lam (fun i ↦ complexLiftSuppQuadMat Γ (a i)) b
        (complexLiftSuppBlockProj Γ) w =
      huberPRObjective α lam a b (realToComplexVec (complexLiftExtendSupp Γ w)) := by
  rw [restrictedObjective_def, restrictedLoss_def, restrictedReg_def,
    huberPRObjective_def, huberPRLoss_def, halfNormPow_complex_eq_sum_norm_rpow,
    complexToRealVec_realToComplexVec]
  simp only [quadForm_complexLiftSuppQuadMat_eq]
  congr 2
  have hsplit : ∑ j : Fin p, ‖complexLiftCoordProj j (complexLiftExtendSupp Γ w)‖ ^ ((1 : ℝ) / 2) =
      ∑ j ∈ Γ, ‖complexLiftCoordProj j (complexLiftExtendSupp Γ w)‖ ^ ((1 : ℝ) / 2) +
        ∑ j ∈ Finset.univ \ Γ,
          ‖complexLiftCoordProj j (complexLiftExtendSupp Γ w)‖ ^ ((1 : ℝ) / 2) :=
    (Finset.sum_sdiff (Finset.subset_univ Γ)).symm.trans (add_comm _ _)
  have hout : ∑ j ∈ Finset.univ \ Γ,
      ‖complexLiftCoordProj j (complexLiftExtendSupp Γ w)‖ ^ ((1 : ℝ) / 2) = 0 :=
    sum_sdiff_eq_zero_of_not_mem Γ _ fun j hnot ↦ by
      have hproj0 : complexLiftCoordProj j (complexLiftExtendSupp Γ w) = 0 := by
        ext k; fin_cases k <;>
          simp [complexLiftCoordProj_apply, complexLiftExtendSupp, fin_addCases_addNat, hnot]
      simp [hproj0]
  rw [hsplit, hout, add_zero, ← Finset.sum_coe_sort Γ]
  symm
  refine Fintype.sum_equiv (suppEquiv Γ) _ _ fun x ↦ ?_
  have hnorm : ‖complexLiftSuppBlockProj Γ (suppEquiv Γ x) w‖ =
      ‖complexLiftCoordProj x.1 (complexLiftExtendSupp Γ w)‖ := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [complexLiftSuppBlockProj, complexLiftCoordProj_apply, complexLiftExtendSupp,
      fin_addCases_addNat, x.2]
  rw [hnorm]

/-- Exact gradient bridge on $\tilde{\Gamma}$ from the complex proximal-gradient fixed-point
inclusion (`IP2025.tex`, lines 1465–1470). -/
lemma restrictedObjGrad_complexLiftRestrictSupp_eq {n p : ℕ}
    {α lam τ : ℝ} (_hα : 0 < α) (hlam : 0 < lam) (hτ : 0 < τ)
    (a : Fin n → EuclideanSpace ℂ (Fin p)) (b : Fin n → ℝ)
    {y x : EuclideanSpace ℂ (Fin p)}
    (hfp : ∀ j : Fin p,
      y j ∈ halfThreshSet (2 * lam * τ) ((x - (2 * τ : ℂ) • huberPRGrad α a b x) j)) :
    let Γ := signalSupport y
    restrictedObjGrad α lam (fun i ↦ complexLiftSuppQuadMat Γ (a i)) b
      (complexLiftSuppBlockProj Γ) (complexLiftRestrictSupp Γ (complexToRealVec y)) =
    complexLiftRestrictSupp Γ (complexToRealVec
      ((2 : ℂ) • (huberPRGrad α a b y - huberPRGrad α a b x) - (τ⁻¹ : ℂ) • (y - x))) := by
  intro Γ
  have hy_ext : complexLiftExtendSupp Γ (complexLiftRestrictSupp Γ (complexToRealVec y)) =
      complexToRealVec y :=
    complexLiftExtendSupp_complexLiftRestrictSupp_of_support_subset (Finset.Subset.refl Γ)
  have hy_comp : realToComplexVec
      (complexLiftExtendSupp Γ (complexLiftRestrictSupp Γ (complexToRealVec y))) = y := by
    rw [hy_ext, realToComplexVec_complexToRealVec]
  have hcoord_eq : ∀ r : Fin Γ.card,
      let j : Fin p := ((suppEquiv Γ).symm r).1
      restrictedObjGrad α lam (fun i ↦ complexLiftSuppQuadMat Γ (a i)) b
          (complexLiftSuppBlockProj Γ) (complexLiftRestrictSupp Γ (complexToRealVec y))
          (Fin.castAdd Γ.card r) =
        2 * (huberPRGrad α a b y j - huberPRGrad α a b x j).re - τ⁻¹ * (y j - x j).re ∧
      restrictedObjGrad α lam (fun i ↦ complexLiftSuppQuadMat Γ (a i)) b
          (complexLiftSuppBlockProj Γ) (complexLiftRestrictSupp Γ (complexToRealVec y))
          (Fin.natAdd Γ.card r) =
        2 * (huberPRGrad α a b y j - huberPRGrad α a b x j).im - τ⁻¹ * (y j - x j).im := by
    intro r
    let j : Fin p := ((suppEquiv Γ).symm r).1
    have hj_mem : j ∈ Γ := ((suppEquiv Γ).symm r).2
    have hyj_ne : y j ≠ 0 := mem_signalSupport.1 hj_mem
    have hnorm_block : ‖complexLiftSuppBlockProj Γ r
        (complexLiftRestrictSupp Γ (complexToRealVec y))‖ = ‖y j‖ := by
      have hsq : ‖complexLiftSuppBlockProj Γ r
          (complexLiftRestrictSupp Γ (complexToRealVec y))‖ ^ 2 = ‖y j‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
        simp only [complexLiftSuppBlockProj_apply, complexLiftRestrictSupp_apply,
          Fin.addCases_left, Fin.addCases_right, WithLp.ofLp_toLp, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, complexToRealVec_castAdd,
          complexToRealVec_natAdd, Real.norm_eq_abs, sq_abs, j]
        ring
      have h1 : 0 ≤ ‖complexLiftSuppBlockProj Γ r
          (complexLiftRestrictSupp Γ (complexToRealVec y))‖ := norm_nonneg _
      have h2 : 0 ≤ ‖y j‖ := norm_nonneg _
      nlinarith
    have hgrad1_re :
        restrictedLossGrad α (fun i ↦ complexLiftSuppQuadMat Γ (a i)) b
          (complexLiftRestrictSupp Γ (complexToRealVec y)) (Fin.castAdd Γ.card r) =
        2 * (huberPRGrad α a b y j).re := by
      rw [restrictedLossGrad_def, huberPRGrad_def]
      simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.smul_sum,
        smul_eq_mul, Complex.re_sum, Finset.mul_sum]
      congr 1; funext i
      rw [quadForm_complexLiftSuppQuadMat_eq, hy_comp, ofLp_euclideanCLMToMatrix_symm_apply]
      have hmv : (complexLiftSuppQuadMat Γ (a i) *ᵥ
          (complexLiftRestrictSupp Γ (complexToRealVec y)).ofLp) (Fin.castAdd Γ.card r) =
          (⟪a i, y⟫_ℂ * a i j).re := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, complexLiftSuppQuadMat,
          Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, complexLiftRestrictSupp,
          WithLp.ofLp_toLp, complexToRealVec_castAdd, complexToRealVec_natAdd,
          complexLiftQuadMat_apply, PiLp.inner_apply, Complex.re_sum,
          RCLike.inner_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Finset.sum_mul, ← Finset.sum_add_distrib]
        set f_re : Fin p → ℝ := fun k ↦
          ((y k).re * (a i k).re - (y k).im * -((a i k).im)) * (a i j).re -
            ((y k).re * -((a i k).im) + (y k).im * (a i k).re) * (a i j).im
        have hout : ∑ k ∈ Finset.univ \ Γ, f_re k = 0 :=
          sum_sdiff_eq_zero_of_not_mem Γ _ fun k hnot ↦ by
            have hyk0 : y k = 0 := by
              by_contra hne
              exact hnot (mem_signalSupport.2 hne)
            simp [f_re, hyk0]
        have hsp := (Finset.sum_sdiff (Finset.subset_univ Γ) (f := f_re)).symm.trans (add_comm _ _)
        rw [hsp, hout, add_zero, ← Finset.sum_coe_sort Γ]
        symm
        refine Fintype.sum_equiv (suppEquiv Γ) _ _ fun x ↦ ?_
        simp only [f_re, Equiv.symm_apply_apply, j]
        ring
      rw [hmv]
      simp only [Complex.real_smul, Complex.mul_re, Complex.coe_algebraMap, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    have hgrad1_im :
        restrictedLossGrad α (fun i ↦ complexLiftSuppQuadMat Γ (a i)) b
          (complexLiftRestrictSupp Γ (complexToRealVec y)) (Fin.natAdd Γ.card r) =
        2 * (huberPRGrad α a b y j).im := by
      rw [restrictedLossGrad_def, huberPRGrad_def]
      simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.smul_sum,
        smul_eq_mul, Complex.im_sum, Finset.mul_sum]
      congr 1; funext i
      rw [quadForm_complexLiftSuppQuadMat_eq, hy_comp, ofLp_euclideanCLMToMatrix_symm_apply]
      have hmv : (complexLiftSuppQuadMat Γ (a i) *ᵥ
          (complexLiftRestrictSupp Γ (complexToRealVec y)).ofLp) (Fin.natAdd Γ.card r) =
          (⟪a i, y⟫_ℂ * a i j).im := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, complexLiftSuppQuadMat,
          Matrix.of_apply, Fin.addCases_left, Fin.addCases_right, complexLiftRestrictSupp,
          WithLp.ofLp_toLp, complexToRealVec_castAdd, complexToRealVec_natAdd,
          complexLiftQuadMat_apply, PiLp.inner_apply, Complex.im_sum,
          RCLike.inner_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          mul_neg, sub_neg_eq_add, Finset.sum_mul, ← Finset.sum_add_distrib]
        set f_im : Fin p → ℝ := fun k ↦
          ((y k).re * (a i k).re + (y k).im * (a i k).im) * (a i j).im +
            (-((y k).re * (a i k).im) + (y k).im * (a i k).re) * (a i j).re
        have hout : ∑ k ∈ Finset.univ \ Γ, f_im k = 0 :=
          sum_sdiff_eq_zero_of_not_mem Γ _ fun k hnot ↦ by
            have hyk0 : y k = 0 := by
              by_contra hne
              exact hnot (mem_signalSupport.2 hne)
            simp [f_im, hyk0]
        have hsp := (Finset.sum_sdiff (Finset.subset_univ Γ) (f := f_im)).symm.trans (add_comm _ _)
        rw [hsp, hout, add_zero, ← Finset.sum_coe_sort Γ]
        symm
        refine Fintype.sum_equiv (suppEquiv Γ) _ _ fun x ↦ ?_
        simp only [f_im, Equiv.symm_apply_apply, j]
        ring
      rw [hmv]
      simp only [Complex.real_smul, Complex.mul_im, Complex.coe_algebraMap, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    have hgrad2_re :
        restrictedRegGrad (complexLiftSuppBlockProj Γ)
          (complexLiftRestrictSupp Γ (complexToRealVec y)) (Fin.castAdd Γ.card r) =
        (1 / (2 * ‖y j‖ ^ ((3 : ℝ) / 2))) * (y j).re := by
      rw [restrictedRegGrad_def]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        complexLiftSuppBlockProj_adjoint_apply, Fin.addCases_left]
      rw [Finset.sum_eq_single r]
      · rw [hnorm_block]
        simp [complexLiftSuppBlockProj, complexLiftRestrictSupp, complexToRealVec_castAdd, j]
      · intro b _ hb; simp [Ne.symm hb]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ r))
    have hgrad2_im :
        restrictedRegGrad (complexLiftSuppBlockProj Γ)
          (complexLiftRestrictSupp Γ (complexToRealVec y)) (Fin.natAdd Γ.card r) =
        (1 / (2 * ‖y j‖ ^ ((3 : ℝ) / 2))) * (y j).im := by
      rw [restrictedRegGrad_def]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        complexLiftSuppBlockProj_adjoint_apply, Fin.addCases_right]
      rw [Finset.sum_eq_single r]
      · rw [hnorm_block]
        simp [complexLiftSuppBlockProj, complexLiftRestrictSupp, fin_addCases_addNat,
          complexToRealVec_natAdd, j]
      · intro b _ hb; simp [Ne.symm hb]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ r))
    set zj : ℂ := (x - (2 * τ : ℂ) • huberPRGrad α a b x) j
    have hmin_all : ∀ u : ℂ,
        ‖y j - zj‖ ^ 2 + (2 * lam * τ) * Real.sqrt ‖y j‖ ≤
          ‖u - zj‖ ^ 2 + (2 * lam * τ) * Real.sqrt ‖u‖ :=
      (isGlobalMin_scalar_halfReg_iff (by positivity : 0 < 2 * lam * τ) zj (y j)).2 (hfp j)
    let g_c : ℂ → ℝ := fun u ↦ ‖u - zj‖ ^ 2 + (2 * lam * τ) * (‖u‖ ^ 2) ^ ((1 : ℝ) / 4)
    have hg_eq : ∀ u : ℂ, g_c u = ‖u - zj‖ ^ 2 + (2 * lam * τ) * Real.sqrt ‖u‖ := fun u ↦ by
      dsimp only [g_c]
      rw [← Real.rpow_natCast ‖u‖, ← Real.rpow_mul (norm_nonneg u),
        show (2 : ℕ) * ((1 : ℝ) / 4) = (1 : ℝ) / 2 by norm_num, Real.sqrt_eq_rpow]
    have hnorm_pos : 0 < ‖y j‖ := norm_pos_iff.2 hyj_ne
    have hnsq_pos : 0 < ‖y j‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.2 hyj_ne)
    have hpow_eq : (‖y j‖ ^ 2) ^ ((1 : ℝ) / 4 - 1) = (‖y j‖ ^ ((3 : ℝ) / 2))⁻¹ := by
      have hneg : ‖y j‖ ^ (-((3 : ℝ) / 2)) = (‖y j‖ ^ ((3 : ℝ) / 2))⁻¹ :=
        Real.rpow_neg hnorm_pos.le ((3 : ℝ) / 2)
      rw [← Real.rpow_natCast ‖y j‖, ← Real.rpow_mul hnorm_pos.le,
        show (2 : ℕ) * ((1 : ℝ) / 4 - 1) = -((3 : ℝ) / 2) by norm_num, hneg]
    have hdir : ∀ v : ℂ,
        2 * Complex.re ((y j - zj) * starRingEnd ℂ v) +
          (2 * lam * τ) * ((1 / (2 * ‖y j‖ ^ ((3 : ℝ) / 2))) *
            Complex.re (y j * starRingEnd ℂ v)) = 0 := fun v ↦ by
      let φ : ℝ → ℝ := fun t ↦ g_c (y j + (t : ℂ) * v)
      have hφ_min : IsLocalMin φ 0 := by
        refine Filter.Eventually.of_forall fun t ↦ ?_
        dsimp only [φ]
        rw [hg_eq, hg_eq]
        simpa using hmin_all (y j + (t : ℂ) * v)
      have hline : HasDerivAt (fun t : ℝ ↦ y j + (t : ℂ) * v) v 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 :=
          (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt
        simpa using (h1.mul_const v).const_add (y j)
      have hsub_line : HasDerivAt (fun t : ℝ ↦ y j + (t : ℂ) * v - zj) v 0 := by
        simpa [add_sub_assoc] using hline.sub_const zj
      have hd1 : HasDerivAt (fun t : ℝ ↦ ‖y j + (t : ℂ) * v - zj‖ ^ 2)
          (2 * Complex.re ((y j - zj) * starRingEnd ℂ v)) 0 := by
        have houter : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2)
            (2 • innerSL ℝ (y j + ((0 : ℝ) : ℂ) * v - zj)) (y j + ((0 : ℝ) : ℂ) * v - zj) := by
          simpa using (hasStrictFDerivAt_norm_sq (y j - zj)).hasFDerivAt
        have hs := houter.comp_hasDerivAt (0 : ℝ) hsub_line
        refine hs.congr_deriv ?_
        simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
          Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_zero, zero_mul, add_zero]
        ring
      have hd_nsq : HasDerivAt (fun t : ℝ ↦ ‖y j + (t : ℂ) * v‖ ^ 2)
          (2 * Complex.re (y j * starRingEnd ℂ v)) 0 := by
        have houter : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2)
            (2 • innerSL ℝ (y j + ((0 : ℝ) : ℂ) * v)) (y j + ((0 : ℝ) : ℂ) * v) := by
          simpa using (hasStrictFDerivAt_norm_sq (y j)).hasFDerivAt
        have hs := houter.comp_hasDerivAt (0 : ℝ) hline
        refine hs.congr_deriv ?_
        simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
          Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.ofReal_zero, zero_mul, add_zero]
        ring
      have hrpow : HasDerivAt (fun s : ℝ ↦ s ^ ((1 : ℝ) / 4))
          (((1 : ℝ) / 4) * (‖y j‖ ^ 2) ^ ((1 : ℝ) / 4 - 1)) (‖y j‖ ^ 2) :=
        Real.hasDerivAt_rpow_const (Or.inl hnsq_pos.ne')
      have hd2 : HasDerivAt (fun t : ℝ ↦ (2 * lam * τ) * (‖y j + (t : ℂ) * v‖ ^ 2) ^ ((1 : ℝ) / 4))
          ((2 * lam * τ) * ((1 / (2 * ‖y j‖ ^ ((3 : ℝ) / 2))) *
            Complex.re (y j * starRingEnd ℂ v))) 0 := by
        have hrpow0 : HasDerivAt (fun s : ℝ ↦ s ^ ((1 : ℝ) / 4))
            (((1 : ℝ) / 4) * (‖y j‖ ^ 2) ^ ((1 : ℝ) / 4 - 1))
            (‖y j + ((0 : ℝ) : ℂ) * v‖ ^ 2) := by
          simpa using hrpow
        have hcomp : HasDerivAt (fun t : ℝ ↦ (‖y j + (t : ℂ) * v‖ ^ 2) ^ ((1 : ℝ) / 4))
            (((1 : ℝ) / 4) * (‖y j‖ ^ 2) ^ ((1 : ℝ) / 4 - 1) *
              (2 * Complex.re (y j * starRingEnd ℂ v))) 0 := by
          simpa [Function.comp_def] using hrpow0.comp (0 : ℝ) hd_nsq
        refine (hcomp.const_mul (2 * lam * τ)).congr_deriv ?_
        rw [hpow_eq]
        have hne : ‖y j‖ ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
        field_simp [hne]
        ring
      have htot : HasDerivAt φ
          (2 * Complex.re ((y j - zj) * starRingEnd ℂ v) +
            (2 * lam * τ) * ((1 / (2 * ‖y j‖ ^ ((3 : ℝ) / 2))) *
              Complex.re (y j * starRingEnd ℂ v))) 0 :=
        hd1.add hd2
      exact IsLocalMin.hasDerivAt_eq_zero hφ_min htot
    have hdir_re := hdir 1
    have hdir_im := hdir Complex.I
    simp only [map_one, mul_one, Complex.conj_I, mul_neg, Complex.neg_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, zero_sub, neg_neg] at hdir_re hdir_im
    have h2τ : 2 * τ ≠ 0 := by positivity
    have hz_re : zj.re = (x j).re - (2 * τ) * (huberPRGrad α a b x j).re := by
      simp only [zj, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.sub_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      norm_num
    have hz_im : zj.im = (x j).im - (2 * τ) * (huberPRGrad α a b x j).im := by
      simp only [zj, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Complex.sub_im,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      norm_num
    have hstat_re : 2 * (huberPRGrad α a b x j).re + τ⁻¹ * ((y j).re - (x j).re) +
        lam * ((1 / (2 * ‖y j‖ ^ ((3 : ℝ) / 2))) * (y j).re) = 0 := by
      have hdiv := congrArg (· / (2 * τ)) hdir_re
      rw [Complex.sub_re, hz_re, zero_div] at hdiv
      field_simp [hτ.ne', h2τ] at hdiv ⊢
      linarith
    have hstat_im : 2 * (huberPRGrad α a b x j).im + τ⁻¹ * ((y j).im - (x j).im) +
        lam * ((1 / (2 * ‖y j‖ ^ ((3 : ℝ) / 2))) * (y j).im) = 0 := by
      have hdiv := congrArg (· / (2 * τ)) hdir_im
      rw [Complex.sub_im, hz_im, zero_div] at hdiv
      field_simp [hτ.ne', h2τ] at hdiv ⊢
      linarith
    constructor
    · rw [restrictedObjGrad_def]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hgrad1_re, hgrad2_re, Complex.sub_re]
      dsimp only [j] at hstat_re ⊢
      linarith
    · rw [restrictedObjGrad_def]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hgrad1_im, hgrad2_im, Complex.sub_im]
      dsimp only [j] at hstat_im ⊢
      linarith
  ext idx
  refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) idx
  · rw [(hcoord_eq r).1]
    simp [complexLiftRestrictSupp, complexToRealVec_castAdd, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]
  · rw [(hcoord_eq r).2]
    simp only [complexLiftRestrictSupp, complexToRealVec_natAdd, Fin.addCases_right,
      PiLp.sub_apply, PiLp.smul_apply, Complex.sub_im, Complex.mul_im, ← Complex.ofReal_inv,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, smul_eq_mul]
    ring

end ComplexSupportRestriction

end Papers.arxiv_2505_23273
