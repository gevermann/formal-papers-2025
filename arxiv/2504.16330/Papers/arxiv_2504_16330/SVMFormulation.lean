module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Soobin Choi, Valentina Cepeda, Andres Gomez, and Shaoning Han, "Rank-one convexification for
quadratic optimization problems with step function penalties", arXiv:2504.16330 (v1),
https://arxiv.org/abs/2504.16330. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_16330/README.md. -/

public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import Papers.arxiv_2504_16330.SdpExactness
public import Papers.arxiv_2504_16330.OneSidedHull
public import Papers.arxiv_2504_16330.LossFunction

/-!
# Robust Support Vector Machine Formulations, Conic Relaxations, and Decomposition

Formalizes Sections 2 and 6 of `arXiv:2504.16330v1`: 0–1 and hinge-loss SVMs, natural big-M
relaxations, Moore–Penrose extended reformulation, low-dimensional rank-one SDP strengthenings,
decomposition dominance, and singleton loss reduction.

## Main declarations
* `svmDesignMatrix`, `svmZeroOneObj`, `svmHingeObj`, `SvmBigMFeasible`, `svmBigMObj`,
  `SvmBigMRelaxFeasible`, `SvmBigMCardFeasible`, `isLeast_svmBigMRelax_z_eq_hinge`, `svmDesignLin`,
  `svmPseudoInv`, `svmPseudoGram`, `SvmExtendedZeroOneFeasible`, `svmExtendedZeroOneObj`,
  `iInf_svmExtendedZeroOne_eq_iInf_svmZeroOne`.
* `svmResidualMatrix`, `SvmConicPoint`, `SvmConicRelaxFeasible`, `svmConicRelaxObj`,
  `SvmConicCardRelaxFeasible`, `convex_svmConicRelaxFeasible`, `svmBigM_to_svmConicRelax`,
  `svmDecompObj`, `valid_svmDecomp_bound`, `svmDecompObj_le_svmConicRelaxObj`,
  `iInf_singleton_svmDecompObj_eq_sum_svmLossFormula`, `svm_nonvacuity_witness`.

## Source correspondence
`arXiv:2504.16330v1`, Sections 2 and 6 (`eq:SVM01`–`eq:SVMReform0`, `prop:formulation`,
`eq:SVMReform1`, `eq:SVMReform2`, `eq:substitution`, `prop:decomposition`, `eq:1dDecomp`).

## Formalization Notes
None.
-/

@[expose] public section

open Matrix Set Filter Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_16330

/-! ### SVM formulations, big-M relaxation gap, and hinge-loss equivalence -/
section Formulations
variable {n p : Type*} (a : n → EuclideanSpace ℝ p) (y : n → ℝ)
/-- Design matrix `A ∈ ℝ^{n × p}` whose `i`-th row is `y_i a_iᵀ`. -/
def svmDesignMatrix : Matrix n p ℝ := Matrix.of fun i j ↦ y i * (a i).ofLp j
@[simp] lemma svmDesignMatrix_apply (i : n) (j : p) :
    svmDesignMatrix a y i j = y i * (a i).ofLp j := rfl
/-- Multiplying `svmDesignMatrix a y` by `w.ofLp` computes the signed margin `y_i ⟪a_i, w⟫_ℝ`. -/
lemma svmDesignMatrix_mulVec_apply [Fintype p] (w : EuclideanSpace ℝ p) (i : n) :
    (svmDesignMatrix a y *ᵥ w.ofLp) i = y i * ⟪a i, w⟫_ℝ := by
  simp only [mulVec, dotProduct, svmDesignMatrix_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Feasible set of the natural big-M mixed-integer 0–1 SVM formulation. -/
def SvmBigMFeasible [Fintype p] (M : ℝ) : Set (EuclideanSpace ℝ p × (n → ℝ)) :=
  {q | IsBinary q.2 ∧ ∀ i, 1 - M * q.2 i ≤ y i * ⟪a i, q.1⟫_ℝ}
@[simp] lemma mem_svmBigMFeasible [Fintype p] {a : n → EuclideanSpace ℝ p} {y : n → ℝ} {M : ℝ}
    {w : EuclideanSpace ℝ p} {z : n → ℝ} :
    (w, z) ∈ SvmBigMFeasible a y M ↔ IsBinary z ∧ ∀ i, 1 - M * z i ≤ y i * ⟪a i, w⟫_ℝ := Iff.rfl
/-- Continuous unit-box relaxation of `SvmBigMFeasible`. -/
def SvmBigMRelaxFeasible [Fintype p] (M : ℝ) : Set (EuclideanSpace ℝ p × (n → ℝ)) :=
  {q | InUnitBox q.2 ∧ ∀ i, 1 - M * q.2 i ≤ y i * ⟪a i, q.1⟫_ℝ}
@[simp] lemma mem_svmBigMRelaxFeasible [Fintype p] {a : n → EuclideanSpace ℝ p} {y : n → ℝ} {M : ℝ}
    {w : EuclideanSpace ℝ p} {z : n → ℝ} : (w, z) ∈ SvmBigMRelaxFeasible a y M ↔
      InUnitBox z ∧ ∀ i, 1 - M * z i ≤ y i * ⟪a i, w⟫_ℝ := Iff.rfl
variable [Fintype n] [Fintype p]
/-- Objective `‖w‖^2 + λ ∑_i 1_{y_i ⟪a_i, w⟫ < 1}` of the 0–1 misclassification loss SVM. -/
noncomputable def svmZeroOneObj (lam : ℝ) (w : EuclideanSpace ℝ p) : ℝ :=
  ‖w‖ ^ 2 + lam * ∑ i, if y i * ⟪a i, w⟫_ℝ < 1 then (1 : ℝ) else 0
/-- Objective `‖w‖^2 + λ ∑_i (1 - y_i ⟪a_i, w⟫)_+` of the hinge-loss SVM. -/
noncomputable def svmHingeObj (lam : ℝ) (w : EuclideanSpace ℝ p) : ℝ :=
  ‖w‖ ^ 2 + lam * ∑ i, posPart (1 - y i * ⟪a i, w⟫_ℝ)
/-- Objective `‖w‖^2 + λ ∑_i z_i` of the big-M SVM formulation. -/
noncomputable def svmBigMObj (lam : ℝ) (w : EuclideanSpace ℝ p) (z : n → ℝ) : ℝ :=
  ‖w‖ ^ 2 + lam * ∑ i, z i
/-- Cardinality-constrained mixed-integer 0–1 SVM feasible set. -/
def SvmBigMCardFeasible (M k : ℝ) : Set (EuclideanSpace ℝ p × (n → ℝ)) :=
  {q | IsBinary q.2 ∧ ∑ i, q.2 i ≤ k ∧ ∀ i, 1 - M * q.2 i ≤ y i * ⟪a i, q.1⟫_ℝ}
@[simp] lemma mem_svmBigMCardFeasible {a : n → EuclideanSpace ℝ p} {y : n → ℝ} {M k : ℝ}
    {w : EuclideanSpace ℝ p} {z : n → ℝ} : (w, z) ∈ SvmBigMCardFeasible a y M k ↔
      IsBinary z ∧ ∑ i, z i ≤ k ∧ ∀ i, 1 - M * z i ≤ y i * ⟪a i, w⟫_ℝ := Iff.rfl
/-- Minimizing `svmBigMObj` over binary `z` recovers `svmZeroOneObj` when `1 - y_i ⟪a_i, w⟫ ≤ M`. -/
theorem isLeast_svmBigM_z_eq_zeroOne {lam M : ℝ} (hlam : 0 ≤ lam) (w : EuclideanSpace ℝ p)
    (hw : ∀ i, 1 - y i * ⟪a i, w⟫_ℝ ≤ M) : IsLeast ((fun z ↦ svmBigMObj lam w z) ''
      {z : n → ℝ | (w, z) ∈ SvmBigMFeasible a y M}) (svmZeroOneObj a y lam w) := by
  let zStar : n → ℝ := fun i ↦ if y i * ⟪a i, w⟫_ℝ < 1 then 1 else 0
  have hzBin : IsBinary zStar := fun i ↦ by by_cases h : y i * ⟪a i, w⟫_ℝ < 1 <;> simp [zStar, h]
  have hfeas : (w, zStar) ∈ SvmBigMFeasible a y M := ⟨hzBin, fun i ↦ by
    by_cases h : y i * ⟪a i, w⟫_ℝ < 1 <;> simp only [zStar, h, ↓reduceIte, mul_one, mul_zero] <;>
      linarith [hw i]⟩
  refine ⟨⟨zStar, hfeas, rfl⟩, ?_⟩; rintro _ ⟨z, ⟨hz, hmargin⟩, rfl⟩
  dsimp only at hz hmargin ⊢; rw [svmZeroOneObj, svmBigMObj]
  have hsum : (∑ i, if y i * ⟪a i, w⟫_ℝ < 1 then (1 : ℝ) else 0) ≤ ∑ i, z i :=
    Finset.sum_le_sum fun i _ ↦ by
      by_cases h : y i * ⟪a i, w⟫_ℝ < 1
      · rcases hz i with hz0 | hz1
        · exfalso; have hm := hmargin i; rw [hz0] at hm; linarith
        · simp [h, hz1]
      · simp only [h, ↓reduceIte]; exact (hz.inUnitBox i).1
  linarith [mul_le_mul_of_nonneg_left hsum hlam]
/-- Optimal-value equivalence between `SvmBigMFeasible` and `svmZeroOneObj` under `M` bound. -/
theorem iInf_svmBigM_eq_iInf_svmZeroOne {lam M : ℝ} (hlam : 0 ≤ lam) (hM : 0 ≤ M) :
    (⨅ q ∈ SvmBigMFeasible a y M, (svmBigMObj lam q.1 q.2 : EReal)) =
      ⨅ w ∈ {w | ∀ i, 1 - y i * ⟪a i, w⟫_ℝ ≤ M}, (svmZeroOneObj a y lam w : EReal) := by
  refine le_antisymm (le_iInf₂ fun w hw ↦ ?_) (le_iInf₂ fun ⟨w, z⟩ hq ↦ ?_)
  · obtain ⟨⟨zStar, hzS, hval⟩, _⟩ := isLeast_svmBigM_z_eq_zeroOne a y hlam w hw
    exact (iInf₂_le (w, zStar) hzS).trans_eq (by dsimp only at hval ⊢; rw [hval])
  · have hw : ∀ i, 1 - y i * ⟪a i, w⟫_ℝ ≤ M := fun i ↦ by
      linarith [hq.2 i, mul_le_of_le_one_right hM (hq.1.inUnitBox i).2]
    exact (iInf₂_le w hw).trans (EReal.coe_le_coe_iff.mpr
      ((isLeast_svmBigM_z_eq_zeroOne a y hlam w hw).2 ⟨z, hq, rfl⟩))
/-- For `M ≥ 1`, `(0, 1 / M)` is feasible in `SvmBigMRelaxFeasible` with cost `(λ |n|) / M`. -/
theorem svmBigMRelax_zero_weight_feasible (lam : ℝ) {M : ℝ} (hM : 1 ≤ M) :
    ((0 : EuclideanSpace ℝ p), fun _ : n ↦ 1 / M) ∈ SvmBigMRelaxFeasible a y M ∧
      svmBigMObj lam (0 : EuclideanSpace ℝ p) (fun _ : n ↦ 1 / M) =
        lam * (Fintype.card n : ℝ) / M := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  refine ⟨⟨fun _ ↦ ⟨div_nonneg zero_le_one hMpos.le, div_le_one_of_le₀ hM hMpos.le⟩,
    fun _ ↦ by rw [inner_zero_right, mul_zero, mul_one_div_cancel hMpos.ne', sub_self]⟩, ?_⟩
  rw [svmBigMObj, norm_zero, sq, zero_mul, zero_add, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]; ring
/-- As `M → ∞`, the objective value `svmBigMObj lam 0 (fun _ ↦ 1 / M)` converges to `0`. -/
theorem tendsto_svmBigMRelax_zero_weight_obj (lam : ℝ) : Tendsto
    (fun M : ℝ ↦ svmBigMObj lam (0 : EuclideanSpace ℝ p) (fun _ : n ↦ 1 / M)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun M : ℝ ↦ (lam * (Fintype.card n : ℝ)) * M⁻¹) atTop
      (𝓝 ((lam * (Fintype.card n : ℝ)) * 0)) := tendsto_const_nhds.mul tendsto_inv_atTop_zero
  rw [mul_zero] at h0; refine h0.congr fun M ↦ ?_
  rw [svmBigMObj, norm_zero, sq, zero_mul, zero_add, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, one_div, mul_assoc]
/-- Optimal relaxation `M z_i* = (1 - y_i ⟪a_i, w⟫)_+` yields `svmHingeObj a y (lam / M) w`. -/
theorem isLeast_svmBigMRelax_z_eq_hinge {lam M : ℝ} (hlam : 0 ≤ lam) (hM : 0 < M)
    (w : EuclideanSpace ℝ p) (hw : ∀ i, 1 - y i * ⟪a i, w⟫_ℝ ≤ M) :
    let zStar : n → ℝ := fun i ↦ posPart (1 - y i * ⟪a i, w⟫_ℝ) / M
    (∀ i, M * zStar i = posPart (1 - y i * ⟪a i, w⟫_ℝ)) ∧ (w, zStar) ∈ SvmBigMRelaxFeasible a y M ∧
      IsLeast ((fun z ↦ svmBigMObj lam w z) '' {z : n → ℝ | (w, z) ∈ SvmBigMRelaxFeasible a y M})
        (svmHingeObj a y (lam / M) w) := by
  intro zStar; have hMz : ∀ i, M * zStar i = posPart (1 - y i * ⟪a i, w⟫_ℝ) :=
    fun _ ↦ mul_div_cancel₀ _ hM.ne'
  have hfeas : (w, zStar) ∈ SvmBigMRelaxFeasible a y M :=
    ⟨fun i ↦ ⟨div_nonneg (posPart_nonneg _) hM.le,
      div_le_one_of_le₀ (by rw [posPart_def]; exact max_le (hw i) hM.le) hM.le⟩,
      fun i ↦ by rw [hMz i, posPart_def]; linarith [le_max_left (1 - y i * ⟪a i, w⟫_ℝ) 0]⟩
  have hval : svmBigMObj lam w zStar = svmHingeObj a y (lam / M) w := by
    simp only [svmBigMObj, svmHingeObj, zStar, div_eq_mul_inv, ← Finset.sum_mul]; ring
  refine ⟨hMz, hfeas, ⟨zStar, hfeas, hval⟩, ?_⟩; rintro _ ⟨z, ⟨hz, hmargin⟩, rfl⟩
  dsimp only at hz hmargin ⊢; rw [svmHingeObj, svmBigMObj]
  have hsum : ∑ i, posPart (1 - y i * ⟪a i, w⟫_ℝ) ≤ M * ∑ i, z i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ by
      rw [posPart_def]; exact max_le (by linarith [hmargin i]) (mul_nonneg hM.le (hz i).1)
  have hdiv : (∑ i, posPart (1 - y i * ⟪a i, w⟫_ℝ)) / M ≤ ∑ i, z i :=
    (div_le_iff₀ hM).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_left hdiv hlam, show (lam / M) *
    ∑ i, posPart (1 - y i * ⟪a i, w⟫_ℝ) = lam * ((∑ i, posPart (1 - y i * ⟪a i, w⟫_ℝ)) / M) by ring]
end Formulations

/-! ### Extended least-squares and Moore–Penrose reformulation -/
section MoorePenroseReformulation
variable {n p : Type*} (a : n → EuclideanSpace ℝ p) (y : n → ℝ)
/-- Feasible set `{(w, x, X, z) | x = 1 - A w ∧ (x, X, z) ∈ extendedSet n}`. -/
def SvmExtendedZeroOneFeasible [Fintype p] :
    Set (EuclideanSpace ℝ p × (n → ℝ) × Matrix n n ℝ × (n → ℝ)) :=
  {q | q.2.1 = (fun _ ↦ 1) - svmDesignMatrix a y *ᵥ q.1.ofLp ∧
    (q.2.1, q.2.2.1, q.2.2.2) ∈ extendedSet n}
@[simp] lemma mem_svmExtendedZeroOneFeasible [Fintype p] {a : n → EuclideanSpace ℝ p} {y : n → ℝ}
    {w : EuclideanSpace ℝ p} {x : n → ℝ} {X : Matrix n n ℝ} {z : n → ℝ} :
    (w, x, X, z) ∈ SvmExtendedZeroOneFeasible a y ↔
      x = (fun _ ↦ 1) - svmDesignMatrix a y *ᵥ w.ofLp ∧ (x, X, z) ∈ extendedSet n := Iff.rfl
/-- Euclidean linear operator `A : ℝ^p →ₗ[ℝ] ℝ^n` induced by `svmDesignMatrix a y`. -/
noncomputable def svmDesignLin [Fintype p] [DecidableEq p] :
    EuclideanSpace ℝ p →ₗ[ℝ] EuclideanSpace ℝ n := toEuclideanLin (svmDesignMatrix a y)
/-- Coordinatewise agreement `(svmDesignLin a y w).ofLp = svmDesignMatrix a y *ᵥ w.ofLp`. -/
lemma svmDesignLin_apply_ofLp [Fintype p] [DecidableEq p] (w : EuclideanSpace ℝ p) :
    (svmDesignLin a y w).ofLp = svmDesignMatrix a y *ᵥ w.ofLp := by rw [svmDesignLin, toLpLin_apply]
/-- Moore–Penrose pseudoinverse `A⁺ : ℝ^n →ₗ[ℝ] ℝ^p` of `svmDesignLin a y`. -/
noncomputable def svmPseudoInv [Fintype n] [Fintype p] [DecidableEq p] :
    EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ p := (svmDesignLin a y).moorePenroseInverse
/-- The Moore–Penrose projection `w* = A⁺ (A w)` preserves predictions `A w* = A w`. -/
theorem svmDesignLin_svmPseudoInv_svmDesignLin [Fintype n] [Fintype p] [DecidableEq p]
    (w : EuclideanSpace ℝ p) :
    svmDesignLin a y (svmPseudoInv a y (svmDesignLin a y w)) = svmDesignLin a y w :=
  (svmDesignLin a y).isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply w
/-- Orthogonal minimum-norm property: for `w* = A⁺ (A w)`, `⟪w*, w - w*⟫_ℝ = 0 ∧ ‖w*‖^2 ≤ ‖w‖^2`. -/
theorem norm_sq_svmPseudoInv_svmDesignLin_le [Fintype n] [Fintype p] [DecidableEq p]
    (w : EuclideanSpace ℝ p) : let wStar := svmPseudoInv a y (svmDesignLin a y w)
    ⟪wStar, w - wStar⟫_ℝ = 0 ∧ ‖wStar‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  intro wStar; have hmp := (svmDesignLin a y).isMoorePenroseInverse_moorePenroseInverse
  have hidem : (svmPseudoInv a y ∘ₗ svmDesignLin a y) wStar = wStar :=
    hmp.apply_apply_apply' (svmDesignLin a y w)
  have hsymm := hmp.isSymmetric_comp' w wStar
  change ⟪wStar, wStar⟫_ℝ = ⟪w, (svmPseudoInv a y ∘ₗ svmDesignLin a y) wStar⟫_ℝ at hsymm
  have horth : ⟪wStar, w - wStar⟫_ℝ = 0 := by
    rw [hidem] at hsymm; rw [inner_sub_right, hsymm, real_inner_comm wStar w, sub_self]
  have hpyth : ‖w‖ ^ 2 = ‖wStar‖ ^ 2 + ‖w - wStar‖ ^ 2 := by
    conv_lhs => rw [show w = wStar + (w - wStar) by abel]
    rw [norm_add_sq_real, horth]; ring
  exact ⟨horth, by linarith [sq_nonneg ‖w - wStar‖]⟩
variable [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
/-- Symmetric `n × n` Gram matrix `(A⁺)ᵀ A⁺` of the pseudoinverse `svmPseudoInv a y`. -/
noncomputable def svmPseudoGram : Matrix n n ℝ := Matrix.of fun i j ↦
  ⟪svmPseudoInv a y (EuclideanSpace.single i 1), svmPseudoInv a y (EuclideanSpace.single j 1)⟫_ℝ
@[simp] lemma svmPseudoGram_apply (i j : n) : svmPseudoGram a y i j =
    ⟪svmPseudoInv a y (EuclideanSpace.single i 1),
      svmPseudoInv a y (EuclideanSpace.single j 1)⟫_ℝ := rfl
/-- Quadratic identity `⟪(A⁺)ᵀ A⁺, x xᵀ⟫_ℝ = ‖A⁺ x‖_2^2` for `svmPseudoGram`. -/
theorem frobenius_inner_svmPseudoGram_vecMulVec (x : n → ℝ) :
    ⟪svmPseudoGram a y, vecMulVec x x⟫_ℝ = ‖svmPseudoInv a y (WithLp.toLp 2 x)‖ ^ 2 := by
  have hlp : (WithLp.toLp 2 x : EuclideanSpace ℝ n) =
      ∑ i : n, x i • EuclideanSpace.single i (1 : ℝ) := by ext k; simp [Pi.single_apply]
  rw [← real_inner_self_eq_norm_sq, hlp, map_sum]
  simp_rw [map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [frobenius_real_inner_eq_sum_mul]; refine Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by simp only [svmPseudoGram_apply, vecMulVec_apply]; ring
/-- The Moore–Penrose Gram matrix `svmPseudoGram a y = (A⁺)ᵀ A⁺` is positive semidefinite. -/
theorem posSemidef_svmPseudoGram : (svmPseudoGram a y).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [isHermitian_iff_isSymm]; ext i j; simp [real_inner_comm], fun x ↦ ?_⟩
  rw [star_trivial, ← frobenius_inner_vecMulVec_self, real_inner_comm,
    frobenius_inner_svmPseudoGram_vecMulVec]; exact sq_nonneg _
/-- Extended objective `‖A⁺ 1‖^2 - 2 ⟪A⁺ 1, A⁺ x⟫ + ⟪(A⁺)ᵀ A⁺, X⟫ + λ ∑_i z_i`. -/
noncomputable def svmExtendedZeroOneObj (lam : ℝ)
    (q : EuclideanSpace ℝ p × (n → ℝ) × Matrix n n ℝ × (n → ℝ)) : ℝ :=
  let oneLp : EuclideanSpace ℝ n := WithLp.toLp 2 (fun _ ↦ 1); let xLp := WithLp.toLp 2 q.2.1
  ‖svmPseudoInv a y oneLp‖ ^ 2 - 2 * ⟪svmPseudoInv a y oneLp, svmPseudoInv a y xLp⟫_ℝ +
    ⟪svmPseudoGram a y, q.2.2.1⟫_ℝ + lam * ∑ i, q.2.2.2 i
private lemma norm_sq_svmPseudoInv_of_eq_one_sub (w : EuclideanSpace ℝ p) {x : n → ℝ}
    (hx : x = (fun _ ↦ 1) - svmDesignMatrix a y *ᵥ w.ofLp) :
    ‖svmPseudoInv a y (svmDesignLin a y w)‖ ^ 2 =
      ‖svmPseudoInv a y (WithLp.toLp 2 (fun _ ↦ 1))‖ ^ 2 -
        2 * ⟪svmPseudoInv a y (WithLp.toLp 2 (fun _ ↦ 1)), svmPseudoInv a y (WithLp.toLp 2 x)⟫_ℝ +
        ⟪svmPseudoGram a y, vecMulVec x x⟫_ℝ := by
  have hlin : svmDesignLin a y w = WithLp.toLp 2 (fun _ ↦ 1) - WithLp.toLp 2 x := by
    ext i; have hxi := congrFun hx i; have haw := congrFun (svmDesignLin_apply_ofLp a y w) i
    simp only [Pi.sub_apply] at hxi; simp only [PiLp.sub_apply]; linarith
  rw [hlin, map_sub, norm_sub_sq_real, frobenius_inner_svmPseudoGram_vecMulVec]
/-- Exactness of the extended Moore–Penrose 0–1 SVM reformulation for `0 ≤ λ`. -/
theorem iInf_svmExtendedZeroOne_eq_iInf_svmZeroOne {lam : ℝ} (hlam : 0 ≤ lam) :
    (⨅ q ∈ SvmExtendedZeroOneFeasible a y, (svmExtendedZeroOneObj a y lam q : EReal)) =
      ⨅ w : EuclideanSpace ℝ p, (svmZeroOneObj a y lam w : EReal) := by
  have haw_proj (w : EuclideanSpace ℝ p) :
      svmDesignMatrix a y *ᵥ (svmPseudoInv a y (svmDesignLin a y w)).ofLp =
        svmDesignMatrix a y *ᵥ w.ofLp := by
    simp_rw [← svmDesignLin_apply_ofLp, svmDesignLin_svmPseudoInv_svmDesignLin]
  refine le_antisymm (le_iInf fun w ↦ ?_)
    (le_iInf₂ fun ⟨w, x, X, z⟩ ⟨hx, hzBin, hXpsd, hsign⟩ ↦ ?_)
  · let wStar := svmPseudoInv a y (svmDesignLin a y w)
    let x : n → ℝ := (fun _ ↦ 1) - svmDesignMatrix a y *ᵥ w.ofLp
    let z : n → ℝ := fun i ↦ if 0 < x i then 1 else 0
    have hzBin : IsBinary z := fun i ↦ by by_cases h : 0 < x i <;> simp [z, h]
    have hzSign : SignIndicator x z := (signIndicator_iff_of_isBinary hzBin).mpr fun i ↦
      ⟨fun hz1 ↦ by by_contra h; simp [z, not_lt.mpr (by linarith : x i ≤ 0)] at hz1,
        fun hz0 ↦ by by_contra h; simp [z, not_le.mp h] at hz0⟩
    have hfeas : (wStar, x, vecMulVec x x, z) ∈ SvmExtendedZeroOneFeasible a y :=
      ⟨by dsimp [x]; rw [haw_proj w], hzBin, by simp [PosSemidef.zero], hzSign⟩
    have hquad : ‖wStar‖ ^ 2 = _ := norm_sq_svmPseudoInv_of_eq_one_sub a y w (x := x) rfl
    have hnorm_le : ‖wStar‖ ^ 2 ≤ ‖w‖ ^ 2 := (norm_sq_svmPseudoInv_svmDesignLin_le a y w).2
    have hz_sum : ∑ i, z i = ∑ i, if y i * ⟪a i, w⟫_ℝ < 1 then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by
        have hiff : 0 < x i ↔ y i * ⟪a i, w⟫_ℝ < 1 := by
          simp only [x, Pi.sub_apply, svmDesignMatrix_mulVec_apply, sub_pos]
        simp [z, hiff]
    refine (iInf₂_le (wStar, x, vecMulVec x x, z) hfeas).trans (EReal.coe_le_coe_iff.mpr ?_)
    rw [svmExtendedZeroOneObj, svmZeroOneObj]; dsimp only; rw [hz_sum]; linarith
  · dsimp only at hx hzBin hXpsd hsign; let wStar := svmPseudoInv a y (svmDesignLin a y w)
    have hquad : ‖wStar‖ ^ 2 = _ := norm_sq_svmPseudoInv_of_eq_one_sub a y w hx
    have hnn := frobenius_inner_nonneg_of_posSemidef (posSemidef_svmPseudoGram a y) hXpsd
    have hsum_le : (∑ i, if y i * ⟪a i, wStar⟫_ℝ < 1 then (1 : ℝ) else 0) ≤ ∑ i, z i :=
      Finset.sum_le_sum fun i _ ↦ by
        have h2 := congrFun hx i; simp only [Pi.sub_apply] at h2
        have haw_i : y i * ⟪a i, wStar⟫_ℝ = 1 - x i := by
          rw [← svmDesignMatrix_mulVec_apply, congrFun (haw_proj w) i]; linarith
        rw [haw_i]; by_cases hlt : 1 - x i < 1
        · rcases hzBin i with hz0 | hz1
          · exfalso; linarith [((signIndicator_iff_of_isBinary hzBin).mp hsign i).2 hz0]
          · rw [hz1]; simp [hlt]
        · simp only [hlt, ↓reduceIte]; exact (hzBin.inUnitBox i).1
    rw [inner_sub_right] at hnn; refine (iInf_le _ wStar).trans (EReal.coe_le_coe_iff.mpr ?_)
    rw [svmZeroOneObj, svmExtendedZeroOneObj]; dsimp only
    linarith [mul_le_mul_of_nonneg_left hsum_le hlam]
end MoorePenroseReformulation
/-! ### Low-dimensional rank-one SDP relaxations for SVMs -/
section ConicRelaxation
variable {n p : Type*} (a : n → EuclideanSpace ℝ p) (y : n → ℝ)
/-- Decision variable tuple `(w, W, z, {g^L}_{L ∈ ℒ})` of the conic SVM relaxation. -/
abbrev SvmConicPoint (n p : Type*) (ℒ : Set (Finset n)) : Type _ :=
  EuclideanSpace ℝ p × Matrix p p ℝ × (n → ℝ) × (∀ L : ℒ, {i : n // i ∈ L.1} → ℝ)
/-- Lifted `n × n` residual matrix `1 1ᵀ - (A w) 1ᵀ - 1 (A w)ᵀ + A W Aᵀ`. -/
def svmResidualMatrix [Fintype p] (w : EuclideanSpace ℝ p) (W : Matrix p p ℝ) : Matrix n n ℝ :=
  let A := svmDesignMatrix a y; let ones : n → ℝ := fun _ ↦ 1
  vecMulVec ones ones - vecMulVec (A *ᵥ w.ofLp) ones - vecMulVec ones (A *ᵥ w.ofLp) + A * W * Aᵀ
/-- Difference identity `svmResidualMatrix a y w W - (1 - A w)(1 - A w)ᵀ = A (W - w wᵀ) Aᵀ`. -/
theorem svmResidualMatrix_sub_vecMulVec [Fintype p] (w : EuclideanSpace ℝ p) (W : Matrix p p ℝ) :
    svmResidualMatrix a y w W - vecMulVec ((fun _ ↦ 1) - svmDesignMatrix a y *ᵥ w.ofLp)
        ((fun _ ↦ 1) - svmDesignMatrix a y *ᵥ w.ofLp) =
      svmDesignMatrix a y * (W - vecMulVec w.ofLp w.ofLp) * (svmDesignMatrix a y)ᵀ := by
  let A := svmDesignMatrix a y
  have hvv : A * vecMulVec w.ofLp w.ofLp * Aᵀ = vecMulVec (A *ᵥ w.ofLp) (A *ᵥ w.ofLp) := by
    ext i j; simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct,
      Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [Matrix.mul_sub, Matrix.sub_mul, hvv]; ext i j
  simp only [svmResidualMatrix, Matrix.sub_apply, Matrix.add_apply, vecMulVec_apply, Pi.sub_apply]
  dsimp only [A]; ring
/-- Rank-one specialization: when `W = w wᵀ`, `svmResidualMatrix a y w W = (1 - A w)(1 - A w)ᵀ`. -/
theorem svmResidualMatrix_vecMulVec [Fintype p] (w : EuclideanSpace ℝ p) :
    svmResidualMatrix a y w (vecMulVec w.ofLp w.ofLp) =
      vecMulVec ((fun _ ↦ 1) - svmDesignMatrix a y *ᵥ w.ofLp)
        ((fun _ ↦ 1) - svmDesignMatrix a y *ᵥ w.ofLp) := by
  have h := svmResidualMatrix_sub_vecMulVec a y w (vecMulVec w.ofLp w.ofLp)
  rw [sub_self, Matrix.mul_zero, Matrix.zero_mul] at h; exact sub_eq_zero.mp h
/-- Principal submatrix specialization of `svmResidualMatrix_vecMulVec` on any subset `L`. -/
theorem svmResidualMatrix_vecMulVec_submatrix [Fintype p] (w : EuclideanSpace ℝ p) (L : Finset n) :
    (svmResidualMatrix a y w (vecMulVec w.ofLp w.ofLp)).submatrix
        (Subtype.val : {i : n // i ∈ L} → n) Subtype.val =
      vecMulVec (fun i : {i : n // i ∈ L} ↦ 1 - (svmDesignMatrix a y *ᵥ w.ofLp) i.1)
        (fun i : {i : n // i ∈ L} ↦ 1 - (svmDesignMatrix a y *ᵥ w.ofLp) i.1) := by
  rw [svmResidualMatrix_vecMulVec]; ext i j; simp [vecMulVec_apply]
/-- Semidefinite monotonicity: `W ⪰ w wᵀ → svmResidualMatrix a y w W ⪰ (1 - A w)(1 - A w)ᵀ`. -/
theorem posSemidef_svmResidualMatrix_sub_vecMulVec [Finite n] [Fintype p]
    {w : EuclideanSpace ℝ p} {W : Matrix p p ℝ} (hW : (W - vecMulVec w.ofLp w.ofLp).PosSemidef) :
    (svmResidualMatrix a y w W - vecMulVec ((fun _ ↦ 1) - svmDesignMatrix a y *ᵥ w.ofLp)
      ((fun _ ↦ 1) - svmDesignMatrix a y *ᵥ w.ofLp)).PosSemidef := by
  let _ := Fintype.ofFinite n; let A := svmDesignMatrix a y; let M := W - vecMulVec w.ofLp w.ofLp
  rw [svmResidualMatrix_sub_vecMulVec, posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun v ↦ ?_⟩
  · rw [isHermitian_iff_isSymm]; change (A * M * Aᵀ)ᵀ = A * M * Aᵀ
    rw [transpose_mul, transpose_mul, transpose_transpose,
      isHermitian_iff_isSymm.mp hW.isHermitian, Matrix.mul_assoc]
  · rw [star_trivial, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    have hvA : v ᵥ* A = Aᵀ *ᵥ v := by ext k; simp [vecMul, mulVec, dotProduct, mul_comm]
    rw [hvA]; simpa only [star_trivial] using hW.dotProduct_mulVec_nonneg (Aᵀ *ᵥ v)
/-- Feasible set of the low-dimensional rank-one SDP relaxation for 0–1 SVMs. -/
def SvmConicRelaxFeasible [Fintype p] (ℒ : Set (Finset n)) : Set (SvmConicPoint n p ℒ) :=
  {q | InUnitBox q.2.2.1 ∧ (q.2.1 - vecMulVec q.1.ofLp q.1.ofLp).PosSemidef ∧
    ∀ L : ℒ, (∀ i : {i : n // i ∈ L.1}, 1 - (svmDesignMatrix a y *ᵥ q.1.ofLp) i.1 ≤ q.2.2.2 L i) ∧
      (borderBlock (∑ i ∈ L.1, q.2.2.1 i) (-q.2.2.2 L)
        ((svmResidualMatrix a y q.1 q.2.1).submatrix Subtype.val Subtype.val)).PosSemidef}
@[simp] lemma mem_svmConicRelaxFeasible [Fintype p] {a : n → EuclideanSpace ℝ p} {y : n → ℝ}
    {ℒ : Set (Finset n)} {q : SvmConicPoint n p ℒ} : q ∈ SvmConicRelaxFeasible a y ℒ ↔
      InUnitBox q.2.2.1 ∧ (q.2.1 - vecMulVec q.1.ofLp q.1.ofLp).PosSemidef ∧
      ∀ L : ℒ, (∀ i : {i : n // i ∈ L.1}, 1 - (svmDesignMatrix a y *ᵥ q.1.ofLp) i.1 ≤ q.2.2.2 L i) ∧
        (borderBlock (∑ i ∈ L.1, q.2.2.1 i) (-q.2.2.2 L)
          ((svmResidualMatrix a y q.1 q.2.1).submatrix Subtype.val Subtype.val)).PosSemidef :=
  Iff.rfl
/-- Objective `⟪I, W⟫_ℝ + λ ∑_i z_i` of the conic SVM relaxation. -/
noncomputable def svmConicRelaxObj [Fintype n] [Fintype p] [DecidableEq p] {ℒ : Set (Finset n)}
    (lam : ℝ) (q : SvmConicPoint n p ℒ) : ℝ := ⟪(1 : Matrix p p ℝ), q.2.1⟫_ℝ + lam * ∑ i, q.2.2.1 i
/-- Feasible set of the cardinality-constrained conic SVM relaxation. -/
def SvmConicCardRelaxFeasible [Fintype n] [Fintype p] (ℒ : Set (Finset n)) (k : ℝ) :
    Set (SvmConicPoint n p ℒ) := {q | q ∈ SvmConicRelaxFeasible a y ℒ ∧ ∑ i, q.2.2.1 i ≤ k}
@[simp] lemma mem_svmConicCardRelaxFeasible [Fintype n] [Fintype p] {a : n → EuclideanSpace ℝ p}
    {y : n → ℝ} {ℒ : Set (Finset n)} {k : ℝ} {q : SvmConicPoint n p ℒ} :
    q ∈ SvmConicCardRelaxFeasible a y ℒ k ↔
      q ∈ SvmConicRelaxFeasible a y ℒ ∧ ∑ i, q.2.2.1 i ≤ k := Iff.rfl
private lemma vecMulVec_mulVec_self {m : Type*} [Fintype m] (v u : m → ℝ) :
    vecMulVec v v *ᵥ u = (dotProduct v u) • v := by
  ext i; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma posSemidef_vecMulVec_self {m : Type*} [Finite m] (v : m → ℝ) :
    (vecMulVec v v).PosSemidef := by
  let _ := Fintype.ofFinite m; rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨by rw [isHermitian_iff_isSymm]; ext i j; simp [vecMulVec_apply, mul_comm], fun u ↦ ?_⟩
  rw [star_trivial, vecMulVec_mulVec_self, dotProduct_smul, smul_eq_mul, dotProduct_comm u v]
  exact mul_self_nonneg _
private lemma frobenius_inner_one_vecMulVec_eq_norm_sq [Fintype p] [DecidableEq p]
    (w : EuclideanSpace ℝ p) : ⟪(1 : Matrix p p ℝ), vecMulVec w.ofLp w.ofLp⟫_ℝ = ‖w‖ ^ 2 := by
  rw [real_inner_comm, frobenius_inner_vecMulVec_self, one_mulVec, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply]; simp only [dotProduct, RCLike.inner_apply, conj_trivial]
/-- The conic SVM relaxation feasible set `SvmConicRelaxFeasible a y ℒ` is convex. -/
theorem convex_svmConicRelaxFeasible [Fintype p] (ℒ : Set (Finset n)) :
    Convex ℝ (SvmConicRelaxFeasible a y ℒ) := by
  rintro ⟨w₁, W₁, z₁, g₁⟩ ⟨hz₁, hW₁, hL₁⟩ ⟨w₂, W₂, z₂, g₂⟩ ⟨hz₂, hW₂, hL₂⟩ c₁ c₂ hc₁ hc₂ hc
  dsimp only at hz₁ hW₁ hL₁ hz₂ hW₂ hL₂
  change (c₁ • w₁ + c₂ • w₂, c₁ • W₁ + c₂ • W₂, c₁ • z₁ + c₂ • z₂, c₁ • g₁ + c₂ • g₂) ∈
    SvmConicRelaxFeasible a y ℒ; rw [mem_svmConicRelaxFeasible]; dsimp only
  have hlp : (c₁ • w₁ + c₂ • w₂).ofLp = c₁ • w₁.ofLp + c₂ • w₂.ofLp := rfl
  have hres : svmResidualMatrix a y (c₁ • w₁ + c₂ • w₂) (c₁ • W₁ + c₂ • W₂) =
      c₁ • svmResidualMatrix a y w₁ W₁ + c₂ • svmResidualMatrix a y w₂ W₂ := by
    rw [svmResidualMatrix, svmResidualMatrix, svmResidualMatrix]; dsimp only
    rw [hlp, mulVec_add, mulVec_smul, mulVec_smul]; ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
      Pi.add_apply, Pi.smul_apply, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      mul_one, one_mul]; linarith
  refine ⟨fun i ↦ ⟨add_nonneg (mul_nonneg hc₁ (hz₁ i).1) (mul_nonneg hc₂ (hz₂ i).1), ?_⟩,
    ?_, fun L ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [(hz₁ i).2, (hz₂ i).2]
  · rw [← posSemidef_borderBlock_one_iff] at hW₁ hW₂ ⊢
    have hbb : borderBlock 1 (c₁ • w₁ + c₂ • w₂).ofLp (c₁ • W₁ + c₂ • W₂) =
        c₁ • borderBlock 1 w₁.ofLp W₁ + c₂ • borderBlock 1 w₂.ofLp W₂ := by
      conv_lhs => rw [show (1 : ℝ) = c₁ * 1 + c₂ * 1 by linarith, hlp]
      rw [borderBlock_add, borderBlock_smul, borderBlock_smul]
    exact hbb ▸ (hW₁.smul hc₁).add (hW₂.smul hc₂)
  · rw [hlp, mulVec_add, mulVec_smul, mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [(hL₁ L).1 i, (hL₂ L).1 i]
  · let idx : ↥L.1 → n := Subtype.val; have hsum : ∑ i ∈ L.1, (c₁ • z₁ + c₂ • z₂) i =
        c₁ * (∑ i ∈ L.1, z₁ i) + c₂ * (∑ i ∈ L.1, z₂ i) := by
      simp [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, Finset.mul_sum]
    have hg : -(c₁ • g₁ + c₂ • g₂) L = c₁ • (-g₁ L) + c₂ • (-g₂ L) := by
      ext i; simp [Pi.add_apply, Pi.smul_apply]; ring
    have hsub : (svmResidualMatrix a y (c₁ • w₁ + c₂ • w₂) (c₁ • W₁ + c₂ • W₂)).submatrix idx idx =
        c₁ • (svmResidualMatrix a y w₁ W₁).submatrix idx idx +
          c₂ • (svmResidualMatrix a y w₂ W₂).submatrix idx idx := by rw [hres]; rfl
    rw [hsum, hg, hsub, borderBlock_add, borderBlock_smul, borderBlock_smul]
    exact ((hL₁ L).2.smul hc₁).add ((hL₂ L).2.smul hc₂)
/-- The conic objective `svmConicRelaxObj lam` is convex on `SvmConicRelaxFeasible a y ℒ`. -/
theorem convexOn_svmConicRelaxObj [Fintype n] [Fintype p] [DecidableEq p] (ℒ : Set (Finset n))
    (lam : ℝ) : ConvexOn ℝ (SvmConicRelaxFeasible a y ℒ) (svmConicRelaxObj lam) := by
  refine ⟨convex_svmConicRelaxFeasible a y ℒ, fun ⟨w₁, W₁, z₁, g₁⟩ _ ⟨w₂, W₂, z₂, g₂⟩ _
    c₁ c₂ _ _ _ ↦ ?_⟩
  change svmConicRelaxObj lam (c₁ • w₁ + c₂ • w₂, c₁ • W₁ + c₂ • W₂, c₁ • z₁ + c₂ • z₂,
    c₁ • g₁ + c₂ • g₂) ≤ _
  have hlin : ⟪(1 : Matrix p p ℝ), c₁ • W₁ + c₂ • W₂⟫_ℝ =
      c₁ * ⟪(1 : Matrix p p ℝ), W₁⟫_ℝ + c₂ * ⟪(1 : Matrix p p ℝ), W₂⟫_ℝ := by
    simp only [frobenius_real_inner_eq_sum_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  simp only [svmConicRelaxObj, hlin, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
/-- Exact-objective rank-one lifting from `SvmBigMFeasible` to `SvmConicRelaxFeasible`. -/
theorem svmBigM_to_svmConicRelax [Fintype n] [Fintype p] [DecidableEq p]
    (ℒ : Set (Finset n)) (lam M : ℝ) {w : EuclideanSpace ℝ p} {z : n → ℝ}
    (hfeas : (w, z) ∈ SvmBigMFeasible a y M) :
    ∃ (W : Matrix p p ℝ) (g : ∀ L : ℒ, {i : n // i ∈ L.1} → ℝ),
      (w, W, z, g) ∈ SvmConicRelaxFeasible a y ℒ ∧
        svmConicRelaxObj lam (w, W, z, g) = svmBigMObj lam w z := by
  rcases hfeas with ⟨hzBin, hmargin⟩; dsimp only at hzBin hmargin; let W := vecMulVec w.ofLp w.ofLp
  let g : ∀ L : ℒ, {i : n // i ∈ L.1} → ℝ := fun L i ↦
    if ∑ j ∈ L.1, z j = 0 then 0 else 1 - (svmDesignMatrix a y *ᵥ w.ofLp) i.1
  refine ⟨W, g, ⟨hzBin.inUnitBox, by simp [W, PosSemidef.zero], fun L ↦ ?_⟩, ?_⟩
  · dsimp only; let xL : {i : n // i ∈ L.1} → ℝ := fun i ↦ 1 - (svmDesignMatrix a y *ᵥ w.ofLp) i.1
    rw [svmResidualMatrix_vecMulVec_submatrix a y w L.1]; by_cases hsum0 : ∑ j ∈ L.1, z j = 0
    · have hzj0 : ∀ j ∈ L.1, z j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hzBin.inUnitBox j).1).mp hsum0
      have hg0 : g L = 0 := by ext i; simp [g, hsum0]
      refine ⟨fun i ↦ ?_, ?_⟩
      · simp only [g, hsum0, ↓reduceIte]; have hm := hmargin i.1
        rw [hzj0 i.1 i.2, mul_zero, sub_zero, ← svmDesignMatrix_mulVec_apply] at hm; linarith
      · rw [hsum0, hg0, neg_zero, posSemidef_borderBlock_zero_iff]
        exact ⟨rfl, posSemidef_vecMulVec_self xL⟩
    · obtain ⟨j₀, hj₀L, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum0
      have hge1 : 1 ≤ ∑ j ∈ L.1, z j := ((hzBin j₀).resolve_left hj₀_ne) ▸
        Finset.single_le_sum (fun j _ ↦ (hzBin.inUnitBox j).1) hj₀L
      have hg_eq : g L = xL := by ext i; simp [g, hsum0, xL]
      refine ⟨fun i ↦ by simp [g, hsum0], ?_⟩
      rw [hg_eq]; refine posSemidef_borderBlock_mono hge1 ?_; rw [posSemidef_borderBlock_one_iff]
      have hvv : vecMulVec (-xL) (-xL) = vecMulVec xL xL := by ext i j; simp [vecMulVec_apply]
      rw [hvv, sub_self]; exact PosSemidef.zero
  · rw [svmConicRelaxObj, svmBigMObj, frobenius_inner_one_vecMulVec_eq_norm_sq]
/-- Optimal-value lower bound of `SvmConicRelaxFeasible` relative to `SvmBigMFeasible`. -/
theorem iInf_svmConicRelax_le_iInf_svmBigM [Fintype n] [Fintype p] [DecidableEq p]
    (ℒ : Set (Finset n)) (lam M : ℝ) :
    (⨅ q ∈ SvmConicRelaxFeasible a y ℒ, (svmConicRelaxObj lam q : EReal)) ≤
      ⨅ q ∈ SvmBigMFeasible a y M, (svmBigMObj lam q.1 q.2 : EReal) := by
  refine le_iInf₂ fun ⟨w, z⟩ hfeas ↦ ?_
  obtain ⟨W, g, hm, hv⟩ := svmBigM_to_svmConicRelax a y ℒ lam M hfeas
  exact (iInf₂_le (w, W, z, g) hm).trans_eq (by dsimp only; rw [hv])
/-- The cardinality-constrained conic feasible set `SvmConicCardRelaxFeasible a y ℒ k` is convex. -/
theorem convex_svmConicCardRelaxFeasible [Fintype n] [Fintype p] (ℒ : Set (Finset n)) (k : ℝ) :
    Convex ℝ (SvmConicCardRelaxFeasible a y ℒ k) := by
  rintro ⟨w₁, W₁, z₁, g₁⟩ h₁ ⟨w₂, W₂, z₂, g₂⟩ h₂ c₁ c₂ hc₁ hc₂ hc
  refine ⟨convex_svmConicRelaxFeasible a y ℒ h₁.1 h₂.1 hc₁ hc₂ hc, ?_⟩
  have h1k : ∑ i, z₁ i ≤ k := h₁.2; have h2k : ∑ i, z₂ i ≤ k := h₂.2
  change ∑ i, (c₁ • z₁ + c₂ • z₂) i ≤ k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left h1k hc₁, mul_le_mul_of_nonneg_left h2k hc₂,
    show c₁ * k + c₂ * k = k by rw [← add_mul, hc, one_mul]]
/-- Exact-objective rank-one lifting from `SvmBigMCardFeasible` to `SvmConicCardRelaxFeasible`. -/
theorem svmBigMCard_to_svmConicCardRelax [Fintype n] [Fintype p] [DecidableEq p]
    (ℒ : Set (Finset n)) (M k : ℝ) {w : EuclideanSpace ℝ p} {z : n → ℝ}
    (hfeas : (w, z) ∈ SvmBigMCardFeasible a y M k) :
    ∃ (W : Matrix p p ℝ) (g : ∀ L : ℒ, {i : n // i ∈ L.1} → ℝ),
      (w, W, z, g) ∈ SvmConicCardRelaxFeasible a y ℒ k ∧ ⟪(1 : Matrix p p ℝ), W⟫_ℝ = ‖w‖ ^ 2 := by
  obtain ⟨W, g, hmem, hval⟩ := svmBigM_to_svmConicRelax a y ℒ 0 M ⟨hfeas.1, hfeas.2.2⟩
  exact ⟨W, g, ⟨hmem, hfeas.2.1⟩, by simpa [svmConicRelaxObj, svmBigMObj] using hval⟩
/-- Optimal-value lower bound of `SvmConicCardRelaxFeasible` relative to `SvmBigMCardFeasible`. -/
theorem iInf_svmConicCardRelax_le_iInf_svmBigMCard [Fintype n] [Fintype p] [DecidableEq p]
    (ℒ : Set (Finset n)) (M k : ℝ) :
    (⨅ q ∈ SvmConicCardRelaxFeasible a y ℒ k, ((⟪(1 : Matrix p p ℝ), q.2.1⟫_ℝ : ℝ) : EReal)) ≤
      ⨅ q ∈ SvmBigMCardFeasible a y M k, ((‖q.1‖ ^ 2 : ℝ) : EReal) := by
  refine le_iInf₂ fun ⟨w, z⟩ hf ↦ ?_
  obtain ⟨W, g, hm, hv⟩ := svmBigMCard_to_svmConicCardRelax a y ℒ M k hf
  exact (iInf₂_le (w, W, z, g) hm).trans_eq (by dsimp only; rw [hv])
end ConicRelaxation
/-! ### Perspective decomposition dominance -/
section Decomposition
variable {n p q : Type*} [Fintype n] [Fintype p] [Fintype q]
variable (a : n → EuclideanSpace ℝ p) (y : n → ℝ)
/-- Perspective-decomposed extended-real objective associated with a nonnegative matrix `F`. -/
noncomputable def svmDecompObj (F : Matrix q n ℝ) (lam : ℝ) (w : EuclideanSpace ℝ p)
    (z : n → ℝ) : EReal :=
  let x : n → ℝ := (fun _ ↦ 1) - svmDesignMatrix a y *ᵥ w.ofLp
  ((‖w‖ ^ 2 - ‖WithLp.toLp 2 (F *ᵥ x)‖ ^ 2 + (∑ j : q, negPart (dotProduct (F j) x) ^ 2) +
      lam * ∑ i : n, z i : ℝ) : EReal) +
    ((∑ j : q, quadDiv (posPart (dotProduct (F j) x))
      (min 1 (∑ i ∈ suppFinset (F j), z i)) : ℝ≥0∞) : EReal)
private lemma norm_sq_toLp_mulVec (F : Matrix q n ℝ) (x : n → ℝ) :
    ‖WithLp.toLp 2 (F *ᵥ x)‖ ^ 2 = ∑ j : q, (dotProduct (F j) x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [RCLike.inner_apply, conj_trivial, mulVec, sq]
/-- Validity of `svmDecompObj` as a lower bound under `F ≥ 0` and binary one-sided indicators. -/
theorem valid_svmDecomp_bound {F : Matrix q n ℝ} (hF : ∀ j i, 0 ≤ F j i) (lam : ℝ)
    (w : EuclideanSpace ℝ p) {z : n → ℝ} (hz : IsBinary z)
    (hsign : OneSidedSignIndicator ((fun _ ↦ 1) - svmDesignMatrix a y *ᵥ w.ofLp) z) :
    svmDecompObj a y F lam w z ≤ ((‖w‖ ^ 2 + lam * ∑ i : n, z i : ℝ) : EReal) := by
  let x : n → ℝ := (fun _ ↦ 1) - svmDesignMatrix a y *ᵥ w.ofLp; have hj_le (j : q) :
      quadDiv (posPart (dotProduct (F j) x)) (min 1 (∑ i ∈ suppFinset (F j), z i)) ≤
        ENNReal.ofReal (posPart (dotProduct (F j) x) ^ 2) := by
    have hhull : (x, z, (dotProduct (F j) x) ^ 2) ∈ oneSidedRankOneHullSet (F j) := by
      rw [← closure_convexHull_oneSidedRankOneSet_of_nonneg (hF j)]
      exact subset_closure (subset_convexHull ℝ _ (mem_oneSidedRankOneSet.mpr ⟨hz, le_rfl, hsign⟩))
    have hr : 0 ≤ min 1 (∑ i ∈ suppFinset (F j), z i) :=
      le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ (hz.inUnitBox i).1)
    obtain ⟨_, hpos, _⟩ := (quadDiv_posPart_add_negPart_sq_le_coe_iff (dotProduct (F j) x) hr _).mp
      (mem_oneSidedRankOneHullSet.mp hhull).2
    rw [quadDiv_le_ofReal_iff _ hr (sq_nonneg _)]
    rcases le_total (dotProduct (F j) x) 0 with hle | hge
    · rw [posPart_of_nonpos hle]; norm_num
    · rwa [← posPart_sq_add_negPart_sq (dotProduct (F j) x), negPart_of_nonneg hge,
        zero_pow (by decide), add_zero] at hpos
  have hsum_enn := (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hj_le j).trans_eq
    (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) fun _ _ ↦ sq_nonneg _).symm
  have hcoe_le := (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsum_enn).trans_eq
    (by rw [EReal.coe_ennreal_ofReal, max_eq_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])
  rw [svmDecompObj]; dsimp only; refine (add_le_add le_rfl hcoe_le).trans_eq ?_
  rw [← EReal.coe_add]; congr 1; rw [norm_sq_toLp_mulVec]
  have hsplit : ∑ j : q, (dotProduct (F j) x) ^ 2 =
      (∑ j : q, posPart (dotProduct (F j) x) ^ 2) + ∑ j : q, negPart (dotProduct (F j) x) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (posPart_sq_add_negPart_sq _).symm
  linarith
private lemma sum_subtype_suppFinset (f g : n → ℝ) (hg : ∀ i, f i = 0 → g i = 0) :
    (∑ i : {i : n // i ∈ suppFinset f}, g i.1) = ∑ i : n, g i := by
  classical
  rw [Finset.univ_eq_attach, Finset.sum_attach (suppFinset f) g]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
    hg i (by simpa [mem_suppFinset] using hi)
private lemma quad_restrict_suppFinset (f : n → ℝ) (X : Matrix n n ℝ) :
    dotProduct (fun i : {i : n // i ∈ suppFinset f} ↦ f i.1)
      (X.submatrix Subtype.val Subtype.val *ᵥ fun i : {i : n // i ∈ suppFinset f} ↦ f i.1) =
    dotProduct f (X *ᵥ f) := by
  have hrow : ∀ i : n, (∑ k : {k : n // k ∈ suppFinset f}, X i k.1 * f k.1) = (X *ᵥ f) i :=
    fun i ↦ sum_subtype_suppFinset f (fun k ↦ X i k * f k) (fun _ h ↦ by simp [h])
  simp only [dotProduct, mulVec, submatrix_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [hrow i.1]]
  exact sum_subtype_suppFinset f (fun i ↦ f i * (X *ᵥ f) i) (fun _ h ↦ by simp [h])
private lemma sum_dotProduct_mul_mul_transpose (A : Matrix n p ℝ) (F : Matrix q n ℝ)
    (M : Matrix p p ℝ) :
    (∑ j : q, dotProduct (F j) ((A * M * Aᵀ) *ᵥ F j)) = ⟪Aᵀ * Fᵀ * F * A, M⟫_ℝ := by
  let B : Matrix q p ℝ := F * A; have hrow : ∀ j : q, Aᵀ *ᵥ F j = B j := fun j ↦ by
    ext k; simp [B, mulVec, Matrix.mul_apply, dotProduct, mul_comm]
  have hterm (j : q) : dotProduct (F j) ((A * M * Aᵀ) *ᵥ F j) = ⟪vecMulVec (B j) (B j), M⟫_ℝ := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
    have hvA : F j ᵥ* A = Aᵀ *ᵥ F j := by ext k; simp [vecMul, mulVec, dotProduct, mul_comm]
    rw [hvA, hrow j, frobenius_inner_vecMulVec_self]
  have hgram : (∑ j : q, vecMulVec (B j) (B j)) = Aᵀ * Fᵀ * F * A := by
    have hBB : Bᵀ * B = Aᵀ * Fᵀ * F * A := by simp only [B, transpose_mul, Matrix.mul_assoc]
    rw [← hBB]; ext k l; simp [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← sum_inner, hgram]
/-- Pointwise dominance of `svmConicRelaxObj` over `svmDecompObj` on `SvmConicRelaxFeasible`. -/
theorem svmDecompObj_le_svmConicRelaxObj [DecidableEq p] {ℒ : Set (Finset n)} {F : Matrix q n ℝ}
    (hFL : ∀ j : q, suppFinset (F j) ∈ ℒ) (hF_nonneg : ∀ j i, 0 ≤ F j i)
    (hF_psd : ((1 : Matrix p p ℝ) -
      (svmDesignMatrix a y)ᵀ * Fᵀ * F * svmDesignMatrix a y).PosSemidef) (lam : ℝ)
    {qPt : SvmConicPoint n p ℒ} (hq : qPt ∈ SvmConicRelaxFeasible a y ℒ) :
    InUnitBox qPt.2.2.1 ∧
      svmDecompObj a y F lam qPt.1 qPt.2.2.1 ≤ (svmConicRelaxObj lam qPt : EReal) := by
  rcases qPt with ⟨w, W, z, g⟩; rcases hq with ⟨hz, hW, hL⟩; dsimp only at hz hW hL ⊢
  refine ⟨hz, ?_⟩; let A := svmDesignMatrix a y; let x : n → ℝ := (fun _ ↦ 1) - A *ᵥ w.ofLp
  let X : Matrix n n ℝ := svmResidualMatrix a y w W
  have hX_sub := posSemidef_svmResidualMatrix_sub_vecMulVec a y hW
  have hX_psd : X.PosSemidef := by
    rw [show X = (X - vecMulVec x x) + vecMulVec x x by abel]
    exact hX_sub.add (posSemidef_vecMulVec_self x)
  have hquad_xx : ∀ j : q, dotProduct (F j) (vecMulVec x x *ᵥ F j) = (dotProduct (F j) x) ^ 2 :=
    fun j ↦ by rw [vecMulVec_mulVec_self, dotProduct_smul, smul_eq_mul, dotProduct_comm x (F j), sq]
  have hu_le_t : ∀ j : q, (dotProduct (F j) x) ^ 2 ≤ dotProduct (F j) (X *ᵥ F j) := fun j ↦ by
    have hnn := hX_sub.dotProduct_mulVec_nonneg (F j)
    rw [star_trivial, sub_mulVec, dotProduct_sub, hquad_xx j] at hnn; linarith
  have hj_bound (j : q) :
      quadDiv (posPart (dotProduct (F j) x)) (min 1 (∑ i ∈ suppFinset (F j), z i)) ≤
        ENNReal.ofReal (dotProduct (F j) (X *ᵥ F j) - negPart (dotProduct (F j) x) ^ 2) := by
    rcases le_total (dotProduct (F j) x) 0 with hle | hge
    · rw [posPart_of_nonpos hle, quadDiv_zero_left]; exact bot_le
    · let L : ℒ := ⟨suppFinset (F j), hFL j⟩; let xL : {i : n // i ∈ L.1} → ℝ := fun i ↦ x i.1
      let dL : {i : n // i ∈ L.1} → ℝ := fun i ↦ F j i.1
      let XL : Matrix {i : n // i ∈ L.1} {i : n // i ∈ L.1} ℝ := X.submatrix Subtype.val Subtype.val
      have hXL_psd : XL.PosSemidef := hX_psd.submatrix Subtype.val
      have hcop_s : (borderBlock (∑ i ∈ L.1, z i) (-xL) XL).IsSymmCopositive :=
        (isCopositive_borderBlock_neg_iff_exists_ge_posSemidef hXL_psd).mpr
          ⟨g L, (hL L).1, (hL L).2⟩
      have hpsd_1 : (borderBlock 1 (-xL) XL).PosSemidef := by
        rw [posSemidef_borderBlock_one_iff]
        have h : XL - vecMulVec (-xL) (-xL) =
            (X - vecMulVec x x).submatrix Subtype.val Subtype.val := by
          ext i₁ i₂; simp [XL, xL, vecMulVec_apply]
        exact h ▸ hX_sub.submatrix Subtype.val
      have hs_nn : 0 ≤ ∑ i ∈ L.1, z i := Finset.sum_nonneg fun i _ ↦ (hz i).1
      have hcop_min : (borderBlock (min 1 (∑ i ∈ L.1, z i)) (-xL) XL).IsSymmCopositive :=
        isSymmCopositive_borderBlock_min_iff.mpr ⟨hpsd_1.isSymmCopositive, hcop_s⟩
      have hdot_eq : dotProduct (-xL) dL = -dotProduct (F j) x := by
        rw [neg_dotProduct]; refine congrArg Neg.neg ?_
        simpa [dotProduct, mul_comm] using
          sum_subtype_suppFinset (F j) (fun i ↦ x i * F j i) (fun _ h ↦ by simp [h])
      have hschur := (isSymmCopositive_borderBlock_min_one_iff hs_nn hXL_psd).mp hcop_min
        dL (fun i ↦ hF_nonneg j i.1) (by rw [hdot_eq]; linarith)
      rw [hdot_eq, neg_sq, quad_restrict_suppFinset (F j) X] at hschur
      rw [posPart_of_nonneg hge, negPart_of_nonneg hge, zero_pow (by decide), sub_zero,
        quadDiv_le_ofReal_iff _ (le_min zero_le_one hs_nn) ((sq_nonneg _).trans (hu_le_t j))]
      rcases min_cases 1 (∑ i ∈ L.1, z i) with ⟨hmin, -⟩ | ⟨hmin, -⟩
      · rw [hmin, mul_one]; exact hschur.1
      · rw [hmin, mul_comm]; exact hschur.2
  have hdiff_nn (j : q) : 0 ≤ dotProduct (F j) (X *ᵥ F j) - negPart (dotProduct (F j) x) ^ 2 := by
    linarith [hu_le_t j, posPart_sq_add_negPart_sq (dotProduct (F j) x),
      sq_nonneg (posPart (dotProduct (F j) x))]
  have hsum_enn := (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hj_bound j).trans_eq
    (ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) fun j _ ↦ hdiff_nn j).symm
  have hcoe_le := (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hsum_enn).trans_eq
    (by rw [EReal.coe_ennreal_ofReal, max_eq_left (Finset.sum_nonneg fun j _ ↦ hdiff_nn j)])
  rw [svmDecompObj, svmConicRelaxObj]
  change ((‖w‖ ^ 2 - ‖WithLp.toLp 2 (F *ᵥ x)‖ ^ 2 + (∑ j : q, negPart (dotProduct (F j) x) ^ 2) +
      lam * ∑ i : n, z i : ℝ) : EReal) + ((∑ j : q, quadDiv (posPart (dotProduct (F j) x))
        (min 1 (∑ i ∈ suppFinset (F j), z i)) : ℝ≥0∞) : EReal) ≤ _
  refine (add_le_add le_rfl hcoe_le).trans ?_; rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hsum_X : (∑ j : q, dotProduct (F j) (X *ᵥ F j)) - ‖WithLp.toLp 2 (F *ᵥ x)‖ ^ 2 =
      ⟪Aᵀ * Fᵀ * F * A, W - vecMulVec w.ofLp w.ofLp⟫_ℝ := by
    rw [norm_sq_toLp_mulVec, ← Finset.sum_sub_distrib,
      ← sum_dotProduct_mul_mul_transpose A F (W - vecMulVec w.ofLp w.ofLp)]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← hquad_xx j, ← dotProduct_sub, ← sub_mulVec]; dsimp [X, x, A]
      rw [svmResidualMatrix_sub_vecMulVec]
  have hfejer := frobenius_inner_nonneg_of_posSemidef hF_psd hW
  rw [inner_sub_left, inner_sub_right, frobenius_inner_one_vecMulVec_eq_norm_sq] at hfejer
  rw [Finset.sum_sub_distrib]; linarith
/-- Optimal-value dominance of `SvmConicRelaxFeasible` over the perspective decomposition. -/
theorem iInf_svmConicRelax_ge_iInf_svmDecomp [DecidableEq p] {ℒ : Set (Finset n)} {F : Matrix q n ℝ}
    (hFL : ∀ j : q, suppFinset (F j) ∈ ℒ) (hF_nonneg : ∀ j i, 0 ≤ F j i)
    (hF_psd : ((1 : Matrix p p ℝ) -
      (svmDesignMatrix a y)ᵀ * Fᵀ * F * svmDesignMatrix a y).PosSemidef) (lam : ℝ) :
    (⨅ r ∈ {r : EuclideanSpace ℝ p × (n → ℝ) | InUnitBox r.2}, svmDecompObj a y F lam r.1 r.2) ≤
      ⨅ qPt ∈ SvmConicRelaxFeasible a y ℒ, (svmConicRelaxObj lam qPt : EReal) := by
  refine le_iInf₂ fun qPt hq ↦ ?_
  obtain ⟨hz, hle⟩ := svmDecompObj_le_svmConicRelaxObj a y hFL hF_nonneg hF_psd lam hq
  exact (iInf₂_le (qPt.1, qPt.2.2.1) hz).trans hle
end Decomposition
/-! ### Singleton regularization bridge and intended-domain non-vacuity witness -/
private lemma ereal_coe_sum_add_ennreal_sum {m : Type*} (s : Finset m) (f : m → ℝ)
    (g : m → ℝ≥0∞) : ((∑ i ∈ s, f i : ℝ) : EReal) + ((∑ i ∈ s, g i : ℝ≥0∞) : EReal) =
      ∑ i ∈ s, (((f i : ℝ) : EReal) + ((g i : ℝ≥0∞) : EReal)) := by
  classical
  have hcoe (e : ℝ≥0∞) (he : e ≠ ⊤) : (e : EReal) = (e.toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal he]
    rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    set r₁ := f a; set r₂ := ∑ i ∈ s, f i; set e₁ := g a; set e₂ := ∑ i ∈ s, g i
    by_cases he₁ : e₁ = ⊤
    · by_cases he₂ : e₂ = ⊤
      · simp [he₁, he₂]
      · rw [he₁, top_add, EReal.coe_ennreal_top, EReal.coe_add_top, EReal.coe_add_top,
          hcoe e₂ he₂, ← EReal.coe_add, add_comm ⊤, EReal.coe_add_top]
    · by_cases he₂ : e₂ = ⊤
      · rw [he₂, add_top, EReal.coe_ennreal_top, EReal.coe_add_top, hcoe e₁ he₁, ← EReal.coe_add,
          EReal.coe_add_top, EReal.coe_add_top]
      · have he₁₂ : e₁ + e₂ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨he₁, he₂⟩
        rw [hcoe _ he₁₂, ENNReal.toReal_add he₁ he₂, hcoe e₁ he₁, hcoe e₂ he₂]
        simp only [← EReal.coe_add]; congr 1; ring
private lemma singleton_svmDecompObj_eq {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (a : n → EuclideanSpace ℝ p) (y : n → ℝ) {d : n → ℝ} (hd : ∀ i, 0 < d i)
    (lam : ℝ) (w : EuclideanSpace ℝ p) {z : n → ℝ} (hz : InUnitBox z) :
    svmDecompObj a y (diagonal fun i ↦ Real.sqrt (d i)) lam w z =
      ((‖w‖ ^ 2 : ℝ) : EReal) + ∑ i : n, svmLossObj (1 - y i * ⟪a i, w⟫_ℝ) (d i) lam (z i) := by
  let xi : n → ℝ := fun i ↦ 1 - y i * ⟪a i, w⟫_ℝ; let F := diagonal fun i ↦ Real.sqrt (d i)
  let x : n → ℝ := (fun _ ↦ 1) - svmDesignMatrix a y *ᵥ w.ofLp
  have hdot : ∀ i, dotProduct (F i) x = Real.sqrt (d i) * xi i := fun i ↦ by
    simp [F, x, xi, dotProduct, diagonal_apply, svmDesignMatrix_mulVec_apply]
  have henn : (∑ i : n, quadDiv (posPart (dotProduct (F i) x))
      (min 1 (∑ k ∈ suppFinset (F i), z k))) =
      ∑ i : n, ENNReal.ofReal (d i) * quadDiv (posPart (xi i)) (z i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hsd : Real.sqrt (d i) ≠ 0 := (Real.sqrt_pos.mpr (hd i)).ne'
      have hsupp : suppFinset (F i) = {i} := by
        ext k; simp only [F, mem_suppFinset, diagonal_apply, Finset.mem_singleton]
        by_cases hik : i = k
        · subst hik; simp [hsd]
        · simp [hik, Ne.symm hik]
      have hpos : posPart (dotProduct (F i) x) = Real.sqrt (d i) * posPart (xi i) := by
        rw [hdot i, posPart_def, posPart_def, mul_max_of_nonneg _ _ (Real.sqrt_nonneg _), mul_zero]
      rw [hsupp, Finset.sum_singleton, min_eq_right (hz i).2, hpos, quadDiv_def, quadDiv_def]
      by_cases hu : posPart (xi i) = 0
      · simp [hu]
      · simp only [mul_ne_zero hsd hu, hu, ↓reduceIte]
        rw [mul_pow, Real.sq_sqrt (hd i).le, ENNReal.ofReal_mul (hd i).le, mul_div_assoc]
  have hFx : ‖WithLp.toLp 2 (F *ᵥ x)‖ ^ 2 = ∑ i : n, d i * xi i ^ 2 :=
    (norm_sq_toLp_mulVec F x).trans <| Finset.sum_congr rfl fun i _ ↦ by
      rw [hdot i, mul_pow, Real.sq_sqrt (hd i).le]
  have hneg : (∑ i : n, negPart (dotProduct (F i) x) ^ 2) = ∑ i : n, d i * negPart (xi i) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      have hn : negPart (dotProduct (F i) x) = Real.sqrt (d i) * negPart (xi i) := by
        rw [hdot i, negPart_def, negPart_def, mul_min_of_nonneg _ _ (Real.sqrt_nonneg _), mul_zero]
      rw [hn, mul_pow, Real.sq_sqrt (hd i).le]
  let f : n → ℝ := fun i ↦ lam * z i - d i * xi i ^ 2 + d i * negPart (xi i) ^ 2
  let g : n → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (d i) * quadDiv (posPart (xi i)) (z i)
  have hreal : ‖w‖ ^ 2 - (∑ i : n, d i * xi i ^ 2) + (∑ j : n, d j * negPart (xi j) ^ 2) +
      lam * ∑ i : n, z i = ‖w‖ ^ 2 + ∑ i : n, f i := by
    dsimp only [f]; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hassoc : ((‖w‖ ^ 2 + ∑ i : n, f i : ℝ) : EReal) + ((∑ i : n, g i : ℝ≥0∞) : EReal) =
      ((‖w‖ ^ 2 : ℝ) : EReal) +
        (((∑ i : n, f i : ℝ) : EReal) + ((∑ i : n, g i : ℝ≥0∞) : EReal)) := by
    by_cases hg_top : (∑ i : n, g i) = ⊤
    · rw [hg_top, EReal.coe_ennreal_top, EReal.coe_add_top, EReal.coe_add_top, EReal.coe_add_top]
    · have hcoe : ((∑ i : n, g i : ℝ≥0∞) : EReal) = ((∑ i : n, g i).toReal : EReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hg_top]
        rw [EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
      rw [hcoe]; simp only [← EReal.coe_add]; congr 1; ring
  rw [svmDecompObj]
  change ((‖w‖ ^ 2 - ‖WithLp.toLp 2 (F *ᵥ x)‖ ^ 2 + (∑ j : n, negPart (dotProduct (F j) x) ^ 2) +
      lam * ∑ i : n, z i : ℝ) : EReal) + ((∑ j : n, quadDiv (posPart (dotProduct (F j) x))
        (min 1 (∑ i ∈ suppFinset (F j), z i)) : ℝ≥0∞) : EReal) = _
  rw [henn, hFx, hneg, hreal]; exact hassoc.trans
    (congrArg _ (ereal_coe_sum_add_ennreal_sum Finset.univ f g))
/-- Minimizing `svmDecompObj` with `F = Diag(√d)` over `[0,1]^n` equals
`‖w‖^2 + ∑_i svmLossFormula (1 - y_i ⟪a_i, w⟫_ℝ) d_i λ`. -/
theorem iInf_singleton_svmDecompObj_eq_sum_svmLossFormula {n p : Type*} [Fintype n]
    [DecidableEq n] [Fintype p] (a : n → EuclideanSpace ℝ p) (y : n → ℝ)
    {d : n → ℝ} (hd : ∀ i, 0 < d i) {lam : ℝ} (hlam : 0 < lam) (w : EuclideanSpace ℝ p) :
    (⨅ z ∈ {z : n → ℝ | InUnitBox z},
        svmDecompObj a y (diagonal fun i ↦ Real.sqrt (d i)) lam w z) =
      ((‖w‖ ^ 2 + ∑ i : n, svmLossFormula (1 - y i * ⟪a i, w⟫_ℝ) (d i) lam : ℝ) : EReal) := by
  let u : n → ℝ := fun i ↦ 1 - y i * ⟪a i, w⟫_ℝ
  have hsum_coe : ((∑ i : n, svmLossFormula (u i) (d i) lam : ℝ) : EReal) =
      ∑ i : n, (svmLossFormula (u i) (d i) lam : EReal) := by
    simpa using ereal_coe_sum_add_ennreal_sum Finset.univ (fun i ↦ svmLossFormula (u i) (d i) lam) 0
  have hcoe : ((‖w‖ ^ 2 + ∑ i : n, svmLossFormula (u i) (d i) lam : ℝ) : EReal) =
      ((‖w‖ ^ 2 : ℝ) : EReal) + ∑ i : n, (svmLossFormula (u i) (d i) lam : EReal) := by
    rw [EReal.coe_add, hsum_coe]
  refine le_antisymm ?_ (le_iInf₂ fun z hz ↦ ?_)
  · have hzS : InUnitBox (fun i ↦ svmLossMinimizer (u i) (d i) lam) :=
      fun i ↦ svmLossMinimizer_mem_Icc _ (d i) lam
    refine (iInf₂_le _ hzS).trans_eq ?_; rw [singleton_svmDecompObj_eq a y hd lam w hzS, hcoe]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ svmLossObj_svmLossMinimizer (hd i) hlam)
  · rw [singleton_svmDecompObj_eq a y hd lam w hz, hcoe]
    exact add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦
      (isLeast_svmLossObj_image (hd i) hlam).2 ⟨z i, hz i, rfl⟩)
/-- Explicit 3-point, 2-feature binary-labeled dataset with an outlier jointly inhabiting all SVM
feasible sets and perspective-decomposition hypotheses. -/
theorem svm_nonvacuity_witness :
    ∃ (a : Fin 3 → EuclideanSpace ℝ (Fin 2)) (y : Fin 3 → ℝ) (d : Fin 3 → ℝ)
      (w : EuclideanSpace ℝ (Fin 2)) (z : Fin 3 → ℝ) (qPt : SvmConicPoint (Fin 3) (Fin 2) univ),
      (∀ i, y i = 1 ∨ y i = -1) ∧ w ≠ 0 ∧ (∀ i, 0 < d i) ∧
      (w, z) ∈ SvmBigMFeasible a y 4 ∧ (w, z) ∈ SvmBigMCardFeasible a y 4 1 ∧
      (∀ i, 1 - y i * ⟪a i, w⟫_ℝ ≤ 4) ∧ qPt ∈ SvmConicRelaxFeasible a y univ ∧
      qPt ∈ SvmConicCardRelaxFeasible a y univ 1 ∧ (let F := diagonal fun i ↦ Real.sqrt (d i);
        (∀ j, suppFinset (F j) ∈ (univ : Set (Finset (Fin 3)))) ∧ (∀ j i, 0 ≤ F j i) ∧
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) -
          (svmDesignMatrix a y)ᵀ * Fᵀ * F * svmDesignMatrix a y).PosSemidef) := by
  let a : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0]]
  let y : Fin 3 → ℝ := ![1, 1, -1]; let d : Fin 3 → ℝ := fun _ ↦ 1 / 4
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]; let z : Fin 3 → ℝ := ![0, 0, 1]
  have hw_ne : w ≠ 0 := fun h0 ↦ by simpa [w] using congrFun (congrArg WithLp.ofLp h0) 0
  have hinner : ∀ i : Fin 3, ⟪a i, w⟫_ℝ = 1 := fun i ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases i <;> norm_num [a, w]
  have hmargin : ∀ i : Fin 3, 1 - 4 * z i ≤ y i * ⟪a i, w⟫_ℝ := fun i ↦ by
    rw [hinner i]; fin_cases i <;> norm_num [y, z]
  have hzBin : IsBinary z := fun i ↦ by fin_cases i <;> simp [z]
  have hBigMCard : (w, z) ∈ SvmBigMCardFeasible a y 4 1 :=
    ⟨hzBin, by simp [Fin.sum_univ_three, z], hmargin⟩
  obtain ⟨W, g, hConicCard, _⟩ := svmBigMCard_to_svmConicCardRelax a y univ 4 1 hBigMCard
  let F : Matrix (Fin 3) (Fin 3) ℝ := diagonal fun i ↦ Real.sqrt (d i)
  have hsqrt : ∀ i : Fin 3, Real.sqrt (d i) = 1 / 2 := fun _ ↦ by
    dsimp [d]; rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let Mpsd := (1 : Matrix (Fin 2) (Fin 2) ℝ) - (svmDesignMatrix a y)ᵀ * Fᵀ * F * svmDesignMatrix a y
  have hMpsd : Mpsd 0 0 = 1 / 2 ∧ Mpsd 0 1 = 0 ∧ Mpsd 1 0 = 0 ∧ Mpsd 1 1 = 3 / 4 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [Mpsd, F, hsqrt, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
        transpose_apply, diagonal_apply, svmDesignMatrix_apply, Fin.sum_univ_three, a, y]; norm_num
  have hF_psd : Mpsd.PosSemidef := posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by rw [isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [hMpsd.2.1, hMpsd.2.2.1], fun v ↦ by
      rw [star_trivial]; simp only [dotProduct, mulVec, Fin.sum_univ_two, hMpsd.1, hMpsd.2.1,
        hMpsd.2.2.1, hMpsd.2.2.2]
      rw [show v 0 * (1 / 2 * v 0 + 0 * v 1) + v 1 * (0 * v 0 + 3 / 4 * v 1) =
        1 / 2 * v 0 ^ 2 + 3 / 4 * v 1 ^ 2 by ring]; positivity⟩
  exact ⟨a, y, d, w, z, (w, W, z, g), fun i ↦ by fin_cases i <;> simp [y], hw_ne,
    fun _ ↦ by norm_num [d], ⟨hzBin, hmargin⟩, hBigMCard,
    fun i ↦ by rw [hinner i]; fin_cases i <;> norm_num [y], hConicCard.1, hConicCard,
    fun _ ↦ mem_univ _, fun j i ↦ by by_cases h : j = i <;> simp [h, Real.sqrt_nonneg], hF_psd⟩
end Papers.arxiv_2504_16330
