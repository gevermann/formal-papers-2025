module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Optimization.SelfConcordant.MatrixBounds
public import Papers.arxiv_2504_05819.PopDesignMatrix
import Mathlib.Probability.Independence.Integration

/-!
# Expected Inverse Regularized Design Entry Bound (Lemma 3.2)

This module formalizes Lemma 3.2 of Jirak, Kneip, Meister, and Pahl: using the
second-order resolvent expansion of $(\mathcal{M} + \mathcal{S})^{-1}$ around
$(n \mathcal{M}_n + \mathcal{S})^{-1}$ together with pairwise independence and identical
distribution of the covariates, it establishes
$$
  \mathbb{E}\bigl[\mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1} \mathbf{e}_0\bigr]
  \le \frac{2 - \delta^2}{1 - \delta^2} n^{-1} u_0
$$
for $\delta \in (0, 1)$.

## Main declarations

* `Papers.arxiv_2504_05819.measurable_designInv_entry`: measurability of entries of
  $(\mathcal{M} + \mathcal{S})^{-1}$.
* `Papers.arxiv_2504_05819.dotProduct_zeroIndexVec_designInv_le_one`: uniform bound
  $\mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1} \mathbf{e}_0 \le 1$.
* `Papers.arxiv_2504_05819.integrable_designInv_zero`: integrability of
  $\mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1} \mathbf{e}_0$.
* `Papers.arxiv_2504_05819.expected_inv_design_add_tikhonov_le`: Lemma 3.2 upper bound on
  $\mathbb{E}[\mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1} \mathbf{e}_0]$.

## Source correspondence

* Section 3, Lemma 3.2 (`main.tex`, lines 187–195).
* Section 5 (`main.tex`, lines 441–460): proof via second-order resolvent identity and eq. (5.10).
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators Finset Matrix MatrixOrder

namespace Papers.arxiv_2504_05819

section VarianceHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem measurable_monomialVal (x : H) (φ : HilbertBasis ℕ ℝ H) (J : ℕ) (k : Fin J → ℕ)
    [MeasurableSpace H] [OpensMeasurableSpace H] :
    Measurable (fun y : H ↦ monomialVal x φ J y k) := by
  simp_rw [monomialVal_def]
  refine Finset.measurable_prod _ fun l _ ↦ ?_
  have hcont : Continuous (fun y : H ↦ ⟪y - x, φ l.val⟫_ℝ ^ k l) :=
    ((continuous_id.sub continuous_const).inner continuous_const).pow (k l)
  exact hcont.measurable

private theorem resolvent_sub_resolvent_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : IsUnit A) (hB : IsUnit B) :
    A⁻¹ - B⁻¹ = B⁻¹ * (A - B) * A⁻¹ * (A - B) * B⁻¹ - B⁻¹ * (A - B) * B⁻¹ := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hBdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAdet
  have hAA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hAdet
  have hBB : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBdet
  have hBB' : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hBdet
  have hstep1 : B⁻¹ * (A - B) * A⁻¹ = B⁻¹ - A⁻¹ := by
    calc
      B⁻¹ * (A - B) * A⁻¹ = B⁻¹ * (A * A⁻¹) - (B⁻¹ * B) * A⁻¹ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = B⁻¹ - A⁻¹ := by rw [hAA, hBB', Matrix.mul_one, Matrix.one_mul]
  symm
  calc
    B⁻¹ * (A - B) * A⁻¹ * (A - B) * B⁻¹ - B⁻¹ * (A - B) * B⁻¹
      = (B⁻¹ - A⁻¹) * (A - B) * B⁻¹ - B⁻¹ * (A - B) * B⁻¹ := by rw [hstep1]
    _ = -((A⁻¹ * A) * B⁻¹ - A⁻¹ * (B * B⁻¹)) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    _ = A⁻¹ - B⁻¹ := by rw [hAA', hBB, Matrix.one_mul, Matrix.mul_one, neg_sub]

private theorem tikhonovMatrix_inv_eq (J K : ℕ) :
    (tikhonovMatrix J K)⁻¹ =
      Matrix.diagonal fun k : multiIndexSet J K ↦ (Nat.multinomial Finset.univ k.1 : ℝ) := by
  classical
  let D : Matrix (multiIndexSet J K) (multiIndexSet J K) ℝ :=
    Matrix.diagonal fun k : multiIndexSet J K ↦ (Nat.multinomial Finset.univ k.1 : ℝ)
  have hmul : tikhonovMatrix J K * D = 1 := by
    rw [tikhonovMatrix_def, Matrix.diagonal_mul_diagonal]
    ext k k'
    by_cases hkk' : k = k'
    · subst hkk'
      have hpos : 0 < (Nat.multinomial Finset.univ k.1 : ℝ) := by
        have h := tikhonovMatrix_diag_pos J K k
        rw [tikhonovMatrix_apply_same] at h
        exact inv_pos.mp h
      simp [inv_mul_cancel₀ hpos.ne']
    · simp [hkk']
  exact Matrix.inv_eq_right_inv hmul

private theorem designMatrix_add_tikhonovMatrix_inv_le (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) {n : ℕ} (δ : ℝ) (X : Fin n → H) :
    (designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ ≤ (tikhonovMatrix J K)⁻¹ := by
  classical
  refine (tikhonovMatrix_posDef J K).inv_le_inv ?_
  rw [Matrix.le_iff]
  simpa using designMatrix_posSemidef x φ J K δ X

private theorem measurable_inv_matrix_entry {Ω : Type*} {m : MeasurableSpace Ω}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Ω → Matrix ι ι ℝ} (hA_meas : ∀ i j, Measurable[m] (fun ω ↦ A ω i j))
    (hA_unit : ∀ ω, IsUnit (A ω)) (i j : ι) :
    Measurable[m] (fun ω ↦ (A ω)⁻¹ i j) := by
  let _ : MeasurableSpace Ω := m
  have hdet : Measurable (fun ω ↦ (A ω).det) := by
    simp_rw [Matrix.det_apply]
    refine Finset.measurable_sum _ fun σ _ ↦ ?_
    exact (Finset.measurable_prod _ fun r _ ↦ hA_meas (σ r) r).const_smul _
  have hadj : Measurable (fun ω ↦ (A ω).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine Finset.measurable_sum _ fun σ _ ↦ ?_
    refine (Finset.measurable_prod _ fun r _ ↦ ?_).const_smul _
    by_cases hrj : σ r = j
    · simp [Matrix.updateRow_apply, hrj, measurable_const]
    · simp [Matrix.updateRow_apply, hrj, hA_meas]
  have heq : (fun ω ↦ (A ω)⁻¹ i j) = fun ω ↦ (A ω).det⁻¹ * (A ω).adjugate i j := by
    ext ω
    have hdet_u : IsUnit (A ω).det := (Matrix.isUnit_iff_isUnit_det _).mp (hA_unit ω)
    rw [Matrix.nonsing_inv_apply _ hdet_u, Matrix.smul_apply, smul_eq_mul,
      Units.val_inv_eq_inv_val]
    simp
  rw [heq]
  exact hdet.inv.mul hadj

/-- Measurability of each matrix entry of `(designMatrix x φ J K δ (X · ω) + tikhonovMatrix J K)⁻¹`
with respect to any sub-$\sigma$-algebra making every `X i` measurable. -/
theorem measurable_designInv_entry [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} {m : MeasurableSpace Ω}
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) {n : ℕ} (δ : ℝ)
    (X : Fin n → Ω → H) (hX : ∀ i : Fin n, Measurable[m] (X i))
    (k k' : multiIndexSet J K) :
    Measurable[m] (fun ω ↦
      (designMatrix x φ J K δ (fun i ↦ X i ω) + tikhonovMatrix J K)⁻¹ k k') := by
  refine measurable_inv_matrix_entry (m := m)
    (A := fun ω ↦ designMatrix x φ J K δ (fun i ↦ X i ω) + tikhonovMatrix J K) ?_
    (fun ω ↦ isUnit_designMatrix_add_tikhonovMatrix x φ J K δ _) k k'
  intro a b
  let _ : MeasurableSpace Ω := m
  simp only [designMatrix_def]
  refine (Finset.measurable_sum _ fun i _ ↦ ?_).add measurable_const
  exact (((measurable_monomialVal x φ J a.1).mul
    (measurable_monomialVal x φ J b.1)).indicator (measurableSet_localBall x δ)).comp (hX i)

private theorem dotProduct_zeroIndexVec_tikhonov_inv (J K : ℕ) (hK : 1 ≤ K) :
    dotProduct (zeroIndexVec J K hK) ((tikhonovMatrix J K)⁻¹ *ᵥ zeroIndexVec J K hK) = 1 := by
  have hS_pd : (tikhonovMatrix J K).PosDef := tikhonovMatrix_posDef J K
  have hmult0 : Nat.multinomial Finset.univ (0 : Fin J → ℕ) = 1 := by
    have hs := Nat.multinomial_spec Finset.univ (0 : Fin J → ℕ)
    simpa using hs
  have hmul : tikhonovMatrix J K *ᵥ zeroIndexVec J K hK = zeroIndexVec J K hK := by
    ext k
    rw [tikhonovMatrix_def, Matrix.mulVec_diagonal]
    by_cases hk : k = ⟨0, zero_mem_multiIndexSet hK⟩
    · subst hk; simp [zeroIndexVec_zero, hmult0]
    · simp [zeroIndexVec_apply_of_ne J K hK hk]
  have hinv_e0 : (tikhonovMatrix J K)⁻¹ *ᵥ zeroIndexVec J K hK = zeroIndexVec J K hK := by
    calc
      (tikhonovMatrix J K)⁻¹ *ᵥ zeroIndexVec J K hK
        = (tikhonovMatrix J K)⁻¹ *ᵥ (tikhonovMatrix J K *ᵥ zeroIndexVec J K hK) := by
            rw [hmul]
      _ = ((tikhonovMatrix J K)⁻¹ * tikhonovMatrix J K) *ᵥ zeroIndexVec J K hK := by
            rw [Matrix.mulVec_mulVec]
      _ = zeroIndexVec J K hK := by
            rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS_pd.isUnit),
              Matrix.one_mulVec]
  rw [hinv_e0, zeroIndexVec_def, dotProduct,
    Finset.sum_eq_single ⟨0, zero_mem_multiIndexSet hK⟩]
  · simp
  · intro k _ hk; simp [hk]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- Uniform upper bound $\mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1} \mathbf{e}_0 \le 1$
since $\mathcal{S}^{-1}$ has $(0, 0)$ entry equal to `1`. -/
theorem dotProduct_zeroIndexVec_designInv_le_one (x : H) (φ : HilbertBasis ℕ ℝ H)
    (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (δ : ℝ) (X : Fin n → H) :
    dotProduct (zeroIndexVec J K hK)
      ((designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ *ᵥ zeroIndexVec J K hK) ≤ 1 := by
  have hS_pd : (tikhonovMatrix J K).PosDef := tikhonovMatrix_posDef J K
  have hinv_le : (designMatrix x φ J K δ X + tikhonovMatrix J K)⁻¹ ≤ (tikhonovMatrix J K)⁻¹ :=
    designMatrix_add_tikhonovMatrix_inv_le x φ J K δ X
  have hMS_pd := designMatrix_add_tikhonovMatrix_posDef x φ J K δ X
  have hdot_le :=
    (Matrix.IsSymm.le_iff_dotProduct_mulVec hMS_pd.inv.isHermitian.isSymm
      hS_pd.inv.isHermitian.isSymm).mp hinv_le (zeroIndexVec J K hK)
  linarith [dotProduct_zeroIndexVec_tikhonov_inv J K hK]

/-- Integrability of the $(0, 0)$ inverse regularized design entry
$\mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1} \mathbf{e}_0$ on any finite measure space
with measurable covariates. -/
theorem integrable_designInv_zero [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (x : H) (φ : HilbertBasis ℕ ℝ H) {J K n : ℕ} (hK : 1 ≤ K) (δ : ℝ)
    (X : Fin n → Ω → H) (hX : ∀ j : Fin n, Measurable (X j)) :
    Integrable (fun ω ↦ dotProduct (zeroIndexVec J K hK)
      ((designMatrix x φ J K δ (fun i ↦ X i ω) + tikhonovMatrix J K)⁻¹ *ᵥ
        zeroIndexVec J K hK)) P := by
  set e0 := zeroIndexVec J K hK
  let q0 : Ω → ℝ := fun ω ↦ dotProduct e0
    ((designMatrix x φ J K δ (fun i ↦ X i ω) + tikhonovMatrix J K)⁻¹ *ᵥ e0)
  have hq0_meas : Measurable q0 := by
    refine Finset.measurable_sum _ fun k _ ↦ measurable_const.mul ?_
    refine Finset.measurable_sum _ fun k' _ ↦
      (measurable_designInv_entry x φ J K δ X hX k k').mul measurable_const
  have hq0_nonneg : ∀ ω, 0 ≤ q0 ω := fun ω ↦ by
    have h0 := (designMatrix_add_tikhonovMatrix_posDef x φ J K δ
      (fun i ↦ X i ω)).inv.posSemidef.dotProduct_mulVec_nonneg e0
    simpa [q0] using h0
  refine Integrable.of_bound hq0_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (hq0_nonneg ω)]
  exact dotProduct_zeroIndexVec_designInv_le_one x φ J K hK δ (fun i ↦ X i ω)

/-- Lemma 3.2: expected inverse regularized design entry bound
$\mathbb{E}[\mathbf{e}_0^\dagger (\mathcal{M} + \mathcal{S})^{-1} \mathbf{e}_0] \le
\frac{2 - \delta^2}{1 - \delta^2} n^{-1} u_0$ for $\delta \in (0, 1)$. -/
theorem expected_inv_design_add_tikhonov_le [MeasurableSpace H] [OpensMeasurableSpace H]
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (x : H) (φ : HilbertBasis ℕ ℝ H) (J K : ℕ) (hK : 1 ≤ K) {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (X : Fin n → Ω → H) (X₁ : Ω → H)
    (hX : ∀ j : Fin n, Measurable (X j))
    (hident : ∀ j : Fin n, IdentDistrib (X j) X₁ P P)
    (hindep : Pairwise fun j j' : Fin n ↦ IndepFun (X j) (X j') P)
    (hM : (popDesignMatrix P x φ J K δ X₁).PosDef) :
    (∫ ω, dotProduct (zeroIndexVec J K hK)
      ((designMatrix x φ J K δ (fun j ↦ X j ω) + tikhonovMatrix J K)⁻¹ *ᵥ
        zeroIndexVec J K hK) ∂P) ≤
      ((2 - δ ^ 2) / (1 - δ ^ 2)) * (n : ℝ)⁻¹ * invDesignZeroEntry P x φ J K hK δ X₁ := by
  classical
  have hint := integrable_localBall_monomialVal_mul_of_identDistrib P x φ J K hn δ hident
  have hint_res : Integrable (fun ω ↦ dotProduct (zeroIndexVec J K hK)
      ((designMatrix x φ J K δ (fun j ↦ X j ω) + tikhonovMatrix J K)⁻¹ *ᵥ
        zeroIndexVec J K hK)) P :=
    integrable_designInv_zero P x φ hK δ X hX
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1δ_pos : 0 < 1 - δ ^ 2 := by nlinarith
  set S := tikhonovMatrix J K
  set Mn := popDesignMatrix P x φ J K δ X₁
  set MnS := (n : ℝ) • Mn + S
  set e0 := zeroIndexVec J K hK
  have hS_pd : S.PosDef := tikhonovMatrix_posDef J K
  have hMn_psd : Mn.PosSemidef := popDesignMatrix_posSemidef P x φ J K δ X₁ hint
  have hMnS_pd : MnS.PosDef := by
    have h1 : (S + (n : ℝ) • Mn).PosDef := hS_pd.add_posSemidef (hMn_psd.smul hn_pos.le)
    simpa [MnS, add_comm] using h1
  have hMnS_unit : IsUnit MnS := hMnS_pd.isUnit
  have hMnS_inv_symm : MnS⁻¹.IsSymm := hMnS_pd.inv.isHermitian.isSymm
  set v : multiIndexSet J K → ℝ := MnS⁻¹ *ᵥ e0
  have hv_symm : ∀ C : Matrix (multiIndexSet J K) (multiIndexSet J K) ℝ,
      dotProduct e0 ((MnS⁻¹ * C * MnS⁻¹) *ᵥ e0) = dotProduct v (C *ᵥ v) := by
    intro C
    have he0_v : MnS⁻¹ᵀ *ᵥ e0 = v := by rw [hMnS_inv_symm.eq]
    calc
      dotProduct e0 ((MnS⁻¹ * C * MnS⁻¹) *ᵥ e0)
        = dotProduct e0 (MnS⁻¹ *ᵥ (C *ᵥ v)) := by simp [v, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = dotProduct (MnS⁻¹ᵀ *ᵥ e0) (C *ᵥ v) := by
          rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
      _ = dotProduct v (C *ᵥ v) := by rw [he0_v]
  let M : Ω → Matrix (multiIndexSet J K) (multiIndexSet J K) ℝ :=
    fun ω ↦ designMatrix x φ J K δ (fun j ↦ X j ω)
  let Δ : Ω → Matrix (multiIndexSet J K) (multiIndexSet J K) ℝ := fun ω ↦ M ω - (n : ℝ) • Mn
  let Δj : Fin n → Ω → Matrix (multiIndexSet J K) (multiIndexSet J K) ℝ := fun j ω k k' ↦
    (localBall x δ).indicator
      (fun _ ↦ monomialVal x φ J (X j ω) k.1 * monomialVal x φ J (X j ω) k'.1) (X j ω) -
      Mn k k'
  have hΔ_sum : ∀ ω, Δ ω = ∑ j : Fin n, Δj j ω := by
    intro ω; ext k k'
    simp only [Δ, M, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [designMatrix_def]
    dsimp only [Δj]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hmeas_entry : ∀ (Z : Ω → H) (hZ : Measurable Z) (k k' : multiIndexSet J K),
      Measurable fun ω ↦ (localBall x δ).indicator
        (fun _ ↦ monomialVal x φ J (Z ω) k.1 * monomialVal x φ J (Z ω) k'.1) (Z ω) := by
    intro Z hZ k k'
    exact (((measurable_monomialVal x φ J k.1).mul
      (measurable_monomialVal x φ J k'.1)).indicator (measurableSet_localBall x δ)).comp hZ
  have hint_j : ∀ (j : Fin n) (k k' : multiIndexSet J K),
      Integrable (fun ω ↦ (localBall x δ).indicator
        (fun _ ↦ monomialVal x φ J (X j ω) k.1 * monomialVal x φ J (X j ω) k'.1) (X j ω)) P := by
    intro j k k'
    let f : H → ℝ := fun y ↦ (localBall x δ).indicator
      (fun _ ↦ monomialVal x φ J y k.1 * monomialVal x φ J y k'.1) y
    have hf : Measurable f :=
      ((measurable_monomialVal x φ J k.1).mul (measurable_monomialVal x φ J k'.1)).indicator
        (measurableSet_localBall x δ)
    exact ((hident j).comp hf).integrable_iff.mpr (hint k k')
  have hΔj_int : ∀ (j : Fin n) (k k' : multiIndexSet J K), Integrable (fun ω ↦ Δj j ω k k') P :=
    fun j k k' ↦ (hint_j j k k').sub (integrable_const _)
  have hΔj_mean0 : ∀ (j : Fin n) (k k' : multiIndexSet J K), ∫ ω, Δj j ω k k' ∂P = 0 := by
    intro j k k'
    dsimp [Δj]
    rw [integral_sub (hint_j j k k') (integrable_const _), integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, one_smul]
    let f : H → ℝ := fun y ↦ (localBall x δ).indicator
      (fun _ ↦ monomialVal x φ J y k.1 * monomialVal x φ J y k'.1) y
    have hf : Measurable f :=
      ((measurable_monomialVal x φ J k.1).mul (measurable_monomialVal x φ J k'.1)).indicator
        (measurableSet_localBall x δ)
    have hcomp : (∫ ω, f (X j ω) ∂P) = ∫ ω, f (X₁ ω) ∂P := ((hident j).comp hf).integral_eq
    change (∫ ω, f (X j ω) ∂P) - Mn k k' = 0
    rw [hcomp]
    dsimp [Mn]
    rw [popDesignMatrix_apply]
    exact sub_self _
  have hpt : ∀ ω, dotProduct e0 ((M ω + S)⁻¹ *ᵥ e0) ≤
      dotProduct (Δ ω *ᵥ v) (S⁻¹ *ᵥ (Δ ω *ᵥ v)) - dotProduct v (Δ ω *ᵥ v) +
        dotProduct e0 (MnS⁻¹ *ᵥ e0) := by
    intro ω
    have hMS_unit : IsUnit (M ω + S) := isUnit_designMatrix_add_tikhonovMatrix x φ J K δ _
    have hsub : M ω + S - MnS = Δ ω := by simp [MnS, Δ, add_sub_add_right_eq_sub]
    have hres := resolvent_sub_resolvent_eq hMS_unit hMnS_unit
    rw [hsub] at hres
    have hdot_sub : dotProduct e0 ((M ω + S)⁻¹ *ᵥ e0) - dotProduct e0 (MnS⁻¹ *ᵥ e0) =
        dotProduct (Δ ω *ᵥ v) ((M ω + S)⁻¹ *ᵥ (Δ ω *ᵥ v)) - dotProduct v (Δ ω *ᵥ v) := by
      have h1 : dotProduct e0 (((M ω + S)⁻¹ - MnS⁻¹) *ᵥ e0) =
          dotProduct e0 ((M ω + S)⁻¹ *ᵥ e0) - dotProduct e0 (MnS⁻¹ *ᵥ e0) := by
        simp [Matrix.sub_mulVec, dotProduct_sub]
      rw [← h1, hres, Matrix.sub_mulVec, dotProduct_sub]
      have hterm1 :
          dotProduct e0 ((MnS⁻¹ * Δ ω * (M ω + S)⁻¹ * Δ ω * MnS⁻¹) *ᵥ e0) =
            dotProduct (Δ ω *ᵥ v) ((M ω + S)⁻¹ *ᵥ (Δ ω *ᵥ v)) := by
        have hassoc : MnS⁻¹ * Δ ω * (M ω + S)⁻¹ * Δ ω * MnS⁻¹ =
            MnS⁻¹ * (Δ ω * (M ω + S)⁻¹ * Δ ω) * MnS⁻¹ := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, hv_symm]
        have hmul : (Δ ω * (M ω + S)⁻¹ * Δ ω) *ᵥ v = Δ ω *ᵥ ((M ω + S)⁻¹ *ᵥ (Δ ω *ᵥ v)) := by
          simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hmul]
        have hΔ_symm : (Δ ω).IsSymm := by
          ext k k'
          simp only [Matrix.transpose_apply, Δ, M, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul]
          rw [designMatrix_def]
          dsimp only [Mn]
          have h1' : (∑ j : Fin n, (localBall x δ).indicator
              (fun _ ↦ monomialVal x φ J (X j ω) k'.1 * monomialVal x φ J (X j ω) k.1) (X j ω)) =
              ∑ j : Fin n, (localBall x δ).indicator
                (fun _ ↦ monomialVal x φ J (X j ω) k.1 * monomialVal x φ J (X j ω) k'.1) (X j ω) :=
            Finset.sum_congr rfl fun j _ ↦ by
              by_cases hj : X j ω ∈ localBall x δ <;> simp [hj, mul_comm]
          have h2 := popDesignMatrix_isSymm P x φ J K δ X₁
          have h2' := congr_fun (congr_fun h2 k) k'
          simp only [Matrix.transpose_apply, popDesignMatrix_apply] at h2'
          simp [h1', h2']
        calc
          dotProduct v (Δ ω *ᵥ ((M ω + S)⁻¹ *ᵥ (Δ ω *ᵥ v)))
            = dotProduct ((Δ ω)ᵀ *ᵥ v) ((M ω + S)⁻¹ *ᵥ (Δ ω *ᵥ v)) := by
                rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
          _ = dotProduct (Δ ω *ᵥ v) ((M ω + S)⁻¹ *ᵥ (Δ ω *ᵥ v)) := by
                rw [hΔ_symm.eq]
      rw [hterm1, hv_symm]
    have hle_S : dotProduct (Δ ω *ᵥ v) ((M ω + S)⁻¹ *ᵥ (Δ ω *ᵥ v)) ≤
        dotProduct (Δ ω *ᵥ v) (S⁻¹ *ᵥ (Δ ω *ᵥ v)) := by
      have hMS_pd := designMatrix_add_tikhonovMatrix_posDef x φ J K δ (fun j ↦ X j ω)
      exact (Matrix.IsSymm.le_iff_dotProduct_mulVec hMS_pd.inv.isHermitian.isSymm
        hS_pd.inv.isHermitian.isSymm).mp (designMatrix_add_tikhonovMatrix_inv_le x φ J K δ _)
        (Δ ω *ᵥ v)
    linarith
  have hint_lin : Integrable (fun ω ↦ dotProduct v (Δ ω *ᵥ v)) P := by
    simp_rw [hΔ_sum]
    have heq : (fun ω ↦ dotProduct v ((∑ j : Fin n, Δj j ω) *ᵥ v)) =
        fun ω ↦ ∑ j : Fin n, ∑ k : multiIndexSet J K, ∑ k' : multiIndexSet J K,
          v k * (Δj j ω k k' * v k') := by
      ext ω
      simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
    rw [heq]
    exact MeasureTheory.integrable_finsetSum _ fun j _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦
        MeasureTheory.integrable_finsetSum _ fun k' _ ↦
          ((hΔj_int j k k').mul_const _).const_mul _
  have hexp_lin : (∫ ω, dotProduct v (Δ ω *ᵥ v) ∂P) = 0 := by
    simp_rw [hΔ_sum]
    have heq : (fun ω ↦ dotProduct v ((∑ j : Fin n, Δj j ω) *ᵥ v)) =
        fun ω ↦ ∑ j : Fin n, ∑ k : multiIndexSet J K, ∑ k' : multiIndexSet J K,
          v k * (Δj j ω k k' * v k') := by
      ext ω
      simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
      refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
      rw [Finset.sum_comm]
    rw [heq, MeasureTheory.integral_finsetSum _ fun j _ ↦
      MeasureTheory.integrable_finsetSum _ fun k _ ↦
        MeasureTheory.integrable_finsetSum _ fun k' _ ↦ ((hΔj_int j k k').mul_const _).const_mul _]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun k _ ↦
      MeasureTheory.integrable_finsetSum _ fun k' _ ↦ ((hΔj_int j k k').mul_const _).const_mul _]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun k' _ ↦ ((hΔj_int j k k').mul_const _).const_mul _]
    refine Finset.sum_eq_zero fun k' _ ↦ ?_
    rw [integral_const_mul, integral_mul_const, hΔj_mean0, zero_mul, mul_zero]
  let wj : Fin n → Ω → multiIndexSet J K → ℝ := fun j ω k ↦ (Δj j ω *ᵥ v) k
  have hwj_meas : ∀ j k, Measurable (fun ω ↦ wj j ω k) := fun j k ↦
    Finset.measurable_sum _ fun k' _ ↦
      ((hmeas_entry (X j) (hX j) k k').sub measurable_const).mul measurable_const
  have hwj_int : ∀ j k, Integrable (fun ω ↦ wj j ω k) P := fun j k ↦
    MeasureTheory.integrable_finsetSum _ fun k' _ ↦ (hΔj_int j k k').mul_const _
  have hwj_mean0 : ∀ j k, ∫ ω, wj j ω k ∂P = 0 := fun j k ↦ by
    dsimp [wj, Matrix.mulVec, dotProduct]
    rw [MeasureTheory.integral_finsetSum _ fun k' _ ↦ (hΔj_int j k k').mul_const _]
    exact Finset.sum_eq_zero fun k' _ ↦ by rw [integral_mul_const, hΔj_mean0, zero_mul]
  have hwj_sq_int : ∀ j k, Integrable (fun ω ↦ (wj j ω k) ^ 2) P := by
    intro j k
    refine Integrable.of_bound ((hwj_meas j k).pow_const 2).aestronglyMeasurable
      ((∑ k' : multiIndexSet J K, (1 + |Mn k k'|) * |v k'|) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    have habs : |wj j ω k| ≤ ∑ k' : multiIndexSet J K, (1 + |Mn k k'|) * |v k'| := by
      dsimp [wj, Matrix.mulVec, dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k' _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      dsimp [Δj]
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      by_cases hω : X j ω ∈ localBall x δ
      · rw [indicator_of_mem hω, abs_mul]
        have hmon : ∀ l : multiIndexSet J K, |monomialVal x φ J (X j ω) l.1| ≤ 1 := by
          intro l
          rw [monomialVal_def, Finset.abs_prod]
          induction (Finset.univ : Finset (Fin J)) using Finset.induction_on with
          | empty => simp
          | insert i s hi ih =>
            rw [Finset.prod_insert hi, abs_pow]
            have hp1 : |⟪X j ω - x, φ i.val⟫_ℝ| ^ l.1 i ≤ 1 := by
              refine pow_le_one₀ (abs_nonneg _) ?_
              have h1 : |⟪X j ω - x, φ i.val⟫_ℝ| ≤ ‖X j ω - x‖ := by
                simpa [φ.orthonormal.1 i.val] using
                  abs_real_inner_le_norm (X j ω - x) (φ i.val)
              rw [mem_localBall_iff] at hω
              linarith
            have h0s : 0 ≤ ∏ r ∈ s, |⟪X j ω - x, φ r.val⟫_ℝ ^ l.1 r| :=
              Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
            nlinarith [abs_nonneg (⟪X j ω - x, φ i.val⟫_ℝ ^ l.1 i)]
        calc
          |monomialVal x φ J (X j ω) k.1| * |monomialVal x φ J (X j ω) k'.1|
            ≤ 1 * 1 := mul_le_mul (hmon k) (hmon k') (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      · simp [hω]
    have hnonneg : 0 ≤ ∑ k' : multiIndexSet J K, (1 + |Mn k k'|) * |v k'| :=
      Finset.sum_nonneg fun k' _ ↦ mul_nonneg (by positivity) (abs_nonneg _)
    nlinarith [abs_nonneg (wj j ω k), sq_abs (wj j ω k)]
  have hSinv_diag : ∀ u : multiIndexSet J K → ℝ,
      dotProduct u (S⁻¹ *ᵥ u) =
        ∑ k : multiIndexSet J K, (Nat.multinomial Finset.univ k.1 : ℝ) * (u k) ^ 2 := by
    intro u
    simp only [S, tikhonovMatrix_inv_eq, dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hint_quad : Integrable (fun ω ↦ dotProduct (Δ ω *ᵥ v) (S⁻¹ *ᵥ (Δ ω *ᵥ v))) P := by
    have heq : (fun ω ↦ dotProduct (Δ ω *ᵥ v) (S⁻¹ *ᵥ (Δ ω *ᵥ v))) =
        fun ω ↦ ∑ k : multiIndexSet J K, (Nat.multinomial Finset.univ k.1 : ℝ) *
          (∑ j : Fin n, wj j ω k) ^ 2 := by
      ext ω
      rw [hSinv_diag]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2
      simp [wj, hΔ_sum, Matrix.sum_mulVec]
    rw [heq]
    refine MeasureTheory.integrable_finsetSum _ fun k _ ↦ Integrable.const_mul ?_ _
    have hsq_sum : (fun ω ↦ (∑ j : Fin n, wj j ω k) ^ 2) =
        fun ω ↦ ∑ j : Fin n, ∑ j' : Fin n, wj j ω k * wj j' ω k := by
      ext ω; simp only [sq, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hsq_sum]
    refine MeasureTheory.integrable_finsetSum _ fun j _ ↦
      MeasureTheory.integrable_finsetSum _ fun j' _ ↦ ?_
    by_cases hjj' : j = j'
    · subst hjj'; simpa [sq] using hwj_sq_int j k
    · have hind : IndepFun (fun ω ↦ wj j ω k) (fun ω ↦ wj j' ω k) P := by
        let g : H → ℝ := fun y ↦ ∑ k' : multiIndexSet J K,
          ((localBall x δ).indicator
            (fun _ ↦ monomialVal x φ J y k.1 * monomialVal x φ J y k'.1) y - Mn k k') * v k'
        have hg : Measurable g := Finset.measurable_sum _ fun k' _ ↦
          ((((measurable_monomialVal x φ J k.1).mul
            (measurable_monomialVal x φ J k'.1)).indicator
              (measurableSet_localBall x δ)).sub measurable_const).mul measurable_const
        exact (hindep hjj').comp hg hg
      exact hind.integrable_mul (hwj_int j k) (hwj_int j' k)
  have hexp_quad_eq : (∫ ω, dotProduct (Δ ω *ᵥ v) (S⁻¹ *ᵥ (Δ ω *ᵥ v)) ∂P) =
      ∑ j : Fin n, ∫ ω, dotProduct (Δj j ω *ᵥ v) (S⁻¹ *ᵥ (Δj j ω *ᵥ v)) ∂P := by
    have heq : (fun ω ↦ dotProduct (Δ ω *ᵥ v) (S⁻¹ *ᵥ (Δ ω *ᵥ v))) =
        fun ω ↦ ∑ k : multiIndexSet J K, ∑ j : Fin n, ∑ j' : Fin n,
          (Nat.multinomial Finset.univ k.1 : ℝ) * (wj j ω k * wj j' ω k) := by
      ext ω; rw [hSinv_diag]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : (Δ ω *ᵥ v) k = ∑ j : Fin n, wj j ω k := by simp [wj, hΔ_sum, Matrix.sum_mulVec]
      rw [h1, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.mul_sum]
    rw [heq, MeasureTheory.integral_finsetSum _ fun k _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦
        MeasureTheory.integrable_finsetSum _ fun j' _ ↦ ?_]
    · have hpull_j : ∀ k : multiIndexSet J K,
          (∫ ω, ∑ j : Fin n, ∑ j' : Fin n,
            (Nat.multinomial Finset.univ k.1 : ℝ) * (wj j ω k * wj j' ω k) ∂P) =
          ∑ j : Fin n, ∑ j' : Fin n,
            ∫ ω, (Nat.multinomial Finset.univ k.1 : ℝ) * (wj j ω k * wj j' ω k) ∂P := by
        intro k
        rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
          MeasureTheory.integrable_finsetSum _ fun j' _ ↦ ?_]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [MeasureTheory.integral_finsetSum _ fun j' _ ↦ ?_]
          by_cases hjj' : j = j'
          · subst hjj'; simpa [sq] using (hwj_sq_int j k).const_mul _
          · have hind : IndepFun (fun ω ↦ wj j ω k) (fun ω ↦ wj j' ω k) P := by
              let g : H → ℝ := fun y ↦ ∑ k' : multiIndexSet J K,
                ((localBall x δ).indicator
                  (fun _ ↦ monomialVal x φ J y k.1 * monomialVal x φ J y k'.1) y - Mn k k') * v k'
              have hg : Measurable g := Finset.measurable_sum _ fun k' _ ↦
                ((((measurable_monomialVal x φ J k.1).mul
                  (measurable_monomialVal x φ J k'.1)).indicator
                    (measurableSet_localBall x δ)).sub measurable_const).mul measurable_const
              exact (hindep hjj').comp hg hg
            exact (hind.integrable_mul (hwj_int j k) (hwj_int j' k)).const_mul _
        · by_cases hjj' : j = j'
          · subst hjj'; simpa [sq] using (hwj_sq_int j k).const_mul _
          · have hind : IndepFun (fun ω ↦ wj j ω k) (fun ω ↦ wj j' ω k) P := by
              let g : H → ℝ := fun y ↦ ∑ k' : multiIndexSet J K,
                ((localBall x δ).indicator
                  (fun _ ↦ monomialVal x φ J y k.1 * monomialVal x φ J y k'.1) y - Mn k k') * v k'
              have hg : Measurable g := Finset.measurable_sum _ fun k' _ ↦
                ((((measurable_monomialVal x φ J k.1).mul
                  (measurable_monomialVal x φ J k'.1)).indicator
                    (measurableSet_localBall x δ)).sub measurable_const).mul measurable_const
              exact (hindep hjj').comp hg hg
            exact (hind.integrable_mul (hwj_int j k) (hwj_int j' k)).const_mul _
      simp_rw [hpull_j]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hterm : (∑ k : multiIndexSet J K, ∑ j' : Fin n,
          ∫ ω, (Nat.multinomial Finset.univ k.1 : ℝ) * (wj j ω k * wj j' ω k) ∂P) =
          ∑ k : multiIndexSet J K,
            ∫ ω, (Nat.multinomial Finset.univ k.1 : ℝ) * (wj j ω k) ^ 2 ∂P := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single j]
        · simp [sq]
        · intro j' _ hjne
          have hind : IndepFun (fun ω ↦ wj j ω k) (fun ω ↦ wj j' ω k) P := by
            let g : H → ℝ := fun y ↦ ∑ k' : multiIndexSet J K,
              ((localBall x δ).indicator
                (fun _ ↦ monomialVal x φ J y k.1 * monomialVal x φ J y k'.1) y - Mn k k') * v k'
            have hg : Measurable g := Finset.measurable_sum _ fun k' _ ↦
              ((((measurable_monomialVal x φ J k.1).mul
                (measurable_monomialVal x φ J k'.1)).indicator
                  (measurableSet_localBall x δ)).sub measurable_const).mul measurable_const
            exact (hindep (Ne.symm hjne)).comp hg hg
          have hmul_zero := hind.integral_mul_eq_mul_integral
            (hwj_int j k).aestronglyMeasurable (hwj_int j' k).aestronglyMeasurable
          rw [integral_const_mul]
          change (Nat.multinomial Finset.univ k.1 : ℝ) *
            ∫ a, ((fun ω ↦ wj j ω k) * (fun ω ↦ wj j' ω k)) a ∂P = 0
          rw [hmul_zero, hwj_mean0, zero_mul, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ j) hnot
      rw [hterm, ← MeasureTheory.integral_finsetSum _ fun k _ ↦ (hwj_sq_int j k).const_mul _]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      change ∑ k : multiIndexSet J K, (Nat.multinomial Finset.univ k.1 : ℝ) * (wj j ω k) ^ 2 =
        dotProduct (Δj j ω *ᵥ v) (S⁻¹ *ᵥ (Δj j ω *ᵥ v))
      rw [hSinv_diag]
    · by_cases hjj' : j = j'
      · subst hjj'; simpa [sq] using (hwj_sq_int j k).const_mul _
      · have hind : IndepFun (fun ω ↦ wj j ω k) (fun ω ↦ wj j' ω k) P := by
          let g : H → ℝ := fun y ↦ ∑ k' : multiIndexSet J K,
            ((localBall x δ).indicator
              (fun _ ↦ monomialVal x φ J y k.1 * monomialVal x φ J y k'.1) y - Mn k k') * v k'
          have hg : Measurable g := Finset.measurable_sum _ fun k' _ ↦
            ((((measurable_monomialVal x φ J k.1).mul
              (measurable_monomialVal x φ J k'.1)).indicator
                (measurableSet_localBall x δ)).sub measurable_const).mul measurable_const
          exact (hindep hjj').comp hg hg
        exact (hind.integrable_mul (hwj_int j k) (hwj_int j' k)).const_mul _
  let Ξ₁ : Ω → Matrix (multiIndexSet J K) (multiIndexSet J K) ℝ := fun ω k k' ↦
    (localBall x δ).indicator
      (fun _ ↦ monomialVal x φ J (X₁ ω) k.1 * monomialVal x φ J (X₁ ω) k'.1) (X₁ ω)
  have h_one_term : ∀ j : Fin n,
      (∫ ω, dotProduct (Δj j ω *ᵥ v) (S⁻¹ *ᵥ (Δj j ω *ᵥ v)) ∂P) ≤
        (1 - δ ^ 2)⁻¹ * dotProduct v (Mn *ᵥ v) := by
    intro j
    let Φ_op : H → ℝ := fun y ↦
      ∑ k : multiIndexSet J K, (Nat.multinomial Finset.univ k.1 : ℝ) *
        (∑ k' : multiIndexSet J K,
          ((localBall x δ).indicator
            (fun _ ↦ monomialVal x φ J y k.1 * monomialVal x φ J y k'.1) y - Mn k k') * v k') ^ 2
    have hΦ_meas : Measurable Φ_op := Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul ((Finset.measurable_sum _ fun k' _ ↦
        ((((measurable_monomialVal x φ J k.1).mul
          (measurable_monomialVal x φ J k'.1)).indicator
            (measurableSet_localBall x δ)).sub measurable_const).mul measurable_const).pow_const 2)
    have hident_j : (∫ ω, dotProduct (Δj j ω *ᵥ v) (S⁻¹ *ᵥ (Δj j ω *ᵥ v)) ∂P) =
        ∫ ω, Φ_op (X₁ ω) ∂P := by
      have hcongr : (fun ω ↦ dotProduct (Δj j ω *ᵥ v) (S⁻¹ *ᵥ (Δj j ω *ᵥ v))) =
          fun ω ↦ Φ_op (X j ω) := by
        ext ω; rw [hSinv_diag]; rfl
      rw [hcongr]
      exact ((hident j).comp hΦ_meas).integral_eq
    rw [hident_j]
    have hΦ_le : ∀ ω, Φ_op (X₁ ω) ≤
        (1 - δ ^ 2)⁻¹ * (localBall x δ).indicator
          (fun _ ↦ localPolyEval x φ J K v (X₁ ω) ^ 2) (X₁ ω) +
        (dotProduct (Mn *ᵥ v) (S⁻¹ *ᵥ (Mn *ᵥ v)) -
          2 * dotProduct ((Ξ₁ ω) *ᵥ v) (S⁻¹ *ᵥ (Mn *ᵥ v))) := by
      intro ω
      have hexp : Φ_op (X₁ ω) =
          dotProduct ((Ξ₁ ω) *ᵥ v) (S⁻¹ *ᵥ ((Ξ₁ ω) *ᵥ v)) +
            (dotProduct (Mn *ᵥ v) (S⁻¹ *ᵥ (Mn *ᵥ v)) -
              2 * dotProduct ((Ξ₁ ω) *ᵥ v) (S⁻¹ *ᵥ (Mn *ᵥ v))) := by
        have hdiff : ((Ξ₁ ω - Mn) *ᵥ v) = (Ξ₁ ω) *ᵥ v - Mn *ᵥ v := Matrix.sub_mulVec _ _ _
        have hΦ_eq : Φ_op (X₁ ω) =
            dotProduct (((Ξ₁ ω - Mn) *ᵥ v)) (S⁻¹ *ᵥ ((Ξ₁ ω - Mn) *ᵥ v)) := by
          rw [hSinv_diag]; rfl
        rw [hΦ_eq, hdiff, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
        have hsym : dotProduct (Mn *ᵥ v) (S⁻¹ *ᵥ ((Ξ₁ ω) *ᵥ v)) =
            dotProduct ((Ξ₁ ω) *ᵥ v) (S⁻¹ *ᵥ (Mn *ᵥ v)) := by
          simp only [S, tikhonovMatrix_inv_eq, dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        linarith
      rw [hexp]
      gcongr
      by_cases hω : X₁ ω ∈ localBall x δ
      · simp only [hω, indicator_of_mem, hSinv_diag]
        have hvec : ∀ k : multiIndexSet J K,
            ((Ξ₁ ω) *ᵥ v) k = monomialVal x φ J (X₁ ω) k.1 * localPolyEval x φ J K v (X₁ ω) := by
          intro k
          simp only [Ξ₁, hω, indicator_of_mem, Matrix.mulVec, dotProduct, localPolyEval_def,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [hvec]
        have hfac : (∑ k : multiIndexSet J K, (Nat.multinomial Finset.univ k.1 : ℝ) *
            (monomialVal x φ J (X₁ ω) k.1 * localPolyEval x φ J K v (X₁ ω)) ^ 2) =
            (∑ k : multiIndexSet J K, (monomialVal x φ J (X₁ ω) k.1) ^ 2 *
              (Nat.multinomial Finset.univ k.1 : ℝ)) * localPolyEval x φ J K v (X₁ ω) ^ 2 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hfac]
        have hsum_le := sum_monomialVal_sq_mul_multinomial_le x φ J K hδ1 hω
        exact mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _)
      · have h0 : Ξ₁ ω = 0 := by ext k k'; simp [Ξ₁, hω]
        simp [hω, h0]
    have hint_Ξv : ∀ k, Integrable (fun ω ↦ ((Ξ₁ ω) *ᵥ v) k) P := fun k ↦
      MeasureTheory.integrable_finsetSum _ fun k' _ ↦ (hint k k').mul_const _
    have hexp_Ξv : ∀ k, (∫ ω, ((Ξ₁ ω) *ᵥ v) k ∂P) = (Mn *ᵥ v) k := fun k ↦ by
      simp only [Matrix.mulVec, dotProduct]
      rw [MeasureTheory.integral_finsetSum _ fun k' _ ↦ (hint k k').mul_const _]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      dsimp [Mn]
      rw [integral_mul_const, popDesignMatrix_apply]
    have hint_quad_v : Integrable (fun ω ↦ (localBall x δ).indicator
        (fun _ ↦ localPolyEval x φ J K v (X₁ ω) ^ 2) (X₁ ω)) P := by
      have hcongr : (fun ω ↦ (localBall x δ).indicator
          (fun _ ↦ localPolyEval x φ J K v (X₁ ω) ^ 2) (X₁ ω)) =
          fun ω ↦ ∑ k : multiIndexSet J K, ∑ k' : multiIndexSet J K,
            v k * (v k' * (localBall x δ).indicator
              (fun _ ↦ monomialVal x φ J (X₁ ω) k.1 * monomialVal x φ J (X₁ ω) k'.1) (X₁ ω)) := by
        ext ω
        by_cases hω : X₁ ω ∈ localBall x δ
        · simp only [hω, indicator_of_mem, localPolyEval_def, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring
        · simp [hω]
      rw [hcongr]
      exact MeasureTheory.integrable_finsetSum _ fun k _ ↦
        MeasureTheory.integrable_finsetSum _ fun k' _ ↦ ((hint k k').const_mul _).const_mul _
    have hint_lin_Ξ : Integrable (fun ω ↦ dotProduct ((Ξ₁ ω) *ᵥ v) (S⁻¹ *ᵥ (Mn *ᵥ v))) P :=
      MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hint_Ξv k).mul_const _
    have hint_rhs : Integrable (fun ω ↦
        (1 - δ ^ 2)⁻¹ * (localBall x δ).indicator
          (fun _ ↦ localPolyEval x φ J K v (X₁ ω) ^ 2) (X₁ ω) +
        (dotProduct (Mn *ᵥ v) (S⁻¹ *ᵥ (Mn *ᵥ v)) -
          2 * dotProduct ((Ξ₁ ω) *ᵥ v) (S⁻¹ *ᵥ (Mn *ᵥ v)))) P :=
      (hint_quad_v.const_mul _).add ((integrable_const _).sub (hint_lin_Ξ.const_mul 2))
    have hint_lhs : Integrable (fun ω ↦ Φ_op (X₁ ω)) P := by
      have hcongr : (fun ω ↦ dotProduct (Δj j ω *ᵥ v) (S⁻¹ *ᵥ (Δj j ω *ᵥ v))) =
          fun ω ↦ Φ_op (X j ω) := by
        ext ω; rw [hSinv_diag]; rfl
      have hint_j_quad : Integrable (fun ω ↦ Φ_op (X j ω)) P := by
        rw [← hcongr]
        have heq : (fun ω ↦ dotProduct (Δj j ω *ᵥ v) (S⁻¹ *ᵥ (Δj j ω *ᵥ v))) =
            fun ω ↦ ∑ k : multiIndexSet J K,
              (Nat.multinomial Finset.univ k.1 : ℝ) * (wj j ω k) ^ 2 := by
          ext ω; rw [hSinv_diag]
        rw [heq]
        exact MeasureTheory.integrable_finsetSum _ fun k _ ↦ (hwj_sq_int j k).const_mul _
      exact ((hident j).comp hΦ_meas).integrable_iff.mp hint_j_quad
    have hmono := integral_mono hint_lhs hint_rhs hΦ_le
    rw [integral_add (f := fun ω ↦ (1 - δ ^ 2)⁻¹ * (localBall x δ).indicator
        (fun _ ↦ localPolyEval x φ J K v (X₁ ω) ^ 2) (X₁ ω))
      (g := fun ω ↦ dotProduct (Mn *ᵥ v) (S⁻¹ *ᵥ (Mn *ᵥ v)) -
        2 * dotProduct ((Ξ₁ ω) *ᵥ v) (S⁻¹ *ᵥ (Mn *ᵥ v)))
      (hint_quad_v.const_mul _) ((integrable_const _).sub (hint_lin_Ξ.const_mul 2)),
      integral_const_mul] at hmono
    simp_rw [sq] at hmono
    rw [← dotProduct_popDesignMatrix_mulVec P x φ J K δ X₁ hint v v,
      integral_sub (f := fun _ : Ω ↦ dotProduct (Mn *ᵥ v) (S⁻¹ *ᵥ (Mn *ᵥ v)))
        (g := fun ω ↦ 2 * dotProduct ((Ξ₁ ω) *ᵥ v) (S⁻¹ *ᵥ (Mn *ᵥ v)))
        (integrable_const _) (hint_lin_Ξ.const_mul 2),
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      integral_const_mul] at hmono
    have hexp_dot : (∫ ω, dotProduct ((Ξ₁ ω) *ᵥ v) (S⁻¹ *ᵥ (Mn *ᵥ v)) ∂P) =
        dotProduct (Mn *ᵥ v) (S⁻¹ *ᵥ (Mn *ᵥ v)) := by
      simp only [dotProduct]
      rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hint_Ξv k).mul_const _]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_mul_const, hexp_Ξv k]
    rw [hexp_dot, ← sq] at hmono
    have hpsd_Sinv : 0 ≤ dotProduct (Mn *ᵥ v) (S⁻¹ *ᵥ (Mn *ᵥ v)) :=
      hS_pd.inv.posSemidef.dotProduct_mulVec_nonneg (Mn *ᵥ v)
    dsimp [Mn] at hmono ⊢
    linarith
  have hint_const_MnS : Integrable (fun _ : Ω ↦ dotProduct e0 (MnS⁻¹ *ᵥ e0)) P := integrable_const _
  have h_int_bound : (∫ ω, dotProduct e0 ((M ω + S)⁻¹ *ᵥ e0) ∂P) ≤
      (1 - δ ^ 2)⁻¹ * ((n : ℝ) * dotProduct v (Mn *ᵥ v)) + dotProduct e0 (MnS⁻¹ *ᵥ e0) := by
    have h1 := integral_mono hint_res ((hint_quad.sub hint_lin).add hint_const_MnS) hpt
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1
    rw [integral_add (f := fun ω ↦ dotProduct (Δ ω *ᵥ v) (S⁻¹ *ᵥ (Δ ω *ᵥ v)) -
          dotProduct v (Δ ω *ᵥ v))
        (g := fun _ : Ω ↦ dotProduct e0 (MnS⁻¹ *ᵥ e0)) (hint_quad.sub hint_lin) hint_const_MnS,
      integral_sub (f := fun ω ↦ dotProduct (Δ ω *ᵥ v) (S⁻¹ *ᵥ (Δ ω *ᵥ v)))
        (g := fun ω ↦ dotProduct v (Δ ω *ᵥ v)) hint_quad hint_lin,
      hexp_lin, sub_zero, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      hexp_quad_eq] at h1
    have hsum_le : (∑ j : Fin n, ∫ ω, dotProduct (Δj j ω *ᵥ v) (S⁻¹ *ᵥ (Δj j ω *ᵥ v)) ∂P) ≤
        (n : ℝ) * ((1 - δ ^ 2)⁻¹ * dotProduct v (Mn *ᵥ v)) := by
      calc
        (∑ j : Fin n, ∫ ω, dotProduct (Δj j ω *ᵥ v) (S⁻¹ *ᵥ (Δj j ω *ᵥ v)) ∂P)
          ≤ ∑ _ : Fin n, (1 - δ ^ 2)⁻¹ * dotProduct v (Mn *ᵥ v) :=
            Finset.sum_le_sum fun j _ ↦ h_one_term j
        _ = (n : ℝ) * ((1 - δ ^ 2)⁻¹ * dotProduct v (Mn *ᵥ v)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hnMn_le_MnS : (n : ℝ) * dotProduct v (Mn *ᵥ v) ≤ dotProduct e0 (MnS⁻¹ *ᵥ e0) := by
    have hle : dotProduct v (((n : ℝ) • Mn) *ᵥ v) ≤ dotProduct v (MnS *ᵥ v) := by
      refine (Matrix.IsSymm.le_iff_dotProduct_mulVec (hMn_psd.smul hn_pos.le).isHermitian.isSymm
        hMnS_pd.isHermitian.isSymm).mp ?_ v
      rw [Matrix.le_iff]
      have hdiff : MnS - (n : ℝ) • Mn = S := by simp [MnS]
      rw [hdiff]
      exact hS_pd.posSemidef
    have hMnSv : MnS *ᵥ v = e0 := by
      simp only [v, Matrix.mulVec_mulVec]
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det MnS).mp hMnS_unit),
        Matrix.one_mulVec]
    have hv_e0 : dotProduct v e0 = dotProduct e0 (MnS⁻¹ *ᵥ e0) := dotProduct_comm v e0
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hMnSv, hv_e0] using hle
  have hMnS_inv_le :
      dotProduct e0 (MnS⁻¹ *ᵥ e0) ≤ (n : ℝ)⁻¹ * invDesignZeroEntry P x φ J K hK δ X₁ := by
    have hnMn_pd : ((n : ℝ) • Mn).PosDef := hM.smul hn_pos
    have hinv_le : MnS⁻¹ ≤ ((n : ℝ) • Mn)⁻¹ := by
      refine hnMn_pd.inv_le_inv ?_
      rw [Matrix.le_iff]
      have hdiff : MnS - (n : ℝ) • Mn = S := by simp [MnS]
      rw [hdiff]
      exact hS_pd.posSemidef
    have hdot_le : dotProduct e0 (MnS⁻¹ *ᵥ e0) ≤ dotProduct e0 (((n : ℝ) • Mn)⁻¹ *ᵥ e0) :=
      (Matrix.IsSymm.le_iff_dotProduct_mulVec hMnS_inv_symm hnMn_pd.inv.isHermitian.isSymm).mp
        hinv_le e0
    have hsmul_inv : ((n : ℝ) • Mn)⁻¹ = (n : ℝ)⁻¹ • Mn⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det Mn).mp hM.isUnit)
    rw [hsmul_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hdot_le
    rw [invDesignZeroEntry_def]
    exact hdot_le
  have h1δ_nonneg : 0 ≤ (1 - δ ^ 2)⁻¹ := inv_nonneg.mpr h1δ_pos.le
  calc
    (∫ ω, dotProduct e0 ((M ω + S)⁻¹ *ᵥ e0) ∂P)
      ≤ (1 - δ ^ 2)⁻¹ * ((n : ℝ) * dotProduct v (Mn *ᵥ v)) + dotProduct e0 (MnS⁻¹ *ᵥ e0) :=
        h_int_bound
    _ ≤ (1 - δ ^ 2)⁻¹ * dotProduct e0 (MnS⁻¹ *ᵥ e0) + dotProduct e0 (MnS⁻¹ *ᵥ e0) := by
      gcongr
    _ ≤ (1 - δ ^ 2)⁻¹ * ((n : ℝ)⁻¹ * invDesignZeroEntry P x φ J K hK δ X₁) +
          (n : ℝ)⁻¹ * invDesignZeroEntry P x φ J K hK δ X₁ := by
      gcongr
    _ = ((2 - δ ^ 2) / (1 - δ ^ 2)) * (n : ℝ)⁻¹ * invDesignZeroEntry P x φ J K hK δ X₁ := by
      field_simp [h1δ_pos.ne']
      ring

end VarianceHelpers

end Papers.arxiv_2504_05819
