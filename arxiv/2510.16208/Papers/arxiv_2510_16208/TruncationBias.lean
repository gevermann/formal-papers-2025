module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunmook Choi, Yahya Sattar, Yassir Jedra,
   Maryam Fazel, Sarah Dean, "Explore-then-Commit for Nonstationary Linear Bandits with Latent
   Dynamics", arXiv:2510.16208 (v1), https://arxiv.org/abs/2510.16208. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16208.GaussianVectorMartingale
public import Papers.arxiv_2510_16208.PersistenceExcitation
public import Papers.arxiv_2510_16208.ProblemFormulation

import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
import Mathlib.Probability.ConditionalExpectation

/-!
# Truncation Bias Concentration via Two-Filtration Matrix Martingales

Formalizes Section 2.2 (`supp:subsec:analysis-truncation-bias`, Claims 1–2) of Choi, Sattar,
Jedra, Fazel, and Dean (`arXiv:2510.16208v1`) under standard Lean axioms
(`truncation_sum_norm_bound`, `truncationBias_bound`), repairing the omitted conditional
centering and `sup` placement in `supplement.tex` lines 214–231
(see `README.md#formalization-notes`).

Main declarations: `hasSubgaussianCovProxy_action_add_noise`,
`hasSubgaussianMGF_unit_of_hasSubgaussianCovProxy`, `truncationMatrix`, `truncationMatrix_def`,
`truncationMatrix_eq_sum_action_noise`, `norm_truncationWeight_le`,
`matrixFrobNorm_truncationMatrix_le`, `truncation_sum_norm_bound`, `truncationBias_bound`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder NNReal Real

namespace Papers.arxiv_2510_16208

/-! ### 1. Claim 1 and Sub-Gaussian / Conditional Sub-Gaussian Helpers -/

private lemma hasSubgaussianMGF_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {c₁ c₂ : ℝ≥0} (hc : c₁ ≤ c₂) (hX : HasSubgaussianMGF X c₁ μ) : HasSubgaussianMGF X c₂ μ :=
  ⟨hX.integrable_exp_mul, fun t ↦ (hX.mgf_le t).trans (Real.exp_le_exp.mpr (by gcongr))⟩

private lemma posSemidef_mul_transpose {n p : ℕ} (B : Matrix (Fin n) (Fin p) ℝ) :
    (B * Bᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose B

private lemma lambdaMax_le_of_le_psd {n : ℕ} [Nonempty (Fin n)] {M N : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) (hMN : M ≤ N) : M.lambdaMax ≤ N.lambdaMax :=
  ((Matrix.isHermitian_iff_isSymm.mp hM.1).lambdaMax_le_iff_le_smul_one _).mpr (hMN.trans
    (((Matrix.isHermitian_iff_isSymm.mp hN.1).lambdaMax_le_iff_le_smul_one _).mp le_rfl))

private lemma measurable_dotProduct_const {m : ℕ} (v : Fin m → ℝ) :
    Measurable (fun x : Fin m → ℝ ↦ dotProduct v x) :=
  Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)

private lemma measurable_mulVec_const {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    (B : Matrix (Fin n) (Fin p) ℝ) {u : Ω → Fin p → ℝ} (hu : Measurable u) :
    Measurable (fun ω ↦ B.mulVec (u ω)) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_dotProduct_const (B i)).comp hu

/-- Claim 1: for independent uniform Rademacher `u` and sub-Gaussian `w` with proxy `SigmaW`,
the combined excitation `B u + w` has sub-Gaussian covariance proxy `B * Bᵀ + SigmaW`. -/
theorem hasSubgaussianCovProxy_action_add_noise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p : ℕ} {B : Matrix (Fin n) (Fin p) ℝ} {SigmaW : Matrix (Fin n) (Fin n) ℝ}
    {u : Ω → Fin p → ℝ} {w : Ω → Fin n → ℝ}
    (hu_meas : Measurable u) (hu_law : HasLaw u (rademacherVecMeasure p) μ)
    (hw_meas : Measurable w) (hw_subg : HasSubgaussianCovProxy w SigmaW μ)
    (h_indep : IndepFun u w μ) :
    HasSubgaussianCovProxy (fun ω ↦ B.mulVec (u ω) + w ω) (B * Bᵀ + SigmaW) μ := by
  have := hu_law.isProbabilityMeasure; have hBBt := posSemidef_mul_transpose B
  have hw := (hasSubgaussianCovProxy_def w SigmaW μ).mp hw_subg
  have hu := (hasSubgaussianCovProxy_def u 1 μ).mp
    (hasSubgaussianCovProxy_of_hasLaw_rademacherVecMeasure hu_law)
  refine (hasSubgaussianCovProxy_def _ _ μ).mpr
    ⟨hBBt.add hw.1, ((measurable_mulVec_const B hu_meas).add hw_meas).aemeasurable, fun v ↦ ?_⟩
  have hadd := (hu.2.2 (Bᵀ.mulVec v)).add_of_indepFun (hw.2.2 v)
    (h_indep.comp (measurable_dotProduct_const _) (measurable_dotProduct_const _))
  have hqu : quadForm (1 : Matrix (Fin p) (Fin p) ℝ) (Bᵀ.mulVec v) = quadForm (B * Bᵀ) v := by
    simp [quadForm_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
  rwa [show (fun ω ↦ dotProduct (Bᵀ.mulVec v) (u ω) + dotProduct v (w ω)) = fun ω ↦ dotProduct v
      (B.mulVec (u ω) + w ω) by
      ext ω; rw [dotProduct_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose],
    show Real.toNNReal (quadForm (1 : Matrix (Fin p) (Fin p) ℝ) (Bᵀ.mulVec v)) + Real.toNNReal
      (quadForm SigmaW v) = Real.toNNReal (quadForm (B * Bᵀ + SigmaW) v) by
      rw [hqu, ← Real.toNNReal_add (by simpa [quadForm_def] using hBBt.dotProduct_mulVec_nonneg v)
        (by simpa [quadForm_def] using hw.1.dotProduct_mulVec_nonneg v),
        quadForm_add_left]] at hadd

private lemma nonempty_of_unit_toLp {n : ℕ} {v : Fin n → ℝ} (hv : ‖WithLp.toLp 2 v‖ = 1) :
    Nonempty (Fin n) := by
  by_contra h; have : IsEmpty (Fin n) := not_nonempty_iff.mp h
  rw [PiLp.norm_eq_of_L2] at hv; simp at hv

/-- Any unit-norm linear projection `vᵀ w` of a sub-Gaussian vector with covariance proxy `SigmaW`
is scalar sub-Gaussian with MGF parameter `SigmaW.lambdaMax`. -/
lemma hasSubgaussianMGF_unit_of_hasSubgaussianCovProxy {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {w : Ω → Fin n → ℝ} {SigmaW : Matrix (Fin n) (Fin n) ℝ}
    (hw : HasSubgaussianCovProxy w SigmaW μ) {v : Fin n → ℝ} (hv : ‖WithLp.toLp 2 v‖ = 1) :
    HasSubgaussianMGF (fun ω ↦ dotProduct v (w ω)) (Real.toNNReal SigmaW.lambdaMax) μ := by
  have : Nonempty (Fin n) := nonempty_of_unit_toLp hv
  have hw' := (hasSubgaussianCovProxy_def w SigmaW μ).mp hw
  have hq := (Matrix.le_iff.mp (((Matrix.isHermitian_iff_isSymm.mp
    hw'.1.1).lambdaMax_le_iff_le_smul_one _).mp le_rfl)).dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, ← quadForm_def] at hq
  rw [show dotProduct v v = ‖WithLp.toLp 2 v‖ ^ 2 by
    rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq], hv, one_pow, mul_one] at hq
  exact hasSubgaussianMGF_mono (Real.toNNReal_mono hq) (hw'.2.2 v)

private abbrev actionProcessSigma {Ω α : Type*} [MeasurableSpace α] {H : ℕ}
    (u : ℕ → Ω → α) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (t : Fin (H + 1)) ↦ u t.1 ω) inferInstance

private lemma actionProcessSigma_le {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    {H : ℕ} {u : ℕ → Ω → α} (hu : ∀ t ≤ H, Measurable (u t)) :
    actionProcessSigma (H := H) u ≤ mΩ :=
  Measurable.comap_le (measurable_pi_iff.mpr fun t ↦ hu t.1 (Nat.le_of_lt_succ t.2))

private lemma measurable_comap_apply {Ω α β : Type*} [MeasurableSpace β] (f : Ω → α → β) (i : α) :
    @Measurable Ω β (MeasurableSpace.comap f inferInstance) inferInstance (fun ω ↦ f ω i) :=
  (@measurable_pi_apply α (fun _ ↦ β) _ i).comp (@Measurable.of_comap_le _ _ _ _ f le_rfl)

private lemma indep_sup_of_indep_sup_right {Ω : Type*} {m₁ m₂ m₃ mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hm₃ : m₃ ≤ mΩ)
    (h123 : Indep m₁ (m₂ ⊔ m₃) μ) (h23 : Indep m₂ m₃ μ) : Indep (m₁ ⊔ m₂) m₃ μ := by
  let P₁ : Set (Set Ω) := {u | ∃ s t, MeasurableSet[m₁] s ∧ MeasurableSet[m₂] t ∧ u = s ∩ t}
  have hp1 : IsPiSystem P₁ := fun _ ⟨s₁, t₁, hs₁, ht₁, h1⟩ _ ⟨s₂, t₂, hs₂, ht₂, h2⟩ _ ↦
    ⟨s₁ ∩ s₂, t₁ ∩ t₂, @MeasurableSet.inter Ω m₁ _ _ hs₁ hs₂,
      @MeasurableSet.inter Ω m₂ _ _ ht₁ ht₂, by
      subst h1 h2; ext ω; simp [and_left_comm, and_assoc]⟩
  have hgen1 : m₁ ⊔ m₂ = MeasurableSpace.generateFrom P₁ := le_antisymm (sup_le
    (fun s hs ↦ MeasurableSpace.measurableSet_generateFrom ⟨s, Set.univ, hs, .univ, by simp⟩)
    (fun t ht ↦ MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, t, .univ, ht, by simp⟩))
    (MeasurableSpace.generateFrom_le fun _ ⟨_, _, hs, ht, h⟩ ↦ h ▸ @MeasurableSet.inter Ω
      (m₁ ⊔ m₂) _ _ (MeasurableSpace.le_def.mp le_sup_left _ hs)
      (MeasurableSpace.le_def.mp le_sup_right _ ht))
  refine IndepSets.indep (sup_le hm₁ hm₂) hm₃ hp1 (fun _ hw₁ _ hw₂ _ ↦
    @MeasurableSet.inter Ω m₃ _ _ hw₁ hw₂) hgen1
    (@MeasurableSpace.generateFrom_measurableSet Ω m₃).symm ?_
  rw [IndepSets_iff]; rintro _ w ⟨s, t, hs, ht, rfl⟩ hw
  have h1 := (Indep_iff _ _ _).mp h123 s (t ∩ w) hs (@MeasurableSet.inter Ω (m₂ ⊔ m₃) _ _
    (MeasurableSpace.le_def.mp le_sup_left _ ht) (MeasurableSpace.le_def.mp le_sup_right _ hw))
  rw [Set.inter_assoc, h1, (Indep_iff _ _ _).mp h23 t w ht hw, ← mul_assoc,
    ← (Indep_iff _ _ _).mp h123 s t hs (MeasurableSpace.le_def.mp le_sup_left _ ht)]

private lemma hasCondSubgaussianMGF_of_indep {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {X : Ω → ℝ} (hX : Measurable[mΩ] X)
    (hind : Indep (MeasurableSpace.comap X inferInstance) m μ) {c : ℝ≥0}
    (hsub : HasSubgaussianMGF X c μ) : ProbabilityTheory.HasCondSubgaussianMGF m hm X c μ := by
  refine ProbabilityTheory.Kernel.HasSubgaussianMGF.of_rat
    (fun t ↦ by rw [condExpKernel_comp_trim hm]; exact hsub.integrable_exp_mul t) fun q ↦ ?_
  let f : Ω → ℝ := fun ω ↦ Real.exp ((q : ℝ) * X ω)
  have hf_m : StronglyMeasurable[MeasurableSpace.comap X inferInstance] f :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
      (@Measurable.of_comap_le _ _ _ _ X le_rfl)).stronglyMeasurable
  have hms : MeasurableSet[m] {ω | μ[f | m] ω ≠ μ[f]} :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton (μ[f])).compl
  have htrim : μ[f | m] =ᵐ[μ.trim hm] fun _ ↦ μ[f] := by
    rw [Filter.EventuallyEq, ae_iff]; change (μ.trim hm) {ω | μ[f | m] ω ≠ μ[f]} = 0
    rw [trim_measurableSet_eq hm hms]
    exact ae_iff.mp (MeasureTheory.condExp_indep_eq hX.comap_le hm hf_m hind)
  filter_upwards [condExp_ae_eq_trim_integral_condExpKernel hm (hsub.integrable_exp_mul q),
    htrim] with ω' hker hcond
  change ∫ ω, f ω ∂(condExpKernel μ m ω') ≤ _; rw [← hker, hcond]; exact hsub.mgf_le q

private lemma hasCondSubgaussianMGF_dotProduct_of_indep {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ) {d : ℕ} {ξ : Ω → Fin d → ℝ} (hξ : Measurable[mΩ] ξ)
    (hind : Indep (MeasurableSpace.comap ξ inferInstance) m μ) (v : Fin d → ℝ) {c : ℝ≥0}
    (hsub : HasSubgaussianMGF (fun ω ↦ dotProduct v (ξ ω)) c μ) :
    ProbabilityTheory.HasCondSubgaussianMGF m hm (fun ω ↦ dotProduct v (ξ ω)) c μ :=
  have hdot : Measurable[MeasurableSpace.comap ξ inferInstance] (fun ω ↦ dotProduct v (ξ ω)) :=
    (measurable_dotProduct_const v).comp (@Measurable.of_comap_le _ _ _ _ ξ le_rfl)
  hasCondSubgaussianMGF_of_indep hm (hdot.mono hξ.comap_le le_rfl)
    (indep_of_indep_of_le_left hind hdot.comap_le) hsub

private abbrev pastSigma {Ω α : Type*} [MeasurableSpace α] (H k : ℕ) (ξ : ℕ → Ω → α) :
    MeasurableSpace Ω :=
  ⨆ r ∈ ({r : Fin (H + 1) | r.1 < k} : Set (Fin (H + 1))),
    MeasurableSpace.comap (ξ r.1) inferInstance

private lemma pastSigma_le {Ω α : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    {H : ℕ} (k : ℕ) {ξ : ℕ → Ω → α} (hξ : ∀ t ≤ H, Measurable (ξ t)) :
    pastSigma H k ξ ≤ mΩ := iSup₂_le fun r _ ↦ (hξ r.1 (Nat.le_of_lt_succ r.2)).comap_le

private lemma le_pastSigma {Ω α : Type*} [MeasurableSpace α] {H k : ℕ} (ξ : ℕ → Ω → α)
    (r : Fin (H + 1)) (hr : r.1 < k) :
    MeasurableSpace.comap (ξ r.1) inferInstance ≤ pastSigma H k ξ :=
  le_iSup₂_of_le (f := fun r (_ : r ∈ ({r : Fin (H + 1) | r.1 < k} : Set (Fin (H + 1)))) ↦
    MeasurableSpace.comap (ξ r.1) inferInstance) r hr le_rfl

private lemma indep_comap_of_indepFun_iIndepFun {Ω α β : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace α] [MeasurableSpace β]
    {H : ℕ} {u : ℕ → Ω → α} {ξ : ℕ → Ω → β}
    (hu_meas : ∀ t ≤ H, Measurable (u t)) (hξ_meas : ∀ t ≤ H, Measurable (ξ t))
    (hξ_indep : iIndepFun (fun t : Fin (H + 1) ↦ ξ t.1) μ)
    (huξ_indep : IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω)
      (fun ω (t : Fin (H + 1)) ↦ ξ t.1 ω) μ) {k₀ j₀ : ℕ} (hj₀ : j₀ ≤ H) (hk₀ : k₀ ≤ j₀) :
    Indep (MeasurableSpace.comap (ξ j₀) inferInstance)
      (actionProcessSigma (H := H) u ⊔ pastSigma H k₀ ξ) μ := by
  let r₀ : Fin (H + 1) := ⟨j₀, Nat.lt_succ_of_le hj₀⟩
  have hpast_le : pastSigma H k₀ ξ ≤ MeasurableSpace.comap (fun ω (t : Fin (H + 1)) ↦ ξ t.1 ω)
      inferInstance := iSup₂_le fun r _ ↦ Measurable.comap_le (measurable_comap_apply _ r)
  have h123 := indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).mp huξ_indep)
    (sup_le hpast_le (Measurable.comap_le (measurable_comap_apply _ r₀)))
  have hdisj : Disjoint {r : Fin (H + 1) | r.1 < k₀} ({r₀} : Set (Fin (H + 1))) :=
    Set.disjoint_left.mpr fun _ hr hr0 ↦
      absurd (Set.mem_singleton_iff.mp hr0 ▸ hr : r₀.1 < k₀) (by dsimp [r₀]; omega)
  have h23 := indep_of_indep_of_le_right (indep_iSup_of_disjoint (fun r : Fin (H + 1) ↦
    (hξ_meas r.1 (Nat.le_of_lt_succ r.2)).comap_le) hξ_indep.iIndep hdisj)
    (le_iSup₂_of_le r₀ (Set.mem_singleton r₀) le_rfl)
  exact (indep_sup_of_indep_sup_right (actionProcessSigma_le hu_meas) (pastSigma_le k₀ hξ_meas)
    (hξ_meas j₀ hj₀).comap_le h123 h23).symm

/-! ### 2. Truncation Weight Matrix, Claim 2, and Exact Decomposition -/

/-- Matrix coefficient `∑_{t = L + i}^H ũ_t ((C A^{t-i})ᵀ u_t)ᵀ ∈ ℝ^{(p^2 L) × n}` weighing the
`i`-th action–noise step `B u_{i-1} + w_{i-1}` in the truncation bias sum. -/
def truncationMatrix {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    (L H : ℕ) (u : ℕ → Fin p → ℝ) (i : ℕ) : Matrix ((Fin L × Fin p) × Fin p) (Fin n) ℝ :=
  ∑ t ∈ Finset.Icc (L + i) H,
    Matrix.vecMulVec (covariateVec L u t) ((C * (A ^ (t - i)))ᵀ.mulVec (u t))

/-- Definitional expansion of `truncationMatrix`. -/
theorem truncationMatrix_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L H : ℕ) (u : ℕ → Fin p → ℝ) (i : ℕ) :
    truncationMatrix A C L H u i = ∑ t ∈ Finset.Icc (L + i) H,
      Matrix.vecMulVec (covariateVec L u t) ((C * (A ^ (t - i)))ᵀ.mulVec (u t)) := by rfl

/-- Exact decomposition of the unnormalized truncation bias sum into `H - L` matrix-weighted
action–noise increments `truncationMatrix A C L H u (k + 1) *ᵥ (B u_k + w_k)`. -/
theorem truncationMatrix_eq_sum_action_noise {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin p) (Fin n) ℝ) (L H : ℕ)
    (u : ℕ → Fin p → ℝ) (w : ℕ → Fin n → ℝ) :
    (∑ t ∈ Finset.Icc (L + 1) H,
        (dotProduct (u t) ((C * (A ^ L)).mulVec (latentState A B 0 u w (t - L)))) •
          covariateVec L u t) =
      ∑ k ∈ Finset.range (H - L),
        (truncationMatrix A C L H u (k + 1)).mulVec (B.mulVec (u k) + w k) := by
  let term (t k : ℕ) := (Matrix.vecMulVec (covariateVec L u t)
    ((C * (A ^ (t - (k + 1))))ᵀ.mulVec (u t))).mulVec (B.mulVec (u k) + w k)
  have hlhs_t : ∀ t ∈ Finset.Icc (L + 1) H, (dotProduct (u t) ((C * (A ^ L)).mulVec
      (latentState A B 0 u w (t - L)))) • covariateVec L u t =
      ∑ k ∈ Finset.range (H - L), if L + (k + 1) ≤ t then term t k else 0 := fun t ht ↦ by
    have _ := Finset.mem_Icc.mp ht
    rw [latentState_zero_init_eq_sum, Matrix.mulVec_sum, dotProduct_sum, Finset.sum_smul,
      show ∑ k ∈ Finset.range (t - L), (dotProduct (u t) ((C * (A ^ L)).mulVec
          ((A ^ (t - L - 1 - k)).mulVec (B.mulVec (u k) + w k)))) • covariateVec L u t =
        ∑ k ∈ Finset.range (t - L), term t k from Finset.sum_congr rfl fun k hk ↦ by
      have hk_lt := Finset.mem_range.mp hk; dsimp only [term]
      rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc C,
        ← pow_add, show L + (t - L - 1 - k) = t - (k + 1) by omega,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose], ← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega)
      fun _ _ ↦ rfl
  have hrhs_k : ∀ k ∈ Finset.range (H - L),
      (truncationMatrix A C L H u (k + 1)).mulVec (B.mulVec (u k) + w k) =
        ∑ t ∈ Finset.Icc (L + 1) H, if L + (k + 1) ≤ t then term t k else 0 := fun k _ ↦ by
    rw [truncationMatrix_def, Matrix.sum_mulVec, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext t; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
      fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl hlhs_t, Finset.sum_congr rfl hrhs_k, Finset.sum_comm]

private lemma sum_pow_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) :
    ∑ j ∈ Finset.range m, ρ ^ j ≤ (1 - ρ)⁻¹ := by
  have := geom_sum_mul ρ m
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hρ1)]; linarith [pow_nonneg hρ0 m]

private lemma sum_norm_truncationWeight_term_le {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L H i : ℕ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (realSpectralRadius A) 1) (hL : 1 ≤ L)
    {u : ℕ → Fin p → ℝ} (hu : ∀ s ∈ Finset.Icc (L + i) H, u s ∈ vertexActions p) :
    ∑ t ∈ Finset.Icc (L + i) H, ‖WithLp.toLp 2 ((C * (A ^ (t - i)))ᵀ.mulVec (u t))‖ ≤
      Real.sqrt (p : ℝ) * ‖C‖ * (phiGelfand A ρ * ρ ^ L / (1 - ρ)) := by
  have hρ_pos := (realSpectralRadius_nonneg A).trans_lt hρ.1
  have hphi_nn := (bddAbove_phiGelfand_set hρ.1).2; have h1ρ := sub_pos.mpr hρ.2
  by_cases hH : H < L + i
  · rw [Finset.Icc_eq_empty_of_lt hH, Finset.sum_empty]; positivity
  · have hsum_le : ∑ t ∈ Finset.Icc (L + i) H, ‖WithLp.toLp 2 ((C * (A ^ (t - i)))ᵀ.mulVec
        (u t))‖ ≤ ∑ t ∈ Finset.Icc (L + i) H, (Real.sqrt (p : ℝ) * ‖C‖ * phiGelfand A ρ) *
          ρ ^ (t - i) := Finset.sum_le_sum fun t ht ↦ by
      have ht_mem := Finset.mem_Icc.mp ht
      refine ((C * (A ^ (t - i)))ᵀ.l2_opNorm_mulVec _).trans ?_
      rw [show ‖(C * (A ^ (t - i)))ᵀ‖ = ‖C * (A ^ (t - i))‖ by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            Matrix.l2_opNorm_conjTranspose (C * (A ^ (t - i))),
        norm_toLp_eq_sqrt_of_mem_vertexActions (hu t ht)]
      exact (mul_le_mul_of_nonneg_right ((Matrix.l2_opNorm_mul C _).trans
        (mul_le_mul_of_nonneg_left (norm_pow_le_phiGelfand_mul_pow hρ.1 (by omega : 1 ≤ t - i))
          (norm_nonneg C))) (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hbij : ∑ t ∈ Finset.Icc (L + i) H, (Real.sqrt (p : ℝ) * ‖C‖ * phiGelfand A ρ) *
        ρ ^ (t - i) = (Real.sqrt (p : ℝ) * ‖C‖ * phiGelfand A ρ * ρ ^ L) *
          ∑ j ∈ Finset.range (H - (L + i) + 1), ρ ^ j := by
      rw [Finset.mul_sum]; exact (Finset.sum_bij (fun j _ ↦ L + i + j)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h ↦ by omega) (fun t ht ↦ ⟨t - (L + i), Finset.mem_range.mpr
          (by have := Finset.mem_Icc.mp ht; omega), by have := Finset.mem_Icc.mp ht; omega⟩)
        (fun j _ ↦ by rw [show L + i + j - i = L + j by omega, pow_add]; ring)).symm
    exact (hsum_le.trans (hbij.le.trans (mul_le_mul_of_nonneg_left
      (sum_pow_le_inv_one_sub hρ_pos.le hρ.2 _) (by positivity)))).trans_eq
      (by rw [div_eq_mul_inv]; ring)

/-- Claim 2: uniform geometric upper bound on the Euclidean norm of the `i`-th truncation
weight vector `∑_{t = L + i}^H (C A^{t - i})ᵀ u_t`. -/
theorem norm_truncationWeight_le {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L H i : ℕ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (realSpectralRadius A) 1) (hL : 1 ≤ L) (_hi : 1 ≤ i)
    {u : ℕ → Fin p → ℝ} (hu : ∀ s ∈ Finset.Icc (L + i) H, u s ∈ vertexActions p) :
    ‖WithLp.toLp 2 (∑ t ∈ Finset.Icc (L + i) H, (C * (A ^ (t - i)))ᵀ.mulVec (u t))‖ ≤
      Real.sqrt (p : ℝ) * ‖C‖ * (phiGelfand A ρ * ρ ^ L / (1 - ρ)) := by
  rw [WithLp.toLp_sum]
  exact (norm_sum_le _ _).trans (sum_norm_truncationWeight_term_le A C L H i hρ hL hu)

private lemma matrixFrobNorm_sum_le {ι κ γ : Type*} [Fintype ι] [Fintype κ]
    (s : Finset γ) (f : γ → Matrix ι κ ℝ) :
    (∑ c ∈ s, f c).matrixFrobNorm ≤ ∑ c ∈ s, (f c).matrixFrobNorm := by
  classical
  refine s.induction (by simp [Matrix.matrixFrobNorm_zero]) fun c s hc ih ↦ ?_
  rw [Finset.sum_insert hc, Finset.sum_insert hc]
  exact (Matrix.matrixFrobNorm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma matrixFrobNorm_vecMulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) :
    (Matrix.vecMulVec a b).matrixFrobNorm = ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  refine (sq_eq_sq₀ (Matrix.matrixFrobNorm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [Matrix.matrixFrobNorm_sq, mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs]; ring

private lemma norm_toLp_covariateVec_eq {p L : ℕ} {u : ℕ → Fin p → ℝ} {t : ℕ} (hLt : L ≤ t)
    (hu : ∀ s ≤ t, u s ∈ vertexActions p) :
    ‖WithLp.toLp 2 (covariateVec L u t)‖ = (p : ℝ) * Real.sqrt (L : ℝ) := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have h1 (l : Fin L) (b a : Fin p) : ‖covariateVec L u t ((l, b), a)‖ ^ 2 = 1 := by
    simp [covariateVec_apply, mul_pow, mem_vertexSet_sq_eq_one (hu (t - 1 - l.1) (by omega)) b,
      mem_vertexSet_sq_eq_one (hu t le_rfl) a]
  simp_rw [h1]; simp; ring

/-- Uniform Frobenius-norm bound on `truncationMatrix A C L H u i` under vertex actions. -/
theorem matrixFrobNorm_truncationMatrix_le {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (L H i : ℕ) {ρ : ℝ}
    (hρ : ρ ∈ Set.Ioo (realSpectralRadius A) 1) (hL : 1 ≤ L) (_hi : 1 ≤ i)
    {u : ℕ → Fin p → ℝ} (hu : ∀ s ≤ H, u s ∈ vertexActions p) :
    (truncationMatrix A C L H u i).matrixFrobNorm ≤
      (p : ℝ) * Real.sqrt (p : ℝ) * Real.sqrt (L : ℝ) * ‖C‖ *
        (phiGelfand A ρ * ρ ^ L / (1 - ρ)) := by
  rw [truncationMatrix_def]; refine (matrixFrobNorm_sum_le _ _).trans ?_
  rw [show ∑ t ∈ Finset.Icc (L + i) H, (Matrix.vecMulVec (covariateVec L u t)
        ((C * (A ^ (t - i)))ᵀ.mulVec (u t))).matrixFrobNorm = ((p : ℝ) * Real.sqrt (L : ℝ)) *
      ∑ t ∈ Finset.Icc (L + i) H, ‖WithLp.toLp 2 ((C * (A ^ (t - i)))ᵀ.mulVec (u t))‖ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t ht ↦ by
      rw [matrixFrobNorm_vecMulVec, norm_toLp_covariateVec_eq
        (by have := (Finset.mem_Icc.mp ht).1; omega)
        fun s hs ↦ hu s (hs.trans (Finset.mem_Icc.mp ht).2)]]
  exact (mul_le_mul_of_nonneg_left (sum_norm_truncationWeight_term_le A C L H i hρ hL
    fun s hs ↦ hu s (Finset.mem_Icc.mp hs).2) (by positivity)).trans_eq (by ring)

/-! ### 3. Two-Filtration Matrix Martingale Bound and Normalized Truncation Bias -/

private lemma measurable_truncationMatrix_range {Ω : Type*} {m : MeasurableSpace Ω}
    {n p : ℕ} (L H : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    {u : ℕ → Ω → Fin p → ℝ} (i : ℕ) (hu_m : ∀ r : ℕ, i ≤ r → r ≤ H → Measurable[m] (u r)) :
    Measurable[m] (fun ω ↦ truncationMatrix A C L H (fun s ↦ u s ω) i) := by
  let _ : MeasurableSpace Ω := m
  refine measurable_pi_iff.mpr fun ⟨⟨l, b⟩, a⟩ ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [truncationMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply, covariateVec_apply]
  refine Finset.measurable_sum (Finset.Icc (L + i) H) fun t ht ↦ ?_
  have ⟨_, ht2⟩ := Finset.mem_Icc.mp ht
  exact (((measurable_pi_apply b).comp (hu_m (t - 1 - l.1) (by have := l.2; omega)
    (by omega))).mul ((measurable_pi_apply a).comp (hu_m t (by omega) ht2))).mul
    ((measurable_dotProduct_const _).comp (hu_m t (by omega) ht2))

private lemma measurable_truncation_sum {Ω : Type*} [MeasurableSpace Ω] {n p L H : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin p) (Fin n) ℝ)
    {u : ℕ → Ω → Fin p → ℝ} {ξ : ℕ → Ω → Fin n → ℝ}
    (hu_meas : ∀ t ≤ H, Measurable (u t)) (hξ_meas : ∀ k < H - L, Measurable (ξ k)) :
    Measurable (fun ω ↦ ∑ k ∈ Finset.range (H - L),
      (truncationMatrix A C L H (fun s ↦ u s ω) (k + 1)).mulVec (ξ k ω)) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_; simp only [Finset.sum_apply, Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum (Finset.range (H - L)) fun k hk ↦ Finset.measurable_sum univ
    fun a _ ↦ ((measurable_truncationMatrix_range L H A C (k + 1)
      (m := ‹MeasurableSpace Ω›) fun s _ hs2 ↦ hu_meas s hs2).eval_matrix (i := r)
      (j := a)).mul ((measurable_pi_apply a).comp (hξ_meas k (mem_range.mp hk)))

private lemma l2_opNorm_le_sqrt_lambdaMax_sum {n p : ℕ} (B : Matrix (Fin n) (Fin p) ℝ)
    {SigmaW : Matrix (Fin n) (Fin n) ℝ} (hSigmaW : SigmaW.PosSemidef) :
    ‖B‖ ≤ Real.sqrt (B * Bᵀ + SigmaW).lambdaMax := by
  have hBBt := posSemidef_mul_transpose B
  by_cases hn : IsEmpty (Fin n)
  · rw [Subsingleton.elim B 0, norm_zero]; exact Real.sqrt_nonneg _
  · have : Nonempty (Fin n) := not_isEmpty_iff.mp hn
    have hmul := Matrix.l2_opNorm_conjTranspose_mul_self Bᵀ
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
      show ‖Bᵀ‖ = ‖B‖ by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.l2_opNorm_conjTranspose B, ← sq] at hmul
    exact Real.le_sqrt_of_sq_le ((hmul.symm.trans hBBt.lambdaMax_eq_norm.symm).le.trans
      (lambdaMax_le_of_le_psd hBBt (hBBt.add hSigmaW)
        (by rw [Matrix.le_iff]; simpa only [add_sub_cancel_left] using hSigmaW)))

private lemma measurableSet_norm_toLp_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {S : Ω → ι → ℝ} (hS : Measurable S) (ε : ℝ) :
    MeasurableSet {ω | ‖WithLp.toLp 2 (S ω)‖ ≤ ε} :=
  ((continuous_norm.comp (PiLp.continuous_toLp (p := 2) (β := fun _ ↦ ℝ))).measurable.comp hS)
    measurableSet_Iic

private lemma ae_all_vertexActions {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p H : ℕ}
    {u : ℕ → Ω → Fin p → ℝ} (hu_law : ∀ t ≤ H, HasLaw (u t) (rademacherVecMeasure p) μ) :
    ∀ᵐ ω ∂μ, ∀ s : Fin (H + 1), u s.1 ω ∈ vertexActions p := ae_all_iff.mpr fun s ↦
  (ae_mem_vertexActions_of_hasLaw_rademacherVecMeasure (hu_law s.1 (Nat.le_of_lt_succ s.2))).1

private lemma measureReal_good_of_inter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Good G₁ G₂ : Set Ω} {δ₁ δ₂ : ℝ} (hm₁ : MeasurableSet G₁)
    (hm₂ : MeasurableSet G₂) (hsub : G₁ ∩ G₂ ⊆ Good) (h₁ : 1 - δ₁ ≤ μ.real G₁)
    (h₂ : 1 - δ₂ ≤ μ.real G₂) : 1 - (δ₁ + δ₂) ≤ μ.real Good := by
  have hc : Goodᶜ ⊆ G₁ᶜ ∪ G₂ᶜ :=
    (Set.compl_subset_compl.mpr hsub).trans_eq (Set.compl_inter G₁ G₂)
  have hbad : μ.real Goodᶜ ≤ δ₁ + δ₂ := (measureReal_mono hc (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add
      (by rw [measureReal_compl hm₁, probReal_univ]; linarith)
      (by rw [measureReal_compl hm₂, probReal_univ]; linarith)))
  have h := measureReal_union_le (μ := μ) Good Goodᶜ
  rw [Set.union_compl_self, probReal_univ] at h; linarith

/-- High-probability concentration bound for the unnormalized truncation bias sum: with
probability at least `1 - δ / 4`, `‖∑_{t=L+1}^H (u_tᵀ C A^L x_{t-L}) ũ_t‖₂ ≤`
`4 p^{3/2} (φ(A, ρ) ρ^L ‖C‖ / (1 - ρ)) √(L (H - L) λ_max(B Bᵀ + Σ_w) log(16 / δ))`. -/
theorem truncation_sum_norm_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (SigmaW : Matrix (Fin n) (Fin n) ℝ)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (realSpectralRadius A) 1)
    {u : ℕ → Ω → Fin p → ℝ} {w : ℕ → Ω → Fin n → ℝ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hu_meas : ∀ t ≤ H, Measurable (u t))
    (hu_law : ∀ t ≤ H, HasLaw (u t) (rademacherVecMeasure p) μ)
    (hu_indep : iIndepFun (fun t : Fin (H + 1) ↦ u t.1) μ) (hw_meas : ∀ t ≤ H, Measurable (w t))
    (hw_subg : ∀ t ≤ H, HasSubgaussianCovProxy (w t) SigmaW μ)
    (hw_indep : iIndepFun (fun t : Fin (H + 1) ↦ w t.1) μ)
    (huw_indep : IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω)
      (fun ω (t : Fin (H + 1)) ↦ w t.1 ω) μ) :
    1 - δ / 4 ≤ μ.real {ω | ‖WithLp.toLp 2 (∑ t ∈ Finset.Icc (L + 1) H,
      (dotProduct (u t ω)
        ((C * (A ^ L)).mulVec (latentState A B 0 (fun s ↦ u s ω) (fun s ↦ w s ω) (t - L)))) •
        covariateVec L (fun s ↦ u s ω) t)‖ ≤
      4 * (p : ℝ) * Real.sqrt (p : ℝ) * (phiGelfand A ρ * ρ ^ L * ‖C‖ / (1 - ρ)) *
        Real.sqrt ((L : ℝ) * ((H : ℝ) - (L : ℝ)) * (B * Bᵀ + SigmaW).lambdaMax *
          Real.log (16 / δ))} := by
  have hρ_pos := (realSpectralRadius_nonneg A).trans_lt hρ.1
  have hphi_nn := (bddAbove_phiGelfand_set hρ.1).2; have h1ρ := sub_pos.mpr hρ.2
  let K := (p : ℝ) * Real.sqrt (p : ℝ) * Real.sqrt (L : ℝ) * ‖C‖ *
    (phiGelfand A ρ * ρ ^ L / (1 - ρ))
  have hK_nn : 0 ≤ K := by positivity
  let ε := 4 * (p : ℝ) * Real.sqrt (p : ℝ) * (phiGelfand A ρ * ρ ^ L * ‖C‖ / (1 - ρ)) *
    Real.sqrt ((L : ℝ) * ((H : ℝ) - (L : ℝ)) * (B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ))
  let Good := {ω | ‖WithLp.toLp 2 (∑ t ∈ Finset.Icc (L + 1) H, (dotProduct (u t ω)
    ((C * (A ^ L)).mulVec (latentState A B 0 (fun s ↦ u s ω) (fun s ↦ w s ω) (t - L)))) •
    covariateVec L (fun s ↦ u s ω) t)‖ ≤ ε}
  change 1 - δ / 4 ≤ μ.real Good
  by_cases hHL : H ≤ L
  · rw [show Good = Set.univ from Set.eq_univ_iff_forall.mpr fun ω ↦ by
      simp only [Good, Set.mem_ofPred_eq, Finset.Icc_eq_empty_of_lt (by omega : H < L + 1),
        Finset.sum_empty, WithLp.toLp_zero, norm_zero]; dsimp [ε]; positivity,
      probReal_univ]; linarith [hδ.1]
  · have hLH : L < H := Nat.lt_of_not_ge hHL; have hBBt := posSemidef_mul_transpose B
    have hSigmaW := ((hasSubgaussianCovProxy_def (w 0) SigmaW μ).mp (hw_subg 0 (by omega))).1
    have hsum_psd := hBBt.add hSigmaW; have hlamMax_nn := hsum_psd.lambdaMax_nonneg
    have hδ8 : δ / 8 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    have hlog_nn := Real.log_nonneg (by rw [le_div_iff₀ hδ.1]; linarith [hδ.2] : 1 ≤ 16 / δ)
    let ε₀ := 2 * (K * Real.sqrt (B * Bᵀ + SigmaW).lambdaMax) *
      Real.sqrt (((H - L : ℕ) : ℝ) * Real.log (2 / (δ / 8)))
    let Su (ω : Ω) := ∑ k ∈ Finset.range (H - L),
      (truncationMatrix A C L H (fun s ↦ u s ω) (k + 1)).mulVec (B.mulVec (u k ω))
    let Sw (ω : Ω) := ∑ k ∈ Finset.range (H - L),
      (truncationMatrix A C L H (fun s ↦ u s ω) (k + 1)).mulVec (w k ω)
    have hgood_u : 1 - δ / 8 ≤ μ.real {ω | ‖WithLp.toLp 2 (Su ω)‖ ≤ ε₀} := by
      let ℱu : Filtration ℕ mΩ :=
        ⟨fun j ↦ ⨆ (s : Fin (H + 1)) (_ : H - L - j ≤ s.1),
          MeasurableSpace.comap (u s.1) inferInstance,
          fun _ _ hij ↦ iSup₂_le fun s hs ↦ le_iSup₂_of_le s
            (le_trans (Nat.sub_le_sub_left hij _) hs) le_rfl,
          fun _ ↦ iSup₂_le fun s _ ↦ (hu_meas s.1 (Nat.le_of_lt_succ s.2)).comap_le⟩
      let Mu (j : ℕ) (ω : Ω) := truncationMatrix A C L H (fun s ↦ u s ω) (H - L - j) * B
      let ηu (j : ℕ) (ω : Ω) := u (H - L - 1 - j) ω
      have hbd := vector_martingale_norm_bound (m := H - L) ℱu (M := Mu) (η := ηu)
        (fun j _ ↦ by
          have htr := measurable_truncationMatrix_range L H A C (H - L - j) (m := ℱu j)
            fun r hr1 hr2 ↦ (@Measurable.of_comap_le _ _ _ _ (u r) le_rfl).mono
              (le_iSup₂_of_le ⟨r, Nat.lt_succ_of_le hr2⟩ hr1 le_rfl) le_rfl
          let _ : MeasurableSpace Ω := ℱu j
          exact measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ by
            simp only [Mu, Matrix.mul_apply]; exact Finset.measurable_sum univ fun c _ ↦
              (htr.eval_matrix (i := a) (j := c)).mul measurable_const)
        (fun j hj ↦ ((@Measurable.of_comap_le _ _ _ _ (u (H - L - 1 - j)) le_rfl).mono
          (le_iSup₂_of_le ⟨H - L - 1 - j, by have := mem_range.mp hj; omega⟩
            (by dsimp; omega) le_rfl) le_rfl))
        zero_le_one (mul_nonneg hK_nn (Real.sqrt_nonneg _))
        (fun j hj v hv ↦ by
          have hj_lt := mem_range.mp hj; have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
          let r₀ : Fin (H + 1) := ⟨H - L - 1 - j, by omega⟩
          have hdisj : Disjoint {s : Fin (H + 1) | H - L - j ≤ s.1} ({r₀} : Set (Fin (H + 1))) :=
            Set.disjoint_left.mpr fun s hs hs0 ↦
              absurd (Set.mem_singleton_iff.mp hs0 ▸ hs : H - L - j ≤ r₀.1)
                (by dsimp [r₀]; omega)
          exact hasCondSubgaussianMGF_dotProduct_of_indep (ℱu.le j) (hu_meas r₀.1 (by omega))
            (indep_of_indep_of_le_right (indep_iSup_of_disjoint (fun s : Fin (H + 1) ↦
              (hu_meas s.1 (Nat.le_of_lt_succ s.2)).comap_le) hu_indep.iIndep hdisj)
              (le_iSup₂_of_le r₀ rfl le_rfl)).symm v
            (by
              simpa [Matrix.lambdaMax_one] using hasSubgaussianMGF_unit_of_hasSubgaussianCovProxy
                (hasSubgaussianCovProxy_of_hasLaw_rademacherVecMeasure
                  (hu_law r₀.1 (by omega))) hv))
        (fun j hj ↦ by
          filter_upwards [ae_all_vertexActions hu_law] with ω hω
          exact (Matrix.matrixFrobNorm_mul_le_mul_l2_opNorm _ B).trans (mul_le_mul
            (matrixFrobNorm_truncationMatrix_le A C L H (H - L - j) hρ hL
              (by have := mem_range.mp hj; omega) fun s hs ↦ hω ⟨s, Nat.lt_succ_of_le hs⟩)
            (l2_opNorm_le_sqrt_lambdaMax_sum B hSigmaW) (norm_nonneg B) hK_nn)) hδ8
      have hsum_rev (ω : Ω) : Su ω = ∑ j ∈ Finset.range (H - L), (Mu j ω).mulVec (ηu j ω) := by
        dsimp only [Su]; rw [← Finset.sum_range_reflect _ (H - L)]
        exact sum_congr rfl fun j hj ↦ by
          have := mem_range.mp hj; simp only [Mu, ηu, ← Matrix.mulVec_mulVec]
          rw [show H - L - 1 - j + 1 = H - L - j by omega]
      simp only [mul_one] at hbd; simp_rw [← hsum_rev] at hbd; exact hbd
    have hgood_w : 1 - δ / 8 ≤ μ.real {ω | ‖WithLp.toLp 2 (Sw ω)‖ ≤ ε₀} := by
      let ℱw : Filtration ℕ mΩ :=
        ⟨fun k ↦ actionProcessSigma (H := H) u ⊔ pastSigma H k w, fun _ _ hij ↦ sup_le_sup_left
          (iSup₂_le fun r hr ↦ le_pastSigma w r (lt_of_lt_of_le hr hij)) _,
          fun k ↦ sup_le (actionProcessSigma_le hu_meas) (pastSigma_le k hw_meas)⟩
      let Mw (k : ℕ) (ω : Ω) := truncationMatrix A C L H (fun s ↦ u s ω) (k + 1)
      have hbd := vector_martingale_norm_bound (m := H - L) ℱw (M := Mw) (η := w)
        (fun k _ ↦ (measurable_truncationMatrix_range L H A C (k + 1) fun r _ hr2 ↦
          measurable_comap_apply (fun ω (t : Fin (H + 1)) ↦ u t.1 ω)
            ⟨r, Nat.lt_succ_of_le hr2⟩).mono le_sup_left le_rfl)
        (fun k hk ↦ (@Measurable.of_comap_le _ _ _ _ (w k) le_rfl).mono
          (le_trans (le_pastSigma w ⟨k, by have := mem_range.mp hk; omega⟩ (by dsimp; omega))
            le_sup_right) le_rfl)
        (Real.sqrt_nonneg _) hK_nn
        (fun k hk v hv ↦ by
          have hk_lt := mem_range.mp hk; have : Nonempty (Fin n) := nonempty_of_unit_toLp hv
          exact hasCondSubgaussianMGF_dotProduct_of_indep (ℱw.le k) (hw_meas k (by omega))
            (indep_comap_of_indepFun_iIndepFun hu_meas hw_meas hw_indep huw_indep
              (j₀ := k) (k₀ := k) (by omega) le_rfl) v (by
            rw [Real.sq_sqrt hlamMax_nn]; exact hasSubgaussianMGF_mono (Real.toNNReal_mono
              (lambdaMax_le_of_le_psd hSigmaW hsum_psd (by rw [Matrix.le_iff]; simpa only
                [add_sub_cancel_right] using hBBt)))
              (hasSubgaussianMGF_unit_of_hasSubgaussianCovProxy (hw_subg k (by omega)) hv)))
        (fun k _ ↦ by
          filter_upwards [ae_all_vertexActions hu_law] with ω hω
          exact matrixFrobNorm_truncationMatrix_le A C L H (k + 1) hρ hL (by omega)
            fun s hs ↦ hω ⟨s, Nat.lt_succ_of_le hs⟩) hδ8
      rwa [show 2 * Real.sqrt (B * Bᵀ + SigmaW).lambdaMax * K =
        2 * (K * Real.sqrt (B * Bᵀ + SigmaW).lambdaMax) by ring] at hbd
    have hε_eq : ε₀ + ε₀ = ε := by
      dsimp [ε₀, ε, K]; rw [show (2 : ℝ) / (δ / 8) = 16 / δ by ring, Nat.cast_sub hLH.le]
      have hHL_nn : 0 ≤ (H : ℝ) - (L : ℝ) := sub_nonneg.mpr (by exact_mod_cast hLH.le)
      rw [show Real.sqrt ((L : ℝ) * ((H : ℝ) - (L : ℝ)) * (B * Bᵀ + SigmaW).lambdaMax *
          Real.log (16 / δ)) = Real.sqrt (L : ℝ) * Real.sqrt (((H : ℝ) - (L : ℝ)) *
            Real.log (16 / δ)) * Real.sqrt (B * Bᵀ + SigmaW).lambdaMax by
        rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity)]; congr 1; ring]
      ring
    rw [show δ / 4 = δ / 8 + δ / 8 by ring]; exact measureReal_good_of_inter
      (measurableSet_norm_toLp_le (measurable_truncation_sum A C hu_meas fun k hk ↦
        measurable_mulVec_const B (hu_meas k (by omega))) ε₀)
      (measurableSet_norm_toLp_le (measurable_truncation_sum A C hu_meas fun k hk ↦
        hw_meas k (by omega)) ε₀)
      (fun ω ⟨hu, hw⟩ ↦ by
        simpa only [Good, Set.mem_ofPred_eq, truncationMatrix_eq_sum_action_noise,
          Matrix.mulVec_add, Finset.sum_add_distrib, WithLp.toLp_add] using
          (norm_add_le _ _).trans ((add_le_add hu hw).trans_eq hε_eq)) hgood_u hgood_w

private lemma measurable_gramUtil {Ω : Type*} [MeasurableSpace Ω] {p L H : ℕ}
    {u : ℕ → Ω → Fin p → ℝ} (hu_meas : ∀ t ≤ H, Measurable (u t)) :
    Measurable (fun ω ↦ gramUtil L H (fun s ↦ u s ω)) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [gramUtil_def, Matrix.sum_apply, Matrix.vecMulVec_apply]
  refine Finset.measurable_sum (Finset.Icc (L + 1) H) fun t ht ↦ ?_
  have ht_mem := mem_Icc.mp ht
  have hcov : Measurable (fun ω ↦ covariateVec L (fun s ↦ u s ω) t) := measurable_pi_iff.mpr
    fun ⟨⟨k, b⟩, a⟩ ↦ by
      simp only [covariateVec_apply]
      exact ((measurable_pi_apply b).comp (hu_meas (t - 1 - k.1) (by omega))).mul
        ((measurable_pi_apply a).comp (hu_meas t ht_mem.2))
  exact ((measurable_pi_apply i).comp hcov).mul ((measurable_pi_apply j).comp hcov)

private lemma posSemidef_gramUtil {p : ℕ} (L H : ℕ) (u : ℕ → Fin p → ℝ) :
    (gramUtil L H u).PosSemidef := by
  rw [gramUtil_def]; exact Finset.sum_induction _ (fun M : Matrix _ _ ℝ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero
    fun t _ ↦ by simpa using Matrix.posSemidef_vecMulVec_self_star (covariateVec L u t)

private lemma norm_inv_mulVec_le_inv_lambdaMin {d : Type*} [Fintype d] [DecidableEq d]
    [Nonempty d] {U : Matrix d d ℝ} (hU : U.PosDef) (x : d → ℝ) :
    ‖WithLp.toLp 2 (U⁻¹.mulVec x)‖ ≤ U.lambdaMin⁻¹ * ‖WithLp.toLp 2 x‖ := by
  let y : d → ℝ := U⁻¹.mulVec x
  have hUy : U.mulVec y = x := by
    simp [y, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hU.det_pos.ne')]
  have hq := (Matrix.le_iff.mp
    ((hU.1.le_lambdaMin_iff_smul_one_le U.lambdaMin).mp le_rfl)).dotProduct_mulVec_nonneg y
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg, hUy,
    show dotProduct y y = ‖WithLp.toLp 2 y‖ ^ 2 by
      rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]] at hq
  have hcs : dotProduct y x ≤ ‖WithLp.toLp 2 y‖ * ‖WithLp.toLp 2 x‖ := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, mul_comm] using
      real_inner_le_norm (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  refine (le_inv_mul_iff₀ hU.lambdaMin_pos).mpr ?_
  by_cases hy : ‖WithLp.toLp 2 y‖ = 0
  · rw [hy, mul_zero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by nlinarith [hq, hcs])
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy))

/-- High-probability bound on the normalized truncation bias
`ϵ_1 = ‖Ũ⁻¹ ∑_{t=L+1}^H (u_tᵀ C A^L x_{t-L}) ũ_t‖₂`: under `N(p, L, 9, δ/4) ≤ H - L`, with
probability at least `1 - δ / 2`, `Ũ` is positive definite and
`ϵ_1 ≤ 16 p^{3/2} (φ(A, ρ) ρ^L ‖C‖ / (1 - ρ)) √(L λ_max(B Bᵀ + Σ_w) log(16 / δ) / (H - L))`. -/
theorem truncationBias_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n p L H : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin p) (Fin n) ℝ) (SigmaW : Matrix (Fin n) (Fin n) ℝ)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (realSpectralRadius A) 1)
    {u : ℕ → Ω → Fin p → ℝ} {w : ℕ → Ω → Fin n → ℝ} {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hu_meas : ∀ t ≤ H, Measurable (u t))
    (hu_law : ∀ t ≤ H, HasLaw (u t) (rademacherVecMeasure p) μ)
    (hu_indep : iIndepFun (fun t : Fin (H + 1) ↦ u t.1) μ) (hw_meas : ∀ t ≤ H, Measurable (w t))
    (hw_subg : ∀ t ≤ H, HasSubgaussianCovProxy (w t) SigmaW μ)
    (hw_indep : iIndepFun (fun t : Fin (H + 1) ↦ w t.1) μ)
    (huw_indep : IndepFun (fun ω (t : Fin (H + 1)) ↦ u t.1 ω)
      (fun ω (t : Fin (H + 1)) ↦ w t.1 ω) μ)
    (hH_sample : peSampleComplexity p L 9 (δ / 4) ≤ (H : ℝ) - (L : ℝ)) :
    1 - δ / 2 ≤ μ.real {ω | (gramUtil L H (fun s ↦ u s ω)).PosDef ∧
      ‖WithLp.toLp 2 ((gramUtil L H (fun s ↦ u s ω))⁻¹.mulVec
        (∑ t ∈ Finset.Icc (L + 1) H,
          (dotProduct (u t ω)
            ((C * (A ^ L)).mulVec (latentState A B 0 (fun s ↦ u s ω) (fun s ↦ w s ω) (t - L)))) •
            covariateVec L (fun s ↦ u s ω) t))‖ ≤
        16 * (p : ℝ) * Real.sqrt (p : ℝ) * (phiGelfand A ρ * ρ ^ L * ‖C‖ / (1 - ρ)) *
          Real.sqrt ((L : ℝ) * (B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ) /
            ((H : ℝ) - (L : ℝ)))} := by
  have : Nonempty ((Fin L × Fin p) × Fin p) := ⟨((⟨0, hL⟩, ⟨0, hp⟩), ⟨0, hp⟩)⟩
  have hδ4 : δ / 4 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  have hHL_pos : 0 < (H : ℝ) - (L : ℝ) := by
    have : 0 < Real.log (2 * ((L : ℝ) + 1) / (δ / 4)) := Real.log_pos
      ((one_lt_div hδ4.1).mpr (by linarith [(by exact_mod_cast hL : (1 : ℝ) ≤ L), hδ.2]))
    have : 0 ≤ Real.log (1 + 16 * (p : ℝ) ^ 2 * (L : ℝ)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    rw [peSampleComplexity_def] at hH_sample; exact lt_of_lt_of_le (by positivity) hH_sample
  have hpe := persistence_of_excitation_rademacher hp hL hδ4 hu_indep hu_law hH_sample
  have hsum := truncation_sum_norm_bound hp hL A B C SigmaW hρ hδ hu_meas hu_law hu_indep
    hw_meas hw_subg hw_indep huw_indep
  have hlamMax_nn := ((posSemidef_mul_transpose B).add
    ((hasSubgaussianCovProxy_def (w 0) SigmaW μ).mp (hw_subg 0 (by omega))).1).lambdaMax_nonneg
  have hlog_nn := Real.log_nonneg (by rw [le_div_iff₀ hδ.1]; linarith [hδ.2] : 1 ≤ 16 / δ)
  let truncSum : Ω → (Fin L × Fin p) × Fin p → ℝ := fun ω ↦ ∑ t ∈ Finset.Icc (L + 1) H,
    (dotProduct (u t ω)
      ((C * (A ^ L)).mulVec (latentState A B 0 (fun s ↦ u s ω) (fun s ↦ w s ω) (t - L)))) •
      covariateVec L (fun s ↦ u s ω) t
  let GoodPE := {ω | ((H : ℝ) - (L : ℝ)) / 4 ≤ (gramUtil L H (fun s ↦ u s ω)).lambdaMin ∧
    (gramUtil L H (fun s ↦ u s ω)).PosDef}
  have hGoodPE_meas : MeasurableSet GoodPE := (show GoodPE = (fun ω ↦ gramUtil L H
      (fun s ↦ u s ω) - (((H : ℝ) - (L : ℝ)) / 4) • (1 : Matrix _ _ ℝ)) ⁻¹' {M | M.PosSemidef}
    from by
      ext ω; simp only [GoodPE, Set.mem_preimage, Set.mem_ofPred_eq]
      have hpsd := posSemidef_gramUtil L H (fun s ↦ u s ω)
      rw [← Matrix.le_iff, ← (Matrix.isHermitian_iff_isSymm.mp
        hpsd.1).le_lambdaMin_iff_smul_one_le]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hpsd.1.posDef_iff_eigenvalues_pos.mpr fun i ↦
        (by positivity : 0 < ((H : ℝ) - (L : ℝ)) / 4).trans_le
          (h.trans (hpsd.1.lambdaMin_le_eigenvalues i))⟩⟩) ▸
    isClosed_setOfPred_posSemidef.measurableSet.preimage
      ((measurable_gramUtil hu_meas).sub measurable_const)
  let εSum := 4 * (p : ℝ) * Real.sqrt (p : ℝ) * (phiGelfand A ρ * ρ ^ L * ‖C‖ / (1 - ρ)) *
    Real.sqrt ((L : ℝ) * ((H : ℝ) - (L : ℝ)) * (B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ))
  have hGoodSum_meas : MeasurableSet {ω | ‖WithLp.toLp 2 (truncSum ω)‖ ≤ εSum} :=
    measurableSet_norm_toLp_le (by
      rw [show truncSum = fun ω ↦ ∑ k ∈ Finset.range (H - L), (truncationMatrix A C L H
          (fun s ↦ u s ω) (k + 1)).mulVec (B.mulVec (u k ω) + w k ω) from
        funext fun ω ↦ truncationMatrix_eq_sum_action_noise A B C L H _ _]
      exact measurable_truncation_sum A C hu_meas fun k _ ↦
        (measurable_mulVec_const B (hu_meas k (by omega))).add (hw_meas k (by omega))) εSum
  rw [show δ / 2 = δ / 4 + δ / 4 by ring]
  exact measureReal_good_of_inter hGoodPE_meas hGoodSum_meas (fun ω ⟨hpe, hsm⟩ ↦ ⟨hpe.2, by
    have hlmin_inv : (gramUtil L H (fun s ↦ u s ω)).lambdaMin⁻¹ ≤ 4 / ((H : ℝ) - (L : ℝ)) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hpe.2.lambdaMin_pos hHL_pos]; linarith [hpe.1]
    refine (norm_inv_mulVec_le_inv_lambdaMin hpe.2 (truncSum ω)).trans
      ((mul_le_mul hlmin_inv hsm (norm_nonneg _) (by positivity)).trans_eq ?_)
    dsimp [εSum]; rw [← show ((H : ℝ) - (L : ℝ))⁻¹ * Real.sqrt ((L : ℝ) * ((H : ℝ) - (L : ℝ)) *
        (B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ)) = Real.sqrt ((L : ℝ) *
          (B * Bᵀ + SigmaW).lambdaMax * Real.log (16 / δ) / ((H : ℝ) - (L : ℝ))) by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hHL_pos.le), ← Real.sqrt_mul (by positivity)]
      congr 1; have hne := hHL_pos.ne'; field_simp]; ring⟩) hpe hsum

end Papers.arxiv_2510_16208
