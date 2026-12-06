module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzhao Liang, Sizhe Xu, Chenggang Xie,
   Jingru Chen, Feiyang Ren, Shu Yang, and Takahiro Yabe, "Abstain Mask Retain Core: Time Series
   Prediction by Adaptive Masking Loss with Representation Consistency", arXiv:2510.19980 (v1),
   https://arxiv.org/abs/2510.19980. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Papers.arxiv_2510_19980.PrefixMasking

import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Information Bottleneck Constraints and Prefix-Masking Data Processing (`arXiv:2510.19980v1`)

Formalization of the Information Bottleneck (IB) optimization framework (Section 3.3,
Equations (3)–(5)) and the repaired mutual-information compression inequalities for prefix masking
(Section 4.1, Step 3) from Renzhao Liang, Sizhe Xu, Chenggang Xie, Jingru Chen, Feiyang Ren,
Shu Yang, and Takahiro Yabe, *"Abstain Mask Retain Core: Time Series Prediction by Adaptive Masking
Loss with Representation Consistency"* (`arXiv:2510.19980v1`,
`neurips_2025.tex`).

## Main declarations

* `InformationTheory.mutualInfoReal`, `InformationTheory.mutualInfoReal_nonneg`,
  `InformationTheory.mutualInfoReal_comm`,
  `InformationTheory.mutualInfoReal_eq_zero_iff_indepFun`: real-valued mutual information and its
  nonnegativity, symmetry, and independence characterization when finite.
* `InformationTheory.ibFeasibleSet`, `InformationTheory.mem_ibFeasibleSet_iff`,
  `InformationTheory.ibFeasibleSet_mono`, `InformationTheory.ibLagrangian`,
  `InformationTheory.ibLagrangian_antitone_beta`,
  `InformationTheory.isMaxOn_ibFeasibleSet_of_isMaxOn_ibLagrangian`,
  `InformationTheory.ib_weak_duality`: capacity-constrained IB feasible set, unconstrained IB
  Lagrangian objective $R_{\mathrm{IB}}(\theta) = I(Z_\theta; Y) - \beta\, I(X; Z_\theta)$,
  Everett / Lagrangian sufficiency theorem, and weak duality.
* `InformationTheory.mutualInfoRV_encoder_le`, `InformationTheory.mutualInfoReal_encoder_le`:
  data processing upper bound $I(p \circ X; Y) \le I(X; Y)$ for measurable encoders.
* `InformationTheory.mutualInfoRV_prefixMask_anti`,
  `InformationTheory.mutualInfoReal_prefixMask_anti`,
  `InformationTheory.mutualInfoRV_prefixMask_le_self`,
  `InformationTheory.mutualInfoReal_prefixMask_le_self`,
  `InformationTheory.mutualInfoRV_prefixMask_eq_zero_of_le`,
  `InformationTheory.mutualInfoReal_prefixMask_eq_zero_of_le`: monotone information decay under
  prefix masking $\mathcal{M}_k$, upper bound by $I(X; X)$, and vanishing for $L \le k$.
* `InformationTheory.mutualInfoRV_comp_prefixMask_le_prefixMask`,
  `InformationTheory.mutualInfoReal_comp_prefixMask_le_prefixMask`,
  `InformationTheory.mutualInfoRV_comp_prefixMask_le_masked_input`,
  `InformationTheory.mutualInfoRV_comp_prefixMask_le_of_factor`,
  `InformationTheory.mutualInfoReal_comp_prefixMask_le_of_factor`,
  `InformationTheory.mutualInfoRV_comp_prefixMask_le_of_leftInverse`,
  `InformationTheory.mutualInfoReal_comp_prefixMask_le_of_leftInverse`: unconditional masked
  representation bounds and repaired Section 4.1 Step 3 inequalities under right-factorization or
  measurable left-invertibility of the encoder.
* `InformationTheory.exists_ib_prefixMask_witness`,
  `InformationTheory.exists_encoder_prefixMask_mutualInfo_gt`: intended-domain strict compression
  witness on `Bool × Bool` embedded into `Matrix (Fin 2) (Fin 1) ℝ`, and counterexample showing
  that unguarded $I(X; p(\mathcal{M}_k(X))) \le I(X; p(X))$ can fail for non-injective encoders.

## Source correspondence

`neurips_2025.tex` (`arXiv:2510.19980v1`):

* Section 3.3, Equations (3)–(5) (lines 349–363): `InformationTheory.mutualInfoReal`,
  `InformationTheory.ibFeasibleSet`, `InformationTheory.ibLagrangian`,
  `InformationTheory.isMaxOn_ibFeasibleSet_of_isMaxOn_ibLagrangian`,
  `InformationTheory.ib_weak_duality`, `InformationTheory.mutualInfoRV_encoder_le`.
* Section 4.1, Step 3 (lines 393–396): `InformationTheory.mutualInfoRV_prefixMask_anti`,
  `InformationTheory.mutualInfoRV_prefixMask_le_self`,
  `InformationTheory.mutualInfoRV_prefixMask_eq_zero_of_le`,
  `InformationTheory.mutualInfoRV_comp_prefixMask_le_prefixMask`,
  `InformationTheory.mutualInfoRV_comp_prefixMask_le_masked_input`,
  `InformationTheory.mutualInfoRV_comp_prefixMask_le_of_factor`,
  `InformationTheory.mutualInfoRV_comp_prefixMask_le_of_leftInverse`,
  `InformationTheory.exists_ib_prefixMask_witness`,
  `InformationTheory.exists_encoder_prefixMask_mutualInfo_gt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_19980.InformationTheory

open _root_.InformationTheory

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Real-Valued Mutual Information and Information Bottleneck Formulation -/

/-- Real-valued mutual information $I_P(X; Y) = (I_{P,\infty}(X; Y))_{\mathrm{toReal}}$ between
two random variables `X` and `Y` under a measure `P`. -/
def mutualInfoReal {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  (mutualInfoRV X Y P).toReal

/-- Definitional unfolding of `mutualInfoReal`. -/
theorem mutualInfoReal_def {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    mutualInfoReal X Y P = (mutualInfoRV X Y P).toReal := by
  unfold mutualInfoReal
  rfl

/-- Real-valued mutual information is always nonnegative. -/
theorem mutualInfoReal_nonneg {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    0 ≤ mutualInfoReal X Y P :=
  ENNReal.toReal_nonneg

/-- Real-valued mutual information of almost-everywhere measurable random variables is symmetric.
-/
theorem mutualInfoReal_comm {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoReal X Y P = mutualInfoReal Y X P := by
  rw [mutualInfoReal_def, mutualInfoReal_def, mutualInfoRV_comm hX hY]

/-- When `mutualInfoRV X Y P` is finite, real-valued mutual information vanishes if and only if
`X` and `Y` are independent under `P`. -/
theorem mutualInfoReal_eq_zero_iff_indepFun {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hfin : mutualInfoRV X Y P ≠ ⊤) :
    mutualInfoReal X Y P = 0 ↔ X ⟂ᵢ[P] Y := by
  rw [mutualInfoReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
    mutualInfoRV_eq_zero_iff_indepFun hX hY]

/-- Information-bottleneck capacity feasible set $\{\theta \mid I(X; Z_\theta) \le I_c\}$
for a compression functional `I_XZ` and capacity threshold `I_c`. -/
def ibFeasibleSet {Θ : Type*} (I_XZ : Θ → ℝ) (I_c : ℝ) : Set Θ :=
  {θ | I_XZ θ ≤ I_c}

/-- Definitional unfolding of `ibFeasibleSet`. -/
theorem ibFeasibleSet_def {Θ : Type*} (I_XZ : Θ → ℝ) (I_c : ℝ) :
    ibFeasibleSet I_XZ I_c = {θ | I_XZ θ ≤ I_c} := by
  unfold ibFeasibleSet
  rfl

@[simp, grind =]
theorem mem_ibFeasibleSet_iff {Θ : Type*} (I_XZ : Θ → ℝ) (I_c : ℝ) (θ : Θ) :
    θ ∈ ibFeasibleSet I_XZ I_c ↔ I_XZ θ ≤ I_c := by
  unfold ibFeasibleSet
  rfl

/-- Enlarging the information capacity threshold `I_c` enlarges `ibFeasibleSet`. -/
theorem ibFeasibleSet_mono {Θ : Type*} (I_XZ : Θ → ℝ) {I_c₁ I_c₂ : ℝ} (h : I_c₁ ≤ I_c₂) :
    ibFeasibleSet I_XZ I_c₁ ⊆ ibFeasibleSet I_XZ I_c₂ := fun _ hθ ↦
  le_trans hθ h

/-- Unconstrained Information Bottleneck Lagrangian objective
$R_{\mathrm{IB}}(\theta) = I(Z_\theta; Y) - \beta\, I(X; Z_\theta)$. -/
def ibLagrangian {Θ : Type*} (I_ZY I_XZ : Θ → ℝ) (β : ℝ) (θ : Θ) : ℝ :=
  I_ZY θ - β * I_XZ θ

/-- Definitional unfolding of `ibLagrangian`. -/
theorem ibLagrangian_def {Θ : Type*} (I_ZY I_XZ : Θ → ℝ) (β : ℝ) (θ : Θ) :
    ibLagrangian I_ZY I_XZ β θ = I_ZY θ - β * I_XZ θ := by
  unfold ibLagrangian
  rfl

/-- Whenever `0 ≤ I_XZ θ`, the Information Bottleneck Lagrangian is antitone in `β`. -/
theorem ibLagrangian_antitone_beta {Θ : Type*} (I_ZY : Θ → ℝ) {I_XZ : Θ → ℝ} {θ : Θ}
    (hXZ : 0 ≤ I_XZ θ) {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    ibLagrangian I_ZY I_XZ β₂ θ ≤ ibLagrangian I_ZY I_XZ β₁ θ := by
  rw [ibLagrangian_def, ibLagrangian_def]
  linarith [mul_le_mul_of_nonneg_right hβ hXZ]

/-- **Everett / Lagrangian Sufficiency Theorem** for the Information Bottleneck objective: for
`0 ≤ β`, any unconstrained maximizer `θStar ∈ Θ` of `ibLagrangian I_ZY I_XZ β` maximizes `I_ZY`
over all `θ ∈ Θ` satisfying the capacity constraint `I_XZ θ ≤ I_XZ θStar`. -/
theorem isMaxOn_ibFeasibleSet_of_isMaxOn_ibLagrangian {α : Type*}
    {I_ZY I_XZ : α → ℝ} {β : ℝ} (hβ : 0 ≤ β) {Θ : Set α} {θStar : α}
    (hθStar : θStar ∈ Θ) (hmax : IsMaxOn (ibLagrangian I_ZY I_XZ β) Θ θStar) :
    θStar ∈ Θ ∩ ibFeasibleSet I_XZ (I_XZ θStar) ∧
      IsMaxOn I_ZY (Θ ∩ ibFeasibleSet I_XZ (I_XZ θStar)) θStar := by
  refine ⟨⟨hθStar, (mem_ibFeasibleSet_iff I_XZ (I_XZ θStar) θStar).mpr le_rfl⟩,
    fun θ ⟨hθ, hle⟩ ↦ ?_⟩
  have hlag : ibLagrangian I_ZY I_XZ β θ ≤ ibLagrangian I_ZY I_XZ β θStar := hmax hθ
  rw [ibLagrangian_def, ibLagrangian_def] at hlag
  rw [mem_ibFeasibleSet_iff] at hle
  change I_ZY θ ≤ I_ZY θStar
  linarith [mul_le_mul_of_nonneg_left hle hβ]

/-- **Weak Duality** for the constrained Information Bottleneck objective: for `0 ≤ β` and any
feasible parameter `θ ∈ ibFeasibleSet I_XZ I_c`, `I_ZY θ ≤ ibLagrangian I_ZY I_XZ β θ + β * I_c`.
-/
theorem ib_weak_duality {α : Type*} (I_ZY : α → ℝ) {I_XZ : α → ℝ} {β I_c : ℝ} (hβ : 0 ≤ β)
    {θ : α} (hθ : θ ∈ ibFeasibleSet I_XZ I_c) :
    I_ZY θ ≤ ibLagrangian I_ZY I_XZ β θ + β * I_c := by
  rw [ibLagrangian_def]
  rw [mem_ibFeasibleSet_iff] at hθ
  linarith [mul_le_mul_of_nonneg_left hθ hβ]

/-! ### Data Processing Inequalities for Encoders and Prefix Masking -/

/-- **Encoder Predictive Information Upper Bound**: post-processing input `X` by a measurable
encoder `p` cannot increase mutual information with target `Y`. -/
theorem mutualInfoRV_encoder_le {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {p : α → γ} (hp : Measurable p) :
    mutualInfoRV (p ∘ X) Y P ≤ mutualInfoRV X Y P :=
  mutualInfoRV_comp_le hX hY hp measurable_id

/-- Real-valued **Encoder Predictive Information Upper Bound** when `mutualInfoRV X Y P ≠ ⊤`. -/
theorem mutualInfoReal_encoder_le {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {p : α → γ} (hp : Measurable p) (hfin : mutualInfoRV X Y P ≠ ⊤) :
    mutualInfoReal (p ∘ X) Y P ≤ mutualInfoReal X Y P := by
  rw [mutualInfoReal_def, mutualInfoReal_def]
  exact ENNReal.toReal_mono hfin (mutualInfoRV_encoder_le hX hY hp)

/-- **Monotone Prefix-Masking Information Decay**: increasing the prefix mask length `k₁ ≤ k₂`
monotonically decreases mutual information `I(X; \mathcal{M}_k(X))`. -/
theorem mutualInfoRV_prefixMask_anti {Ω : Type*} [MeasurableSpace Ω] {L D : ℕ}
    {X : Ω → Matrix (Fin L) (Fin D) ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    mutualInfoRV X (Optimization.prefixMask k₂ ∘ X) P ≤
      mutualInfoRV X (Optimization.prefixMask k₁ ∘ X) P := by
  have hcomp :
      Optimization.prefixMask k₂ ∘ X =
        Optimization.prefixMask k₂ ∘ (Optimization.prefixMask k₁ ∘ X) := by
    funext ω
    simp [Optimization.prefixMask_comp_prefixMask, Nat.max_eq_left hk]
  rw [hcomp]
  exact mutualInfoRV_comp_le hX ((Optimization.measurable_prefixMask k₁).comp_aemeasurable hX)
    measurable_id (Optimization.measurable_prefixMask k₂)

/-- Real-valued **Monotone Prefix-Masking Information Decay** when
`mutualInfoRV X (Optimization.prefixMask k₁ ∘ X) P ≠ ⊤`. -/
theorem mutualInfoReal_prefixMask_anti {Ω : Type*} [MeasurableSpace Ω] {L D : ℕ}
    {X : Ω → Matrix (Fin L) (Fin D) ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hfin : mutualInfoRV X (Optimization.prefixMask k₁ ∘ X) P ≠ ⊤) :
    mutualInfoReal X (Optimization.prefixMask k₂ ∘ X) P ≤
      mutualInfoReal X (Optimization.prefixMask k₁ ∘ X) P := by
  rw [mutualInfoReal_def, mutualInfoReal_def]
  exact ENNReal.toReal_mono hfin (mutualInfoRV_prefixMask_anti hX hk)

/-- Prefix masking never increases mutual information with the unmasked input:
`I(X; \mathcal{M}_k(X)) ≤ I(X; X)`. -/
theorem mutualInfoRV_prefixMask_le_self {Ω : Type*} [MeasurableSpace Ω] {L D : ℕ}
    {X : Ω → Matrix (Fin L) (Fin D) ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (k : ℕ) :
    mutualInfoRV X (Optimization.prefixMask k ∘ X) P ≤ mutualInfoRV X X P :=
  mutualInfoRV_comp_le hX hX measurable_id (Optimization.measurable_prefixMask k)

/-- Real-valued bound `mutualInfoReal X (Optimization.prefixMask k ∘ X) P ≤ mutualInfoReal X X P`
when `mutualInfoRV X X P ≠ ⊤`. -/
theorem mutualInfoReal_prefixMask_le_self {Ω : Type*} [MeasurableSpace Ω] {L D : ℕ}
    {X : Ω → Matrix (Fin L) (Fin D) ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (k : ℕ) (hfin : mutualInfoRV X X P ≠ ⊤) :
    mutualInfoReal X (Optimization.prefixMask k ∘ X) P ≤ mutualInfoReal X X P := by
  rw [mutualInfoReal_def, mutualInfoReal_def]
  exact ENNReal.toReal_mono hfin (mutualInfoRV_prefixMask_le_self hX k)

/-- Masking `L ≤ k` steps annihilates the input matrix, reducing mutual information to zero. -/
theorem mutualInfoRV_prefixMask_eq_zero_of_le {Ω : Type*} [MeasurableSpace Ω] {L D : ℕ}
    {X : Ω → Matrix (Fin L) (Fin D) ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) {k : ℕ} (hk : L ≤ k) :
    mutualInfoRV X (Optimization.prefixMask k ∘ X) P = 0 := by
  have hconst :
      Optimization.prefixMask k ∘ X = fun _ ↦ (0 : Matrix (Fin L) (Fin D) ℝ) := by
    funext ω
    exact Optimization.prefixMask_eq_zero_of_le hk (X ω)
  rw [hconst, mutualInfoRV_eq_zero_iff_indepFun hX measurable_const.aemeasurable]
  exact indepFun_const_right X 0

/-- Real-valued mutual information vanishes when masking `L ≤ k` steps. -/
theorem mutualInfoReal_prefixMask_eq_zero_of_le {Ω : Type*} [MeasurableSpace Ω] {L D : ℕ}
    {X : Ω → Matrix (Fin L) (Fin D) ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) {k : ℕ} (hk : L ≤ k) :
    mutualInfoReal X (Optimization.prefixMask k ∘ X) P = 0 := by
  rw [mutualInfoReal_def, mutualInfoRV_prefixMask_eq_zero_of_le hX hk, ENNReal.toReal_zero]

/-- **Unconditional Masked-Representation Compression Bound (vs. Masked Input)**: encoding the
masked input `prefixMask k ∘ X` by any measurable map `p` cannot exceed `I(X; \mathcal{M}_k(X))`.
-/
theorem mutualInfoRV_comp_prefixMask_le_prefixMask {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {L D : ℕ} {X : Ω → Matrix (Fin L) (Fin D) ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    {p : Matrix (Fin L) (Fin D) ℝ → γ} (hp : Measurable p) (k : ℕ) :
    mutualInfoRV X (p ∘ Optimization.prefixMask k ∘ X) P ≤
      mutualInfoRV X (Optimization.prefixMask k ∘ X) P :=
  mutualInfoRV_comp_le hX ((Optimization.measurable_prefixMask k).comp_aemeasurable hX)
    measurable_id hp

/-- Real-valued **Unconditional Masked-Representation Compression Bound (vs. Masked Input)** when
`mutualInfoRV X (Optimization.prefixMask k ∘ X) P ≠ ⊤`. -/
theorem mutualInfoReal_comp_prefixMask_le_prefixMask {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {L D : ℕ} {X : Ω → Matrix (Fin L) (Fin D) ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    {p : Matrix (Fin L) (Fin D) ℝ → γ} (hp : Measurable p) (k : ℕ)
    (hfin : mutualInfoRV X (Optimization.prefixMask k ∘ X) P ≠ ⊤) :
    mutualInfoReal X (p ∘ Optimization.prefixMask k ∘ X) P ≤
      mutualInfoReal X (Optimization.prefixMask k ∘ X) P := by
  rw [mutualInfoReal_def, mutualInfoReal_def]
  exact ENNReal.toReal_mono hfin (mutualInfoRV_comp_prefixMask_le_prefixMask hX hp k)

private lemma mutualInfoRV_comp_comp_le {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {X : Ω → α} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    {m : α → β} (hm : Measurable m) {p : β → γ} (hp : Measurable p) :
    mutualInfoRV X (p ∘ m ∘ X) P ≤ mutualInfoRV (m ∘ X) (p ∘ m ∘ X) P := by
  let M : Ω → β := m ∘ X
  let Z : Ω → γ := p ∘ M
  have hM : AEMeasurable M P := hm.comp_aemeasurable hX
  have hZ : AEMeasurable Z P := hp.comp_aemeasurable hM
  let σ : Measure (α × γ) := P.map fun ω ↦ (X ω, Z ω)
  let π : Measure (α × γ) := (P.map X).prod (P.map Z)
  let f : α × γ → β × γ := Prod.map m id
  let μ : Measure (β × γ) := P.map fun ω ↦ (M ω, Z ω)
  let π' : Measure (β × γ) := (P.map M).prod (P.map Z)
  have hf : Measurable f := hm.prodMap measurable_id
  have hπ_map : π.map f = π' := by
    rw [show π = (P.map X).prod (P.map Z) from rfl, show f = Prod.map m id from rfl,
      ← Measure.map_prod_map _ _ hm measurable_id,
      AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hX, Measure.map_id]
  have hLHS : mutualInfoRV X Z P = klDiv σ π := by
    rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hX hZ,
      Measure.snd_map_prodMk₀ hX hZ]
  have hRHS : mutualInfoRV M Z P = klDiv μ π' := by
    rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hM hZ,
      Measure.snd_map_prodMk₀ hM hZ]
  change mutualInfoRV X Z P ≤ mutualInfoRV M Z P
  rw [hLHS, hRHS]
  by_cases htop : klDiv μ π' = ⊤
  · rw [htop]
    exact le_top
  have hac : μ ≪ π.map f := by
    rw [hπ_map]
    exact (klDiv_ne_top_iff.1 htop).1
  have hfit : klDiv (π.fitLaw f μ) π = klDiv μ π' := by
    rw [← hπ_map]
    exact TauCeti.klDiv_fitLaw hf hac
  rw [← hfit]
  suffices hσ_eq : σ = π.fitLaw f μ by rw [hσ_eq]
  have hfin_fit : IsFiniteMeasure (π.fitLaw f μ) := Measure.isFiniteMeasure_fitLaw hf
  refine Measure.ext_prod fun {s} {t} hs ht ↦ ?_
  have hσ_val : σ (s ×ˢ t) = ∫⁻ x in s, (m ⁻¹' (p ⁻¹' t)).indicator 1 x ∂(P.map X) := by
    have hpre : (fun ω ↦ (X ω, Z ω)) ⁻¹' (s ×ˢ t) = X ⁻¹' (s ∩ m ⁻¹' (p ⁻¹' t)) := by
      ext ω
      simp [M, Z]
    rw [Measure.map_apply_of_aemeasurable (hX.prodMk hZ) (hs.prod ht), hpre,
      ← Measure.map_apply_of_aemeasurable hX (hs.inter ((hp ht).preimage hm)),
      lintegral_indicator_one ((hp ht).preimage hm),
      Measure.restrict_apply ((hp ht).preimage hm), Set.inter_comm]
  have hμ_val : ∀ E : Set β, MeasurableSet E →
      μ (E ×ˢ t) = ∫⁻ y in E, (p ⁻¹' t).indicator 1 y ∂(P.map M) := fun E hE ↦ by
    have hpre : (fun ω ↦ (M ω, Z ω)) ⁻¹' (E ×ˢ t) = M ⁻¹' (E ∩ p ⁻¹' t) := by
      ext ω
      simp [Z]
    rw [Measure.map_apply_of_aemeasurable (hM.prodMk hZ) (hE.prod ht), hpre,
      ← Measure.map_apply_of_aemeasurable hM (hE.inter (hp ht)),
      lintegral_indicator_one (hp ht), Measure.restrict_apply (hp ht), Set.inter_comm]
  let g : β × γ → ℝ≥0∞ := μ.rnDeriv π'
  have hg_meas : Measurable g := Measure.measurable_rnDeriv μ π'
  let h : β → ℝ≥0∞ := fun y ↦ ∫⁻ z in t, g (y, z) ∂(P.map Z)
  have hh_meas : Measurable h := by
    have hmeas_rest : Measurable fun q : β × γ ↦ g q := hg_meas
    simpa [h] using hmeas_rest.lintegral_prod_right' (ν := (P.map Z).restrict t)
  have hh_ae : h =ᵐ[P.map M] (p ⁻¹' t).indicator 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hh_meas
      (measurable_const.indicator (hp ht)) fun E hE _ ↦ ?_
    rw [← hμ_val E hE]
    have hac' : μ ≪ π' := hπ_map ▸ hac
    have hfit_E : μ (E ×ˢ t) = ∫⁻ q in E ×ˢ t, g q ∂π' := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ π' hac']
      rw [withDensity_apply _ (hE.prod ht)]
    rw [hfit_E, ← Measure.prod_restrict E t,
      lintegral_prod (fun q : β × γ ↦ g q) hg_meas.aemeasurable]
  have hh_ae_X : (fun x ↦ h (m x)) =ᵐ[P.map X] (m ⁻¹' (p ⁻¹' t)).indicator 1 := by
    have hmapM : P.map M = (P.map X).map m :=
      (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hX).symm
    rw [hmapM] at hh_ae
    filter_upwards [ae_of_ae_map hm.aemeasurable hh_ae] with x hx
    by_cases hmx : m x ∈ p ⁻¹' t
    · have hx' : x ∈ m ⁻¹' (p ⁻¹' t) := hmx
      simpa [Set.indicator_of_mem hmx, Set.indicator_of_mem hx'] using hx
    · have hx' : x ∉ m ⁻¹' (p ⁻¹' t) := hmx
      simpa [Set.indicator_of_notMem hmx, Set.indicator_of_notMem hx'] using hx
  rw [hσ_val, Measure.fitLaw_def, withDensity_apply _ (hs.prod ht), hπ_map]
  have hcomp_meas : Measurable fun q : α × γ ↦ g (f q) := hg_meas.comp hf
  rw [← Measure.prod_restrict s t,
    lintegral_prod (fun q : α × γ ↦ g (f q)) hcomp_meas.aemeasurable]
  have hsub :
      (∫⁻ x in s, (∫⁻ z in t, g (f (x, z)) ∂(P.map Z)) ∂(P.map X)) =
        ∫⁻ x in s, h (m x) ∂(P.map X) := rfl
  rw [hsub]
  exact (lintegral_congr_ae (ae_restrict_of_ae hh_ae_X)).symm

/-- **Unconditional Masked-Representation Compression Bound (vs. Masked Encoder Input)**:
for any measurable encoder `p`,
`I(X; p(\mathcal{M}_k(X))) ≤ I(\mathcal{M}_k(X); p(\mathcal{M}_k(X)))`. -/
theorem mutualInfoRV_comp_prefixMask_le_masked_input {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {L D : ℕ} {X : Ω → Matrix (Fin L) (Fin D) ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    {p : Matrix (Fin L) (Fin D) ℝ → γ} (hp : Measurable p) (k : ℕ) :
    mutualInfoRV X (p ∘ Optimization.prefixMask k ∘ X) P ≤
      mutualInfoRV (Optimization.prefixMask k ∘ X) (p ∘ Optimization.prefixMask k ∘ X) P :=
  mutualInfoRV_comp_comp_le hX (Optimization.measurable_prefixMask k) hp

/-- **Repaired Section 4.1 Step 3 Inequality (Right-Factorization Form)**: if the masked encoder
`p ∘ \mathcal{M}_k` factors measurably through `p` via `p ∘ \mathcal{M}_k = h ∘ p`, then
`I(X; p(\mathcal{M}_k(X))) ≤ I(X; p(X))`. -/
theorem mutualInfoRV_comp_prefixMask_le_of_factor {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {L D : ℕ} {X : Ω → Matrix (Fin L) (Fin D) ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    {p : Matrix (Fin L) (Fin D) ℝ → γ} (hp : Measurable p) (k : ℕ)
    (hfac : ∃ h : γ → γ, Measurable h ∧ p ∘ Optimization.prefixMask k = h ∘ p) :
    mutualInfoRV X (p ∘ Optimization.prefixMask k ∘ X) P ≤ mutualInfoRV X (p ∘ X) P := by
  rcases hfac with ⟨h, hh, hEq⟩
  have hcomp : p ∘ Optimization.prefixMask k ∘ X = h ∘ (p ∘ X) := by
    funext ω
    exact congrFun hEq (X ω)
  rw [hcomp]
  exact mutualInfoRV_comp_le hX (hp.comp_aemeasurable hX) measurable_id hh

/-- Real-valued **Repaired Section 4.1 Step 3 Inequality (Right-Factorization Form)** when
`mutualInfoRV X (p ∘ X) P ≠ ⊤`. -/
theorem mutualInfoReal_comp_prefixMask_le_of_factor {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {L D : ℕ} {X : Ω → Matrix (Fin L) (Fin D) ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    {p : Matrix (Fin L) (Fin D) ℝ → γ} (hp : Measurable p) (k : ℕ)
    (hfac : ∃ h : γ → γ, Measurable h ∧ p ∘ Optimization.prefixMask k = h ∘ p)
    (hfin : mutualInfoRV X (p ∘ X) P ≠ ⊤) :
    mutualInfoReal X (p ∘ Optimization.prefixMask k ∘ X) P ≤ mutualInfoReal X (p ∘ X) P := by
  rw [mutualInfoReal_def, mutualInfoReal_def]
  exact ENNReal.toReal_mono hfin (mutualInfoRV_comp_prefixMask_le_of_factor hX hp k hfac)

/-- **Repaired Section 4.1 Step 3 Inequality (Lossless / Left-Invertible Encoder Form)**: if `p`
admits a measurable left inverse `g` (`g ∘ p = id`), then
`I(X; p(\mathcal{M}_k(X))) ≤ I(X; p(X))`. -/
theorem mutualInfoRV_comp_prefixMask_le_of_leftInverse {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {L D : ℕ} {X : Ω → Matrix (Fin L) (Fin D) ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    {p : Matrix (Fin L) (Fin D) ℝ → γ} (hp : Measurable p) (k : ℕ)
    (hinv : ∃ g : γ → Matrix (Fin L) (Fin D) ℝ, Measurable g ∧ g ∘ p = id) :
    mutualInfoRV X (p ∘ Optimization.prefixMask k ∘ X) P ≤ mutualInfoRV X (p ∘ X) P := by
  rcases hinv with ⟨g, hg, hgp⟩
  refine mutualInfoRV_comp_prefixMask_le_of_factor hX hp k
    ⟨p ∘ Optimization.prefixMask k ∘ g,
      hp.comp ((Optimization.measurable_prefixMask k).comp hg), ?_⟩
  funext M
  change p (Optimization.prefixMask k M) = p (Optimization.prefixMask k ((g ∘ p) M))
  rw [hgp, id_eq]

/-- Real-valued **Repaired Section 4.1 Step 3 Inequality (Lossless / Left-Invertible Encoder
Form)** when `mutualInfoRV X (p ∘ X) P ≠ ⊤`. -/
theorem mutualInfoReal_comp_prefixMask_le_of_leftInverse {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {L D : ℕ} {X : Ω → Matrix (Fin L) (Fin D) ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    {p : Matrix (Fin L) (Fin D) ℝ → γ} (hp : Measurable p) (k : ℕ)
    (hinv : ∃ g : γ → Matrix (Fin L) (Fin D) ℝ, Measurable g ∧ g ∘ p = id)
    (hfin : mutualInfoRV X (p ∘ X) P ≠ ⊤) :
    mutualInfoReal X (p ∘ Optimization.prefixMask k ∘ X) P ≤ mutualInfoReal X (p ∘ X) P := by
  rw [mutualInfoReal_def, mutualInfoReal_def]
  exact ENNReal.toReal_mono hfin (mutualInfoRV_comp_prefixMask_le_of_leftInverse hX hp k hinv)

/-! ### Intended-Domain Witness and Step 3 Non-Injective Counterexample -/

private lemma mutualInfoRV_comp_eq_of_leftInverse {Ω α β α' β' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace α'] [MeasurableSpace β']
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    {f : α → α'} (hf : Measurable f) {g : α' → α} (hg : Measurable g) (hgf : g ∘ f = id)
    {h : β → β'} (hh : Measurable h) {k : β' → β} (hk : Measurable k) (hkh : k ∘ h = id) :
    mutualInfoRV (f ∘ U) (h ∘ V) P = mutualInfoRV U V P := by
  refine le_antisymm (mutualInfoRV_comp_le hU hV hf hh) ?_
  have hU' : g ∘ (f ∘ U) = U := by
    funext ω
    exact congrFun hgf (U ω)
  have hV' : k ∘ (h ∘ V) = V := by
    funext ω
    exact congrFun hkh (V ω)
  conv_lhs => rw [← hU', ← hV']
  exact mutualInfoRV_comp_le (hf.comp_aemeasurable hU) (hh.comp_aemeasurable hV) hg hk

private lemma mutualInfoReal_id_comp_eq_sum {Ω γ : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → γ) (hf : Measurable f) :
    mutualInfoReal id f P = ∑ y : γ, Real.negMulLog ((P.map f).real {y}) := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [mutualInfoReal_comm measurable_id.aemeasurable hf.aemeasurable, mutualInfoReal_def,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hf.aemeasurable measurable_id.aemeasurable,
    show condEntropyRVReal f id P = condEntropyRVReal (f ∘ id) id P from rfl,
    condEntropyRVReal_comp_self hf measurable_id.aemeasurable, sub_zero,
    shannonEntropyRVReal_def, shannonEntropyReal_def]

private def witnessBoolPairMatrix (b : Bool × Bool) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if (if i.1 = 0 then b.1 else b.2) then 1 else 0

private lemma measurable_witnessBoolPairMatrix : Measurable witnessBoolPairMatrix :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

private def witnessBoolPairLeftInv (M : Matrix (Fin 2) (Fin 1) ℝ) : Bool × Bool :=
  (if M 0 0 = 1 then true else false, if M 1 0 = 1 then true else false)

private lemma measurable_witnessBoolPairLeftInv : Measurable witnessBoolPairLeftInv := by
  refine Measurable.prodMk ?_ ?_ <;>
    exact Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage (by fun_prop))
      measurable_const measurable_const

private lemma witnessBoolPairLeftInv_comp :
    witnessBoolPairLeftInv ∘ witnessBoolPairMatrix = id := by
  ext ⟨b₁, b₂⟩ <;> cases b₁ <;> cases b₂ <;>
    simp [witnessBoolPairLeftInv, witnessBoolPairMatrix]

private def witnessSingleRowMatrix (b : Bool) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i.1 = 0 then 0 else if b then 1 else 0

private lemma measurable_witnessSingleRowMatrix : Measurable witnessSingleRowMatrix :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

private def witnessSingleRowLeftInv (M : Matrix (Fin 2) (Fin 1) ℝ) : Bool :=
  if M 1 0 = 1 then true else false

private lemma measurable_witnessSingleRowLeftInv : Measurable witnessSingleRowLeftInv :=
  Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage (by fun_prop))
    measurable_const measurable_const

private lemma witnessSingleRowLeftInv_comp :
    witnessSingleRowLeftInv ∘ witnessSingleRowMatrix = id := by
  ext b
  cases b <;> simp [witnessSingleRowLeftInv, witnessSingleRowMatrix]

private lemma prefixMask_one_comp_witnessBoolPairMatrix :
    Optimization.prefixMask 1 ∘ witnessBoolPairMatrix = witnessSingleRowMatrix ∘ Prod.snd := by
  funext ⟨b₁, b₂⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessBoolPairMatrix, witnessSingleRowMatrix]

private lemma uniformBoolPair_map_real_singleton {γ : Type*} [DecidableEq γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] (f : Bool × Bool → γ) (hf : Measurable f)
    (y : γ) :
    ((uniformBoolMeasure.prod uniformBoolMeasure).map f).real {y} =
      ∑ b : Bool × Bool, if f b = y then (1 / 4 : ℝ) else 0 := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  have hP_sing : ∀ b : Bool × Bool, P.real {b} = 1 / 4 := fun ⟨b₁, b₂⟩ ↦ by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
      uniformBoolMeasure_singleton, uniformBoolMeasure_singleton, ENNReal.toReal_mul,
      ENNReal.toReal_inv]
    norm_num
  have hpre : f ⁻¹' {y} =
      ((Finset.univ.filter (fun b : Bool × Bool ↦ f b = y) : Finset (Bool × Bool)) :
        Set (Bool × Bool)) := by
    ext b
    simp
  rw [Measure.real, Measure.map_apply hf (measurableSet_singleton y), hpre,
    ← MeasureTheory.sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ MeasureTheory.measure_ne_top P _, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs
  · exact hP_sing b
  · rfl

private lemma mutualInfoReal_uniformBoolPair_snd :
    mutualInfoReal id Prod.snd (uniformBoolMeasure.prod uniformBoolMeasure) = Real.log 2 := by
  rw [mutualInfoReal_id_comp_eq_sum _ Prod.snd measurable_snd]
  simp_rw [uniformBoolPair_map_real_singleton Prod.snd measurable_snd]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Real.negMulLog]
  norm_num
  rw [one_div, Real.log_inv]
  ring

/-- **Intended-Domain Witness**: for the uniform product distribution on `Bool × Bool` embedded into
`Matrix (Fin 2) (Fin 1) ℝ`, applying `prefixMask 1` strictly compresses mutual information while
preserving strictly positive mutual information:
`0 < mutualInfoReal X (Optimization.prefixMask 1 ∘ X) P < mutualInfoReal X X P`. -/
theorem exists_ib_prefixMask_witness :
    ∃ (X : Bool × Bool → Matrix (Fin 2) (Fin 1) ℝ)
      (P : Measure (Bool × Bool)),
      IsProbabilityMeasure P ∧
      Measurable X ∧
      mutualInfoRV X (Optimization.prefixMask 1 ∘ X) P ≠ ⊤ ∧
      mutualInfoRV X X P ≠ ⊤ ∧
      0 < mutualInfoReal X (Optimization.prefixMask 1 ∘ X) P ∧
      mutualInfoReal X (Optimization.prefixMask 1 ∘ X) P < mutualInfoReal X X P := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let X : Bool × Bool → Matrix (Fin 2) (Fin 1) ℝ := witnessBoolPairMatrix
  have hX : Measurable X := measurable_witnessBoolPairMatrix
  have h_mask_rv :
      mutualInfoRV X (Optimization.prefixMask 1 ∘ X) P = mutualInfoRV id Prod.snd P := by
    rw [prefixMask_one_comp_witnessBoolPairMatrix,
      show (X : Bool × Bool → Matrix (Fin 2) (Fin 1) ℝ) = X ∘ id from rfl]
    exact mutualInfoRV_comp_eq_of_leftInverse measurable_id.aemeasurable
      measurable_snd.aemeasurable hX measurable_witnessBoolPairLeftInv
      witnessBoolPairLeftInv_comp measurable_witnessSingleRowMatrix
      measurable_witnessSingleRowLeftInv witnessSingleRowLeftInv_comp
  have h_self_rv : mutualInfoRV X X P = mutualInfoRV id id P := by
    rw [show (X : Bool × Bool → Matrix (Fin 2) (Fin 1) ℝ) = X ∘ id from rfl]
    exact mutualInfoRV_comp_eq_of_leftInverse measurable_id.aemeasurable
      measurable_id.aemeasurable hX measurable_witnessBoolPairLeftInv
      witnessBoolPairLeftInv_comp hX measurable_witnessBoolPairLeftInv
      witnessBoolPairLeftInv_comp
  have h_mask_fin : mutualInfoRV X (Optimization.prefixMask 1 ∘ X) P ≠ ⊤ := by
    rw [h_mask_rv]
    exact mutualInfoRV_ne_top_of_fintype id Prod.snd P
  have h_self_fin : mutualInfoRV X X P ≠ ⊤ := by
    rw [h_self_rv]
    exact mutualInfoRV_ne_top_of_fintype id id P
  have h_mask_real : mutualInfoReal X (Optimization.prefixMask 1 ∘ X) P = Real.log 2 := by
    rw [mutualInfoReal_def, h_mask_rv, ← mutualInfoReal_def]
    exact mutualInfoReal_uniformBoolPair_snd
  have h_self_real : mutualInfoReal X X P = 2 * Real.log 2 := by
    rw [mutualInfoReal_def, h_self_rv, ← mutualInfoReal_def,
      mutualInfoReal_id_comp_eq_sum P id measurable_id]
    dsimp only [P]
    simp_rw [uniformBoolPair_map_real_singleton id measurable_id]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, id_eq, Real.negMulLog]
    norm_num
    rw [one_div, Real.log_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨X, P, inferInstance, hX, h_mask_fin, h_self_fin, ?_, ?_⟩
  · rw [h_mask_real]
    exact hlog2
  · rw [h_mask_real, h_self_real]
    linarith

/-- **Section 4.1 Step 3 Counterexample for Non-Injective Encoders**: without structural
hypotheses (such as right-factorization or left-invertibility), a measurable encoder `p` can satisfy
`mutualInfoReal X (p ∘ X) P < mutualInfoReal X (p ∘ Optimization.prefixMask 1 ∘ X) P`. -/
theorem exists_encoder_prefixMask_mutualInfo_gt :
    ∃ (X : Bool × Bool → Matrix (Fin 2) (Fin 1) ℝ)
      (P : Measure (Bool × Bool))
      (p : Matrix (Fin 2) (Fin 1) ℝ → Bool),
      IsProbabilityMeasure P ∧
      Measurable X ∧
      Measurable p ∧
      mutualInfoRV X (p ∘ X) P ≠ ⊤ ∧
      mutualInfoRV X (p ∘ Optimization.prefixMask 1 ∘ X) P ≠ ⊤ ∧
      mutualInfoReal X (p ∘ X) P < mutualInfoReal X (p ∘ Optimization.prefixMask 1 ∘ X) P := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let X : Bool × Bool → Matrix (Fin 2) (Fin 1) ℝ := witnessBoolPairMatrix
  let p : Matrix (Fin 2) (Fin 1) ℝ → Bool :=
    fun M ↦ if M 0 0 = 0 ∧ M 1 0 = 1 then true else false
  have hX : Measurable X := measurable_witnessBoolPairMatrix
  have hp : Measurable p := by
    have hset : MeasurableSet {M : Matrix (Fin 2) (Fin 1) ℝ | M 0 0 = 0 ∧ M 1 0 = 1} :=
      ((measurableSet_singleton (0 : ℝ)).preimage (by fun_prop)).inter
        ((measurableSet_singleton (1 : ℝ)).preimage (by fun_prop))
    exact Measurable.ite hset measurable_const measurable_const
  let f₀ : Bool × Bool → Bool := fun b ↦ if !b.1 && b.2 then true else false
  have hf₀ : Measurable f₀ := fun _ _ ↦ (Set.toFinite _).measurableSet
  have hpX : p ∘ X = f₀ := by
    funext ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> simp [p, X, witnessBoolPairMatrix, f₀]
  have hpMX : p ∘ Optimization.prefixMask 1 ∘ X = Prod.snd := by
    funext ⟨b₁, b₂⟩
    cases b₁ <;> cases b₂ <;> simp [p, X, witnessBoolPairMatrix]
  have h_unmasked_rv : mutualInfoRV X (p ∘ X) P = mutualInfoRV id f₀ P := by
    rw [hpX, show (X : Bool × Bool → Matrix (Fin 2) (Fin 1) ℝ) = X ∘ id from rfl,
      show f₀ = id ∘ f₀ from rfl]
    exact mutualInfoRV_comp_eq_of_leftInverse measurable_id.aemeasurable hf₀.aemeasurable
      hX measurable_witnessBoolPairLeftInv witnessBoolPairLeftInv_comp
      measurable_id measurable_id rfl
  have h_masked_rv :
      mutualInfoRV X (p ∘ Optimization.prefixMask 1 ∘ X) P = mutualInfoRV id Prod.snd P := by
    rw [hpMX, show (X : Bool × Bool → Matrix (Fin 2) (Fin 1) ℝ) = X ∘ id from rfl,
      show Prod.snd = id ∘ Prod.snd from rfl]
    exact mutualInfoRV_comp_eq_of_leftInverse measurable_id.aemeasurable
      measurable_snd.aemeasurable hX measurable_witnessBoolPairLeftInv
      witnessBoolPairLeftInv_comp measurable_id measurable_id rfl
  have h_unmasked_fin : mutualInfoRV X (p ∘ X) P ≠ ⊤ := by
    rw [h_unmasked_rv]
    exact mutualInfoRV_ne_top_of_fintype id f₀ P
  have h_masked_fin : mutualInfoRV X (p ∘ Optimization.prefixMask 1 ∘ X) P ≠ ⊤ := by
    rw [h_masked_rv]
    exact mutualInfoRV_ne_top_of_fintype id Prod.snd P
  have h_masked_real :
      mutualInfoReal X (p ∘ Optimization.prefixMask 1 ∘ X) P = Real.log 2 := by
    rw [mutualInfoReal_def, h_masked_rv, ← mutualInfoReal_def]
    exact mutualInfoReal_uniformBoolPair_snd
  have h_unmasked_real :
      mutualInfoReal X (p ∘ X) P =
        -(1 / 4 : ℝ) * Real.log (1 / 4) - (3 / 4 : ℝ) * Real.log (3 / 4) := by
    rw [mutualInfoReal_def, h_unmasked_rv, ← mutualInfoReal_def,
      mutualInfoReal_id_comp_eq_sum P f₀ hf₀]
    dsimp only [P]
    simp_rw [uniformBoolPair_map_real_singleton f₀ hf₀]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, f₀, Real.negMulLog]
    norm_num
    ring
  refine ⟨X, P, p, inferInstance, hX, hp, h_unmasked_fin, h_masked_fin, ?_⟩
  rw [h_unmasked_real, h_masked_real]
  have hlog_pow : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog_pow
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv,
    Real.log_div (by norm_num) (by norm_num), hlog4]
  push_cast at hlog_pow
  linarith

end Papers.arxiv_2510_19980.InformationTheory

end
