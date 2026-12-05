module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Prystawski, Dilip Arumugam, Noah D.
   Goodman, "Lossy communication constrains iterated learning", arXiv:2511.18220 (v1),
   https://arxiv.org/abs/2511.18220. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.InformationTheory.KullbackLeibler.GibbsVariational
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.Conditional
public import TauCeti.InformationTheory.KullbackLeibler.Variational

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Base-2 Information-Theoretic Definitions, Chain Rules, and Golden Formula

Base-2 Kullback–Leibler and Jeffreys divergences, mutual and conditional mutual information,
Shannon and conditional entropy, finite-horizon chain rules, and the Golden formula from Section 2.1
and Appendix A.1 of Prystawski, Arumugam, and Goodman, *"Lossy communication constrains iterated
learning"* (`arXiv:2511.18220v1`), formalized under standard Lean axioms.

## Main declarations

- **Base-2 divergences and mutual information**: `klDivBits`, `klDivBitsReal`,
  `jeffreysDivBits`, `jeffreysDivBitsReal`, `emutualInfoBits`, `mutualInfoBits`,
  `emutualInfoBitsRV`, `mutualInfoBitsRV`, `econdMutualInfoBitsRV`, `condMutualInfoBitsRV`,
  `entropyBitsRV`, `condEntropyBitsRV`.
- **Chain rules and Golden formula**: `emutualInfoBitsRV_prod_right_eq_add`,
  `econdMutualInfoBitsRV_prod_right_eq_add`, `prefixTuple`, `emutualInfoBitsRV_pi_fin_eq_sum`,
  `econdMutualInfoBitsRV_pi_fin_eq_sum`, `mutualInfoBitsRV_pi_fin_eq_sum`,
  `condMutualInfoBitsRV_pi_fin_eq_sum`, `klDivBits_fst_prod_eq_mutualInfoBits_add`,
  `mutualInfoBits_eq_klDivBitsReal_sub`, `emutualInfoBits_eq_iInf_klDivBits`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Function ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2511_18220

/-! ### 1. Base-2 Divergences, Entropy, and Mutual Information -/

section BaseTwoInformationTheory

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma log_two_ne_zero : Real.log 2 ≠ 0 := log_two_pos.ne'

private lemma ofReal_log_two_ne_zero : ENNReal.ofReal (Real.log 2) ≠ 0 :=
  (ENNReal.ofReal_pos.mpr log_two_pos).ne'

private lemma ofReal_log_two_ne_top : ENNReal.ofReal (Real.log 2) ≠ ∞ :=
  ENNReal.ofReal_ne_top

private lemma toReal_ofReal_log_two : (ENNReal.ofReal (Real.log 2)).toReal = Real.log 2 :=
  ENNReal.toReal_ofReal log_two_pos.le

/-- Extended base-2 KL divergence $D_{\mathrm{KL},2}(\mu \Vert \nu) \in [0, \infty]$. -/
@[expose] def klDivBits {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ≥0∞ :=
  InformationTheory.klDiv μ ν / ENNReal.ofReal (Real.log 2)

theorem klDivBits_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    klDivBits μ ν = InformationTheory.klDiv μ ν / ENNReal.ofReal (Real.log 2) := rfl

/-- Real-valued base-2 KL divergence $D_{\mathrm{KL},2}(\mu \Vert \nu)_{\mathbb{R}}$. -/
@[expose] def klDivBitsReal {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  (InformationTheory.klDiv μ ν).toReal / Real.log 2

theorem klDivBitsReal_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    klDivBitsReal μ ν = (InformationTheory.klDiv μ ν).toReal / Real.log 2 := rfl

@[simp] theorem toReal_klDivBits {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    (klDivBits μ ν).toReal = klDivBitsReal μ ν := by
  rw [klDivBits_def, klDivBitsReal_def, ENNReal.toReal_div, toReal_ofReal_log_two]

@[simp] theorem klDivBits_self {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] :
    klDivBits μ μ = 0 := by
  simp [klDivBits_def]

@[simp] theorem klDivBitsReal_self {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] : klDivBitsReal μ μ = 0 := by
  simp [klDivBitsReal_def]

theorem klDivBitsReal_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ klDivBitsReal μ ν :=
  div_nonneg ENNReal.toReal_nonneg log_two_pos.le

theorem klDivBits_eq_top_of_not_ac {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h : ¬ μ ≪ ν) : klDivBits μ ν = ∞ := by
  rw [klDivBits_def, InformationTheory.klDiv_of_not_ac h, ENNReal.div_eq_top]
  exact Or.inr ⟨rfl, ofReal_log_two_ne_top⟩

/-- Extended base-2 Jeffreys divergence $D_{\mathrm{J},2}(\mu \Vert \nu) \in [0, \infty]$. -/
@[expose] def jeffreysDivBits {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ≥0∞ :=
  InformationTheory.jeffreysDiv μ ν / ENNReal.ofReal (Real.log 2)

theorem jeffreysDivBits_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    jeffreysDivBits μ ν =
      InformationTheory.jeffreysDiv μ ν / ENNReal.ofReal (Real.log 2) := rfl

/-- Real-valued base-2 Jeffreys divergence $D_{\mathrm{J},2}(\mu \Vert \nu)_{\mathbb{R}}$. -/
@[expose] def jeffreysDivBitsReal {α : Type*} [MeasurableSpace α] (μ ν : Measure α) : ℝ :=
  (InformationTheory.jeffreysDiv μ ν).toReal / Real.log 2

theorem jeffreysDivBitsReal_def {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    jeffreysDivBitsReal μ ν = (InformationTheory.jeffreysDiv μ ν).toReal / Real.log 2 := rfl

@[simp] theorem toReal_jeffreysDivBits {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    (jeffreysDivBits μ ν).toReal = jeffreysDivBitsReal μ ν := by
  rw [jeffreysDivBits_def, jeffreysDivBitsReal_def, ENNReal.toReal_div, toReal_ofReal_log_two]

theorem jeffreysDivBits_eq_add {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    jeffreysDivBits μ ν = klDivBits μ ν + klDivBits ν μ := by
  rw [jeffreysDivBits_def, InformationTheory.jeffreysDiv_def, ENNReal.add_div,
    klDivBits_def, klDivBits_def]

theorem jeffreysDivBitsReal_eq_add {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (h1 : InformationTheory.klDiv μ ν ≠ ∞) (h2 : InformationTheory.klDiv ν μ ≠ ∞) :
    jeffreysDivBitsReal μ ν = klDivBitsReal μ ν + klDivBitsReal ν μ := by
  rw [jeffreysDivBitsReal_def, InformationTheory.jeffreysDiv_def,
    ENNReal.toReal_add h1 h2, add_div, klDivBitsReal_def, klDivBitsReal_def]

theorem jeffreysDivBits_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    jeffreysDivBits μ ν = jeffreysDivBits ν μ := by
  rw [jeffreysDivBits_def, InformationTheory.jeffreysDiv_comm, ← jeffreysDivBits_def]

theorem jeffreysDivBitsReal_comm {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    jeffreysDivBitsReal μ ν = jeffreysDivBitsReal ν μ := by
  rw [jeffreysDivBitsReal_def, InformationTheory.jeffreysDiv_comm, ← jeffreysDivBitsReal_def]

@[simp] theorem jeffreysDivBits_self {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] : jeffreysDivBits μ μ = 0 := by
  simp [jeffreysDivBits_def]

@[simp] theorem jeffreysDivBitsReal_self {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SigmaFinite μ] : jeffreysDivBitsReal μ μ = 0 := by
  simp [jeffreysDivBitsReal_def]

theorem jeffreysDivBitsReal_nonneg {α : Type*} [MeasurableSpace α] (μ ν : Measure α) :
    0 ≤ jeffreysDivBitsReal μ ν :=
  div_nonneg ENNReal.toReal_nonneg log_two_pos.le

/-- Extended base-2 mutual information $\mathbb{I}_2(\rho) \in [0, \infty]$. -/
@[expose] def emutualInfoBits {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) : ℝ≥0∞ :=
  InformationTheory.mutualInfo ρ / ENNReal.ofReal (Real.log 2)

theorem emutualInfoBits_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) :
    emutualInfoBits ρ = InformationTheory.mutualInfo ρ / ENNReal.ofReal (Real.log 2) := rfl

/-- Real-valued base-2 mutual information $\mathbb{I}_2(\rho)_{\mathbb{R}}$. -/
@[expose] def mutualInfoBits {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) : ℝ :=
  (InformationTheory.mutualInfo ρ).toReal / Real.log 2

theorem mutualInfoBits_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) :
    mutualInfoBits ρ = (InformationTheory.mutualInfo ρ).toReal / Real.log 2 := rfl

/-- Extended base-2 mutual information $\mathbb{I}_2(X; Y) \in [0, \infty]$. -/
@[expose] def emutualInfoBitsRV {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ≥0∞ :=
  InformationTheory.mutualInfoRV X Y P / ENNReal.ofReal (Real.log 2)

theorem emutualInfoBitsRV_def {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    emutualInfoBitsRV X Y P =
      InformationTheory.mutualInfoRV X Y P / ENNReal.ofReal (Real.log 2) := rfl

/-- Real-valued base-2 mutual information $\mathbb{I}_2(X; Y) \in \mathbb{R}$. -/
@[expose] def mutualInfoBitsRV {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  (InformationTheory.mutualInfoRV X Y P).toReal / Real.log 2

theorem mutualInfoBitsRV_def {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    mutualInfoBitsRV X Y P = (InformationTheory.mutualInfoRV X Y P).toReal / Real.log 2 := rfl

/-- Extended base-2 conditional mutual information $\mathbb{I}_2(X; Y \mid Z) \in [0, \infty]$. -/
@[expose] def econdMutualInfoBitsRV {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ≥0∞ :=
  InformationTheory.condMutualInfoRV X Y Z P / ENNReal.ofReal (Real.log 2)

theorem econdMutualInfoBitsRV_def {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    econdMutualInfoBitsRV X Y Z P =
      InformationTheory.condMutualInfoRV X Y Z P / ENNReal.ofReal (Real.log 2) := rfl

/-- Real-valued base-2 conditional mutual information $\mathbb{I}_2(X; Y \mid Z)$. -/
@[expose] def condMutualInfoBitsRV {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ :=
  (InformationTheory.condMutualInfoRV X Y Z P).toReal / Real.log 2

theorem condMutualInfoBitsRV_def {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    condMutualInfoBitsRV X Y Z P =
      (InformationTheory.condMutualInfoRV X Y Z P).toReal / Real.log 2 := rfl

@[simp] theorem toReal_emutualInfoBitsRV {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    (emutualInfoBitsRV X Y P).toReal = mutualInfoBitsRV X Y P := by
  rw [emutualInfoBitsRV_def, mutualInfoBitsRV_def, ENNReal.toReal_div, toReal_ofReal_log_two]

@[simp] theorem toReal_econdMutualInfoBitsRV {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ] (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) (P : Measure Ω) [IsFiniteMeasure P] :
    (econdMutualInfoBitsRV X Y Z P).toReal = condMutualInfoBitsRV X Y Z P := by
  rw [econdMutualInfoBitsRV_def, condMutualInfoBitsRV_def, ENNReal.toReal_div,
    toReal_ofReal_log_two]

theorem mutualInfoBitsRV_nonneg {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    0 ≤ mutualInfoBitsRV X Y P :=
  div_nonneg ENNReal.toReal_nonneg log_two_pos.le

theorem condMutualInfoBitsRV_nonneg {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    0 ≤ condMutualInfoBitsRV X Y Z P :=
  div_nonneg ENNReal.toReal_nonneg log_two_pos.le

theorem emutualInfoBitsRV_comm {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    emutualInfoBitsRV X Y P = emutualInfoBitsRV Y X P := by
  rw [emutualInfoBitsRV_def, InformationTheory.mutualInfoRV_comm hX hY, ← emutualInfoBitsRV_def]

theorem mutualInfoBitsRV_comm {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoBitsRV X Y P = mutualInfoBitsRV Y X P := by
  rw [mutualInfoBitsRV_def, InformationTheory.mutualInfoRV_comm hX hY, ← mutualInfoBitsRV_def]

theorem econdMutualInfoBitsRV_comm {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    econdMutualInfoBitsRV X Y Z P = econdMutualInfoBitsRV Y X Z P := by
  rw [econdMutualInfoBitsRV_def, InformationTheory.condMutualInfoRV_comm hX hY hZ,
    ← econdMutualInfoBitsRV_def]

theorem condMutualInfoBitsRV_comm {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoBitsRV X Y Z P = condMutualInfoBitsRV Y X Z P := by
  rw [condMutualInfoBitsRV_def, InformationTheory.condMutualInfoRV_comm hX hY hZ,
    ← condMutualInfoBitsRV_def]

theorem emutualInfoBitsRV_eq_zero_iff_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    emutualInfoBitsRV X Y P = 0 ↔ X ⟂ᵢ[P] Y := by
  rw [emutualInfoBitsRV_def, ENNReal.div_eq_zero_iff, or_iff_left ofReal_log_two_ne_top,
    InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hX hY]

theorem mutualInfoBitsRV_eq_zero_iff_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : Ω → α} {Y : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hfin : InformationTheory.mutualInfoRV X Y P ≠ ∞) :
    mutualInfoBitsRV X Y P = 0 ↔ X ⟂ᵢ[P] Y := by
  rw [mutualInfoBitsRV_def, div_eq_zero_iff, or_iff_left log_two_ne_zero,
    ENNReal.toReal_eq_zero_iff, or_iff_left hfin,
    InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hX hY]

/-- Mutual information $I_P(X; Y)$ is finite whenever $X$ takes values in a finite space,
even when $Y$ takes values in an arbitrary standard Borel space. -/
theorem mutualInfoRV_ne_top_of_finite_left {Ω α β : Type*} [MeasurableSpace Ω]
    [Finite α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    InformationTheory.mutualInfoRV X Y P ≠ ∞ := by
  let _ : Fintype α := Fintype.ofFinite α
  have hle1 : InformationTheory.mutualInfoRV X Y P ≤
      InformationTheory.mutualInfoRV X (fun ω ↦ (Y ω, ())) P := by
    rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
    have hmap : (P.map fun ω ↦ (X ω, Y ω)) =
        (P.map fun ω ↦ (X ω, (Y ω, ()))).map (Prod.map id Prod.fst) := by
      rw [AEMeasurable.map_map_of_aemeasurable
        (measurable_id.prodMap measurable_fst).aemeasurable
        (hX.prodMk (hY.prodMk aemeasurable_const))]
      rfl
    rw [hmap]
    exact InformationTheory.mutualInfo_map_prodMap_le _ measurable_id measurable_fst
  have hchain := InformationTheory.mutualInfoRV_prod_right_eq_add hX hY
    (aemeasurable_const (b := ()))
  have hconst : InformationTheory.mutualInfoRV X (fun _ : Ω ↦ ()) P = 0 :=
    (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hX aemeasurable_const).2
      (ProbabilityTheory.indepFun_const_right X ())
  rw [hconst, zero_add] at hchain
  have hbound : InformationTheory.condMutualInfoRV X Y (fun _ : Ω ↦ ()) P ≤
      ENNReal.ofReal (InformationTheory.shannonEntropyRVReal X P) :=
    InformationTheory.condMutualInfoRV_le_ofReal_shannonEntropyRVReal hX hY aemeasurable_const
  rw [hchain] at hle1
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle1.trans hbound)

/-- Conditional mutual information $I_P(X; Y \mid Z)$ is finite whenever $X$ takes values in a
finite space and $Y, Z$ are standard Borel. -/
theorem condMutualInfoRV_ne_top_of_finite_left {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Finite α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    InformationTheory.condMutualInfoRV X Y Z P ≠ ∞ := by
  let _ : Fintype α := Fintype.ofFinite α
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (InformationTheory.condMutualInfoRV_le_ofReal_shannonEntropyRVReal hX hY hZ)

/-- Base-2 Shannon entropy $\mathbb{H}_2(X) = H_{P,\mathbb{R}}(X) / \ln 2$. -/
@[expose] def entropyBitsRV {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    (X : Ω → α) (P : Measure Ω) : ℝ :=
  InformationTheory.shannonEntropyRVReal X P / Real.log 2

theorem entropyBitsRV_def {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    (X : Ω → α) (P : Measure Ω) :
    entropyBitsRV X P = InformationTheory.shannonEntropyRVReal X P / Real.log 2 := rfl

/-- Base-2 conditional Shannon entropy
$\mathbb{H}_2(X \mid Y) = H_{P,\mathbb{R}}(X \mid Y) / \ln 2$. -/
@[expose] def condEntropyBitsRV {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) : ℝ :=
  InformationTheory.condEntropyRVReal X Y P / Real.log 2

theorem condEntropyBitsRV_def {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    [Fintype β] [MeasurableSpace β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω) :
    condEntropyBitsRV X Y P = InformationTheory.condEntropyRVReal X Y P / Real.log 2 := rfl

theorem entropyBitsRV_nonneg {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α]
    (X : Ω → α) (P : Measure Ω) [IsProbabilityMeasure P] :
    0 ≤ entropyBitsRV X P := by
  rw [entropyBitsRV_def, InformationTheory.shannonEntropyRVReal_def]
  exact div_nonneg (InformationTheory.shannonEntropyReal_nonneg _) log_two_pos.le

theorem condEntropyBitsRV_nonneg {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (X : Ω → α) (Y : Ω → β) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    0 ≤ condEntropyBitsRV X Y P :=
  div_nonneg (InformationTheory.condEntropyRVReal_nonneg X Y P) log_two_pos.le

theorem entropyBitsRV_eq_logb_card_of_uniform {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {X : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hunif : ∀ x : α, (P.map X) {x} = (Fintype.card α : ℝ≥0∞)⁻¹) :
    entropyBitsRV X P = Real.logb 2 (Fintype.card α) := by
  rw [entropyBitsRV_def, InformationTheory.shannonEntropyRVReal_def,
    (InformationTheory.shannonEntropyReal_eq_log_card_iff (P.map X)).2 hunif, Real.logb]

theorem mutualInfoBitsRV_eq_entropyBitsRV_sub_condEntropyBitsRV {Ω α β : Type*}
    [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    mutualInfoBitsRV X Y P = entropyBitsRV X P - condEntropyBitsRV X Y P := by
  rw [mutualInfoBitsRV_def, InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hY,
    sub_div, entropyBitsRV_def, condEntropyBitsRV_def]

theorem entropyBitsRV_eq_mutualInfoBitsRV_self {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {X : Ω → α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    entropyBitsRV X P = mutualInfoBitsRV X X P := by
  rw [mutualInfoBitsRV_eq_entropyBitsRV_sub_condEntropyBitsRV hX hX, condEntropyBitsRV_def]
  have hzero : InformationTheory.condEntropyRVReal (id ∘ X) X P = 0 :=
    InformationTheory.condEntropyRVReal_comp_self measurable_id hX
  change entropyBitsRV X P = entropyBitsRV X P -
    InformationTheory.condEntropyRVReal (id ∘ X) X P / Real.log 2
  rw [hzero, zero_div, sub_zero]

/-- Bridge between measure-theoretic `condMutualInfoRV` and discrete `condMutualInfoRVReal` on
finite spaces. -/
theorem toReal_condMutualInfoRV_eq_condMutualInfoRVReal {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [Nonempty γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    (InformationTheory.condMutualInfoRV X Y Z P).toReal =
      InformationTheory.condMutualInfoRVReal X Y Z P := by
  have hchain := InformationTheory.mutualInfoRV_prod_right_eq_add hX hY hZ
  have hfin1 := InformationTheory.mutualInfoRV_ne_top_of_fintype X (fun ω ↦ (Y ω, Z ω)) P
  have hfin2 := InformationTheory.mutualInfoRV_ne_top_of_fintype X Z P
  have hfin3 : InformationTheory.condMutualInfoRV X Y Z P ≠ ∞ :=
    condMutualInfoRV_ne_top_of_finite_left hX hY hZ
  have hreal := congrArg ENNReal.toReal hchain
  rw [ENNReal.toReal_add hfin2 hfin3,
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX (hY.prodMk hZ),
    InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hZ] at hreal
  rw [InformationTheory.condMutualInfoRVReal_eq_cond_sub hX hY hZ]
  linarith

theorem condMutualInfoBitsRV_eq_condEntropyBitsRV_sub {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [Nonempty γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    condMutualInfoBitsRV X Y Z P =
      condEntropyBitsRV X Z P - condEntropyBitsRV X (fun ω ↦ (Y ω, Z ω)) P := by
  rw [condMutualInfoBitsRV_def, toReal_condMutualInfoRV_eq_condMutualInfoRVReal hX hY hZ,
    InformationTheory.condMutualInfoRVReal_eq_cond_sub hX hY hZ, sub_div,
    condEntropyBitsRV_def, condEntropyBitsRV_def]

/-! ### 2. Chain Rules, Finite-Horizon Telescope, and Golden Formula -/

theorem emutualInfoBitsRV_prod_right_eq_add {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    emutualInfoBitsRV X (fun ω ↦ (Y ω, Z ω)) P =
      emutualInfoBitsRV X Z P + econdMutualInfoBitsRV X Y Z P := by
  rw [emutualInfoBitsRV_def, InformationTheory.mutualInfoRV_prod_right_eq_add hX hY hZ,
    ENNReal.add_div, emutualInfoBitsRV_def, econdMutualInfoBitsRV_def]

theorem emutualInfoBitsRV_prod_right_eq_add' {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P) :
    emutualInfoBitsRV X (fun ω ↦ (Y ω, Z ω)) P =
      emutualInfoBitsRV X Y P + econdMutualInfoBitsRV X Z Y P := by
  have hswap : InformationTheory.mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P =
      InformationTheory.mutualInfoRV X (fun ω ↦ (Z ω, Y ω)) P := by
    refine le_antisymm ?_ ?_
    · rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
      have hmap : (P.map fun ω ↦ (X ω, (Y ω, Z ω))) =
          (P.map fun ω ↦ (X ω, (Z ω, Y ω))).map (Prod.map id Prod.swap) := by
        rw [AEMeasurable.map_map_of_aemeasurable
          (measurable_id.prodMap measurable_swap).aemeasurable (hX.prodMk (hZ.prodMk hY))]
        rfl
      rw [hmap]
      exact InformationTheory.mutualInfo_map_prodMap_le _ measurable_id measurable_swap
    · rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
      have hmap : (P.map fun ω ↦ (X ω, (Z ω, Y ω))) =
          (P.map fun ω ↦ (X ω, (Y ω, Z ω))).map (Prod.map id Prod.swap) := by
        rw [AEMeasurable.map_map_of_aemeasurable
          (measurable_id.prodMap measurable_swap).aemeasurable (hX.prodMk (hY.prodMk hZ))]
        rfl
      rw [hmap]
      exact InformationTheory.mutualInfo_map_prodMap_le _ measurable_id measurable_swap
  rw [emutualInfoBitsRV_def, hswap, ← emutualInfoBitsRV_def]
  exact emutualInfoBitsRV_prod_right_eq_add hX hZ hY

theorem econdMutualInfoBitsRV_prod_right_eq_add {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {W : Ω → δ} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hW : AEMeasurable W P)
    (hZ : AEMeasurable Z P) :
    econdMutualInfoBitsRV X (fun ω ↦ (Y ω, W ω)) Z P =
      econdMutualInfoBitsRV X Y Z P + econdMutualInfoBitsRV X W (fun ω ↦ (Y ω, Z ω)) P := by
  rw [econdMutualInfoBitsRV_def, InformationTheory.condMutualInfoRV_prod_right_eq_add hX hY hW hZ,
    ENNReal.add_div, econdMutualInfoBitsRV_def, econdMutualInfoBitsRV_def]

theorem mutualInfoBitsRV_prod_right_eq_add {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hfin : InformationTheory.mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P ≠ ∞) :
    mutualInfoBitsRV X (fun ω ↦ (Y ω, Z ω)) P =
      mutualInfoBitsRV X Z P + condMutualInfoBitsRV X Y Z P := by
  have hchain := InformationTheory.mutualInfoRV_prod_right_eq_add hX hY hZ
  have h1 : InformationTheory.mutualInfoRV X Z P ≠ ∞ := fun htop ↦ by
    rw [htop, top_add] at hchain; exact hfin hchain
  have h2 : InformationTheory.condMutualInfoRV X Y Z P ≠ ∞ := fun htop ↦ by
    rw [htop, add_top] at hchain; exact hfin hchain
  rw [mutualInfoBitsRV_def, hchain, ENNReal.toReal_add h1 h2, add_div,
    mutualInfoBitsRV_def, condMutualInfoBitsRV_def]

theorem mutualInfoBitsRV_prod_right_eq_add' {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (hfin : InformationTheory.mutualInfoRV X (fun ω ↦ (Y ω, Z ω)) P ≠ ∞) :
    mutualInfoBitsRV X (fun ω ↦ (Y ω, Z ω)) P =
      mutualInfoBitsRV X Y P + condMutualInfoBitsRV X Z Y P := by
  have hchain := emutualInfoBitsRV_prod_right_eq_add' hX hY hZ
  have hfin_bits := ENNReal.div_ne_top hfin ofReal_log_two_ne_zero
  have h1 : emutualInfoBitsRV X Y P ≠ ∞ := fun htop ↦ by
    rw [htop, top_add] at hchain; exact hfin_bits hchain
  have h2 : econdMutualInfoBitsRV X Z Y P ≠ ∞ := fun htop ↦ by
    rw [htop, add_top] at hchain; exact hfin_bits hchain
  have hreal := congrArg ENNReal.toReal hchain
  rw [ENNReal.toReal_add h1 h2, toReal_emutualInfoBitsRV, toReal_emutualInfoBitsRV,
    toReal_econdMutualInfoBitsRV] at hreal
  exact hreal

theorem condMutualInfoBitsRV_prod_right_eq_add {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace δ] [StandardBorelSpace δ] [Nonempty δ] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {W : Ω → δ} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hW : AEMeasurable W P)
    (hZ : AEMeasurable Z P)
    (hfin : InformationTheory.condMutualInfoRV X (fun ω ↦ (Y ω, W ω)) Z P ≠ ∞) :
    condMutualInfoBitsRV X (fun ω ↦ (Y ω, W ω)) Z P =
      condMutualInfoBitsRV X Y Z P + condMutualInfoBitsRV X W (fun ω ↦ (Y ω, Z ω)) P := by
  have hchain := InformationTheory.condMutualInfoRV_prod_right_eq_add hX hY hW hZ
  have h1 : InformationTheory.condMutualInfoRV X Y Z P ≠ ∞ := fun htop ↦ by
    rw [htop, top_add] at hchain; exact hfin hchain
  have h2 : InformationTheory.condMutualInfoRV X W (fun ω ↦ (Y ω, Z ω)) P ≠ ∞ := fun htop ↦ by
    rw [htop, add_top] at hchain; exact hfin hchain
  rw [condMutualInfoBitsRV_def, hchain, ENNReal.toReal_add h1 h2, add_div,
    condMutualInfoBitsRV_def, condMutualInfoBitsRV_def]

/-- Prefix sub-tuple $(Y_0, \ldots, Y_{i-1})$ of a finite sequence of random variables. -/
@[expose] def prefixTuple {Ω : Type*} {n : ℕ} {β : Fin n → Type*} (Y : ∀ i : Fin n, Ω → β i)
    (i : Fin n) (ω : Ω) : ∀ j : Fin i.1, β ⟨j.1, lt_trans j.2 i.2⟩ :=
  fun j ↦ Y ⟨j.1, lt_trans j.2 i.2⟩ ω

theorem prefixTuple_def {Ω : Type*} {n : ℕ} {β : Fin n → Type*} (Y : ∀ i : Fin n, Ω → β i)
    (i : Fin n) :
    prefixTuple Y i = fun ω (j : Fin i.1) ↦ Y ⟨j.1, lt_trans j.2 i.2⟩ ω := rfl

@[simp] theorem prefixTuple_apply {Ω : Type*} {n : ℕ} {β : Fin n → Type*}
    (Y : ∀ i : Fin n, Ω → β i) (i : Fin n) (ω : Ω) (j : Fin i.1) :
    prefixTuple Y i ω j = Y ⟨j.1, lt_trans j.2 i.2⟩ ω := rfl

private def finTupleSnocEquiv {n : ℕ} (β : Fin (n + 1) → Type*)
    [∀ i, MeasurableSpace (β i)] :
    (∀ i : Fin (n + 1), β i) ≃ᵐ (∀ j : Fin n, β (Fin.castSucc j)) × β (Fin.last n) where
  toEquiv :=
    { toFun := fun f ↦ (fun j ↦ f (Fin.castSucc j), f (Fin.last n))
      invFun := fun p i ↦ Fin.lastCases p.2 p.1 i
      left_inv := fun f ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      right_inv := fun ⟨g, x⟩ ↦ by ext <;> simp }
  measurable_toFun :=
    (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Fin.castSucc j)).prodMk
      (measurable_pi_apply (Fin.last n))
  measurable_invFun :=
    measurable_pi_iff.mpr fun i ↦ by
      dsimp only [Equiv.coe_fn_symm_mk]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.lastCases_last]
        exact measurable_snd
      · simp only [Fin.lastCases_castSucc]
        exact (measurable_pi_apply j).comp measurable_fst

/-- **Finite-horizon chain rule telescope** for extended base-2 mutual information:
$\mathbb{I}_2(X; Y_0, \ldots, Y_{n-1}) = \sum_{i=0}^{n-1} \mathbb{I}_2(X; Y_i \mid Y_{< i})$. -/
theorem emutualInfoBitsRV_pi_fin_eq_sum {Ω : Type*} [MeasurableSpace Ω] {α : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    {n : ℕ} {β : Fin n → Type*} [∀ i, MeasurableSpace (β i)]
    [∀ i, StandardBorelSpace (β i)] [∀ i, Nonempty (β i)]
    {X : Ω → α} {Y : ∀ i : Fin n, Ω → β i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : ∀ i, AEMeasurable (Y i) P) :
    emutualInfoBitsRV X (fun ω (i : Fin n) ↦ Y i ω) P =
      ∑ i : Fin n, econdMutualInfoBitsRV X (Y i) (prefixTuple Y i) P := by
  induction n with
  | zero =>
    have hconst : (fun ω (i : Fin 0) ↦ Y i ω) = fun _ i ↦ Fin.elim0 i := by
      ext ω i; exact Fin.elim0 i
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hconst, emutualInfoBitsRV_eq_zero_iff_indepFun hX
      (aemeasurable_const (b := fun i : Fin 0 ↦ Fin.elim0 i))]
    exact ProbabilityTheory.indepFun_const_right X (fun i : Fin 0 ↦ Fin.elim0 i)
  | succ m ih =>
    let e := finTupleSnocEquiv β
    have hbi : emutualInfoBitsRV X (fun ω (i : Fin (m + 1)) ↦ Y i ω) P =
        emutualInfoBitsRV X
          (fun ω ↦ ((fun j : Fin m ↦ Y (Fin.castSucc j) ω), Y (Fin.last m) ω)) P := by
      refine le_antisymm ?_ ?_
      · rw [emutualInfoBitsRV_def, emutualInfoBitsRV_def]; gcongr
        rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
        have hmap : (P.map fun ω ↦ (X ω, fun i : Fin (m + 1) ↦ Y i ω)) =
            (P.map fun ω ↦
              (X ω, ((fun j : Fin m ↦ Y (Fin.castSucc j) ω), Y (Fin.last m) ω))).map
              (Prod.map id e.symm) := by
          rw [AEMeasurable.map_map_of_aemeasurable
            (measurable_id.prodMap e.symm.measurable).aemeasurable
            (hX.prodMk ((AEMeasurable.of_eval fun j ↦ hY (Fin.castSucc j)).prodMk
              (hY (Fin.last m))))]
          congr 1; funext ω; congr 1; funext k; revert k
          refine Fin.lastCases ?_ (fun j ↦ ?_) <;> simp [e, finTupleSnocEquiv]
        rw [hmap]
        exact InformationTheory.mutualInfo_map_prodMap_le _ measurable_id e.symm.measurable
      · rw [emutualInfoBitsRV_def, emutualInfoBitsRV_def]; gcongr
        rw [InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfoRV_def]
        have hmap : (P.map fun ω ↦
              (X ω, ((fun j : Fin m ↦ Y (Fin.castSucc j) ω), Y (Fin.last m) ω))) =
            (P.map fun ω ↦ (X ω, fun i : Fin (m + 1) ↦ Y i ω)).map (Prod.map id e) := by
          rw [AEMeasurable.map_map_of_aemeasurable
            (measurable_id.prodMap e.measurable).aemeasurable
            (hX.prodMk (AEMeasurable.of_eval hY))]
          rfl
        rw [hmap]
        exact InformationTheory.mutualInfo_map_prodMap_le _ measurable_id e.measurable
    have hY_pref : AEMeasurable (fun ω (j : Fin m) ↦ Y (Fin.castSucc j) ω) P :=
      AEMeasurable.of_eval fun j ↦ hY (Fin.castSucc j)
    rw [hbi, emutualInfoBitsRV_prod_right_eq_add' hX hY_pref (hY (Fin.last m)),
      ih (fun j ↦ hY (Fin.castSucc j)), Fin.sum_univ_castSucc]
    rfl

private lemma condMutualInfoRV_cond_swap {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSpace δ]
    {X : Ω → α} {Y : Ω → β} {W : Ω → γ} {Z : Ω → δ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hW : AEMeasurable W P)
    (hZ : AEMeasurable Z P) :
    InformationTheory.condMutualInfoRV X Y (fun ω ↦ (W ω, Z ω)) P =
      InformationTheory.condMutualInfoRV X Y (fun ω ↦ (Z ω, W ω)) P := by
  let ρ₁ := P.map fun ω ↦ ((W ω, Z ω), (X ω, Y ω))
  let ρ₂ := P.map fun ω ↦ ((Z ω, W ω), (X ω, Y ω))
  have : IsFiniteMeasure ρ₁ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ρ₂ := Measure.isFiniteMeasure_map _ _
  have hρ₂ : ρ₂ = ρ₁.map (Prod.map Prod.swap id) := by
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_swap.prodMap measurable_id).aemeasurable
      ((hW.prodMk hZ).prodMk (hX.prodMk hY))]
    rfl
  have hfst : ρ₂.fst = ρ₁.fst.map Prod.swap := by
    rw [hρ₂, Measure.fst, Measure.map_map measurable_fst (measurable_swap.prodMap measurable_id),
      Measure.fst, Measure.map_map measurable_swap measurable_fst]
    rfl
  let κ₂ : ProbabilityTheory.Kernel (δ × γ) (α × β) :=
    ProbabilityTheory.Kernel.comap ρ₁.condKernel Prod.swap measurable_swap
  have hcomp : ρ₂ = ρ₂.fst ⊗ₘ κ₂ := by
    rw [hfst, hρ₂]
    conv_lhs => rw [← ρ₁.disintegrate ρ₁.condKernel]
    ext s hs
    rw [Measure.map_apply (measurable_swap.prodMap measurable_id) hs,
      Measure.compProd_apply hs, Measure.compProd_apply
        ((measurable_swap.prodMap measurable_id) hs), lintegral_map _ measurable_swap]
    · refine lintegral_congr fun p ↦ ?_
      rw [ProbabilityTheory.Kernel.comap_apply]
      rfl
    · exact ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hs
  have hae := eq_condKernel_of_measure_eq_compProd κ₂ hcomp
  rw [InformationTheory.condMutualInfoRV_def, InformationTheory.condMutualInfoRV_def]
  dsimp only
  change ∫⁻ p, InformationTheory.mutualInfo (ρ₁.condKernel p) ∂ρ₁.fst =
    ∫⁻ q, InformationTheory.mutualInfo (ρ₂.condKernel q) ∂ρ₂.fst
  have hmeas : Measurable fun p : γ × δ ↦ InformationTheory.mutualInfo (ρ₁.condKernel p) := by
    have heq : (fun p : γ × δ ↦ InformationTheory.mutualInfo (ρ₁.condKernel p)) =
        fun p ↦ InformationTheory.klDiv (ρ₁.condKernel p)
          ((ProbabilityTheory.Kernel.fst ρ₁.condKernel).prod
            (ProbabilityTheory.Kernel.snd ρ₁.condKernel) p) := by
      ext p
      rw [InformationTheory.mutualInfo_def, ProbabilityTheory.Kernel.prod_apply,
        ProbabilityTheory.Kernel.fst_apply, ProbabilityTheory.Kernel.snd_apply]
      rfl
    rw [heq]
    exact ProbabilityTheory.Kernel.measurable_klDiv _ _
  symm
  calc ∫⁻ q, InformationTheory.mutualInfo (ρ₂.condKernel q) ∂ρ₂.fst
    _ = ∫⁻ q, InformationTheory.mutualInfo (κ₂ q) ∂ρ₂.fst := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae] with q hq
        exact congrArg InformationTheory.mutualInfo hq.symm
    _ = ∫⁻ p, InformationTheory.mutualInfo (ρ₁.condKernel p) ∂ρ₁.fst := by
        rw [hfst]
        exact lintegral_map (hmeas.comp measurable_swap) measurable_swap

/-- **Conditional finite-horizon chain rule telescope** for extended base-2 conditional mutual
information:
$\mathbb{I}_2(X; Y_0, \ldots, Y_{n-1} \mid Z) =
\sum_{i=0}^{n-1} \mathbb{I}_2(X; Y_i \mid Z, Y_{< i})$. -/
theorem econdMutualInfoBitsRV_pi_fin_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {α γ : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {n : ℕ} {β : Fin n → Type*} [∀ i, MeasurableSpace (β i)]
    [∀ i, StandardBorelSpace (β i)] [∀ i, Nonempty (β i)]
    {X : Ω → α} {Y : ∀ i : Fin n, Ω → β i} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : ∀ i, AEMeasurable (Y i) P) (hZ : AEMeasurable Z P) :
    econdMutualInfoBitsRV X (fun ω (i : Fin n) ↦ Y i ω) Z P =
      ∑ i : Fin n, econdMutualInfoBitsRV X (Y i) (fun ω ↦ (Z ω, prefixTuple Y i ω)) P := by
  induction n with
  | zero =>
    let b₀ : ∀ i : Fin 0, β i := fun i ↦ Fin.elim0 i
    have hconst : (fun ω (i : Fin 0) ↦ Y i ω) = fun _ ↦ b₀ := by
      ext ω i; exact Fin.elim0 i
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [hconst, econdMutualInfoBitsRV_def, ENNReal.div_eq_zero_iff,
      or_iff_left ofReal_log_two_ne_top]
    have hle := InformationTheory.condMutualInfoRV_le_ofReal_shannonEntropyRVReal
      (X := fun _ : Ω ↦ b₀) (Y := X) (Z := Z) (aemeasurable_const (b := b₀)) hX hZ
    rw [InformationTheory.condMutualInfoRV_comm hX (aemeasurable_const (b := b₀)) hZ]
    have hsh : InformationTheory.shannonEntropyRVReal (fun _ : Ω ↦ b₀) P = 0 := by
      rw [InformationTheory.shannonEntropyRVReal_const]
    rw [hsh, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at hle
    exact hle
  | succ m ih =>
    let e := finTupleSnocEquiv β
    have hbi : econdMutualInfoBitsRV X (fun ω (i : Fin (m + 1)) ↦ Y i ω) Z P =
        econdMutualInfoBitsRV X
          (fun ω ↦ ((fun j : Fin m ↦ Y (Fin.castSucc j) ω), Y (Fin.last m) ω)) Z P := by
      refine le_antisymm ?_ ?_
      · rw [econdMutualInfoBitsRV_def, econdMutualInfoBitsRV_def]; gcongr
        have hcomp : (fun ω (i : Fin (m + 1)) ↦ Y i ω) =
            fun ω ↦ e.symm (((fun j : Fin m ↦ Y (Fin.castSucc j) ω), Y (Fin.last m) ω), Z ω).1 := by
          ext ω k; revert k
          refine Fin.lastCases ?_ (fun j ↦ ?_) <;> simp [e, finTupleSnocEquiv]
        rw [hcomp]
        exact InformationTheory.condMutualInfoRV_comp_right_le hX
          ((AEMeasurable.of_eval fun j ↦ hY (Fin.castSucc j)).prodMk (hY (Fin.last m))) hZ
          (e.symm.measurable.comp measurable_fst)
      · rw [econdMutualInfoBitsRV_def, econdMutualInfoBitsRV_def]; gcongr
        have hcomp : (fun ω ↦ ((fun j : Fin m ↦ Y (Fin.castSucc j) ω), Y (Fin.last m) ω)) =
            fun ω ↦ e ((fun i : Fin (m + 1) ↦ Y i ω), Z ω).1 := rfl
        rw [hcomp]
        exact InformationTheory.condMutualInfoRV_comp_right_le hX (AEMeasurable.of_eval hY) hZ
          (e.measurable.comp measurable_fst)
    have hY_pref : AEMeasurable (fun ω (j : Fin m) ↦ Y (Fin.castSucc j) ω) P :=
      AEMeasurable.of_eval fun j ↦ hY (Fin.castSucc j)
    rw [hbi, econdMutualInfoBitsRV_prod_right_eq_add hX hY_pref (hY (Fin.last m)) hZ,
      ih (fun j ↦ hY (Fin.castSucc j)), Fin.sum_univ_castSucc]
    congr 1
    rw [econdMutualInfoBitsRV_def, econdMutualInfoBitsRV_def]
    exact congrArg (· / ENNReal.ofReal (Real.log 2))
      (condMutualInfoRV_cond_swap hX (hY (Fin.last m)) hY_pref hZ)

/-- Real-valued base-2 finite-horizon chain rule telescope under finiteness. -/
theorem mutualInfoBitsRV_pi_fin_eq_sum {Ω : Type*} [MeasurableSpace Ω] {α : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    {n : ℕ} {β : Fin n → Type*} [∀ i, MeasurableSpace (β i)]
    [∀ i, StandardBorelSpace (β i)] [∀ i, Nonempty (β i)]
    {X : Ω → α} {Y : ∀ i : Fin n, Ω → β i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hfin : InformationTheory.mutualInfoRV X (fun ω (i : Fin n) ↦ Y i ω) P ≠ ∞) :
    mutualInfoBitsRV X (fun ω (i : Fin n) ↦ Y i ω) P =
      ∑ i : Fin n, condMutualInfoBitsRV X (Y i) (prefixTuple Y i) P := by
  have hchain := emutualInfoBitsRV_pi_fin_eq_sum hX hY
  have hfin_bits : emutualInfoBitsRV X (fun ω (i : Fin n) ↦ Y i ω) P ≠ ∞ :=
    ENNReal.div_ne_top hfin ofReal_log_two_ne_zero
  have hfin_i : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      econdMutualInfoBitsRV X (Y i) (prefixTuple Y i) P ≠ ∞ := fun i hi htop ↦
    hfin_bits (hchain.trans (ENNReal.sum_eq_top.mpr ⟨i, hi, htop⟩))
  have hreal := congrArg ENNReal.toReal hchain
  rw [ENNReal.toReal_sum hfin_i, toReal_emutualInfoBitsRV] at hreal
  simpa only [toReal_econdMutualInfoBitsRV] using hreal

/-- Real-valued base-2 conditional finite-horizon chain rule telescope under finiteness. -/
theorem condMutualInfoBitsRV_pi_fin_eq_sum {Ω : Type*} [MeasurableSpace Ω] {α γ : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    {n : ℕ} {β : Fin n → Type*} [∀ i, MeasurableSpace (β i)]
    [∀ i, StandardBorelSpace (β i)] [∀ i, Nonempty (β i)]
    {X : Ω → α} {Y : ∀ i : Fin n, Ω → β i} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : ∀ i, AEMeasurable (Y i) P) (hZ : AEMeasurable Z P)
    (hfin : InformationTheory.condMutualInfoRV X (fun ω (i : Fin n) ↦ Y i ω) Z P ≠ ∞) :
    condMutualInfoBitsRV X (fun ω (i : Fin n) ↦ Y i ω) Z P =
      ∑ i : Fin n, condMutualInfoBitsRV X (Y i) (fun ω ↦ (Z ω, prefixTuple Y i ω)) P := by
  have hchain := econdMutualInfoBitsRV_pi_fin_eq_sum hX hY hZ
  have hfin_bits : econdMutualInfoBitsRV X (fun ω (i : Fin n) ↦ Y i ω) Z P ≠ ∞ :=
    ENNReal.div_ne_top hfin ofReal_log_two_ne_zero
  have hfin_i : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      econdMutualInfoBitsRV X (Y i) (fun ω ↦ (Z ω, prefixTuple Y i ω)) P ≠ ∞ := fun i hi htop ↦
    hfin_bits (hchain.trans (ENNReal.sum_eq_top.mpr ⟨i, hi, htop⟩))
  have hreal := congrArg ENNReal.toReal hchain
  rw [ENNReal.toReal_sum hfin_i, toReal_econdMutualInfoBitsRV] at hreal
  simpa only [toReal_econdMutualInfoBitsRV] using hreal

/-- **Golden formula of mutual information** in base-2 bits (`appendices.tex:15`):
$D_{\mathrm{KL},2}(\rho \Vert \rho_X \otimes \nu_Y) =
\mathbb{I}_2(\rho) + D_{\mathrm{KL},2}(\rho_Y \Vert \nu_Y)$. -/
theorem klDivBits_fst_prod_eq_mutualInfoBits_add {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (ρ : Measure (α × β)) (ν₂ : Measure β)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν₂] :
    klDivBits ρ (ρ.fst.prod ν₂) = emutualInfoBits ρ + klDivBits ρ.snd ν₂ := by
  rw [klDivBits_def, InformationTheory.klDiv_fst_prod_eq_mutualInfo_add ρ ν₂, ENNReal.add_div,
    emutualInfoBits_def, klDivBits_def]

/-- Real-valued base-2 Golden formula subtraction identity (`appendices.tex:15`). -/
theorem mutualInfoBits_eq_klDivBitsReal_sub {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (ρ : Measure (α × β)) (ν₂ : Measure β)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν₂]
    (hfin : InformationTheory.klDiv ρ (ρ.fst.prod ν₂) ≠ ∞) :
    mutualInfoBits ρ = klDivBitsReal ρ (ρ.fst.prod ν₂) - klDivBitsReal ρ.snd ν₂ := by
  have h := InformationTheory.klDiv_fst_prod_eq_mutualInfo_add ρ ν₂
  have h1 : InformationTheory.mutualInfo ρ ≠ ∞ := fun htop ↦ by
    rw [htop, top_add] at h; exact hfin h
  have h2 : InformationTheory.klDiv ρ.snd ν₂ ≠ ∞ := fun htop ↦ by
    rw [htop, add_top] at h; exact hfin h
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add h1 h2] at hreal
  rw [mutualInfoBits_def, klDivBitsReal_def, klDivBitsReal_def]
  linarith [show (InformationTheory.klDiv ρ (ρ.fst.prod ν₂)).toReal / Real.log 2 =
      ((InformationTheory.mutualInfo ρ).toReal + (InformationTheory.klDiv ρ.snd ν₂).toReal) /
        Real.log 2 by rw [hreal],
    add_div (InformationTheory.mutualInfo ρ).toReal (InformationTheory.klDiv ρ.snd ν₂).toReal
      (Real.log 2)]

/-- Variational infimum representation of base-2 mutual information (`appendices.tex:15`). -/
theorem emutualInfoBits_eq_iInf_klDivBits {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] :
    emutualInfoBits ρ =
      ⨅ (ν₂ : Measure β) (_ : IsProbabilityMeasure ν₂), klDivBits ρ (ρ.fst.prod ν₂) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun ν₂ _ ↦ ?_
    rw [klDivBits_fst_prod_eq_mutualInfoBits_add ρ ν₂]
    exact le_self_add
  · have h := iInf₂_le (f := fun (ν₂ : Measure β) (_ : IsProbabilityMeasure ν₂) ↦
      klDivBits ρ (ρ.fst.prod ν₂)) ρ.snd inferInstance
    simpa [klDivBits_fst_prod_eq_mutualInfoBits_add] using h

end BaseTwoInformationTheory

end Papers.arxiv_2511_18220
end
