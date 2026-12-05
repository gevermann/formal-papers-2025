module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Wen, Aaron L. Sarvet, Jessica G. Young,
   "On treating right-censoring events like treatments", arXiv:2511.17379 (v1),
   https://arxiv.org/abs/2511.17379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2511_17379.GFormula

import Mathlib.Probability.Independence.InfinitePi

/-!
# Section 7 Bernoulli-Sigmoid Data-Generating Mechanism

Formalizes the Section 7 longitudinal Bernoulli-`Real.sigmoid` (`expit`)
data-generating mechanism of Lan Wen, Aaron L. Sarvet, and Jessica G. Young, *"On treating
right-censoring events like treatments"* (`arXiv:2511.17379v1`):

1. Canonical probability space `Ω = ℕ → ℝ` with infinite i.i.d. `Uniform(0, 1]` product measure
   `slippageMeasure`, coordinate slot indices, point-treatment action spaces `SlippageActSpace`,
   target baseline regime `slippageRegime` ($a_0 = 1$), and structural equations for
   $(\mathbf{L}_k, A_k, C_k, Y_k)$ and counterfactuals under parameters $(\alpha, \gamma) \in
   \mathbb{R}^2$.
2. Measurability, survival and censoring monotonicity, right-censoring classification for
   $\Psi_1^g$ and $\Psi_2^g$, right-censoring irrelevance at $\alpha = 0$, and
   parameter-monotonicity comparison lemmas in $(\alpha, \gamma)$.

## Main declarations

- `Papers.arxiv_2511_17379.slippageUnitMeasure`, `Papers.arxiv_2511_17379.slippageMeasure`
- `Papers.arxiv_2511_17379.SlippageActSpace`, `Papers.arxiv_2511_17379.slippageRegime`
- `Papers.arxiv_2511_17379.slippageCov`, `Papers.arxiv_2511_17379.slippageAct`,
  `Papers.arxiv_2511_17379.slippageCens`, `Papers.arxiv_2511_17379.slippageSurv`,
  `Papers.arxiv_2511_17379.slippageSurvElim`, `Papers.arxiv_2511_17379.slippageSurvNat`
- `Papers.arxiv_2511_17379.isNonNuisanceRightCensoringEvent_slippage_psi1`,
  `Papers.arxiv_2511_17379.isNuisanceRightCensoringEvent_slippage_psi2`,
  `Papers.arxiv_2511_17379.rightCensoringIrrelevance_slippage_zero`
- `Papers.arxiv_2511_17379.slippageSurvNat_imp_elim_of_nonpos`,
  `Papers.arxiv_2511_17379.slippageSurvNat_antitone_gamma`

## Source correspondence

- `newmain.tex:744-759`: `slippageMeasure`, `SlippageActSpace`, `slippageRegime`, `slippageCov`,
  `slippageAct`, `slippageCens`, `slippageSurv`, `slippageSurvElim`, `slippageSurvNat`,
  `isNonNuisanceRightCensoringEvent_slippage_psi1`,
  `isNuisanceRightCensoringEvent_slippage_psi2`, `rightCensoringIrrelevance_slippage_zero`.

## Formalization Notes

None in the Section 7 data-generating mechanism itself.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2511_17379

public section

/-! ### 1. Product `Uniform(0, 1]` probability space and longitudinal Bernoulli-sigmoid processes -/

/-- Lebesgue measure restricted to `(0, 1]`, serving as the single-coordinate `Uniform(0, 1]` law.
-/
noncomputable def slippageUnitMeasure : Measure ℝ :=
  volume.restrict (Ioc (0 : ℝ) 1)

theorem slippageUnitMeasure_def :
    slippageUnitMeasure = volume.restrict (Ioc (0 : ℝ) 1) := by rfl

/-- `slippageUnitMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureSlippageUnitMeasure :
    IsProbabilityMeasure slippageUnitMeasure := by
  refine ⟨?_⟩
  rw [slippageUnitMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]
  norm_num

/-- Infinite i.i.d. `Uniform(0, 1]` product measure on `ℕ → ℝ` driving the Section 7 longitudinal
data-generating mechanism. -/
noncomputable def slippageMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ slippageUnitMeasure

theorem slippageMeasure_def :
    slippageMeasure = Measure.infinitePi fun _ : ℕ ↦ slippageUnitMeasure := by rfl

/-- `slippageMeasure` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureSlippageMeasure :
    IsProbabilityMeasure slippageMeasure := by
  unfold slippageMeasure
  infer_instance

/-- Coordinate projections on `(ℕ → ℝ, slippageMeasure)` are mutually independent. -/
theorem iIndepFun_slippageCoord :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) slippageMeasure :=
  iIndepFun_infinitePi fun _ ↦ measurable_id

/-- Product cylinder `Set.pi S (fun i ↦ Ioc (a i) (b i))` has positive `slippageMeasure`. -/
theorem slippageMeasure_pi_Ioc_pos {S : Finset ℕ} {a b : ℕ → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hab : ∀ i ∈ S, a i < b i) (hb : ∀ i ∈ S, b i ≤ 1) :
    0 < slippageMeasure.real (Set.pi S fun i ↦ Ioc (a i) (b i)) := by
  rw [measureReal_def]
  have hpi : slippageMeasure (Set.pi S fun i ↦ Ioc (a i) (b i)) =
      ∏ i ∈ S, slippageUnitMeasure (Ioc (a i) (b i)) :=
    Measure.infinitePi_pi (μ := fun _ : ℕ ↦ slippageUnitMeasure)
      (fun i _ ↦ measurableSet_Ioc)
  rw [hpi]
  refine ENNReal.toReal_pos (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_)
    (ENNReal.prod_ne_top fun i _ ↦ measure_ne_top _ _)
  have hsub : Ioc (a i) (b i) ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc (ha i hi) (hb i hi)
  rw [slippageUnitMeasure, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub,
    Real.volume_Ioc]
  exact ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr (hab i hi))

/-- Under `slippageUnitMeasure`, the event `u ≤ p` has real probability `p` for `p ∈ [0, 1]`. -/
theorem slippageUnitMeasure_real_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    slippageUnitMeasure.real {u : ℝ | decide (u ≤ p) = true} = p := by
  have hset : {u : ℝ | decide (u ≤ p) = true} ∩ Ioc (0 : ℝ) 1 = Ioc 0 p := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, decide_eq_true_eq, mem_Ioc]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hp1⟩⟩
  have hm : MeasurableSet {u : ℝ | decide (u ≤ p) = true} := by
    have heq : {u : ℝ | decide (u ≤ p) = true} = Iic p := by ext u; simp
    rw [heq]; exact measurableSet_Iic
  rw [measureReal_def, slippageUnitMeasure, Measure.restrict_apply hm, hset, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal hp0]

/-- Under `slippageUnitMeasure`, the event `¬ (u ≤ p)` has real probability `1 - p` for
`p ∈ [0, 1]`. -/
theorem slippageUnitMeasure_real_gt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    slippageUnitMeasure.real {u : ℝ | decide (u ≤ p) = false} = 1 - p := by
  have hset : {u : ℝ | decide (u ≤ p) = false} ∩ Ioc (0 : ℝ) 1 = Ioc p 1 := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, decide_eq_false_iff_not, not_le, mem_Ioc]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hp0.trans_lt h1, h2⟩⟩
  have hm : MeasurableSet {u : ℝ | decide (u ≤ p) = false} := by
    have heq : {u : ℝ | decide (u ≤ p) = false} = Ioi p := by ext u; simp
    rw [heq]; exact measurableSet_Ioi
  rw [measureReal_def, slippageUnitMeasure, Measure.restrict_apply hm, hset, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Coordinate index `0` in `ℕ → ℝ` for baseline confounder $L_{10}$. -/
def slotL10 : ℕ := 0

theorem slotL10_def : slotL10 = 0 := by rfl

/-- Coordinate index `1` in `ℕ → ℝ` for baseline confounder $L_{20}$. -/
def slotL20 : ℕ := 1

theorem slotL20_def : slotL20 = 1 := by rfl

/-- Coordinate index `2` in `ℕ → ℝ` for baseline treatment $A_0$. -/
def slotA0 : ℕ := 2

theorem slotA0_def : slotA0 = 2 := by rfl

/-- Coordinate index `4 * m + 3` in `ℕ → ℝ` for censoring innovation $C_m$. -/
def slotC (m : ℕ) : ℕ := 4 * m + 3

theorem slotC_def (m : ℕ) : slotC m = 4 * m + 3 := by rfl

/-- Coordinate index `4 * m + 4` in `ℕ → ℝ` for survival innovation $Y_m$. -/
def slotY (m : ℕ) : ℕ := 4 * m + 4

theorem slotY_def (m : ℕ) : slotY m = 4 * m + 4 := by rfl

/-- Coordinate index `4 * m + 5` in `ℕ → ℝ` for confounder innovation $L_{1m}$. -/
def slotL1 (m : ℕ) : ℕ := 4 * m + 5

theorem slotL1_def (m : ℕ) : slotL1 m = 4 * m + 5 := by rfl

/-- Coordinate index `4 * m + 6` in `ℕ → ℝ` for confounder innovation $L_{2m}$. -/
def slotL2 (m : ℕ) : ℕ := 4 * m + 6

theorem slotL2_def (m : ℕ) : slotL2 m = 4 * m + 6 := by rfl

/-- Point-treatment action space for Section 7: binary treatment `Bool` at baseline `m = 0` and
trivial `Unit` ($A_m = \emptyset$) at follow-up intervals `m + 1`. -/
@[expose]
def SlippageActSpace : ℕ → Type
  | 0 => Bool
  | _ + 1 => Unit

instance instFintypeSlippageActSpace : ∀ m, Fintype (SlippageActSpace m)
  | 0 => inferInstanceAs (Fintype Bool)
  | _ + 1 => inferInstanceAs (Fintype Unit)

instance instDecidableEqSlippageActSpace : ∀ m, DecidableEq (SlippageActSpace m)
  | 0 => inferInstanceAs (DecidableEq Bool)
  | _ + 1 => inferInstanceAs (DecidableEq Unit)

instance instMeasurableSpaceSlippageActSpace : ∀ m, MeasurableSpace (SlippageActSpace m)
  | 0 => inferInstanceAs (MeasurableSpace Bool)
  | _ + 1 => inferInstanceAs (MeasurableSpace Unit)

instance instDiscreteMeasurableSpaceSlippageActSpace :
    ∀ m, DiscreteMeasurableSpace (SlippageActSpace m)
  | 0 => inferInstanceAs (DiscreteMeasurableSpace Bool)
  | _ + 1 => inferInstanceAs (DiscreteMeasurableSpace Unit)

instance instMeasurableSingletonClassSlippageActSpace (m : ℕ) :
    MeasurableSingletonClass (SlippageActSpace m) :=
  inferInstance

instance instNonemptySlippageActSpace : ∀ m, Nonempty (SlippageActSpace m)
  | 0 => ⟨false⟩
  | _ + 1 => ⟨()⟩

/-- Target point-treatment regime $g$ setting $a_0 = 1$ (`true`) at baseline and `()` thereafter. -/
def slippageRegime : (m : ℕ) → SlippageActSpace m
  | 0 => true
  | _ + 1 => ()

@[simp]
theorem slippageRegime_zero : slippageRegime 0 = true := by rfl

@[simp]
theorem slippageRegime_succ (m : ℕ) : slippageRegime (m + 1) = () := by rfl

/-- Baseline confounder pair $(L_{10}, L_{20}) \sim \mathrm{Ber}(1/2) \otimes \mathrm{Ber}(1/2)$. -/
noncomputable def slippageBaselineCov (ω : ℕ → ℝ) : Bool × Bool :=
  (decide (ω slotL10 ≤ 1 / 2), decide (ω slotL20 ≤ 1 / 2))

theorem slippageBaselineCov_apply (ω : ℕ → ℝ) :
    slippageBaselineCov ω = (decide (ω slotL10 ≤ 1 / 2), decide (ω slotL20 ≤ 1 / 2)) := by rfl

/-- Baseline treatment indicator $A_0 \sim \mathrm{Ber}\{\mathrm{expit}(1 - 2 L_{10} + L_{20} +
L_{10} L_{20})\}$. -/
noncomputable def slippageAct0 (ω : ℕ → ℝ) : Bool :=
  let l₀ := slippageBaselineCov ω
  decide (ω slotA0 ≤
    Real.sigmoid (1 - 2 * boolIndReal l₀.1 + boolIndReal l₀.2 +
      boolIndReal l₀.1 * boolIndReal l₀.2))

theorem slippageAct0_apply (ω : ℕ → ℝ) :
    slippageAct0 ω = decide (ω slotA0 ≤
      Real.sigmoid (1 - 2 * boolIndReal (slippageBaselineCov ω).1 +
        boolIndReal (slippageBaselineCov ω).2 +
        boolIndReal (slippageBaselineCov ω).1 * boolIndReal (slippageBaselineCov ω).2)) := by rfl

/-- Factual point-treatment process $A_m$ (`slippageAct0` at `m = 0`, `()` for `m ≥ 1`). -/
noncomputable def slippageAct : (m : ℕ) → (ℕ → ℝ) → SlippageActSpace m
  | 0 => slippageAct0
  | _ + 1 => fun _ ↦ ()

@[simp]
theorem slippageAct_zero (ω : ℕ → ℝ) : slippageAct 0 ω = slippageAct0 ω := by rfl

@[simp]
theorem slippageAct_succ (m : ℕ) (ω : ℕ → ℝ) : slippageAct (m + 1) ω = () := by rfl

/-- One-step confounder transition map generating $(L_{1m}, L_{2m})$ from baseline treatment $a_0$,
previous confounder pair $(L_{1,m-1}, L_{2,m-1})$, and uniform innovations $(u_1, u_2)$. -/
noncomputable def slippageCovStep (a₀ : Bool) (l : Bool × Bool) (u₁ u₂ : ℝ) : Bool × Bool :=
  let l₁ := decide (u₁ ≤ Real.sigmoid (boolIndReal a₀ + boolIndReal l.1 - boolIndReal l.2))
  let l₂ := if l.2 then true
    else decide (u₂ ≤ Real.sigmoid (-2 - 2 * boolIndReal a₀ - boolIndReal l₁))
  (l₁, l₂)

theorem slippageCovStep_def (a₀ : Bool) (l : Bool × Bool) (u₁ u₂ : ℝ) :
    slippageCovStep a₀ l u₁ u₂ =
      (let l₁ := decide (u₁ ≤ Real.sigmoid (boolIndReal a₀ + boolIndReal l.1 - boolIndReal l.2))
       let l₂ := if l.2 then true
         else decide (u₂ ≤ Real.sigmoid (-2 - 2 * boolIndReal a₀ - boolIndReal l₁))
       (l₁, l₂)) := by rfl

/-- Recursive confounder trajectory $\mathbf{L}_m^{(a_0)}$ parameterized by baseline treatment
$a_0 \in \{\text{false}, \text{true}\}$. -/
noncomputable def slippageCovAux (a₀ : Bool) : ℕ → (ℕ → ℝ) → Bool × Bool
  | 0, ω => slippageBaselineCov ω
  | m + 1, ω =>
      slippageCovStep a₀ (slippageCovAux a₀ m ω) (ω (slotL1 (m + 1))) (ω (slotL2 (m + 1)))

@[simp]
theorem slippageCovAux_zero (a₀ : Bool) (ω : ℕ → ℝ) :
    slippageCovAux a₀ 0 ω = slippageBaselineCov ω := by rfl

@[simp]
theorem slippageCovAux_succ (a₀ : Bool) (m : ℕ) (ω : ℕ → ℝ) :
    slippageCovAux a₀ (m + 1) ω =
      slippageCovStep a₀ (slippageCovAux a₀ m ω) (ω (slotL1 (m + 1))) (ω (slotL2 (m + 1))) := by
  rfl

/-- Factual time-varying confounder process $\mathbf{L}_m = (L_{1m}, L_{2m})$. -/
noncomputable def slippageCov (m : ℕ) (ω : ℕ → ℝ) : Bool × Bool :=
  slippageCovAux (slippageAct0 ω) m ω

@[simp]
theorem slippageCov_apply (m : ℕ) (ω : ℕ → ℝ) :
    slippageCov m ω = slippageCovAux (slippageAct0 ω) m ω := by rfl

/-- Counterfactual confounder process $\mathbf{L}_m^{g,\overline{\mathbf{c}}=0}$ under regime `g`
and elimination of censoring. -/
noncomputable def slippageCovElim (g : (m : ℕ) → SlippageActSpace m) (m : ℕ) (ω : ℕ → ℝ) :
    Bool × Bool :=
  slippageCovAux (g 0) m ω

@[simp]
theorem slippageCovElim_apply (g : (m : ℕ) → SlippageActSpace m) (m : ℕ) (ω : ℕ → ℝ) :
    slippageCovElim g m ω = slippageCovAux (g 0) m ω := by rfl

/-- Counterfactual confounder process $\mathbf{L}_m^g$ under regime `g` without intervening on
censoring. -/
noncomputable def slippageCovNat (g : (m : ℕ) → SlippageActSpace m) (m : ℕ) (ω : ℕ → ℝ) :
    Bool × Bool :=
  slippageCovAux (g 0) m ω

@[simp]
theorem slippageCovNat_apply (g : (m : ℕ) → SlippageActSpace m) (m : ℕ) (ω : ℕ → ℝ) :
    slippageCovNat g m ω = slippageCovAux (g 0) m ω := by rfl

/-- Conditional interval censoring probability
$\mathrm{expit}(\gamma - a_0 + l_1 + l_2)$. -/
noncomputable def slippageCensProb (γ : ℝ) (a₀ : Bool) (l : Bool × Bool) : ℝ :=
  Real.sigmoid (γ - boolIndReal a₀ + boolIndReal l.1 + boolIndReal l.2)

theorem slippageCensProb_def (γ : ℝ) (a₀ : Bool) (l : Bool × Bool) :
    slippageCensProb γ a₀ l =
      Real.sigmoid (γ - boolIndReal a₀ + boolIndReal l.1 + boolIndReal l.2) := by rfl

/-- Recursive observation-terminating event trajectory $C_k^{(a_0)}$ parameterized by baseline
treatment $a_0$. -/
noncomputable def slippageCensAux (γ : ℝ) (a₀ : Bool) : ℕ → (ℕ → ℝ) → Bool
  | 0, _ => false
  | m + 1, ω =>
      if slippageCensAux γ a₀ m ω then true
      else decide (ω (slotC (m + 1)) ≤ slippageCensProb γ a₀ (slippageCovAux a₀ m ω))

@[simp]
theorem slippageCensAux_zero (γ : ℝ) (a₀ : Bool) (ω : ℕ → ℝ) :
    slippageCensAux γ a₀ 0 ω = false := by rfl

@[simp]
theorem slippageCensAux_succ (γ : ℝ) (a₀ : Bool) (m : ℕ) (ω : ℕ → ℝ) :
    slippageCensAux γ a₀ (m + 1) ω =
      if slippageCensAux γ a₀ m ω then true
      else decide (ω (slotC (m + 1)) ≤ slippageCensProb γ a₀ (slippageCovAux a₀ m ω)) := by rfl

/-- Factual scalar observation-terminating event process $C_k$ (`J = Unit`) with censoring-rate
parameter `γ`. -/
noncomputable def slippageCens (γ : ℝ) (k : ℕ) (_ : Unit) (ω : ℕ → ℝ) : Bool :=
  slippageCensAux γ (slippageAct0 ω) k ω

@[simp]
theorem slippageCens_apply (γ : ℝ) (k : ℕ) (j : Unit) (ω : ℕ → ℝ) :
    slippageCens γ k j ω = slippageCensAux γ (slippageAct0 ω) k ω := by rfl

/-- Natural counterfactual observation-terminating event process $C_k^g$ under treatment regime `g`
and censoring-rate parameter `γ`. -/
noncomputable def slippageCensNat (γ : ℝ) (g : (m : ℕ) → SlippageActSpace m) (k : ℕ) (_ : Unit)
    (ω : ℕ → ℝ) : Bool :=
  slippageCensAux γ (g 0) k ω

@[simp]
theorem slippageCensNat_apply (γ : ℝ) (g : (m : ℕ) → SlippageActSpace m) (k : ℕ) (j : Unit)
    (ω : ℕ → ℝ) : slippageCensNat γ g k j ω = slippageCensAux γ (g 0) k ω := by rfl

/-- Conditional interval survival probability
$m(a_0, \mathbf{l}_{k-1}, c_k) = \mathrm{expit}(-1 + 2 a_0 + 2 l_1 - 2 l_2 + 2 l_1 l_2 +
\alpha c_k)$. -/
noncomputable def slippageSurvProb (α : ℝ) (a₀ : Bool) (l : Bool × Bool) (c : Bool) : ℝ :=
  Real.sigmoid (-1 + 2 * boolIndReal a₀ + 2 * boolIndReal l.1 - 2 * boolIndReal l.2 +
    2 * boolIndReal l.1 * boolIndReal l.2 + α * boolIndReal c)

theorem slippageSurvProb_def (α : ℝ) (a₀ : Bool) (l : Bool × Bool) (c : Bool) :
    slippageSurvProb α a₀ l c =
      Real.sigmoid (-1 + 2 * boolIndReal a₀ + 2 * boolIndReal l.1 - 2 * boolIndReal l.2 +
        2 * boolIndReal l.1 * boolIndReal l.2 + α * boolIndReal c) := by rfl

/-- Factual survival indicator process $Y_k$ under parameters `(α, γ)`. -/
noncomputable def slippageSurv (α γ : ℝ) : ℕ → (ℕ → ℝ) → Bool
  | 0, _ => true
  | m + 1, ω =>
      if slippageSurv α γ m ω then
        decide (ω (slotY (m + 1)) ≤
          slippageSurvProb α (slippageAct0 ω) (slippageCovAux (slippageAct0 ω) m ω)
            (slippageCensAux γ (slippageAct0 ω) (m + 1) ω))
      else false

@[simp]
theorem slippageSurv_zero (α γ : ℝ) (ω : ℕ → ℝ) :
    slippageSurv α γ 0 ω = true := by rfl

@[simp]
theorem slippageSurv_succ (α γ : ℝ) (m : ℕ) (ω : ℕ → ℝ) :
    slippageSurv α γ (m + 1) ω =
      if slippageSurv α γ m ω then
        decide (ω (slotY (m + 1)) ≤
          slippageSurvProb α (slippageAct0 ω) (slippageCovAux (slippageAct0 ω) m ω)
            (slippageCensAux γ (slippageAct0 ω) (m + 1) ω))
      else false := by rfl

/-- Counterfactual survival indicator process $Y_k^{g,\overline{\mathbf{c}}=0}$ under joint
treatment regime `g` and elimination of right-censoring ($c_k = 0$). -/
noncomputable def slippageSurvElim (α : ℝ) (g : (m : ℕ) → SlippageActSpace m) :
    ℕ → (ℕ → ℝ) → Bool
  | 0, _ => true
  | m + 1, ω =>
      if slippageSurvElim α g m ω then
        decide (ω (slotY (m + 1)) ≤
          slippageSurvProb α (g 0) (slippageCovAux (g 0) m ω) false)
      else false

@[simp]
theorem slippageSurvElim_zero (α : ℝ) (g : (m : ℕ) → SlippageActSpace m) (ω : ℕ → ℝ) :
    slippageSurvElim α g 0 ω = true := by rfl

@[simp]
theorem slippageSurvElim_succ (α : ℝ) (g : (m : ℕ) → SlippageActSpace m) (m : ℕ) (ω : ℕ → ℝ) :
    slippageSurvElim α g (m + 1) ω =
      if slippageSurvElim α g m ω then
        decide (ω (slotY (m + 1)) ≤
          slippageSurvProb α (g 0) (slippageCovAux (g 0) m ω) false)
      else false := by rfl

/-- Counterfactual survival indicator process $Y_k^g$ under treatment regime `g` with natural
censoring $C_k^g$ (`slippageCensAux γ (g 0)`). -/
noncomputable def slippageSurvNat (α γ : ℝ) (g : (m : ℕ) → SlippageActSpace m) :
    ℕ → (ℕ → ℝ) → Bool
  | 0, _ => true
  | m + 1, ω =>
      if slippageSurvNat α γ g m ω then
        decide (ω (slotY (m + 1)) ≤
          slippageSurvProb α (g 0) (slippageCovAux (g 0) m ω)
            (slippageCensAux γ (g 0) (m + 1) ω))
      else false

@[simp]
theorem slippageSurvNat_zero (α γ : ℝ) (g : (m : ℕ) → SlippageActSpace m) (ω : ℕ → ℝ) :
    slippageSurvNat α γ g 0 ω = true := by rfl

@[simp]
theorem slippageSurvNat_succ (α γ : ℝ) (g : (m : ℕ) → SlippageActSpace m) (m : ℕ) (ω : ℕ → ℝ) :
    slippageSurvNat α γ g (m + 1) ω =
      if slippageSurvNat α γ g m ω then
        decide (ω (slotY (m + 1)) ≤
          slippageSurvProb α (g 0) (slippageCovAux (g 0) m ω)
            (slippageCensAux γ (g 0) (m + 1) ω))
      else false := by rfl

/-! ### 2. Measurability, monotonicity, right-censoring classification, and comparisons -/

private lemma measurable_decide_le {Ω' : Type*} [MeasurableSpace Ω'] {f g : Ω' → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ decide (f ω ≤ g ω)) := by
  have hset : MeasurableSet {ω | f ω ≤ g ω} := measurableSet_le hf hg
  have heq : (fun ω ↦ decide (f ω ≤ g ω)) =
      fun ω ↦ if ω ∈ {ω' | f ω' ≤ g ω'} then true else false := by
    ext ω; by_cases h : f ω ≤ g ω <;> simp [h]
  rw [heq]
  exact Measurable.ite hset measurable_const measurable_const

private lemma measurable_finite_real {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (f : α → ℝ) : Measurable f :=
  fun _ _ ↦ .of_discrete

private lemma measurable_decide_pi_le_comp {β : Type*} [MeasurableSpace β] [Countable β]
    [MeasurableSingletonClass β] (slot : ℕ) {f : (ℕ → ℝ) → β} (hf : Measurable f)
    (p : β → ℝ) : Measurable (fun ω ↦ decide (ω slot ≤ p (f ω))) :=
  measurable_decide_le (measurable_pi_apply slot) ((measurable_finite_real p).comp hf)

private lemma measurable_bool_ite {p t e : (ℕ → ℝ) → Bool} (hp : Measurable p)
    (ht : Measurable t) (he : Measurable e) :
    Measurable (fun ω ↦ if p ω then t ω else e ω) := by
  have hset : MeasurableSet {ω | p ω = true} := by
    have heq : {ω | p ω = true} = p ⁻¹' {true} := by ext ω; simp
    rw [heq]; exact hp (measurableSet_singleton true)
  exact Measurable.ite hset ht he

private lemma measurable_slippageBaselineCov : Measurable slippageBaselineCov :=
  (measurable_decide_le (measurable_pi_apply slotL10) measurable_const).prodMk
    (measurable_decide_le (measurable_pi_apply slotL20) measurable_const)

/-- Measurability of baseline treatment `slippageAct0`. -/
theorem measurable_slippageAct0 : Measurable slippageAct0 :=
  measurable_decide_pi_le_comp slotA0 measurable_slippageBaselineCov fun l ↦
    Real.sigmoid (1 - 2 * boolIndReal l.1 + boolIndReal l.2 + boolIndReal l.1 * boolIndReal l.2)

/-- Measurability of `slippageAct m` for every interval `m`. -/
theorem measurable_slippageAct : ∀ m, Measurable (slippageAct m)
  | 0 => measurable_slippageAct0
  | _ + 1 => measurable_const

private lemma measurable_slippageCovAux (a₀ : Bool) : ∀ m, Measurable (slippageCovAux a₀ m)
  | 0 => measurable_slippageBaselineCov
  | m + 1 => by
      have ih := measurable_slippageCovAux a₀ m
      have hl₁ : Measurable (fun ω ↦ decide (ω (slotL1 (m + 1)) ≤
          Real.sigmoid (boolIndReal a₀ + boolIndReal (slippageCovAux a₀ m ω).1 -
            boolIndReal (slippageCovAux a₀ m ω).2))) :=
        measurable_decide_pi_le_comp (slotL1 (m + 1)) ih fun l ↦
          Real.sigmoid (boolIndReal a₀ + boolIndReal l.1 - boolIndReal l.2)
      have hl₂ : Measurable (fun ω ↦ if (slippageCovAux a₀ m ω).2 then true else
          decide (ω (slotL2 (m + 1)) ≤ Real.sigmoid (-2 - 2 * boolIndReal a₀ -
            boolIndReal (decide (ω (slotL1 (m + 1)) ≤
              Real.sigmoid (boolIndReal a₀ + boolIndReal (slippageCovAux a₀ m ω).1 -
                boolIndReal (slippageCovAux a₀ m ω).2)))))) :=
        measurable_bool_ite (measurable_snd.comp ih) measurable_const
          (measurable_decide_pi_le_comp (slotL2 (m + 1)) hl₁ fun l₁ ↦
            Real.sigmoid (-2 - 2 * boolIndReal a₀ - boolIndReal l₁))
      exact hl₁.prodMk hl₂

/-- Measurability of `slippageCov m` for every interval `m`. -/
theorem measurable_slippageCov (m : ℕ) : Measurable (slippageCov m) := by
  have heq : slippageCov m = fun ω ↦
      if slippageAct0 ω = true then slippageCovAux true m ω
      else slippageCovAux false m ω := by
    funext ω; unfold slippageCov; cases h : slippageAct0 ω <;> simp
  have hset : MeasurableSet {ω | slippageAct0 ω = true} := by
    have hs : {ω | slippageAct0 ω = true} = slippageAct0 ⁻¹' {true} := by ext ω; simp
    rw [hs]; exact measurable_slippageAct0 (measurableSet_singleton true)
  rw [heq]
  exact Measurable.ite hset (measurable_slippageCovAux true m) (measurable_slippageCovAux false m)

/-- Measurability of `slippageCovElim g m` for every regime `g` and interval `m`. -/
theorem measurable_slippageCovElim (g : (m : ℕ) → SlippageActSpace m) (m : ℕ) :
    Measurable (slippageCovElim g m) :=
  measurable_slippageCovAux (g 0) m

/-- Measurability of `slippageCovNat g m` for every regime `g` and interval `m`. -/
theorem measurable_slippageCovNat (g : (m : ℕ) → SlippageActSpace m) (m : ℕ) :
    Measurable (slippageCovNat g m) :=
  measurable_slippageCovAux (g 0) m

private lemma measurable_slippageCensAux (γ : ℝ) (a₀ : Bool) :
    ∀ k, Measurable (slippageCensAux γ a₀ k)
  | 0 => measurable_const
  | m + 1 =>
      measurable_bool_ite (measurable_slippageCensAux γ a₀ m) measurable_const
        (measurable_decide_pi_le_comp (slotC (m + 1)) (measurable_slippageCovAux a₀ m)
          (slippageCensProb γ a₀))

/-- Measurability of `slippageCens γ k j` for every `γ`, `k`, and `j`. -/
theorem measurable_slippageCens (γ : ℝ) (k : ℕ) (j : Unit) :
    Measurable (slippageCens γ k j) := by
  have heq : slippageCens γ k j = fun ω ↦
      if slippageAct0 ω = true then slippageCensAux γ true k ω
      else slippageCensAux γ false k ω := by
    funext ω; unfold slippageCens; cases h : slippageAct0 ω <;> simp
  have hset : MeasurableSet {ω | slippageAct0 ω = true} := by
    have hs : {ω | slippageAct0 ω = true} = slippageAct0 ⁻¹' {true} := by ext ω; simp
    rw [hs]; exact measurable_slippageAct0 (measurableSet_singleton true)
  rw [heq]
  exact Measurable.ite hset (measurable_slippageCensAux γ true k)
    (measurable_slippageCensAux γ false k)

/-- Measurability of `slippageCensNat γ g k j` for every `γ`, `g`, `k`, and `j`. -/
theorem measurable_slippageCensNat (γ : ℝ) (g : (m : ℕ) → SlippageActSpace m) (k : ℕ) (j : Unit) :
    Measurable (slippageCensNat γ g k j) :=
  measurable_slippageCensAux γ (g 0) k

/-- Measurability of `slippageSurvElim α g k` for every `α`, `g`, and `k`. -/
theorem measurable_slippageSurvElim (α : ℝ) (g : (m : ℕ) → SlippageActSpace m) :
    ∀ k, Measurable (slippageSurvElim α g k)
  | 0 => measurable_const
  | m + 1 =>
      measurable_bool_ite (measurable_slippageSurvElim α g m)
        (measurable_decide_pi_le_comp (slotY (m + 1)) (measurable_slippageCovAux (g 0) m)
          fun l ↦ slippageSurvProb α (g 0) l false)
        measurable_const

/-- Measurability of `slippageSurvNat α γ g k` for every `α`, `γ`, `g`, and `k`. -/
theorem measurable_slippageSurvNat (α γ : ℝ) (g : (m : ℕ) → SlippageActSpace m) :
    ∀ k, Measurable (slippageSurvNat α γ g k)
  | 0 => measurable_const
  | m + 1 =>
      measurable_bool_ite (measurable_slippageSurvNat α γ g m)
        (measurable_decide_pi_le_comp (slotY (m + 1))
          ((measurable_slippageCovAux (g 0) m).prodMk
            (measurable_slippageCensAux γ (g 0) (m + 1)))
          fun p ↦ slippageSurvProb α (g 0) p.1 p.2)
        measurable_const

/-- Measurability of `slippageSurv α γ k` for every `α`, `γ`, and `k`. -/
theorem measurable_slippageSurv (α γ : ℝ) : ∀ k, Measurable (slippageSurv α γ k)
  | 0 => measurable_const
  | m + 1 =>
      measurable_bool_ite (measurable_slippageSurv α γ m)
        (measurable_decide_pi_le_comp (slotY (m + 1))
          (measurable_slippageAct0.prodMk
            ((measurable_slippageCov m).prodMk (measurable_slippageCens γ (m + 1) ())))
          fun p ↦ slippageSurvProb α p.1 p.2.1 p.2.2)
        measurable_const

private lemma isSurvival_of_step {Y : ℕ → (ℕ → ℝ) → Bool} (h0 : ∀ ω, Y 0 ω = true)
    (hstep : ∀ m ω, Y (m + 1) ω = true → Y m ω = true) : IsSurvivalProcess Y := by
  rw [isSurvivalProcess_iff]
  refine ⟨h0, fun m n hmn ω hn ↦ ?_⟩
  induction n, hmn using Nat.le_induction with
  | base => exact hn
  | succ k _ ih => exact ih (hstep k ω hn)

/-- Factual survival `slippageSurv α γ` satisfies `IsSurvivalProcess`. -/
theorem isSurvivalProcess_slippageSurv (α γ : ℝ) :
    IsSurvivalProcess (slippageSurv α γ) :=
  isSurvival_of_step (fun _ ↦ rfl) fun m ω h ↦ by
    rw [slippageSurv_succ] at h
    cases hm : slippageSurv α γ m ω
    · simp [hm] at h
    · rfl

/-- Counterfactual survival `slippageSurvElim α g` satisfies `IsSurvivalProcess`. -/
theorem isSurvivalProcess_slippageSurvElim (α : ℝ) (g : (m : ℕ) → SlippageActSpace m) :
    IsSurvivalProcess (slippageSurvElim α g) :=
  isSurvival_of_step (fun _ ↦ rfl) fun m ω h ↦ by
    rw [slippageSurvElim_succ] at h
    cases hm : slippageSurvElim α g m ω
    · simp [hm] at h
    · rfl

/-- Counterfactual survival `slippageSurvNat α γ g` satisfies `IsSurvivalProcess`. -/
theorem isSurvivalProcess_slippageSurvNat (α γ : ℝ) (g : (m : ℕ) → SlippageActSpace m) :
    IsSurvivalProcess (slippageSurvNat α γ g) :=
  isSurvival_of_step (fun _ ↦ rfl) fun m ω h ↦ by
    rw [slippageSurvNat_succ] at h
    cases hm : slippageSurvNat α γ g m ω
    · simp [hm] at h
    · rfl

/-- Monotonicity of the auxiliary censoring process `slippageCensAux` in time. -/
theorem slippageCensAux_mono (γ : ℝ) (a₀ : Bool) {m n : ℕ} (hmn : m ≤ n) (ω : ℕ → ℝ)
    (hm : slippageCensAux γ a₀ m ω = true) : slippageCensAux γ a₀ n ω = true := by
  induction n, hmn using Nat.le_induction with
  | base => exact hm
  | succ k _ ih => simp [ih]

/-- Factual censoring `slippageCens γ` satisfies `IsMonotoneCensoring`. -/
theorem isMonotoneCensoring_slippageCens (γ : ℝ) :
    IsMonotoneCensoring (slippageCens γ) := by
  rw [isMonotoneCensoring_iff]
  exact ⟨fun _ _ ↦ rfl, fun _ _ hmn _ ω hm ↦ slippageCensAux_mono γ (slippageAct0 ω) hmn ω hm⟩

/-- Counterfactual censoring `slippageCensNat γ g` satisfies `IsMonotoneCensoring`. -/
theorem isMonotoneCensoring_slippageCensNat (γ : ℝ) (g : (m : ℕ) → SlippageActSpace m) :
    IsMonotoneCensoring (slippageCensNat γ g) := by
  rw [isMonotoneCensoring_iff]
  exact ⟨fun _ _ ↦ rfl, fun _ _ hmn _ ω hm ↦ slippageCensAux_mono γ (g 0) hmn ω hm⟩

/-- Since `slippageCens γ` has scalar mechanism index `Unit`, `nonObsIndicator (slippageCens γ)`
coincides with `slippageCens γ k ()`. -/
@[simp]
theorem nonObsIndicator_slippageCens (γ : ℝ) (k : ℕ) (ω : ℕ → ℝ) :
    nonObsIndicator (slippageCens γ) k ω = slippageCens γ k () ω := by
  cases h : slippageCens γ k () ω
  · exact nonObsIndicator_eq_false_iff.mpr fun _ ↦ h
  · exact nonObsIndicator_eq_true_iff.mpr ⟨(), h⟩

/-- Ideal-trial elimination indicator for $\Psi_1^g$ at interval `k`: eliminates both baseline
treatment non-adherence ($A_0 \neq g_0$) and the observation-terminating event $C_k = 1$. -/
noncomputable def slippageElimPsi1 (γ : ℝ) (k : ℕ) (ω : ℕ → ℝ) : Bool :=
  (!decide (slippageAct0 ω = true)) || slippageCens γ k () ω

/-- Ideal-trial elimination indicator for $\Psi_2^g$: eliminates baseline treatment non-adherence
($A_0 \neq g_0$) without intervening on $C_k$. -/
noncomputable def slippageElimPsi2 (ω : ℕ → ℝ) : Bool :=
  !decide (slippageAct0 ω = true)

/-- Relative to $\Psi_1^g$, the observation-terminating event $\{C_k = 1\}$ is a non-nuisance
right-censoring event (`newmain.tex:757`). -/
theorem isNonNuisanceRightCensoringEvent_slippage_psi1 (γ : ℝ) (k : ℕ) :
    IsNonNuisanceRightCensoringEvent (slippageCens γ) (slippageElimPsi1 γ k) k
      {ω | slippageCens γ k () ω = true} := by
  rw [isNonNuisanceRightCensoringEvent_iff]
  refine ⟨isRightCensoringEvent_obsTermComponent (slippageCens γ) _ k (), fun ω hω ↦ ?_⟩
  have hc : slippageCensAux γ (slippageAct0 ω) k ω = true := hω
  simp [slippageElimPsi1, hc]

/-- Relative to $\Psi_2^g$, the observation-terminating event $\{A_0 = g_0,\; C_k = 1\}$ on
treatment-adherent subjects is a nuisance right-censoring event (`newmain.tex:757`). -/
theorem isNuisanceRightCensoringEvent_slippage_psi2 (γ : ℝ) (k : ℕ) :
    IsNuisanceRightCensoringEvent (slippageCens γ) slippageElimPsi2 k
      {ω | slippageAct0 ω = slippageRegime 0 ∧ slippageCens γ k () ω = true} := by
  rw [isNuisanceRightCensoringEvent_iff, isRightCensoringEvent_iff]
  refine ⟨fun _ hω ↦ ?_, disjoint_left.mpr fun ω hω helim ↦ ?_⟩
  · rw [isOutcomeUnobservable_iff]; exact Or.inl (nonObsIndicator_eq_true_iff.mpr ⟨(), hω.2⟩)
  · have hA : slippageAct0 ω = true := hω.1
    simp [slippageElimPsi2, hA] at helim

/-- At $\alpha = 0$, natural and censoring-eliminated counterfactual survival processes coincide
pointwise for every `(γ, g, k, ω)`. -/
theorem slippageSurvNat_zero_eq_elim (γ : ℝ) (g : (m : ℕ) → SlippageActSpace m) :
    ∀ k ω, slippageSurvNat 0 γ g k ω = slippageSurvElim 0 g k ω
  | 0, _ => rfl
  | m + 1, ω => by
      have hp : slippageSurvProb 0 (g 0) (slippageCovAux (g 0) m ω)
            (slippageCensAux γ (g 0) (m + 1) ω) =
          slippageSurvProb 0 (g 0) (slippageCovAux (g 0) m ω) false := by
        let a₀ : Bool := g 0
        change slippageSurvProb 0 a₀ (slippageCovAux a₀ m ω) (slippageCensAux γ a₀ (m + 1) ω) =
          slippageSurvProb 0 a₀ (slippageCovAux a₀ m ω) false
        rw [slippageSurvProb_def, slippageSurvProb_def]
        simp
      simp only [slippageSurvNat_succ, slippageSurvElim_succ,
        slippageSurvNat_zero_eq_elim γ g m ω, hp]

/-- When $\alpha = 0$, $C_k$ has no direct causal effect on survival and
`RightCensoringIrrelevance` holds at every follow-up interval `k`. -/
theorem rightCensoringIrrelevance_slippage_zero (γ : ℝ) (k : ℕ) :
    RightCensoringIrrelevance slippageMeasure (slippageSurvElim 0) (slippageSurvNat 0 γ)
      slippageRegime k := by
  rw [rightCensoringIrrelevance_iff]
  exact Eventually.of_forall fun ω ↦ (slippageSurvNat_zero_eq_elim γ slippageRegime k ω).symm

/-- For non-positive $\alpha \le 0$, experiencing censoring cannot increase conditional interval
survival probability. -/
theorem slippageSurvProb_le_false_of_nonpos {α : ℝ} (hα : α ≤ 0) (a₀ : Bool) (l : Bool × Bool)
    (c : Bool) : slippageSurvProb α a₀ l c ≤ slippageSurvProb α a₀ l false := by
  cases c with
  | false => exact le_rfl
  | true =>
      rw [slippageSurvProb_def, slippageSurvProb_def]
      refine Real.sigmoid_strictMono.monotone ?_
      simp only [boolIndReal_true, boolIndReal_false, mul_one, mul_zero, add_zero]
      linarith

/-- For strictly negative $\alpha < 0$, experiencing censoring strictly lowers conditional interval
survival probability. -/
theorem slippageSurvProb_lt_false_of_neg {α : ℝ} (hα : α < 0) (a₀ : Bool) (l : Bool × Bool) :
    slippageSurvProb α a₀ l true < slippageSurvProb α a₀ l false := by
  rw [slippageSurvProb_def, slippageSurvProb_def]
  refine Real.sigmoid_strictMono ?_
  simp only [boolIndReal_true, boolIndReal_false, mul_one, mul_zero, add_zero]
  linarith

/-- Conditional interval censoring probability is monotone in the censoring-rate parameter `γ`. -/
theorem slippageCensProb_mono_gamma {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (a₀ : Bool) (l : Bool × Bool) :
    slippageCensProb γ₁ a₀ l ≤ slippageCensProb γ₂ a₀ l := by
  rw [slippageCensProb_def, slippageCensProb_def]
  exact Real.sigmoid_strictMono.monotone (by linarith)

/-- Conditional interval censoring probability is strictly increasing in `γ`. -/
theorem slippageCensProb_strictMono_gamma {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂) (a₀ : Bool) (l : Bool × Bool) :
    slippageCensProb γ₁ a₀ l < slippageCensProb γ₂ a₀ l := by
  rw [slippageCensProb_def, slippageCensProb_def]
  exact Real.sigmoid_strictMono (by linarith)

/-- Increasing the censoring-rate parameter `γ` can only increase the censoring indicator
`slippageCensAux` pointwise. -/
theorem slippageCensAux_mono_gamma {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) (a₀ : Bool) :
    ∀ {m : ℕ} {ω : ℕ → ℝ},
      slippageCensAux γ₁ a₀ m ω = true → slippageCensAux γ₂ a₀ m ω = true
  | 0, _, h => by simp at h
  | m + 1, ω, h => by
      rw [slippageCensAux_succ] at h ⊢
      cases hc₁ : slippageCensAux γ₁ a₀ m ω with
      | true =>
          rw [slippageCensAux_mono_gamma hγ a₀ hc₁]
          rfl
      | false =>
          rw [hc₁] at h
          simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
          cases hc₂ : slippageCensAux γ₂ a₀ m ω with
          | true => rfl
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
              exact h.trans (slippageCensProb_mono_gamma hγ a₀ _)

/-- When $\alpha \le 0$, natural counterfactual survival implies censoring-eliminated
counterfactual survival pointwise. -/
theorem slippageSurvNat_imp_elim_of_nonpos {α : ℝ} (hα : α ≤ 0) (γ : ℝ)
    (g : (m : ℕ) → SlippageActSpace m) :
    ∀ {k : ℕ} {ω : ℕ → ℝ},
      slippageSurvNat α γ g k ω = true → slippageSurvElim α g k ω = true
  | 0, _, _ => rfl
  | m + 1, ω, h => by
      rw [slippageSurvNat_succ] at h
      rw [slippageSurvElim_succ]
      cases hm : slippageSurvNat α γ g m ω with
      | false => simp [hm] at h
      | true =>
          rw [hm] at h
          simp only [↓reduceIte, decide_eq_true_eq] at h
          rw [slippageSurvNat_imp_elim_of_nonpos hα γ g hm]
          simp only [↓reduceIte, decide_eq_true_eq]
          exact h.trans (slippageSurvProb_le_false_of_nonpos hα _ _ _)

/-- When $\alpha \le 0$, increasing the censoring-rate parameter from `γ₁` to `γ₂` can only reduce
natural counterfactual survival pointwise. -/
theorem slippageSurvNat_antitone_gamma {α γ₁ γ₂ : ℝ} (hα : α ≤ 0) (hγ : γ₁ ≤ γ₂)
    (g : (m : ℕ) → SlippageActSpace m) :
    ∀ {k : ℕ} {ω : ℕ → ℝ},
      slippageSurvNat α γ₂ g k ω = true → slippageSurvNat α γ₁ g k ω = true
  | 0, _, _ => rfl
  | m + 1, ω, h => by
      rw [slippageSurvNat_succ] at h ⊢
      cases hm : slippageSurvNat α γ₂ g m ω with
      | false => simp [hm] at h
      | true =>
          rw [hm] at h
          simp only [↓reduceIte, decide_eq_true_eq] at h
          rw [slippageSurvNat_antitone_gamma hα hγ g hm]
          simp only [↓reduceIte, decide_eq_true_eq]
          have hprob : slippageSurvProb α (g 0) (slippageCovAux (g 0) m ω)
                (slippageCensAux γ₂ (g 0) (m + 1) ω) ≤
              slippageSurvProb α (g 0) (slippageCovAux (g 0) m ω)
                (slippageCensAux γ₁ (g 0) (m + 1) ω) := by
            cases hc₁ : slippageCensAux γ₁ (g 0) (m + 1) ω with
            | false => exact slippageSurvProb_le_false_of_nonpos hα _ _ _
            | true => rw [slippageCensAux_mono_gamma hγ (g 0) hc₁]
          exact h.trans hprob

end

end Papers.arxiv_2511_17379
