module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barproda Halder, Pasan Dissanayake,
   Sanghamitra Dutta, "Learning Invariant Graph Representations Through Redundant Information",
   arXiv:2512.06154 (v1), https://arxiv.org/abs/2512.06154v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.PartialInformation
public import PaperLib.InformationTheory.Entropy.Conditional
public import TauCeti.Probability.Distributions.Rademacher.Basic

import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Partial Information Decomposition and BROJA Identities

BROJA PID (`\label{sec:preliminaries}`, Eq. (1) `\label{eq:PID}`, Def. 1 / Eq. (2)
`\label{def_brojaRedUni}`, Eq. (3) `\label{eq:mi_decomp}`, Eq. (4),
Prop. 1 / Eq. (9) `\label{prop1}`) from Halder, Dissanayake, and Dutta (`arXiv:2512.06154v1`) via
`PaperLib.InformationTheory.KullbackLeibler.PartialInformation`, discrete measure helpers,
finite CMI bridges, and Rademacher finiteness under standard Lean axioms.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open InformationTheory hiding brojaUniqueInfo brojaUniqueInfo_def brojaUniqueInfoRV
  brojaUniqueInfoRV_def

namespace Papers.arxiv_2512_06154
section DiscreteMeasureHelpers
variable {Ω X Y α β γ : Type*}
lemma measure_eq_sum_singleton [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) (S : Set X) : μ S = ∑ x : X, S.indicator (fun a ↦ μ {a}) x := by
  classical
  conv_lhs => rw [show S = ((Finset.univ.filter (· ∈ S) : Finset X) : Set X) by ext x; simp]
  rw [← sum_measure_singleton, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx]
lemma measureReal_eq_sum_singleton [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [IsFiniteMeasure μ] (S : Set X) :
    μ.real S = ∑ x : X, S.indicator (fun a ↦ μ.real {a}) x := by
  rw [Measure.real, measure_eq_sum_singleton,
    ENNReal.toReal_sum fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx, measure_ne_top μ]]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [hx, Measure.real]
lemma measure_ext_of_singleton [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ ν : Measure X} (h : ∀ x : X, μ {x} = ν {x}) : μ = ν := by
  cases nonempty_fintype X; ext S _
  rw [measure_eq_sum_singleton μ S, measure_eq_sum_singleton ν S]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ S <;> simp [Set.indicator, hx, h x]
lemma measure_ext_of_real_singleton [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : X, μ.real {x} = ν.real {x}) : μ = ν :=
  measure_ext_of_singleton fun x ↦
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).1 (h x)
lemma map_real_singleton_eq_sum [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → Y} (hf : Measurable f) (y : Y) :
    (μ.map f).real {y} = ∑ x : X, by classical exact if f x = y then μ.real {x} else 0 := by
  classical
  rw [Measure.real, Measure.map_apply hf (measurableSet_singleton y),
    ← Measure.real, measureReal_eq_sum_singleton]
  exact Finset.sum_congr rfl fun x _ ↦ by by_cases hfx : f x = y <;> simp [Set.indicator, hfx]
section FiniteBridges
variable [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ] [MeasurableSingletonClass γ]
theorem toReal_mutualInfoRV_prod_right [Fintype α] [Fintype β] [Fintype γ] {U : Ω → α}
    {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    (mutualInfoRV U (fun ω ↦ (V ω, W ω)) P).toReal =
      (mutualInfoRV U W P).toReal + condMutualInfoRVReal U V W P := by
  linarith [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU (hV.prodMk hW),
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hW, condMutualInfoRVReal_eq_cond_sub hU hV hW]
theorem toReal_mutualInfoRV_prod_left [Fintype α] [Fintype β] [Fintype γ] {U : Ω → α}
    {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    (mutualInfoRV U (fun ω ↦ (V ω, W ω)) P).toReal =
      (mutualInfoRV U V P).toReal + condMutualInfoRVReal U W V P := by
  have hcomm : condEntropyRVReal U (fun ω ↦ (W ω, V ω)) P =
      condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P := by
    change condEntropyRVReal U (MeasurableEquiv.prodComm ∘ fun ω ↦ (V ω, W ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hU (hV.prodMk hW)
  linarith [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU (hV.prodMk hW),
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU hV, condMutualInfoRVReal_eq_cond_sub hU hW hV,
    hcomm]
private lemma condMutualInfoRV_ne_top_of_finite [Finite α] [Finite β] [Finite γ]
    [Nonempty α] [Nonempty β] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) : condMutualInfoRV X Y Z P ≠ ∞ := by
  cases nonempty_fintype α; cases nonempty_fintype γ
  have _ := nonempty_of_isProbabilityMeasure P; have _ : Nonempty γ := ⟨Z (Classical.arbitrary Ω)⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (condMutualInfoRV_le_ofReal_shannonEntropyRVReal hX hY hZ)
theorem toReal_condMutualInfoRV_eq_condMutualInfoRVReal [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] [Fintype γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) : (condMutualInfoRV X Y Z P).toReal = condMutualInfoRVReal X Y Z P := by
  have h := congrArg ENNReal.toReal (mutualInfoRV_prod_right_eq_add hX hY hZ)
  rw [ENNReal.toReal_add (mutualInfoRV_ne_top_of_fintype X Z P) (condMutualInfoRV_ne_top_of_finite
    hX hY hZ), toReal_mutualInfoRV_prod_right hX hY hZ] at h; linarith
theorem condMutualInfoRV_eq_ofReal_condMutualInfoRVReal [Fintype α] [Nonempty α] [Fintype β]
    [Nonempty β] [Fintype γ] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hZ : AEMeasurable Z P) :
    condMutualInfoRV X Y Z P = ENNReal.ofReal (condMutualInfoRVReal X Y Z P) := by
  rw [← ENNReal.ofReal_toReal (condMutualInfoRV_ne_top_of_finite hX hY hZ),
    toReal_condMutualInfoRV_eq_condMutualInfoRVReal hX hY hZ]
end FiniteBridges
end DiscreteMeasureHelpers

section RademacherMutualInfo
private lemma mutualInfoRV_bool_le_ofReal_log_two {Ω γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] {X : Ω → Bool} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) :
    mutualInfoRV X Z P ≤ ENNReal.ofReal (Real.log 2) := by
  rw [mutualInfoRV_comm hX hZ, mutualInfoRV_def]
  let ρ : Measure (γ × Bool) := P.map fun ω ↦ (Z ω, X ω)
  let μ : Measure (γ × Bool) := ρ.fst.prod uniformBoolMeasure
  have hle_meas : ∀ s : Set (γ × Bool), MeasurableSet s → ρ s ≤ 2 * μ s := fun s hs ↦ by
    let s₀ : Set γ := {z | (z, false) ∈ s}; let s₁ : Set γ := {z | (z, true) ∈ s}
    have hs₁ : MeasurableSet s₁ := (measurable_id.prodMk measurable_const) hs
    have hsplit : s = s₀ ×ˢ {false} ∪ s₁ ×ˢ {true} := by ext ⟨z, b⟩; cases b <;> simp [s₀, s₁]
    have hdisj : Disjoint (s₀ ×ˢ {false}) (s₁ ×ˢ {true}) :=
      Set.disjoint_left.2 fun ⟨_, b⟩ h1 h2 ↦ by cases b <;> simp_all
    have hpart (b : Bool) {t : Set γ} (ht : MeasurableSet t) : ρ (t ×ˢ {b}) ≤ 2 * μ (t ×ˢ {b}) :=
      ((Measure.fst_apply (ρ := ρ) ht).symm ▸ measure_mono (s := t ×ˢ {b}) (t := Prod.fst ⁻¹' t)
        fun _ h ↦ h.1).trans_eq <| by
          rw [show μ = ρ.fst.prod uniformBoolMeasure from rfl, Measure.prod_prod,
            uniformBoolMeasure_singleton, mul_left_comm, ENNReal.mul_inv_cancel (by simp) (by simp),
            mul_one]
    rw [hsplit, measure_union hdisj (hs₁.prod (measurableSet_singleton _)),
      measure_union hdisj (hs₁.prod (measurableSet_singleton _)), mul_add]
    exact add_le_add (hpart false ((measurable_id.prodMk measurable_const) hs)) (hpart true hs₁)
  have hac : ρ ≪ μ := Measure.AbsolutelyContinuous.mk fun s hs hμs ↦ by
    simpa [hμs] using hle_meas s hs
  have hrn_le : ρ.rnDeriv μ ≤ᵐ[μ] fun _ ↦ (2 : ℝ≥0∞) :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ρ μ) fun s _ _ ↦ by
      rw [Measure.setLIntegral_rnDeriv hac s, setLIntegral_const]; exact hle_meas s ‹_›
  let r : γ × Bool → ℝ := fun p ↦ (ρ.rnDeriv μ p).toReal
  have hr_meas : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hr_int : Integrable r μ := Measure.integrable_toReal_rnDeriv
  have hbound_ae : ∀ᵐ p ∂μ, klFun (r p) ≤ r p * Real.log 2 + 1 - r p := by
    filter_upwards [hrn_le] with p hp; rw [klFun_apply]
    have hr_le : r p ≤ 2 := ((ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top (by simp) hp) (by simp)).2 hp).trans_eq (by simp)
    rcases (ENNReal.toReal_nonneg (a := ρ.rnDeriv μ p)).eq_or_lt with hr0 | hrpos
    · have hr0' : r p = 0 := hr0.symm; simp [hr0']
    · linarith [mul_le_mul_of_nonneg_left (Real.log_le_log hrpos hr_le) hrpos.le]
  have hlin_int : Integrable (fun p ↦ r p * Real.log 2 + 1 - r p) μ :=
    ((hr_int.mul_const _).add (integrable_const 1)).sub hr_int
  have hkl_int : Integrable (fun p ↦ klFun (r p)) μ := hlin_int.mono'
    ((by simp_rw [klFun_apply]; exact ((hr_meas.mul (Real.measurable_log.comp hr_meas)).add
      measurable_const).sub hr_meas : Measurable fun p ↦ klFun (r p)).aestronglyMeasurable)
    (hbound_ae.mono fun p hp ↦ (Real.norm_of_nonneg (klFun_nonneg ENNReal.toReal_nonneg)).symm ▸ hp)
  exact (mutualInfo_le_klDiv_fst_prod ρ uniformBoolMeasure).trans <| by
    rw [klDiv_eq_lintegral_klFun_of_ac hac, ← ofReal_integral_eq_lintegral_ofReal hkl_int
      (ae_of_all _ fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg)]
    refine ENNReal.ofReal_le_ofReal <| (integral_mono_ae hkl_int hlin_int hbound_ae).trans_eq <| by
      rw [integral_sub (f := fun p ↦ r p * Real.log 2 + 1)
        ((hr_int.mul_const _).add (integrable_const 1)) hr_int,
        integral_add (hr_int.mul_const _) (integrable_const 1), integral_mul_const, integral_const,
        probReal_univ, smul_eq_mul, mul_one, Measure.integral_toReal_rnDeriv hac, probReal_univ]
      ring
/-- If $Y$ has the Rademacher law under $P$, then $I_P(Y; Z) \le \log 2$. -/
theorem mutualInfoRV_le_ofReal_log_two_of_map_eq_rademacherMeasure
    {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ] {Y : Ω → ℝ} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hY : P.map Y = rademacherMeasure)
    (hZ : AEMeasurable Z P) : mutualInfoRV Y Z P ≤ ENNReal.ofReal (Real.log 2) := by
  have hY_meas : AEMeasurable Y P := aemeasurable_of_map_eq_rademacherMeasure hY
  let toBool : ℝ → Bool := fun y ↦ decide (0 ≤ y)
  have h_toBool : Measurable toBool := measurable_to_countable' fun b ↦ by
    cases b <;> [convert (measurableSet_Iio : MeasurableSet (Set.Iio (0 : ℝ))) using 1;
      convert (measurableSet_Ici : MeasurableSet (Set.Ici (0 : ℝ))) using 1] <;>
      · ext y; simp [toBool]
  let fromBool : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hae : fromBool ∘ (toBool ∘ Y) =ᵐ[P] Y := by
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure hY] with ω hω
    rcases hω with h1 | hm1 <;> [simp [fromBool, toBool, h1]; norm_num [fromBool, toBool, hm1]]
  have hmap_eq : P.map (fun ω ↦ (Y ω, Z ω)) =
      P.map (fun ω ↦ (fromBool ((toBool ∘ Y) ω), id (Z ω))) :=
    Measure.map_congr (hae.mono fun ω hω ↦ Prod.ext hω.symm rfl)
  refine le_trans ?_ (mutualInfoRV_bool_le_ofReal_log_two (h_toBool.comp_aemeasurable hY_meas) hZ)
  rw [mutualInfoRV_def, hmap_eq, ← mutualInfoRV_def]
  exact mutualInfoRV_comp_le (h_toBool.comp_aemeasurable hY_meas) hZ
    (Measurable.of_discrete : Measurable fromBool) measurable_id
/-- If $Y$ has the Rademacher law under $P$, then $I_P(Y; Z) < \infty$. -/
theorem mutualInfoRV_ne_top_of_map_eq_rademacherMeasure
    {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ] {Y : Ω → ℝ} {Z : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hY : P.map Y = rademacherMeasure)
    (hZ : AEMeasurable Z P) : mutualInfoRV Y Z P ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (mutualInfoRV_le_ofReal_log_two_of_map_eq_rademacherMeasure hY hZ)
end RademacherMutualInfo

section ProjectionsAndMarginalSet
variable {Ω Y A B : Type*}
/-- Projection onto the first (target) coordinate $Y$ of $Y \times A \times B$. -/
@[expose] def coordY : Y × A × B → Y := Prod.fst
lemma coordY_def : (coordY : Y × A × B → Y) = Prod.fst := rfl
@[simp, grind =] lemma coordY_apply (z : Y × A × B) : coordY z = z.1 := rfl
/-- Projection onto the second (first source) coordinate $A$ of $Y \times A \times B$. -/
@[expose] def coordA : Y × A × B → A := fun z ↦ z.2.1
lemma coordA_def : (coordA : Y × A × B → A) = fun z ↦ z.2.1 := rfl
@[simp, grind =] lemma coordA_apply (z : Y × A × B) : coordA z = z.2.1 := rfl
/-- Projection onto the third (second source) coordinate $B$ of $Y \times A \times B$. -/
@[expose] def coordB : Y × A × B → B := fun z ↦ z.2.2
lemma coordB_def : (coordB : Y × A × B → B) = fun z ↦ z.2.2 := rfl
@[simp, grind =] lemma coordB_apply (z : Y × A × B) : coordB z = z.2.2 := rfl
/-- Marginal projection $(y, a, b) \mapsto (y, a)$ onto $Y \times A$. -/
@[expose] def projYA : Y × A × B → Y × A := fun z ↦ (z.1, z.2.1)
lemma projYA_def : (projYA : Y × A × B → Y × A) = fun z ↦ (z.1, z.2.1) := rfl
@[simp, grind =] lemma projYA_apply (z : Y × A × B) : projYA z = (z.1, z.2.1) := rfl
/-- Marginal projection $(y, a, b) \mapsto (y, b)$ onto $Y \times B$. -/
@[expose] def projYB : Y × A × B → Y × B := fun z ↦ (z.1, z.2.2)
lemma projYB_def : (projYB : Y × A × B → Y × B) = fun z ↦ (z.1, z.2.2) := rfl
@[simp, grind =] lemma projYB_apply (z : Y × A × B) : projYB z = (z.1, z.2.2) := rfl
/-- Involution $(y, a, b) \mapsto (y, b, a)$ swapping the source coordinates $A$ and $B$. -/
@[expose] def swapAB : Y × A × B → Y × B × A := fun z ↦ (z.1, z.2.2, z.2.1)
lemma swapAB_def : (swapAB : Y × A × B → Y × B × A) = fun z ↦ (z.1, z.2.2, z.2.1) := rfl
@[simp, grind =] lemma swapAB_apply (z : Y × A × B) : swapAB z = (z.1, z.2.2, z.2.1) := rfl
@[simp] lemma swapAB_comp_swapAB :
    (swapAB : Y × B × A → Y × A × B) ∘ (swapAB : Y × A × B → Y × B × A) = id := by
  ext ⟨y, a, b⟩ <;> rfl
section MeasurableMaps
variable [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
@[fun_prop] lemma measurable_coordY : Measurable (coordY : Y × A × B → Y) := measurable_fst
@[fun_prop] lemma measurable_coordA : Measurable (@coordA Y A B) :=
  measurable_fst.comp measurable_snd
@[fun_prop] lemma measurable_coordB : Measurable (@coordB Y A B) :=
  measurable_snd.comp measurable_snd
@[fun_prop] lemma measurable_projYA : Measurable (@projYA Y A B) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)
@[fun_prop] lemma measurable_projYB : Measurable (@projYB Y A B) :=
  measurable_fst.prodMk (measurable_snd.comp measurable_snd)
@[fun_prop] lemma measurable_swapAB : Measurable (@swapAB Y A B) := measurable_fst.prodMk
  ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
section JointLaw
variable [MeasurableSpace Ω]
/-- Joint pushforward law of $(y, a, b)$ on $Y \times A \times B$ under $P$. -/
@[expose] def jointLaw (y : Ω → Y) (a : Ω → A) (b : Ω → B) (P : Measure Ω) :
    Measure (Y × A × B) := P.map fun ω ↦ (y ω, a ω, b ω)
lemma jointLaw_def (y : Ω → Y) (a : Ω → A) (b : Ω → B) (P : Measure Ω) :
    jointLaw y a b P = P.map fun ω ↦ (y ω, a ω, b ω) := rfl
lemma jointLaw_apply {y : Ω → Y} {a : Ω → A} {b : Ω → B} {P : Measure Ω} (hy : AEMeasurable y P)
    (ha : AEMeasurable a P) (hb : AEMeasurable b P) {s : Set (Y × A × B)} (hs : MeasurableSet s) :
    jointLaw y a b P s = P ((fun ω ↦ (y ω, a ω, b ω)) ⁻¹' s) :=
  Measure.map_apply_of_aemeasurable (hy.prodMk (ha.prodMk hb)) hs
instance instIsProbabilityMeasureJointLaw (y : Ω → Y) (a : Ω → A) (b : Ω → B) (P : Measure Ω)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (jointLaw y a b P) := by
  rw [jointLaw_def]; infer_instance
instance instIsFiniteMeasureJointLaw (y : Ω → Y) (a : Ω → A) (b : Ω → B) (P : Measure Ω)
    [IsFiniteMeasure P] : IsFiniteMeasure (jointLaw y a b P) := Measure.isFiniteMeasure_map _ _
end JointLaw
/-- Marginal-preserving probability coupling space $\Delta_P$. -/
public abbrev brojaMarginalSet := @InformationTheory.brojaCouplings
lemma brojaMarginalSet_def (P : Measure (Y × A × B)) : brojaMarginalSet P =
    {Q | IsProbabilityMeasure Q ∧ Q.map projYA = P.map projYA ∧ Q.map projYB = P.map projYB} :=
  brojaCouplings_def P
@[grind =] theorem mem_brojaMarginalSet_iff {P Q : Measure (Y × A × B)} :
    Q ∈ brojaMarginalSet P ↔
      IsProbabilityMeasure Q ∧ Q.map projYA = P.map projYA ∧ Q.map projYB = P.map projYB :=
  mem_brojaCouplings_iff
theorem self_mem_brojaMarginalSet (P : Measure (Y × A × B)) [IsProbabilityMeasure P] :
    P ∈ brojaMarginalSet P := self_mem_brojaCouplings P
theorem brojaMarginalSet_nonempty (P : Measure (Y × A × B)) [IsProbabilityMeasure P] :
    (brojaMarginalSet P).Nonempty := brojaCouplings_nonempty P
theorem map_swapAB_mem_brojaMarginalSet {P Q : Measure (Y × A × B)}
    (hQ : Q ∈ brojaMarginalSet P) : Q.map swapAB ∈ brojaMarginalSet (P.map swapAB) :=
  map_swap_mem_brojaCouplings_iff.mpr hQ
theorem map_coordA_eq_of_mem_brojaMarginalSet {P Q : Measure (Y × A × B)}
    (hQ : Q ∈ brojaMarginalSet P) : Q.map coordA = P.map coordA := by
  rw [show (coordA : Y × A × B → A) = Prod.snd ∘ projYA from rfl,
    ← Measure.map_map measurable_snd measurable_projYA, (mem_brojaMarginalSet_iff.1 hQ).2.1,
    Measure.map_map measurable_snd measurable_projYA]
theorem toReal_mutualInfoRV_coordY_pair_eq_right [Fintype Y] [Fintype A] [Fintype B]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (Q : Measure (Y × A × B)) [IsProbabilityMeasure Q] :
    (mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) Q).toReal =
      (mutualInfoRV coordY coordB Q).toReal + condMutualInfoRVReal coordY coordA coordB Q :=
  toReal_mutualInfoRV_prod_right (by fun_prop) (by fun_prop) (by fun_prop)
theorem toReal_mutualInfoRV_coordY_pair_eq_left [Fintype Y] [Fintype A] [Fintype B]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (Q : Measure (Y × A × B)) [IsProbabilityMeasure Q] :
    (mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) Q).toReal =
      (mutualInfoRV coordY coordA Q).toReal + condMutualInfoRVReal coordY coordB coordA Q :=
  toReal_mutualInfoRV_prod_left (by fun_prop) (by fun_prop) (by fun_prop)
end MeasurableMaps
end ProjectionsAndMarginalSet

section BROJADefinitions
/-- Extended-nonnegative BROJA unique information of the first source (nats). -/
public abbrev brojaUniqueInfoENN := @InformationTheory.brojaUniqueInfo
/-- Real-valued BROJA unique information of the first source (nats). -/
public abbrev brojaUniqueInfo := @InformationTheory.brojaUniqueInfoReal
/-- Random-variable BROJA unique information of the first source (nats). -/
public abbrev brojaUniqueInfoRV := @InformationTheory.brojaUniqueInfoRVReal
/-- Real-valued BROJA redundant information shared by both sources (nats). -/
public abbrev brojaRedundantInfo := @InformationTheory.brojaRedundantInfoReal
/-- Random-variable BROJA redundant information shared by both sources (nats). -/
public abbrev brojaRedundantInfoRV := @InformationTheory.brojaRedundantInfoRVReal
/-- Real-valued BROJA synergistic information of both sources (nats). -/
public abbrev brojaSynergyInfo := @InformationTheory.brojaSynergisticInfoReal
/-- Random-variable BROJA synergistic information of both sources (nats). -/
public abbrev brojaSynergyInfoRV := @InformationTheory.brojaSynergisticInfoRVReal

section SecondDefs
variable {Ω Y A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y]
  [Nonempty Y] [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
/-- Real-valued BROJA unique information of the second source $B$ about $Y$ given $A$ (nats). -/
def brojaUniqueInfoSecond (P : Measure (Y × A × B)) : ℝ :=
  InformationTheory.brojaUniqueInfoReal (P.map swapAB)
lemma brojaUniqueInfoSecond_def (P : Measure (Y × A × B)) :
    brojaUniqueInfoSecond P = brojaUniqueInfo (P.map swapAB) := by rfl
/-- Random-variable BROJA unique information of $b$ about $y$ given $a$ under $P$ (nats). -/
def brojaUniqueInfoSecondRV (y : Ω → Y) (a : Ω → A) (b : Ω → B) (P : Measure Ω) : ℝ :=
  InformationTheory.brojaUniqueInfoRVReal y b a P
lemma brojaUniqueInfoSecondRV_def (y : Ω → Y) (a : Ω → A) (b : Ω → B) (P : Measure Ω) :
    brojaUniqueInfoSecondRV y a b P = InformationTheory.brojaUniqueInfoRVReal y b a P := by rfl
end SecondDefs
section CoordBridges
variable {Y A B : Type*} [MeasurableSpace Y] [MeasurableSpace A] [MeasurableSpace B]
theorem mutualInfoRV_coordY_coordA_eq (P : Measure (Y × A × B)) : mutualInfoRV coordY coordA P =
    mutualInfo (P.map fun p ↦ (p.1, p.2.1)) := by rw [mutualInfoRV_def]; rfl
theorem mutualInfoRV_coordY_coordB_eq (P : Measure (Y × A × B)) : mutualInfoRV coordY coordB P =
    mutualInfo (P.map fun p ↦ (p.1, p.2.2)) := by rw [mutualInfoRV_def]; rfl
theorem mutualInfoRV_coordY_pair_eq (P : Measure (Y × A × B)) :
    mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P = mutualInfo P := by
  rw [mutualInfoRV_def]; exact congrArg mutualInfo Measure.map_id
theorem mutualInfoRV_coordY_coordA_ne_top_of_pair {P : Measure (Y × A × B)} [IsProbabilityMeasure P]
    (hfin : mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P ≠ ∞) :
    mutualInfoRV coordY coordA P ≠ ∞ := ne_top_of_le_ne_top hfin <|
  mutualInfoRV_comp_le (by fun_prop) (by fun_prop) measurable_id measurable_fst
theorem mutualInfoRV_coordY_coordB_ne_top_of_pair {P : Measure (Y × A × B)} [IsProbabilityMeasure P]
    (hfin : mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P ≠ ∞) :
    mutualInfoRV coordY coordB P ≠ ∞ := ne_top_of_le_ne_top hfin <|
  mutualInfoRV_comp_le (by fun_prop) (by fun_prop) measurable_id measurable_snd
end CoordBridges
end BROJADefinitions

section BROJAIdentities
section JointLawMI
variable {Ω Y A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace A]
  [MeasurableSpace B] {y : Ω → Y} {a : Ω → A} {b : Ω → B} {P : Measure Ω}
private lemma mutualInfoRV_coordY_coordA_jointLaw (hy : AEMeasurable y P) (ha : AEMeasurable a P)
    (hb : AEMeasurable b P) :
    mutualInfoRV coordY coordA (jointLaw y a b P) = mutualInfoRV y a P := by
  rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hy.prodMk (ha.prodMk hb))]; rfl
private lemma mutualInfoRV_coordY_coordB_jointLaw (hy : AEMeasurable y P) (ha : AEMeasurable a P)
    (hb : AEMeasurable b P) :
    mutualInfoRV coordY coordB (jointLaw y a b P) = mutualInfoRV y b P := by
  rw [mutualInfoRV_def, mutualInfoRV_def, jointLaw_def,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hy.prodMk (ha.prodMk hb))]; rfl
end JointLawMI
section FirstAPIsAndIdentities
variable {Ω Y A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y]
  [Nonempty Y] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A] [MeasurableSpace B]
theorem condMutualInfoRV_coordY_coordA_coordB_eq (P : Measure (Y × A × B)) [IsFiniteMeasure P] :
    condMutualInfoRV coordY coordA coordB P = condMutualInfoMeasure P :=
  (condMutualInfoMeasure_eq_condMutualInfoRV P).symm
lemma brojaUniqueInfo_def (P : Measure (Y × A × B)) :
    brojaUniqueInfo P = (brojaUniqueInfoENN P).toReal := brojaUniqueInfoReal_def P
lemma brojaUniqueInfoRV_def (y : Ω → Y) (a : Ω → A) (b : Ω → B) (P : Measure Ω) :
    brojaUniqueInfoRV y a b P = brojaUniqueInfo (jointLaw y a b P) :=
  (InformationTheory.brojaUniqueInfoRVReal_def y a b P).trans
    (by rw [InformationTheory.brojaUniqueInfoRV_def, ← brojaUniqueInfoReal_def]; rfl)
lemma brojaRedundantInfo_def (P : Measure (Y × A × B)) :
    brojaRedundantInfo P = (mutualInfoRV coordY coordA P).toReal - brojaUniqueInfo P :=
  (brojaRedundantInfoReal_def P).trans (by rw [mutualInfoRV_coordY_coordA_eq])
lemma brojaRedundantInfoRV_def (y : Ω → Y) (a : Ω → A) (b : Ω → B) (P : Measure Ω) :
    brojaRedundantInfoRV y a b P = brojaRedundantInfo (jointLaw y a b P) :=
  brojaRedundantInfoRVReal_def y a b P
lemma brojaSynergyInfo_def (P : Measure (Y × A × B)) [IsFiniteMeasure P] :
    brojaSynergyInfo P = (condMutualInfoRV coordY coordA coordB P).toReal - brojaUniqueInfo P :=
  (brojaSynergisticInfoReal_def P).trans (by rw [condMutualInfoRV_coordY_coordA_coordB_eq])
lemma brojaSynergyInfoRV_def (y : Ω → Y) (a : Ω → A) (b : Ω → B) (P : Measure Ω)
    [IsFiniteMeasure P] : brojaSynergyInfoRV y a b P = brojaSynergyInfo (jointLaw y a b P) :=
  brojaSynergisticInfoRVReal_def y a b P
theorem brojaUniqueInfo_nonneg (P : Measure (Y × A × B)) : 0 ≤ brojaUniqueInfo P :=
  brojaUniqueInfoReal_nonneg P
theorem brojaSynergyInfo_nonneg (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hfin : condMutualInfoRV coordY coordA coordB P ≠ ∞) : 0 ≤ brojaSynergyInfo P :=
  brojaSynergisticInfoReal_nonneg P (by rwa [← condMutualInfoRV_coordY_coordA_coordB_eq])
theorem brojaUniqueInfo_le_condMutualInfoRV (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hfin : condMutualInfoRV coordY coordA coordB P ≠ ∞) :
    brojaUniqueInfo P ≤ (condMutualInfoRV coordY coordA coordB P).toReal := by
  rw [brojaUniqueInfo_def, condMutualInfoRV_coordY_coordA_coordB_eq]
  exact ENNReal.toReal_mono (by rwa [← condMutualInfoRV_coordY_coordA_coordB_eq])
    (brojaUniqueInfo_le_condMutualInfoMeasure P)
theorem toReal_mutualInfoRV_coordY_coordA_eq (P : Measure (Y × A × B)) :
    (mutualInfoRV coordY coordA P).toReal = brojaUniqueInfo P + brojaRedundantInfo P := by
  rw [mutualInfoRV_coordY_coordA_eq]; exact (brojaUniqueInfoReal_add_brojaRedundantInfoReal P).symm
theorem brojaSynergyInfo_eq_sub_first (P : Measure (Y × A × B)) [IsFiniteMeasure P] :
    brojaSynergyInfo P = (condMutualInfoRV coordY coordA coordB P).toReal - brojaUniqueInfo P :=
  brojaSynergyInfo_def P
theorem toReal_mutualInfoRV_first_pid_rv {y : Ω → Y} {a : Ω → A} {b : Ω → B} {P : Measure Ω}
    (hy : AEMeasurable y P) (ha : AEMeasurable a P) (hb : AEMeasurable b P) :
    (mutualInfoRV y a P).toReal = brojaUniqueInfoRV y a b P + brojaRedundantInfoRV y a b P := by
  rw [← mutualInfoRV_coordY_coordA_jointLaw hy ha hb, brojaUniqueInfoRV_def,
    brojaRedundantInfoRV_def, toReal_mutualInfoRV_coordY_coordA_eq]
end FirstAPIsAndIdentities
section SwappedIdentities
variable {Ω Y A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y]
  [Nonempty Y] [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
theorem condMutualInfoRV_coordY_coordB_coordA_eq (P : Measure (Y × A × B)) [IsFiniteMeasure P] :
    condMutualInfoRV coordY coordB coordA P = condMutualInfoMeasure (P.map swapAB) :=
  (condMutualInfoMeasure_map_eq_condMutualInfoRV (by fun_prop) (by fun_prop) (by fun_prop)).symm
theorem brojaUniqueInfoSecondRV_eq_brojaUniqueInfoRV_swap (y : Ω → Y) (a : Ω → A) (b : Ω → B)
    (P : Measure Ω) : brojaUniqueInfoSecondRV y a b P = brojaUniqueInfoRV y b a P :=
  brojaUniqueInfoSecondRV_def y a b P
theorem brojaUniqueInfoSecondRV_eq_brojaUniqueInfoSecond_jointLaw {y : Ω → Y} {a : Ω → A}
    {b : Ω → B} {P : Measure Ω} (hy : AEMeasurable y P) (ha : AEMeasurable a P)
    (hb : AEMeasurable b P) :
    brojaUniqueInfoSecondRV y a b P = brojaUniqueInfoSecond (jointLaw y a b P) := by
  rw [brojaUniqueInfoSecondRV_eq_brojaUniqueInfoRV_swap, brojaUniqueInfoRV_def,
    brojaUniqueInfoSecond_def, jointLaw_def, jointLaw_def,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hy.prodMk (ha.prodMk hb))]; rfl
theorem brojaUniqueInfoSecond_nonneg (P : Measure (Y × A × B)) : 0 ≤ brojaUniqueInfoSecond P :=
  brojaUniqueInfoReal_nonneg (P.map swapAB)
theorem brojaUniqueInfoSecond_le_condMutualInfoRV (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hfin : condMutualInfoRV coordY coordB coordA P ≠ ∞) :
    brojaUniqueInfoSecond P ≤ (condMutualInfoRV coordY coordB coordA P).toReal := by
  rw [brojaUniqueInfoSecond_def, brojaUniqueInfo_def, condMutualInfoRV_coordY_coordB_coordA_eq]
  exact ENNReal.toReal_mono (by rwa [← condMutualInfoRV_coordY_coordB_coordA_eq])
    (brojaUniqueInfo_le_condMutualInfoMeasure (P.map swapAB))
end SwappedIdentities
section FiniteSingletonBounds
variable {Y A B : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
theorem brojaUniqueInfo_le_of_mem_brojaMarginalSet [Nonempty Y] [Nonempty A]
    {P Q : Measure (Y × A × B)} (hQ : Q ∈ brojaMarginalSet P) :
    brojaUniqueInfo P ≤ condMutualInfoRVReal coordY coordA coordB Q := by
  have _ : IsProbabilityMeasure Q := (mem_brojaMarginalSet_iff.1 hQ).1
  rw [← toReal_condMutualInfoRV_eq_condMutualInfoRVReal (by fun_prop) (by fun_prop) (by fun_prop),
    brojaUniqueInfo_def]
  exact ENNReal.toReal_mono (condMutualInfoRV_ne_top_of_finite (by fun_prop) (by fun_prop)
    (by fun_prop)) ((brojaUniqueInfo_le_of_mem_brojaCouplings hQ).trans_eq
    (condMutualInfoRV_coordY_coordA_coordB_eq Q).symm)
theorem brojaUniqueInfo_le_condMutualInfoRVReal [Nonempty Y] [Nonempty A] (P : Measure (Y × A × B))
    [IsProbabilityMeasure P] : brojaUniqueInfo P ≤ condMutualInfoRVReal coordY coordA coordB P :=
  brojaUniqueInfo_le_of_mem_brojaMarginalSet (self_mem_brojaMarginalSet P)
theorem brojaUniqueInfoSecond_le_condMutualInfoRVReal [Nonempty Y] [Nonempty B]
    (P : Measure (Y × A × B)) [IsProbabilityMeasure P] :
    brojaUniqueInfoSecond P ≤ condMutualInfoRVReal coordY coordB coordA P := by
  rw [← toReal_condMutualInfoRV_eq_condMutualInfoRVReal (by fun_prop) (by fun_prop) (by fun_prop)]
  exact brojaUniqueInfoSecond_le_condMutualInfoRV P
    (condMutualInfoRV_ne_top_of_finite (by fun_prop) (by fun_prop) (by fun_prop))
end FiniteSingletonBounds
section SymmetricAndProp1Identities
variable {Ω Y A B : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [StandardBorelSpace Y]
  [Nonempty Y] [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
theorem brojaRedundantInfo_nonneg (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hfin : mutualInfoRV coordY coordA P ≠ ∞) : 0 ≤ brojaRedundantInfo P :=
  brojaRedundantInfoReal_nonneg P (by rwa [← mutualInfoRV_coordY_coordA_eq])
theorem brojaRedundantInfo_eq_sub_second (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞) (hB_fin : mutualInfoRV coordY coordB P ≠ ∞) :
    brojaRedundantInfo P = (mutualInfoRV coordY coordB P).toReal - brojaUniqueInfoSecond P := by
  have hid := congrArg ENNReal.toReal (add_brojaUniqueInfo_eq_swap P)
  rw [← mutualInfoRV_coordY_coordB_eq, ← mutualInfoRV_coordY_coordA_eq, show (P.map fun p :
    Y × A × B ↦ (p.1, p.2.2, p.2.1)) = P.map swapAB from rfl,
    ENNReal.toReal_add hB_fin (ne_top_of_le_ne_top hA_fin ((brojaUniqueInfo_le_mutualInfo_fst
      P).trans_eq (mutualInfoRV_coordY_coordA_eq P).symm)),
    ENNReal.toReal_add hA_fin (ne_top_of_le_ne_top hB_fin ((brojaUniqueInfo_le_mutualInfo_fst
      (P.map swapAB)).trans_eq (by rw [mutualInfoRV_coordY_coordB_eq,
        Measure.map_map (by fun_prop) measurable_swapAB]; rfl))),
    ← brojaUniqueInfo_def, ← brojaUniqueInfo_def, ← brojaUniqueInfoSecond_def] at hid
  rw [brojaRedundantInfo_def]; linarith
theorem toReal_mutualInfoRV_coordY_coordB_eq (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞) (hB_fin : mutualInfoRV coordY coordB P ≠ ∞) :
    (mutualInfoRV coordY coordB P).toReal = brojaUniqueInfoSecond P + brojaRedundantInfo P := by
  linarith [brojaRedundantInfo_eq_sub_second P hA_fin hB_fin]
theorem brojaRedundantInfo_map_swapAB (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hA_fin : mutualInfoRV coordY coordA P ≠ ∞) (hB_fin : mutualInfoRV coordY coordB P ≠ ∞) :
    brojaRedundantInfo (P.map swapAB) = brojaRedundantInfo P := by
  rw [brojaRedundantInfo_def, show mutualInfoRV coordY coordA (P.map swapAB) =
    mutualInfoRV coordY coordB P by rw [mutualInfoRV_def, mutualInfoRV_def,
      Measure.map_map (by fun_prop) measurable_swapAB]; rfl,
    ← brojaUniqueInfoSecond_def, brojaRedundantInfo_eq_sub_second P hA_fin hB_fin]
theorem brojaRedundantInfoRV_comm {y : Ω → Y} {a : Ω → A} {b : Ω → B} {P : Measure Ω}
    [IsProbabilityMeasure P] (hy : AEMeasurable y P) (ha : AEMeasurable a P)
    (hb : AEMeasurable b P) (hA_fin : mutualInfoRV y a P ≠ ∞) (hB_fin : mutualInfoRV y b P ≠ ∞) :
    brojaRedundantInfoRV y a b P = brojaRedundantInfoRV y b a P := by
  rw [brojaRedundantInfoRV_def, brojaRedundantInfoRV_def, ← brojaRedundantInfo_map_swapAB
    (jointLaw y a b P) ((mutualInfoRV_coordY_coordA_jointLaw hy ha hb).symm ▸ hA_fin)
    ((mutualInfoRV_coordY_coordB_jointLaw hy ha hb).symm ▸ hB_fin)]
  congr 1; exact AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hy.prodMk (ha.prodMk hb))
theorem brojaSynergyInfo_eq_sub_second (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hfin : mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P ≠ ∞) : brojaSynergyInfo P =
      (condMutualInfoRV coordY coordB coordA P).toReal - brojaUniqueInfoSecond P :=
  (brojaSynergisticInfoReal_swap P (by rwa [← mutualInfoRV_coordY_pair_eq])).symm.trans <| by
    rw [brojaSynergisticInfoReal_def, condMutualInfoRV_coordY_coordB_coordA_eq,
      brojaUniqueInfoSecond_def]; rfl
/-- **Eq. (1)**: four-term PID decomposition of $I_P(Y; (A, B))$. -/
theorem toReal_mutualInfoRV_coordY_pair_pid (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hfin : mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P ≠ ∞) :
    (mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P).toReal = brojaUniqueInfoSecond P +
      brojaUniqueInfo P + brojaRedundantInfo P + brojaSynergyInfo P := by
  rw [mutualInfoRV_coordY_pair_eq]
  exact (four_way_broja_pid_decomposition P (by rwa [← mutualInfoRV_coordY_pair_eq])).symm
/-- **Eq. (4)**: $\mathrm{Syn}_P(Y : A, B) = I_P(Y; (A, B)) - \mathrm{Uni}_P(Y : A \mid B) -
\mathrm{Uni}_P(Y : B \mid A) - \mathrm{Red}_P(Y : A, B)$. -/
theorem brojaSynergyInfo_eq_sub_sum (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hfin : mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P ≠ ∞) :
    brojaSynergyInfo P = (mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P).toReal -
      brojaUniqueInfo P - brojaUniqueInfoSecond P - brojaRedundantInfo P := by
  linarith [toReal_mutualInfoRV_coordY_pair_pid P hfin]
theorem toReal_mutualInfoRV_second_pid_rv {y : Ω → Y} {a : Ω → A} {b : Ω → B} {P : Measure Ω}
    [IsProbabilityMeasure P] (hy : AEMeasurable y P) (ha : AEMeasurable a P)
    (hb : AEMeasurable b P) (hA_fin : mutualInfoRV y a P ≠ ∞) (hB_fin : mutualInfoRV y b P ≠ ∞) :
    (mutualInfoRV y b P).toReal =
      brojaUniqueInfoSecondRV y a b P + brojaRedundantInfoRV y a b P := by
  rw [brojaUniqueInfoSecondRV_eq_brojaUniqueInfoRV_swap,
    brojaRedundantInfoRV_comm hy ha hb hA_fin hB_fin, ← toReal_mutualInfoRV_first_pid_rv hy hb ha]
theorem toReal_mutualInfoRV_pair_pid_rv {y : Ω → Y} {a : Ω → A} {b : Ω → B} {P : Measure Ω}
    [IsProbabilityMeasure P] (hy : AEMeasurable y P) (ha : AEMeasurable a P)
    (hb : AEMeasurable b P) (hfin : mutualInfoRV y (fun ω ↦ (a ω, b ω)) P ≠ ∞) :
    (mutualInfoRV y (fun ω ↦ (a ω, b ω)) P).toReal = brojaUniqueInfoSecondRV y a b P +
      brojaUniqueInfoRV y a b P + brojaRedundantInfoRV y a b P + brojaSynergyInfoRV y a b P := by
  simpa only [brojaUniqueInfoSecondRV_def] using
    (four_way_broja_pid_decomposition_rv hy ha hb hfin).symm
/-- Random-variable form of **Eq. (4)**:
$\mathrm{Syn}_P(y : a, b) = I_P(y; (a, b)) - \mathrm{Uni}_P(y : a \mid b) -
\mathrm{Uni}_P(y : b \mid a) - \mathrm{Red}_P(y : a, b)$. -/
theorem brojaSynergyInfoRV_eq_sub_sum {y : Ω → Y} {a : Ω → A} {b : Ω → B} {P : Measure Ω}
    [IsProbabilityMeasure P] (hy : AEMeasurable y P) (ha : AEMeasurable a P)
    (hb : AEMeasurable b P) (hfin : mutualInfoRV y (fun ω ↦ (a ω, b ω)) P ≠ ∞) :
    brojaSynergyInfoRV y a b P = (mutualInfoRV y (fun ω ↦ (a ω, b ω)) P).toReal -
      brojaUniqueInfoRV y a b P - brojaUniqueInfoSecondRV y a b P -
      brojaRedundantInfoRV y a b P := by
  linarith [toReal_mutualInfoRV_pair_pid_rv hy ha hb hfin]
/-- **Proposition 1 / Eq. (9)** on general standard Borel spaces. -/
theorem prop1_pid_nonneg_decomposition (P : Measure (Y × A × B)) [IsProbabilityMeasure P]
    (hfin : mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P ≠ ∞) : 0 ≤ brojaUniqueInfo P ∧
      0 ≤ brojaUniqueInfoSecond P ∧ 0 ≤ brojaRedundantInfo P ∧ 0 ≤ brojaSynergyInfo P ∧
      (mutualInfoRV coordY (fun z ↦ (coordA z, coordB z)) P).toReal =
        brojaUniqueInfo P + brojaUniqueInfoSecond P + brojaRedundantInfo P + brojaSynergyInfo P :=
  ⟨brojaUniqueInfo_nonneg P, brojaUniqueInfoSecond_nonneg P,
    brojaRedundantInfo_nonneg P (mutualInfoRV_coordY_coordA_ne_top_of_pair hfin),
    brojaSynergyInfo_nonneg P (ne_top_of_le_ne_top hfin <| (mutualInfoRV_prod_right_eq_add
      measurable_coordY.aemeasurable measurable_coordA.aemeasurable measurable_coordB.aemeasurable
      (P := P)) ▸ le_add_self),
    by linarith [toReal_mutualInfoRV_coordY_pair_pid P hfin]⟩
/-- Random-variable formulation of **Proposition 1 / Eq. (9)**. -/
theorem prop1_pid_nonneg_decomposition_rv {y : Ω → Y} {c : Ω → A} {s : Ω → B} {P : Measure Ω}
    [IsProbabilityMeasure P] (hy : AEMeasurable y P) (hc : AEMeasurable c P)
    (hs : AEMeasurable s P) (hfin : mutualInfoRV y (fun ω ↦ (c ω, s ω)) P ≠ ∞) :
    0 ≤ brojaUniqueInfoRV y c s P ∧ 0 ≤ brojaUniqueInfoSecondRV y c s P ∧
      0 ≤ brojaRedundantInfoRV y c s P ∧ 0 ≤ brojaSynergyInfoRV y c s P ∧
      (mutualInfoRV y (fun ω ↦ (c ω, s ω)) P).toReal = brojaUniqueInfoRV y c s P +
        brojaUniqueInfoSecondRV y c s P + brojaRedundantInfoRV y c s P +
          brojaSynergyInfoRV y c s P :=
  ⟨brojaUniqueInfoRVReal_nonneg y c s P, brojaUniqueInfoRVReal_nonneg y s c P,
    brojaRedundantInfoRVReal_nonneg hy hc hs (ne_top_of_le_ne_top hfin <|
      mutualInfoRV_comp_le hy (hc.prodMk hs) measurable_id measurable_fst),
    brojaSynergisticInfoRVReal_nonneg hy hc hs (ne_top_of_le_ne_top hfin <|
      (mutualInfoRV_prod_right_eq_add hy hc hs (P := P)) ▸ le_add_self),
    by linarith [toReal_mutualInfoRV_pair_pid_rv hy hc hs hfin]⟩
/-- Hypothesis-free finite-target **Proposition 1 / Eq. (9)** random-variable
PID nonnegativity and four-term decomposition. -/
theorem prop1_pid_nonneg_decomposition_rv_of_fintype_left [Finite Y] [MeasurableSingletonClass Y]
    {y : Ω → Y} {c : Ω → A} {s : Ω → B} {P : Measure Ω} [IsProbabilityMeasure P]
    (hy : AEMeasurable y P) (hc : AEMeasurable c P) (hs : AEMeasurable s P) :
    0 ≤ brojaUniqueInfoRV y c s P ∧ 0 ≤ brojaUniqueInfoSecondRV y c s P ∧
      0 ≤ brojaRedundantInfoRV y c s P ∧ 0 ≤ brojaSynergyInfoRV y c s P ∧
      (mutualInfoRV y (fun ω ↦ (c ω, s ω)) P).toReal = brojaUniqueInfoRV y c s P +
        brojaUniqueInfoSecondRV y c s P + brojaRedundantInfoRV y c s P +
          brojaSynergyInfoRV y c s P := by
  cases nonempty_fintype Y; exact prop1_pid_nonneg_decomposition_rv hy hc hs <|
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| (mutualInfoRV_le_condMutualInfoRV_of_indepFun hy
      (hc.prodMk hs) (by fun_prop) (indepFun_const_right y ())).trans
      (condMutualInfoRV_le_ofReal_shannonEntropyRVReal hy (hc.prodMk hs) (by fun_prop))
end SymmetricAndProp1Identities
end BROJAIdentities
end Papers.arxiv_2512_06154
end
