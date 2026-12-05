module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Leblanc, Pascal Germain, "A
   Framework for Bounding Deterministic Risk with PAC-Bayes: Applications to Majority Votes",
   arXiv:2510.25569, https://arxiv.org/abs/2510.25569. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25569.GeneralBounds
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Dirichlet.Marginal
import TauCeti.Probability.Distributions.Gamma.Beta

/-!
# Categorical and Dirichlet S2D Bounds for Stochastic Majority Votes

This module formalizes Sections 4.1 and 4.2 of Benjamin Leblanc and Pascal Germain, *"A Framework
for Bounding Deterministic Risk with PAC-Bayes: Applications to Majority Votes"*
(`arXiv:2510.25569`, `main.tex:376-462`, proofs in `main.tex:925-994`).

## Main results

* `categorical_stochastic_pointwise`, `categorical_correctCondRisk`, `categorical_errorCondRisk`,
  `categorical_factor_two_bound`: Proposition 2 (`prop:categorical`, `main.tex:385-407`).
* `partition_lower_bound_categorical`: Proposition 3 (`prop:partition_categorical`,
  `main.tex:420-425`).
* `regularizedIncompleteBeta_antitone_left`, `regularizedIncompleteBeta_monotone_right`,
  `regularizedIncompleteBeta_half_mono`: shape-parameter monotonicity of
  `TauCeti.regularizedIncompleteBeta` proved via independent Gamma coupling.
* `dirichlet_stochastic_pointwise`, `dirichlet_correctCondRisk`, `dirichlet_errorCondRisk`,
  `dirichlet_factor_two_bound`: repaired Proposition 4 (`prop:dirichlet`, `main.tex:443-453`)
  with the half-`L¹` majority threshold `‖w‖₁ / 2`.
* `partition_lower_bound_dirichlet`: repaired Proposition 5 (`prop:partition_dirichlet`,
  `main.tex:455-460`).
* `dirichlet_literal_threshold_counterexample`, `partition_dirichlet_literal_min_counterexample`:
  compiling counterexamples showing that the literal unnormalized threshold `‖p‖₁` printed at
  `main.tex:439, 964, 987` omits the factor `1/2`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_25569

section Categorical

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Pointwise evaluation of `categoricalVoteLoss` at a one-hot basis vector `oneHot i`. -/
private theorem categoricalVoteLoss_oneHot {n : ℕ} (f : Fin n → X → Y) (i : Fin n) (z : X × Y) :
    categoricalVoteLoss f (oneHot i) z = by
      classical exact if f i z.1 ≠ z.2 then 1 else 0 := by
  classical
  rw [categoricalVoteLoss_eq_ite, errorWeight_eq_sum]
  have hsum : ∑ j : Fin n, (oneHot i j) * (if f j z.1 ≠ z.2 then (1 : ℝ) else 0) =
      if f i z.1 ≠ z.2 then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [oneHot_apply]
    · intro j _ hji
      simp [oneHot_apply, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  split_ifs <;> linarith

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- **Proposition 2, part 1 (Majority vote — Categorical S2D, `prop:categorical`,
`main.tex:389`)**: `𝔼_{w ∼ C(p)} ℓ(h_w(x), y) = p_F(x, y)`. -/
theorem categorical_stochastic_pointwise {n : ℕ} (f : Fin n → X → Y)
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (z : X × Y) :
    pointwiseStochasticRisk (categoricalVoteLoss f) (categoricalMeasure p) z =
      errorWeight f p z := by
  classical
  rw [pointwiseStochasticRisk_eq_integral, integral_categoricalMeasure hp, errorWeight_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [categoricalVoteLoss_oneHot]

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- `correctSet` for `categoricalVoteLoss f` at weight vector `p` is `{z | p_F(z) < 1/2}`. -/
private theorem correctSet_categoricalVoteLoss {n : ℕ} (f : Fin n → X → Y) (p : Fin n → ℝ) :
    correctSet (categoricalVoteLoss f) ((EuclideanSpace.equiv (Fin n) ℝ).symm p) =
      {z | errorWeight f p z < 1 / 2} := by
  ext z
  rw [mem_correctSet_iff, Set.mem_ofPred_eq, categoricalVoteLoss_eq_ite]
  have hpeq : (fun i => ((EuclideanSpace.equiv (Fin n) ℝ).symm p) i) = p := rfl
  rw [hpeq]
  split_ifs with h
  · constructor <;> intro h' <;> linarith
  · constructor <;> intro h' <;> linarith

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- `errorSet` for `categoricalVoteLoss f` at weight vector `p` is `{z | 1/2 ≤ p_F(z)}`. -/
private theorem errorSet_categoricalVoteLoss {n : ℕ} (f : Fin n → X → Y) (p : Fin n → ℝ) :
    errorSet (categoricalVoteLoss f) ((EuclideanSpace.equiv (Fin n) ℝ).symm p) =
      {z | (1 / 2 : ℝ) ≤ errorWeight f p z} := by
  ext z
  rw [mem_errorSet_iff, Set.mem_ofPred_eq, categoricalVoteLoss_eq_ite]
  have hpeq : (fun i => ((EuclideanSpace.equiv (Fin n) ℝ).symm p) i) = p := rfl
  rw [hpeq]
  split_ifs with h
  · constructor <;> intro _ <;> linarith
  · constructor <;> intro h' <;> [norm_num at h'; exact absurd h' h]

/-- **Proposition 2, part 2 (Majority vote — Categorical S2D, `prop:categorical`,
`main.tex:390`)**: `b_D^{C(p)}(h_p) = 𝔼_{(x, y) ∼ D}[p_F(x, y) | p_F(x, y) < 1/2]`. -/
theorem categorical_correctCondRisk {n : ℕ} (f : Fin n → X → Y)
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (D : Measure (X × Y)) :
    correctCondRisk (categoricalVoteLoss f) D (categoricalMeasure p)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm p) =
      ∫ z, errorWeight f p z ∂(D[|{z | errorWeight f p z < 1 / 2}]) := by
  rw [correctCondRisk_eq_integral, correctSet_categoricalVoteLoss]
  exact integral_congr_ae (ae_of_all _ fun z => categorical_stochastic_pointwise f hp z)

/-- **Proposition 2, part 3 (Majority vote — Categorical S2D, `prop:categorical`,
`main.tex:392`)**: `c_D^{C(p)}(h_p) = 𝔼_{(x, y) ∼ D}[p_F(x, y) | p_F(x, y) ≥ 1/2]`. -/
theorem categorical_errorCondRisk {n : ℕ} (f : Fin n → X → Y)
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (D : Measure (X × Y)) :
    errorCondRisk (categoricalVoteLoss f) D (categoricalMeasure p)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm p) =
      ∫ z, errorWeight f p z ∂(D[|{z | (1 / 2 : ℝ) ≤ errorWeight f p z}]) := by
  rw [errorCondRisk_eq_integral, errorSet_categoricalVoteLoss]
  exact integral_congr_ae (ae_of_all _ fun z => categorical_stochastic_pointwise f hp z)

/-- Measurability of `errorWeight f p` when each error set `{z | f i z.1 ≠ z.2}` is measurable. -/
private theorem measurable_errorWeight {n : ℕ} {f : Fin n → X → Y}
    (hf : ∀ i, MeasurableSet {z : X × Y | f i z.1 ≠ z.2}) (p : Fin n → ℝ) :
    Measurable (errorWeight f p) := by
  classical
  have hfun : errorWeight f p = fun z => ∑ i : Fin n,
      p i * ({z : X × Y | f i z.1 ≠ z.2}.indicator (fun _ => (1 : ℝ)) z) := by
    ext z
    rw [errorWeight_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Set.indicator]
  rw [hfun]
  exact Finset.measurable_sum _ fun i _ =>
    measurable_const.mul (measurable_const.indicator (hf i))

/-- Joint measurability of `categoricalVoteLoss f`. -/
private theorem measurable_categoricalVoteLoss {n : ℕ} {f : Fin n → X → Y}
    (hf : ∀ i, MeasurableSet {z : X × Y | f i z.1 ≠ z.2}) :
    Measurable (Function.uncurry (categoricalVoteLoss f)) := by
  classical
  have hEW : Measurable fun q : EuclideanSpace ℝ (Fin n) × (X × Y) =>
      errorWeight f (fun i => q.1 i) q.2 := by
    have hfun : (fun q : EuclideanSpace ℝ (Fin n) × (X × Y) =>
        errorWeight f (fun i => q.1 i) q.2) = fun q => ∑ i : Fin n,
        q.1 i * ({z : X × Y | f i z.1 ≠ z.2}.indicator (fun _ => (1 : ℝ)) q.2) := by
      ext q
      rw [errorWeight_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Set.indicator]
    rw [hfun]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp measurable_fst).mul
      ((measurable_const.indicator (hf i)).comp measurable_snd)
  have hset : MeasurableSet {q : EuclideanSpace ℝ (Fin n) × (X × Y) |
      (1 / 2 : ℝ) ≤ errorWeight f (fun i => q.1 i) q.2} :=
    measurableSet_le measurable_const hEW
  have hind : Function.uncurry (categoricalVoteLoss f) =
      {q : EuclideanSpace ℝ (Fin n) × (X × Y) |
        (1 / 2 : ℝ) ≤ errorWeight f (fun i => q.1 i) q.2}.indicator (fun _ => (1 : ℝ)) := by
    ext ⟨w, z⟩
    simp [Function.uncurry, categoricalVoteLoss_eq_ite, Set.indicator]
  rw [hind]
  exact measurable_const.indicator hset

/-- Classical factor-2 bound recovered as a special case of Proposition 2 (`main.tex:406`). -/
theorem categorical_factor_two_bound {n : ℕ} {f : Fin n → X → Y}
    (hf : ∀ i, MeasurableSet {z : X × Y | f i z.1 ≠ z.2})
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin n, p i = 1)
    (D : Measure (X × Y)) [IsProbabilityMeasure D] :
    deterministicRisk (categoricalVoteLoss f) D ((EuclideanSpace.equiv (Fin n) ℝ).symm p) ≤
      2 * stochasticRisk (categoricalVoteLoss f) D (categoricalMeasure p) := by
  have : IsProbabilityMeasure (categoricalMeasure p) :=
    isProbabilityMeasure_categoricalMeasure hp hsum
  have hℓm := measurable_categoricalVoteLoss hf
  have hℓ01 : ∀ w z, categoricalVoteLoss f w z ∈ Icc (0 : ℝ) 1 := fun w z => by
    rw [categoricalVoteLoss_eq_ite]; split_ifs <;> norm_num
  have hbin : ∀ z, categoricalVoteLoss f ((EuclideanSpace.equiv (Fin n) ℝ).symm p) z = 0 ∨
      categoricalVoteLoss f ((EuclideanSpace.equiv (Fin n) ℝ).symm p) z = 1 := fun z => by
    rw [categoricalVoteLoss_eq_ite]; split_ifs <;> simp
  have hEW_le : ∀ z, errorWeight f p z ∈ Icc (0 : ℝ) 1 := fun z => by
    classical
    rw [errorWeight_eq_sum]
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (by split_ifs <;> norm_num), ?_⟩
    calc ∑ i : Fin n, p i * (if f i z.1 ≠ z.2 then 1 else 0)
        ≤ ∑ i : Fin n, p i := Finset.sum_le_sum fun i _ => by
            split_ifs
            · linarith
            · linarith [hp i]
      _ = 1 := hsum
  set E : Set (X × Y) := {z | (1 / 2 : ℝ) ≤ errorWeight f p z}
  by_cases hE0 : D E = 0
  · have hℓp : Measurable (categoricalVoteLoss f ((EuclideanSpace.equiv (Fin n) ℝ).symm p)) :=
      hℓm.comp (measurable_const.prodMk measurable_id)
    have hdet0 : deterministicRisk (categoricalVoteLoss f) D
        ((EuclideanSpace.equiv (Fin n) ℝ).symm p) = 0 := by
      rw [deterministicRisk_eq_measureReal_errorSet hℓp hbin,
        errorSet_categoricalVoteLoss, measureReal_def, hE0, ENNReal.toReal_zero]
    rw [hdet0]
    have hstoch_nn : 0 ≤ stochasticRisk (categoricalVoteLoss f) D (categoricalMeasure p) := by
      rw [stochasticRisk_eq_integral]
      exact integral_nonneg fun w =>
        (Cslib.MachineLearning.trueRisk_mem_Icc _ D (hℓ01 w)).1
    linarith
  · have : IsProbabilityMeasure (D[|E]) := cond_isProbabilityMeasure hE0
    have hb : 0 ≤ correctCondRisk (categoricalVoteLoss f) D (categoricalMeasure p)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm p) := by
      rw [categorical_correctCondRisk f hp]
      exact integral_nonneg fun z => (hEW_le z).1
    have hc : (1 / 2 : ℝ) ≤ errorCondRisk (categoricalVoteLoss f) D (categoricalMeasure p)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm p) := by
      rw [categorical_errorCondRisk f hp]
      have hEm : MeasurableSet E := measurableSet_le measurable_const (measurable_errorWeight hf p)
      have hint : Integrable (errorWeight f p) (D[|E]) :=
        Integrable.of_mem_Icc 0 1 (measurable_errorWeight hf p).aemeasurable
          (ae_of_all _ hEW_le)
      have hae : ∀ᵐ z ∂(D[|E]), (1 / 2 : ℝ) ≤ errorWeight f p z :=
        ae_cond_of_forall_mem hEm fun z hz => hz
      calc (1 / 2 : ℝ) = ∫ _z, (1 / 2 : ℝ) ∂(D[|E]) := by simp
        _ ≤ ∫ z, errorWeight f p z ∂(D[|E]) := integral_mono_ae (integrable_const _) hint hae
    exact deterministicRisk_le_two_mul_stochasticRisk hℓm hℓ01 D (categoricalMeasure p) _ hbin
      hb hc

/-- **Proposition 3 (Weights partitioning lower bound — Categorical, `prop:partition_categorical`,
`main.tex:420-425`)**: if `(s, sᶜ)` solves the partition problem for `p` on the probability simplex
and the error event `{p_F ≥ 1/2}` has positive probability, then
`c_D^{C(p)}(h_p) ≥ max(∑_{i ∈ s} p_i, ∑_{i ∈ sᶜ} p_i)`. -/
theorem partition_lower_bound_categorical {n : ℕ} {f : Fin n → X → Y}
    (hf : ∀ i, MeasurableSet {z : X × Y | f i z.1 ≠ z.2})
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin n, p i = 1)
    {s : Finset (Fin n)} (hs : IsOptimalPartition p s)
    (D : Measure (X × Y)) [IsProbabilityMeasure D]
    (hpos : D {z | (1 / 2 : ℝ) ≤ errorWeight f p z} ≠ 0) :
    partitionMaxSum p s ≤
      errorCondRisk (categoricalVoteLoss f) D (categoricalMeasure p)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm p) := by
  classical
  set E : Set (X × Y) := {z | (1 / 2 : ℝ) ≤ errorWeight f p z}
  have : IsProbabilityMeasure (D[|E]) := cond_isProbabilityMeasure hpos
  have hEm : MeasurableSet E := measurableSet_le measurable_const (measurable_errorWeight hf p)
  have hEW_le : ∀ z, errorWeight f p z ∈ Icc (0 : ℝ) 1 := fun z => by
    rw [errorWeight_eq_sum]
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (by split_ifs <;> norm_num), ?_⟩
    calc ∑ i : Fin n, p i * (if f i z.1 ≠ z.2 then 1 else 0)
        ≤ ∑ i : Fin n, p i := Finset.sum_le_sum fun i _ => by
            split_ifs
            · linarith
            · linarith [hp i]
      _ = 1 := hsum
  have hint : Integrable (errorWeight f p) (D[|E]) :=
    Integrable.of_mem_Icc 0 1 (measurable_errorWeight hf p).aemeasurable (ae_of_all _ hEW_le)
  have hpt : ∀ z ∈ E, partitionMaxSum p s ≤ errorWeight f p z := by
    intro z hz
    let I : Finset (Fin n) := Finset.univ.filter (fun i => f i z.1 ≠ z.2)
    have hew : errorWeight f p z = ∑ i ∈ I, p i := by
      rw [errorWeight_eq_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hew]
    refine partitionMaxSum_le_sum_of_half_le hs ?_
    rw [hsum, ← hew]
    exact hz
  have hae : ∀ᵐ z ∂(D[|E]), partitionMaxSum p s ≤ errorWeight f p z :=
    ae_cond_of_forall_mem hEm hpt
  rw [categorical_errorCondRisk f hp]
  calc partitionMaxSum p s = ∫ _z, partitionMaxSum p s ∂(D[|E]) := by simp
    _ ≤ ∫ z, errorWeight f p z ∂(D[|E]) := integral_mono_ae (integrable_const _) hint hae

end Categorical

section IncompleteBetaMonotonicity

/-! ### Shape-parameter monotonicity of `TauCeti.regularizedIncompleteBeta` -/

/-- `I_x(a, b)` is antitone in its first shape parameter `a > 0`, proved via independent Gamma
coupling (`X₁ = G₁/(G₁+G₃) ≤ (G₁+G₂)/(G₁+G₂+G₃) = X₂`). -/
theorem regularizedIncompleteBeta_antitone_left {a₁ a₂ b : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (hb : 0 < b) (x : ℝ) :
    regularizedIncompleteBeta a₂ b x ≤ regularizedIncompleteBeta a₁ b x := by
  rcases ha.eq_or_lt with rfl | hlt
  · exact le_rfl
  set δ : ℝ := a₂ - a₁
  have hδ : 0 < δ := sub_pos.2 hlt
  have : IsProbabilityMeasure (gammaMeasure a₁ 1) := isProbabilityMeasure_gammaMeasure ha₁ one_pos
  have : IsProbabilityMeasure (gammaMeasure δ 1) := isProbabilityMeasure_gammaMeasure hδ one_pos
  have : IsProbabilityMeasure (gammaMeasure b 1) := isProbabilityMeasure_gammaMeasure hb one_pos
  set μ : Measure ((ℝ × ℝ) × ℝ) :=
    ((gammaMeasure a₁ 1).prod (gammaMeasure δ 1)).prod (gammaMeasure b 1)
  let X₁ : (ℝ × ℝ) × ℝ → ℝ := fun ω => ω.1.1 / (ω.1.1 + ω.2)
  let X₂ : (ℝ × ℝ) × ℝ → ℝ := fun ω => (ω.1.1 + ω.1.2) / ((ω.1.1 + ω.1.2) + ω.2)
  have hX₁_law : HasLaw X₁ (betaMeasure a₁ b) μ := by
    refine ⟨(by fun_prop : Measurable X₁).aemeasurable, ?_⟩
    have hcomp : X₁ = (fun z : ℝ × ℝ => z.1 / (z.1 + z.2)) ∘
        (fun ω : (ℝ × ℝ) × ℝ => (ω.1.1, ω.2)) := rfl
    have hprod_map : μ.map (fun ω : (ℝ × ℝ) × ℝ => (ω.1.1, ω.2)) =
        (gammaMeasure a₁ 1).prod (gammaMeasure b 1) := by
      have hfst : ((gammaMeasure a₁ 1).prod (gammaMeasure δ 1)).map Prod.fst =
          gammaMeasure a₁ 1 := by simp [Measure.map_fst_prod]
      rw [show (fun ω : (ℝ × ℝ) × ℝ => (ω.1.1, ω.2)) = Prod.map Prod.fst id from rfl,
        ← Measure.map_prod_map _ _ measurable_fst measurable_id, hfst, Measure.map_id]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hprod_map,
      map_div_add_gammaMeasure ha₁ hb one_pos]
  have hX₂_law : HasLaw X₂ (betaMeasure a₂ b) μ := by
    refine ⟨(by fun_prop : Measurable X₂).aemeasurable, ?_⟩
    have hcomp : X₂ = (fun z : ℝ × ℝ => z.1 / (z.1 + z.2)) ∘
        (fun ω : (ℝ × ℝ) × ℝ => (ω.1.1 + ω.1.2, ω.2)) := rfl
    have hsum_map : ((gammaMeasure a₁ 1).prod (gammaMeasure δ 1)).map (fun z : ℝ × ℝ => z.1 + z.2) =
        gammaMeasure a₂ 1 := by
      have hconv := gammaMeasure_conv_gammaMeasure ha₁ hδ one_pos
      rw [show a₁ + δ = a₂ from add_sub_cancel a₁ a₂] at hconv
      exact hconv
    have hprod_map : μ.map (fun ω : (ℝ × ℝ) × ℝ => (ω.1.1 + ω.1.2, ω.2)) =
        (gammaMeasure a₂ 1).prod (gammaMeasure b 1) := by
      rw [show (fun ω : (ℝ × ℝ) × ℝ => (ω.1.1 + ω.1.2, ω.2)) =
          Prod.map (fun z : ℝ × ℝ => z.1 + z.2) id from rfl,
        ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, hsum_map, Measure.map_id]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hprod_map,
      map_div_add_gammaMeasure (ha₁.trans hlt) hb one_pos]
  have hae_pos : ∀ᵐ ω ∂μ, 0 < ω.1.1 ∧ 0 < ω.1.2 ∧ 0 < ω.2 := by
    have h12 : ∀ᵐ z ∂((gammaMeasure a₁ 1).prod (gammaMeasure δ 1)), 0 < z.1 ∧ 0 < z.2 := by
      filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := a₁) (b := δ) (r := 1) (s := 1)] with z hz
      exact hz
    have h3 : ∀ᵐ g ∂(gammaMeasure b 1), 0 < g := ae_pos_gammaMeasure b 1
    have h12' : ∀ᵐ ω ∂μ, 0 < ω.1.1 ∧ 0 < ω.1.2 :=
      QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst) h12
    have h3' : ∀ᵐ ω ∂μ, 0 < ω.2 :=
      QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd) h3
    filter_upwards [h12', h3'] with ω h12ω h3ω
    exact ⟨h12ω.1, h12ω.2, h3ω⟩
  have hsub : {ω | X₂ ω ≤ x} ≤ᵐ[μ] {ω | X₁ ω ≤ x} := by
    filter_upwards [hae_pos] with ω ⟨h1, h2, h3⟩ hX2
    have hle : X₁ ω ≤ X₂ ω := by
      simp only [X₁, X₂]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact hle.trans hX2
  have ha₂ : 0 < a₂ := ha₁.trans hlt
  rw [← measureReal_le_of_hasLaw_betaMeasure ha₂ hb hX₂_law x,
    ← measureReal_le_of_hasLaw_betaMeasure ha₁ hb hX₁_law x]
  exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)

/-- `I_x(a, b)` is monotone in its second shape parameter `b > 0`. -/
theorem regularizedIncompleteBeta_monotone_right {a b₁ b₂ : ℝ}
    (ha : 0 < a) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) (x : ℝ) :
    regularizedIncompleteBeta a b₁ x ≤ regularizedIncompleteBeta a b₂ x := by
  have hb₂ : 0 < b₂ := hb₁.trans_le hb
  rw [regularizedIncompleteBeta_symm ha hb₁, regularizedIncompleteBeta_symm ha hb₂]
  linarith [regularizedIncompleteBeta_antitone_left hb₁ hb ha (1 - x)]

/-- Diagonal monotonicity of `u ↦ I_{1/2}(T - u, u)` on `[0, T]` for `T > 0`, including both
boundary points `u = 0` and `u = T`. -/
theorem regularizedIncompleteBeta_half_mono {T u v : ℝ} (hT : 0 < T)
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hvT : v ≤ T) :
    regularizedIncompleteBeta (T - u) u (1 / 2) ≤
      regularizedIncompleteBeta (T - v) v (1 / 2) := by
  rcases hu0.eq_or_lt with rfl | hu_pos
  · rw [regularizedIncompleteBeta_eq_zero_of_nonpos_right le_rfl]
    exact regularizedIncompleteBeta_nonneg _ _ _
  rcases hvT.eq_or_lt with rfl | hv_lt
  · rw [sub_self, regularizedIncompleteBeta_zero_left hT (by norm_num)]
    exact regularizedIncompleteBeta_le_one _ _ _
  have hu_lt : 0 < T - u := by linarith
  have hv_pos : 0 < v := hu_pos.trans_le huv
  have hTv_pos : 0 < T - v := by linarith
  calc regularizedIncompleteBeta (T - u) u (1 / 2)
      ≤ regularizedIncompleteBeta (T - v) u (1 / 2) :=
        regularizedIncompleteBeta_antitone_left hTv_pos (by linarith) hu_pos (1 / 2)
    _ ≤ regularizedIncompleteBeta (T - v) v (1 / 2) :=
        regularizedIncompleteBeta_monotone_right hTv_pos hu_pos huv (1 / 2)

/-- For `T > 0` and `T / 2 ≤ u ≤ T`, `1 / 2 ≤ I_{1/2}(T - u, u)` (`main.tex:453`). -/
theorem half_le_regularizedIncompleteBeta_half {T u : ℝ} (hT : 0 < T)
    (hu : T / 2 ≤ u) (huT : u ≤ T) :
    (1 / 2 : ℝ) ≤ regularizedIncompleteBeta (T - u) u (1 / 2) := by
  have hsym := regularizedIncompleteBeta_symm (a := T / 2) (b := T / 2)
    (half_pos hT) (half_pos hT) (1 / 2)
  have hhalf_eq : regularizedIncompleteBeta (T / 2) (T / 2) (1 / 2) = 1 / 2 := by
    have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1] at hsym
    linarith
  have hsub : T - T / 2 = T / 2 := by ring
  calc (1 / 2 : ℝ) = regularizedIncompleteBeta (T - T / 2) (T / 2) (1 / 2) := by
        rw [hsub, hhalf_eq]
    _ ≤ regularizedIncompleteBeta (T - u) u (1 / 2) :=
        regularizedIncompleteBeta_half_mono hT (half_pos hT).le hu huT

end IncompleteBetaMonotonicity

section Dirichlet

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- **Proposition 4, part 1 (Majority vote — Dirichlet S2D, repaired `prop:dirichlet`,
`main.tex:446`)**: with the half-`L¹` majority threshold `‖w‖₁ / 2` (which equals `1 / 2` a.s.
under `dirichletMeasure p`), `𝔼_{w ∼ D(p)} ℓ(h_w(x), y) = I_{1/2}(‖p‖₁ - p_F(x, y), p_F(x, y))`
for all `p ∈ ℝ_{>0}^n` (`n ≥ 1`), including boundary cases `p_F = 0` and `p_F = ‖p‖₁`. -/
theorem dirichlet_stochastic_pointwise {n : ℕ} [NeZero n] (f : Fin n → X → Y)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (z : X × Y) :
    pointwiseStochasticRisk (dirichletVoteLoss f) (dirichletMeasure p) z =
      regularizedIncompleteBeta (l1Norm p - errorWeight f p z) (errorWeight f p z) (1 / 2) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have : IsProbabilityMeasure (dirichletMeasure p) := isProbabilityMeasure_dirichletMeasure hp
  let S : Finset (Fin n) := Finset.univ.filter (fun i => f i z.1 ≠ z.2)
  have hnorm_p : l1Norm p = ∑ i : Fin n, p i := l1Norm_eq_sum_of_nonneg fun i => (hp i).le
  have hEW_p : errorWeight f p z = ∑ i ∈ S, p i := by
    rw [errorWeight_eq_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  have hdiff_p : l1Norm p - errorWeight f p z = ∑ i ∈ Sᶜ, p i := by
    rw [hnorm_p, hEW_p]
    linarith [Finset.sum_add_sum_compl S p]
  have hT_pos : 0 < ∑ i : Fin n, p i :=
    Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have hae_loss : (fun w : EuclideanSpace ℝ (Fin n) => dirichletVoteLoss f w z) =ᵐ[
      dirichletMeasure p] fun w => if (1 / 2 : ℝ) ≤ ∑ i ∈ S, w i then 1 else 0 := by
    filter_upwards [ae_pos_dirichletMeasure (a := p), ae_sum_eq_one_dirichletMeasure (a := p)]
      with w hwpos hwsum
    rw [dirichletVoteLoss_eq_ite, l1Norm_eq_sum_of_nonneg (fun i => (hwpos i).le), hwsum,
      errorWeight_eq_sum, Finset.sum_filter]
    congr 1
    refine propext ?_
    have hsum_eq : ∑ i : Fin n, (if f i z.1 ≠ z.2 then w i else 0) =
        ∑ i : Fin n, w i * (if f i z.1 ≠ z.2 then 1 else 0) :=
      Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hsum_eq]
  rw [pointwiseStochasticRisk_eq_integral, integral_congr_ae hae_loss]
  by_cases hS : S.Nonempty
  · by_cases hSc : Sᶜ.Nonempty
    · -- Interior case: `0 < p_F < ‖p‖₁`, apply `map_sum_dirichletMeasure` and `cdf_betaMeasure_eq`.
      set a : ℝ := ∑ i ∈ S, p i
      set b : ℝ := ∑ i ∈ Sᶜ, p i
      have ha : 0 < a := Finset.sum_pos (fun i _ => hp i) hS
      have hb : 0 < b := Finset.sum_pos (fun i _ => hp i) hSc
      have hlaw : HasLaw (fun w : EuclideanSpace ℝ (Fin n) => ∑ i ∈ S, w i)
          (betaMeasure a b) (dirichletMeasure p) :=
        ⟨(Finset.measurable_sum _ fun i _ => (PiLp.continuous_apply 2 _ i).measurable).aemeasurable,
          map_sum_dirichletMeasure hp hS hSc⟩
      have hset : (fun w : EuclideanSpace ℝ (Fin n) =>
          if (1 / 2 : ℝ) ≤ ∑ i ∈ S, w i then (1 : ℝ) else 0) =
          {w | (1 / 2 : ℝ) ≤ ∑ i ∈ S, w i}.indicator (fun _ => (1 : ℝ)) := by
        ext w; simp [Set.indicator]
      have hmeas_sum : Measurable (fun w : EuclideanSpace ℝ (Fin n) => ∑ i ∈ S, w i) :=
        Finset.measurable_sum _ fun i _ => (PiLp.continuous_apply 2 _ i).measurable
      have hmeas_set : MeasurableSet {w : EuclideanSpace ℝ (Fin n) | (1 / 2 : ℝ) ≤ ∑ i ∈ S, w i} :=
        measurableSet_le measurable_const hmeas_sum
      rw [hset, integral_indicator_const _ hmeas_set, smul_eq_mul, mul_one]
      have hreal : (dirichletMeasure p).real {w | (1 / 2 : ℝ) ≤ ∑ i ∈ S, w i} =
          (betaMeasure a b).real (Ici (1 / 2)) := by
        rw [hlaw.measureReal_eq (p := fun y : ℝ => (1 / 2 : ℝ) ≤ y) measurableSet_Ici]
        rfl
      have : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
      have hatom : (betaMeasure a b) {(1 / 2 : ℝ)} = 0 := by
        rw [betaMeasure_eq_withDensity_ofReal]
        exact withDensity_absolutelyContinuous volume _ Real.volume_singleton
      have hIci : (betaMeasure a b).real (Ici (1 / 2)) = (betaMeasure a b).real (Ioi (1 / 2)) := by
        have hdecomp : Ici (1 / 2 : ℝ) = {(1 / 2 : ℝ)} ∪ Ioi (1 / 2 : ℝ) := by
          ext t; simp [le_iff_eq_or_lt, eq_comm]
        rw [hdecomp, measureReal_union (by simp) measurableSet_Ioi,
          measureReal_def, hatom, ENNReal.toReal_zero, zero_add]
      have hsym := regularizedIncompleteBeta_symm ha hb (1 / 2)
      rw [hreal, hIci, measureReal_Ioi_betaMeasure ha hb (1 / 2), hdiff_p, hEW_p]
      norm_num at hsym
      linarith
    · -- Boundary case `Sᶜ = ∅` (`S = univ`, `p_F = ‖p‖₁`): both sides equal `1`.
      rw [Finset.not_nonempty_iff_eq_empty] at hSc
      have hSuniv : S = Finset.univ := by
        rw [← Finset.compl_empty, ← hSc, compl_compl]
      have hae1 : (fun w : EuclideanSpace ℝ (Fin n) =>
          if (1 / 2 : ℝ) ≤ ∑ i ∈ S, w i then (1 : ℝ) else 0) =ᵐ[dirichletMeasure p]
          fun _ => (1 : ℝ) := by
        filter_upwards [ae_sum_eq_one_dirichletMeasure (a := p)] with w hw
        rw [hSuniv, hw]
        norm_num
      rw [integral_congr_ae hae1, integral_const, probReal_univ, smul_eq_mul, one_mul,
        hdiff_p, hSc, Finset.sum_empty, hEW_p, hSuniv,
        regularizedIncompleteBeta_zero_left hT_pos (by norm_num)]
  · -- Boundary case `S = ∅` (`p_F = 0`): both sides equal `0`.
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    simp only [hS, Finset.sum_empty, hEW_p,
      regularizedIncompleteBeta_eq_zero_of_nonpos_right le_rfl]
    have hzero : (fun _ : EuclideanSpace ℝ (Fin n) =>
        if (1 / 2 : ℝ) ≤ (0 : ℝ) then (1 : ℝ) else 0) = fun _ => 0 := by
      ext _; norm_num
    rw [hzero, integral_zero]

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- `correctSet` for `dirichletVoteLoss f` at `p ∈ ℝ_{>0}^n` is `{z | p_F(z) < ‖p‖₁ / 2}`. -/
private theorem correctSet_dirichletVoteLoss {n : ℕ} (f : Fin n → X → Y) (p : Fin n → ℝ) :
    correctSet (dirichletVoteLoss f) ((EuclideanSpace.equiv (Fin n) ℝ).symm p) =
      {z | errorWeight f p z < l1Norm p / 2} := by
  ext z
  rw [mem_correctSet_iff, Set.mem_ofPred_eq, dirichletVoteLoss_eq_ite]
  have hpeq : (fun i => ((EuclideanSpace.equiv (Fin n) ℝ).symm p) i) = p := rfl
  rw [hpeq]
  split_ifs with h
  · simp [not_lt.2 h]
  · simp [lt_of_not_ge h]

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- `errorSet` for `dirichletVoteLoss f` at `p ∈ ℝ_{>0}^n` is `{z | ‖p‖₁ / 2 ≤ p_F(z)}`. -/
private theorem errorSet_dirichletVoteLoss {n : ℕ} (f : Fin n → X → Y) (p : Fin n → ℝ) :
    errorSet (dirichletVoteLoss f) ((EuclideanSpace.equiv (Fin n) ℝ).symm p) =
      {z | l1Norm p / 2 ≤ errorWeight f p z} := by
  ext z
  rw [mem_errorSet_iff, Set.mem_ofPred_eq, dirichletVoteLoss_eq_ite]
  have hpeq : (fun i => ((EuclideanSpace.equiv (Fin n) ℝ).symm p) i) = p := rfl
  rw [hpeq]
  split_ifs with h <;> simp [h]

/-- **Proposition 4, part 2 (Majority vote — Dirichlet S2D, repaired `prop:dirichlet`,
`main.tex:447`)**: `b_D^{D(p)}(h_p) = 𝔼[I_{1/2}(‖p‖₁ - p_F, p_F) | p_F < ‖p‖₁ / 2]`. -/
theorem dirichlet_correctCondRisk {n : ℕ} [NeZero n] (f : Fin n → X → Y)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (D : Measure (X × Y)) :
    correctCondRisk (dirichletVoteLoss f) D (dirichletMeasure p)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm p) =
      ∫ z, regularizedIncompleteBeta (l1Norm p - errorWeight f p z) (errorWeight f p z) (1 / 2)
        ∂(D[|{z | errorWeight f p z < l1Norm p / 2}]) := by
  rw [correctCondRisk_eq_integral, correctSet_dirichletVoteLoss]
  exact integral_congr_ae (ae_of_all _ fun z => dirichlet_stochastic_pointwise f hp z)

/-- **Proposition 4, part 3 (Majority vote — Dirichlet S2D, repaired `prop:dirichlet`,
`main.tex:448`)**: `c_D^{D(p)}(h_p) = 𝔼[I_{1/2}(‖p‖₁ - p_F, p_F) | p_F ≥ ‖p‖₁ / 2]`. -/
theorem dirichlet_errorCondRisk {n : ℕ} [NeZero n] (f : Fin n → X → Y)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) (D : Measure (X × Y)) :
    errorCondRisk (dirichletVoteLoss f) D (dirichletMeasure p)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm p) =
      ∫ z, regularizedIncompleteBeta (l1Norm p - errorWeight f p z) (errorWeight f p z) (1 / 2)
        ∂(D[|{z | l1Norm p / 2 ≤ errorWeight f p z}]) := by
  rw [errorCondRisk_eq_integral, errorSet_dirichletVoteLoss]
  exact integral_congr_ae (ae_of_all _ fun z => dirichlet_stochastic_pointwise f hp z)

/-- Joint measurability of `dirichletVoteLoss f`. -/
private theorem measurable_dirichletVoteLoss {n : ℕ} {f : Fin n → X → Y}
    (hf : ∀ i, MeasurableSet {z : X × Y | f i z.1 ≠ z.2}) :
    Measurable (Function.uncurry (dirichletVoteLoss f)) := by
  classical
  have hL1 : Measurable fun q : EuclideanSpace ℝ (Fin n) × (X × Y) =>
      l1Norm (fun i => q.1 i) / 2 := by
    have hfun : (fun q : EuclideanSpace ℝ (Fin n) × (X × Y) => l1Norm (fun i => q.1 i) / 2) =
        fun q => (∑ i : Fin n, |q.1 i|) / 2 := by
      ext q; rw [l1Norm_eq_sum]
    rw [hfun]
    exact (Finset.measurable_sum _ fun i _ => continuous_abs.measurable.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp measurable_fst)).div_const 2
  have hEW : Measurable fun q : EuclideanSpace ℝ (Fin n) × (X × Y) =>
      errorWeight f (fun i => q.1 i) q.2 := by
    have hfun : (fun q : EuclideanSpace ℝ (Fin n) × (X × Y) =>
        errorWeight f (fun i => q.1 i) q.2) = fun q => ∑ i : Fin n,
        q.1 i * ({z : X × Y | f i z.1 ≠ z.2}.indicator (fun _ => (1 : ℝ)) q.2) := by
      ext q
      rw [errorWeight_eq_sum]
      exact Finset.sum_congr rfl fun i _ => by simp [Set.indicator]
    rw [hfun]
    exact Finset.measurable_sum _ fun i _ =>
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).measurable.comp measurable_fst).mul
        ((measurable_const.indicator (hf i)).comp measurable_snd)
  have hset : MeasurableSet {q : EuclideanSpace ℝ (Fin n) × (X × Y) |
      l1Norm (fun i => q.1 i) / 2 ≤ errorWeight f (fun i => q.1 i) q.2} :=
    measurableSet_le hL1 hEW
  have hind : Function.uncurry (dirichletVoteLoss f) =
      {q : EuclideanSpace ℝ (Fin n) × (X × Y) |
        l1Norm (fun i => q.1 i) / 2 ≤ errorWeight f (fun i => q.1 i) q.2}.indicator
        (fun _ => (1 : ℝ)) := by
    ext ⟨w, z⟩
    simp [Function.uncurry, dirichletVoteLoss_eq_ite, Set.indicator]
  rw [hind]
  exact measurable_const.indicator hset

/-- Factor-2 S2D bound for Dirichlet majority votes (`main.tex:453`). -/
theorem dirichlet_factor_two_bound {n : ℕ} [NeZero n] {f : Fin n → X → Y}
    (hf : ∀ i, MeasurableSet {z : X × Y | f i z.1 ≠ z.2})
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    (D : Measure (X × Y)) [IsProbabilityMeasure D] :
    deterministicRisk (dirichletVoteLoss f) D ((EuclideanSpace.equiv (Fin n) ℝ).symm p) ≤
      2 * stochasticRisk (dirichletVoteLoss f) D (dirichletMeasure p) := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have : IsProbabilityMeasure (dirichletMeasure p) := isProbabilityMeasure_dirichletMeasure hp
  have hℓm := measurable_dirichletVoteLoss hf
  have hℓ01 : ∀ w z, dirichletVoteLoss f w z ∈ Icc (0 : ℝ) 1 := fun w z => by
    rw [dirichletVoteLoss_eq_ite]; split_ifs <;> norm_num
  have hbin : ∀ z, dirichletVoteLoss f ((EuclideanSpace.equiv (Fin n) ℝ).symm p) z = 0 ∨
      dirichletVoteLoss f ((EuclideanSpace.equiv (Fin n) ℝ).symm p) z = 1 := fun z => by
    rw [dirichletVoteLoss_eq_ite]; split_ifs <;> simp
  set E : Set (X × Y) := {z | l1Norm p / 2 ≤ errorWeight f p z}
  by_cases hE0 : D E = 0
  · have hℓp : Measurable (dirichletVoteLoss f ((EuclideanSpace.equiv (Fin n) ℝ).symm p)) :=
      hℓm.comp (measurable_const.prodMk measurable_id)
    have hdet0 : deterministicRisk (dirichletVoteLoss f) D
        ((EuclideanSpace.equiv (Fin n) ℝ).symm p) = 0 := by
      rw [deterministicRisk_eq_measureReal_errorSet hℓp hbin,
        errorSet_dirichletVoteLoss, measureReal_def, hE0, ENNReal.toReal_zero]
    rw [hdet0]
    have hstoch_nn : 0 ≤ stochasticRisk (dirichletVoteLoss f) D (dirichletMeasure p) := by
      rw [stochasticRisk_eq_integral]
      exact integral_nonneg fun w => (Cslib.MachineLearning.trueRisk_mem_Icc _ D (hℓ01 w)).1
    linarith
  · have : IsProbabilityMeasure (D[|E]) := cond_isProbabilityMeasure hE0
    have hT_pos : 0 < l1Norm p := by
      rw [l1Norm_eq_sum_of_nonneg (fun i => (hp i).le)]
      exact Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
    have hmeas_g : Measurable (pointwiseStochasticRisk (dirichletVoteLoss f)
        (dirichletMeasure p)) :=
      measurable_pointwiseStochasticRisk hℓm hℓ01 (dirichletMeasure p)
    have hfun_eq : pointwiseStochasticRisk (dirichletVoteLoss f) (dirichletMeasure p) =
        fun z => regularizedIncompleteBeta (l1Norm p - errorWeight f p z)
          (errorWeight f p z) (1 / 2) :=
      funext (dirichlet_stochastic_pointwise f hp)
    have hint : Integrable (fun z => regularizedIncompleteBeta (l1Norm p - errorWeight f p z)
        (errorWeight f p z) (1 / 2)) (D[|E]) :=
      Integrable.of_mem_Icc 0 1 (hfun_eq ▸ hmeas_g).aemeasurable
        (ae_of_all _ fun z => ⟨regularizedIncompleteBeta_nonneg _ _ _,
          regularizedIncompleteBeta_le_one _ _ _⟩)
    have hb : 0 ≤ correctCondRisk (dirichletVoteLoss f) D (dirichletMeasure p)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm p) := by
      rw [dirichlet_correctCondRisk f hp]
      exact integral_nonneg fun z => regularizedIncompleteBeta_nonneg _ _ _
    have hEm : MeasurableSet E := measurableSet_le measurable_const (measurable_errorWeight hf p)
    have hc : (1 / 2 : ℝ) ≤ errorCondRisk (dirichletVoteLoss f) D (dirichletMeasure p)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm p) := by
      rw [dirichlet_errorCondRisk f hp]
      have hae : ∀ᵐ z ∂(D[|E]), (1 / 2 : ℝ) ≤
          regularizedIncompleteBeta (l1Norm p - errorWeight f p z) (errorWeight f p z) (1 / 2) := by
        refine ae_cond_of_forall_mem hEm fun z hz => ?_
        have hEW_le : errorWeight f p z ≤ l1Norm p := by
          classical
          rw [errorWeight_eq_sum, l1Norm_eq_sum_of_nonneg (fun i => (hp i).le)]
          exact Finset.sum_le_sum fun i _ => by
            split_ifs
            · linarith
            · linarith [hp i]
        exact half_le_regularizedIncompleteBeta_half hT_pos hz hEW_le
      calc (1 / 2 : ℝ) = ∫ _z, (1 / 2 : ℝ) ∂(D[|E]) := by simp
        _ ≤ ∫ z, regularizedIncompleteBeta (l1Norm p - errorWeight f p z)
              (errorWeight f p z) (1 / 2) ∂(D[|E]) :=
            integral_mono_ae (integrable_const _) hint hae
    exact deterministicRisk_le_two_mul_stochasticRisk hℓm hℓ01 D (dirichletMeasure p) _ hbin hb hc

/-- **Proposition 5 (Weights partitioning lower bound — Dirichlet, repaired
`prop:partition_dirichlet`, `main.tex:455-460`)**: for `p ∈ ℝ_{>0}^n`, an optimal partition
`(s, sᶜ)` with `p̃ = partitionMaxSum p s`, and positive error probability
`D {p_F ≥ ‖p‖₁ / 2} ≠ 0`, `c_D^{D(p)}(h_p) ≥ I_{1/2}(‖p‖₁ - p̃, p̃)`. -/
theorem partition_lower_bound_dirichlet {n : ℕ} [NeZero n] {f : Fin n → X → Y}
    (hf : ∀ i, MeasurableSet {z : X × Y | f i z.1 ≠ z.2})
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    {s : Finset (Fin n)} (hs : IsOptimalPartition p s)
    (D : Measure (X × Y)) [IsProbabilityMeasure D]
    (hpos : D {z | l1Norm p / 2 ≤ errorWeight f p z} ≠ 0) :
    regularizedIncompleteBeta (l1Norm p - partitionMaxSum p s) (partitionMaxSum p s) (1 / 2) ≤
      errorCondRisk (dirichletVoteLoss f) D (dirichletMeasure p)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm p) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  have : IsProbabilityMeasure (dirichletMeasure p) := isProbabilityMeasure_dirichletMeasure hp
  set E : Set (X × Y) := {z | l1Norm p / 2 ≤ errorWeight f p z}
  have : IsProbabilityMeasure (D[|E]) := cond_isProbabilityMeasure hpos
  have hEm : MeasurableSet E := measurableSet_le measurable_const (measurable_errorWeight hf p)
  have hℓm := measurable_dirichletVoteLoss hf
  have hℓ01 : ∀ w z, dirichletVoteLoss f w z ∈ Icc (0 : ℝ) 1 := fun w z => by
    rw [dirichletVoteLoss_eq_ite]; split_ifs <;> norm_num
  have hmeas_g : Measurable (pointwiseStochasticRisk (dirichletVoteLoss f) (dirichletMeasure p)) :=
    measurable_pointwiseStochasticRisk hℓm hℓ01 (dirichletMeasure p)
  have hfun_eq : pointwiseStochasticRisk (dirichletVoteLoss f) (dirichletMeasure p) =
      fun z => regularizedIncompleteBeta (l1Norm p - errorWeight f p z)
        (errorWeight f p z) (1 / 2) :=
    funext (dirichlet_stochastic_pointwise f hp)
  have hint : Integrable (fun z => regularizedIncompleteBeta (l1Norm p - errorWeight f p z)
      (errorWeight f p z) (1 / 2)) (D[|E]) :=
    Integrable.of_mem_Icc 0 1 (hfun_eq ▸ hmeas_g).aemeasurable
      (ae_of_all _ fun z => ⟨regularizedIncompleteBeta_nonneg _ _ _,
        regularizedIncompleteBeta_le_one _ _ _⟩)
  have hnorm_p : l1Norm p = ∑ i : Fin n, p i := l1Norm_eq_sum_of_nonneg fun i => (hp i).le
  have hT_pos : 0 < l1Norm p := by
    rw [hnorm_p]; exact Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have hpt : ∀ z ∈ E,
      regularizedIncompleteBeta (l1Norm p - partitionMaxSum p s) (partitionMaxSum p s) (1 / 2) ≤
        regularizedIncompleteBeta (l1Norm p - errorWeight f p z) (errorWeight f p z) (1 / 2) := by
    intro z hz
    let I : Finset (Fin n) := Finset.univ.filter (fun i => f i z.1 ≠ z.2)
    have hew : errorWeight f p z = ∑ i ∈ I, p i := by
      rw [errorWeight_eq_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    have hpmax_le : partitionMaxSum p s ≤ errorWeight f p z := by
      rw [hew]
      refine partitionMaxSum_le_sum_of_half_le hs ?_
      rw [← hnorm_p, ← hew]
      exact hz
    have hpmax_nn : 0 ≤ partitionMaxSum p s := by
      have := half_sum_le_partitionMaxSum p s
      linarith [hnorm_p, hT_pos]
    have hEW_le : errorWeight f p z ≤ l1Norm p := by
      rw [errorWeight_eq_sum, hnorm_p]
      exact Finset.sum_le_sum fun i _ => by
        split_ifs
        · linarith
        · linarith [hp i]
    exact regularizedIncompleteBeta_half_mono hT_pos hpmax_nn hpmax_le hEW_le
  have hae : ∀ᵐ z ∂(D[|E]),
      regularizedIncompleteBeta (l1Norm p - partitionMaxSum p s) (partitionMaxSum p s) (1 / 2) ≤
        regularizedIncompleteBeta (l1Norm p - errorWeight f p z) (errorWeight f p z) (1 / 2) :=
    ae_cond_of_forall_mem hEm hpt
  rw [dirichlet_errorCondRisk f hp]
  calc regularizedIncompleteBeta (l1Norm p - partitionMaxSum p s) (partitionMaxSum p s) (1 / 2)
      = ∫ _z, regularizedIncompleteBeta (l1Norm p - partitionMaxSum p s)
          (partitionMaxSum p s) (1 / 2) ∂(D[|E]) := by simp
    _ ≤ ∫ z, regularizedIncompleteBeta (l1Norm p - errorWeight f p z)
          (errorWeight f p z) (1 / 2) ∂(D[|E]) :=
        integral_mono_ae (integrable_const _) hint hae

/-- Counterexample refuting the literal threshold `‖p‖₁` printed at `main.tex:439, 964`:
with `n = 2`, `p = (1, 1)` (`‖p‖₁ = 2`), and two voters where exactly one errors (`p_F = 1`),
every simplex weight `w ∼ D(p)` satisfies `errorWeight f w z ≤ 1 < 2 = ‖p‖₁`, so the literal
expected loss is `0`, whereas `I_{1/2}(‖p‖₁ - p_F, p_F) = I_{1/2}(1, 1) = 1/2 ≠ 0`. -/
theorem dirichlet_literal_threshold_counterexample :
    ∃ (f : Fin 2 → Unit → Bool) (p : Fin 2 → ℝ) (z : Unit × Bool),
      (∀ i, 0 < p i) ∧
      pointwiseStochasticRisk
          (dirichletVoteLossLiteral f ((EuclideanSpace.equiv (Fin 2) ℝ).symm p))
          (dirichletMeasure p) z ≠
        regularizedIncompleteBeta (l1Norm p - errorWeight f p z) (errorWeight f p z) (1 / 2) := by
  let f : Fin 2 → Unit → Bool := fun i _ => decide (i = 0)
  let p : Fin 2 → ℝ := fun _ => 1
  let z : Unit × Bool := ((), false)
  have hp : ∀ i : Fin 2, 0 < p i := fun _ => one_pos
  have : IsProbabilityMeasure (dirichletMeasure p) := isProbabilityMeasure_dirichletMeasure hp
  refine ⟨f, p, z, hp, ?_⟩
  have hl1 : l1Norm p = 2 := by
    rw [l1Norm_eq_sum_of_nonneg (fun i => (hp i).le)]
    norm_num [Fin.sum_univ_two, p]
  have hEW_p : errorWeight f p z = 1 := by
    rw [errorWeight_eq_sum]
    norm_num [Fin.sum_univ_two, f, p, z]
  have hrhs : regularizedIncompleteBeta (l1Norm p - errorWeight f p z)
      (errorWeight f p z) (1 / 2) = 1 / 2 := by
    rw [hl1, hEW_p]
    norm_num [regularizedIncompleteBeta_one_right]
  have hlhs : pointwiseStochasticRisk
      (dirichletVoteLossLiteral f ((EuclideanSpace.equiv (Fin 2) ℝ).symm p))
      (dirichletMeasure p) z = 0 := by
    rw [pointwiseStochasticRisk_eq_integral]
    have hae : (fun w : EuclideanSpace ℝ (Fin 2) =>
        dirichletVoteLossLiteral f ((EuclideanSpace.equiv (Fin 2) ℝ).symm p) w z) =ᵐ[
          dirichletMeasure p] fun _ => (0 : ℝ) := by
      filter_upwards [ae_pos_dirichletMeasure (a := p), ae_sum_eq_one_dirichletMeasure (a := p)]
        with w hwpos hwsum
      rw [dirichletVoteLossLiteral_eq_ite]
      have hpeq : l1Norm (fun i => ((EuclideanSpace.equiv (Fin 2) ℝ).symm p) i) = 2 := hl1
      have hew : errorWeight f (fun i => w i) z = w 0 := by
        rw [errorWeight_eq_sum]
        simp [f, z]
      have hw0_lt : w 0 < 2 := by
        have hsum2 : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hwsum
        linarith [hwpos 1]
      rw [hpeq, hew]
      exact ite_eq_right fun h => absurd h (not_le.2 hw0_lt)
    rw [integral_congr_ae hae, integral_zero]
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample refuting the literal equality at `main.tex:987`
(`min_{I} {∑_{i ∈ I} p_i | ∑_{i ∈ I} p_i ≥ ‖p‖₁} = partitionMaxSum p s`): for `n = 2` and
`p = (1, 1)` (`‖p‖₁ = 2`), every subset with sum `≥ ‖p‖₁ = 2` has sum `2`, strictly larger than
`partitionMaxSum p s = 1`. -/
theorem partition_dirichlet_literal_min_counterexample :
    ∃ (p : Fin 2 → ℝ) (s : Finset (Fin 2)),
      (∀ i, 0 < p i) ∧
      IsOptimalPartition p s ∧
      partitionMaxSum p s = 1 ∧
      ∀ I : Finset (Fin 2), l1Norm p ≤ ∑ i ∈ I, p i → ∑ i ∈ I, p i ≠ partitionMaxSum p s := by
  let p : Fin 2 → ℝ := fun _ => 1
  let s : Finset (Fin 2) := {0}
  have hp : ∀ i : Fin 2, 0 < p i := fun _ => one_pos
  have hdiff_s : partitionDiff p s = 0 := by
    rw [partitionDiff_eq_abs]
    have hc : sᶜ = ({1} : Finset (Fin 2)) := by decide
    rw [hc]
    norm_num [s, p]
  have hopt : IsOptimalPartition p s := isOptimalPartition_iff.mpr fun t => by
    rw [hdiff_s, partitionDiff_eq_abs]; exact abs_nonneg _
  have hmax : partitionMaxSum p s = 1 := by
    rw [partitionMaxSum_eq_max]
    have hc : sᶜ = ({1} : Finset (Fin 2)) := by decide
    rw [hc]
    norm_num [s, p]
  have hl1 : l1Norm p = 2 := by
    rw [l1Norm_eq_sum_of_nonneg (fun i => (hp i).le)]
    norm_num [Fin.sum_univ_two, p]
  refine ⟨p, s, hp, hopt, hmax, fun I hI => ?_⟩
  linarith

end Dirichlet

end Papers.arxiv_2510_25569
