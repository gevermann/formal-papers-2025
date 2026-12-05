module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Lan, Xin Cai, Jun Cheng, Shan Tan,
   "Mixture of Balanced Information Bottlenecks for Long-Tailed Visual Recognition",
   arXiv:2509.01804 (v1), https://arxiv.org/abs/2509.01804v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Information Bottleneck Decomposition and Data Processing Inequality

Formalizes the information-theoretic foundations of Balanced Information Bottleneck (BIB) and
Mixture of Balanced Information Bottlenecks (MBIB) from Yifan Lan, Xin Cai, Jun Cheng, and
Shan Tan, *Mixture of Balanced Information Bottlenecks for Long-Tailed Visual Recognition*
(`arXiv:2509.01804v1`):

* The Information Bottleneck (IB) objective $R_{\mathrm{IB}} = -I(Z; Y) + \beta I(X; Z)$
  (Section 1, Equation (1)) and Variational Information Bottleneck (VIB) upper bounds
  (Section 2.2, Equations (14)–(15)).
* Assumption 3.1 (sufficiency of observation $V$: $I(V; Y) = I(X; Y)$) and Theorem 3.2
  (chain-rule decomposition $I(V; Z) = I(Z; Y) + I(V; Z \mid Y)$, sufficiency-gap identity
  $|I(V; Y) - I(Z; Y)| = I(V; Y \mid Z) = H(Y \mid Z) - H(Y \mid V)$, and variational upper
  bound on $R_{\mathrm{IB}}$ in terms of the three sub-optimization objectives; Section 3.2,
  Equation (16)).
* Theorem 3.3 (Data Processing Inequality $I(V_3; Y) \le I(V_2; Y) \le I(V_1; Y)$ along
  multi-stage representations $V_1, V_2, V_3$; Section 3.3, Equation (11)).

## Main declarations

* `Papers.arxiv_2509_01804.ibObjective`,
  `Papers.arxiv_2509_01804.vib_upper_bound_representation_label`,
  `Papers.arxiv_2509_01804.vib_upper_bound_input_representation`,
  `Papers.arxiv_2509_01804.neg_mutualInfo_le_expectedCondCrossEntropy`: IB objective and
  variational upper bounds.
* `Papers.arxiv_2509_01804.IsMarkovChain3`,
  `Papers.arxiv_2509_01804.IsSufficientObservation`: conditional independence Markov chain
  $U \leftrightarrow V \leftrightarrow W$ and encoder sufficiency $I(V; Y) = I(X; Y)$.
* `Papers.arxiv_2509_01804.mutualInfo_observation_representation_eq`,
  `Papers.arxiv_2509_01804.abs_mutualInfo_sub_eq_condMutualInfo`,
  `Papers.arxiv_2509_01804.abs_mutualInfo_sub_eq_condEntropy_sub`,
  `Papers.arxiv_2509_01804.ib_objective_decomposition`: Theorem 3.2 decomposition identities.
* `Papers.arxiv_2509_01804.data_processing_inequality_markov`,
  `Papers.arxiv_2509_01804.data_processing_inequality_cascade`: Theorem 3.3 Data Processing
  Inequality for stochastic Markov chains and deterministic layer cascades.
* `Papers.arxiv_2509_01804.exists_markov_chain_strict_dpi`,
  `Papers.arxiv_2509_01804.exists_markov_chain_condMutualInfo_ne_abs_diff`: non-vacuity and
  separation witnesses on `Bool × Bool`.

## Source correspondence

* Section 1 (`\label{eq:IB}`, Equation (1) in `main.tex`,
  lines 101–105): `ibObjective`, `ibObjective_def`.
* Section 2.2 (`\label{eq14}` and Equation (15) in `main.tex`,
  lines 126–132): `vib_upper_bound_representation_label`,
  `vib_upper_bound_input_representation`, `neg_mutualInfo_le_expectedCondCrossEntropy`.
* Section 3.2 (`\label{assumption_sufficiency}`, Equation (16)
  in `main.tex`, lines 147–171 and 234): `IsSufficientObservation`,
  `mutualInfo_observation_representation_eq`, `abs_mutualInfo_sub_eq_condMutualInfo`,
  `abs_mutualInfo_sub_eq_condEntropy_sub`, `ib_objective_decomposition`.
* Section 3.3 (`\label{theorem_dpi}` in `main.tex`,
  lines 265–271): `data_processing_inequality_markov`, `data_processing_inequality_cascade`.

## Formalization Notes

* In the proof of Theorem 3.2 (`main.tex`, line 170), the text
  states that minimizing $I(v; z \mid y)$ is equivalent to minimizing $|I(v; y) - I(z; y)|$.
  Under the Markov chain $Y \leftrightarrow V \leftrightarrow Z$, one has
  $I(V; Z \mid Y) = I(V; Z) - I(Z; Y)$ whereas
  $|I(V; Y) - I(Z; Y)| = I(V; Y) - I(Z; Y) = I(V; Y \mid Z) = H(Y \mid Z) - H(Y \mid V)$
  (which agrees with line 234 of the paper). These two quantities differ whenever
  $I(V; Z) \ne I(V; Y)$, as witnessed by `exists_markov_chain_condMutualInfo_ne_abs_diff`.
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2509_01804

section IBObjectiveAndVIB

/-- The Information Bottleneck objective $R_{\mathrm{IB}} = -I(Z; Y) + \beta I(X; Z)$ for random
variables $X, Y, Z$ under probability measure $P$ and Lagrange multiplier $\beta \in \mathbb{R}$.
-/
@[expose] noncomputable def ibObjective {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (X_rv : Ω → X) (Y_rv : Ω → Y) (Z_rv : Ω → Z) (P : Measure Ω) (β : ℝ) : ℝ :=
  -(mutualInfoRV Z_rv Y_rv P).toReal + β * (mutualInfoRV X_rv Z_rv P).toReal

/-- Definitional unfolding of `ibObjective`. -/
lemma ibObjective_def {Ω X Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (X_rv : Ω → X) (Y_rv : Ω → Y) (Z_rv : Ω → Z) (P : Measure Ω) (β : ℝ) :
    ibObjective X_rv Y_rv Z_rv P β =
      -(mutualInfoRV Z_rv Y_rv P).toReal + β * (mutualInfoRV X_rv Z_rv P).toReal :=
  rfl

/-- Variational Information Bottleneck upper bound on representation-label mutual information:
for any joint law $\rho$ on $Z \times Y$ and variational marginal $q_Y$,
$I(\rho) \le D(\rho \Vert \rho_Z \otimes q_Y)$. -/
theorem vib_upper_bound_representation_label {Z Y : Type*} [MeasurableSpace Z]
    [MeasurableSpace Y] (ρ : Measure (Z × Y)) (qY : Measure Y)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure qY] :
    mutualInfo ρ ≤ klDiv ρ (ρ.fst.prod qY) :=
  mutualInfo_le_klDiv_fst_prod ρ qY

/-- Variational Information Bottleneck upper bound on input-representation mutual information:
for any joint law $\rho$ on $X \times Z$ and variational prior $r_Z$,
$I(\rho) \le D(\rho \Vert \rho_X \otimes r_Z)$. -/
theorem vib_upper_bound_input_representation {X Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Z] (ρ : Measure (X × Z)) (rZ : Measure Z)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure rZ] :
    mutualInfo ρ ≤ klDiv ρ (ρ.fst.prod rZ) :=
  mutualInfo_le_klDiv_fst_prod ρ rZ

/-- Expected conditional cross-entropy $\mathbb{E}_{P(z, y)}[-\log q(y \mid z)]$ on finite
alphabets $Z \times Y$. -/
@[expose] noncomputable def expectedCondCrossEntropy {Z Y : Type*} [Fintype Z] [Fintype Y]
    [MeasurableSpace Z] [MeasurableSpace Y] (P : Measure (Z × Y)) (q : Z → Y → ℝ) : ℝ :=
  ∑ z : Z, ∑ y : Y, P.real {(z, y)} * (-Real.log (q z y))

/-- Definitional unfolding of `expectedCondCrossEntropy`. -/
lemma expectedCondCrossEntropy_def {Z Y : Type*} [Fintype Z] [Fintype Y]
    [MeasurableSpace Z] [MeasurableSpace Y] (P : Measure (Z × Y)) (q : Z → Y → ℝ) :
    expectedCondCrossEntropy P q = ∑ z : Z, ∑ y : Y, P.real {(z, y)} * (-Real.log (q z y)) :=
  rfl

private lemma fst_real_singleton_eq_sum_zy {Z Y : Type*} [MeasurableSpace Z]
    [MeasurableSingletonClass Z] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Measure (Z × Y)) [IsFiniteMeasure P] (z : Z) :
    P.fst.real {z} = ∑ y : Y, P.real {(z, y)} := by
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton z),
    show Prod.fst ⁻¹' ({z} : Set Z) =
      (({z} : Finset Z) ×ˢ (Finset.univ : Finset Y) : Finset (Z × Y)) by
    ext ⟨z', y'⟩; simp [eq_comm],
    ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _,
    Finset.sum_product, Finset.sum_singleton]
  rfl

/-- Finite-alphabet Variational Information Bottleneck cross-entropy bound: for any joint
probability measure $P$ on $Z \times Y$ and variational conditional distribution $q(y \mid z) > 0$
with $\sum_y q(y \mid z) = 1$,
$-I_P(Z; Y) \le \mathbb{E}_{P(z, y)}[-\log q(y \mid z)]$. -/
theorem neg_mutualInfo_le_expectedCondCrossEntropy {Z Y : Type*} [Fintype Z] [Fintype Y]
    [MeasurableSpace Z] [MeasurableSingletonClass Z] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (P : Measure (Z × Y)) [IsProbabilityMeasure P]
    {q : Z → Y → ℝ} (hq_pos : ∀ z y, 0 < q z y) (hq_sum : ∀ z, ∑ y : Y, q z y = 1) :
    -(mutualInfoRV Prod.fst Prod.snd P).toReal ≤ expectedCondCrossEntropy P q := by
  have hmi : (mutualInfoRV Prod.fst Prod.snd P).toReal =
      shannonEntropyRVReal Prod.snd P - condEntropyRVReal Prod.snd Prod.fst P := by
    rw [mutualInfoRV_comm measurable_fst.aemeasurable measurable_snd.aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_snd.aemeasurable
        measurable_fst.aemeasurable]
  have hH_nonneg : 0 ≤ shannonEntropyRVReal Prod.snd P :=
    shannonEntropyReal_nonneg _
  have hcond_le : condEntropyRVReal Prod.snd Prod.fst P ≤ expectedCondCrossEntropy P q := by
    rw [condEntropyRVReal_def, condEntropyReal_def, expectedCondCrossEntropy_def]
    have hmap_snd : (P.map fun p : Z × Y ↦ (p.2, p.1)).snd = P.fst := by
      rw [Measure.snd, Measure.map_map measurable_snd
        (measurable_snd.prodMk measurable_fst), Measure.fst]
      rfl
    rw [hmap_snd]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    by_cases hz : P.fst.real {z} = 0
    · have hzy0 : ∀ y : Y, P.real {(z, y)} = 0 := fun y ↦ by
        have hle : P.real {(z, y)} ≤ P.fst.real {z} := by
          rw [fst_real_singleton_eq_sum_zy P z]
          exact Finset.single_le_sum (f := fun y' : Y ↦ P.real {(z, y')})
            (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ y)
        linarith [measureReal_nonneg (μ := P) (s := {(z, y)})]
      have hmap0 : ∀ y : Y, (P.map fun p : Z × Y ↦ (p.2, p.1)).real {(y, z)} = 0 := fun y ↦ by
        rw [Measure.real, Measure.map_apply (measurable_snd.prodMk measurable_fst)
          (measurableSet_singleton (y, z)),
          show (fun p : Z × Y ↦ (p.2, p.1)) ⁻¹' ({(y, z)} : Set (Y × Z)) = {(z, y)} by
            ext ⟨a, b⟩; simp [and_comm]]
        exact hzy0 y
      simp [hz, hzy0, hmap0]
    · have hz_pos : 0 < P.fst.real {z} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hz)
      let p_cond : Y → ℝ := fun y ↦ P.real {(z, y)} / P.fst.real {z}
      have hp_nonneg : ∀ y, 0 ≤ p_cond y := fun y ↦ div_nonneg measureReal_nonneg hz_pos.le
      have hp_sum : ∑ y : Y, p_cond y = 1 := by
        simp only [p_cond, ← Finset.sum_div, ← fst_real_singleton_eq_sum_zy P z]
        exact div_self hz
      have hkl := discreteKLDiv_nonneg hp_nonneg (fun y ↦ (hq_pos z y).le) hp_sum (hq_sum z)
        (fun y hqy ↦ absurd hqy (hq_pos z y).ne')
      rw [discreteKLDiv_eq_sum] at hkl
      have hkl_mul : 0 ≤ P.fst.real {z} * ∑ y : Y, p_cond y * Real.log (p_cond y / q z y) :=
        mul_nonneg hz_pos.le hkl
      have hrewrite_lhs : ∑ y : Y, (P.map fun p : Z × Y ↦ (p.2, p.1)).real {(y, z)} *
          Real.log (P.fst.real {z} / (P.map fun p : Z × Y ↦ (p.2, p.1)).real {(y, z)}) =
          P.fst.real {z} * ∑ y : Y, Real.negMulLog (p_cond y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hmy : (P.map fun p : Z × Y ↦ (p.2, p.1)).real {(y, z)} = P.real {(z, y)} := by
          rw [Measure.real, Measure.map_apply (measurable_snd.prodMk measurable_fst)
            (measurableSet_singleton (y, z)),
            show (fun p : Z × Y ↦ (p.2, p.1)) ⁻¹' ({(y, z)} : Set (Y × Z)) = {(z, y)} by
              ext ⟨a, b⟩; simp [and_comm]]
          rfl
        rw [hmy]
        by_cases hzy : P.real {(z, y)} = 0
        · simp [p_cond, hzy]
        · have hzy_pos : 0 < P.real {(z, y)} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hzy)
          dsimp [p_cond]
          rw [Real.negMulLog, Real.log_div hz hzy, Real.log_div hzy hz]
          field_simp [hz, hzy]
          ring
      have hrewrite_rhs : ∑ y : Y, P.real {(z, y)} * (-Real.log (q z y)) =
          P.fst.real {z} * ∑ y : Y, p_cond y * (-Real.log (q z y)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp [p_cond]
        field_simp [hz]
      have hsplit : P.fst.real {z} * ∑ y : Y, p_cond y * Real.log (p_cond y / q z y) =
          P.fst.real {z} * ∑ y : Y, p_cond y * (-Real.log (q z y)) -
          P.fst.real {z} * ∑ y : Y, Real.negMulLog (p_cond y) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hpy : p_cond y = 0
        · simp [hpy]
        · rw [Real.negMulLog, Real.log_div hpy (hq_pos z y).ne']
          ring
      rw [hrewrite_lhs, hrewrite_rhs]
      linarith
  linarith

end IBObjectiveAndVIB

section MarkovDefinitions

variable {Ω X W Z : Type*} [MeasurableSpace Ω]
  [Fintype X] [MeasurableSpace X]
  [Fintype W] [MeasurableSpace W]
  [Fintype Z] [MeasurableSpace Z]

/-- Three-variable Markov chain $U \leftrightarrow V \leftrightarrow T$: random variables $U$
and $T$ are conditionally independent given $V$, expressed via vanishing conditional mutual
information $I_P(U; T \mid V) = 0$. -/
@[expose] def IsMarkovChain3 (U : Ω → X) (V : Ω → W) (T : Ω → Z) (P : Measure Ω) : Prop :=
  condMutualInfoRVReal U T V P = 0

/-- Definitional unfolding of `IsMarkovChain3`. -/
lemma isMarkovChain3_def (U : Ω → X) (V : Ω → W) (T : Ω → Z) (P : Measure Ω) :
    IsMarkovChain3 U V T P = (condMutualInfoRVReal U T V P = 0) :=
  rfl

/-- Sufficiency of an observation $V$ with respect to input $X$ and target $Y$: the encoder
observation $V$ retains all label-relevant mutual information from $X$, i.e.,
$I(V; Y) = I(X; Y)$. -/
@[expose] def IsSufficientObservation {Ω' X' V' Y' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace X'] [MeasurableSpace V'] [MeasurableSpace Y']
    (X_rv : Ω' → X') (V_rv : Ω' → V') (Y_rv : Ω' → Y') (P : Measure Ω') : Prop :=
  mutualInfoRV V_rv Y_rv P = mutualInfoRV X_rv Y_rv P

/-- Definitional unfolding of `IsSufficientObservation`. -/
lemma isSufficientObservation_def {Ω' X' V' Y' : Type*} [MeasurableSpace Ω']
    [MeasurableSpace X'] [MeasurableSpace V'] [MeasurableSpace Y']
    (X_rv : Ω' → X') (V_rv : Ω' → V') (Y_rv : Ω' → Y') (P : Measure Ω') :
    IsSufficientObservation X_rv V_rv Y_rv P =
      (mutualInfoRV V_rv Y_rv P = mutualInfoRV X_rv Y_rv P) :=
  rfl

end MarkovDefinitions

section MarkovAndDecomposition

variable {Ω X Y V Z V₁ V₂ V₃ : Type*} [MeasurableSpace Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [Fintype V₁] [MeasurableSpace V₁] [MeasurableSingletonClass V₁]
  [Fintype V₂] [MeasurableSpace V₂] [MeasurableSingletonClass V₂]
  [Fintype V₃] [MeasurableSpace V₃] [MeasurableSingletonClass V₃]

/-- Symmetry of the Markov chain relation: $U \leftrightarrow V \leftrightarrow W$ holds if and
only if $W \leftrightarrow V \leftrightarrow U$. -/
theorem isMarkovChain3_comm {U : Ω → X} {V_rv : Ω → V} {W : Ω → Z} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V_rv P) (hW : AEMeasurable W P) :
    IsMarkovChain3 U V_rv W P ↔ IsMarkovChain3 W V_rv U P := by
  rw [isMarkovChain3_def, isMarkovChain3_def, condMutualInfoRVReal_comm hU hW hV]

/-- Any deterministic measurable layer transformation $W = \phi \circ V$ forms a Markov chain
$U \leftrightarrow V \leftrightarrow (\phi \circ V)$ with any random variable $U$. -/
theorem isMarkovChain3_of_comp {U : Ω → X} {V_rv : Ω → V} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V_rv P) {φ : V → Z} (hφ : Measurable φ) :
    IsMarkovChain3 U V_rv (φ ∘ V_rv) P := by
  rw [isMarkovChain3_def, condMutualInfoRVReal_def,
    condEntropyRVReal_prod_left hU (hφ.comp_aemeasurable hV) hV,
    condEntropyRVReal_comp_self hφ hV, zero_add]
  have h1 : condEntropyRVReal U (fun ω ↦ ((φ ∘ V_rv) ω, V_rv ω)) P ≤ condEntropyRVReal U V_rv P :=
    condEntropyRVReal_prod_right_le hU (hφ.comp_aemeasurable hV) hV
  have h2 : condEntropyRVReal U V_rv P ≤ condEntropyRVReal U (fun ω ↦ ((φ ∘ V_rv) ω, V_rv ω)) P :=
    condEntropyRVReal_le_comp_right (h := fun v : V ↦ (φ v, v)) hU hV
      (hφ.prodMk measurable_id)
  have heq : condEntropyRVReal U (fun ω ↦ ((φ ∘ V_rv) ω, V_rv ω)) P = condEntropyRVReal U V_rv P :=
    le_antisymm h1 h2
  linarith

/-- Chain-rule decomposition of $I(V; Z)$: under the Markov chain
$Y \leftrightarrow V \leftrightarrow Z$, mutual information between observation $V$ and
representation $Z$ decomposes as $I(V; Z) = I(Z; Y) + I(V; Z \mid Y)$. -/
theorem mutualInfo_observation_representation_eq {Y_rv : Ω → Y} {V_rv : Ω → V} {Z_rv : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hY : AEMeasurable Y_rv P)
    (hV : AEMeasurable V_rv P) (hZ : AEMeasurable Z_rv P)
    (hmc : IsMarkovChain3 Y_rv V_rv Z_rv P) :
    (mutualInfoRV V_rv Z_rv P).toReal =
      (mutualInfoRV Z_rv Y_rv P).toReal + condMutualInfoRVReal V_rv Z_rv Y_rv P := by
  have hmc0 : condMutualInfoRVReal Y_rv Z_rv V_rv P = 0 := hmc
  have h1 := toReal_mutualInfoRV_eq_add_sub_joint hV hZ
  have h2 := toReal_mutualInfoRV_eq_add_sub_joint hZ hY
  have h3 := condMutualInfoRVReal_eq_joint hV hZ hY
  have h4 := condMutualInfoRVReal_eq_joint hY hZ hV
  have hVY : shannonEntropyRVReal (fun ω ↦ (V_rv ω, Y_rv ω)) P =
      shannonEntropyRVReal (fun ω ↦ (Y_rv ω, V_rv ω)) P := by
    change shannonEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (Y_rv ω, V_rv ω)) P = _
    exact shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm (hY.prodMk hV)
  have hZV : shannonEntropyRVReal (fun ω ↦ (Z_rv ω, V_rv ω)) P =
      shannonEntropyRVReal (fun ω ↦ (V_rv ω, Z_rv ω)) P := by
    change shannonEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (V_rv ω, Z_rv ω)) P = _
    exact shannonEntropyRVReal_comp_equiv MeasurableEquiv.prodComm (hV.prodMk hZ)
  let e : (V × Z) × Y ≃ᵐ (Y × Z) × V :=
    (MeasurableEquiv.prodAssoc).trans
      (((MeasurableEquiv.refl V).prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodComm)
  have hVZY : shannonEntropyRVReal (fun ω ↦ ((V_rv ω, Z_rv ω), Y_rv ω)) P =
      shannonEntropyRVReal (fun ω ↦ ((Y_rv ω, Z_rv ω), V_rv ω)) P := by
    have hcomp : (fun ω ↦ ((Y_rv ω, Z_rv ω), V_rv ω)) =
        e ∘ fun ω ↦ ((V_rv ω, Z_rv ω), Y_rv ω) := by
      funext ω
      rfl
    rw [hcomp]
    exact (shannonEntropyRVReal_comp_equiv e ((hV.prodMk hZ).prodMk hY)).symm
  linarith

/-- Under the Markov chain $Y \leftrightarrow V \leftrightarrow Z$, the mutual information gap
$I(V; Y) - I(Z; Y)$ equals the conditional mutual information $I(V; Y \mid Z) \ge 0$, and hence
equals $|I(V; Y) - I(Z; Y)|$. -/
theorem abs_mutualInfo_sub_eq_condMutualInfo {Y_rv : Ω → Y} {V_rv : Ω → V} {Z_rv : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hY : AEMeasurable Y_rv P)
    (hV : AEMeasurable V_rv P) (hZ : AEMeasurable Z_rv P)
    (hmc : IsMarkovChain3 Y_rv V_rv Z_rv P) :
    |(mutualInfoRV V_rv Y_rv P).toReal - (mutualInfoRV Z_rv Y_rv P).toReal| =
      condMutualInfoRVReal V_rv Y_rv Z_rv P := by
  have hsym : IsMarkovChain3 Z_rv V_rv Y_rv P :=
    (isMarkovChain3_comm hY hV hZ).1 hmc
  have h1 := mutualInfo_observation_representation_eq hZ hV hY hsym
  rw [mutualInfoRV_comm hY hZ] at h1
  have hnonneg : 0 ≤ condMutualInfoRVReal V_rv Y_rv Z_rv P :=
    condMutualInfoRVReal_nonneg hV hY hZ
  have hdiff : (mutualInfoRV V_rv Y_rv P).toReal - (mutualInfoRV Z_rv Y_rv P).toReal =
      condMutualInfoRVReal V_rv Y_rv Z_rv P := by linarith
  rw [hdiff, abs_of_nonneg hnonneg]

/-- Conditional-entropy equivalence for $|I(V; Y) - I(Z; Y)|$: under
$Y \leftrightarrow V \leftrightarrow Z$, $|I(V; Y) - I(Z; Y)| = H(Y \mid Z) - H(Y \mid V)$,
so matching $H(Y \mid Z)$ to $H(Y \mid V)$ minimizes $|I(V; Y) - I(Z; Y)|$. -/
theorem abs_mutualInfo_sub_eq_condEntropy_sub {Y_rv : Ω → Y} {V_rv : Ω → V} {Z_rv : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hY : AEMeasurable Y_rv P)
    (hV : AEMeasurable V_rv P) (hZ : AEMeasurable Z_rv P)
    (hmc : IsMarkovChain3 Y_rv V_rv Z_rv P) :
    |(mutualInfoRV V_rv Y_rv P).toReal - (mutualInfoRV Z_rv Y_rv P).toReal| =
      condEntropyRVReal Y_rv Z_rv P - condEntropyRVReal Y_rv V_rv P := by
  rw [abs_mutualInfo_sub_eq_condMutualInfo hY hV hZ hmc,
    condMutualInfoRVReal_comm hV hY hZ, condMutualInfoRVReal_eq_cond_sub hY hV hZ]
  have hVZ : condEntropyRVReal Y_rv (fun ω ↦ (V_rv ω, Z_rv ω)) P =
      condEntropyRVReal Y_rv (fun ω ↦ (Z_rv ω, V_rv ω)) P := by
    change condEntropyRVReal Y_rv (MeasurableEquiv.prodComm ∘ fun ω ↦ (Z_rv ω, V_rv ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hY (hZ.prodMk hV)
  have hmc_sub := condMutualInfoRVReal_eq_cond_sub hY hZ hV
  rw [isMarkovChain3_def] at hmc
  linarith

/-- One-step Data Processing Inequality: under the Markov chain
$Y \leftrightarrow V_1 \leftrightarrow V_2$, mutual information with $Y$ cannot increase:
$I(V_2; Y) \le I(V_1; Y)$. -/
theorem dpi_step_of_isMarkovChain3 {Y_rv : Ω → Y} {V₁_rv : Ω → V₁} {V₂_rv : Ω → V₂}
    {P : Measure Ω} [IsProbabilityMeasure P] (hY : AEMeasurable Y_rv P)
    (hV₁ : AEMeasurable V₁_rv P) (hV₂ : AEMeasurable V₂_rv P)
    (hmc : IsMarkovChain3 Y_rv V₁_rv V₂_rv P) :
    (mutualInfoRV V₂_rv Y_rv P).toReal ≤ (mutualInfoRV V₁_rv Y_rv P).toReal := by
  have h1 : (mutualInfoRV V₁_rv Y_rv P).toReal =
      shannonEntropyRVReal Y_rv P - condEntropyRVReal Y_rv V₁_rv P := by
    rw [mutualInfoRV_comm hV₁ hY, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hV₁]
  have h2 : (mutualInfoRV V₂_rv Y_rv P).toReal =
      shannonEntropyRVReal Y_rv P - condEntropyRVReal Y_rv V₂_rv P := by
    rw [mutualInfoRV_comm hV₂ hY, toReal_mutualInfoRV_eq_sub_condEntropyRVReal hY hV₂]
  have hcond_sub := condMutualInfoRVReal_eq_cond_sub hY hV₂ hV₁
  rw [isMarkovChain3_def] at hmc
  have hle := condEntropyRVReal_prod_right_le hY hV₁ hV₂
  have hswap : condEntropyRVReal Y_rv (fun ω ↦ (V₂_rv ω, V₁_rv ω)) P =
      condEntropyRVReal Y_rv (fun ω ↦ (V₁_rv ω, V₂_rv ω)) P := by
    change condEntropyRVReal Y_rv (MeasurableEquiv.prodComm ∘ fun ω ↦ (V₁_rv ω, V₂_rv ω)) P = _
    exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hY (hV₁.prodMk hV₂)
  linarith

/-- Decomposition of the Information Bottleneck objective under observation sufficiency
($I(V; Y) = I(X; Y)$) and the Markov chains $X \leftrightarrow V \leftrightarrow Z$ and
$Y \leftrightarrow V \leftrightarrow Z$:
1. $I(V; Z) = I(Z; Y) + I(V; Z \mid Y)$;
2. $|I(V; Y) - I(Z; Y)| = I(X; Y) - I(Z; Y)$;
3. For $\beta \ge 0$, $R_{\mathrm{IB}} \le -(1 - \beta) I(Z; Y) + \beta I(V; Z \mid Y)$, with
   equality whenever $I(X; Z) = I(V; Z)$. -/
theorem ib_objective_decomposition {X_rv : Ω → X} {Y_rv : Ω → Y} {V_rv : Ω → V} {Z_rv : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X_rv P)
    (hY : AEMeasurable Y_rv P) (hV : AEMeasurable V_rv P) (hZ : AEMeasurable Z_rv P)
    (hsuff : IsSufficientObservation X_rv V_rv Y_rv P)
    (hmc_XVZ : IsMarkovChain3 X_rv V_rv Z_rv P)
    (hmc_YVZ : IsMarkovChain3 Y_rv V_rv Z_rv P) {β : ℝ} (hβ : 0 ≤ β) :
    (mutualInfoRV V_rv Z_rv P).toReal =
      (mutualInfoRV Z_rv Y_rv P).toReal + condMutualInfoRVReal V_rv Z_rv Y_rv P ∧
    |(mutualInfoRV V_rv Y_rv P).toReal - (mutualInfoRV Z_rv Y_rv P).toReal| =
      (mutualInfoRV X_rv Y_rv P).toReal - (mutualInfoRV Z_rv Y_rv P).toReal ∧
    ibObjective X_rv Y_rv Z_rv P β ≤
      -(1 - β) * (mutualInfoRV Z_rv Y_rv P).toReal + β * condMutualInfoRVReal V_rv Z_rv Y_rv P := by
  have heq16 := mutualInfo_observation_representation_eq hY hV hZ hmc_YVZ
  have hle_ZY : (mutualInfoRV Z_rv Y_rv P).toReal ≤ (mutualInfoRV V_rv Y_rv P).toReal :=
    dpi_step_of_isMarkovChain3 hY hV hZ hmc_YVZ
  have habs_diff : |(mutualInfoRV V_rv Y_rv P).toReal - (mutualInfoRV Z_rv Y_rv P).toReal| =
      (mutualInfoRV V_rv Y_rv P).toReal - (mutualInfoRV Z_rv Y_rv P).toReal :=
    abs_of_nonneg (sub_nonneg.2 hle_ZY)
  rw [isSufficientObservation_def] at hsuff
  have hXVZ := mutualInfo_observation_representation_eq hX hV hZ hmc_XVZ
  have hVZ_nonneg : 0 ≤ condMutualInfoRVReal V_rv Z_rv X_rv P :=
    condMutualInfoRVReal_nonneg hV hZ hX
  have hXZ_le : (mutualInfoRV X_rv Z_rv P).toReal ≤ (mutualInfoRV V_rv Z_rv P).toReal := by
    rw [mutualInfoRV_comm hX hZ]
    linarith
  refine ⟨heq16, ?_, ?_⟩
  · rw [habs_diff, hsuff]
  · rw [ibObjective_def]
    calc -(mutualInfoRV Z_rv Y_rv P).toReal + β * (mutualInfoRV X_rv Z_rv P).toReal
        ≤ -(mutualInfoRV Z_rv Y_rv P).toReal + β * (mutualInfoRV V_rv Z_rv P).toReal := by
          gcongr
      _ = -(1 - β) * (mutualInfoRV Z_rv Y_rv P).toReal +
            β * condMutualInfoRVReal V_rv Z_rv Y_rv P := by
          rw [heq16]
          ring

/-- Data Processing Inequality for multi-layer representations (Markov form): along a cascade of
intermediate representations $V_1, V_2, V_3$ satisfying $Y \leftrightarrow V_1 \leftrightarrow V_2$
and $Y \leftrightarrow V_2 \leftrightarrow V_3$, $I(V_3; Y) \le I(V_2; Y) \le I(V_1; Y)$. -/
theorem data_processing_inequality_markov {Y_rv : Ω → Y} {V₁_rv : Ω → V₁}
    {V₂_rv : Ω → V₂} {V₃_rv : Ω → V₃} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y_rv P) (hV₁ : AEMeasurable V₁_rv P)
    (hV₂ : AEMeasurable V₂_rv P) (hV₃ : AEMeasurable V₃_rv P)
    (hmc₁₂ : IsMarkovChain3 Y_rv V₁_rv V₂_rv P)
    (hmc₂₃ : IsMarkovChain3 Y_rv V₂_rv V₃_rv P) :
    (mutualInfoRV V₃_rv Y_rv P).toReal ≤ (mutualInfoRV V₂_rv Y_rv P).toReal ∧
    (mutualInfoRV V₂_rv Y_rv P).toReal ≤ (mutualInfoRV V₁_rv Y_rv P).toReal :=
  ⟨dpi_step_of_isMarkovChain3 hY hV₂ hV₃ hmc₂₃,
   dpi_step_of_isMarkovChain3 hY hV₁ hV₂ hmc₁₂⟩

/-- Data Processing Inequality for deterministic partial networks: when $V_2 = \phi_2 \circ V_1$
and $V_3 = \phi_3 \circ V_2$ are obtained by measurable layer transformations $\phi_2, \phi_3$,
$I(V_3; Y) \le I(V_2; Y) \le I(V_1; Y)$ holds in `ℝ≥0∞` without finite-alphabet restrictions.
-/
theorem data_processing_inequality_cascade {Ω' Y' U₁ U₂ U₃ : Type*}
    [MeasurableSpace Ω'] [MeasurableSpace Y'] [MeasurableSpace U₁]
    [MeasurableSpace U₂] [MeasurableSpace U₃]
    {Y_rv : Ω' → Y'} {V₁_rv : Ω' → U₁} {P : Measure Ω'} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y_rv P) (hV₁ : AEMeasurable V₁_rv P)
    {φ₂ : U₁ → U₂} {φ₃ : U₂ → U₃} (hφ₂ : Measurable φ₂) (hφ₃ : Measurable φ₃) :
    mutualInfoRV (φ₃ ∘ φ₂ ∘ V₁_rv) Y_rv P ≤ mutualInfoRV (φ₂ ∘ V₁_rv) Y_rv P ∧
    mutualInfoRV (φ₂ ∘ V₁_rv) Y_rv P ≤ mutualInfoRV V₁_rv Y_rv P := by
  have h1 : mutualInfoRV (φ₂ ∘ V₁_rv) Y_rv P ≤ mutualInfoRV V₁_rv Y_rv P := by
    simpa [Function.id_comp] using mutualInfoRV_comp_le hV₁ hY hφ₂ measurable_id
  have h2 : mutualInfoRV (φ₃ ∘ (φ₂ ∘ V₁_rv)) Y_rv P ≤ mutualInfoRV (φ₂ ∘ V₁_rv) Y_rv P := by
    simpa [Function.id_comp] using
      mutualInfoRV_comp_le (hφ₂.comp_aemeasurable hV₁) hY hφ₃ measurable_id
  exact ⟨h2, h1⟩

end MarkovAndDecomposition

section Witnesses

private noncomputable def uniformBoolProd : Measure (Bool × Bool) :=
  (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure

private instance instIsProbabilityMeasureUniformBoolProd :
    IsProbabilityMeasure uniformBoolProd := by
  unfold uniformBoolProd
  infer_instance

private lemma shannonEntropyRVReal_fst_uniformBoolProd :
    shannonEntropyRVReal (Prod.fst : Bool × Bool → Bool) uniformBoolProd = Real.log 2 := by
  rw [shannonEntropyRVReal_def, uniformBoolProd, Measure.map_fst_prod, measure_univ, one_smul,
    shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl,
    Fintype.card_bool, Nat.cast_ofNat]

private lemma mutualInfoRV_fst_fst_uniformBoolProd :
    (mutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.fst uniformBoolProd).toReal =
      Real.log 2 := by
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_fst.aemeasurable
    measurable_fst.aemeasurable,
    show condEntropyRVReal (Prod.fst : Bool × Bool → Bool) Prod.fst uniformBoolProd = 0 by
      simpa using condEntropyRVReal_comp_self (P := uniformBoolProd) measurable_id
        measurable_fst.aemeasurable,
    sub_zero, shannonEntropyRVReal_fst_uniformBoolProd]

/-- Joint non-vacuity witness for the multi-layer Data Processing Inequality: on `Bool × Bool`
with independent fair bits, taking $Y = b_1$, $V_1 = (b_1, b_2)$, $V_2 = b_1$, and
$V_3 = \mathrm{false}$ yields a valid Markov chain $Y \leftrightarrow V_1 \leftrightarrow V_2
\leftrightarrow V_3$ with $I(V_3; Y) \le I(V_2; Y) \le I(V_1; Y)$ and strict drop
$0 = I(V_3; Y) < I(V_2; Y)$. -/
theorem exists_markov_chain_strict_dpi :
    ∃ (P : Measure (Bool × Bool)) (Y_rv : Bool × Bool → Bool)
      (V₁_rv : Bool × Bool → Bool × Bool) (V₂_rv : Bool × Bool → Bool)
      (V₃_rv : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧
      IsMarkovChain3 Y_rv V₁_rv V₂_rv P ∧
      IsMarkovChain3 Y_rv V₂_rv V₃_rv P ∧
      (mutualInfoRV V₃_rv Y_rv P).toReal < (mutualInfoRV V₂_rv Y_rv P).toReal ∧
      (mutualInfoRV V₂_rv Y_rv P).toReal ≤ (mutualInfoRV V₁_rv Y_rv P).toReal := by
  have hmc12 : IsMarkovChain3 (Prod.fst : Bool × Bool → Bool) id Prod.fst uniformBoolProd :=
    isMarkovChain3_of_comp (U := (Prod.fst : Bool × Bool → Bool))
      (V_rv := (id : Bool × Bool → Bool × Bool)) (φ := (Prod.fst : Bool × Bool → Bool))
      measurable_fst.aemeasurable measurable_id.aemeasurable measurable_fst
  have hmc23 : IsMarkovChain3 (Prod.fst : Bool × Bool → Bool) Prod.fst (fun _ ↦ false)
      uniformBoolProd :=
    isMarkovChain3_of_comp (U := (Prod.fst : Bool × Bool → Bool))
      (V_rv := (Prod.fst : Bool × Bool → Bool)) (φ := fun _ : Bool ↦ false)
      measurable_fst.aemeasurable measurable_fst.aemeasurable measurable_const
  have hmi3 :
      (mutualInfoRV (fun _ : Bool × Bool ↦ false) Prod.fst uniformBoolProd).toReal = 0 := by
    rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal measurable_const.aemeasurable
      measurable_fst.aemeasurable, shannonEntropyRVReal_const, condEntropyRVReal_const_left _
      measurable_fst.aemeasurable, sub_self]
  refine ⟨uniformBoolProd, Prod.fst, id, Prod.fst, fun _ ↦ false, inferInstance,
    hmc12, hmc23, ?_, ?_⟩
  · rw [hmi3, mutualInfoRV_fst_fst_uniformBoolProd]
    exact Real.log_pos (by norm_num)
  · exact dpi_step_of_isMarkovChain3 measurable_fst.aemeasurable measurable_id.aemeasurable
      measurable_fst.aemeasurable hmc12

/-- Separation witness between conditional mutual information $I(V; Z \mid Y)$ and the mutual
information gap $|I(V; Y) - I(Z; Y)|$: on `Bool × Bool` with independent fair bits, setting
$Y = b_1$, $V = b_1$, and $Z = b_2$ satisfies the Markov chain $Y \leftrightarrow V
\leftrightarrow Z$ and gives $I(V; Z \mid Y) = 0$, whereas
$|I(V; Y) - I(Z; Y)| = \log 2 \ne 0$. -/
theorem exists_markov_chain_condMutualInfo_ne_abs_diff :
    ∃ (P : Measure (Bool × Bool)) (Y_rv V_rv Z_rv : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧
      IsMarkovChain3 Y_rv V_rv Z_rv P ∧
      condMutualInfoRVReal V_rv Z_rv Y_rv P = 0 ∧
      |(mutualInfoRV V_rv Y_rv P).toReal - (mutualInfoRV Z_rv Y_rv P).toReal| = Real.log 2 := by
  have hmc_YVZ : IsMarkovChain3 (Prod.fst : Bool × Bool → Bool) Prod.fst Prod.snd
      uniformBoolProd := by
    rw [isMarkovChain3_def,
      condMutualInfoRVReal_comm measurable_fst.aemeasurable measurable_snd.aemeasurable
        measurable_fst.aemeasurable,
      condMutualInfoRVReal_eq_cond_sub measurable_snd.aemeasurable measurable_fst.aemeasurable
        measurable_fst.aemeasurable, sub_eq_zero]
    refine le_antisymm ?_ ?_
    · exact condEntropyRVReal_le_comp_right (U := (Prod.snd : Bool × Bool → Bool))
        (V := (Prod.fst : Bool × Bool → Bool)) (h := fun b : Bool ↦ (b, b))
        measurable_snd.aemeasurable measurable_fst.aemeasurable
        (measurable_id.prodMk measurable_id)
    · exact condEntropyRVReal_le_comp_right (U := (Prod.snd : Bool × Bool → Bool))
        (V := fun ω : Bool × Bool ↦ (ω.1, ω.1)) (h := (Prod.fst : Bool × Bool → Bool))
        measurable_snd.aemeasurable
        (measurable_fst.aemeasurable.prodMk measurable_fst.aemeasurable) measurable_fst
  have hmi_ZY : (mutualInfoRV (Prod.snd : Bool × Bool → Bool) Prod.fst uniformBoolProd).toReal =
      0 := by
    have hind : (Prod.snd : Bool × Bool → Bool) ⟂ᵢ[uniformBoolProd] Prod.fst :=
      (indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
        measurable_fst.aemeasurable).2 (by
          rw [uniformBoolProd, ← Measure.snd, ← Measure.fst, Measure.fst_prod, Measure.snd_prod,
            show (((PMF.uniformFintype Bool).toMeasure.prod
              (PMF.uniformFintype Bool).toMeasure).map fun z : Bool × Bool ↦ (z.2, z.1)) =
              ((PMF.uniformFintype Bool).toMeasure.prod
                (PMF.uniformFintype Bool).toMeasure).map Prod.swap from rfl,
            Measure.prod_swap])
    have h0 := (mutualInfoRV_eq_zero_iff_indepFun measurable_snd.aemeasurable
      measurable_fst.aemeasurable).2 hind
    rw [h0, ENNReal.toReal_zero]
  refine ⟨uniformBoolProd, Prod.fst, Prod.fst, Prod.snd, inferInstance, hmc_YVZ, hmc_YVZ, ?_⟩
  rw [mutualInfoRV_fst_fst_uniformBoolProd, hmi_ZY, sub_zero,
    abs_of_pos (Real.log_pos (by norm_num))]

end Witnesses

end Papers.arxiv_2509_01804

end
