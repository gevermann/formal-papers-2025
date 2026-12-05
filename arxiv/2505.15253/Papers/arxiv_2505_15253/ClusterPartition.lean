module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Leblanc, "Exponential moments for
   Hawkes processes under minimal assumptions", arXiv:2505.15253 (v1),
   https://arxiv.org/abs/2505.15253v1, DOI: https://doi.org/10.1214/24-ECP625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15253.ClusterTree
public import Papers.arxiv_2505_15253.PredictableIntensity

/-!
# Multitype Poisson Cluster Counts and Exponential Moment Partition Bounds (`arXiv:2505.15253v1`)

Abstract law-level characterization of multitype `Pois(h)`-clusters, window counts, cluster linear
functionals, total-progeny distribution identity, and shifted-grid exponential moment partition
inequalities for Théo Leblanc, *Exponential moments for Hawkes processes under minimal assumptions*
(`moment_exp_ECP_post_print.tex`, lines 200–207, 388–439, 503–523):

* Law-level predicate `IsPoissonCluster` and canonical realization theorem
  `isPoissonCluster_canonical` on `ClusterSample M`.
* Window point sets `clusterWindowSet` and counts
  `clusterCount`, total-progeny equality
  `identDistrib_clusterCount_Ici_zero_ncard`, and Gelfand power bound
  `integral_exp_mul_clusterCount_Ici_zero_le_rpow_of_isPoissonCluster`.
* Shifted-grid exponential moment partition inequality in both
  Lebesgue (`tsum_lintegral_exp_clusterCount_sub_one_le`) and Bochner
  (`tsum_integral_exp_clusterCount_sub_one_le`) forms.
* Extended cluster functional `clusterFunctionalENN` and `ℤ`-grid periodic
  partition bound `tsum_int_lintegral_exp_clusterFunctionalENN_sub_one_le` for the
  functional exponential moment theorem.

## Main declarations

* `IsPoissonCluster`, `isPoissonCluster_canonical`.
* `clusterWindowSet`, `clusterCount`,
  `measurable_clusterCount`,
  `ae_clusterCount_Ici_zero_eq_ncard_of_isPoissonCluster`,
  `identDistrib_clusterCount_Ici_zero_ncard`,
  `integrable_exp_mul_clusterCount_Ici_zero_of_isPoissonCluster`,
  `integral_exp_mul_clusterCount_Ici_zero_le_rpow_of_isPoissonCluster`.
* `sum_sub_one_le_prod_sub_one_real`,
  `sum_sub_one_le_prod_sub_one_ennreal`,
  `tsum_lintegral_exp_clusterCount_sub_one_le`,
  `summable_integral_exp_clusterCount_sub_one`,
  `tsum_integral_exp_clusterCount_sub_one_le`.
* `clusterFunctionalENN`, `measurable_clusterFunctionalENN`,
  `tsum_int_lintegral_exp_clusterFunctionalENN_sub_one_le`.

## Source correspondence

* `moment_exp_ECP_post_print.tex`:
  * Section 2 cluster law (lines 200–207): `IsPoissonCluster`,
    `isPoissonCluster_canonical`.
  *  (lines 388–405):
    `sum_sub_one_le_prod_sub_one_real`,
    `sum_sub_one_le_prod_sub_one_ennreal`,
    `tsum_lintegral_exp_clusterCount_sub_one_le`,
    `summable_integral_exp_clusterCount_sub_one`,
    `tsum_integral_exp_clusterCount_sub_one_le`.
  *  (line 421) and  (line 437):
    `clusterCount_Ici_zero_eq_ncard`,
    `ae_clusterCount_Ici_zero_eq_ncard_of_isPoissonCluster`,
    `identDistrib_clusterCount_Ici_zero_ncard`,
    `integral_exp_mul_clusterCount_Ici_zero_le_rpow_of_isPoissonCluster`.
  * Section 3.3 functional cluster discretization (lines 508–520):
    `clusterFunctionalENN`,
    `tsum_int_lintegral_exp_clusterFunctionalENN_sub_one_le`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Set TauCeti.Probability ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2505_15253

/-! ### 1. Abstract `IsPoissonCluster` predicate and canonical realization -/

section IsPoissonCluster

/-- Abstract law-level predicate for a multitype `Pois(h)`-cluster `(T, tp, bd)` on `(Ω, P)`
rooted at `(m₀, t₀)`. -/
def IsPoissonCluster {Ω M : Type*} [MeasurableSpace Ω] [Fintype M] (P : Measure Ω)
    (h : M → M → ℝ≥0 → ℝ≥0) (m₀ : M) (t₀ : ℝ) (T : Ω → Set (List ℕ))
    (tp : Ω → List ℕ → M) (bd : Ω → List ℕ → ℝ) : Prop :=
  (∀ m₁ m₂ : M, hawkesL1NormENN h m₁ m₂ < ⊤) ∧
  IsPoissonGWTree P (hawkesMatrix h) m₀ T tp ∧
  (∀ u : List ℕ, Measurable ({ω | u ∈ T ω}.indicator fun ω ↦ bd ω u)) ∧
  (∀ᵐ ω ∂P, bd ω [] = t₀ ∧ (∀ u ∈ T ω, t₀ ≤ bd ω u) ∧ Set.InjOn (bd ω) (T ω)) ∧
  ∀ (n : ℕ) (S : Finset (List ℕ)), (∀ u ∈ S, u.length ≤ n) →
    ∀ (τ : S → M) (B : {v : S // v.1 ≠ [] ∧ v.1.dropLast ∈ S} → Set ℝ),
      (∀ v, MeasurableSet (B v)) →
      P ({ω | (∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)) ∧
            ∀ u : S, tp ω u.1 = τ u} ∩
          {ω | ∀ v : {v : S // v.1 ≠ [] ∧ v.1.dropLast ∈ S},
            bd ω v.1.1 - bd ω v.1.1.dropLast ∈ B v}) =
        P {ω | (∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)) ∧
            ∀ u : S, tp ω u.1 = τ u} *
          ∏ v : {v : S // v.1 ≠ [] ∧ v.1.dropLast ∈ S},
            ((delayMeasure h (τ ⟨v.1.1.dropLast, v.2.2⟩) (τ v.1)).map
              ((↑) : ℝ≥0 → ℝ)) (B v)

theorem isPoissonCluster_iff {Ω M : Type*} [MeasurableSpace Ω] [Fintype M] {P : Measure Ω}
    {h : M → M → ℝ≥0 → ℝ≥0} {m₀ : M} {t₀ : ℝ} {T : Ω → Set (List ℕ)}
    {tp : Ω → List ℕ → M} {bd : Ω → List ℕ → ℝ} :
    IsPoissonCluster P h m₀ t₀ T tp bd ↔
      (∀ m₁ m₂ : M, hawkesL1NormENN h m₁ m₂ < ⊤) ∧
      IsPoissonGWTree P (hawkesMatrix h) m₀ T tp ∧
      (∀ u : List ℕ, Measurable ({ω | u ∈ T ω}.indicator fun ω ↦ bd ω u)) ∧
      (∀ᵐ ω ∂P, bd ω [] = t₀ ∧ (∀ u ∈ T ω, t₀ ≤ bd ω u) ∧ Set.InjOn (bd ω) (T ω)) ∧
      ∀ (n : ℕ) (S : Finset (List ℕ)), (∀ u ∈ S, u.length ≤ n) →
        ∀ (τ : S → M) (B : {v : S // v.1 ≠ [] ∧ v.1.dropLast ∈ S} → Set ℝ),
          (∀ v, MeasurableSet (B v)) →
          P ({ω | (∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)) ∧
                ∀ u : S, tp ω u.1 = τ u} ∩
              {ω | ∀ v : {v : S // v.1 ≠ [] ∧ v.1.dropLast ∈ S},
                bd ω v.1.1 - bd ω v.1.1.dropLast ∈ B v}) =
            P {ω | (∀ u : List ℕ, u.length ≤ n → (u ∈ T ω ↔ u ∈ S)) ∧
                ∀ u : S, tp ω u.1 = τ u} *
              ∏ v : {v : S // v.1 ≠ [] ∧ v.1.dropLast ∈ S},
                ((delayMeasure h (τ ⟨v.1.1.dropLast, v.2.2⟩) (τ v.1)).map
                  ((↑) : ℝ≥0 → ℝ)) (B v) := Iff.rfl

/-- On `ClusterSample M` under `poissonClusterMeasure h`, `(clusterTree m₀, clusterType m₀,
clusterBirthDate m₀ t₀)` satisfies `IsPoissonCluster`. -/
theorem isPoissonCluster_canonical {M : Type*} [Fintype M] {h : M → M → ℝ≥0 → ℝ≥0}
    (hfin : ∀ m₁ m₂ : M, hawkesL1NormENN h m₁ m₂ < ⊤) (m₀ : M) (t₀ : ℝ) :
    IsPoissonCluster (poissonClusterMeasure h) h m₀ t₀ (clusterTree m₀) (clusterType m₀)
      (clusterBirthDate m₀ t₀) := by
  refine ⟨hfin, isPoissonGWTree_clusterTree h m₀,
    fun u ↦ measurable_indicator_clusterBirthDate m₀ t₀ u,
    (ae_injOn_clusterBirthDate hfin m₀ t₀).mono fun γ hinj ↦
      ⟨clusterBirthDate_nil m₀ t₀ γ, fun u _ ↦ le_clusterBirthDate m₀ t₀ γ u, hinj⟩, ?_⟩
  intro n S _ τ B hB
  classical
  let V := {v : S // v.1 ≠ [] ∧ v.1.dropLast ∈ S}
  let E_GW : Set (PoissonGWSample M) :=
    {ω | (∀ u : List ℕ, u.length ≤ n → (u ∈ canonicalGWTree m₀ ω ↔ u ∈ S)) ∧
      ∀ u : S, canonicalGWType m₀ ω u.1 = τ u}
  let X : V → (List ℕ → M → M → ℝ≥0) → ℝ :=
    fun v δ ↦ (δ v.1.1 (τ ⟨v.1.1.dropLast, v.2.2⟩) (τ v.1) : ℝ)
  let D : Set (List ℕ → M → M → ℝ≥0) := {δ | ∀ v : V, X v δ ∈ B v}
  have hE_eq :
      {γ : ClusterSample M |
          (∀ u : List ℕ, u.length ≤ n → (u ∈ clusterTree m₀ γ ↔ u ∈ S)) ∧
            ∀ u : S, clusterType m₀ γ u.1 = τ u} =
        E_GW ×ˢ Set.univ := by
    ext ⟨ω, δ⟩; simp [E_GW, clusterTree_def, clusterType_def]
  have hprod_eq :
      {γ : ClusterSample M |
          (∀ u : List ℕ, u.length ≤ n → (u ∈ clusterTree m₀ γ ↔ u ∈ S)) ∧
            ∀ u : S, clusterType m₀ γ u.1 = τ u} ∩
        {γ | ∀ v : V, clusterBirthDate m₀ t₀ γ v.1.1 -
          clusterBirthDate m₀ t₀ γ v.1.1.dropLast ∈ B v} =
        E_GW ×ˢ D := by
    ext ⟨ω, δ⟩
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, E_GW, D, X, clusterTree_def, clusterType_def]
    refine ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, fun v ↦ ?_⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h2⟩, fun v ↦ ?_⟩⟩
    · have hv_eq : v.1.1.dropLast ++ [v.1.1.getLast v.2.1] = v.1.1 :=
        List.dropLast_append_getLast v.2.1
      have hbd : clusterBirthDate m₀ t₀ (ω, δ) v.1.1 -
          clusterBirthDate m₀ t₀ (ω, δ) v.1.1.dropLast =
          (δ v.1.1 (τ ⟨v.1.1.dropLast, v.2.2⟩) (τ v.1) : ℝ) := by
        conv_lhs => arg 1; rw [← hv_eq]
        rw [clusterBirthDate_snoc, add_sub_cancel_left]
        simp [clusterType_def, hv_eq, h2 ⟨v.1.1.dropLast, v.2.2⟩, h2 v.1]
      rw [← hbd]; exact h3 v
    · have hv_eq : v.1.1.dropLast ++ [v.1.1.getLast v.2.1] = v.1.1 :=
        List.dropLast_append_getLast v.2.1
      have hbd : clusterBirthDate m₀ t₀ (ω, δ) v.1.1 -
          clusterBirthDate m₀ t₀ (ω, δ) v.1.1.dropLast =
          (δ v.1.1 (τ ⟨v.1.1.dropLast, v.2.2⟩) (τ v.1) : ℝ) := by
        conv_lhs => arg 1; rw [← hv_eq]
        rw [clusterBirthDate_snoc, add_sub_cancel_left]
        simp [clusterType_def, hv_eq, h2 ⟨v.1.1.dropLast, v.2.2⟩, h2 v.1]
      rw [hbd]; exact h3 v
  let μ_word : Measure (M → M → ℝ≥0) :=
    Measure.pi fun a : M ↦ Measure.pi fun b : M ↦ delayMeasure h a b
  let P_del := Measure.infinitePi fun _ : List ℕ ↦ μ_word
  rw [hprod_eq, hE_eq, poissonClusterMeasure_def, Measure.prod_prod, Measure.prod_prod,
    measure_univ, mul_one]
  congr 1
  have hinj : Function.Injective (fun v : V ↦ v.1.1) :=
    fun _ _ hEq ↦ Subtype.ext (Subtype.ext hEq)
  have hind_eval : iIndepFun (fun (v : V) (δ : List ℕ → M → M → ℝ≥0) ↦ δ v.1.1) P_del :=
    iIndepFun.precomp hinj
      (iIndepFun_infinitePi (P := fun _ : List ℕ ↦ μ_word) (X := fun _ k ↦ k)
        (fun _ ↦ measurable_id))
  have hm_proj : ∀ v : V, Measurable fun g : M → M → ℝ≥0 ↦
      (g (τ ⟨v.1.1.dropLast, v.2.2⟩) (τ v.1) : ℝ) := fun v ↦
    NNReal.continuous_coe.measurable.comp
      ((measurable_pi_apply (τ v.1)).comp (measurable_pi_apply (τ ⟨v.1.1.dropLast, v.2.2⟩)))
  have hind_X : iIndepFun X P_del := hind_eval.comp _ hm_proj
  have hD_inter : D = ⋂ v ∈ (Finset.univ : Finset V), X v ⁻¹' (B v) := by
    ext δ; simp [D]
  rw [hD_inter, hind_X.meas_biInter (fun v _ ↦ ⟨B v, hB v, rfl⟩)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hm_Xv : Measurable (X v) := (hm_proj v).comp (measurable_pi_apply v.1.1)
  have hm_coord : Measurable fun δ : List ℕ → M → M → ℝ≥0 ↦
      δ v.1.1 (τ ⟨v.1.1.dropLast, v.2.2⟩) (τ v.1) :=
    ((measurable_pi_apply (X := fun _ : M ↦ ℝ≥0) (τ v.1)).comp
      (measurable_pi_apply (X := fun _ : M ↦ M → ℝ≥0) (τ ⟨v.1.1.dropLast, v.2.2⟩))).comp
      (measurable_pi_apply v.1.1)
  have hlaw : P_del.map (fun δ ↦ δ v.1.1 (τ ⟨v.1.1.dropLast, v.2.2⟩) (τ v.1)) =
      delayMeasure h (τ ⟨v.1.1.dropLast, v.2.2⟩) (τ v.1) := by
    change Measure.map ((fun f : M → ℝ≥0 ↦ f (τ v.1)) ∘
      (fun g : M → M → ℝ≥0 ↦ g (τ ⟨v.1.1.dropLast, v.2.2⟩)) ∘
      fun δ : List ℕ → M → M → ℝ≥0 ↦ δ v.1.1) P_del = _
    rw [← Measure.map_map (measurable_pi_apply (τ v.1))
        ((measurable_pi_apply (τ ⟨v.1.1.dropLast, v.2.2⟩)).comp (measurable_pi_apply v.1.1)),
      ← Measure.map_map (measurable_pi_apply (τ ⟨v.1.1.dropLast, v.2.2⟩))
        (measurable_pi_apply v.1.1),
      Measure.infinitePi_map_eval,
      (measurePreserving_eval _ (τ ⟨v.1.1.dropLast, v.2.2⟩)).map_eq,
      (measurePreserving_eval _ (τ v.1)).map_eq]
  rw [← Measure.map_apply hm_Xv (hB v), ← hlaw,
    Measure.map_map NNReal.continuous_coe.measurable hm_coord]
  rfl

end IsPoissonCluster

/-! ### 2. Cluster window counts and total-progeny distribution identity -/

section ClusterWindowCounts

/-- Set of distinct birth dates of vertices in `T ω` falling inside `A ⊆ ℝ`. -/
def clusterWindowSet {Ω : Type*} (T : Ω → Set (List ℕ)) (bd : Ω → List ℕ → ℝ) (A : Set ℝ)
    (ω : Ω) : Set ℝ :=
  {s : ℝ | s ∈ A ∧ ∃ u ∈ T ω, bd ω u = s}

/-- Number `G(A)` of distinct birth dates of vertices in `T ω` falling inside `A ⊆ ℝ`. -/
def clusterCount {Ω : Type*} (T : Ω → Set (List ℕ)) (bd : Ω → List ℕ → ℝ) (A : Set ℝ)
    (ω : Ω) : ℕ :=
  (clusterWindowSet T bd A ω).ncard

theorem clusterCount_def {Ω : Type*} (T : Ω → Set (List ℕ)) (bd : Ω → List ℕ → ℝ) (A : Set ℝ)
    (ω : Ω) :
    clusterCount T bd A ω = (clusterWindowSet T bd A ω).ncard := rfl

/-- Measurability of `clusterCount T bd A` for measurable `A ⊆ ℝ`. -/
theorem measurable_clusterCount {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Set (List ℕ)}
    {bd : Ω → List ℕ → ℝ} (hT : ∀ u : List ℕ, MeasurableSet {ω | u ∈ T ω})
    (hbd : ∀ u : List ℕ, Measurable ({ω | u ∈ T ω}.indicator fun ω ↦ bd ω u))
    {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (clusterCount T bd A) := by
  let P : List ℕ → Ω → Prop := fun u ω ↦ u ∈ T ω ∧ bd ω u ∈ A
  have hP : ∀ u : List ℕ, MeasurableSet {ω | P u ω} := fun u ↦ by
    have heq : {ω | P u ω} =
        {ω | u ∈ T ω} ∩ (({ω' | u ∈ T ω'}.indicator fun ω' ↦ bd ω' u) ⁻¹' A) := by
      ext ω
      by_cases hu : u ∈ T ω
      · simp [P, hu]
      · simp [P, hu]
    rw [heq]
    exact (hT u).inter ((hbd u) hA)
  have hval : ∀ u : List ℕ, Measurable ({ω | P u ω}.indicator fun ω ↦ bd ω u) := fun u ↦ by
    have heq : ({ω | P u ω}.indicator fun ω ↦ bd ω u) =
        {ω | P u ω}.indicator ({ω' | u ∈ T ω'}.indicator fun ω' ↦ bd ω' u) := by
      ext ω
      by_cases hPu : P u ω
      · have hmemP : ω ∈ {ω' : Ω | P u ω'} := hPu
        have hmemT : ω ∈ {ω' : Ω | u ∈ T ω'} := hPu.1
        rw [indicator_of_mem hmemP, indicator_of_mem hmemP, indicator_of_mem hmemT]
      · have hnmemP : ω ∉ {ω' : Ω | P u ω'} := hPu
        rw [indicator_of_notMem hnmemP, indicator_of_notMem hnmemP]
    rw [heq]
    exact (hbd u).indicator (hP u)
  have heq_cnt : clusterCount T bd A =
      fun ω ↦ {s : ℝ | ∃ u : List ℕ, P u ω ∧ bd ω u = s}.ncard := by
    ext ω
    dsimp only [clusterCount, clusterWindowSet, P]
    congr 1; ext s
    exact ⟨fun ⟨hsA, u, hu, hEq⟩ ↦ ⟨u, ⟨hu, hEq.symm ▸ hsA⟩, hEq⟩,
      fun ⟨u, ⟨hu, hbdA⟩, hEq⟩ ↦ ⟨hEq ▸ hbdA, u, hu, hEq⟩⟩
  rw [heq_cnt]
  exact measurable_ncard_countable_range hP hval

/-- When `T ω` is finite, all birth dates in `T ω` are nonnegative, and `bd ω` is injective on
`T ω`, `clusterCount T bd (Set.Ici 0) ω = (T ω).ncard`. -/
theorem clusterCount_Ici_zero_eq_ncard {Ω : Type*} {T : Ω → Set (List ℕ)}
    {bd : Ω → List ℕ → ℝ} {ω : Ω} (hnonneg : ∀ u ∈ T ω, 0 ≤ bd ω u)
    (hinj : Set.InjOn (bd ω) (T ω)) :
    clusterCount T bd (Set.Ici 0) ω = (T ω).ncard := by
  have himg : clusterWindowSet T bd (Set.Ici 0) ω = bd ω '' T ω := by
    ext s
    simp only [clusterWindowSet, mem_ofPred_eq, mem_Ici, mem_image]
    exact ⟨fun ⟨_, u, hu, hEq⟩ ↦ ⟨u, hu, hEq⟩,
      fun ⟨u, hu, hEq⟩ ↦ ⟨hEq ▸ hnonneg u hu, u, hu, hEq⟩⟩
  rw [clusterCount_def, himg, hinj.ncard_image]

/-- Under `IsPoissonCluster P h m₀ 0 T tp bd`, `clusterCount T bd (Set.Ici 0)` equals
`fun ω ↦ (T ω).ncard` `P`-almost surely. -/
theorem ae_clusterCount_Ici_zero_eq_ncard_of_isPoissonCluster {Ω M : Type*} [MeasurableSpace Ω]
    [Fintype M] {P : Measure Ω} {h : M → M → ℝ≥0 → ℝ≥0} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} {bd : Ω → List ℕ → ℝ}
    (hCl : IsPoissonCluster P h m₀ 0 T tp bd) :
    ∀ᵐ ω ∂P, clusterCount T bd (Set.Ici 0) ω = (T ω).ncard := by
  filter_upwards [hCl.2.2.2.1] with ω ⟨_, hnonneg, hinj⟩
  exact clusterCount_Ici_zero_eq_ncard hnonneg hinj

/-- Equality in distribution `clusterCount T bd (Set.Ici 0) =ᵈ (T ·).ncard` for any `Pois(h)`-
cluster rooted at `0`. -/
theorem identDistrib_clusterCount_Ici_zero_ncard {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    {P : Measure Ω} {h : M → M → ℝ≥0 → ℝ≥0} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} {bd : Ω → List ℕ → ℝ}
    (hCl : IsPoissonCluster P h m₀ 0 T tp bd) :
    IdentDistrib (clusterCount T bd (Set.Ici 0)) (fun ω ↦ (T ω).ncard) P P :=
  IdentDistrib.of_ae_eq
    (measurable_clusterCount hCl.2.1.2.1 hCl.2.2.1 measurableSet_Ici).aemeasurable
    (ae_clusterCount_Ici_zero_eq_ncard_of_isPoissonCluster hCl)

/-- Integrability of `exp (t * clusterCount T bd (Set.Ici 0) ω)` under `IsPoissonCluster` at root
`0` when `hawkesMatrix h ∈ Ge(r, K)` (`0 < r < 1`) and `t ≤ hawkesXi r K`. -/
theorem integrable_exp_mul_clusterCount_Ici_zero_of_isPoissonCluster {Ω M : Type*}
    [MeasurableSpace Ω] [Fintype M] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : M → M → ℝ≥0 → ℝ≥0} {m₀ : M} {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M}
    {bd : Ω → List ℕ → ℝ} {r K t : ℝ} (hCl : IsPoissonCluster P h m₀ 0 T tp bd)
    (hr0 : 0 < r) (hr1 : r < 1) (hGe : InGelfandClass (hawkesMatrix h) r K)
    (ht_le : t ≤ hawkesXi r K) :
    Integrable (fun ω ↦ Real.exp (t * (clusterCount T bd (Set.Ici 0) ω : ℝ))) P := by
  refine (integrable_exp_mul_ncard_of_isPoissonGWTree hCl.2.1 hr0 hr1 hGe ht_le).congr ?_
  filter_upwards [ae_clusterCount_Ici_zero_eq_ncard_of_isPoissonCluster hCl] with ω hEq
  rw [hEq]

/-- Power upper bound `E[exp(u * hawkesXi r K * G([0, ∞)))] ≤ ((1 + r) / (2 * r)) ^ u` for
`0 ≤ u ≤ 1` on a `Pois(h)`-cluster rooted at `0`. -/
theorem integral_exp_mul_clusterCount_Ici_zero_le_rpow_of_isPoissonCluster {Ω M : Type*}
    [MeasurableSpace Ω] [Fintype M] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : M → M → ℝ≥0 → ℝ≥0} {m₀ : M} {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M}
    {bd : Ω → List ℕ → ℝ} {r K u : ℝ} (hCl : IsPoissonCluster P h m₀ 0 T tp bd)
    (hr0 : 0 < r) (hr1 : r < 1) (hGe : InGelfandClass (hawkesMatrix h) r K)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫ ω, Real.exp ((u * hawkesXi r K) * (clusterCount T bd (Set.Ici 0) ω : ℝ)) ∂P ≤
      ((1 + r) / (2 * r)) ^ u := by
  have hae : (fun ω ↦ Real.exp ((u * hawkesXi r K) * (clusterCount T bd (Set.Ici 0) ω : ℝ))) =ᵐ[P]
      fun ω ↦ Real.exp ((u * hawkesXi r K) * ((T ω).ncard : ℝ)) := by
    filter_upwards [ae_clusterCount_Ici_zero_eq_ncard_of_isPoissonCluster hCl] with ω hEq
    rw [hEq]
  rw [integral_congr_ae hae]
  exact integral_exp_mul_ncard_le_rpow_of_isPoissonGWTree hCl.2.1 hr0 hr1 hGe hu0 hu1

end ClusterWindowCounts

/-! ### 3. Shifted-grid cluster exponential moment partition -/

section ClusterCountPartition

/-- Elementary superadditivity: for `y_i ≥ 1`, `∑_{i ∈ F} (y_i - 1) ≤ (∏_{i ∈ F} y_i) - 1`. -/
theorem sum_sub_one_le_prod_sub_one_real {ι : Type*} (F : Finset ι) {y : ι → ℝ}
    (hy : ∀ i ∈ F, 1 ≤ y i) :
    ∑ i ∈ F, (y i - 1) ≤ (∏ i ∈ F, y i) - 1 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hya : 1 ≤ y a := hy a (Finset.mem_insert_self a t)
    have hyt : ∀ i ∈ t, 1 ≤ y i := fun i hi ↦ hy i (Finset.mem_insert_of_mem hi)
    have hprod_ge : 1 ≤ ∏ i ∈ t, y i :=
      Finset.prod_induction y (fun x ↦ 1 ≤ x)
        (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl hyt
    rw [Finset.sum_insert hat, Finset.prod_insert hat]
    nlinarith [ih hyt, mul_nonneg (sub_nonneg.mpr hya) (sub_nonneg.mpr hprod_ge)]

/-- `ℝ≥0∞` version of `sum_sub_one_le_prod_sub_one_real` via `ENNReal.ofReal`. -/
theorem sum_sub_one_le_prod_sub_one_ennreal {ι : Type*} (F : Finset ι) {y : ι → ℝ}
    (hy : ∀ i ∈ F, 1 ≤ y i) :
    ∑ i ∈ F, ENNReal.ofReal (y i - 1) ≤ ENNReal.ofReal ((∏ i ∈ F, y i) - 1) := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun i hi ↦ sub_nonneg.mpr (hy i hi)]
  exact ENNReal.ofReal_le_ofReal (sum_sub_one_le_prod_sub_one_real F hy)

private lemma iUnion_clusterWindowSet_Ico_eq_Ici_zero {Ω : Type*} {T : Ω → Set (List ℕ)}
    {bd : Ω → List ℕ → ℝ} {L s : ℝ} (hL : 0 < L) (hs : s ≤ 0) {ω : Ω}
    (hnonneg : ∀ u ∈ T ω, 0 ≤ bd ω u) :
    (⋃ n : ℕ, clusterWindowSet T bd (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω) =
      clusterWindowSet T bd (Set.Ici 0) ω := by
  ext x
  simp only [mem_iUnion, clusterWindowSet, mem_ofPred_eq, mem_Ico, mem_Ici]
  constructor
  · rintro ⟨_, ⟨_, _⟩, u, hu, rfl⟩
    exact ⟨hnonneg u hu, u, hu, rfl⟩
  · rintro ⟨hx0, u, hu, hEq⟩
    have hxs_nn : 0 ≤ (x - s) / L := div_nonneg (by linarith) hL.le
    let n : ℕ := ⌊(x - s) / L⌋₊
    refine ⟨n, ⟨?_, ?_⟩, u, hu, hEq⟩
    · have hle := Nat.floor_le hxs_nn
      have hmul := (le_div_iff₀ hL).mp hle
      linarith
    · have hlt := Nat.lt_floor_add_one ((x - s) / L)
      have hmul := (div_lt_iff₀ hL).mp hlt
      linarith

private lemma sum_range_exp_clusterCount_sub_one_le {Ω : Type*} {T : Ω → Set (List ℕ)}
    {bd : Ω → List ℕ → ℝ} {L s ξ : ℝ} (hL : 0 < L) (hs : s ∈ Set.Ico (-L) 0) (hξ : 0 ≤ ξ)
    {ω : Ω} (hfin : (T ω).Finite) (hnonneg : ∀ u ∈ T ω, 0 ≤ bd ω u) (N : ℕ) :
    ∑ n ∈ Finset.range N,
        (Real.exp (ξ * (clusterCount T bd
          (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) - 1) ≤
      Real.exp (ξ * (clusterCount T bd (Set.Ici 0) ω : ℝ)) - 1 := by
  let W_n : ℕ → Set ℝ := fun n ↦
    clusterWindowSet T bd (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω
  let W : Set ℝ := clusterWindowSet T bd (Set.Ici 0) ω
  have hpart : (⋃ n : ℕ, W_n n) = W :=
    iUnion_clusterWindowSet_Ico_eq_Ici_zero hL hs.2.le hnonneg
  have hW_fin : W.Finite :=
    (hfin.image (bd ω)).subset fun x ⟨_, u, hu, hEq⟩ ↦ ⟨u, hu, hEq⟩
  have hWn_sub : ∀ n : ℕ, W_n n ⊆ W := fun n x hx ↦ hpart ▸ mem_iUnion.mpr ⟨n, hx⟩
  have hWn_disj : Pairwise fun i j ↦ Disjoint (W_n i) (W_n j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨hxi, _, _⟩ ⟨hxj, _, _⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hmul : ((i : ℝ) + 1) * L ≤ (j : ℝ) * L := mul_le_mul_of_nonneg_right hle hL.le
      linarith [hxi.2, hxj.1]
    · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hmul : ((j : ℝ) + 1) * L ≤ (i : ℝ) * L := mul_le_mul_of_nonneg_right hle hL.le
      linarith [hxj.2, hxi.1]
  have hsum_ncard : ∑ n ∈ Finset.range N, (W_n n).ncard ≤ W.ncard := by
    have heq_biUnion : (⋃ n ∈ Finset.range N, W_n n).ncard =
        ∑ n ∈ Finset.range N, (W_n n).ncard := by
      classical
      induction Finset.range N using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        have hbi : (⋃ n ∈ insert a t, W_n n) = W_n a ∪ ⋃ n ∈ t, W_n n :=
          Finset.set_biUnion_insert a t W_n
        have hdisj_at : Disjoint (W_n a) (⋃ n ∈ t, W_n n) :=
          Set.disjoint_iUnion₂_right.mpr fun b hbt ↦ hWn_disj (ne_of_mem_of_not_mem hbt hat).symm
        rw [hbi, Set.ncard_union_eq hdisj_at (hW_fin.subset (hWn_sub a))
          (hW_fin.subset (Set.iUnion₂_subset fun b _ ↦ hWn_sub b)), ih, Finset.sum_insert hat]
    rw [← heq_biUnion]
    exact Set.ncard_le_ncard (Set.iUnion₂_subset fun n _ ↦ hWn_sub n) hW_fin
  have hprod : ∑ n ∈ Finset.range N,
      (Real.exp (ξ * ((W_n n).ncard : ℝ)) - 1) ≤
      (∏ n ∈ Finset.range N, Real.exp (ξ * ((W_n n).ncard : ℝ))) - 1 :=
    sum_sub_one_le_prod_sub_one_real (Finset.range N) fun n _ ↦
      Real.one_le_exp (mul_nonneg hξ (Nat.cast_nonneg _))
  refine hprod.trans ?_
  rw [← Real.exp_sum, ← Finset.mul_sum, ← Nat.cast_sum]
  exact sub_le_sub_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsum_ncard) hξ)) 1

/-- Extended nonnegative (`ℝ≥0∞`) shifted-grid exponential moment partition bound for a
`Pois(h)`-cluster rooted at `0`. -/
theorem tsum_lintegral_exp_clusterCount_sub_one_le {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    {P : Measure Ω} {h : M → M → ℝ≥0 → ℝ≥0} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} {bd : Ω → List ℕ → ℝ}
    (hCl : IsPoissonCluster P h m₀ 0 T tp bd) (hfin : ∀ᵐ ω ∂P, (T ω).Finite)
    {L s ξ : ℝ} (hL : 0 < L) (hs : s ∈ Set.Ico (-L) 0) (hξ : 0 ≤ ξ) :
    ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal
        (Real.exp (ξ * (clusterCount T bd
          (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) - 1) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (ξ * (clusterCount T bd (Set.Ici 0) ω : ℝ)) - 1) ∂P := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  have hm_term : ∀ n : ℕ, Measurable fun ω ↦ ENNReal.ofReal
      (Real.exp (ξ * (clusterCount T bd
        (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) - 1) := fun n ↦
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
          (measurable_clusterCount hCl.2.1.2.1 hCl.2.2.1 measurableSet_Ico)))).sub
        measurable_const)
  rw [← lintegral_finsetSum (Finset.range N) fun n _ ↦ hm_term n]
  refine lintegral_mono_ae ?_
  filter_upwards [hfin, hCl.2.2.2.1] with ω hfinω ⟨_, hnonneg, _⟩
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hξ (Nat.cast_nonneg _)))]
  exact ENNReal.ofReal_le_ofReal (sum_range_exp_clusterCount_sub_one_le hL hs hξ hfinω hnonneg N)

/-- Summability of the shifted-grid Bochner-integral moment excesses for a `Pois(h)`-cluster rooted
at `0` when `exp (ξ * G([0, ∞)))` is `P`-integrable. -/
theorem summable_integral_exp_clusterCount_sub_one {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : M → M → ℝ≥0 → ℝ≥0} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} {bd : Ω → List ℕ → ℝ}
    (hCl : IsPoissonCluster P h m₀ 0 T tp bd) (hfin : ∀ᵐ ω ∂P, (T ω).Finite)
    {L s ξ : ℝ} (hL : 0 < L) (hs : s ∈ Set.Ico (-L) 0) (hξ : 0 ≤ ξ)
    (hint : Integrable (fun ω ↦ Real.exp (ξ * (clusterCount T bd (Set.Ici 0) ω : ℝ))) P) :
    Summable fun n : ℕ ↦
      (∫ ω, Real.exp (ξ * (clusterCount T bd
        (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) ∂P) - 1 := by
  have hint_sub : Integrable
      (fun ω ↦ Real.exp (ξ * (clusterCount T bd (Set.Ici 0) ω : ℝ)) - 1) P :=
    hint.sub (integrable_const 1)
  have hint_n : ∀ n : ℕ, Integrable (fun ω ↦ Real.exp (ξ * (clusterCount T bd
      (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ))) P := fun n ↦ by
    have hm : Measurable fun ω ↦ Real.exp (ξ * (clusterCount T bd
        (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul
        ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
          (measurable_clusterCount hCl.2.1.2.1 hCl.2.2.1 measurableSet_Ico)))
    refine hint.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hfin, hCl.2.2.2.1] with ω hfinω ⟨_, hnonneg, _⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsub_set : clusterWindowSet T bd
        (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω ⊆
        clusterWindowSet T bd (Set.Ici 0) ω :=
      fun x ⟨_, u, huT, hEq⟩ ↦ ⟨hEq ▸ hnonneg u huT, u, huT, hEq⟩
    have hfinW : (clusterWindowSet T bd (Set.Ici 0) ω).Finite :=
      (hfinω.image (bd ω)).subset fun x ⟨_, u, huT, hEq⟩ ↦ ⟨u, huT, hEq⟩
    have hle_nat : clusterCount T bd (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω ≤
        clusterCount T bd (Set.Ici 0) ω := Set.ncard_le_ncard hsub_set hfinW
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle_nat) hξ)
  refine summable_of_sum_range_le (c := (∫ ω, Real.exp (ξ *
      (clusterCount T bd (Set.Ici 0) ω : ℝ)) ∂P) - 1) (fun n ↦ ?_) (fun N ↦ ?_)
  · have hge : ∀ ω, (1 : ℝ) ≤ Real.exp (ξ * (clusterCount T bd
        (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) :=
      fun _ ↦ Real.one_le_exp (mul_nonneg hξ (Nat.cast_nonneg _))
    have hmono := integral_mono (integrable_const (1 : ℝ)) (hint_n n) hge
    rw [integral_const, probReal_univ, one_smul] at hmono
    linarith
  · have hsum_eq : ∑ n ∈ Finset.range N, ((∫ ω, Real.exp (ξ * (clusterCount T bd
        (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) ∂P) - 1) =
        ∫ ω, (∑ n ∈ Finset.range N, (Real.exp (ξ * (clusterCount T bd
          (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) - 1)) ∂P := by
      have hterm : ∀ n ∈ Finset.range N,
          ((∫ ω, Real.exp (ξ * (clusterCount T bd
            (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) ∂P) - 1) =
          ∫ ω, (Real.exp (ξ * (clusterCount T bd
            (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) - 1) ∂P := fun n _ ↦ by
        rw [integral_sub (hint_n n) (integrable_const 1), integral_const, probReal_univ, one_smul]
      rw [Finset.sum_congr rfl hterm]
      exact (integral_finsetSum (Finset.range N) (fun n _ ↦
        (hint_n n).sub (integrable_const 1))).symm
    rw [hsum_eq, show (∫ ω, Real.exp (ξ * (clusterCount T bd (Set.Ici 0) ω : ℝ)) ∂P) - 1 =
        ∫ ω, (Real.exp (ξ * (clusterCount T bd (Set.Ici 0) ω : ℝ)) - 1) ∂P by
      rw [integral_sub hint (integrable_const 1), integral_const, probReal_univ, one_smul]]
    refine integral_mono_ae
      (integrable_finsetSum _ fun n _ ↦ (hint_n n).sub (integrable_const 1)) hint_sub ?_
    filter_upwards [hfin, hCl.2.2.2.1] with ω hfinω ⟨_, hnonneg, _⟩
    exact sum_range_exp_clusterCount_sub_one_le hL hs hξ hfinω hnonneg N

/-- Real Bochner-integral shifted-grid exponential moment partition bound for a `Pois(h)`-cluster
rooted at `0`. -/
theorem tsum_integral_exp_clusterCount_sub_one_le {Ω M : Type*} [MeasurableSpace Ω] [Fintype M]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : M → M → ℝ≥0 → ℝ≥0} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} {bd : Ω → List ℕ → ℝ}
    (hCl : IsPoissonCluster P h m₀ 0 T tp bd) (hfin : ∀ᵐ ω ∂P, (T ω).Finite)
    {L s ξ : ℝ} (hL : 0 < L) (hs : s ∈ Set.Ico (-L) 0) (hξ : 0 ≤ ξ)
    (hint : Integrable (fun ω ↦ Real.exp (ξ * (clusterCount T bd (Set.Ici 0) ω : ℝ))) P) :
    ∑' n : ℕ, ((∫ ω, Real.exp (ξ * (clusterCount T bd
        (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) ∂P) - 1) ≤
      (∫ ω, Real.exp (ξ * (clusterCount T bd (Set.Ici 0) ω : ℝ)) ∂P) - 1 := by
  have hsum := summable_integral_exp_clusterCount_sub_one hCl hfin hL hs hξ hint
  have hint_sub : Integrable
      (fun ω ↦ Real.exp (ξ * (clusterCount T bd (Set.Ici 0) ω : ℝ)) - 1) P :=
    hint.sub (integrable_const 1)
  have hint_n : ∀ n : ℕ, Integrable (fun ω ↦ Real.exp (ξ * (clusterCount T bd
      (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ))) P := fun n ↦ by
    have hm : Measurable fun ω ↦ Real.exp (ξ * (clusterCount T bd
        (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul
        ((Measurable.of_discrete (f := (Nat.cast : ℕ → ℝ))).comp
          (measurable_clusterCount hCl.2.1.2.1 hCl.2.2.1 measurableSet_Ico)))
    refine hint.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hfin, hCl.2.2.2.1] with ω hfinω ⟨_, hnonneg, _⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsub_set : clusterWindowSet T bd
        (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω ⊆
        clusterWindowSet T bd (Set.Ici 0) ω :=
      fun x ⟨_, u, huT, hEq⟩ ↦ ⟨hEq ▸ hnonneg u huT, u, huT, hEq⟩
    have hfinW : (clusterWindowSet T bd (Set.Ici 0) ω).Finite :=
      (hfinω.image (bd ω)).subset fun x ⟨_, u, huT, hEq⟩ ↦ ⟨u, huT, hEq⟩
    have hle_nat : clusterCount T bd (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω ≤
        clusterCount T bd (Set.Ici 0) ω := Set.ncard_le_ncard hsub_set hfinW
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle_nat) hξ)
  refine hsum.tsum_le_of_sum_range_le fun N ↦ ?_
  have hsum_eq : ∑ n ∈ Finset.range N, ((∫ ω, Real.exp (ξ * (clusterCount T bd
      (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) ∂P) - 1) =
      ∫ ω, (∑ n ∈ Finset.range N, (Real.exp (ξ * (clusterCount T bd
        (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) - 1)) ∂P := by
    have hterm : ∀ n ∈ Finset.range N,
        ((∫ ω, Real.exp (ξ * (clusterCount T bd
          (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) ∂P) - 1) =
        ∫ ω, (Real.exp (ξ * (clusterCount T bd
          (Set.Ico (s + (n : ℝ) * L) (s + ((n : ℝ) + 1) * L)) ω : ℝ)) - 1) ∂P := fun n _ ↦ by
      rw [integral_sub (hint_n n) (integrable_const 1), integral_const, probReal_univ, one_smul]
    rw [Finset.sum_congr rfl hterm]
    exact (integral_finsetSum (Finset.range N) (fun n _ ↦
      (hint_n n).sub (integrable_const 1))).symm
  rw [hsum_eq, show (∫ ω, Real.exp (ξ * (clusterCount T bd (Set.Ici 0) ω : ℝ)) ∂P) - 1 =
      ∫ ω, (Real.exp (ξ * (clusterCount T bd (Set.Ici 0) ω : ℝ)) - 1) ∂P by
    rw [integral_sub hint (integrable_const 1), integral_const, probReal_univ, one_smul]]
  refine integral_mono_ae
    (integrable_finsetSum _ fun n _ ↦ (hint_n n).sub (integrable_const 1)) hint_sub ?_
  filter_upwards [hfin, hCl.2.2.2.1] with ω hfinω ⟨_, hnonneg, _⟩
  exact sum_range_exp_clusterCount_sub_one_le hL hs hξ hfinω hnonneg N

end ClusterCountPartition

/-! ### 4. Cluster linear functional and `ℤ`-grid periodic partition bound -/

section ClusterFunctionalPartition

/-- Extended nonnegative (`ℝ≥0∞`) cluster functional summing `ENNReal.ofReal (f (bd ω u))` over all
genealogical vertices `u ∈ T ω`. -/
def clusterFunctionalENN {Ω : Type*} (T : Ω → Set (List ℕ)) (bd : Ω → List ℕ → ℝ) (f : ℝ → ℝ)
    (ω : Ω) : ℝ≥0∞ :=
  ∑' u : List ℕ, {ω' : Ω | u ∈ T ω'}.indicator (fun ω' ↦ ENNReal.ofReal (f (bd ω' u))) ω

theorem clusterFunctionalENN_def {Ω : Type*} (T : Ω → Set (List ℕ)) (bd : Ω → List ℕ → ℝ)
    (f : ℝ → ℝ) (ω : Ω) :
    clusterFunctionalENN T bd f ω =
      ∑' u : List ℕ,
        {ω' : Ω | u ∈ T ω'}.indicator (fun ω' ↦ ENNReal.ofReal (f (bd ω' u))) ω := rfl

/-- Measurability of `clusterFunctionalENN T bd f` for Borel-measurable `f : ℝ → ℝ`. -/
theorem measurable_clusterFunctionalENN {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Set (List ℕ)}
    {bd : Ω → List ℕ → ℝ} (hT : ∀ u : List ℕ, MeasurableSet {ω | u ∈ T ω})
    (hbd : ∀ u : List ℕ, Measurable ({ω | u ∈ T ω}.indicator fun ω ↦ bd ω u))
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (clusterFunctionalENN T bd f) := by
  refine Measurable.tsum fun u ↦ ?_
  have heq : ({ω : Ω | u ∈ T ω}.indicator fun ω ↦ ENNReal.ofReal (f (bd ω u))) =
      {ω : Ω | u ∈ T ω}.indicator
        (fun ω ↦ ENNReal.ofReal (f (({ω' | u ∈ T ω'}.indicator fun ω' ↦ bd ω' u) ω))) := by
    ext ω
    by_cases hu : u ∈ T ω
    · have hmem : ω ∈ {ω' : Ω | u ∈ T ω'} := hu
      rw [indicator_of_mem hmem, indicator_of_mem hmem, indicator_of_mem hmem]
    · have hnmem : ω ∉ {ω' : Ω | u ∈ T ω'} := hu
      rw [indicator_of_notMem hnmem, indicator_of_notMem hnmem]
  rw [heq]
  exact (ENNReal.measurable_ofReal.comp (hf.comp (hbd u))).indicator (hT u)

/-- On finite trees `(T ω).Finite`, `clusterFunctionalENN T bd f ω` reduces to the finite sum over
`hfin.toFinset` and is strictly less than `⊤`. -/
theorem clusterFunctionalENN_eq_sum_of_finite {Ω : Type*} {T : Ω → Set (List ℕ)}
    {bd : Ω → List ℕ → ℝ} {f : ℝ → ℝ} {ω : Ω} (hfin : (T ω).Finite) :
    clusterFunctionalENN T bd f ω =
      ∑ u ∈ hfin.toFinset, ENNReal.ofReal (f (bd ω u)) := by
  rw [clusterFunctionalENN_def, tsum_eq_sum (s := hfin.toFinset)]
  · refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hmem : ω ∈ {ω' : Ω | u ∈ T ω'} := hfin.mem_toFinset.mp hu
    exact indicator_of_mem hmem _
  · intro u hu
    have hnmem : ω ∉ {ω' : Ω | u ∈ T ω'} := fun h ↦ hu (hfin.mem_toFinset.mpr h)
    exact indicator_of_notMem hnmem _

/-- Shifting a root-`0` canonical cluster's test function by `x` equals evaluating `f` on the
cluster rooted at `x`. -/
theorem clusterFunctionalENN_canonical_shift {M : Type*} [Fintype M] (m₀ : M) (x : ℝ)
    (f : ℝ → ℝ) (γ : ClusterSample M) :
    clusterFunctionalENN (clusterTree m₀) (clusterBirthDate m₀ x) f γ =
      clusterFunctionalENN (clusterTree m₀) (clusterBirthDate m₀ 0) (fun y ↦ f (y + x)) γ := by
  simp only [clusterFunctionalENN_def]
  refine tsum_congr fun u ↦ ?_
  by_cases hu : u ∈ clusterTree m₀ γ
  · have hmem : γ ∈ {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'} := hu
    rw [indicator_of_mem hmem, indicator_of_mem hmem, clusterBirthDate_eq_add]
  · have hnmem : γ ∉ {γ' : ClusterSample M | u ∈ clusterTree m₀ γ'} := hu
    rw [indicator_of_notMem hnmem, indicator_of_notMem hnmem]

/-- Extended nonnegative (`ℝ≥0∞`) `ℤ`-grid periodic partition inequality for cluster functionals
(lines 515–520 of `moment_exp_ECP_post_print.tex`): when `periodicL1SupENN T_per f < ⊤`,
`∑' n : ℤ, ∫⁻ ω, ENNReal.ofReal (exp(ξ * G(f ∘ τ_{t + n T_per})) - 1) ∂P ≤
  ∫⁻ ω, ENNReal.ofReal (exp(ξ * periodicL1Sup T_per f * (T ω).ncard) - 1) ∂P`. -/
theorem tsum_int_lintegral_exp_clusterFunctionalENN_sub_one_le {Ω M : Type*} [MeasurableSpace Ω]
    [Fintype M] {P : Measure Ω} {h : M → M → ℝ≥0 → ℝ≥0} {m₀ : M}
    {T : Ω → Set (List ℕ)} {tp : Ω → List ℕ → M} {bd : Ω → List ℕ → ℝ}
    (hCl : IsPoissonCluster P h m₀ 0 T tp bd) (hfin : ∀ᵐ ω ∂P, (T ω).Finite)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    {T_per t ξ : ℝ} (hξ : 0 ≤ ξ) (hsup_lt : periodicL1SupENN T_per f < ⊤) :
    ∑' n : ℤ, ∫⁻ ω, ENNReal.ofReal
        (Real.exp (ξ * (clusterFunctionalENN T bd
          (fun x ↦ f (x + (t + (n : ℝ) * T_per))) ω).toReal) - 1) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal
        (Real.exp (ξ * periodicL1Sup T_per f * ((T ω).ncard : ℝ)) - 1) ∂P := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  have hm_term : ∀ n : ℤ, Measurable fun ω ↦ ENNReal.ofReal
      (Real.exp (ξ * (clusterFunctionalENN T bd
        (fun x ↦ f (x + (t + (n : ℝ) * T_per))) ω).toReal) - 1) := fun n ↦ by
    have hf_sh : Measurable fun x : ℝ ↦ f (x + (t + (n : ℝ) * T_per)) :=
      hf_meas.comp (measurable_id.add measurable_const)
    exact ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp
        (measurable_const.mul
          (ENNReal.measurable_toReal.comp
            (measurable_clusterFunctionalENN hCl.2.1.2.1 hCl.2.2.1 hf_sh)))).sub measurable_const)
  rw [← lintegral_finsetSum _ fun n _ ↦ hm_term n]
  refine lintegral_mono_ae ?_
  filter_upwards [hfin] with ω hfinω
  rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hξ ENNReal.toReal_nonneg))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hval_eq : ∀ n : ℤ,
      (clusterFunctionalENN T bd (fun x ↦ f (x + (t + (n : ℝ) * T_per))) ω).toReal =
        ∑ u ∈ hfinω.toFinset, f (bd ω u + (t + (n : ℝ) * T_per)) := fun n ↦ by
    rw [clusterFunctionalENN_eq_sum_of_finite hfinω,
      ← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ hf_nn _,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun u _ ↦ hf_nn _)]
  have h1 : ∑ n ∈ F, (Real.exp (ξ * (clusterFunctionalENN T bd
        (fun x ↦ f (x + (t + (n : ℝ) * T_per))) ω).toReal) - 1) ≤
      (∏ n ∈ F, Real.exp (ξ * ∑ u ∈ hfinω.toFinset, f (bd ω u + (t + (n : ℝ) * T_per)))) - 1 := by
    have hcongr : ∑ n ∈ F, (Real.exp (ξ * (clusterFunctionalENN T bd
          (fun x ↦ f (x + (t + (n : ℝ) * T_per))) ω).toReal) - 1) =
        ∑ n ∈ F, (Real.exp (ξ * ∑ u ∈ hfinω.toFinset, f (bd ω u + (t + (n : ℝ) * T_per))) - 1) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [hval_eq n]
    rw [hcongr]
    exact sum_sub_one_le_prod_sub_one_real F fun n _ ↦
      Real.one_le_exp (mul_nonneg hξ (Finset.sum_nonneg fun _ _ ↦ hf_nn _))
  refine h1.trans ?_
  rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_comm]
  have hper_each : ∀ u ∈ hfinω.toFinset,
      ∑ n ∈ F, f (bd ω u + (t + (n : ℝ) * T_per)) ≤ periodicL1Sup T_per f := by
    intro u _
    have hle_enn : ∑ n ∈ F, ENNReal.ofReal (f ((bd ω u + t) + (n : ℝ) * T_per)) ≤
        periodicL1SupENN T_per f := by
      refine (sum_le_tsum F).trans ?_
      rw [periodicL1SupENN_def]
      exact le_iSup (fun s : ℝ ↦ ∑' n : ℤ, ENNReal.ofReal (f (s + (n : ℝ) * T_per))) (bd ω u + t)
    have hsum_nn : 0 ≤ ∑ n ∈ F, f (bd ω u + (t + (n : ℝ) * T_per)) :=
      Finset.sum_nonneg fun _ _ ↦ hf_nn _
    have heq_sum : ∑ n ∈ F, ENNReal.ofReal (f ((bd ω u + t) + (n : ℝ) * T_per)) =
        ENNReal.ofReal (∑ n ∈ F, f (bd ω u + (t + (n : ℝ) * T_per))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ hf_nn _]
      exact Finset.sum_congr rfl fun n _ ↦ by ring_nf
    rw [heq_sum] at hle_enn
    rw [periodicL1Sup_def, ← ENNReal.toReal_ofReal hsum_nn]
    exact ENNReal.toReal_mono hsup_lt.ne hle_enn
  have hsum_le : ∑ x ∈ hfinω.toFinset, ∑ y ∈ F, f (bd ω x + (t + (y : ℝ) * T_per)) ≤
      periodicL1Sup T_per f * ((T ω).ncard : ℝ) := by
    calc
      ∑ x ∈ hfinω.toFinset, ∑ y ∈ F, f (bd ω x + (t + (y : ℝ) * T_per))
          ≤ ∑ _ ∈ hfinω.toFinset, periodicL1Sup T_per f := Finset.sum_le_sum hper_each
      _ = (hfinω.toFinset.card : ℝ) * periodicL1Sup T_per f := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = periodicL1Sup T_per f * ((T ω).ncard : ℝ) := by
          rw [Set.ncard_eq_toFinset_card (T ω) hfinω, mul_comm]
  refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
  calc
    ξ * ∑ x ∈ hfinω.toFinset, ∑ y ∈ F, f (bd ω x + (t + (y : ℝ) * T_per))
        ≤ ξ * (periodicL1Sup T_per f * ((T ω).ncard : ℝ)) := mul_le_mul_of_nonneg_left hsum_le hξ
    _ = ξ * periodicL1Sup T_per f * ((T ω).ncard : ℝ) := (mul_assoc _ _ _).symm

end ClusterFunctionalPartition

end Papers.arxiv_2505_15253
