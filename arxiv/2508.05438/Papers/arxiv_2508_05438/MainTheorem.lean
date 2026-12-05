module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael de la Salle, "Random walk on
   hyperbolic groups and proper powers", arXiv:2508.05438v1, https://arxiv.org/abs/2508.05438v1.
   Original paper copyright (c) 2025 Mikael de la Salle, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.KasparovAssembly.ClassifyingSpace
public import PaperLib.Topology.GeodesicQuasiIsometry
public import Papers.arxiv_2508_05438.ConjugacyLengths
public import Papers.arxiv_2508_05438.PowerConjugacyLengths
public import Papers.arxiv_2508_05438.WalkSplicingMulti
public import TauCeti.GroupTheory.ProperPower
public import TauCeti.Probability.Independence.InfinitePi

/-!
# Main Theorem: Proper Powers Along Symmetric Random Walks on Hyperbolic Groups

This module proves the main theorems of Mikael de la Salle's paper `arXiv:2508.05438`:

- `Papers.arxiv_2508_05438.sum_conjClass_mul_eq_jointProb`: **Equation `(2.2)`**
  (`\label{eq:musymmetric}`), relating the squared-probability sum over a conjugacy class to the
  joint return probability $\mathbf{P}(g_{k_2 + k_4} = 1 \text{ and } g_{k_2} \in C)$.
- `Papers.arxiv_2508_05438.walkLaw_real_mulRandomWalk_mem_conjClass_le`: **Lemma 2.4**
  (`\label{lem:probability_conjugacy_class}`), giving a uniform polynomial bound
  $\mathbf{P}(g_n \in C) \le P_1(n) \rho^n$ over all conjugacy classes $C$ and all $n \in
  \mathbb{N}$.
- `Papers.arxiv_2508_05438.walkLaw_real_mulRandomWalk_isProperPower_le`: **Theorem 0.1**
  (`\label{thm:properPower}`), proving $\mathbf{P}(g_n \text{ is a proper power}) \le P(n) \rho^n$
  for every symmetric finitely supported generating probability measure $\mu$ with $1 \in
  \mathrm{supp}(\mu)$ on a Gromov-hyperbolic group.
- `Papers.arxiv_2508_05438.tendsto_walkLaw_real_mulRandomWalk_isProperPower_rpow`: the abstract's
  asymptotic decay-rate corollary $\lim_{n \to \infty} \mathbf{P}(g_n \text{ is a proper
  power})^{1/n} = \rho$.

## Source correspondence

- `RW_hyperbolic.tex` (`arXiv:2508.05438`):
  - Abstract: `tendsto_walkLaw_real_mulRandomWalk_isProperPower_rpow`
  - Theorem 0.1 (`\label{thm:properPower}`): `walkLaw_real_mulRandomWalk_isProperPower_le`
  - Lemma 2.4 (`\label{lem:probability_conjugacy_class}`):
    `walkLaw_real_mulRandomWalk_mem_conjClass_le`
  - Equation `(2.2)` (`\label{eq:musymmetric}`): `sum_conjClass_mul_eq_jointProb`
-/

public section

namespace Papers.arxiv_2508_05438

open Filter Finset Function MeasureTheory MonoidAlgebra ProbabilityTheory Set Topology

section JointProbabilityAndSymmetry

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
private lemma isFiniteSymmGenSet_support {μ : ℝ[G]} (hμ : μ.IsSymmetricProb)
    (h1 : (1 : G) ∈ μ.coeff.support) (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤) :
    Group.IsFiniteSymmGenSet (μ.coeff.support : Set G) :=
  ⟨μ.coeff.support.finite_toSet, h1, by
    ext g
    simp [Set.mem_inv, hμ.inv_mem_support_iff], hgen⟩

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
private lemma cayleyWordLength_le_of_mem_support_pow {μ : ℝ[G]} (hμ : μ.IsSymmetricProb)
    (h1 : (1 : G) ∈ μ.coeff.support) (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤)
    {n : ℕ} {x : G} (hx : x ∈ (μ ^ n).coeff.support) :
    Group.cayleyWordLength (μ.coeff.support : Set G) x ≤ n := by
  classical
  have hS := isFiniteSymmGenSet_support hμ h1 hgen
  have hne : (μ ^ n).coeff x ≠ 0 := Finsupp.mem_support_iff.mp hx
  rw [coeff_pow_eq_sum_fin] at hne
  have hne_fin : (Finset.univ.filter (fun w : Fin n → μ.coeff.support ↦
      finWordProd (fun i ↦ (w i).1) = x)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hne (by simp [hemp])
  obtain ⟨w, hw⟩ := hne_fin
  rw [Finset.mem_filter] at hw
  rw [← hw.2]
  exact cayleyWordLength_finWordProd_le hS
    (fun i : Fin n ↦ (⟨(w i).1, (w i).2⟩ : (μ.coeff.support : Set G)))

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
private lemma sum_mul_inv_eq_returnProb (μ : ℝ[G]) (k₁ k₂ : ℕ) :
    ∑ g ∈ (μ ^ k₁).coeff.support, (μ ^ k₁).coeff g * (μ ^ k₂).coeff g⁻¹ =
      μ.returnProb (k₁ + k₂) := by
  classical
  rw [MonoidAlgebra.returnProb_apply, pow_add, MonoidAlgebra.coeff_mul, Finsupp.sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finsupp.sum]
  have hiff : ∀ y : G, (g * y = 1) ↔ (y = g⁻¹) := fun y ↦ mul_eq_one_iff_eq_inv'
  simp_rw [hiff, Finset.sum_ite_eq']
  by_cases hmem : g⁻¹ ∈ (μ ^ k₂).coeff.support
  · simp [hmem]
  · simp [hmem, Finsupp.notMem_support_iff.mp hmem]

private lemma sum_mul_inv_le_norm_pow (μ : ℝ[G]) (k₁ k₂ : ℕ) :
    ∑ g ∈ (μ ^ k₁).coeff.support, (μ ^ k₁).coeff g * (μ ^ k₂).coeff g⁻¹ ≤
      ‖markovAlgHom μ‖ ^ (k₁ + k₂) := by
  rw [sum_mul_inv_eq_returnProb, MonoidAlgebra.returnProb_apply]
  exact coeff_pow_le_norm_markovAlgHom_pow μ (k₁ + k₂) 1

omit [MeasurableSpace G] [DiscreteMeasurableSpace G] in
private lemma mulRandomWalk_eq_of_prefix_eq' {ω ω' : ℕ → G} {n : ℕ}
    (h : ∀ i < n, ω i = ω' i) :
    Group.mulRandomWalk ω n = Group.mulRandomWalk ω' n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Group.mulRandomWalk_succ, Group.mulRandomWalk_succ,
      ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private lemma walkLaw_inter_mulRandomWalk_eq {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) [Countable G]
    (k₁ k₂ : ℕ) (h x : G) :
    walkLaw μ {ω : ℕ → G | Group.mulRandomWalk ω k₁ = h ∧
        Group.mulRandomWalk ω (k₁ + k₂) = x} =
      ENNReal.ofReal ((μ ^ k₁).coeff h * (μ ^ k₂).coeff (h⁻¹ * x)) := by
  classical
  let _ : IsProbabilityMeasure (stepMeasure μ) := isProbabilityMeasure_stepMeasure hμ
  let _ : IsProbabilityMeasure (walkLaw μ) := isProbabilityMeasure_walkLaw hμ
  let _ : DiscreteMeasurableSpace (G × G) := inferInstance
  let _ : MeasurableMul₂ G := ⟨measurable_of_countable _⟩
  induction k₂ generalizing x with
  | zero =>
    simp only [Nat.add_zero, pow_zero]
    by_cases hhx : h = x
    · subst hhx
      simp only [inv_mul_cancel, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_same, mul_one, and_self]
      exact walkLaw_mulRandomWalk_eq hμ k₁ h
    · have hne : h⁻¹ * x ≠ 1 := by
        intro heq; apply hhx
        calc h = h * 1 := (mul_one h).symm
          _ = h * (h⁻¹ * x) := by rw [heq]
          _ = x := mul_inv_cancel_left h x
      have hemp :
          {ω : ℕ → G | Group.mulRandomWalk ω k₁ = h ∧ Group.mulRandomWalk ω k₁ = x} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h1 h2; exact hhx (h1.symm.trans h2)
      rw [hemp, measure_empty, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_of_ne hne, mul_zero, ENNReal.ofReal_zero]
  | succ k₂ ih =>
    have hset : {ω : ℕ → G | Group.mulRandomWalk ω k₁ = h ∧
          Group.mulRandomWalk ω (k₁ + (k₂ + 1)) = x} =
        ⋃ y : G, ({ω : ℕ → G | Group.mulRandomWalk ω k₁ = h ∧
          Group.mulRandomWalk ω (k₁ + k₂) = y} ∩ {ω : ℕ → G | ω (k₁ + k₂) = y⁻¹ * x}) := by
      ext ω
      simp only [← Nat.add_assoc, Group.mulRandomWalk_succ, Set.mem_ofPred_eq, Set.mem_iUnion,
        Set.mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Group.mulRandomWalk ω (k₁ + k₂), ⟨h1, rfl⟩,
          by rw [← h2, inv_mul_cancel_left]⟩,
        fun ⟨y, ⟨h1, h2⟩, h3⟩ ↦ ⟨h1, by rw [h2, h3, mul_inv_cancel_left]⟩⟩
    have hdisj : Pairwise (Disjoint on fun y : G ↦
        ({ω : ℕ → G | Group.mulRandomWalk ω k₁ = h ∧ Group.mulRandomWalk ω (k₁ + k₂) = y} ∩
          {ω : ℕ → G | ω (k₁ + k₂) = y⁻¹ * x})) := by
      intro y₁ y₂ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      rintro ω ⟨⟨-, hy₁⟩, -⟩ ⟨⟨-, hy₂⟩, -⟩
      exact hne (hy₁.symm.trans hy₂)
    have hmeas : ∀ y : G, MeasurableSet
        ({ω : ℕ → G | Group.mulRandomWalk ω k₁ = h ∧ Group.mulRandomWalk ω (k₁ + k₂) = y} ∩
          {ω : ℕ → G | ω (k₁ + k₂) = y⁻¹ * x}) := fun y ↦
      (((Group.measurable_mulRandomWalk k₁) (measurableSet_singleton h)).inter
        ((Group.measurable_mulRandomWalk (k₁ + k₂)) (measurableSet_singleton y))).inter
        ((measurable_pi_apply (k₁ + k₂)) (measurableSet_singleton _))
    rw [hset, measure_iUnion hdisj hmeas]
    have hind : IndepFun (fun ω : ℕ → G ↦ (Group.mulRandomWalk ω k₁,
          Group.mulRandomWalk ω (k₁ + k₂)))
        (fun ω : ℕ → G ↦ ω (k₁ + k₂)) (walkLaw μ) := by
      have hdisj_idx : Disjoint (Set.Iio (k₁ + k₂)) {k₁ + k₂} := by
        rw [Set.disjoint_iff_forall_ne]
        rintro a ha b rfl
        exact ne_of_lt ha
      have hbase := TauCeti.Probability.indepFun_domRestrict_infinitePi
        (fun _ : ℕ ↦ stepMeasure μ) hdisj_idx
      let φ : (Set.Iio (k₁ + k₂) → G) → G × G := fun f ↦
        let w : ℕ → G := fun i ↦ if hi : i < k₁ + k₂ then f ⟨i, hi⟩ else 1
        (Group.mulRandomWalk w k₁, Group.mulRandomWalk w (k₁ + k₂))
      let ψ : (({k₁ + k₂} : Set ℕ) → G) → G := fun f ↦ f ⟨k₁ + k₂, Set.mem_singleton _⟩
      have hψ : Measurable ψ :=
        measurable_pi_apply (⟨k₁ + k₂, Set.mem_singleton _⟩ : ({k₁ + k₂} : Set ℕ))
      have hcomp := hbase.comp (measurable_of_countable φ) hψ
      refine hcomp.congr (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
      exact Prod.ext
        (mulRandomWalk_eq_of_prefix_eq' fun i hi ↦ by
          simp [Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)])
        (mulRandomWalk_eq_of_prefix_eq' fun i hi ↦ by simp [hi])
    have hterm : ∀ y : G,
        walkLaw μ ({ω : ℕ → G | Group.mulRandomWalk ω k₁ = h ∧
          Group.mulRandomWalk ω (k₁ + k₂) = y} ∩ {ω : ℕ → G | ω (k₁ + k₂) = y⁻¹ * x}) =
        ENNReal.ofReal ((μ ^ k₁).coeff h * ((μ ^ k₂).coeff (h⁻¹ * y) * μ.coeff (y⁻¹ * x))) := by
      intro y
      have hi := hind.measure_inter_preimage_eq_mul (s := {(h, y)}) (t := {y⁻¹ * x})
        (measurableSet_singleton _) (measurableSet_singleton _)
      have heq_set :
          ((fun ω : ℕ → G ↦ (Group.mulRandomWalk ω k₁, Group.mulRandomWalk ω (k₁ + k₂))) ⁻¹'
            {(h, y)}) ∩ ((fun ω : ℕ → G ↦ ω (k₁ + k₂)) ⁻¹' {y⁻¹ * x}) =
          {ω : ℕ → G | Group.mulRandomWalk ω k₁ = h ∧ Group.mulRandomWalk ω (k₁ + k₂) = y} ∩
            {ω : ℕ → G | ω (k₁ + k₂) = y⁻¹ * x} := by
        ext ω; simp [Prod.ext_iff]
      have hpre1 :
          (fun ω : ℕ → G ↦ (Group.mulRandomWalk ω k₁, Group.mulRandomWalk ω (k₁ + k₂))) ⁻¹'
            {(h, y)} =
          {ω : ℕ → G | Group.mulRandomWalk ω k₁ = h ∧ Group.mulRandomWalk ω (k₁ + k₂) = y} := by
        ext ω; simp [Prod.ext_iff]
      rw [heq_set, hpre1, ih y] at hi
      have hcoord : walkLaw μ ((fun ω : ℕ → G ↦ ω (k₁ + k₂)) ⁻¹' {y⁻¹ * x}) =
          ENNReal.ofReal (μ.coeff (y⁻¹ * x)) := by
        have hmap : (walkLaw μ).map (fun ω : ℕ → G ↦ ω (k₁ + k₂)) = stepMeasure μ :=
          Measure.infinitePi_map_eval (fun _ : ℕ ↦ stepMeasure μ) (k₁ + k₂)
        rw [← stepMeasure_singleton, ← hmap, Measure.map_apply (measurable_pi_apply (k₁ + k₂))
          (measurableSet_singleton _)]
      rw [hi, hcoord, ← ENNReal.ofReal_mul (mul_nonneg ((hμ.pow k₁).coeff_nonneg h)
        ((hμ.pow k₂).coeff_nonneg _)), mul_assoc]
    simp_rw [hterm]
    let S_y : Finset G := (μ ^ k₂).coeff.support.image (fun z ↦ h * z)
    rw [tsum_eq_sum (s := S_y) fun y hy ↦ by
      have hnot : h⁻¹ * y ∉ (μ ^ k₂).coeff.support := fun hmem ↦
        hy (Finset.mem_image.mpr ⟨h⁻¹ * y, hmem, mul_inv_cancel_left h y⟩)
      simp [Finsupp.notMem_support_iff.mp hnot]]
    have hmul_eq : (μ ^ k₁).coeff h * (μ ^ (k₂ + 1)).coeff (h⁻¹ * x) =
        ∑ y ∈ S_y, (μ ^ k₁).coeff h * ((μ ^ k₂).coeff (h⁻¹ * y) * μ.coeff (y⁻¹ * x)) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [pow_succ, MonoidAlgebra.coeff_mul, Finsupp.sum]
      rw [Finset.sum_image (fun a _ b _ hab ↦ mul_left_cancel hab)]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [inv_mul_cancel_left, Finsupp.sum]
      have hiff : ∀ w : G, (z * w = h⁻¹ * x) ↔ (w = (h * z)⁻¹ * x) := fun w ↦ by
        constructor <;> intro hw
        · calc w = z⁻¹ * (z * w) := (inv_mul_cancel_left z w).symm
            _ = z⁻¹ * (h⁻¹ * x) := by rw [hw]
            _ = (h * z)⁻¹ * x := by group
        · rw [hw]; group
      simp_rw [hiff, Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
    rw [hmul_eq, ENNReal.ofReal_sum_of_nonneg fun y _ ↦
      mul_nonneg ((hμ.pow k₁).coeff_nonneg h)
        (mul_nonneg ((hμ.pow k₂).coeff_nonneg _) (hμ.coeff_nonneg _))]

/-- **Equation `(3)` (`\label{eq:musymmetric}`)**: by symmetry of $\mu$, for every conjugacy class
$C$ and every $k_2, k_4 \in \mathbb{N}$,
$$\sum_{h \in C} \mathbf{P}(g_{k_2} = h) \mathbf{P}(g_{k_4} = h)
  = \mathbf{P}(g_{k_2 + k_4} = 1 \text{ and } g_{k_2} \in C).$$ -/
theorem sum_conjClass_mul_eq_jointProb {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) [Countable G]
    (C : ConjClasses G) [DecidablePred (· ∈ C.carrier)] (k₂ k₄ : ℕ) :
    ∑ h ∈ (μ ^ k₂).coeff.support with h ∈ C.carrier,
        (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω k₂ = h} *
          (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω k₄ = h} =
      (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (k₂ + k₄) = 1 ∧
        Group.mulRandomWalk ω k₂ ∈ C.carrier} := by
  classical
  let _ : IsProbabilityMeasure (walkLaw μ) := isProbabilityMeasure_walkLaw hμ
  let _ : DiscreteMeasurableSpace (G × G) := inferInstance
  let _ : MeasurableMul₂ G := ⟨measurable_of_countable _⟩
  let S_C : Finset G := (μ ^ k₂).coeff.support.filter (· ∈ C.carrier)
  have hsub : {ω : ℕ → G | Group.mulRandomWalk ω (k₂ + k₄) = 1 ∧
        Group.mulRandomWalk ω k₂ ∈ C.carrier} =
      (⋃ h ∈ S_C, {ω : ℕ → G | Group.mulRandomWalk ω k₂ = h ∧
        Group.mulRandomWalk ω (k₂ + k₄) = 1}) ∪
      (⋃ h ∈ C.carrier \ (μ ^ k₂).coeff.support, {ω : ℕ → G | Group.mulRandomWalk ω k₂ = h ∧
        Group.mulRandomWalk ω (k₂ + k₄) = 1}) := by
    ext ω
    simp only [S_C, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_coe, Set.mem_sdiff, exists_prop]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hs : Group.mulRandomWalk ω k₂ ∈ (μ ^ k₂).coeff.support
      · exact Or.inl ⟨Group.mulRandomWalk ω k₂, ⟨hs, h2⟩, rfl, h1⟩
      · exact Or.inr ⟨Group.mulRandomWalk ω k₂, ⟨h2, hs⟩, rfl, h1⟩
    · rintro (⟨h, ⟨-, hC⟩, rfl, h1⟩ | ⟨h, ⟨hC, -⟩, rfl, h1⟩) <;> exact ⟨h1, hC⟩
  have hnull : walkLaw μ (⋃ h ∈ C.carrier \ (μ ^ k₂).coeff.support,
      {ω : ℕ → G | Group.mulRandomWalk ω k₂ = h ∧ Group.mulRandomWalk ω (k₂ + k₄) = 1}) = 0 := by
    rw [measure_biUnion_null_iff (Set.to_countable _)]
    intro h hh
    rw [walkLaw_inter_mulRandomWalk_eq hμ k₂ k₄ h 1, Finsupp.notMem_support_iff.mp hh.2,
      zero_mul, ENNReal.ofReal_zero]
  have hdisj : Set.PairwiseDisjoint (S_C : Set G) fun h ↦
      {ω : ℕ → G | Group.mulRandomWalk ω k₂ = h ∧ Group.mulRandomWalk ω (k₂ + k₄) = 1} := by
    intro h₁ _ h₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro ω ⟨rfl, -⟩ ⟨h2, -⟩
    exact hne h2
  have hmeas_eq : walkLaw μ {ω : ℕ → G | Group.mulRandomWalk ω (k₂ + k₄) = 1 ∧
        Group.mulRandomWalk ω k₂ ∈ C.carrier} =
      walkLaw μ (⋃ h ∈ S_C, {ω : ℕ → G | Group.mulRandomWalk ω k₂ = h ∧
        Group.mulRandomWalk ω (k₂ + k₄) = 1}) := by
    rw [hsub]
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hnull, add_zero]))
      (measure_mono Set.subset_union_left)
  rw [Measure.real, hmeas_eq, measure_biUnion_finset hdisj fun h _ ↦
    ((Group.measurable_mulRandomWalk k₂) (measurableSet_singleton h)).inter
      ((Group.measurable_mulRandomWalk (k₂ + k₄)) (measurableSet_singleton 1))]
  rw [ENNReal.toReal_sum fun h _ ↦ measure_ne_top _ _]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [walkLaw_real_mulRandomWalk_eq hμ k₂ h, walkLaw_real_mulRandomWalk_eq hμ k₄ h,
    walkLaw_inter_mulRandomWalk_eq hμ k₂ k₄ h 1, mul_one,
    ENNReal.toReal_ofReal (mul_nonneg ((hμ.pow k₂).coeff_nonneg h) ((hμ.pow k₄).coeff_nonneg _)),
    (hμ.pow k₄).coeff_inv h]

end JointProbabilityAndSymmetry

section Lemma24AndMainTheorem

variable {G : Type*} [Group G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

private lemma linear_bound_shift (C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    ((n + ⌊C * Real.log (max (n : ℝ) 2)⌋₊ + 1 : ℕ) : ℝ) ≤
      (C + 1) * (n : ℝ) + (2 * C + 1) := by
  have hmax_pos : 0 < max (n : ℝ) 2 := lt_of_lt_of_le zero_lt_two (le_max_right _ _)
  have hlog_le : Real.log (max (n : ℝ) 2) ≤ (n : ℝ) + 2 := by
    calc Real.log (max (n : ℝ) 2) ≤ max (n : ℝ) 2 :=
          (Real.log_le_sub_one_of_pos hmax_pos).trans (by linarith)
      _ ≤ (n : ℝ) + 2 := max_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hfl : (⌊C * Real.log (max (n : ℝ) 2)⌋₊ : ℝ) ≤ C * Real.log (max (n : ℝ) 2) :=
    Nat.floor_le (mul_nonneg hC (Real.log_nonneg (by linarith [le_max_right (n : ℝ) 2])))
  push_cast
  nlinarith

private lemma sum_filter_conjClass_le {μ : ℝ[G]} (hμ : μ.IsSymmetricProb)
    (h1 : (1 : G) ∈ μ.coeff.support) (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤)
    [Fact (SimpleGraph.mulCayley (μ.coeff.support : Set G)).Connected]
    {δ : ℝ} (hδ : IsHyperbolicConst
      (SimpleGraph.mulCayley (μ.coeff.support : Set G)).toUnitMetricGraph.Point δ)
    (hδ2 : 2 ≤ δ) :
    ∃ P₁ : Polynomial ℝ, (∀ n : ℕ, 0 ≤ P₁.eval (n : ℝ)) ∧
      ∀ (C : ConjClasses G) [DecidablePred (· ∈ C.carrier)] (n : ℕ),
        (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω n ∈ C.carrier} ≤
          P₁.eval (n : ℝ) * ‖markovAlgHom μ‖ ^ n := by
  classical
  let _ : Countable G := countable_of_closure_support_eq_top hgen
  let S : Set G := (μ.coeff.support : Set G)
  have hS : Group.IsFiniteSymmGenSet S := isFiniteSymmGenSet_support hμ h1 hgen
  have hρ_pos : 0 < ‖markovAlgHom μ‖ := (norm_markovAlgHom_pos_and_le_one hμ).1
  have hρ_le : ‖markovAlgHom μ‖ ≤ 1 := (norm_markovAlgHom_pos_and_le_one hμ).2
  obtain ⟨Q, C₁, hC₁_nn, hQ_nn, hsplice⟩ :=
    walkLaw_real_mulRandomWalk_finProd_le hμ h1 hgen hδ (K := max (14 * δ) 2) (le_max_right _ _)
      (k := 3) (by omega)
  let A : ℕ := (Group.cayleyBall S ⌊9 * δ⌋₊).ncard
  let linShift : Polynomial ℝ := Polynomial.C (C₁ + 1) * Polynomial.X + Polynomial.C (2 * C₁ + 1)
  let P₁ : Polynomial ℝ :=
    Q * (Polynomial.C (A : ℝ) * (Polynomial.X + 1)) * linShift ^ 3
  have hP₁_nn : ∀ n : ℕ, 0 ≤ P₁.eval (n : ℝ) := fun n ↦ by
    have h1n : 0 ≤ linShift.eval (n : ℝ) := by
      simp only [linShift, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      positivity
    simp only [P₁, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    exact mul_nonneg (mul_nonneg (hQ_nn n) (by positivity)) (pow_nonneg h1n 3)
  refine ⟨P₁, hP₁_nn, fun C _ n ↦ ?_⟩
  rw [walkLaw_real_mulRandomWalk_mem hμ n C.carrier]
  by_cases hlen_gt : n < conjLength S C
  · have hemp : ((μ ^ n).coeff.support.filter (· ∈ C.carrier)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx hxC
      have hc1 := conjLength_le_cayleyWordLength S hxC
      have hc2 : Group.cayleyWordLength S x ≤ n :=
        cayleyWordLength_le_of_mem_support_pow hμ h1 hgen hx
      omega
    rw [hemp, Finset.sum_empty]
    exact mul_nonneg (hP₁_nn n) (pow_nonneg hρ_pos.le n)
  · have hC_le : conjLength S C ≤ n := by omega
    obtain ⟨P_C, _, hP_card, hP_decomp⟩ := exists_conjPiece_subset_le_card hS hδ hδ2 C
    set n' : ℕ := n + ⌊C₁ * Real.log (max (n : ℝ) 2)⌋₊
    let X_set : Finset G := (μ ^ n).coeff.support.filter (· ∈ C.carrier)
    have hex_gh : ∀ x : X_set, ∃ p : G × G, p.2 ∈ P_C ∧ x.1 = p.1 * p.2 * p.1⁻¹ ∧
        (Group.cayleyWordLength S p.1 : ℝ) + (Group.cayleyWordLength S p.2 : ℝ) +
          (Group.cayleyWordLength S p.1⁻¹ : ℝ) ≤ (Group.cayleyWordLength S x.1 : ℝ) + 14 * δ := by
      intro ⟨x, hx⟩
      obtain ⟨g, h, hh, hxhg, hlen⟩ := hP_decomp x (Finset.mem_filter.mp hx).2
      exact ⟨(g, h), hh, hxhg, hlen⟩
    choose gh hgh_mem hgh_eq hgh_len using hex_gh
    have hterm_le : ∀ x : X_set,
        (μ ^ n).coeff x.1 ≤
          Q.eval (n : ℝ) * ∑ m ∈ compositionsFin 3 n',
            (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
              (μ ^ (m 2)).coeff (gh x).1⁻¹ := by
      intro x
      let vec : Fin 3 → G := ![(gh x).1, (gh x).2, (gh x).1⁻¹]
      have hprod : finWordProd vec = x.1 := by
        rw [hgh_eq x]
        simp [vec, finWordProd_def, mul_assoc]
      have hquasi : (∑ i : Fin 3, (Group.cayleyWordLength S (vec i) : ℝ)) ≤
          (Group.cayleyWordLength S (finWordProd vec) : ℝ) + max (14 * δ) 2 := by
        rw [hprod, Fin.sum_univ_three]
        change (Group.cayleyWordLength S (gh x).1 : ℝ) + (Group.cayleyWordLength S (gh x).2 : ℝ) +
            (Group.cayleyWordLength S (gh x).1⁻¹ : ℝ) ≤ _
        linarith [hgh_len x, le_max_left (14 * δ) 2]
      have hsp := hsplice n vec hquasi
      rw [hprod, walkLaw_real_mulRandomWalk_eq hμ n x.1] at hsp
      refine hsp.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (hQ_nn n))
      rw [Fin.prod_univ_three]
      simp only [vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        walkLaw_real_mulRandomWalk_eq hμ]
      exact le_rfl
    have hsum_x : ∑ x ∈ X_set, (μ ^ n).coeff x ≤
        Q.eval (n : ℝ) * ∑ m ∈ compositionsFin 3 n',
          ∑ x : X_set, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
            (μ ^ (m 2)).coeff (gh x).1⁻¹ := by
      calc ∑ x ∈ X_set, (μ ^ n).coeff x
          = ∑ x : X_set, (μ ^ n).coeff x.1 := (Finset.sum_attach X_set _).symm
        _ ≤ ∑ x : X_set, Q.eval (n : ℝ) * ∑ m ∈ compositionsFin 3 n',
              (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
                (μ ^ (m 2)).coeff (gh x).1⁻¹ :=
            Finset.sum_le_sum fun x _ ↦ hterm_le x
        _ = Q.eval (n : ℝ) * ∑ m ∈ compositionsFin 3 n',
              ∑ x : X_set, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
                (μ ^ (m 2)).coeff (gh x).1⁻¹ := by
            rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ m ∈ compositionsFin 3 n',
        ∑ x : X_set, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
            (μ ^ (m 2)).coeff (gh x).1⁻¹ ≤
          (P_C.card : ℝ) * ‖markovAlgHom μ‖ ^ n' := by
      intro m hm
      have hm_sum : m 0 + m 1 + m 2 = n' := by
        have h1 := (mem_compositionsFin.mp hm)
        simpa [Fin.sum_univ_three] using h1
      let X_act : Finset X_set := Finset.univ.filter fun x : X_set ↦
        (gh x).1 ∈ (μ ^ (m 0)).coeff.support
      have hfilt : ∑ x : X_set, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
            (μ ^ (m 2)).coeff (gh x).1⁻¹ =
          ∑ x ∈ X_act, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
            (μ ^ (m 2)).coeff (gh x).1⁻¹ := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
        have hnot : (gh x).1 ∉ (μ ^ (m 0)).coeff.support := fun hs ↦
          hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
        simp [Finsupp.notMem_support_iff.mp hnot]
      rw [hfilt]
      have hinj : Set.InjOn gh (X_act : Set X_set) := fun x₁ _ x₂ _ heq ↦ by
        apply Subtype.ext
        rw [hgh_eq x₁, hgh_eq x₂, heq]
      have hmaps : ∀ x ∈ X_act, gh x ∈ (μ ^ (m 0)).coeff.support ×ˢ P_C := fun x hx ↦
        Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx).2, hgh_mem x⟩
      have hle_prod : ∑ x ∈ X_act, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
            (μ ^ (m 2)).coeff (gh x).1⁻¹ ≤
          ∑ p ∈ (μ ^ (m 0)).coeff.support ×ˢ P_C,
            (μ ^ (m 0)).coeff p.1 * (μ ^ (m 1)).coeff p.2 * (μ ^ (m 2)).coeff p.1⁻¹ :=
        Finset.sum_le_sum_of_injOn gh hinj (Finset.image_subset_iff.mpr hmaps)
          (fun _ _ ↦ le_rfl) fun p _ _ ↦
            mul_nonneg (mul_nonneg ((hμ.pow _).coeff_nonneg _) ((hμ.pow _).coeff_nonneg _))
              ((hμ.pow _).coeff_nonneg _)
      have hfactor : ∑ p ∈ (μ ^ (m 0)).coeff.support ×ˢ P_C,
            (μ ^ (m 0)).coeff p.1 * (μ ^ (m 1)).coeff p.2 * (μ ^ (m 2)).coeff p.1⁻¹ =
          (∑ h ∈ P_C, (μ ^ (m 1)).coeff h) *
            (∑ g ∈ (μ ^ (m 0)).coeff.support, (μ ^ (m 0)).coeff g * (μ ^ (m 2)).coeff g⁻¹) := by
        rw [Finset.sum_product_right, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ ↦ by ring
      have hsum_h : ∑ h ∈ P_C, (μ ^ (m 1)).coeff h ≤ (P_C.card : ℝ) * ‖markovAlgHom μ‖ ^ (m 1) := by
        calc ∑ h ∈ P_C, (μ ^ (m 1)).coeff h
            ≤ ∑ _h ∈ P_C, ‖markovAlgHom μ‖ ^ (m 1) :=
              Finset.sum_le_sum fun h _ ↦ coeff_pow_le_norm_markovAlgHom_pow μ (m 1) h
          _ = (P_C.card : ℝ) * ‖markovAlgHom μ‖ ^ (m 1) := by simp
      have hsum_g := sum_mul_inv_le_norm_pow μ (m 0) (m 2)
      have hsum_g_nn : 0 ≤ ∑ g ∈ (μ ^ (m 0)).coeff.support,
          (μ ^ (m 0)).coeff g * (μ ^ (m 2)).coeff g⁻¹ :=
        Finset.sum_nonneg fun g _ ↦
          mul_nonneg ((hμ.pow _).coeff_nonneg _) ((hμ.pow _).coeff_nonneg _)
      calc ∑ x ∈ X_act, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
              (μ ^ (m 2)).coeff (gh x).1⁻¹
          ≤ (∑ h ∈ P_C, (μ ^ (m 1)).coeff h) *
              (∑ g ∈ (μ ^ (m 0)).coeff.support, (μ ^ (m 0)).coeff g * (μ ^ (m 2)).coeff g⁻¹) := by
            rw [← hfactor]; exact hle_prod
        _ ≤ ((P_C.card : ℝ) * ‖markovAlgHom μ‖ ^ (m 1)) * ‖markovAlgHom μ‖ ^ (m 0 + m 2) :=
            mul_le_mul hsum_h hsum_g hsum_g_nn
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ_pos.le _))
        _ = (P_C.card : ℝ) * ‖markovAlgHom μ‖ ^ n' := by
            rw [mul_assoc, ← pow_add, show m 1 + (m 0 + m 2) = n' by omega]
    have hP_card_le : (P_C.card : ℝ) ≤ (A : ℝ) * ((n : ℝ) + 1) := by
      have hmax : max (conjLength S C) 1 ≤ n + 1 := max_le (by omega) (by omega)
      have hnat : P_C.card ≤ A * (n + 1) := hP_card.trans (Nat.mul_le_mul_left A hmax)
      exact_mod_cast hnat
    have hcard_comp : ((compositionsFin 3 n').card : ℝ) ≤ (linShift.eval (n : ℝ)) ^ 3 := by
      have hc1 : ((compositionsFin 3 n').card : ℝ) ≤ ((n' + 1 : ℕ) : ℝ) ^ 3 := by
        exact_mod_cast card_compositionsFin_le 3 n'
      have hc2 : ((n' + 1 : ℕ) : ℝ) ≤ linShift.eval (n : ℝ) := by
        simp only [linShift, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        exact linear_bound_shift C₁ hC₁_nn n
      exact hc1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hc2 3)
    have hρ_pow : ‖markovAlgHom μ‖ ^ n' ≤ ‖markovAlgHom μ‖ ^ n :=
      pow_le_pow_of_le_one hρ_pos.le hρ_le (Nat.le_add_right n _)
    have hsum_comp : ∑ m ∈ compositionsFin 3 n',
        ∑ x : X_set, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
          (μ ^ (m 2)).coeff (gh x).1⁻¹ ≤
        ((A : ℝ) * ((n : ℝ) + 1)) * (linShift.eval (n : ℝ)) ^ 3 * ‖markovAlgHom μ‖ ^ n := by
      calc ∑ m ∈ compositionsFin 3 n',
              ∑ x : X_set, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
                (μ ^ (m 2)).coeff (gh x).1⁻¹
          ≤ ∑ _m ∈ compositionsFin 3 n', (P_C.card : ℝ) * ‖markovAlgHom μ‖ ^ n' :=
            Finset.sum_le_sum hinner
        _ = ((compositionsFin 3 n').card : ℝ) * ((P_C.card : ℝ) * ‖markovAlgHom μ‖ ^ n') := by
            simp
        _ ≤ (linShift.eval (n : ℝ)) ^ 3 * (((A : ℝ) * ((n : ℝ) + 1)) * ‖markovAlgHom μ‖ ^ n) :=
            mul_le_mul hcard_comp
              (mul_le_mul hP_card_le hρ_pow (pow_nonneg hρ_pos.le _) (by positivity))
              (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ_pos.le _))
              (pow_nonneg (by
                simp only [linShift, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                  Polynomial.eval_X]; positivity) 3)
        _ = ((A : ℝ) * ((n : ℝ) + 1)) * (linShift.eval (n : ℝ)) ^ 3 * ‖markovAlgHom μ‖ ^ n := by
            ring
    have hP₁_eval : P₁.eval (n : ℝ) =
        Q.eval (n : ℝ) * ((A : ℝ) * ((n : ℝ) + 1)) * (linShift.eval (n : ℝ)) ^ 3 := by
      simp [P₁]
    rw [hP₁_eval]
    calc ∑ x ∈ X_set, (μ ^ n).coeff x
        ≤ Q.eval (n : ℝ) *
            (((A : ℝ) * ((n : ℝ) + 1)) * (linShift.eval (n : ℝ)) ^ 3 * ‖markovAlgHom μ‖ ^ n) :=
          hsum_x.trans (mul_le_mul_of_nonneg_left hsum_comp (hQ_nn n))
      _ = Q.eval (n : ℝ) * ((A : ℝ) * ((n : ℝ) + 1)) * (linShift.eval (n : ℝ)) ^ 3 *
            ‖markovAlgHom μ‖ ^ n := by ring

/-- **Lemma 2.4 (`\label{lem:probability_conjugacy_class}`)**: for any symmetric finitely
supported generating probability measure $\mu$ with $1 \in \mathrm{supp}(\mu)$ on a
Gromov-hyperbolic group $G$, there is a polynomial $P_1$ such that for every conjugacy class $C$
and every $n \in \mathbb{N}$, $\mathbf{P}(g_n \in C) \le P_1(n) \rho^n$. -/
theorem walkLaw_real_mulRandomWalk_mem_conjClass_le (hG : TauCeti.IsWordHyperbolicGroup G)
    {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) (h1 : (1 : G) ∈ μ.coeff.support)
    (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤) :
    ∃ P₁ : Polynomial ℝ, (∀ n : ℕ, 0 ≤ P₁.eval (n : ℝ)) ∧
      ∀ (C : ConjClasses G) (n : ℕ),
        (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω n ∈ C.carrier} ≤
          P₁.eval (n : ℝ) * ‖markovAlgHom μ‖ ^ n := by
  classical
  have hS := isFiniteSymmGenSet_support hμ h1 hgen
  have : Fact (SimpleGraph.mulCayley (μ.coeff.support : Set G)).Connected :=
    ⟨SimpleGraph.mulCayley_connected_iff.mpr hgen⟩
  have hHyp : Metric.IsGromovHyperbolic
      (SimpleGraph.mulCayley (μ.coeff.support : Set G)).toUnitMetricGraph.Point :=
    (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hG
  obtain ⟨δ, hδ2, hδ⟩ := exists_isHyperbolicConst_ge_two
    (X := (SimpleGraph.mulCayley (μ.coeff.support : Set G)).toUnitMetricGraph.Point)
  obtain ⟨P₁, hP₁_nn, hbound⟩ := sum_filter_conjClass_le hμ h1 hgen hδ hδ2
  exact ⟨P₁, hP₁_nn, fun C n ↦ hbound C n⟩

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_union_le_of_nonneg (t a) (s.biUnion t) f hf
    linarith

/-- Auxiliary bound on $\mathbf{P}(g_n \in C^d)$ for a large conjugacy class $|C| \ge 16\delta$
and $d \ge 2$, using Lemma 2.3, 5-factor Lemma 2.1, and Equation `(3)`. -/
private lemma walkLaw_real_mulRandomWalk_mem_large_pow_le {μ : ℝ[G]} (hμ : μ.IsSymmetricProb)
    (h1 : (1 : G) ∈ μ.coeff.support) (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤)
    [Countable G] [Fact (SimpleGraph.mulCayley (μ.coeff.support : Set G)).Connected]
    {δ : ℝ} (hδ : IsHyperbolicConst
      (SimpleGraph.mulCayley (μ.coeff.support : Set G)).toUnitMetricGraph.Point δ)
    (hδ2 : 2 ≤ δ)
    {Q : Polynomial ℝ} {C₂ : ℝ} (hQ_nn : ∀ n : ℕ, 0 ≤ Q.eval (n : ℝ))
    (hsplice5 : ∀ (n : ℕ) (h : Fin 5 → G),
      (∑ i : Fin 5, (Group.cayleyWordLength (μ.coeff.support : Set G) (h i) : ℝ)) ≤
        (Group.cayleyWordLength (μ.coeff.support : Set G) (finWordProd h) : ℝ) +
          max (34 * δ) 2 →
      (walkLaw μ).real {ω | Group.mulRandomWalk ω n = finWordProd h} ≤
        Q.eval (n : ℝ) *
          ∑ m ∈ compositionsFin 5 (n + ⌊C₂ * Real.log (max (n : ℝ) 2)⌋₊),
            ∏ i : Fin 5, (walkLaw μ).real {ω | Group.mulRandomWalk ω (m i) = h i})
    {C : ConjClasses G} (hC : 16 * δ ≤ (conjLength (μ.coeff.support : Set G) C : ℝ))
    {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    let n' : ℕ := n + ⌊C₂ * Real.log (max (n : ℝ) 2)⌋₊
    (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω n ∈ (C ^ d).carrier} ≤
      ((n' + 1 : ℕ) : ℝ) ^ 2 * Q.eval (n : ℝ) *
        ∑ p ∈ (Finset.range (n' + 1) ×ˢ Finset.range (n' + 1)).filter (fun p ↦ p.1 + p.2 ≤ n'),
          ‖markovAlgHom μ‖ ^ (n' - p.1 - p.2) *
            (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
              Group.mulRandomWalk ω p.1 ∈ C.carrier} := by
  classical
  let S : Set G := (μ.coeff.support : Set G)
  have hS := isFiniteSymmGenSet_support hμ h1 hgen
  have hρ_pos : 0 < ‖markovAlgHom μ‖ := (norm_markovAlgHom_pos_and_le_one hμ).1
  set n' : ℕ := n + ⌊C₂ * Real.log (max (n : ℝ) 2)⌋₊
  rw [walkLaw_real_mulRandomWalk_mem hμ n (C ^ d).carrier]
  let X_set : Finset G := (μ ^ n).coeff.support.filter (· ∈ (C ^ d).carrier)
  have hex_gh : ∀ x : X_set, ∃ p : G × G, p.2 ∈ C.carrier ∧ x.1 = p.1 * p.2 ^ d * p.1⁻¹ ∧
      (Group.cayleyWordLength S p.1 : ℝ) + (Group.cayleyWordLength S p.2 : ℝ) +
        (Group.cayleyWordLength S (p.2 ^ (d - 2)) : ℝ) + (Group.cayleyWordLength S p.2 : ℝ) +
        (Group.cayleyWordLength S p.1⁻¹ : ℝ) ≤ (Group.cayleyWordLength S x.1 : ℝ) + 34 * δ := by
    intro ⟨x, hx⟩
    obtain ⟨g, h, hh_mem, _, hxhg, _, h34⟩ :=
      exists_conj_pow_decomp_le hS hδ hδ2 hC hd (Finset.mem_filter.mp hx).2
    exact ⟨(g, h), hh_mem, hxhg, h34⟩
  choose gh hgh_mem hgh_eq hgh_len using hex_gh
  have hterm_le : ∀ x : X_set,
      (μ ^ n).coeff x.1 ≤
        Q.eval (n : ℝ) * ∑ m ∈ compositionsFin 5 n',
          (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
            (μ ^ (m 2)).coeff ((gh x).2 ^ (d - 2)) * (μ ^ (m 3)).coeff (gh x).2 *
            (μ ^ (m 4)).coeff (gh x).1⁻¹ := by
    intro x
    let vec : Fin 5 → G := ![(gh x).1, (gh x).2, (gh x).2 ^ (d - 2), (gh x).2, (gh x).1⁻¹]
    have hprod : finWordProd vec = x.1 := by
      rw [hgh_eq x]
      have hpow_d : (gh x).2 * (gh x).2 ^ (d - 2) * (gh x).2 = (gh x).2 ^ d := by
        calc (gh x).2 * (gh x).2 ^ (d - 2) * (gh x).2
            = (gh x).2 ^ 1 * (gh x).2 ^ (d - 2) * (gh x).2 ^ 1 := by simp
          _ = (gh x).2 ^ (1 + (d - 2) + 1) := by rw [← pow_add, ← pow_add]
          _ = (gh x).2 ^ d := by congr 1; omega
      simp only [vec, finWordProd_def, List.ofFn_succ, List.ofFn_zero, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        List.prod_cons, List.prod_nil, mul_one]
      calc (gh x).1 * ((gh x).2 * ((gh x).2 ^ (d - 2) * ((gh x).2 * (gh x).1⁻¹)))
          = (gh x).1 * ((gh x).2 * (gh x).2 ^ (d - 2) * (gh x).2) * (gh x).1⁻¹ := by group
        _ = (gh x).1 * (gh x).2 ^ d * (gh x).1⁻¹ := by rw [hpow_d]
    have hquasi : (∑ i : Fin 5, (Group.cayleyWordLength S (vec i) : ℝ)) ≤
        (Group.cayleyWordLength S (finWordProd vec) : ℝ) + max (34 * δ) 2 := by
      rw [hprod, Fin.sum_univ_five]
      change (Group.cayleyWordLength S (gh x).1 : ℝ) + (Group.cayleyWordLength S (gh x).2 : ℝ) +
          (Group.cayleyWordLength S ((gh x).2 ^ (d - 2)) : ℝ) +
          (Group.cayleyWordLength S (gh x).2 : ℝ) +
          (Group.cayleyWordLength S (gh x).1⁻¹ : ℝ) ≤ _
      linarith [hgh_len x, le_max_left (34 * δ) 2]
    have hsp := hsplice5 n vec hquasi
    rw [hprod, walkLaw_real_mulRandomWalk_eq hμ n x.1] at hsp
    refine hsp.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) (hQ_nn n))
    rw [Fin.prod_univ_five]
    simp only [walkLaw_real_mulRandomWalk_eq hμ]
    exact le_rfl
  have hsum_x : ∑ x ∈ X_set, (μ ^ n).coeff x ≤
      Q.eval (n : ℝ) * ∑ m ∈ compositionsFin 5 n',
        ∑ x : X_set, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
          (μ ^ (m 2)).coeff ((gh x).2 ^ (d - 2)) * (μ ^ (m 3)).coeff (gh x).2 *
          (μ ^ (m 4)).coeff (gh x).1⁻¹ := by
    calc ∑ x ∈ X_set, (μ ^ n).coeff x
        = ∑ x : X_set, (μ ^ n).coeff x.1 := (Finset.sum_attach X_set _).symm
      _ ≤ ∑ x : X_set, Q.eval (n : ℝ) * ∑ m ∈ compositionsFin 5 n',
            (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
              (μ ^ (m 2)).coeff ((gh x).2 ^ (d - 2)) * (μ ^ (m 3)).coeff (gh x).2 *
              (μ ^ (m 4)).coeff (gh x).1⁻¹ :=
          Finset.sum_le_sum fun x _ ↦ hterm_le x
      _ = Q.eval (n : ℝ) * ∑ m ∈ compositionsFin 5 n',
            ∑ x : X_set, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
              (μ ^ (m 2)).coeff ((gh x).2 ^ (d - 2)) * (μ ^ (m 3)).coeff (gh x).2 *
              (μ ^ (m 4)).coeff (gh x).1⁻¹ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ m ∈ compositionsFin 5 n',
      ∑ x : X_set, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
          (μ ^ (m 2)).coeff ((gh x).2 ^ (d - 2)) * (μ ^ (m 3)).coeff (gh x).2 *
          (μ ^ (m 4)).coeff (gh x).1⁻¹ ≤
        ‖markovAlgHom μ‖ ^ (n' - m 1 - m 3) *
          (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (m 1 + m 3) = 1 ∧
            Group.mulRandomWalk ω (m 1) ∈ C.carrier} := by
    intro m hm
    have hm_sum : m 0 + m 1 + m 2 + m 3 + m 4 = n' := by
      have h1 := mem_compositionsFin.mp hm
      simpa [Fin.sum_univ_five, add_assoc] using h1
    let X_act : Finset X_set := Finset.univ.filter fun x : X_set ↦
      (gh x).1 ∈ (μ ^ (m 0)).coeff.support ∧ (gh x).2 ∈ (μ ^ (m 1)).coeff.support
    have hfilt : ∑ x : X_set, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
          (μ ^ (m 2)).coeff ((gh x).2 ^ (d - 2)) * (μ ^ (m 3)).coeff (gh x).2 *
          (μ ^ (m 4)).coeff (gh x).1⁻¹ =
        ∑ x ∈ X_act, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
          (μ ^ (m 2)).coeff ((gh x).2 ^ (d - 2)) * (μ ^ (m 3)).coeff (gh x).2 *
          (μ ^ (m 4)).coeff (gh x).1⁻¹ := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      rw [Finset.mem_filter] at hx
      push Not at hx
      by_cases h0 : (gh x).1 ∈ (μ ^ (m 0)).coeff.support
      · have h1not := hx (Finset.mem_univ _) h0
        simp [Finsupp.notMem_support_iff.mp h1not]
      · simp [Finsupp.notMem_support_iff.mp h0]
    rw [hfilt]
    have hbound_mid : ∑ x ∈ X_act, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
          (μ ^ (m 2)).coeff ((gh x).2 ^ (d - 2)) * (μ ^ (m 3)).coeff (gh x).2 *
          (μ ^ (m 4)).coeff (gh x).1⁻¹ ≤
        ‖markovAlgHom μ‖ ^ (m 2) *
          ∑ x ∈ X_act, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 4)).coeff (gh x).1⁻¹ *
            ((μ ^ (m 1)).coeff (gh x).2 * (μ ^ (m 3)).coeff (gh x).2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hmid := coeff_pow_le_norm_markovAlgHom_pow μ (m 2) ((gh x).2 ^ (d - 2))
      have hrest_nn : 0 ≤ (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 4)).coeff (gh x).1⁻¹ *
          ((μ ^ (m 1)).coeff (gh x).2 * (μ ^ (m 3)).coeff (gh x).2) :=
        mul_nonneg (mul_nonneg ((hμ.pow _).coeff_nonneg _) ((hμ.pow _).coeff_nonneg _))
          (mul_nonneg ((hμ.pow _).coeff_nonneg _) ((hμ.pow _).coeff_nonneg _))
      calc (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
              (μ ^ (m 2)).coeff ((gh x).2 ^ (d - 2)) * (μ ^ (m 3)).coeff (gh x).2 *
              (μ ^ (m 4)).coeff (gh x).1⁻¹
          = (μ ^ (m 2)).coeff ((gh x).2 ^ (d - 2)) *
              ((μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 4)).coeff (gh x).1⁻¹ *
                ((μ ^ (m 1)).coeff (gh x).2 * (μ ^ (m 3)).coeff (gh x).2)) := by ring
        _ ≤ ‖markovAlgHom μ‖ ^ (m 2) *
              ((μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 4)).coeff (gh x).1⁻¹ *
                ((μ ^ (m 1)).coeff (gh x).2 * (μ ^ (m 3)).coeff (gh x).2)) :=
            mul_le_mul_of_nonneg_right hmid hrest_nn
    have hinj : Set.InjOn gh (X_act : Set X_set) := fun x₁ _ x₂ _ heq ↦ by
      apply Subtype.ext
      rw [hgh_eq x₁, hgh_eq x₂, heq]
    let T_C : Finset G := (μ ^ (m 1)).coeff.support.filter (· ∈ C.carrier)
    have hmaps : ∀ x ∈ X_act, gh x ∈ (μ ^ (m 0)).coeff.support ×ˢ T_C := fun x hx ↦
      Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx).2.1,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2.2, hgh_mem x⟩⟩
    have hle_prod : ∑ x ∈ X_act, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 4)).coeff (gh x).1⁻¹ *
          ((μ ^ (m 1)).coeff (gh x).2 * (μ ^ (m 3)).coeff (gh x).2) ≤
        ∑ p ∈ (μ ^ (m 0)).coeff.support ×ˢ T_C,
          (μ ^ (m 0)).coeff p.1 * (μ ^ (m 4)).coeff p.1⁻¹ *
            ((μ ^ (m 1)).coeff p.2 * (μ ^ (m 3)).coeff p.2) :=
      Finset.sum_le_sum_of_injOn gh hinj (Finset.image_subset_iff.mpr hmaps)
        (fun _ _ ↦ le_rfl) fun p _ _ ↦
          mul_nonneg (mul_nonneg ((hμ.pow _).coeff_nonneg _) ((hμ.pow _).coeff_nonneg _))
            (mul_nonneg ((hμ.pow _).coeff_nonneg _) ((hμ.pow _).coeff_nonneg _))
    have hfactor : ∑ p ∈ (μ ^ (m 0)).coeff.support ×ˢ T_C,
          (μ ^ (m 0)).coeff p.1 * (μ ^ (m 4)).coeff p.1⁻¹ *
            ((μ ^ (m 1)).coeff p.2 * (μ ^ (m 3)).coeff p.2) =
        (∑ g ∈ (μ ^ (m 0)).coeff.support, (μ ^ (m 0)).coeff g * (μ ^ (m 4)).coeff g⁻¹) *
          (∑ h ∈ T_C, (μ ^ (m 1)).coeff h * (μ ^ (m 3)).coeff h) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.mul_sum]
    have hC_eq : ∑ h ∈ T_C, (μ ^ (m 1)).coeff h * (μ ^ (m 3)).coeff h =
        (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (m 1 + m 3) = 1 ∧
          Group.mulRandomWalk ω (m 1) ∈ C.carrier} := by
      rw [← sum_conjClass_mul_eq_jointProb hμ C (m 1) (m 3)]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [walkLaw_real_mulRandomWalk_eq hμ (m 1) h, walkLaw_real_mulRandomWalk_eq hμ (m 3) h]
    calc ∑ x ∈ X_act, (μ ^ (m 0)).coeff (gh x).1 * (μ ^ (m 1)).coeff (gh x).2 *
            (μ ^ (m 2)).coeff ((gh x).2 ^ (d - 2)) * (μ ^ (m 3)).coeff (gh x).2 *
            (μ ^ (m 4)).coeff (gh x).1⁻¹
        ≤ ‖markovAlgHom μ‖ ^ (m 2) *
            ((∑ g ∈ (μ ^ (m 0)).coeff.support, (μ ^ (m 0)).coeff g * (μ ^ (m 4)).coeff g⁻¹) *
              (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (m 1 + m 3) = 1 ∧
                Group.mulRandomWalk ω (m 1) ∈ C.carrier}) := by
          refine hbound_mid.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ_pos.le _))
          rw [← hC_eq, ← hfactor]
          exact hle_prod
      _ ≤ ‖markovAlgHom μ‖ ^ (m 2) *
            (‖markovAlgHom μ‖ ^ (m 0 + m 4) *
              (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (m 1 + m 3) = 1 ∧
                Group.mulRandomWalk ω (m 1) ∈ C.carrier}) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (sum_mul_inv_le_norm_pow μ (m 0) (m 4))
              MeasureTheory.measureReal_nonneg)
            (pow_nonneg hρ_pos.le _)
      _ = ‖markovAlgHom μ‖ ^ (n' - m 1 - m 3) *
            (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (m 1 + m 3) = 1 ∧
              Group.mulRandomWalk ω (m 1) ∈ C.carrier} := by
          rw [← mul_assoc, ← pow_add, show m 2 + (m 0 + m 4) = n' - m 1 - m 3 by omega]
  let P_idx : Finset (ℕ × ℕ) :=
    (Finset.range (n' + 1) ×ˢ Finset.range (n' + 1)).filter fun p ↦ p.1 + p.2 ≤ n'
  have hgroup : ∑ m ∈ compositionsFin 5 n',
        ‖markovAlgHom μ‖ ^ (n' - m 1 - m 3) *
          (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (m 1 + m 3) = 1 ∧
            Group.mulRandomWalk ω (m 1) ∈ C.carrier} ≤
      ((n' + 1 : ℕ) : ℝ) ^ 2 *
        ∑ p ∈ P_idx, ‖markovAlgHom μ‖ ^ (n' - p.1 - p.2) *
          (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
            Group.mulRandomWalk ω p.1 ∈ C.carrier} := by
    have hmaps_P : ∀ m ∈ compositionsFin 5 n', (m 1, m 3) ∈ P_idx := fun m hm ↦ by
      have h1 := mem_compositionsFin.mp hm
      rw [Fin.sum_univ_five] at h1
      simp only [P_idx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_P, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hfiber_eq :
        ∑ m ∈ (compositionsFin 5 n').filter (fun m ↦ (m 1, m 3) = p),
          ‖markovAlgHom μ‖ ^ (n' - m 1 - m 3) *
            (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (m 1 + m 3) = 1 ∧
              Group.mulRandomWalk ω (m 1) ∈ C.carrier} =
        (((compositionsFin 5 n').filter (fun m ↦ (m 1, m 3) = p)).card : ℝ) *
          (‖markovAlgHom μ‖ ^ (n' - p.1 - p.2) *
            (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
              Group.mulRandomWalk ω p.1 ∈ C.carrier}) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmp := (Finset.mem_filter.mp hm).2
      have h1 : m 1 = p.1 := congrArg Prod.fst hmp
      have h3 : m 3 = p.2 := congrArg Prod.snd hmp
      rw [h1, h3]
    rw [hfiber_eq]
    have hfiber_card :
        ((compositionsFin 5 n').filter (fun m ↦ (m 1, m 3) = p)).card ≤ (n' + 1) ^ 2 := by
      let proj : (Fin 5 → ℕ) → ℕ × ℕ := fun m ↦ (m 0, m 2)
      have hinj_proj : Set.InjOn proj
          (((compositionsFin 5 n').filter (fun m ↦ (m 1, m 3) = p) : Finset (Fin 5 → ℕ)) :
            Set (Fin 5 → ℕ)) := by
        intro m₁ hm₁ m₂ hm₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
        have hs₁ := mem_compositionsFin.mp hm₁.1
        have hs₂ := mem_compositionsFin.mp hm₂.1
        rw [Fin.sum_univ_five] at hs₁ hs₂
        have h0 : m₁ 0 = m₂ 0 := congrArg Prod.fst heq
        have h2 : m₁ 2 = m₂ 2 := congrArg Prod.snd heq
        have h1 : m₁ 1 = m₂ 1 := (congrArg Prod.fst hm₁.2).trans (congrArg Prod.fst hm₂.2).symm
        have h3 : m₁ 3 = m₂ 3 := (congrArg Prod.snd hm₁.2).trans (congrArg Prod.snd hm₂.2).symm
        have h4 : m₁ 4 = m₂ 4 := by omega
        ext i; fin_cases i <;> assumption
      have hsub_img :
          (((compositionsFin 5 n').filter (fun m ↦ (m 1, m 3) = p)).image proj) ⊆
            Finset.range (n' + 1) ×ˢ Finset.range (n' + 1) := by
        intro q hq
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
        have hs := mem_compositionsFin.mp (Finset.mem_filter.mp hm).1
        rw [Fin.sum_univ_five] at hs
        simp only [proj, Finset.mem_product, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      calc ((compositionsFin 5 n').filter (fun m ↦ (m 1, m 3) = p)).card
          = (((compositionsFin 5 n').filter (fun m ↦ (m 1, m 3) = p)).image proj).card :=
            (Finset.card_image_of_injOn hinj_proj).symm
        _ ≤ (Finset.range (n' + 1) ×ˢ Finset.range (n' + 1)).card :=
            Finset.card_le_card hsub_img
        _ = (n' + 1) ^ 2 := by simp [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfiber_card)
      (mul_nonneg (pow_nonneg hρ_pos.le _) MeasureTheory.measureReal_nonneg)
  calc ∑ x ∈ X_set, (μ ^ n).coeff x
      ≤ Q.eval (n : ℝ) * ∑ m ∈ compositionsFin 5 n',
          ‖markovAlgHom μ‖ ^ (n' - m 1 - m 3) *
            (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (m 1 + m 3) = 1 ∧
              Group.mulRandomWalk ω (m 1) ∈ C.carrier} :=
        hsum_x.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (hQ_nn n))
    _ ≤ Q.eval (n : ℝ) * (((n' + 1 : ℕ) : ℝ) ^ 2 *
          ∑ p ∈ P_idx, ‖markovAlgHom μ‖ ^ (n' - p.1 - p.2) *
            (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
              Group.mulRandomWalk ω p.1 ∈ C.carrier}) :=
        mul_le_mul_of_nonneg_left hgroup (hQ_nn n)
    _ = ((n' + 1 : ℕ) : ℝ) ^ 2 * Q.eval (n : ℝ) *
          ∑ p ∈ P_idx, ‖markovAlgHom μ‖ ^ (n' - p.1 - p.2) *
            (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
              Group.mulRandomWalk ω p.1 ∈ C.carrier} := by ring

/-- **Theorem 0.1 (`\label{thm:properPower}`)**: let $G$ be a Gromov-hyperbolic group and let
$\mu \in \mathbb{R}[G]$ be a symmetric finitely supported generating probability measure with
$1 \in \mathrm{supp}(\mu)$ and spectral radius $\rho = \lVert M_\mu \rVert$. Then there exists a
polynomial $P \in \mathbb{R}[X]$ such that for every $n \in \mathbb{N}$,
$$\mathbf{P}(g_n \text{ is a proper power}) \le P(n) \rho^n.$$ -/
theorem walkLaw_real_mulRandomWalk_isProperPower_le (hG : TauCeti.IsWordHyperbolicGroup G)
    {μ : ℝ[G]} (hμ : μ.IsSymmetricProb) (h1 : (1 : G) ∈ μ.coeff.support)
    (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤) :
    ∃ P : Polynomial ℝ, (∀ n : ℕ, 0 ≤ P.eval (n : ℝ)) ∧
      ∀ n : ℕ,
        (walkLaw μ).real {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω n)} ≤
          P.eval (n : ℝ) * ‖markovAlgHom μ‖ ^ n := by
  classical
  let _ : Countable G := countable_of_closure_support_eq_top hgen
  let S : Set G := (μ.coeff.support : Set G)
  have hS := isFiniteSymmGenSet_support hμ h1 hgen
  have : Fact (SimpleGraph.mulCayley S).Connected :=
    ⟨SimpleGraph.mulCayley_connected_iff.mpr hgen⟩
  have hHyp : Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point :=
    (TauCeti.isWordHyperbolicGroup_iff_toUnitMetricGraph_mulCayley hS).mp hG
  obtain ⟨δ, hδ2, hδ⟩ := exists_isHyperbolicConst_ge_two
    (X := (SimpleGraph.mulCayley S).toUnitMetricGraph.Point)
  have hρ_pos : 0 < ‖markovAlgHom μ‖ := (norm_markovAlgHom_pos_and_le_one hμ).1
  have hρ_le : ‖markovAlgHom μ‖ ≤ 1 := (norm_markovAlgHom_pos_and_le_one hμ).2
  obtain ⟨P₁, hP₁_nn, hlem24⟩ := sum_filter_conjClass_le hμ h1 hgen hδ hδ2
  obtain ⟨M, hM_small⟩ := exists_card_small_conjClass_pows_le hS δ
  obtain ⟨Q, C₂, hC₂_nn, hQ_nn, hsplice5⟩ :=
    walkLaw_real_mulRandomWalk_finProd_le hμ h1 hgen hδ (K := max (34 * δ) 2) (le_max_right _ _)
      (k := 5) (by omega)
  let linShift : Polynomial ℝ := Polynomial.C (C₂ + 1) * Polynomial.X + Polynomial.C (2 * C₂ + 1)
  let P : Polynomial ℝ :=
    Polynomial.C (M : ℝ) * (Polynomial.X + 1) * P₁ + Polynomial.X * linShift ^ 4 * Q
  have hlin_nn : ∀ n : ℕ, 0 ≤ linShift.eval (n : ℝ) := fun n ↦ by
    simp only [linShift, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; positivity
  have hP_nn : ∀ n : ℕ, 0 ≤ P.eval (n : ℝ) := fun n ↦ by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    exact add_nonneg (mul_nonneg (by positivity) (hP₁_nn n))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hlin_nn n) 4)) (hQ_nn n))
  refine ⟨P, hP_nn, fun n ↦ ?_⟩
  change (walkLaw μ).real
    {ω : ℕ → G | Group.mulRandomWalk ω n ∈ {x : G | Group.IsProperPower x}} ≤ _
  rw [walkLaw_real_mulRandomWalk_mem hμ n {x : G | Group.IsProperPower x}]
  let A₁ : Finset G := (μ ^ n).coeff.support.filter fun x ↦
    ∃ C : ConjClasses G, (conjLength S C : ℝ) < 16 * δ ∧ ∃ d : ℕ, 2 ≤ d ∧ x ∈ (C ^ d).carrier
  let A₂ : Finset G := (μ ^ n).coeff.support.filter fun x ↦
    ∃ C : ConjClasses G, 16 * δ ≤ (conjLength S C : ℝ) ∧ ∃ d : ℕ, 2 ≤ d ∧ x ∈ (C ^ d).carrier
  have hsub_A : (μ ^ n).coeff.support.filter (fun x ↦ x ∈ {y : G | Group.IsProperPower y}) ⊆
      A₁ ∪ A₂ := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨y, d, hd, rfl⟩ := Group.isProperPower_iff.mp hx.2
    have hmem_pow : y ^ d ∈ ((ConjClasses.mk y) ^ d).carrier :=
      ConjClasses.mem_pow_iff.mpr ⟨y, ConjClasses.mem_carrier_mk, rfl⟩
    rw [Finset.mem_union]
    rcases lt_or_ge (conjLength S (ConjClasses.mk y) : ℝ) (16 * δ) with hlt | hge
    · exact Or.inl (Finset.mem_filter.mpr ⟨hx.1, ConjClasses.mk y, hlt, d, hd, hmem_pow⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨hx.1, ConjClasses.mk y, hge, d, hd, hmem_pow⟩)
  have hsplit : ∑ x ∈ (μ ^ n).coeff.support with x ∈ {y : G | Group.IsProperPower y},
        (μ ^ n).coeff x ≤
      (∑ x ∈ A₁, (μ ^ n).coeff x) + (∑ x ∈ A₂, (μ ^ n).coeff x) := by
    calc ∑ x ∈ (μ ^ n).coeff.support with x ∈ {y : G | Group.IsProperPower y}, (μ ^ n).coeff x
        ≤ ∑ x ∈ A₁ ∪ A₂, (μ ^ n).coeff x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_A fun x _ _ ↦ (hμ.pow n).coeff_nonneg x
      _ ≤ (∑ x ∈ A₁, (μ ^ n).coeff x) + (∑ x ∈ A₂, (μ ^ n).coeff x) :=
          sum_union_le_of_nonneg A₁ A₂ (fun x ↦ (μ ^ n).coeff x) (hμ.pow n).coeff_nonneg
  have hp1 : ∑ x ∈ A₁, (μ ^ n).coeff x ≤
      ((M : ℝ) * ((n : ℝ) + 1) * P₁.eval (n : ℝ)) * ‖markovAlgHom μ‖ ^ n := by
    obtain ⟨hSn_fin, hSn_card⟩ := hM_small n
    let D_fin : Finset (ConjClasses G) := hSn_fin.toFinset
    have hsub1 : A₁ ⊆ D_fin.biUnion fun D ↦ (μ ^ n).coeff.support.filter (· ∈ D.carrier) := by
      intro x hx
      obtain ⟨hx_supp, C, hC_lt, d, hd, hx_Cd⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_biUnion.mpr ⟨C ^ d, ?_, Finset.mem_filter.mpr ⟨hx_supp, hx_Cd⟩⟩
      rw [Set.Finite.mem_toFinset]
      refine ⟨(conjLength_le_cayleyWordLength S hx_Cd).trans
        (cayleyWordLength_le_of_mem_support_pow hμ h1 hgen hx_supp), C, hC_lt, d, hd, rfl⟩
    have hcard_D : (D_fin.card : ℝ) ≤ (M : ℝ) * ((n : ℝ) + 1) := by
      have h1 : D_fin.card =
          ({D : ConjClasses G | conjLength S D ≤ n ∧
            ∃ C : ConjClasses G, (conjLength S C : ℝ) < 16 * δ ∧
              ∃ d : ℕ, 2 ≤ d ∧ D = C ^ d}).ncard := by
        rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      rw [h1]
      exact_mod_cast hSn_card
    calc ∑ x ∈ A₁, (μ ^ n).coeff x
        ≤ ∑ x ∈ D_fin.biUnion (fun D ↦ (μ ^ n).coeff.support.filter (· ∈ D.carrier)),
            (μ ^ n).coeff x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun x _ _ ↦ (hμ.pow n).coeff_nonneg x
      _ ≤ ∑ D ∈ D_fin, ∑ x ∈ (μ ^ n).coeff.support with x ∈ D.carrier, (μ ^ n).coeff x :=
          sum_biUnion_le_of_nonneg D_fin _ _ (hμ.pow n).coeff_nonneg
      _ = ∑ D ∈ D_fin, (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω n ∈ D.carrier} := by
          refine Finset.sum_congr rfl fun D _ ↦ (walkLaw_real_mulRandomWalk_mem hμ n D.carrier).symm
      _ ≤ ∑ _D ∈ D_fin, P₁.eval (n : ℝ) * ‖markovAlgHom μ‖ ^ n :=
          Finset.sum_le_sum fun D _ ↦ hlem24 D n
      _ = (D_fin.card : ℝ) * (P₁.eval (n : ℝ) * ‖markovAlgHom μ‖ ^ n) := by simp
      _ ≤ ((M : ℝ) * ((n : ℝ) + 1)) * (P₁.eval (n : ℝ) * ‖markovAlgHom μ‖ ^ n) :=
          mul_le_mul_of_nonneg_right hcard_D (mul_nonneg (hP₁_nn n) (pow_nonneg hρ_pos.le n))
      _ = ((M : ℝ) * ((n : ℝ) + 1) * P₁.eval (n : ℝ)) * ‖markovAlgHom μ‖ ^ n := by ring
  have hp2 : ∑ x ∈ A₂, (μ ^ n).coeff x ≤
      ((n : ℝ) * (linShift.eval (n : ℝ)) ^ 4 * Q.eval (n : ℝ)) * ‖markovAlgHom μ‖ ^ n := by
    set n' : ℕ := n + ⌊C₂ * Real.log (max (n : ℝ) 2)⌋₊
    let P_idx : Finset (ℕ × ℕ) :=
      (Finset.range (n' + 1) ×ˢ Finset.range (n' + 1)).filter fun p ↦ p.1 + p.2 ≤ n'
    have hex_Cd : ∀ x : A₂, ∃ p : ConjClasses G × ℕ,
        16 * δ ≤ (conjLength S p.1 : ℝ) ∧ 2 ≤ p.2 ∧ p.2 ≤ n ∧ x.1 ∈ (p.1 ^ p.2).carrier := by
      intro ⟨x, hx⟩
      obtain ⟨hx_supp, C, hC_ge, d, hd, hx_Cd⟩ := Finset.mem_filter.mp hx
      have hd_le : d ≤ n :=
        (conjLength_pow_ge_of_large hS hδ hδ2 hC_ge hd).trans
          ((conjLength_le_cayleyWordLength S hx_Cd).trans
            (cayleyWordLength_le_of_mem_support_pow hμ h1 hgen hx_supp))
      exact ⟨(C, d), hC_ge, hd, hd_le, hx_Cd⟩
    choose Cd hCd_ge hCd_d2 hCd_dn hCd_mem using hex_Cd
    let C_fin : Finset (ConjClasses G) := Finset.univ.image fun x : A₂ ↦ (Cd x).1
    have hC_fin_ge : ∀ C ∈ C_fin, 16 * δ ≤ (conjLength S C : ℝ) := by
      intro C hC
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
      exact hCd_ge x
    have hsub2 : A₂ ⊆ C_fin.biUnion fun C ↦
        (Finset.Icc 2 n).biUnion fun d ↦ (μ ^ n).coeff.support.filter (· ∈ (C ^ d).carrier) := by
      intro x hx
      let x' : A₂ := ⟨x, hx⟩
      refine Finset.mem_biUnion.mpr ⟨(Cd x').1, Finset.mem_image.mpr ⟨x', Finset.mem_univ _, rfl⟩,
        Finset.mem_biUnion.mpr ⟨(Cd x').2, Finset.mem_Icc.mpr ⟨hCd_d2 x', hCd_dn x'⟩,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hCd_mem x'⟩⟩⟩
    have hcard_Icc : ((Finset.Icc 2 n).card : ℝ) ≤ (n : ℝ) := by
      have h1 : (Finset.Icc 2 n).card ≤ n := by simp
      exact_mod_cast h1
    have hcard_Pidx : (P_idx.card : ℝ) ≤ ((n' + 1 : ℕ) : ℝ) ^ 2 := by
      have h1 : P_idx.card ≤ (Finset.range (n' + 1) ×ˢ Finset.range (n' + 1)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (Finset.range (n' + 1) ×ˢ Finset.range (n' + 1)).card = (n' + 1) ^ 2 := by
        simp [sq]
      rw [h2] at h1
      exact_mod_cast h1
    have hdisj_sum : ∀ p ∈ P_idx,
        ∑ C ∈ C_fin, (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
          Group.mulRandomWalk ω p.1 ∈ C.carrier} ≤
          ‖markovAlgHom μ‖ ^ (p.1 + p.2) := by
      intro p _
      let _ : IsProbabilityMeasure (walkLaw μ) := isProbabilityMeasure_walkLaw hμ
      let _ : DiscreteMeasurableSpace (G × G) := inferInstance
      let _ : MeasurableMul₂ G := ⟨measurable_of_countable _⟩
      have hdisj_C : Set.PairwiseDisjoint (C_fin : Set (ConjClasses G)) fun C ↦
          {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
            Group.mulRandomWalk ω p.1 ∈ C.carrier} := by
        intro C₁ _ C₂ _ hne
        change Disjoint _ _
        rw [Set.disjoint_left]
        rintro ω ⟨-, hC₁⟩ ⟨-, hC₂⟩
        exact hne ((ConjClasses.mem_carrier_iff_mk_eq.mp hC₁).symm.trans
          (ConjClasses.mem_carrier_iff_mk_eq.mp hC₂))
      have hmeas_C : ∀ C ∈ C_fin, MeasurableSet
          {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
            Group.mulRandomWalk ω p.1 ∈ C.carrier} := fun C _ ↦
        ((Group.measurable_mulRandomWalk (p.1 + p.2)) (measurableSet_singleton 1)).inter
          ((Group.measurable_mulRandomWalk p.1) (MeasurableSet.of_discrete))
      have hunion_sub : (⋃ C ∈ C_fin,
            {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
              Group.mulRandomWalk ω p.1 ∈ C.carrier}) ⊆
          {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1} := by
        intro ω hω
        obtain ⟨C, -, h1, -⟩ := Set.mem_iUnion₂.mp hω
        exact h1
      have hsum_eq : ∑ C ∈ C_fin,
            (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
              Group.mulRandomWalk ω p.1 ∈ C.carrier} =
          (walkLaw μ).real (⋃ C ∈ C_fin,
            {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
              Group.mulRandomWalk ω p.1 ∈ C.carrier}) := by
        rw [Measure.real, measure_biUnion_finset hdisj_C hmeas_C,
          ENNReal.toReal_sum fun C _ ↦ measure_ne_top _ _]
        rfl
      rw [hsum_eq]
      exact (MeasureTheory.measureReal_mono hunion_sub (measure_ne_top _ _)).trans
        (walkLaw_real_mulRandomWalk_eq_le hμ (p.1 + p.2) 1)
    have hn'_le : ((n' + 1 : ℕ) : ℝ) ≤ linShift.eval (n : ℝ) := by
      simp only [linShift, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      exact linear_bound_shift C₂ hC₂_nn n
    have hρ_pow : ‖markovAlgHom μ‖ ^ n' ≤ ‖markovAlgHom μ‖ ^ n :=
      pow_le_pow_of_le_one hρ_pos.le hρ_le (Nat.le_add_right n _)
    have hstep1 : ∑ x ∈ A₂, (μ ^ n).coeff x ≤
        ∑ C ∈ C_fin, ∑ d ∈ Finset.Icc 2 n,
          (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω n ∈ (C ^ d).carrier} := by
      calc ∑ x ∈ A₂, (μ ^ n).coeff x
          ≤ ∑ x ∈ C_fin.biUnion (fun C ↦ (Finset.Icc 2 n).biUnion fun d ↦
              (μ ^ n).coeff.support.filter (· ∈ (C ^ d).carrier)), (μ ^ n).coeff x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun x _ _ ↦ (hμ.pow n).coeff_nonneg x
        _ ≤ ∑ C ∈ C_fin, ∑ d ∈ Finset.Icc 2 n,
              ∑ x ∈ (μ ^ n).coeff.support with x ∈ (C ^ d).carrier, (μ ^ n).coeff x :=
            (sum_biUnion_le_of_nonneg C_fin _ _ (hμ.pow n).coeff_nonneg).trans
              (Finset.sum_le_sum fun C _ ↦
                sum_biUnion_le_of_nonneg (Finset.Icc 2 n) _ _ (hμ.pow n).coeff_nonneg)
        _ = ∑ C ∈ C_fin, ∑ d ∈ Finset.Icc 2 n,
              (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω n ∈ (C ^ d).carrier} :=
            Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun d _ ↦
              (walkLaw_real_mulRandomWalk_mem hμ n (C ^ d).carrier).symm
    have hstep2 : ∑ C ∈ C_fin, ∑ d ∈ Finset.Icc 2 n,
          (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω n ∈ (C ^ d).carrier} ≤
        ((Finset.Icc 2 n).card : ℝ) * (((n' + 1 : ℕ) : ℝ) ^ 2 * Q.eval (n : ℝ)) *
          ∑ p ∈ P_idx, ‖markovAlgHom μ‖ ^ (n' - p.1 - p.2) *
            ∑ C ∈ C_fin, (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
              Group.mulRandomWalk ω p.1 ∈ C.carrier} := by
      have hper : ∀ C ∈ C_fin, ∀ d ∈ Finset.Icc 2 n,
          (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω n ∈ (C ^ d).carrier} ≤
            ((n' + 1 : ℕ) : ℝ) ^ 2 * Q.eval (n : ℝ) *
              ∑ p ∈ P_idx, ‖markovAlgHom μ‖ ^ (n' - p.1 - p.2) *
                (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
                  Group.mulRandomWalk ω p.1 ∈ C.carrier} := fun C hC d hd ↦
        walkLaw_real_mulRandomWalk_mem_large_pow_le hμ h1 hgen hδ hδ2 hQ_nn hsplice5
          (hC_fin_ge C hC) (Finset.mem_Icc.mp hd).1 n
      have h1 := Finset.sum_le_sum fun C hC ↦ Finset.sum_le_sum fun d hd ↦ hper C hC d hd
      refine h1.trans_eq ?_
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ by rw [Finset.mul_sum]
    have hstep3 : ∑ p ∈ P_idx, ‖markovAlgHom μ‖ ^ (n' - p.1 - p.2) *
          ∑ C ∈ C_fin, (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
            Group.mulRandomWalk ω p.1 ∈ C.carrier} ≤
        (P_idx.card : ℝ) * ‖markovAlgHom μ‖ ^ n' := by
      calc ∑ p ∈ P_idx, ‖markovAlgHom μ‖ ^ (n' - p.1 - p.2) *
              ∑ C ∈ C_fin, (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
                Group.mulRandomWalk ω p.1 ∈ C.carrier}
          ≤ ∑ _p ∈ P_idx, ‖markovAlgHom μ‖ ^ n' := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hp_le : p.1 + p.2 ≤ n' := (Finset.mem_filter.mp hp).2
            calc ‖markovAlgHom μ‖ ^ (n' - p.1 - p.2) *
                  ∑ C ∈ C_fin, (walkLaw μ).real {ω : ℕ → G | Group.mulRandomWalk ω (p.1 + p.2) = 1 ∧
                    Group.mulRandomWalk ω p.1 ∈ C.carrier}
                ≤ ‖markovAlgHom μ‖ ^ (n' - p.1 - p.2) * ‖markovAlgHom μ‖ ^ (p.1 + p.2) :=
                  mul_le_mul_of_nonneg_left (hdisj_sum p hp) (pow_nonneg hρ_pos.le _)
              _ = ‖markovAlgHom μ‖ ^ n' := by
                  rw [← pow_add, show n' - p.1 - p.2 + (p.1 + p.2) = n' by omega]
        _ = (P_idx.card : ℝ) * ‖markovAlgHom μ‖ ^ n' := by simp
    have hsq : ((n' + 1 : ℕ) : ℝ) ^ 2 ≤ (linShift.eval (n : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hn'_le 2
    calc ∑ x ∈ A₂, (μ ^ n).coeff x
        ≤ ((Finset.Icc 2 n).card : ℝ) * (((n' + 1 : ℕ) : ℝ) ^ 2 * Q.eval (n : ℝ)) *
            ((P_idx.card : ℝ) * ‖markovAlgHom μ‖ ^ n') :=
          (hstep1.trans hstep2).trans (mul_le_mul_of_nonneg_left hstep3
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (hQ_nn n))))
      _ ≤ (n : ℝ) * (((linShift.eval (n : ℝ)) ^ 2) * Q.eval (n : ℝ)) *
            (((linShift.eval (n : ℝ)) ^ 2) * ‖markovAlgHom μ‖ ^ n) :=
          mul_le_mul
            (mul_le_mul hcard_Icc (mul_le_mul_of_nonneg_right hsq (hQ_nn n))
              (mul_nonneg (sq_nonneg _) (hQ_nn n)) (Nat.cast_nonneg n))
            (mul_le_mul (hcard_Pidx.trans hsq) hρ_pow (pow_nonneg hρ_pos.le _) (sq_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hρ_pos.le _))
            (mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (sq_nonneg _) (hQ_nn n)))
      _ = ((n : ℝ) * (linShift.eval (n : ℝ)) ^ 4 * Q.eval (n : ℝ)) * ‖markovAlgHom μ‖ ^ n := by
          ring
  have hP_eval : P.eval (n : ℝ) =
      (M : ℝ) * ((n : ℝ) + 1) * P₁.eval (n : ℝ) +
        (n : ℝ) * (linShift.eval (n : ℝ)) ^ 4 * Q.eval (n : ℝ) := by
    simp [P]
  rw [hP_eval, add_mul]
  exact hsplit.trans (add_le_add hp1 hp2)

private lemma polynomial_eval_le_const_mul_pow (P : Polynomial ℝ) :
    ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ n : ℕ, P.eval (n : ℝ) ≤ C * ((n : ℝ) + 1) ^ d := by
  let C : ℝ := (∑ i ∈ P.support, |P.coeff i|) + 1
  refine ⟨C, P.natDegree, by positivity, fun n ↦ ?_⟩
  rw [Polynomial.eval_eq_sum]
  calc ∑ i ∈ P.support, P.coeff i * (n : ℝ) ^ i
      ≤ ∑ i ∈ P.support, |P.coeff i| * ((n : ℝ) + 1) ^ P.natDegree := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have h1 : P.coeff i * (n : ℝ) ^ i ≤ |P.coeff i| * (n : ℝ) ^ i :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (Nat.cast_nonneg n) i)
        have h2 : (n : ℝ) ^ i ≤ ((n : ℝ) + 1) ^ P.natDegree :=
          (pow_le_pow_left₀ (Nat.cast_nonneg n) (by linarith) i).trans
            (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
              (Polynomial.le_natDegree_of_mem_supp i hi))
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
    _ = (∑ i ∈ P.support, |P.coeff i|) * ((n : ℝ) + 1) ^ P.natDegree :=
        (Finset.sum_mul ..).symm
    _ ≤ C * ((n : ℝ) + 1) ^ P.natDegree :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity)

/-- **Abstract Corollary**: on a Gromov-hyperbolic group $G$, for any symmetric finitely supported
generating probability measure $\mu$ with $1 \in \mathrm{supp}(\mu)$, the probability that $g_n$
is a proper power has the same exponential decay rate as the return probability to $1$:
$$\lim_{n \to \infty} \mathbf{P}(g_n \text{ is a proper power})^{1/n} = \lVert M_\mu \rVert.$$ -/
theorem tendsto_walkLaw_real_mulRandomWalk_isProperPower_rpow
    (hG : TauCeti.IsWordHyperbolicGroup G) {μ : ℝ[G]} (hμ : μ.IsSymmetricProb)
    (h1 : (1 : G) ∈ μ.coeff.support) (hgen : Subgroup.closure (μ.coeff.support : Set G) = ⊤) :
    Tendsto
      (fun n : ℕ ↦
        ((walkLaw μ).real {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω n)}) ^
          ((n : ℝ)⁻¹))
      atTop (𝓝 ‖markovAlgHom μ‖) := by
  let _ : Countable G := countable_of_closure_support_eq_top hgen
  let _ : IsProbabilityMeasure (walkLaw μ) := isProbabilityMeasure_walkLaw hμ
  have hρ_pos : 0 < ‖markovAlgHom μ‖ := (norm_markovAlgHom_pos_and_le_one hμ).1
  obtain ⟨P, _, hP⟩ := walkLaw_real_mulRandomWalk_isProperPower_le hG hμ h1 hgen
  obtain ⟨C, d, hC_pos, hP_le⟩ := polynomial_eval_le_const_mul_pow P
  have hlower_lim := tendsto_returnProb_rpow hμ h1
  have hupper_lim : Tendsto (fun n : ℕ ↦
      (C * ((n : ℝ) + 1) ^ d * ‖markovAlgHom μ‖ ^ n) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 ‖markovAlgHom μ‖) := by
    have hC_lim : Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hcont : ContinuousAt (fun t : ℝ ↦ C ^ t) 0 :=
        Real.continuousAt_const_rpow hC_pos.ne'
      simpa [Function.comp_def] using hcont.tendsto.comp h0
    have hn_lim : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1) ^ ((n : ℝ)⁻¹)) ^ d) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
        have hcomp : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 / (1 * ((n : ℝ) + 1) + (-1))))
            atTop (𝓝 1) :=
          (tendsto_rpow_div_mul_add 1 1 (-1) (by norm_num)).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        refine hcomp.congr fun n ↦ ?_
        congr 1; ring
      simpa using h1.pow d
    have hprod : Tendsto (fun n : ℕ ↦
        C ^ ((n : ℝ)⁻¹) * (((n : ℝ) + 1) ^ ((n : ℝ)⁻¹)) ^ d * ‖markovAlgHom μ‖)
        atTop (𝓝 ‖markovAlgHom μ‖) := by
      simpa using ((hC_lim.mul hn_lim).mul tendsto_const_nhds)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hnp1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    rw [Real.mul_rpow (mul_nonneg hC_pos.le (pow_nonneg hnp1 d)) (pow_nonneg hρ_pos.le n),
      Real.mul_rpow hC_pos.le (pow_nonneg hnp1 d),
      ← Real.rpow_natCast ((n : ℝ) + 1) d, ← Real.rpow_mul hnp1,
      mul_comm (d : ℝ), Real.rpow_mul hnp1, Real.rpow_natCast,
      ← Real.rpow_natCast ‖markovAlgHom μ‖ n, ← Real.rpow_mul hρ_pos.le,
      mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hret_le : μ.returnProb n ≤
        (walkLaw μ).real {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω n)} := by
      rw [MonoidAlgebra.returnProb_apply, ← walkLaw_real_mulRandomWalk_eq hμ n 1]
      refine MeasureTheory.measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [hω]
      exact Group.isProperPower_iff.mpr ⟨1, 2, le_rfl, by simp⟩
    exact Real.rpow_le_rpow (hμ.returnProb_nonneg n) hret_le (by positivity)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hle : (walkLaw μ).real {ω : ℕ → G | Group.IsProperPower (Group.mulRandomWalk ω n)} ≤
        C * ((n : ℝ) + 1) ^ d * ‖markovAlgHom μ‖ ^ n :=
      (hP n).trans (mul_le_mul_of_nonneg_right (hP_le n) (pow_nonneg hρ_pos.le n))
    exact Real.rpow_le_rpow MeasureTheory.measureReal_nonneg hle (by positivity)

end Lemma24AndMainTheorem

end Papers.arxiv_2508_05438
