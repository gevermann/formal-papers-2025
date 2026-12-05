module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaiyuan Rao, Calvin Hawkins, Alexander
   Benvenuti, Matthew Hale, "Generating Differentially Private Networks with a Modified
   Erdős-Rényi Model", arXiv:2509.25431, https://arxiv.org/abs/2509.25431v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25431.Foundations

import PaperLib.InformationTheory.DifferentialPrivacy.Basic

/-!
# The Graph Exponential Mechanism, Partition-Function Identity, and Edge Differential Privacy

This module formalizes under standard Lean axioms the graph exponential mechanism on finite
undirected simple graphs, its radial distance-sphere partition function analysis, the boundary
condition for sensitivity-normalized versus $A$-normalized partition functions, and its pure
$\varepsilon$-edge differential privacy guarantees:

1. **Fréchet–Nikodym distance spheres $\mathcal{X}(G, k)$**: finite spheres `distanceSphere G k` of
   candidate graphs at edge symmetric-difference distance $k$ from $G$, utility constancy
   $u(G, H) = -k$ on each sphere, disjoint exhaustion of `SimpleGraph V` over
   $0 \le k \le \binom{|V|}{2}$, fiberwise sum decomposition, exact binomial cardinality
   $|\mathcal{X}(G, k)| = \binom{\binom{|V|}{2}}{k}$ (`card_distanceSphere`), and the closed-form
   exponential utility sum $\sum_{H} \exp(c \, u(G, H)) = (1 + e^{-c})^{\binom{|V|}{2}}$.
2. **Standard exponential mechanism with $2 \Delta u$**: specialization of
   `InformationTheory.expMechanism` and `InformationTheory.expMechanismZ` to `graphUtility` and
   `globalSensitivity` (`stdGraphExpNormConst`, `stdGraphExpKernel`), establishing the
   $e^{\varepsilon / 2}$ Gibbs score ratio bound, input-graph independence of the normalization
   constant $C_G = \bigl(1 + \exp(-\varepsilon / (2 \Delta u))\bigr)^{\binom{|V|}{2}}$ (so
   $C_{G'} / C_G = 1 \le e^{\varepsilon / 2}$), Markov kernel validity, and pure
   $\varepsilon$-differential privacy.
3. **Full-budget normalization constant and sensitivity-regime analysis**: both the
   $\Delta u$-normalized sum `normConstDelta` and the $A$-parameterized closed form
   `graphExpNormConst`, proving unconditional graph-independence
   $C = \bigl(1 + \exp(-\varepsilon / \Delta u)\bigr)^{\binom{|V|}{2}}$, coincidence with
   $\bigl(1 + \exp(-\varepsilon / A)\bigr)^{\binom{|V|}{2}}$ whenever $A \le \binom{|V|}{2}$, and
   strict inequality $C < \bigl(1 + \exp(-\varepsilon / A)\bigr)^{\binom{|V|}{2}}$ whenever
   $|V| \ge 2$, $A > \binom{|V|}{2}$, and $\varepsilon > 0$ (instantiated on `Fin 4` with $A = 7$,
   $\varepsilon = 1$, and `fig1OrigGraph`).
4. **Graph exponential mechanism $\mathcal{M}_{\mathcal{G}}$ and pure $\varepsilon$-differential
   privacy**: the kernel `graphExpKernel`, probability mass function `graphExpPMF`, output measure
   `graphExpMeasure`, distance-sphere output mass `probDistanceSphereGraphExp`, pairwise likelihood
   ratio bound $\le e^\varepsilon$, kernel/measure/random-variable pure $\varepsilon$-edge
   differential privacy, canonical product-space realization `graphExpRV`, and post-processing
   invariance for arbitrary graph statistics.

## Main declarations

- `Papers.arxiv_2509_25431.distanceSphere`, `Papers.arxiv_2509_25431.biUnion_distanceSphere`,
  `Papers.arxiv_2509_25431.sum_univ_eq_sum_distanceSphere`,
  `Papers.arxiv_2509_25431.card_distanceSphere`: Fréchet–Nikodym distance spheres and binomial
  enumeration $|\mathcal{X}(G, k)| = \binom{\binom{|V|}{2}}{k}$.
- `Papers.arxiv_2509_25431.stdGraphExpNormConst`, `Papers.arxiv_2509_25431.stdGraphExpKernel`,
  `Papers.arxiv_2509_25431.exp_graphUtility_div_two_globalSensitivity_le`,
  `Papers.arxiv_2509_25431.stdGraphExpNormConst_eq`,
  `Papers.arxiv_2509_25431.isPureDP_stdGraphExpKernel`: standard $2 \Delta u$-scaled exponential
  mechanism on `SimpleGraph V`.
- `Papers.arxiv_2509_25431.normConstDelta`, `Papers.arxiv_2509_25431.graphExpNormConst`,
  `Papers.arxiv_2509_25431.sum_exp_graphUtility_div_eq_graphExpNormConst`,
  `Papers.arxiv_2509_25431.normConstDelta_eq`,
  `Papers.arxiv_2509_25431.normConstDelta_eq_graphExpNormConst_of_le_choose_two`,
  `Papers.arxiv_2509_25431.normConstDelta_lt_of_choose_two_lt`,
  `Papers.arxiv_2509_25431.normConstDelta_counterexample_fin4`: partition-function identities,
  repaired $A \le \binom{|V|}{2}$ identity, and strict over-cap counterexample.
- `Papers.arxiv_2509_25431.graphExpKernel`, `Papers.arxiv_2509_25431.graphExpPMF`,
  `Papers.arxiv_2509_25431.graphExpMeasure`,
  `Papers.arxiv_2509_25431.probDistanceSphereGraphExp`,
  `Papers.arxiv_2509_25431.graphExpKernel_div_le_exp`,
  `Papers.arxiv_2509_25431.isPureDP_graphExpKernel`,
  `Papers.arxiv_2509_25431.isDiffPrivateMeasure_graphExpMeasure`,
  `Papers.arxiv_2509_25431.isGraphEdgeDP_of_map_eq_graphExpMeasure`,
  `Papers.arxiv_2509_25431.isGraphEdgeDP_graphExpRV`: the graph exponential mechanism and its
  kernel, measure, and random-variable $\varepsilon$-differential privacy guarantees.

## Source correspondence

From `root.tex` (arXiv:2509.25431v1), Subsection
`\label{sec:exp_mech}` and Section `\label{sec:eff_mech}`:

- Definition `\label{def:exponential_mechanism}` and Equations `\label{eq:epsover2bound}`,
  `\label{eq:norm_term2}`: `stdGraphExpNormConst`, `stdGraphExpKernel`,
  `exp_graphUtility_div_two_globalSensitivity_le`, `stdGraphExpNormConst_eq`,
  `stdGraphExpNormConst_indep_of_graph`, `stdGraphExpNormConst_div_eq_one`,
  `stdGraphExpNormConst_div_le_exp_half`, `isDiscreteMarkovKernel_stdGraphExpKernel`,
  `isPureDP_stdGraphExpKernel`.
- Equation `\label{eq:X}`, Equation `\label{eq:CwithX}`, and Equation `\label{eq:mid_c}`:
  `distanceSphere`, `mem_distanceSphere_iff`, `graphUtility_of_mem_distanceSphere`,
  `distanceSphere_zero`, `distanceSphere_eq_empty_of_gt`, `pairwiseDisjoint_distanceSphere`,
  `biUnion_distanceSphere`, `sum_univ_eq_sum_distanceSphere`, `card_distanceSphere`,
  `normConstDelta_eq_sum_distanceSphere`, `sum_choose_exp_neg_mul_div_eq_graphExpNormConst`.
- Equation `\label{eq:og_c}`, Lemma `\label{lem:norm_const}`, and Equation `\label{eq:big_C}`:
  `normConstDelta`, `graphExpNormConst`, `sum_exp_graphUtility_div_eq_graphExpNormConst`,
  `normConstDelta_eq`, `normConstDelta_indep_of_graph`,
  `normConstDelta_eq_graphExpNormConst_of_le_choose_two`,
  `normConstDelta_pos_and_eq_of_le_choose_two`, `normConstDelta_eq_graphExpNormConst_iff`,
  `normConstDelta_lt_of_choose_two_lt`, `normConstDelta_ne_of_choose_two_lt`,
  `normConstDelta_counterexample_fin4`.
- Mechanism `\label{mech:em}` and Equation `\label{formula1}`: `graphExpKernel`,
  `graphExpKernel_pos`, `sum_graphExpKernel`, `isProbDist_graphExpKernel`,
  `isDiscreteMarkovKernel_graphExpKernel`, `graphExpPMF`, `graphExpMeasure`,
  `isProbabilityMeasure_graphExpMeasure`, `measureReal_graphExpMeasure_singleton`.
- Equations `\label{eq:mech1_initP}` and `\label{eq:P_k1}`: `probDistanceSphereGraphExp`,
  `probDistanceSphereGraphExp_eq_sum_distanceSphere`, `probDistanceSphereGraphExp_eq`.
- Theorem `\label{thm:mech1_dp}` and Equations `\label{eq:thm1_almost}`, `\label{eq:thm1_final}`:
  `graphExpKernel_div_eq_exp_sub`, `graphExpKernel_div_le_exp_abs`, `graphExpKernel_div_le_exp`,
  `graphExpKernel_le_exp_mul`, `isPureDP_graphExpKernel`, `isDiffPrivateMeasure_graphExpMeasure`,
  `measureReal_graphExpMeasure_le`, `isGraphEdgeDP_of_map_eq_graphExpMeasure`,
  `graphExpSampleMeasure`, `graphExpRV`, `isGraphEdgeDP_graphExpRV`,
  `isDiffPrivateRV_postProcess_graphExpRV`.

## Formalization notes

- **Lemma `\label{lem:norm_const}` (`root.tex`, lines 507–543, arXiv:2509.25431v1)**: Equation
  `\label{eq:og_c}` defines $C = \sum_{H \in \mathcal{G}_n} \exp(\varepsilon u(G, H) / \Delta u)$
  with $\Delta u$ in the denominator, and line 537 substitutes $\Delta u = A$ to obtain
  $\bigl(1 + \exp(-\varepsilon / A)\bigr)^{\binom{n}{2}}$ in Equation `\label{eq:big_C}`. Because
  $\Delta u = \min\bigl(A, \binom{n}{2}\bigr)$ (`globalSensitivity_eq_min`), the exact closed form
  for Equation `\label{eq:og_c}` is $\bigl(1 + \exp(-\varepsilon / \Delta u)\bigr)^{\binom{n}{2}}$
  (`normConstDelta_eq`), which remains independent of $G$ for all $A$
  (`normConstDelta_indep_of_graph`). When $A \le \binom{n}{2}$, $\Delta u = A$ holds and Equation
  `\label{eq:big_C}` holds as stated (`normConstDelta_eq_graphExpNormConst_of_le_choose_two`). When
  $n \ge 2$, $A > \binom{n}{2}$, and $\varepsilon > 0$, one has $0 < \Delta u = \binom{n}{2} < A$
  and strict inequality $C < \bigl(1 + \exp(-\varepsilon / A)\bigr)^{\binom{n}{2}}$
  (`normConstDelta_lt_of_choose_two_lt`; concrete witness on $n = 4, A = 7, \varepsilon = 1$ in
  `normConstDelta_counterexample_fin4`). Because Mechanism `\label{mech:em}` (Equation
  `\label{formula1}`) writes $A$ directly in both numerator and denominator, its normalization
  (`sum_graphExpKernel`) and Theorem `\label{thm:mech1_dp}` (`isPureDP_graphExpKernel`,
  `isDiffPrivateMeasure_graphExpMeasure`, `isGraphEdgeDP_graphExpRV`) hold unconditionally for all
  $A > 0$ and $\varepsilon \ge 0$.
-/

public section

namespace Papers.arxiv_2509_25431

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Sym2

/-! ### 1. Distance spheres on finite simple graphs -/

section DistanceSpheres

/-- The Fréchet–Nikodym distance sphere
$\mathcal{X}(G, k) = \{H \in \mathcal{G}_V \mid d_\Delta(E(G), E(H)) = k\}$ of simple graphs on $V$
whose edge sets differ from $E(G)$ in exactly $k$ unordered vertex pairs. -/
noncomputable def distanceSphere {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) : Finset (SimpleGraph V) :=
  Finset.univ.filter fun H ↦ graphEdgeDist G H = k

/-- Unfolding formula for `distanceSphere`. -/
lemma distanceSphere_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    distanceSphere G k = Finset.univ.filter (fun H ↦ graphEdgeDist G H = k) := by rfl

/-- Membership characterization for `distanceSphere G k`. -/
@[simp, grind =]
lemma mem_distanceSphere_iff {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V} {k : ℕ} :
    H ∈ distanceSphere G k ↔ graphEdgeDist G H = k := by simp [distanceSphere]

/-- Every graph $H$ in `distanceSphere G k` has edge symmetric-difference distance $k$ from $G$. -/
lemma graphEdgeDist_of_mem_distanceSphere {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {k : ℕ} (hH : H ∈ distanceSphere G k) : graphEdgeDist G H = k :=
  mem_distanceSphere_iff.mp hH

/-- Every graph $H$ in `distanceSphere G k` has utility $u(G, H) = -k$. -/
lemma graphUtility_of_mem_distanceSphere {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} {k : ℕ} (hH : H ∈ distanceSphere G k) : graphUtility G H = -(k : ℤ) := by
  rw [graphUtility_eq_neg_graphEdgeDist, mem_distanceSphere_iff.mp hH]

/-- Coercing `distanceSphere G k` to `Set (SimpleGraph V)` gives $\{H \mid u(G, H) = -k\}$. -/
lemma coe_distanceSphere_eq_utility_set {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    (distanceSphere G k : Set (SimpleGraph V)) =
      {H : SimpleGraph V | graphUtility G H = -(k : ℤ)} := by
  ext H; simp [graphUtility_eq_neg_graphEdgeDist]

/-- The $0$-distance sphere around $G$ is the singleton $\{G\}$. -/
@[simp]
lemma distanceSphere_zero {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    distanceSphere G 0 = {G} := by
  ext H; rw [mem_distanceSphere_iff, Finset.mem_singleton, graphEdgeDist_eq_zero_iff, eq_comm]

/-- The maximum-radius sphere at $k = \binom{|V|}{2}$ around $G$ is $\{G^{\mathrm{c}}\}$. -/
lemma distanceSphere_choose_two {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    distanceSphere G ((Fintype.card V).choose 2) = {Gᶜ} := by
  ext H; rw [mem_distanceSphere_iff, Finset.mem_singleton, graphEdgeDist_eq_choose_two_iff]

/-- Any distance sphere of radius $k > \binom{|V|}{2}$ is empty. -/
lemma distanceSphere_eq_empty_of_gt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (hk : (Fintype.card V).choose 2 < k) : distanceSphere G k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro H hH
  have hle := graphEdgeDist_le_choose_two G H
  rw [mem_distanceSphere_iff.mp hH] at hle
  exact not_lt_of_ge hle hk

/-- Distance spheres around $G$ of distinct radii are pairwise disjoint. -/
lemma pairwiseDisjoint_distanceSphere {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (Set.univ : Set ℕ).PairwiseDisjoint (distanceSphere G) := by
  intro k₁ _ k₂ _ hk
  change Disjoint (distanceSphere G k₁) (distanceSphere G k₂)
  rw [Finset.disjoint_left]
  exact fun _ h₁ h₂ ↦ hk ((mem_distanceSphere_iff.mp h₁).symm.trans (mem_distanceSphere_iff.mp h₂))

/-- The distance spheres $\mathcal{X}(G, k)$ for $0 \le k \le \binom{|V|}{2}$ exhaust
`SimpleGraph V`. -/
theorem biUnion_distanceSphere {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq (SimpleGraph V)] (G : SimpleGraph V) :
    (Finset.range ((Fintype.card V).choose 2 + 1)).biUnion (distanceSphere G) = Finset.univ := by
  ext H
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_distanceSphere_iff, Finset.mem_univ,
    iff_true]
  exact ⟨graphEdgeDist G H, Nat.lt_succ_of_le (graphEdgeDist_le_choose_two G H), rfl⟩

/-- Fiberwise decomposition of any sum over `SimpleGraph V` into radial sums over the distance
spheres $\mathcal{X}(G, k)$ for $0 \le k \le \binom{|V|}{2}$. -/
theorem sum_univ_eq_sum_distanceSphere {V β : Type*} [Fintype V] [DecidableEq V]
    [AddCommMonoid β] (G : SimpleGraph V) (f : SimpleGraph V → β) :
    (∑ H : SimpleGraph V, f H) =
      ∑ k ∈ Finset.range ((Fintype.card V).choose 2 + 1), ∑ H ∈ distanceSphere G k, f H := by
  classical
  rw [← biUnion_distanceSphere G, Finset.sum_biUnion]
  exact (pairwiseDisjoint_distanceSphere G).subset (Set.subset_univ _)

private lemma symmDiff_subset_offDiagPairs {V : Type*} [Fintype V] [DecidableEq V]
    {E₁ E₂ : Finset (Sym2 V)} (h₁ : E₁ ⊆ offDiagPairs V) (h₂ : E₂ ⊆ offDiagPairs V) :
    symmDiff E₁ E₂ ⊆ offDiagPairs V := by
  intro e he
  rcases Finset.mem_symmDiff.mp he with ⟨he₁, _⟩ | ⟨he₂, _⟩
  · exact h₁ he₁
  · exact h₂ he₂

private lemma symmDiff_cancel_left_finset {α : Type*} [DecidableEq α] (A B : Finset α) :
    symmDiff A (symmDiff A B) = B := by
  ext x; simp only [Finset.mem_symmDiff]; tauto

/-- Exact cardinality of the distance sphere:
$|\mathcal{X}(G, k)| = \binom{\binom{|V|}{2}}{k}$ for every finite graph $G$ and $k \in \mathbb{N}$,
established by the involutive symmetric-difference bijection onto
`(offDiagPairs V).powersetCard k`. -/
@[simp]
theorem card_distanceSphere {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    #(distanceSphere G k) = ((Fintype.card V).choose 2).choose k := by
  have hbij : #(distanceSphere G k) = #((offDiagPairs V).powersetCard k) := by
    refine Finset.card_bij'
      (fun H _ ↦ symmDiff (edgeFinsetOf G) (edgeFinsetOf H))
      (fun D _ ↦ SimpleGraph.fromEdgeSet
        ((symmDiff (edgeFinsetOf G) D : Finset (Sym2 V)) : Set (Sym2 V)))
      (fun H hH ↦ ?_) (fun D hD ↦ ?_) (fun H _ ↦ ?_) (fun D hD ↦ ?_)
    · rw [Finset.mem_powersetCard]
      refine ⟨symmDiff_subset_offDiagPairs (edgeFinsetOf_subset_offDiagPairs G)
        (edgeFinsetOf_subset_offDiagPairs H), ?_⟩
      rw [← graphEdgeDist_eq_card_symmDiff, mem_distanceSphere_iff.mp hH]
    · have hDsub : D ⊆ offDiagPairs V := (Finset.mem_powersetCard.mp hD).1
      have hDcard : #D = k := (Finset.mem_powersetCard.mp hD).2
      have hSub := symmDiff_subset_offDiagPairs (edgeFinsetOf_subset_offDiagPairs G) hDsub
      rw [mem_distanceSphere_iff, graphEdgeDist_eq_card_symmDiff, edgeFinsetOf_fromEdgeSet hSub,
        symmDiff_cancel_left_finset, hDcard]
    · have hSub := symmDiff_subset_offDiagPairs (edgeFinsetOf_subset_offDiagPairs G)
        (symmDiff_subset_offDiagPairs (edgeFinsetOf_subset_offDiagPairs G)
          (edgeFinsetOf_subset_offDiagPairs H))
      rw [← edgeFinsetOf_inj, edgeFinsetOf_fromEdgeSet hSub, symmDiff_cancel_left_finset]
    · have hSub := symmDiff_subset_offDiagPairs (edgeFinsetOf_subset_offDiagPairs G)
        (Finset.mem_powersetCard.mp hD).1
      rw [edgeFinsetOf_fromEdgeSet hSub, symmDiff_cancel_left_finset]
  rw [hbij, Finset.card_powersetCard, card_offDiagPairs]

/-- Radial evaluation of any function of `graphEdgeDist G H` summed over `SimpleGraph V`. -/
theorem sum_univ_of_graphEdgeDist {V R : Type*} [Fintype V] [DecidableEq V] [Semiring R]
    (G : SimpleGraph V) (g : ℕ → R) :
    (∑ H : SimpleGraph V, g (graphEdgeDist G H)) =
      ∑ k ∈ Finset.range ((Fintype.card V).choose 2 + 1),
        (((Fintype.card V).choose 2).choose k : R) * g k := by
  rw [sum_univ_eq_sum_distanceSphere G]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∀ H ∈ distanceSphere G k, g (graphEdgeDist G H) = g k :=
    fun H hH ↦ congrArg g (mem_distanceSphere_iff.mp hH)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_distanceSphere]

/-- Binomial closed form for the exponential utility partition sum with $c \in \mathbb{R}$:
$\sum_{H \in \mathcal{G}_V} \exp(c \, u(G, H)) = (1 + e^{-c})^{\binom{|V|}{2}}$. -/
theorem sum_exp_mul_graphUtility {V : Type*} [Fintype V] [DecidableEq V]
    (c : ℝ) (G : SimpleGraph V) :
    (∑ H : SimpleGraph V, Real.exp (c * (graphUtility G H : ℝ))) =
      (1 + Real.exp (-c)) ^ (Fintype.card V).choose 2 := by
  let m : ℕ := (Fintype.card V).choose 2
  have hterm : ∀ H : SimpleGraph V,
      Real.exp (c * (graphUtility G H : ℝ)) = Real.exp (-c) ^ graphEdgeDist G H := by
    intro H
    rw [graphUtility_eq_neg_graphEdgeDist, Int.cast_neg, Int.cast_natCast]
    have hmul : c * -(graphEdgeDist G H : ℝ) = (graphEdgeDist G H : ℝ) * (-c) := by ring
    rw [hmul, Real.exp_nat_mul]
  simp_rw [hterm]
  rw [sum_univ_of_graphEdgeDist G (fun k ↦ Real.exp (-c) ^ k)]
  change ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * Real.exp (-c) ^ k = (1 + Real.exp (-c)) ^ m
  rw [add_comm (1 : ℝ) (Real.exp (-c)), add_pow]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end DistanceSpheres

/-! ### 2. Standard exponential mechanism with $2 \Delta u$ scaling -/

section StandardExponentialMechanism

/-- Partition function
$C_G = \sum_{H \in \mathcal{G}_V} \exp\bigl(\frac{\varepsilon u(G, H)}{2 \Delta u}\bigr)$ of the
conventional McSherry–Talwar exponential mechanism specialized to `graphUtility` and
`globalSensitivity`. -/
noncomputable def stdGraphExpNormConst {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) : ℝ :=
  InformationTheory.expMechanismZ
    (fun G' H : SimpleGraph V ↦ (graphUtility G' H : ℝ)) (globalSensitivity V A : ℝ) ε G

/-- Unfolding formula for `stdGraphExpNormConst`. -/
lemma stdGraphExpNormConst_def {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    stdGraphExpNormConst A ε G =
      InformationTheory.expMechanismZ
        (fun G' H : SimpleGraph V ↦ (graphUtility G' H : ℝ)) (globalSensitivity V A : ℝ) ε G := by
  rfl

/-- Explicit finite-sum representation of `stdGraphExpNormConst A ε G`. -/
lemma stdGraphExpNormConst_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    stdGraphExpNormConst A ε G =
      ∑ H : SimpleGraph V,
        Real.exp (ε * (graphUtility G H : ℝ) / (2 * (globalSensitivity V A : ℝ))) := by
  rw [stdGraphExpNormConst_def, InformationTheory.expMechanismZ_apply]

/-- Strict positivity of `stdGraphExpNormConst A ε G`. -/
lemma stdGraphExpNormConst_pos {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) : 0 < stdGraphExpNormConst A ε G := by
  have _ : Nonempty (SimpleGraph V) := ⟨⊥⟩
  exact InformationTheory.expMechanismZ_pos
    (fun G' H : SimpleGraph V ↦ (graphUtility G' H : ℝ)) (globalSensitivity V A : ℝ) ε G

/-- Standard $2 \Delta u$-scaled exponential mechanism transition kernel
$(G, H) \mapsto C_G^{-1} \exp\bigl(\frac{\varepsilon u(G, H)}{2 \Delta u}\bigr)$ on
`SimpleGraph V`, defined via `InformationTheory.expMechanism`. -/
noncomputable def stdGraphExpKernel {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) : SimpleGraph V → SimpleGraph V → ℝ :=
  InformationTheory.expMechanism
    (fun G' H : SimpleGraph V ↦ (graphUtility G' H : ℝ)) (globalSensitivity V A : ℝ) ε

/-- Unfolding formula for `stdGraphExpKernel`. -/
lemma stdGraphExpKernel_def {V : Type*} [Fintype V] [DecidableEq V] (A : ℕ) (ε : ℝ) :
    stdGraphExpKernel (V := V) A ε =
      InformationTheory.expMechanism
        (fun G' H : SimpleGraph V ↦ (graphUtility G' H : ℝ)) (globalSensitivity V A : ℝ) ε := by
  rfl

/-- Pointwise evaluation of `stdGraphExpKernel` in terms of `stdGraphExpNormConst`. -/
@[simp, grind =]
lemma stdGraphExpKernel_apply {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G H : SimpleGraph V) :
    stdGraphExpKernel A ε G H =
      Real.exp (ε * (graphUtility G H : ℝ) / (2 * (globalSensitivity V A : ℝ))) /
        stdGraphExpNormConst A ε G := by
  rw [stdGraphExpKernel_def, InformationTheory.expMechanism_apply, ← stdGraphExpNormConst_def]

/-- Half-budget Gibbs score ratio bound for the standard exponential mechanism on adjacent graphs:
for $|V| \ge 2$, $A > 0$, $\varepsilon \ge 0$, and $A$-edge-adjacent $G, G'$,
$\exp\bigl(\frac{\varepsilon u(G, H)}{2 \Delta u}\bigr) /
\exp\bigl(\frac{\varepsilon u(G', H)}{2 \Delta u}\bigr) \le \exp(\varepsilon / 2)$. -/
theorem exp_graphUtility_div_two_globalSensitivity_le {V : Type*} [Fintype V]
    {A : ℕ} {ε : ℝ} (hV : 2 ≤ Fintype.card V) (hA : 0 < A) (hε : 0 ≤ ε)
    {G G' : SimpleGraph V} (hAdj : EdgeAdjacent A G G') (H : SimpleGraph V) :
    Real.exp (ε * (graphUtility G H : ℝ) / (2 * (globalSensitivity V A : ℝ))) /
      Real.exp (ε * (graphUtility G' H : ℝ) / (2 * (globalSensitivity V A : ℝ))) ≤
        Real.exp (ε / 2) := by
  have hΔ : 0 < (globalSensitivity V A : ℝ) := Nat.cast_pos.mpr (globalSensitivity_pos hV hA)
  rw [div_le_iff₀ (Real.exp_pos _)]
  exact InformationTheory.exp_score_le_of_hasSensitivity
    (hasSensitivity_graphUtility_globalSensitivity V A) hΔ hε hAdj H

/-- Exact closed form of the $2 \Delta u$-scaled normalization constant:
$C_G = \bigl(1 + \exp(-\frac{\varepsilon}{2 \Delta u})\bigr)^{\binom{|V|}{2}}$, independent of the
sensitive input graph $G$. -/
theorem stdGraphExpNormConst_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    stdGraphExpNormConst A ε G =
      (1 + Real.exp (-ε / (2 * (globalSensitivity V A : ℝ)))) ^ (Fintype.card V).choose 2 := by
  rw [stdGraphExpNormConst_eq_sum]
  have harg : ∀ H : SimpleGraph V,
      ε * (graphUtility G H : ℝ) / (2 * (globalSensitivity V A : ℝ)) =
        (ε / (2 * (globalSensitivity V A : ℝ))) * (graphUtility G H : ℝ) := fun _ ↦ by ring
  have hneg :
      -(ε / (2 * (globalSensitivity V A : ℝ))) = -ε / (2 * (globalSensitivity V A : ℝ)) := by ring
  simp_rw [harg]
  rw [sum_exp_mul_graphUtility, hneg]

/-- The normalization constant $C_G$ of the standard graph exponential mechanism is independent of
the input graph $G$. -/
lemma stdGraphExpNormConst_indep_of_graph {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G G' : SimpleGraph V) :
    stdGraphExpNormConst A ε G = stdGraphExpNormConst A ε G' := by
  rw [stdGraphExpNormConst_eq, stdGraphExpNormConst_eq]

/-- Since $C_G$ is independent of $G$, the normalization ratio $C_{G'} / C_G$ equals $1 = e^0$. -/
lemma stdGraphExpNormConst_div_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G G' : SimpleGraph V) :
    stdGraphExpNormConst A ε G' / stdGraphExpNormConst A ε G = 1 := by
  rw [stdGraphExpNormConst_indep_of_graph A ε G' G]
  exact div_self (ne_of_gt (stdGraphExpNormConst_pos A ε G))

/-- For $\varepsilon \ge 0$, the normalization ratio $C_{G'} / C_G = 1$ satisfies
$C_{G'} / C_G \le \exp(\varepsilon / 2)$. -/
theorem stdGraphExpNormConst_div_le_exp_half {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (G G' : SimpleGraph V) :
    stdGraphExpNormConst A ε G' / stdGraphExpNormConst A ε G ≤ Real.exp (ε / 2) := by
  rw [stdGraphExpNormConst_div_eq_one, Real.one_le_exp_iff]
  exact div_nonneg hε zero_le_two

/-- `stdGraphExpKernel A ε` is a discrete Markov transition kernel on `SimpleGraph V`. -/
theorem isDiscreteMarkovKernel_stdGraphExpKernel {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) :
    InformationTheory.IsDiscreteMarkovKernel (stdGraphExpKernel (V := V) A ε) := by
  have _ : Nonempty (SimpleGraph V) := ⟨⊥⟩
  exact InformationTheory.expMechanism_isDiscreteMarkovKernel
    (fun G' H : SimpleGraph V ↦ (graphUtility G' H : ℝ)) (globalSensitivity V A : ℝ) ε

/-- For $|V| \ge 2$, $A > 0$, and $\varepsilon \ge 0$, `stdGraphExpKernel A ε` satisfies pure
$\varepsilon$-differential privacy under `EdgeAdjacent A`. -/
theorem isPureDP_stdGraphExpKernel {V : Type*} [Fintype V] [DecidableEq V]
    {A : ℕ} {ε : ℝ} (hV : 2 ≤ Fintype.card V) (hA : 0 < A) (hε : 0 ≤ ε) :
    InformationTheory.IsPureDP (EdgeAdjacent (V := V) A) (stdGraphExpKernel (V := V) A ε) ε :=
  InformationTheory.isPureDP_expMechanism
    (hasSensitivity_graphUtility_globalSensitivity V A)
    (Nat.cast_pos.mpr (globalSensitivity_pos hV hA)) hε

end StandardExponentialMechanism

/-! ### 3. Full-budget normalization constant and sensitivity-regime analysis -/

section NormalizationConstantAnalysis

/-- Full-budget sensitivity-scaled normalization sum
$C = \sum_{H \in \mathcal{G}_V} \exp\bigl(\frac{\varepsilon u(G, H)}{\Delta u}\bigr)$ with global
sensitivity $\Delta u = \mathrm{globalSensitivity}\,V\,A$ in the denominator. -/
noncomputable def normConstDelta {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) : ℝ :=
  ∑ H : SimpleGraph V, Real.exp (ε * (graphUtility G H : ℝ) / (globalSensitivity V A : ℝ))

/-- Unfolding formula for `normConstDelta`. -/
lemma normConstDelta_def {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    normConstDelta A ε G =
      ∑ H : SimpleGraph V,
        Real.exp (ε * (graphUtility G H : ℝ) / (globalSensitivity V A : ℝ)) := by rfl

/-- Strict positivity of `normConstDelta A ε G`. -/
lemma normConstDelta_pos {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) : 0 < normConstDelta A ε G := by
  have _ : Nonempty (SimpleGraph V) := ⟨⊥⟩
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Distance-sphere decomposition of `normConstDelta A ε G` over $0 \le k \le \binom{|V|}{2}$. -/
lemma normConstDelta_eq_sum_distanceSphere {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    normConstDelta A ε G =
      ∑ k ∈ Finset.range ((Fintype.card V).choose 2 + 1),
        ∑ H ∈ distanceSphere G k,
          Real.exp (ε * (graphUtility G H : ℝ) / (globalSensitivity V A : ℝ)) :=
  sum_univ_eq_sum_distanceSphere G _

/-- Closed-form $A$-parameterized normalization constant
$\bigl(1 + \exp(-\varepsilon / A)\bigr)^{\binom{|V|}{2}}$ of the graph exponential mechanism. -/
noncomputable def graphExpNormConst (V : Type*) [Fintype V] (A : ℕ) (ε : ℝ) : ℝ :=
  (1 + Real.exp (-ε / (A : ℝ))) ^ (Fintype.card V).choose 2

/-- Unfolding formula for `graphExpNormConst`. -/
lemma graphExpNormConst_def (V : Type*) [Fintype V] (A : ℕ) (ε : ℝ) :
    graphExpNormConst V A ε = (1 + Real.exp (-ε / (A : ℝ))) ^ (Fintype.card V).choose 2 := by rfl

/-- Strict positivity of `graphExpNormConst V A ε`. -/
lemma graphExpNormConst_pos (V : Type*) [Fintype V] (A : ℕ) (ε : ℝ) :
    0 < graphExpNormConst V A ε := by rw [graphExpNormConst_def]; positivity

/-- `graphExpNormConst V A ε` is nonzero for all $V$, $A$, and $\varepsilon$. -/
lemma graphExpNormConst_ne_zero (V : Type*) [Fintype V] (A : ℕ) (ε : ℝ) :
    graphExpNormConst V A ε ≠ 0 := ne_of_gt (graphExpNormConst_pos V A ε)

/-- Binomial expansion identity:
$\sum_{k=0}^{\binom{|V|}{2}} \binom{\binom{|V|}{2}}{k} \exp\bigl(-\frac{k \varepsilon}{A}\bigr) =
\bigl(1 + \exp(-\frac{\varepsilon}{A})\bigr)^{\binom{|V|}{2}}$. -/
theorem sum_choose_exp_neg_mul_div_eq_graphExpNormConst (V : Type*) [Fintype V] (A : ℕ) (ε : ℝ) :
    (∑ k ∈ Finset.range ((Fintype.card V).choose 2 + 1),
      (((Fintype.card V).choose 2).choose k : ℝ) * Real.exp (-(k : ℝ) * ε / (A : ℝ))) =
        graphExpNormConst V A ε := by
  let m : ℕ := (Fintype.card V).choose 2
  rw [graphExpNormConst_def]
  change ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * Real.exp (-(k : ℝ) * ε / (A : ℝ)) =
    (1 + Real.exp (-ε / (A : ℝ))) ^ m
  rw [add_comm (1 : ℝ) (Real.exp (-ε / (A : ℝ))), add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : -(k : ℝ) * ε / (A : ℝ) = (k : ℝ) * (-ε / (A : ℝ)) := by ring
  rw [hmul, Real.exp_nat_mul]
  ring

/-- Unconditional partition-function identity with $A$ in the denominator of the exponent:
$\sum_{H \in \mathcal{G}_V} \exp\bigl(\frac{\varepsilon u(G, H)}{A}\bigr) =
\bigl(1 + \exp(-\frac{\varepsilon}{A})\bigr)^{\binom{|V|}{2}}$. -/
theorem sum_exp_graphUtility_div_eq_graphExpNormConst {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    (∑ H : SimpleGraph V, Real.exp (ε * (graphUtility G H : ℝ) / (A : ℝ))) =
      graphExpNormConst V A ε := by
  have harg : ∀ H : SimpleGraph V,
      ε * (graphUtility G H : ℝ) / (A : ℝ) = (ε / (A : ℝ)) * (graphUtility G H : ℝ) :=
    fun _ ↦ by ring
  have hneg : -(ε / (A : ℝ)) = -ε / (A : ℝ) := by ring
  simp_rw [harg]
  rw [sum_exp_mul_graphUtility, hneg, ← graphExpNormConst_def]

/-- Exact closed form of `normConstDelta` for all $A \in \mathbb{N}$ and $\varepsilon$:
$C = \bigl(1 + \exp(-\frac{\varepsilon}{\Delta u})\bigr)^{\binom{|V|}{2}}$. -/
theorem normConstDelta_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    normConstDelta A ε G =
      (1 + Real.exp (-ε / (globalSensitivity V A : ℝ))) ^ (Fintype.card V).choose 2 := by
  rw [normConstDelta_def]
  have harg : ∀ H : SimpleGraph V,
      ε * (graphUtility G H : ℝ) / (globalSensitivity V A : ℝ) =
        (ε / (globalSensitivity V A : ℝ)) * (graphUtility G H : ℝ) := fun _ ↦ by ring
  have hneg : -(ε / (globalSensitivity V A : ℝ)) = -ε / (globalSensitivity V A : ℝ) := by ring
  simp_rw [harg]
  rw [sum_exp_mul_graphUtility, hneg]

/-- `normConstDelta A ε G` is independent of the input graph $G$ for all $A$ and $\varepsilon$. -/
theorem normConstDelta_indep_of_graph {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G G' : SimpleGraph V) : normConstDelta A ε G = normConstDelta A ε G' := by
  rw [normConstDelta_eq, normConstDelta_eq]

/-- Whenever $A \le \binom{|V|}{2}$, the global sensitivity equals $A$ and `normConstDelta A ε G`
equals $\bigl(1 + \exp(-\varepsilon / A)\bigr)^{\binom{|V|}{2}}$. -/
theorem normConstDelta_eq_graphExpNormConst_of_le_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    {A : ℕ} (hAm : A ≤ (Fintype.card V).choose 2) (ε : ℝ) (G : SimpleGraph V) :
    normConstDelta A ε G = (1 + Real.exp (-ε / (A : ℝ))) ^ (Fintype.card V).choose 2 := by
  rw [normConstDelta_eq, globalSensitivity_eq_of_le_choose_two hAm]

/-- For $0 < A \le \binom{|V|}{2}$, the denominator $\Delta u$ in `normConstDelta` is strictly
positive and `normConstDelta A ε G = (1 + exp(-ε / A)) ^ ((Fintype.card V).choose 2)`. -/
theorem normConstDelta_pos_and_eq_of_le_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    {A : ℕ} (hA : 0 < A) (hAm : A ≤ (Fintype.card V).choose 2) (ε : ℝ) (G : SimpleGraph V) :
    0 < (globalSensitivity V A : ℝ) ∧
      normConstDelta A ε G = (1 + Real.exp (-ε / (A : ℝ))) ^ (Fintype.card V).choose 2 := by
  refine ⟨?_, normConstDelta_eq_graphExpNormConst_of_le_choose_two hAm ε G⟩
  rw [globalSensitivity_eq_of_le_choose_two hAm]
  exact Nat.cast_pos.mpr hA

/-- Over-cap strict inequality: whenever $|V| \ge 2$, $A > \binom{|V|}{2}$, and $\varepsilon > 0$,
the global sensitivity $\Delta u = \binom{|V|}{2}$ is strictly positive (so no division by zero
occurs in `normConstDelta`) and
`normConstDelta A ε G < (1 + exp(-ε / A)) ^ ((Fintype.card V).choose 2)`. -/
theorem normConstDelta_lt_of_choose_two_lt {V : Type*} [Fintype V] [DecidableEq V] {A : ℕ} {ε : ℝ}
    (hV : 2 ≤ Fintype.card V) (hAm : (Fintype.card V).choose 2 < A) (hε : 0 < ε)
    (G : SimpleGraph V) :
    0 < globalSensitivity V A ∧
      normConstDelta A ε G < (1 + Real.exp (-ε / (A : ℝ))) ^ (Fintype.card V).choose 2 := by
  let m : ℕ := (Fintype.card V).choose 2
  have hm_pos : 0 < m := Nat.choose_pos hV
  have hΔ_eq : globalSensitivity V A = m := by
    rw [globalSensitivity_eq_min, min_eq_right (le_of_lt hAm)]
  refine ⟨hΔ_eq ▸ hm_pos, ?_⟩
  rw [normConstDelta_eq, hΔ_eq]
  have hdiv_lt : ε / (A : ℝ) < ε / (m : ℝ) :=
    div_lt_div_of_pos_left hε (Nat.cast_pos.mpr hm_pos) (Nat.cast_lt.mpr hAm)
  have hneg_lt : -ε / (m : ℝ) < -ε / (A : ℝ) := by
    linarith [neg_lt_neg hdiv_lt, neg_div (m : ℝ) ε, neg_div (A : ℝ) ε]
  have hbase_lt : 1 + Real.exp (-ε / (m : ℝ)) < 1 + Real.exp (-ε / (A : ℝ)) := by
    linarith [Real.exp_lt_exp.mpr hneg_lt]
  exact pow_lt_pow_left₀ hbase_lt (by positivity) (Nat.ne_of_gt hm_pos)

/-- Whenever $|V| \ge 2$, $A > \binom{|V|}{2}$, and $\varepsilon > 0$, `normConstDelta A ε G`
differs from `(1 + exp(-ε / A)) ^ ((Fintype.card V).choose 2)`. -/
theorem normConstDelta_ne_of_choose_two_lt {V : Type*} [Fintype V] [DecidableEq V] {A : ℕ} {ε : ℝ}
    (hV : 2 ≤ Fintype.card V) (hAm : (Fintype.card V).choose 2 < A) (hε : 0 < ε)
    (G : SimpleGraph V) :
    normConstDelta A ε G ≠ (1 + Real.exp (-ε / (A : ℝ))) ^ (Fintype.card V).choose 2 :=
  ne_of_lt (normConstDelta_lt_of_choose_two_lt hV hAm hε G).2

/-- Necessary and sufficient condition for `normConstDelta A ε G` to agree with
`(1 + exp(-ε / A)) ^ ((Fintype.card V).choose 2)` when $|V| \ge 2$ and $\varepsilon > 0$. -/
theorem normConstDelta_eq_graphExpNormConst_iff {V : Type*} [Fintype V] [DecidableEq V]
    {A : ℕ} {ε : ℝ} (hV : 2 ≤ Fintype.card V) (hε : 0 < ε) (G : SimpleGraph V) :
    normConstDelta A ε G = (1 + Real.exp (-ε / (A : ℝ))) ^ (Fintype.card V).choose 2 ↔
      A ≤ (Fintype.card V).choose 2 := by
  refine ⟨fun hEq ↦ ?_, fun hle ↦ normConstDelta_eq_graphExpNormConst_of_le_choose_two hle ε G⟩
  by_contra hnot
  exact normConstDelta_ne_of_choose_two_lt hV (lt_of_not_ge hnot) hε G hEq

/-- On $n = 4$ vertices (`Fin 4`) with $A = 7$, the global sensitivity $\Delta u = \min(7, 6)$
equals $6$. -/
lemma globalSensitivity_fin4_seven : globalSensitivity (Fin 4) 7 = 6 := by
  rw [globalSensitivity_eq_min, Fintype.card_fin]; decide

/-- Concrete counterexample on $n = 4$ vertices (`Fin 4`), $A = 7 > \binom{4}{2} = 6$,
$\varepsilon = 1 \ge 0$, and $G = K_4$ (`fig1OrigGraph`), satisfying all standing positivity
assumptions ($n > 0$, $A > 0$, $\varepsilon \ge 0$, and $\Delta u > 0$) while
`normConstDelta 7 1 fig1OrigGraph ≠ (1 + exp(-1 / 7)) ^ (Nat.choose 4 2)`. -/
theorem normConstDelta_counterexample_fin4 :
    0 < (4 : ℕ) ∧ 0 < (7 : ℕ) ∧ (0 : ℝ) ≤ 1 ∧ 0 < globalSensitivity (Fin 4) 7 ∧
      normConstDelta 7 1 fig1OrigGraph ≠
        (1 + Real.exp (-(1 : ℝ) / (7 : ℝ))) ^ (Nat.choose 4 2) := by
  have hlt := normConstDelta_lt_of_choose_two_lt (V := Fin 4) (A := 7) (ε := 1)
    (by simp) (by decide) zero_lt_one fig1OrigGraph
  refine ⟨by omega, by omega, zero_le_one, hlt.1, ?_⟩
  simpa [Fintype.card_fin] using ne_of_lt hlt.2

end NormalizationConstantAnalysis

/-! ### 4. Graph exponential mechanism and pure $\varepsilon$-edge differential privacy -/

section GraphExponentialMechanism

/-- Transition probability kernel of the graph exponential mechanism $\mathcal{M}_{\mathcal{G}}$:
$\mathbb{P}[\mathcal{M}_{\mathcal{G}}(G) = H] =
\exp\bigl(\frac{\varepsilon u(G, H)}{A}\bigr) /
\bigl(1 + \exp(-\frac{\varepsilon}{A})\bigr)^{\binom{|V|}{2}}$. -/
noncomputable def graphExpKernel {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G H : SimpleGraph V) : ℝ :=
  Real.exp (ε * (graphUtility G H : ℝ) / (A : ℝ)) / graphExpNormConst V A ε

/-- Unfolding formula for `graphExpKernel`. -/
lemma graphExpKernel_def {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ) (G H : SimpleGraph V) :
    graphExpKernel A ε G H =
      Real.exp (ε * (graphUtility G H : ℝ) / (A : ℝ)) / graphExpNormConst V A ε := by rfl

/-- Explicit closed-form expression for `graphExpKernel A ε G H`. -/
lemma graphExpKernel_eq {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ) (G H : SimpleGraph V) :
    graphExpKernel A ε G H =
      Real.exp (ε * (graphUtility G H : ℝ) / (A : ℝ)) /
        (1 + Real.exp (-ε / (A : ℝ))) ^ (Fintype.card V).choose 2 := by rfl

/-- Every candidate graph $H$ has strictly positive probability under `graphExpKernel A ε G`. -/
lemma graphExpKernel_pos {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ) (G H : SimpleGraph V) :
    0 < graphExpKernel A ε G H := div_pos (Real.exp_pos _) (graphExpNormConst_pos V A ε)

/-- Every transition probability of `graphExpKernel A ε G` is nonnegative. -/
@[simp]
lemma graphExpKernel_nonneg {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ) (G H : SimpleGraph V) :
    0 ≤ graphExpKernel A ε G H := le_of_lt (graphExpKernel_pos A ε G H)

/-- The probabilities `graphExpKernel A ε G H` sum to $1$ over all $H \in \mathcal{G}_V$. -/
theorem sum_graphExpKernel {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) : ∑ H : SimpleGraph V, graphExpKernel A ε G H = 1 := by
  simp_rw [graphExpKernel_def, ← Finset.sum_div]
  rw [sum_exp_graphUtility_div_eq_graphExpNormConst]
  exact div_self (graphExpNormConst_ne_zero V A ε)

/-- For each input graph $G$, `graphExpKernel A ε G` is a probability distribution on
`SimpleGraph V`. -/
theorem isProbDist_graphExpKernel {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) : ProbabilityTheory.IsProbDist (graphExpKernel A ε G) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨graphExpKernel_nonneg A ε G, sum_graphExpKernel A ε G⟩

/-- `graphExpKernel A ε` is a discrete Markov transition kernel on `SimpleGraph V`. -/
theorem isDiscreteMarkovKernel_graphExpKernel {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) : InformationTheory.IsDiscreteMarkovKernel (graphExpKernel (V := V) A ε) :=
  fun G ↦ isProbDist_graphExpKernel A ε G

/-- Probability mass function `PMF (SimpleGraph V)` of the graph exponential mechanism
$\mathcal{M}_{\mathcal{G}}(G)$. -/
noncomputable def graphExpPMF {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) : PMF (SimpleGraph V) := by
  classical exact (isProbDist_graphExpKernel A ε G).toPMF

/-- Pointwise evaluation of `graphExpPMF A ε G` in `ℝ≥0∞`. -/
@[simp, grind =]
lemma graphExpPMF_apply {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ) (G H : SimpleGraph V) :
    graphExpPMF A ε G H = ENNReal.ofReal (graphExpKernel A ε G H) := by classical rfl

/-- Real-valued pointwise evaluation of `graphExpPMF A ε G` via `ENNReal.toReal`. -/
@[grind =]
lemma toReal_graphExpPMF_apply {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ) (G H : SimpleGraph V) :
    (graphExpPMF A ε G H).toReal = graphExpKernel A ε G H := by
  rw [graphExpPMF_apply, ENNReal.toReal_ofReal (graphExpKernel_nonneg A ε G H)]

/-- Converting `graphExpPMF A ε G` via `PMF.toProbDist` recovers `graphExpKernel A ε G`. -/
@[simp, grind =]
lemma toProbDist_graphExpPMF {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    (graphExpPMF A ε G).toProbDist = graphExpKernel A ε G := by
  ext H; exact toReal_graphExpPMF_apply A ε G H

/-- Output probability measure on `SimpleGraph V` induced by the graph exponential mechanism
$\mathcal{M}_{\mathcal{G}}(G)$. -/
noncomputable def graphExpMeasure {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) : Measure (SimpleGraph V) :=
  (graphExpPMF A ε G).toMeasure

/-- Unfolding formula for `graphExpMeasure`. -/
lemma graphExpMeasure_def {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    graphExpMeasure A ε G = (graphExpPMF A ε G).toMeasure := by rfl

/-- `graphExpMeasure A ε G` is a probability measure on `SimpleGraph V`. -/
scoped instance isProbabilityMeasure_graphExpMeasure {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) : IsProbabilityMeasure (graphExpMeasure A ε G) := by
  rw [graphExpMeasure_def]; infer_instance

/-- Singleton evaluation of `graphExpMeasure A ε G` in `ℝ≥0∞`. -/
@[simp, grind =]
lemma graphExpMeasure_singleton {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ) (G H : SimpleGraph V) :
    graphExpMeasure A ε G {H} = ENNReal.ofReal (graphExpKernel A ε G H) := by
  rw [graphExpMeasure_def, PMF.toMeasure_apply_singleton _ H (measurableSet_singleton H),
    graphExpPMF_apply]

/-- Real singleton evaluation of `graphExpMeasure A ε G`:
$(\mu_{\mathcal{G}}(G)).\mathrm{real}(\{H\}) = \mathrm{graphExpKernel}\,A\,\varepsilon\,G\,H$. -/
@[simp, grind =]
lemma measureReal_graphExpMeasure_singleton {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G H : SimpleGraph V) :
    (graphExpMeasure A ε G).real {H} = graphExpKernel A ε G H := by
  rw [measureReal_def, graphExpMeasure_singleton,
    ENNReal.toReal_ofReal (graphExpKernel_nonneg A ε G H)]

/-- Real measure of any finite set $S \subseteq \mathrm{SimpleGraph}\,V$ under
`graphExpMeasure A ε G`. -/
@[simp, grind =]
lemma measureReal_graphExpMeasure_finset {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) (S : Finset (SimpleGraph V)) :
    (graphExpMeasure A ε G).real (S : Set (SimpleGraph V)) = ∑ H ∈ S, graphExpKernel A ε G H := by
  rw [InformationTheory.measureReal_finset_eq_sum_singleton]
  exact Finset.sum_congr rfl fun H _ ↦ measureReal_graphExpMeasure_singleton A ε G H

/-- Probability $\mathbb{P}_k^{\mathcal{G}} =
\mathbb{P}[\mathcal{M}_{\mathcal{G}}(G) = H \text{ s.t. } u(G, H) = -k]$ that the output of the
graph exponential mechanism has utility $-k$ (equivalently, edge distance $k$ from $G$). -/
noncomputable def probDistanceSphereGraphExp {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) (k : ℕ) : ℝ :=
  (graphExpMeasure A ε G).real {H : SimpleGraph V | graphUtility G H = -(k : ℤ)}

/-- Unfolding formula for `probDistanceSphereGraphExp`. -/
lemma probDistanceSphereGraphExp_def {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) (k : ℕ) :
    probDistanceSphereGraphExp A ε G k =
      (graphExpMeasure A ε G).real {H : SimpleGraph V | graphUtility G H = -(k : ℤ)} := by rfl

/-- Under decidable vertex equality, `probDistanceSphereGraphExp A ε G k` equals the sum of
`graphExpKernel A ε G H` over `H ∈ distanceSphere G k`. -/
lemma probDistanceSphereGraphExp_eq_sum_distanceSphere {V : Type*} [Fintype V] [DecidableEq V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) (k : ℕ) :
    probDistanceSphereGraphExp A ε G k = ∑ H ∈ distanceSphere G k, graphExpKernel A ε G H := by
  rw [probDistanceSphereGraphExp_def, ← coe_distanceSphere_eq_utility_set,
    measureReal_graphExpMeasure_finset]

/-- Closed-form probability of outputting a graph at edge distance $k$ under the graph exponential
mechanism:
$\mathbb{P}_k^{\mathcal{G}} = \binom{\binom{|V|}{2}}{k} \exp\bigl(-\frac{\varepsilon k}{A}\bigr) /
\bigl(1 + \exp(-\frac{\varepsilon}{A})\bigr)^{\binom{|V|}{2}}$. -/
theorem probDistanceSphereGraphExp_eq {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G : SimpleGraph V) (k : ℕ) :
    probDistanceSphereGraphExp A ε G k =
      (((Fintype.card V).choose 2).choose k : ℝ) * Real.exp (-ε * (k : ℝ) / (A : ℝ)) /
        (1 + Real.exp (-ε / (A : ℝ))) ^ (Fintype.card V).choose 2 := by
  classical
  rw [probDistanceSphereGraphExp_eq_sum_distanceSphere]
  have hconst : ∀ H ∈ distanceSphere G k,
      graphExpKernel A ε G H =
        Real.exp (-ε * (k : ℝ) / (A : ℝ)) /
          (1 + Real.exp (-ε / (A : ℝ))) ^ (Fintype.card V).choose 2 := by
    intro H hH
    rw [graphExpKernel_eq, graphUtility_of_mem_distanceSphere hH, Int.cast_neg, Int.cast_natCast]
    congr 2; ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_distanceSphere]
  ring

/-- Pairwise likelihood ratio identity for `graphExpKernel` on any two input graphs $G, G'$:
the ratio equals $\exp\bigl(\frac{\varepsilon (u(G, H) - u(G', H))}{A}\bigr)$. -/
lemma graphExpKernel_div_eq_exp_sub {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) (G G' H : SimpleGraph V) :
    graphExpKernel A ε G H / graphExpKernel A ε G' H =
      Real.exp (ε * ((graphUtility G H : ℝ) - (graphUtility G' H : ℝ)) / (A : ℝ)) := by
  rw [graphExpKernel_def, graphExpKernel_def,
    div_div_div_cancel_right₀ (graphExpNormConst_ne_zero V A ε), ← Real.exp_sub]
  congr 1; ring

/-- Absolute-value upper bound on the likelihood ratio for $\varepsilon \ge 0$:
$\frac{\mathbb{P}[\mathcal{M}_{\mathcal{G}}(G) = H]}{\mathbb{P}[\mathcal{M}_{\mathcal{G}}(G') = H]}
\le \exp\bigl(\frac{\varepsilon |u(G, H) - u(G', H)|}{A}\bigr)$. -/
lemma graphExpKernel_div_le_exp_abs {V : Type*} [Fintype V]
    (A : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (G G' H : SimpleGraph V) :
    graphExpKernel A ε G H / graphExpKernel A ε G' H ≤
      Real.exp (ε * |(graphUtility G H : ℝ) - (graphUtility G' H : ℝ)| / (A : ℝ)) := by
  rw [graphExpKernel_div_eq_exp_sub]
  exact Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) hε) (Nat.cast_nonneg A))

/-- Pointwise likelihood ratio bound for the graph exponential mechanism: for $A > 0$,
$\varepsilon \ge 0$, $A$-edge-adjacent graphs $G, G'$, and any output graph $H$,
$\mathrm{graphExpKernel}\,A\,\varepsilon\,G\,H /
\mathrm{graphExpKernel}\,A\,\varepsilon\,G'\,H \le \exp(\varepsilon)$. -/
theorem graphExpKernel_div_le_exp {V : Type*} [Fintype V] {A : ℕ} {ε : ℝ} (hA : 0 < A)
    (hε : 0 ≤ ε) {G G' : SimpleGraph V} (hAdj : EdgeAdjacent A G G') (H : SimpleGraph V) :
    graphExpKernel A ε G H / graphExpKernel A ε G' H ≤ Real.exp ε := by
  refine (graphExpKernel_div_le_exp_abs A hε G G' H).trans (Real.exp_le_exp.mpr ?_)
  have hSens : |(graphUtility G H : ℝ) - (graphUtility G' H : ℝ)| ≤ (A : ℝ) :=
    InformationTheory.hasSensitivity_iff.mp (hasSensitivity_graphUtility V A) hAdj H
  have hRatio : |(graphUtility G H : ℝ) - (graphUtility G' H : ℝ)| / (A : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hA)).mpr hSens
  have hMul : ε * (|(graphUtility G H : ℝ) - (graphUtility G' H : ℝ)| / (A : ℝ)) ≤ ε * 1 :=
    mul_le_mul_of_nonneg_left hRatio hε
  linarith [mul_div_assoc ε |(graphUtility G H : ℝ) - (graphUtility G' H : ℝ)| (A : ℝ)]

/-- Multiplicative pointwise differential privacy bound for `graphExpKernel`: for $A > 0$,
$\varepsilon \ge 0$, and $A$-edge-adjacent $G, G'$,
$\mathrm{graphExpKernel}\,A\,\varepsilon\,G\,H \le
\exp(\varepsilon) \cdot \mathrm{graphExpKernel}\,A\,\varepsilon\,G'\,H$. -/
theorem graphExpKernel_le_exp_mul {V : Type*} [Fintype V] {A : ℕ} {ε : ℝ} (hA : 0 < A)
    (hε : 0 ≤ ε) {G G' : SimpleGraph V} (hAdj : EdgeAdjacent A G G') (H : SimpleGraph V) :
    graphExpKernel A ε G H ≤ Real.exp ε * graphExpKernel A ε G' H :=
  (div_le_iff₀ (graphExpKernel_pos A ε G' H)).mp (graphExpKernel_div_le_exp hA hε hAdj H)

/-- Pure $\varepsilon$-differential privacy of the transition kernel `graphExpKernel A ε` under
$A$-edge adjacency `EdgeAdjacent A` for all $A > 0$ and $\varepsilon \ge 0$. -/
theorem isPureDP_graphExpKernel {V : Type*} [Fintype V] {A : ℕ} {ε : ℝ} (hA : 0 < A)
    (hε : 0 ≤ ε) : InformationTheory.IsPureDP (EdgeAdjacent (V := V) A) (graphExpKernel A ε) ε := by
  rw [InformationTheory.isPureDP_iff_pointwise]
  exact fun _ _ hAdj H ↦ graphExpKernel_le_exp_mul hA hε hAdj H

/-- Measure-valued pure $\varepsilon$-differential privacy of `graphExpMeasure A ε` under
`EdgeAdjacent A` for all $A > 0$ and $\varepsilon \ge 0$. -/
theorem isDiffPrivateMeasure_graphExpMeasure {V : Type*} [Fintype V] {A : ℕ} {ε : ℝ} (hA : 0 < A)
    (hε : 0 ≤ ε) : IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) ε (graphExpMeasure A ε) := by
  change IsDiffPrivateMeasure (EdgeAdjacent (V := V) A) ε (fun G ↦ (graphExpPMF A ε G).toMeasure)
  rw [isDiffPrivateMeasure_pmf_iff_pointwise]
  intro G G' hAdj H
  rw [toReal_graphExpPMF_apply, toReal_graphExpPMF_apply]
  exact graphExpKernel_le_exp_mul hA hε hAdj H

/-- Eventwise privacy inequality for `graphExpMeasure A ε` on every subset
$S \subseteq \mathrm{SimpleGraph}\,V$. -/
theorem measureReal_graphExpMeasure_le {V : Type*} [Fintype V] {A : ℕ} {ε : ℝ} (hA : 0 < A)
    (hε : 0 ≤ ε) {G G' : SimpleGraph V} (hAdj : EdgeAdjacent A G G') (S : Set (SimpleGraph V)) :
    (graphExpMeasure A ε G).real S ≤ Real.exp ε * (graphExpMeasure A ε G').real S :=
  (isDiffPrivateMeasure_graphExpMeasure hA hε).measureReal_le hAdj MeasurableSet.of_discrete

/-- Random-variable $\varepsilon$-edge differential privacy (`IsGraphEdgeDP`) for any measurable
mechanism $M : \mathrm{SimpleGraph}\,V \to \Omega \to \mathrm{SimpleGraph}\,V$ on $(\Omega, P)$
whose pushforward law $P.\mathrm{map}(M G)$ equals `graphExpMeasure A ε G` for every $G$. -/
theorem isGraphEdgeDP_of_map_eq_graphExpMeasure {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {P : Measure Ω} {A : ℕ} {ε : ℝ} {M : SimpleGraph V → Ω → SimpleGraph V}
    (hA : 0 < A) (hε : 0 ≤ ε) (hMeas : ∀ G, Measurable (M G))
    (hLaw : ∀ G, P.map (M G) = graphExpMeasure A ε G) : IsGraphEdgeDP P A ε M := by
  rw [isGraphEdgeDP_iff_isDiffPrivateMeasure_map]
  refine ⟨hMeas, ?_⟩
  have hEq : (fun G ↦ P.map (M G)) = graphExpMeasure A ε := funext hLaw
  rw [hEq]
  exact isDiffPrivateMeasure_graphExpMeasure hA hε

/-- Canonical product probability measure on `SimpleGraph V → SimpleGraph V` simultaneously
realizing `graphExpMeasure A ε G` on every coordinate $G \in \mathrm{SimpleGraph}\,V$. -/
noncomputable def graphExpSampleMeasure {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ) :
    Measure (SimpleGraph V → SimpleGraph V) := by
  classical exact Measure.pi (graphExpMeasure A ε)

/-- `graphExpSampleMeasure A ε` is a probability measure on `SimpleGraph V → SimpleGraph V`. -/
scoped instance isProbabilityMeasure_graphExpSampleMeasure {V : Type*} [Fintype V]
    (A : ℕ) (ε : ℝ) : IsProbabilityMeasure (graphExpSampleMeasure (V := V) A ε) := by
  classical dsimp [graphExpSampleMeasure]; infer_instance

/-- Canonical coordinate-projection random-variable realization of the graph exponential mechanism
on `SimpleGraph V → SimpleGraph V`. -/
def graphExpRV {V : Type*} (G : SimpleGraph V)
    (ω : SimpleGraph V → SimpleGraph V) : SimpleGraph V := ω G

/-- Unfolding formula for `graphExpRV`. -/
lemma graphExpRV_def {V : Type*} (G : SimpleGraph V) (ω : SimpleGraph V → SimpleGraph V) :
    graphExpRV G ω = ω G := by rfl

/-- Each coordinate map `graphExpRV G` is measurable. -/
lemma measurable_graphExpRV {V : Type*} (G : SimpleGraph V) : Measurable (graphExpRV G) :=
  measurable_pi_apply G

/-- Under `graphExpSampleMeasure A ε`, the output law of `graphExpRV G` equals
`graphExpMeasure A ε G`. -/
@[simp]
lemma map_graphExpRV {V : Type*} [Fintype V] (A : ℕ) (ε : ℝ) (G : SimpleGraph V) :
    (graphExpSampleMeasure A ε).map (graphExpRV G) = graphExpMeasure A ε G := by
  classical exact (measurePreserving_eval (graphExpMeasure A ε) G).map_eq

/-- Concrete probability-space realization of the graph exponential mechanism satisfying
`IsGraphEdgeDP` for all $A > 0$ and $\varepsilon \ge 0$. -/
theorem isGraphEdgeDP_graphExpRV {V : Type*} [Fintype V] {A : ℕ} {ε : ℝ} (hA : 0 < A)
    (hε : 0 ≤ ε) : IsGraphEdgeDP (graphExpSampleMeasure (V := V) A ε) A ε graphExpRV :=
  isGraphEdgeDP_of_map_eq_graphExpMeasure hA hε measurable_graphExpRV (map_graphExpRV A ε)

/-- Post-processing corollary: for any graph summary function $h : \mathrm{SimpleGraph}\,V \to Z$
into any measurable space $Z$ (requiring no measurability assumption on $h$), computing $h$ on the
output of `graphExpRV` preserves pure $\varepsilon$-differential privacy for all $A > 0$ and
$\varepsilon \ge 0$. -/
theorem isDiffPrivateRV_postProcess_graphExpRV {V Z : Type*} [Fintype V] [MeasurableSpace Z]
    {A : ℕ} {ε : ℝ} (hA : 0 < A) (hε : 0 ≤ ε) (h : SimpleGraph V → Z) :
    IsDiffPrivateRV (graphExpSampleMeasure (V := V) A ε) (EdgeAdjacent A) ε
      (fun G ω ↦ h (graphExpRV G ω)) :=
  (isGraphEdgeDP_graphExpRV hA hε).postProcess h

end GraphExponentialMechanism

end Papers.arxiv_2509_25431
