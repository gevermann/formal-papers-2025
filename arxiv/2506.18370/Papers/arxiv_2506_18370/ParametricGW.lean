module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor J. Maciá, "Galton-Watson
   processes, simple varieties of trees and Khinchin families", arXiv:2506.18370,
   https://arxiv.org/abs/2506.18370. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18370.SimpleVarieties

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
import TauCeti.RingTheory.PowerSeries.Restricted

/-!
# Parametric Galton–Watson Processes, Total Progeny, and Rescaled Generating Series

This module formalizes Sections 6.1 and 6.2 of `arXiv:2506.18370` (Víctor J. Maciá,
*"Galton-Watson processes, simple varieties of trees and Khinchin families"*):

1. **Parametric Galton–Watson measure (Section 6.1)**: `parametricGWTreeMeasure`, defined as
   `gwPlaneTreeMeasure (khinchinLaw ψ t)` where $(Y_t)_{t \in [0, R_\psi)}$ is the unshifted
   Khinchin family of $\psi \in \mathcal{K}$, Eq. (6.1) on finite trees
   (`parametricGWTreeMeasure_singleton_finite_eq_tprod`), vanishing on infinite singletons
   (`parametricGWTreeMeasure_singleton_infinite_eq_zero`), and **Lemma 6.1**
   (`parametricGWTreeMeasure_singleton_finite_eq_treeWeight`) relating probabilistic and
   combinatorial tree weights via $\mathbf{P}(T_t = a) = \omega(a) t^{n-1} / \psi(t)^n$.
2. **Total progeny and Proposition 6.1 (Section 6.2)**: `planeTreeSize`, `finiteTreesOfSize`,
   the finite-tree measure formula
   $\mathbf{P}(|T_t| = n) = \mathbf{P}(T_t \in \mathcal{G}_n) = A_n t^{n-1} / \psi(t)^n$
   (`parametricGWTreeMeasure_real_finiteTreesOfSize`), and distributional equality
   $Z_{t/\psi(t)} \overset{d}{=} |T_t|$ in both the $\mathcal{K}^\star$ ($t \in [0, \tau]$) and
   $\mathcal{K} \setminus \mathcal{K}^\star$ ($t \in [0, R_\psi)$) regimes.
3. **Rescaled PGF and Proposition 6.2 (Section 6.2)**: `rescaledSeries`
   ($\psi_t(z) = \psi(tz)/\psi(t)$), `rescaledLagrange` ($g_t$), the exact identity
   $g_t(z) = g(tz/\psi(t))/t$ (`rescaledLagrange_eq_rescale`, `evalAt_rescaledLagrange`),
   holomorphy on $\mathbb{D}$ (`differentiableOn_evalAt_rescaledLagrange_ball_one`,
   `analyticOnNhd_evalAt_rescaledLagrange_ball_one`), continuity on $\overline{\mathbb{D}}$ and
   $\partial\mathbb{D}$ (`continuousOn_evalAt_rescaledLagrange_closedBall_one`,
   `continuousOn_evalAt_rescaledLagrange_sphere_one`), $g_t(\mathbb{D}) \subseteq \mathbb{D}$
   (`norm_evalAt_rescaledLagrange_lt_one`), PGF identification for $Z_{t/\psi(t)}$
   (`rescaledLagrange_eq_pgf_totalProgeny`), and the exact critical radius
   $R_{g_t} = \rho / (t/\psi(t)) \ge 1$ with $g_t(R_{g_t}) = \tau / t$.

## Main declarations

- `Papers.arxiv_2506_18370.parametricGWTreeMeasure`,
  `Papers.arxiv_2506_18370.parametricGWTreeMeasure_singleton_finite_eq_tprod`,
  `Papers.arxiv_2506_18370.parametricGWTreeMeasure_singleton_infinite_eq_zero`,
  `Papers.arxiv_2506_18370.parametricGWTreeMeasure_singleton_finite_eq_treeWeight`
- `Papers.arxiv_2506_18370.planeTreeSize`,
  `Papers.arxiv_2506_18370.finiteTreesOfSize`,
  `Papers.arxiv_2506_18370.parametricGWTreeMeasure_real_finiteTreesOfSize`,
  `Papers.arxiv_2506_18370.equalInDistribution_totalProgeny_of_star`,
  `Papers.arxiv_2506_18370.equalInDistribution_totalProgeny_of_not_star`
- `Papers.arxiv_2506_18370.rescaledSeries`,
  `Papers.arxiv_2506_18370.rescaledLagrange`,
  `Papers.arxiv_2506_18370.rescaledLagrange_eq_rescale`,
  `Papers.arxiv_2506_18370.evalAt_rescaledLagrange`,
  `Papers.arxiv_2506_18370.continuousOn_evalAt_rescaledLagrange_closedBall_one`,
  `Papers.arxiv_2506_18370.differentiableOn_evalAt_rescaledLagrange_ball_one`,
  `Papers.arxiv_2506_18370.analyticOnNhd_evalAt_rescaledLagrange_ball_one`,
  `Papers.arxiv_2506_18370.continuousOn_evalAt_rescaledLagrange_sphere_one`,
  `Papers.arxiv_2506_18370.norm_evalAt_rescaledLagrange_lt_one`,
  `Papers.arxiv_2506_18370.rescaledLagrange_eq_pgf_totalProgeny`,
  `Papers.arxiv_2506_18370.radius_rescaledLagrange_of_star`,
  `Papers.arxiv_2506_18370.evalAt_rescaledLagrange_radius_of_star`

## Source correspondence

- Section 6.1 (`main.tex:613-652`): `parametricGWTreeMeasure`,
  `parametricGWTreeMeasure_singleton_finite_eq_tprod`,
  `parametricGWTreeMeasure_singleton_infinite_eq_zero`,
  `parametricGWTreeMeasure_singleton_finite_eq_treeWeight` (Lemma 6.1).
- Section 6.2 (`main.tex:654-717`): `planeTreeSize`,
  `measurable_planeTreeSize`, `finiteTreesOfSize`,
  `parametricGWTreeMeasure_real_finiteTreesOfSize`,
  `parametricGWTreeMeasure_real_finiteTreesOfSize_eq_shiftedKhinchinLaw_of_star`,
  `equalInDistribution_totalProgeny_of_star`,
  `parametricGWTreeMeasure_real_finiteTreesOfSize_eq_shiftedKhinchinLaw_of_not_star`,
  `equalInDistribution_totalProgeny_of_not_star`, `rescaledSeries`, `rescaledLagrange`,
  `rescaledLagrange_eq_rescale`, `evalAt_rescaledLagrange`,
  `continuousOn_evalAt_rescaledLagrange_closedBall_one`,
  `differentiableOn_evalAt_rescaledLagrange_ball_one`,
  `analyticOnNhd_evalAt_rescaledLagrange_ball_one`,
  `continuousOn_evalAt_rescaledLagrange_sphere_one`, `norm_evalAt_rescaledLagrange_lt_one`,
  `rescaledLagrange_eq_pgf_totalProgeny`, `radius_rescaledLagrange_of_star`,
  `evalAt_rescaledLagrange_radius_of_star`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_18370

open Filter MeasureTheory PowerSeries ProbabilityTheory Set
open scoped ENNReal NNReal PowerSeries Topology

/-! ### Section 6.1: Parametric Galton–Watson Measure and Lemma 6.1 -/

section ParametricMeasure

/-- Parametric Galton–Watson measure on `ProbabilityTheory.PlaneTree` whose offspring distribution
at parameter `t` is the unshifted Khinchin law `khinchinLaw ψ t`. -/
noncomputable def parametricGWTreeMeasure (ψ : ℝ⟦X⟧) (t : ℝ) : Measure PlaneTree :=
  gwPlaneTreeMeasure (khinchinLaw ψ t)

/-- Definitional unfolding of `parametricGWTreeMeasure`. -/
theorem parametricGWTreeMeasure_def (ψ : ℝ⟦X⟧) (t : ℝ) :
    parametricGWTreeMeasure ψ t = gwPlaneTreeMeasure (khinchinLaw ψ t) := by
  rw [parametricGWTreeMeasure]

/-- `parametricGWTreeMeasure ψ t` is always a probability measure on `PlaneTree`. -/
instance instIsProbabilityMeasureParametricGWTreeMeasure (ψ : ℝ⟦X⟧) (t : ℝ) :
    IsProbabilityMeasure (parametricGWTreeMeasure ψ t) := by
  rw [parametricGWTreeMeasure_def]
  infer_instance

/-- Eq. (6.1) (`main.tex:621-623`): for `ψ ∈ K`, `t ∈ [0, R_ψ)`, and finite `a : PlaneTree`,
$\mathbf{P}(T_t = a) = \prod_{j=0}^\infty \mathbf{P}(Y_t = j)^{k_j(a)}$. -/
theorem parametricGWTreeMeasure_singleton_finite_eq_tprod {ψ : ℝ⟦X⟧} (_hψ : InKhinchinClass ψ)
    {t : ℝ} (_ht0 : 0 ≤ t) (_htR : ENNReal.ofReal t < ψ.radius)
    {a : PlaneTree} (ha : a.IsFinite) :
    (parametricGWTreeMeasure ψ t).real {a} =
      ∏' j : ℕ, ((khinchinLaw ψ t).real {j}) ^
        treeOutdegreeCount (finitePlaneTreeEquiv ⟨a, ha⟩).1 j := by
  rw [parametricGWTreeMeasure_def, gwPlaneTreeMeasure_real_singleton_eq_prod_offspring _ ha]
  refine tprod_congr fun j ↦ ?_
  rw [treeOutdegreeCount_apply]

/-- Zero singleton mass on `G_∞` (`main.tex:624`): for `ψ ∈ K` and `t ∈ (0, R_ψ)`, every infinite
plane tree has probability `0`. -/
theorem parametricGWTreeMeasure_singleton_infinite_eq_zero {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius)
    {a : PlaneTree} (ha : a.IsInfinite) :
    parametricGWTreeMeasure ψ t {a} = 0 := by
  rw [parametricGWTreeMeasure_def]
  exact gwPlaneTreeMeasure_singleton_infinite_eq_zero (khinchinLaw ψ t)
    (khinchinLaw_ne_dirac hψ ht0 htR) ha

/-- **Lemma 6.1 (`lemma: weight_prob`, `main.tex:628-652`)**: for `ψ ∈ K`, `t ∈ (0, R_ψ)`, and a
finite plane tree $a \in \mathcal{G}_n$ with $n$ nodes,
$\mathbf{P}(T_t = a) = \omega(a) t^{n - 1} / \psi(t)^n$. -/
theorem parametricGWTreeMeasure_singleton_finite_eq_treeWeight {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) {n : ℕ}
    {a : PlaneTree} (ha : a.IsFinite) (hcard : (finitePlaneTreeEquiv ⟨a, ha⟩).1.card = n) :
    (parametricGWTreeMeasure ψ t).real {a} =
      treeWeight ψ (finitePlaneTreeEquiv ⟨a, ha⟩).1 * t ^ (n - 1) / (ψ.evalAt t) ^ n := by
  let V := (finitePlaneTreeEquiv ⟨a, ha⟩).1
  have hV : IsRootedOrderedTree V := (finitePlaneTreeEquiv ⟨a, ha⟩).2
  rw [parametricGWTreeMeasure_def, gwPlaneTreeMeasure_real_singleton_of_isFinite _ ha,
    gwTreeWeight_eq_prod_range_card _ hV]
  have hprod :
      ∏ j ∈ Finset.range V.card,
          ((khinchinLaw ψ t).real {j}) ^ (V.filter fun u ↦ treeOffspringCount V u = j).card =
        ∏ j ∈ Finset.range V.card,
          (coeff j ψ * t ^ j / ψ.evalAt t) ^ treeOutdegreeCount V j := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [khinchinLaw_real_singleton hψ ht0.le htR j, treeOutdegreeCount_apply]
  rw [hprod]
  simp only [div_pow, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have hnum1 : ∏ j ∈ Finset.range V.card, coeff j ψ ^ treeOutdegreeCount V j = treeWeight ψ V :=
    (treeWeight_eq_prod_range ψ V).symm
  have hnum2 : ∏ j ∈ Finset.range V.card, (t ^ j) ^ treeOutdegreeCount V j = t ^ (V.card - 1) := by
    have hpow : ∏ j ∈ Finset.range V.card, (t ^ j) ^ treeOutdegreeCount V j =
        ∏ j ∈ Finset.range V.card, t ^ (j * treeOutdegreeCount V j) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul]
    rw [hpow, Finset.prod_pow_eq_pow_sum, sum_mul_treeOutdegreeCount hV]
  have hden : ∏ j ∈ Finset.range V.card, ψ.evalAt t ^ treeOutdegreeCount V j =
      ψ.evalAt t ^ V.card := by
    rw [Finset.prod_pow_eq_pow_sum, sum_treeOutdegreeCount V]
  rw [hnum1, hnum2, hden, hcard]

end ParametricMeasure

/-! ### Section 6.2: Total Progeny and Proposition 6.1 -/

section TotalProgeny

/-- Total progeny $|a| \in \mathbb{N} \cup \{\infty\}$ of a rooted plane tree `a : PlaneTree`. -/
noncomputable def planeTreeSize (a : PlaneTree) : ℕ∞ :=
  (ulamHarrisAliveSet a.toFun).encard

/-- Definitional unfolding of `planeTreeSize`. -/
theorem planeTreeSize_def (a : PlaneTree) :
    planeTreeSize a = (ulamHarrisAliveSet a.toFun).encard := by
  rw [planeTreeSize]

/-- On finite plane trees, `planeTreeSize a` equals the cardinality of the associated Ulam–Harris
vertex finset. -/
theorem planeTreeSize_finite_eq {a : PlaneTree} (ha : a.IsFinite) :
    planeTreeSize a = ((finitePlaneTreeEquiv ⟨a, ha⟩).1.card : ℕ∞) := by
  rw [planeTreeSize_def, ulamHarrisAliveSet_eq_finitePlaneTreeEquiv ⟨a, ha⟩,
    Set.encard_coe_eq_coe_finsetCard]

/-- On infinite plane trees, `planeTreeSize a = ⊤`. -/
theorem planeTreeSize_infinite_eq {a : PlaneTree} (ha : a.IsInfinite) :
    planeTreeSize a = ⊤ := by
  rw [planeTreeSize_def]
  rw [PlaneTree.isInfinite_iff] at ha
  exact ha.encard_eq

/-- Characterization of `planeTreeSize a = (n : ℕ∞)`. -/
theorem planeTreeSize_eq_coe_iff {a : PlaneTree} {n : ℕ} :
    planeTreeSize a = (n : ℕ∞) ↔ ∃ ha : a.IsFinite, (finitePlaneTreeEquiv ⟨a, ha⟩).1.card = n := by
  constructor
  · intro h
    have ha : a.IsFinite := by
      rw [PlaneTree.isFinite_iff]
      by_contra hinf
      have htop : planeTreeSize a = ⊤ := planeTreeSize_infinite_eq hinf
      rw [h] at htop
      exact ENat.natCast_ne_top n htop
    refine ⟨ha, ?_⟩
    rw [planeTreeSize_finite_eq ha] at h
    exact Nat.cast_injective h
  · rintro ⟨ha, hcard⟩
    rw [planeTreeSize_finite_eq ha, hcard]

/-- Set $\mathcal{G}_n \subseteq \mathbb{T}$ of rooted plane trees with exactly `n` vertices. -/
noncomputable def finiteTreesOfSize (n : ℕ) : Set PlaneTree :=
  planeTreeSize ⁻¹' {(n : ℕ∞)}

/-- Definitional unfolding of `finiteTreesOfSize`. -/
theorem finiteTreesOfSize_def (n : ℕ) :
    finiteTreesOfSize n = planeTreeSize ⁻¹' {(n : ℕ∞)} := by
  rw [finiteTreesOfSize]

/-- Membership characterization for `finiteTreesOfSize`. -/
theorem mem_finiteTreesOfSize_iff {a : PlaneTree} {n : ℕ} :
    a ∈ finiteTreesOfSize n ↔ ∃ ha : a.IsFinite, (finitePlaneTreeEquiv ⟨a, ha⟩).1.card = n := by
  rw [finiteTreesOfSize_def, Set.mem_preimage, Set.mem_singleton_iff]
  exact planeTreeSize_eq_coe_iff

/-- Every finite tree has at least one vertex, so `finiteTreesOfSize 0 = ∅`. -/
@[simp]
theorem finiteTreesOfSize_zero : finiteTreesOfSize 0 = ∅ := by
  ext a
  simp only [mem_finiteTreesOfSize_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨ha, hcard⟩
  have h1 := one_le_card_of_isRootedOrderedTree (finitePlaneTreeEquiv ⟨a, ha⟩).2
  omega

/-- Embedding of finsets in `finsetRootedOrderedTrees n` into `PlaneTree`. -/
noncomputable def planeTreeOfFinset (n : ℕ)
    (V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n}) : PlaneTree :=
  (finitePlaneTreeEquiv.symm ⟨V.1, (mem_finsetRootedOrderedTrees_iff.mp V.2).1⟩).1

/-- Definitional unfolding of `planeTreeOfFinset`. -/
theorem planeTreeOfFinset_def (n : ℕ)
    (V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n}) :
    planeTreeOfFinset n V =
      (finitePlaneTreeEquiv.symm ⟨V.1, (mem_finsetRootedOrderedTrees_iff.mp V.2).1⟩).1 := by
  rw [planeTreeOfFinset]

/-- Injectivity of `planeTreeOfFinset n`. -/
theorem planeTreeOfFinset_injective (n : ℕ) : Function.Injective (planeTreeOfFinset n) := by
  intro V₁ V₂ heq
  rw [planeTreeOfFinset_def, planeTreeOfFinset_def] at heq
  have hsub := finitePlaneTreeEquiv.symm.injective (Subtype.ext heq)
  have hval : V₁.1 = V₂.1 :=
    congrArg (fun x : {V : Finset (List ℕ) // IsRootedOrderedTree V} ↦ x.1) hsub
  exact Subtype.ext hval

/-- Every `planeTreeOfFinset n V` is finite and maps back to `V.1` under `finitePlaneTreeEquiv`. -/
theorem planeTreeOfFinset_spec (n : ℕ)
    (V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n}) :
    ∃ ha : (planeTreeOfFinset n V).IsFinite,
      (finitePlaneTreeEquiv ⟨planeTreeOfFinset n V, ha⟩).1 = V.1 ∧
        (finitePlaneTreeEquiv ⟨planeTreeOfFinset n V, ha⟩).1.card = n := by
  have ha : (planeTreeOfFinset n V).IsFinite := by
    rw [planeTreeOfFinset_def]
    exact (finitePlaneTreeEquiv.symm ⟨V.1, (mem_finsetRootedOrderedTrees_iff.mp V.2).1⟩).2
  refine ⟨ha, ?_, ?_⟩
  · have hsub : (⟨planeTreeOfFinset n V, ha⟩ : {t : PlaneTree // t.IsFinite}) =
        finitePlaneTreeEquiv.symm ⟨V.1, (mem_finsetRootedOrderedTrees_iff.mp V.2).1⟩ :=
      Subtype.ext (planeTreeOfFinset_def n V)
    rw [hsub, Equiv.apply_symm_apply]
  · have hsub : (⟨planeTreeOfFinset n V, ha⟩ : {t : PlaneTree // t.IsFinite}) =
        finitePlaneTreeEquiv.symm ⟨V.1, (mem_finsetRootedOrderedTrees_iff.mp V.2).1⟩ :=
      Subtype.ext (planeTreeOfFinset_def n V)
    rw [hsub, Equiv.apply_symm_apply]
    exact (mem_finsetRootedOrderedTrees_iff.mp V.2).2

/-- Exact image characterization of `finiteTreesOfSize n` as a `Fintype`-indexed singleton
union. -/
theorem finiteTreesOfSize_eq_iUnion (n : ℕ) :
    finiteTreesOfSize n =
      ⋃ V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n}, {planeTreeOfFinset n V} := by
  ext a
  simp only [mem_finiteTreesOfSize_iff, Set.mem_iUnion, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ha, hcard⟩
    let V0 := finitePlaneTreeEquiv ⟨a, ha⟩
    have hV0 : V0.1 ∈ finsetRootedOrderedTrees n :=
      mem_finsetRootedOrderedTrees_iff.mpr ⟨V0.2, hcard⟩
    refine ⟨⟨V0.1, hV0⟩, ?_⟩
    rw [planeTreeOfFinset_def]
    have hinv : finitePlaneTreeEquiv.symm ⟨V0.1, (mem_finsetRootedOrderedTrees_iff.mp hV0).1⟩ =
        ⟨a, ha⟩ := by
      exact finitePlaneTreeEquiv.symm_apply_apply ⟨a, ha⟩
    exact congrArg Subtype.val hinv |>.symm
  · rintro ⟨V, rfl⟩
    obtain ⟨ha, _, hcard⟩ := planeTreeOfFinset_spec n V
    exact ⟨ha, hcard⟩

/-- Countability of `finiteTreesOfSize n`. -/
theorem countable_finiteTreesOfSize (n : ℕ) : (finiteTreesOfSize n).Countable := by
  refine countable_finitePlaneTreeSet.mono fun a ha ↦ ?_
  obtain ⟨hfin, _⟩ := mem_finiteTreesOfSize_iff.mp ha
  rw [mem_finitePlaneTreeSet]
  exact hfin

/-- Borel measurability of `finiteTreesOfSize n`. -/
theorem measurableSet_finiteTreesOfSize (n : ℕ) : MeasurableSet (finiteTreesOfSize n) :=
  (countable_finiteTreesOfSize n).measurableSet

/-- Borel measurability of `planeTreeSize : PlaneTree → ℕ∞`. -/
theorem measurable_planeTreeSize : Measurable planeTreeSize := by
  rw [ENat.measurable_iff]
  intro n
  exact measurableSet_finiteTreesOfSize n

/-- Partition of `finitePlaneTreeSet` into `{finiteTreesOfSize (k + 1)}_{k : ℕ}`. -/
theorem finitePlaneTreeSet_eq_iUnion_succ :
    finitePlaneTreeSet = ⋃ k : ℕ, finiteTreesOfSize (k + 1) := by
  ext a
  simp only [mem_finitePlaneTreeSet_iff, Set.mem_iUnion, mem_finiteTreesOfSize_iff]
  constructor
  · intro ha
    have h1 := one_le_card_of_isRootedOrderedTree (finitePlaneTreeEquiv ⟨a, ha⟩).2
    refine ⟨(finitePlaneTreeEquiv ⟨a, ha⟩).1.card - 1, ha, ?_⟩
    omega
  · rintro ⟨_, ha, _⟩
    exact ha

/-- Pairwise disjointness of `finiteTreesOfSize` for distinct sizes. -/
theorem pairwise_disjoint_finiteTreesOfSize :
    Pairwise (fun m n ↦ Disjoint (finiteTreesOfSize m) (finiteTreesOfSize n)) := by
  intro m n hne
  rw [Set.disjoint_left]
  intro a hm hn
  rw [finiteTreesOfSize_def, Set.mem_preimage, Set.mem_singleton_iff] at hm hn
  exact hne (Nat.cast_injective (hm.symm.trans hn))

/-- **Proposition 6.1 (part 1, `propo: total_progeny`, `main.tex:661`)**:
for `ψ ∈ K`, `t ∈ (0, R_ψ)`, and `n ≥ 1`,
$\mathbf{P}(|T_t| = n) = \mathbf{P}(T_t \in \mathcal{G}_n) = A_n t^{n-1} / \psi(t)^n$. -/
theorem parametricGWTreeMeasure_real_finiteTreesOfSize {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) {n : ℕ} (hn : 1 ≤ n) :
    (parametricGWTreeMeasure ψ t).real (finiteTreesOfSize n) =
      coeff n (lagrangeSolution ψ) * t ^ (n - 1) / (ψ.evalAt t) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hmeas : (parametricGWTreeMeasure ψ t) (finiteTreesOfSize (k + 1)) =
      ∑ V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees (k + 1)},
        (parametricGWTreeMeasure ψ t) {planeTreeOfFinset (k + 1) V} := by
    rw [finiteTreesOfSize_eq_iUnion, measure_iUnion, tsum_fintype]
    · intro V₁ V₂ hne
      exact Set.disjoint_singleton.mpr fun h ↦ hne (planeTreeOfFinset_injective (k + 1) h)
    · intro V
      exact measurableSet_singleton _
  have hreal : (parametricGWTreeMeasure ψ t).real (finiteTreesOfSize (k + 1)) =
      ∑ V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees (k + 1)},
        (parametricGWTreeMeasure ψ t).real {planeTreeOfFinset (k + 1) V} := by
    simp_rw [Measure.real, hmeas, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  rw [hreal]
  have hterm :
      (∑ V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees (k + 1)},
          (parametricGWTreeMeasure ψ t).real {planeTreeOfFinset (k + 1) V}) =
        ∑ V ∈ finsetRootedOrderedTrees (k + 1),
          treeWeight ψ V * t ^ k / (ψ.evalAt t) ^ (k + 1) := by
    have hcongr :
        (∑ V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees (k + 1)},
            (parametricGWTreeMeasure ψ t).real {planeTreeOfFinset (k + 1) V}) =
          ∑ V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees (k + 1)},
            treeWeight ψ V.1 * t ^ k / (ψ.evalAt t) ^ (k + 1) := by
      refine Finset.sum_congr rfl fun V _ ↦ ?_
      obtain ⟨ha, hval, hcard⟩ := planeTreeOfFinset_spec (k + 1) V
      have h1 := parametricGWTreeMeasure_singleton_finite_eq_treeWeight hψ ht0 htR ha hcard
      rw [hval, Nat.add_sub_cancel] at h1
      exact h1
    rw [hcongr, ← Finset.sum_coe_sort (finsetRootedOrderedTrees (k + 1))]
  rw [hterm, Nat.succ_sub_one, Nat.succ_eq_add_one]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← coeff_lagrangeSolution_eq_sum_treeWeight hψ.isUnit_constantCoeff (k + 1)]

/-- Boundary value at $t = 0$ for `finiteTreesOfSize n`: `1` if `n = 1` and `0` otherwise. -/
theorem parametricGWTreeMeasure_real_finiteTreesOfSize_zero (ψ : ℝ⟦X⟧) (n : ℕ) :
    (parametricGWTreeMeasure ψ 0).real (finiteTreesOfSize n) = if n = 1 then 1 else 0 := by
  have hsingle_alive : ulamHarrisAliveSet PlaneTree.single.toFun = ({[]} : Set (List ℕ)) := by
    ext u
    rw [mem_ulamHarrisAliveSet_iff, Set.mem_singleton_iff]
    constructor
    · intro hu
      cases u with
      | nil => rfl
      | cons x r =>
        have hpx : (([] : List ℕ) ++ [x]) ∈ ulamHarrisAliveSet PlaneTree.single.toFun :=
          mem_ulamHarrisAliveSet_of_prefix ⟨r, rfl⟩ hu
        have hlt := (mem_ulamHarrisAliveSet_snoc_iff.mp hpx).2
        simp [PlaneTree.single_toFun] at hlt
    · rintro rfl
      simp
  have hP0_single : parametricGWTreeMeasure ψ 0 {PlaneTree.single} = 1 := by
    rw [parametricGWTreeMeasure_def, khinchinLaw_zero,
      gwPlaneTreeMeasure_singleton_of_isRootedOrderedTree _ isRootedOrderedTree_singleton_nil
        (by simpa using hsingle_alive)]
    simp only [Finset.prod_singleton, treeOffspringCount_singleton_nil,
      Measure.dirac_apply_of_mem (Set.mem_singleton _)]
  have hP0 : parametricGWTreeMeasure ψ 0 = Measure.dirac PlaneTree.single := by
    refine Measure.ext fun s hs ↦ ?_
    by_cases hmem : PlaneTree.single ∈ s
    · rw [Measure.dirac_apply_of_mem hmem]
      exact le_antisymm ((measure_mono (Set.subset_univ s)).trans_eq measure_univ)
        (hP0_single ▸ measure_mono (Set.singleton_subset_iff.mpr hmem))
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hmem]
      have hle : parametricGWTreeMeasure ψ 0 s ≤
          parametricGWTreeMeasure ψ 0 ({PlaneTree.single}ᶜ) :=
        measure_mono (Set.subset_compl_singleton_iff.mpr hmem)
      rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _), measure_univ,
        hP0_single, tsub_self] at hle
      exact le_antisymm hle zero_le
  have hsingle : planeTreeSize PlaneTree.single = (1 : ℕ∞) := by
    rw [planeTreeSize_def, hsingle_alive, Set.encard_singleton]
  classical
  rw [hP0, Measure.real, Measure.dirac_apply' _ (measurableSet_finiteTreesOfSize n),
    Set.indicator_apply]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, finiteTreesOfSize_def, hsingle, Pi.one_apply]
  by_cases hn : n = 1
  · subst hn; simp
  · have hne : (1 : ℕ∞) ≠ (n : ℕ∞) := fun h ↦ hn (Nat.cast_injective h).symm
    simp [hn, hne]

private lemma parametricGWTreeMeasure_real_finitePlaneTreeSet_eq_one_of_tiltedMean_le_one
    {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ} (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius)
    (hm : ψ.tiltedMean t ≤ 1) :
    (parametricGWTreeMeasure ψ t).real finitePlaneTreeSet = 1 := by
  rw [parametricGWTreeMeasure_def, gwPlaneTreeMeasure_real_finitePlaneTreeSet]
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [khinchinLaw_zero]
    have hsub : IsSubcriticalOffspring (Measure.dirac (0 : ℕ)) :=
      { toHasFiniteOffspringMean := inferInstance
        offspringMean_lt_one := by simp [offspringMean_dirac] }
    exact gwExtinctionProb_eq_one_of_subcritical _
  · rcases lt_or_eq_of_le hm with hlt | heq
    · have hsub : IsSubcriticalOffspring (khinchinLaw ψ t) :=
        { toHasFiniteOffspringMean := hasFiniteOffspringMean_khinchinLaw hψ ht0 htR
          offspringMean_lt_one := by rwa [offspringMean_khinchinLaw hψ ht0 htR] }
      exact gwExtinctionProb_eq_one_of_subcritical _
    · have hcrit : IsCriticalOffspring (khinchinLaw ψ t) :=
        { toHasFiniteOffspringMean := hasFiniteOffspringMean_khinchinLaw hψ ht0 htR
          offspringMean_eq_one := by rwa [offspringMean_khinchinLaw hψ ht0 htR] }
      have h1 : (khinchinLaw ψ t).real {1} < 1 := by
        have hlt := khinchinLaw_singleton_lt_one hψ ht_pos htR 1
        rw [Measure.real, ← ENNReal.toReal_one]
        exact (ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt)
      exact gwExtinctionProb_eq_one_of_critical _ h1

private lemma planeTreeSize_ne_zero (a : PlaneTree) : planeTreeSize a ≠ 0 := by
  rw [planeTreeSize_def, ne_eq, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro h
  exact h [] (by simp [mem_ulamHarrisAliveSet_iff])

private lemma preimage_toNat_planeTreeSize_zero :
    (fun a : PlaneTree ↦ (planeTreeSize a).toNat) ⁻¹' {0} = infinitePlaneTreeSet := by
  ext a
  simp only [Set.mem_preimage, Set.mem_singleton_iff, ENat.toNat_eq_zero,
    planeTreeSize_ne_zero a, false_or, mem_infinitePlaneTreeSet, PlaneTree.isInfinite_iff]
  constructor
  · intro htop
    rw [Set.Infinite]
    intro hfin
    rw [← PlaneTree.isFinite_iff] at hfin
    rw [planeTreeSize_finite_eq hfin] at htop
    exact ENat.natCast_ne_top _ htop
  · intro hinf
    exact planeTreeSize_infinite_eq hinf

private lemma preimage_toNat_planeTreeSize_succ (k : ℕ) :
    (fun a : PlaneTree ↦ (planeTreeSize a).toNat) ⁻¹' {k + 1} = finiteTreesOfSize (k + 1) := by
  ext a
  simp only [Set.mem_preimage, Set.mem_singleton_iff, finiteTreesOfSize_def]
  exact ENat.toNat_eq_iff (Nat.succ_ne_zero k)

private lemma map_toNat_planeTreeSize_eq {μ : Measure PlaneTree} [IsProbabilityMeasure μ]
    {ν : Measure ℕ} [IsProbabilityMeasure ν] (hfin : μ.real finitePlaneTreeSet = 1)
    (hν0 : ν {0} = 0)
    (hsucc : ∀ n : ℕ, 1 ≤ n → μ.real (finiteTreesOfSize n) = ν.real {n}) :
    μ.map (fun a ↦ (planeTreeSize a).toNat) = ν := by
  have hm : Measurable (fun a : PlaneTree ↦ (planeTreeSize a).toNat) :=
    (measurable_of_countable ENat.toNat).comp measurable_planeTreeSize
  have hfin1 : μ finitePlaneTreeSet = 1 := by
    have hne : μ finitePlaneTreeSet ≠ ⊤ := measure_ne_top _ _
    rw [Measure.real] at hfin
    rw [← ENNReal.ofReal_toReal hne, hfin, ENNReal.ofReal_one]
  have hinf0 : μ infinitePlaneTreeSet = 0 := by
    rw [infinitePlaneTreeSet_eq_compl,
      prob_compl_eq_one_sub measurableSet_finitePlaneTreeSet, hfin1, tsub_self]
  have hsing : ∀ n : ℕ, (μ.map (fun a ↦ (planeTreeSize a).toNat)) {n} = ν {n} := fun n ↦ by
    cases n with
    | zero =>
      rw [Measure.map_apply hm (measurableSet_singleton 0), preimage_toNat_planeTreeSize_zero,
        hinf0, hν0]
    | succ k =>
      have hreal := hsucc (k + 1) (Nat.succ_pos k)
      have hmap_real :
          (μ.map (fun a ↦ (planeTreeSize a).toNat)).real {k + 1} = ν.real {k + 1} := by
        rw [Measure.real, Measure.map_apply hm (measurableSet_singleton (k + 1)),
          preimage_toNat_planeTreeSize_succ k]
        exact hreal
      have hne1 : (μ.map (fun a ↦ (planeTreeSize a).toNat)) {k + 1} ≠ ⊤ := measure_ne_top _ _
      have hne2 : ν {k + 1} ≠ ⊤ := measure_ne_top _ _
      rw [Measure.real, Measure.real] at hmap_real
      rw [← ENNReal.ofReal_toReal hne1, ← ENNReal.ofReal_toReal hne2, hmap_real]
  refine Measure.ext fun s _ ↦ ?_
  have hdisj : s.PairwiseDisjoint (fun x : ℕ ↦ ({x} : Set ℕ)) :=
    fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h
  rw [← Set.biUnion_of_singleton s,
    measure_biUnion s.to_countable hdisj (fun _ _ ↦ measurableSet_singleton _),
    measure_biUnion s.to_countable hdisj (fun _ _ ↦ measurableSet_singleton _)]
  exact tsum_congr fun n ↦ hsing n.1

/-- **Proposition 6.1 (part 2, $\mathcal{K}^\star$ regime, `main.tex:663`)**:
for $\psi \in \mathcal{K}^\star$ and $t \in [0, \tau]$ (including the boundary $t = \tau$ where
$t/\psi(t) = \rho = R_g$),
$\mathbf{P}(|T_t| = n) = \mathbf{P}(Z_{t/\psi(t)} = n)$ for all $n \in \mathbb{N}$. -/
theorem parametricGWTreeMeasure_real_finiteTreesOfSize_eq_shiftedKhinchinLaw_of_star
    {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) {t : ℝ} (ht : t ∈ Set.Icc 0 (apex ψ)) (n : ℕ) :
    (parametricGWTreeMeasure ψ t).real (finiteTreesOfSize n) =
      (shiftedKhinchinLaw (lagrangeSolution ψ) (t / ψ.evalAt t)).real {n} := by
  have hk := hψ.inKhinchinClass
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [zero_div, shiftedKhinchinLaw_zero, shiftOrder_lagrangeSolution hk,
      parametricGWTreeMeasure_real_finiteTreesOfSize_zero, Measure.real,
      Measure.dirac_apply' _ (measurableSet_singleton n)]
    by_cases hn : n = 1
    · subst hn; simp
    · simp [hn, Ne.symm hn]
  · have htR : ENNReal.ofReal t < ψ.radius :=
      (ENNReal.ofReal_le_ofReal ht.2).trans_lt (ofReal_apex_lt_radius hψ)
    have hψt : 0 < ψ.evalAt t := hk.evalAt_pos ht0.le htR
    set r : ℝ := t / ψ.evalAt t
    have hr0 : 0 < r := div_pos ht0 hψt
    have hr_le : r ≤ rho ψ := by
      rw [rho_def]
      exact (strictMonoOn_div_evalAt_of_star hψ).monotoneOn ht ⟨(apex_pos hψ).le, le_rfl⟩ ht.2
    have hg_nn := hasNonnegCoeffs_lagrangeSolution hk
    have hr_sum : Summable fun k : ℕ ↦ coeff k (lagrangeSolution ψ) * r ^ k :=
      Summable.of_nonneg_of_le
        (fun k ↦ mul_nonneg (hg_nn.coeff_nonneg k) (pow_nonneg hr0.le k))
        (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr_le k)
          (hg_nn.coeff_nonneg k))
        (summable_coeff_lagrangeSolution_mul_rho_pow hψ)
    have hshift := inKhinchinShiftedClass_lagrangeSolution hk
    rw [shiftedKhinchinLaw_real_singleton_of_summable hshift hr0 hr_sum n,
      evalAt_lagrangeSolution_div_evalAt_of_star hψ ht]
    cases n with
    | zero =>
      simp [finiteTreesOfSize_zero, coeff_zero_lagrangeSolution]
    | succ k =>
      rw [parametricGWTreeMeasure_real_finiteTreesOfSize hk ht0 htR (Nat.succ_pos k)]
      simp only [Nat.succ_sub_one, r]
      rw [div_pow, pow_succ]
      field_simp [ht0.ne', hψt.ne']
      ring

/-- **Proposition 6.1 (part 2, $\mathcal{K} \setminus \mathcal{K}^\star$ regime,
`main.tex:663`)**: for $\psi \in \mathcal{K} \setminus \mathcal{K}^\star$ and $t \in [0, R_\psi)$,
$\mathbf{P}(|T_t| = n) = \mathbf{P}(Z_{t/\psi(t)} = n)$ for all $n \in \mathbb{N}$. -/
theorem parametricGWTreeMeasure_real_finiteTreesOfSize_eq_shiftedKhinchinLaw_of_not_star
    {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) (hnot : ¬ InKhinchinStarClass ψ)
    {t : ℝ} (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) (n : ℕ) :
    (parametricGWTreeMeasure ψ t).real (finiteTreesOfSize n) =
      (shiftedKhinchinLaw (lagrangeSolution ψ) (t / ψ.evalAt t)).real {n} := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [zero_div, shiftedKhinchinLaw_zero, shiftOrder_lagrangeSolution hψ,
      parametricGWTreeMeasure_real_finiteTreesOfSize_zero, Measure.real,
      Measure.dirac_apply' _ (measurableSet_singleton n)]
    by_cases hn : n = 1
    · subst hn; simp
    · simp [hn, Ne.symm hn]
  · obtain ⟨hr_rad, hgeval⟩ := evalAt_lagrangeSolution_div_evalAt_of_not_star hψ hnot ht_pos.le htR
    have hψt : 0 < ψ.evalAt t := hψ.evalAt_pos ht_pos.le htR
    have hr0 : 0 < t / ψ.evalAt t := div_pos ht_pos hψt
    have hshift := inKhinchinShiftedClass_lagrangeSolution hψ
    rw [shiftedKhinchinLaw_real_singleton hshift hr0 hr_rad n, hgeval]
    cases n with
    | zero =>
      simp [finiteTreesOfSize_zero, coeff_zero_lagrangeSolution]
    | succ k =>
      rw [parametricGWTreeMeasure_real_finiteTreesOfSize hψ ht_pos htR (Nat.succ_pos k)]
      simp only [Nat.succ_sub_one, div_pow]
      rw [pow_succ]
      field_simp [ht_pos.ne', hψt.ne']
      ring

/-- Distributional equality of total progeny law in the $\mathcal{K}^\star$ regime
($t \in [0, \tau]$): pushing `parametricGWTreeMeasure ψ t` forward along
`fun a ↦ (planeTreeSize a).toNat` yields
`shiftedKhinchinLaw (lagrangeSolution ψ) (t / ψ.evalAt t)`. -/
theorem parametricGWTreeMeasure_map_planeTreeSize_eq_shiftedKhinchinLaw_of_star
    {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) {t : ℝ} (ht : t ∈ Set.Icc 0 (apex ψ)) :
    (parametricGWTreeMeasure ψ t).map (fun a ↦ (planeTreeSize a).toNat) =
      shiftedKhinchinLaw (lagrangeSolution ψ) (t / ψ.evalAt t) := by
  have hk := hψ.inKhinchinClass
  have htR : ENNReal.ofReal t < ψ.radius :=
    (ENNReal.ofReal_le_ofReal ht.2).trans_lt (ofReal_apex_lt_radius hψ)
  have hm_le : ψ.tiltedMean t ≤ 1 := by
    rw [← tiltedMean_apex hψ]
    exact hk.strictMonoOn_tiltedMean.monotoneOn ⟨ht.1, htR⟩
      ⟨(apex_pos hψ).le, ofReal_apex_lt_radius hψ⟩ ht.2
  have hfin := parametricGWTreeMeasure_real_finitePlaneTreeSet_eq_one_of_tiltedMean_le_one
    hk ht.1 htR hm_le
  have h0 : shiftedKhinchinLaw (lagrangeSolution ψ) (t / ψ.evalAt t) {0} = 0 := by
    have hreal0 := (parametricGWTreeMeasure_real_finiteTreesOfSize_eq_shiftedKhinchinLaw_of_star
      hψ ht 0).symm
    rw [finiteTreesOfSize_zero, measureReal_empty, Measure.real] at hreal0
    have hne : shiftedKhinchinLaw (lagrangeSolution ψ) (t / ψ.evalAt t) {0} ≠ ⊤ :=
      measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne, hreal0, ENNReal.ofReal_zero]
  exact map_toNat_planeTreeSize_eq hfin h0 fun n _ ↦
    parametricGWTreeMeasure_real_finiteTreesOfSize_eq_shiftedKhinchinLaw_of_star hψ ht n

/-- **Proposition 6.1 (`EqualInDistribution` form for $\mathcal{K}^\star$, `main.tex:663`)**:
$Z_{t/\psi(t)} \overset{d}{=} |T_t|$ for $\psi \in \mathcal{K}^\star$ and $t \in [0, \tau]$. -/
theorem equalInDistribution_totalProgeny_of_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (apex ψ)) :
    EqualInDistribution (parametricGWTreeMeasure ψ t)
      (shiftedKhinchinLaw (lagrangeSolution ψ) (t / ψ.evalAt t))
      (fun a : PlaneTree ↦ ((planeTreeSize a).toNat : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := by
  have hm : Measurable (fun a : PlaneTree ↦ (planeTreeSize a).toNat) :=
    (measurable_of_countable ENat.toNat).comp measurable_planeTreeSize
  exact equalInDistribution_natCast_of_map_eq hm measurable_id
    (by
      change _ = Measure.map id (shiftedKhinchinLaw (lagrangeSolution ψ) (t / ψ.evalAt t))
      rw [Measure.map_id]
      exact parametricGWTreeMeasure_map_planeTreeSize_eq_shiftedKhinchinLaw_of_star hψ ht)

/-- Distributional equality of total progeny law in the $\mathcal{K} \setminus \mathcal{K}^\star$
regime ($t \in [0, R_\psi)$). -/
theorem parametricGWTreeMeasure_map_planeTreeSize_eq_shiftedKhinchinLaw_of_not_star
    {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) (hnot : ¬ InKhinchinStarClass ψ)
    {t : ℝ} (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) :
    (parametricGWTreeMeasure ψ t).map (fun a ↦ (planeTreeSize a).toNat) =
      shiftedKhinchinLaw (lagrangeSolution ψ) (t / ψ.evalAt t) := by
  have hm_le : ψ.tiltedMean t ≤ 1 :=
    (tiltedMean_lt_one_of_not_inKhinchinStarClass hψ hnot ht0 htR).le
  have hfin := parametricGWTreeMeasure_real_finitePlaneTreeSet_eq_one_of_tiltedMean_le_one
    hψ ht0 htR hm_le
  have h0 : shiftedKhinchinLaw (lagrangeSolution ψ) (t / ψ.evalAt t) {0} = 0 := by
    have hreal0 :=
      (parametricGWTreeMeasure_real_finiteTreesOfSize_eq_shiftedKhinchinLaw_of_not_star
        hψ hnot ht0 htR 0).symm
    rw [finiteTreesOfSize_zero, measureReal_empty, Measure.real] at hreal0
    have hne : shiftedKhinchinLaw (lagrangeSolution ψ) (t / ψ.evalAt t) {0} ≠ ⊤ :=
      measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne, hreal0, ENNReal.ofReal_zero]
  exact map_toNat_planeTreeSize_eq hfin h0 fun n _ ↦
    parametricGWTreeMeasure_real_finiteTreesOfSize_eq_shiftedKhinchinLaw_of_not_star
      hψ hnot ht0 htR n

/-- **Proposition 6.1 (`EqualInDistribution` form for $\mathcal{K} \setminus \mathcal{K}^\star$,
`main.tex:663`)**: $Z_{t/\psi(t)} \overset{d}{=} |T_t|$ for $t \in [0, R_\psi)$. -/
theorem equalInDistribution_totalProgeny_of_not_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    (hnot : ¬ InKhinchinStarClass ψ) {t : ℝ} (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) :
    EqualInDistribution (parametricGWTreeMeasure ψ t)
      (shiftedKhinchinLaw (lagrangeSolution ψ) (t / ψ.evalAt t))
      (fun a : PlaneTree ↦ ((planeTreeSize a).toNat : ℝ)) (fun n : ℕ ↦ (n : ℝ)) := by
  have hm : Measurable (fun a : PlaneTree ↦ (planeTreeSize a).toNat) :=
    (measurable_of_countable ENat.toNat).comp measurable_planeTreeSize
  exact equalInDistribution_natCast_of_map_eq hm measurable_id
    (by
      change _ = Measure.map id (shiftedKhinchinLaw (lagrangeSolution ψ) (t / ψ.evalAt t))
      rw [Measure.map_id]
      exact parametricGWTreeMeasure_map_planeTreeSize_eq_shiftedKhinchinLaw_of_not_star
        hψ hnot ht0 htR)

end TotalProgeny

/-! ### Section 6.2 (continued): Rescaled Generating Series $\psi_t$, $g_t$, and Proposition 6.2 -/

section RescaledGeneratingSeries

/-- Rescaled offspring PGF power series $\psi_t(z) = \psi(t z) / \psi(t)$ (`main.tex:679`). -/
noncomputable def rescaledSeries (ψ : ℝ⟦X⟧) (t : ℝ) : ℝ⟦X⟧ :=
  (1 / ψ.evalAt t) • ψ.rescale t

/-- Definitional unfolding of `rescaledSeries`. -/
theorem rescaledSeries_def (ψ : ℝ⟦X⟧) (t : ℝ) :
    rescaledSeries ψ t = (1 / ψ.evalAt t) • ψ.rescale t := by
  rw [rescaledSeries]

/-- Coefficient formula for `rescaledSeries`: $[X^n]\psi_t = b_n t^n / \psi(t)$. -/
@[simp, grind =]
theorem coeff_rescaledSeries (ψ : ℝ⟦X⟧) (t : ℝ) (n : ℕ) :
    coeff n (rescaledSeries ψ t) = coeff n ψ * t ^ n / ψ.evalAt t := by
  rw [rescaledSeries_def, coeff_smul, coeff_rescale, smul_eq_mul]
  ring

/-- At $t = 0$, $\psi_0 \equiv 1$ whenever `constantCoeff ψ` is invertible (`main.tex:679`). -/
theorem rescaledSeries_zero_eq_one {ψ : ℝ⟦X⟧} (hψ₀ : IsUnit (constantCoeff ψ)) :
    rescaledSeries ψ 0 = 1 := by
  ext n
  rw [coeff_rescaledSeries, evalAt_at_zero, Algebra.algebraMap_self, RingHom.id_apply, coeff_one]
  cases n with
  | zero =>
    rw [pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply]
    exact div_self hψ₀.ne_zero
  | succ k => simp

/-- Invertibility of the constant coefficient of `rescaledSeries ψ t` for `ψ ∈ K` and
$t \in [0, R_\psi)$. -/
theorem isUnit_constantCoeff_rescaledSeries {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) :
    IsUnit (constantCoeff (rescaledSeries ψ t)) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescaledSeries, pow_zero, mul_one]
  exact (div_pos hψ.coeff_zero_pos (hψ.evalAt_pos ht0 htR)).ne'.isUnit

/-- Membership of `rescaledSeries ψ t` in $\mathcal{K}$ for $\psi \in \mathcal{K}$ and
$t \in (0, R_\psi)$ (with radius of convergence strictly exceeding `1`). -/
theorem inKhinchinClass_rescaledSeries {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    InKhinchinClass (rescaledSeries ψ t) ∧ 1 < (rescaledSeries ψ t).radius := by
  have hψt : 0 < ψ.evalAt t := hψ.evalAt_pos ht0.le htR
  have hnn : HasNonnegCoeffs (rescaledSeries ψ t) := by
    rw [hasNonnegCoeffs_iff]
    intro n
    rw [coeff_rescaledSeries]
    exact div_nonneg (mul_nonneg (hψ.hasNonnegCoeffs.coeff_nonneg n) (pow_nonneg ht0.le n)) hψt.le
  obtain ⟨R₀, htR₀, hR₀_rad, hdisc⟩ := hψ.exists_onOpenDisc_gt htR
  have h1_lt : 1 < R₀ / t := (one_lt_div ht0).mpr htR₀
  have hdisc_resc : (rescaledSeries ψ t).OnOpenDisc (R₀ / t) := by
    have heq : ‖t‖ * (R₀ / t) = R₀ := by
      rw [Real.norm_of_nonneg ht0.le]
      field_simp [ht0.ne']
    have hresc := (heq ▸ hdisc).rescale (a := t)
    rw [rescaledSeries_def]
    exact hresc.smul (1 / ψ.evalAt t)
  set r₁ : ℝ := (1 + R₀ / t) / 2
  have hr₁_gt : 1 < r₁ := by dsimp only [r₁]; linarith
  have hr₁_lt : r₁ < R₀ / t := by dsimp only [r₁]; linarith
  have hr₁_pos : 0 < r₁ := zero_lt_one.trans hr₁_gt
  have hres : (rescaledSeries ψ t).IsRestricted r₁ :=
    hdisc_resc.isRestricted (by rwa [abs_of_pos hr₁_pos])
  have hrad_gt : 1 < (rescaledSeries ψ t).radius := by
    have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal r₁ := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mpr hr₁_gt
    exact h1.trans_le ((Real.eNorm_eq_ofReal hr₁_pos.le) ▸ le_radius_of_isRestricted hres)
  obtain ⟨n, hn1, hnpos⟩ := hψ.exists_pos_coeff_pos
  have h0 : 0 < coeff 0 (rescaledSeries ψ t) := by
    rw [coeff_rescaledSeries, pow_zero, mul_one]
    exact div_pos hψ.coeff_zero_pos hψt
  have hhigher : ∃ n : ℕ, 1 ≤ n ∧ 0 < coeff n (rescaledSeries ψ t) := by
    refine ⟨n, hn1, ?_⟩
    rw [coeff_rescaledSeries]
    exact div_pos (mul_pos hnpos (pow_pos ht0 n)) hψt
  rw [inKhinchinClass_def]
  exact ⟨⟨hnn, zero_lt_one.trans hrad_gt, h0, hhigher⟩, hrad_gt⟩

/-- Complex evaluation identity $\psi_t(z) = \psi(t z) / \psi(t)$ for $\psi \in \mathcal{K}$,
$t \in [0, R_\psi)$, and `ENNReal.ofReal (t * ‖z‖) < ψ.radius` (in particular for all
$z \in \overline{\mathbb{D}}$). -/
theorem evalAt_rescaledSeries {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) {z : ℂ}
    (hz : ENNReal.ofReal (t * ‖z‖) < ψ.radius) :
    (rescaledSeries ψ t).evalAt z = ψ.evalAt ((t : ℂ) * z) / ((ψ.evalAt t : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [rescaledSeries_zero_eq_one hψ.isUnit_constantCoeff, evalAt_one, Complex.ofReal_zero,
      zero_mul, evalAt_at_zero, evalAt_at_zero, Complex.coe_algebraMap,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact (div_self (Complex.ofReal_ne_zero.mpr hψ.isUnit_constantCoeff.ne_zero)).symm
  · obtain ⟨R₀, hmax, _, hdisc⟩ :=
      hψ.exists_onOpenDisc_gt (by rw [ENNReal.ofReal_max]; exact max_lt htR hz)
    have hnorm : ‖z‖ < R₀ / t := by
      have htz : t * ‖z‖ < R₀ := (le_max_right t (t * ‖z‖)).trans_lt hmax
      exact (lt_div_iff₀' ht_pos).mpr htz
    have heq : ‖t‖ * (R₀ / t) = R₀ := by
      rw [Real.norm_of_nonneg ht_pos.le]
      field_simp [ht_pos.ne']
    have hresc := (heq ▸ hdisc).rescale (a := t)
    rw [rescaledSeries_def, hresc.evalAt_smul (1 / ψ.evalAt t) hnorm,
      evalAt_rescale, Complex.real_smul, Complex.real_smul]
    simp only [Complex.ofReal_div, Complex.ofReal_one, one_div_mul_eq_div]

/-- Real evaluation identity $\psi_t(x) = \psi(t x) / \psi(t)$ for $x \in [-1, 1]$. -/
theorem evalAt_rescaledSeries_real {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t x : ℝ}
    (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) (hx : |x| ≤ 1) :
    (rescaledSeries ψ t).evalAt x = ψ.evalAt (t * x) / ψ.evalAt t := by
  have hle : t * ‖(x : ℂ)‖ ≤ t := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right ht0 hx
  have hc := evalAt_rescaledSeries hψ ht0 htR ((ENNReal.ofReal_le_ofReal hle).trans_lt htR)
  rw [evalAt_complex_ofReal, ← Complex.ofReal_mul, evalAt_complex_ofReal,
    ← Complex.ofReal_div] at hc
  exact Complex.ofReal_injective hc

/-- For $t \in [0, R_\psi)$ and $z \in [-1, 1]$, `rescaledSeries ψ t` evaluates to the PGF of
`khinchinLaw ψ t` (`main.tex:679`). -/
theorem rescaledSeries_eq_pgf {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t z : ℝ}
    (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) (hz : |z| ≤ 1) :
    TauCeti.Probability.pgf id (khinchinLaw ψ t) z = (rescaledSeries ψ t).evalAt z := by
  rw [pgf_khinchinLaw_of_abs_le_one hψ ht0 htR hz, evalAt_rescaledSeries_real hψ ht0 htR hz]

/-- Lagrange inversion solution $g_t$ associated to the rescaled offspring PGF $\psi_t$
(`main.tex:682-685`). -/
noncomputable def rescaledLagrange (ψ : ℝ⟦X⟧) (t : ℝ) : ℝ⟦X⟧ :=
  lagrangeSolution (rescaledSeries ψ t)

/-- Definitional unfolding of `rescaledLagrange`. -/
theorem rescaledLagrange_def (ψ : ℝ⟦X⟧) (t : ℝ) :
    rescaledLagrange ψ t = lagrangeSolution (rescaledSeries ψ t) := by
  rw [rescaledLagrange]

/-- At $t = 0$, $g_0(z) = z$ whenever `constantCoeff ψ` is invertible (`main.tex:687`). -/
theorem rescaledLagrange_zero_eq_X {ψ : ℝ⟦X⟧} (hψ₀ : IsUnit (constantCoeff ψ)) :
    rescaledLagrange ψ 0 = X := by
  rw [rescaledLagrange_def, rescaledSeries_zero_eq_one hψ₀]
  symm
  rw [eq_lagrangeSolution_iff (by simp)]
  simp

/-- **Proposition 6.2 (algebraic rescaling identity, Eq. (6.3), `main.tex:691`)**:
for $\psi \in \mathcal{K}$ and $t \in (0, R_\psi)$,
$g_t(X) = t^{-1} g\bigl((t/\psi(t)) X\bigr)$ as formal power series. -/
theorem rescaledLagrange_eq_rescale {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    rescaledLagrange ψ t = (1 / t) • (lagrangeSolution ψ).rescale (t / ψ.evalAt t) := by
  have hψt : 0 < ψ.evalAt t := hψ.evalAt_pos ht0.le htR
  have hu := isUnit_constantCoeff_rescaledSeries hψ ht0.le htR
  ext n
  rw [rescaledLagrange_def, coeff_smul, coeff_rescale, smul_eq_mul]
  cases n with
  | zero =>
    simp [coeff_zero_lagrangeSolution]
  | succ k =>
    rw [coeff_lagrangeSolution_of_pos hu (Nat.succ_pos k),
      coeff_lagrangeSolution_of_pos hψ.isUnit_constantCoeff (Nat.succ_pos k)]
    have hpow : (rescaledSeries ψ t) ^ (k + 1) =
        C ((1 / ψ.evalAt t) ^ (k + 1)) * (ψ ^ (k + 1)).rescale t := by
      rw [rescaledSeries_def, smul_eq_C_mul, mul_pow, ← map_pow, ← map_pow]
    rw [hpow, coeff_C_mul, coeff_rescale]
    simp only [Nat.succ_sub_one, one_div, inv_pow, div_pow, Nat.succ_eq_add_one]
    field_simp [ht0.ne', hψt.ne']
    ring

/-- Coefficient formula $[X^n] g_t = A_n t^{n - 1} / \psi(t)^n$ for `n ≥ 1`
(and `0` for `n = 0`). -/
theorem coeff_rescaledLagrange {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) (n : ℕ) :
    coeff n (rescaledLagrange ψ t) =
      if n = 0 then 0 else coeff n (lagrangeSolution ψ) * t ^ (n - 1) / ψ.evalAt t ^ n := by
  have hψt : 0 < ψ.evalAt t := hψ.evalAt_pos ht0.le htR
  rw [rescaledLagrange_eq_rescale hψ ht0 htR, coeff_smul, coeff_rescale, smul_eq_mul]
  cases n with
  | zero => simp [coeff_zero_lagrangeSolution]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, div_pow, pow_succ]
    field_simp [ht0.ne', hψt.ne']

private lemma summable_coeff_lagrangeSolution_div_evalAt {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    Summable fun n : ℕ ↦ coeff n (lagrangeSolution ψ) * (t / ψ.evalAt t) ^ n := by
  have hψt : 0 < ψ.evalAt t := hψ.evalAt_pos ht0.le htR
  have hr0 : 0 < t / ψ.evalAt t := div_pos ht0 hψt
  have hg_nn := hasNonnegCoeffs_lagrangeSolution hψ
  by_cases hstar : InKhinchinStarClass ψ
  · have hr_le : t / ψ.evalAt t ≤ rho ψ := by
      rw [rho_def]
      exact div_evalAt_le_apex_of_star hstar ht0.le htR
    exact Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (hg_nn.coeff_nonneg n) (pow_nonneg hr0.le n))
      (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr_le n)
        (hg_nn.coeff_nonneg n))
      (summable_coeff_lagrangeSolution_mul_rho_pow hstar)
  · obtain ⟨hr_rad, _⟩ := evalAt_lagrangeSolution_div_evalAt_of_not_star hψ hstar ht0.le htR
    exact (inKhinchinShiftedClass_lagrangeSolution hψ).summable_of_lt_radius hr0.le hr_rad

private lemma summable_norm_coeff_rescaledLagrange_mul_pow {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Summable fun n : ℕ ↦ ‖coeff n (rescaledLagrange ψ t) • z ^ n‖ := by
  have hres := rescaledLagrange_eq_rescale hψ ht0 htR
  have hs := (summable_coeff_lagrangeSolution_div_evalAt hψ ht0 htR).mul_left (1 / t)
  have hg_nn := hasNonnegCoeffs_lagrangeSolution hψ
  have hψt : 0 < ψ.evalAt t := hψ.evalAt_pos ht0.le htR
  have hr0 : 0 ≤ t / ψ.evalAt t := (div_pos ht0 hψt).le
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs
  calc
    ‖coeff n (rescaledLagrange ψ t) • z ^ n‖
        = 1 / t * ((coeff n (lagrangeSolution ψ) * (t / ψ.evalAt t) ^ n) * ‖z‖ ^ n) := by
      rw [hres, coeff_smul, coeff_rescale, smul_eq_mul, norm_smul, norm_mul, norm_mul, norm_pow,
        norm_pow, Real.norm_of_nonneg (one_div_nonneg.mpr ht0.le), Real.norm_of_nonneg hr0,
        Real.norm_of_nonneg (hg_nn.coeff_nonneg n)]
      ring
    _ ≤ 1 / t * (coeff n (lagrangeSolution ψ) * (t / ψ.evalAt t) ^ n) := by
      refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr ht0.le)
      exact mul_le_of_le_one_right
        (mul_nonneg (hg_nn.coeff_nonneg n) (pow_nonneg hr0 n))
        (pow_le_one₀ (norm_nonneg z) hz)

/-- **Proposition 6.2 (closed-unit-disc evaluation, Eq. (6.3), `main.tex:691`)**:
for $\psi \in \mathcal{K}$, $t \in (0, R_\psi)$, and $|z| \le 1$,
$g_t(z) = g(t z / \psi(t)) / t$. -/
theorem evalAt_rescaledLagrange {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (rescaledLagrange ψ t).evalAt z =
      (lagrangeSolution ψ).evalAt ((t : ℂ) * z / ((ψ.evalAt t : ℝ) : ℂ)) / (t : ℂ) := by
  have hsum := summable_norm_coeff_rescaledLagrange_mul_pow hψ ht0 htR hz
  have hhas := hasSum_evalAt_of_summable_norm hsum
  have hsum2 : Summable fun n : ℕ ↦
      coeff n (lagrangeSolution ψ) • ((t : ℂ) * z / ((ψ.evalAt t : ℝ) : ℂ)) ^ n := by
    refine Summable.of_norm ?_
    refine (hsum.mul_left ‖(t : ℂ)‖).congr fun n ↦ ?_
    rw [rescaledLagrange_eq_rescale hψ ht0 htR, coeff_smul, coeff_rescale, smul_eq_mul]
    simp only [norm_smul, norm_mul, norm_div, norm_pow, Complex.norm_real, norm_one, mul_pow,
      div_pow]
    have ht_ne : ‖t‖ ≠ 0 := (norm_pos_iff.mpr ht0.ne').ne'
    have hψt_ne : ‖ψ.evalAt t‖ ≠ 0 := (norm_pos_iff.mpr (hψ.evalAt_pos ht0.le htR).ne').ne'
    field_simp [ht_ne, hψt_ne]
  have hval2 :
      (lagrangeSolution ψ).evalAt ((t : ℂ) * z / ((ψ.evalAt t : ℝ) : ℂ)) =
        ∑' n : ℕ,
          coeff n (lagrangeSolution ψ) • ((t : ℂ) * z / ((ψ.evalAt t : ℝ) : ℂ)) ^ n :=
    evalAt_def _ _
  have hhas2 : HasSum (fun n : ℕ ↦
      (1 / (t : ℂ)) *
        (coeff n (lagrangeSolution ψ) • ((t : ℂ) * z / ((ψ.evalAt t : ℝ) : ℂ)) ^ n))
      ((1 / (t : ℂ)) *
        (lagrangeSolution ψ).evalAt ((t : ℂ) * z / ((ψ.evalAt t : ℝ) : ℂ))) := by
    rw [hval2]
    exact hsum2.hasSum.mul_left (1 / (t : ℂ))
  have heq :
      (fun n : ℕ ↦ coeff n (rescaledLagrange ψ t) • z ^ n) =
        fun n : ℕ ↦ (1 / (t : ℂ)) *
          (coeff n (lagrangeSolution ψ) • ((t : ℂ) * z / ((ψ.evalAt t : ℝ) : ℂ)) ^ n) := by
    ext n
    rw [rescaledLagrange_eq_rescale hψ ht0 htR, coeff_smul, coeff_rescale, smul_eq_mul]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_pow, div_pow, mul_pow]
    ring
  rw [hhas.unique (heq ▸ hhas2), one_div_mul_eq_div]

/-- Real evaluation form of `evalAt_rescaledLagrange` for $x \in [-1, 1]$. -/
theorem evalAt_rescaledLagrange_real {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t x : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) (hx : |x| ≤ 1) :
    (rescaledLagrange ψ t).evalAt x =
      (lagrangeSolution ψ).evalAt (t * x / ψ.evalAt t) / t := by
  have hc := evalAt_rescaledLagrange hψ ht0 htR (z := (x : ℂ)) (by simpa using hx)
  rw [evalAt_complex_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div, evalAt_complex_ofReal,
    ← Complex.ofReal_div] at hc
  exact Complex.ofReal_injective hc

/-- **Proposition 6.2 (continuity on $\overline{\mathbb{D}}$, `main.tex:693`)**:
for $\psi \in \mathcal{K}$ and $t \in (0, R_\psi)$, $g_t$ is continuous on
`Metric.closedBall (0 : ℂ) 1`. -/
theorem continuousOn_evalAt_rescaledLagrange_closedBall_one {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    ContinuousOn (fun z : ℂ ↦ (rescaledLagrange ψ t).evalAt z) (Metric.closedBall (0 : ℂ) 1) := by
  have hfun : (fun z : ℂ ↦ (rescaledLagrange ψ t).evalAt z) =
      fun z : ℂ ↦ ∑' n : ℕ, coeff n (rescaledLagrange ψ t) • z ^ n := funext (evalAt_def _)
  rw [hfun]
  have hu : Summable fun n : ℕ ↦ ‖coeff n (rescaledLagrange ψ t)‖ := by
    have hs := summable_norm_coeff_rescaledLagrange_mul_pow hψ ht0 htR (z := (1 : ℂ))
      (by simp)
    simpa only [one_pow, smul_one, norm_smul, norm_one, mul_one] using hs
  refine continuousOn_tsum
    (fun n ↦ ((continuous_pow n).const_smul (coeff n (rescaledLagrange ψ t))).continuousOn)
    hu fun n z hz ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [norm_smul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)

/-- **Proposition 6.2 (complex differentiability on $\mathbb{D}$, `main.tex:693`)**:
for $\psi \in \mathcal{K}$ and $t \in (0, R_\psi)$, $g_t$ is complex differentiable on
`Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_evalAt_rescaledLagrange_ball_one {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (rescaledLagrange ψ t).evalAt z)
      (Metric.ball (0 : ℂ) 1) := by
  have hs0 := summable_norm_coeff_rescaledLagrange_mul_pow hψ ht0 htR (z := (1 : ℂ)) (by simp)
  have hs : Summable fun n : ℕ ↦ ‖coeff n (rescaledLagrange ψ t)‖ * (1 : ℝ) ^ n := by
    simpa only [one_pow, smul_one, norm_smul, norm_one, mul_one] using hs0
  have hdisc : (rescaledLagrange ψ t).OnOpenDisc 1 :=
    ((isRestricted_iff' 1 _).mpr hs.tendsto_atTop_zero).onOpenDisc
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact (hdisc.hasDerivAt_evalAt_complex hz).differentiableAt.differentiableWithinAt

/-- **Proposition 6.2 (holomorphy on $\mathbb{D}$, `main.tex:693`)**:
for $\psi \in \mathcal{K}$ and $t \in (0, R_\psi)$, $g_t$ is analytic (`AnalyticOnNhd ℂ`) on
`Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_evalAt_rescaledLagrange_ball_one {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ (rescaledLagrange ψ t).evalAt z)
      (Metric.ball (0 : ℂ) 1) :=
  (differentiableOn_evalAt_rescaledLagrange_ball_one hψ ht0 htR).analyticOnNhd Metric.isOpen_ball

/-- **Proposition 6.2 (continuity on $\partial\mathbb{D}$, `main.tex:693`)**:
for $\psi \in \mathcal{K}$ and $t \in (0, R_\psi)$, $g_t$ is continuous on
`Metric.sphere (0 : ℂ) 1`. -/
theorem continuousOn_evalAt_rescaledLagrange_sphere_one {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    ContinuousOn (fun z : ℂ ↦ (rescaledLagrange ψ t).evalAt z)
      (Metric.sphere (0 : ℂ) 1) :=
  (continuousOn_evalAt_rescaledLagrange_closedBall_one hψ ht0 htR).mono
    Metric.sphere_subset_closedBall

/-- Evaluation of $g_t$ at $1$: $g_t(1) \le 1$ for every $\psi \in \mathcal{K}$ and
$t \in (0, R_\psi)$ (`1` if $t \le \tau$ or $\psi \notin \mathcal{K}^\star$, and $\le \tau/t < 1$
if $\psi \in \mathcal{K}^\star$ and $t > \tau$). -/
theorem evalAt_rescaledLagrange_one_le_one {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    (rescaledLagrange ψ t).evalAt (1 : ℝ) ≤ 1 := by
  rw [evalAt_rescaledLagrange_real hψ ht0 htR (by simp), mul_one]
  by_cases hstar : InKhinchinStarClass ψ
  · by_cases htτ : t ≤ apex ψ
    · rw [evalAt_lagrangeSolution_div_evalAt_of_star hstar ⟨ht0.le, htτ⟩, div_self ht0.ne']
    · push Not at htτ
      have hr_le : t / ψ.evalAt t ≤ rho ψ := by
        rw [rho_def]
        exact div_evalAt_le_apex_of_star hstar ht0.le htR
      have hψt : 0 < ψ.evalAt t := hψ.evalAt_pos ht0.le htR
      have hg_nn := hasNonnegCoeffs_lagrangeSolution hψ
      have hval_r : (lagrangeSolution ψ).evalAt (t / ψ.evalAt t) =
          ∑' n : ℕ, coeff n (lagrangeSolution ψ) * (t / ψ.evalAt t) ^ n := by
        rw [evalAt_def]
        simp only [smul_eq_mul]
      have hval_rho : apex ψ = ∑' n : ℕ, coeff n (lagrangeSolution ψ) * rho ψ ^ n := by
        rw [← evalAt_lagrangeSolution_rho hstar, evalAt_def]
        simp only [smul_eq_mul]
      have hg_le : (lagrangeSolution ψ).evalAt (t / ψ.evalAt t) ≤ apex ψ := by
        rw [hval_r, hval_rho]
        refine (summable_coeff_lagrangeSolution_div_evalAt hψ ht0 htR).tsum_le_tsum
          (fun n ↦ ?_) (summable_coeff_lagrangeSolution_mul_rho_pow hstar)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_pos ht0 hψt).le hr_le n)
          (hg_nn.coeff_nonneg n)
      exact (div_le_one ht0).mpr (hg_le.trans htτ.le)
  · obtain ⟨_, heval⟩ := evalAt_lagrangeSolution_div_evalAt_of_not_star hψ hstar ht0.le htR
    rw [heval, div_self ht0.ne']

/-- **Proposition 6.2 (unit-disc mapping, `main.tex:693`)**:
for $\psi \in \mathcal{K}$, $t \in (0, R_\psi)$, and $z \in \mathbb{D}$,
$\|g_t(z)\| < 1$, i.e., $g_t(\mathbb{D}) \subseteq \mathbb{D}$. -/
theorem norm_evalAt_rescaledLagrange_lt_one {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖(rescaledLagrange ψ t).evalAt z‖ < 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hsum := summable_norm_coeff_rescaledLagrange_mul_pow hψ ht0 htR hz.le
  have hsum1 : Summable fun n : ℕ ↦ coeff n (rescaledLagrange ψ t) * (1 : ℝ) ^ n := by
    have h0 := summable_norm_coeff_rescaledLagrange_mul_pow hψ ht0 htR (z := (1 : ℂ)) (by simp)
    refine h0.congr fun n ↦ ?_
    have hc_nn : 0 ≤ coeff n (rescaledLagrange ψ t) := by
      rw [coeff_rescaledLagrange hψ ht0 htR]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg ((hasNonnegCoeffs_lagrangeSolution hψ).coeff_nonneg n)
          (pow_nonneg ht0.le _)) (pow_nonneg (hψ.evalAt_pos ht0.le htR).le n)
    simp only [norm_smul, one_pow, norm_one, mul_one, Real.norm_of_nonneg hc_nn]
  have hc_nn : ∀ n : ℕ, 0 ≤ coeff n (rescaledLagrange ψ t) := fun n ↦ by
    rw [coeff_rescaledLagrange hψ ht0 htR]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg ((hasNonnegCoeffs_lagrangeSolution hψ).coeff_nonneg n)
        (pow_nonneg ht0.le _)) (pow_nonneg (hψ.evalAt_pos ht0.le htR).le n)
  have htri : ‖(rescaledLagrange ψ t).evalAt z‖ ≤
      ∑' n : ℕ, coeff n (rescaledLagrange ψ t) * ‖z‖ ^ n := by
    rw [evalAt_def]
    refine (norm_tsum_le_tsum_norm hsum).trans_eq ?_
    refine tsum_congr fun n ↦ ?_
    rw [norm_smul, norm_pow, Real.norm_of_nonneg (hc_nn n)]
  have hsum_z : Summable fun n : ℕ ↦ coeff n (rescaledLagrange ψ t) * ‖z‖ ^ n :=
    hsum.congr fun n ↦ by
      rw [norm_smul, norm_pow, Real.norm_of_nonneg (hc_nn n)]
  have hdiff : HasSum
      (fun n : ℕ ↦ coeff n (rescaledLagrange ψ t) * ((1 : ℝ) ^ n - ‖z‖ ^ n))
      ((rescaledLagrange ψ t).evalAt (1 : ℝ) -
        ∑' n : ℕ, coeff n (rescaledLagrange ψ t) * ‖z‖ ^ n) := by
    have h1 : HasSum (fun n : ℕ ↦ coeff n (rescaledLagrange ψ t) * (1 : ℝ) ^ n)
        ((rescaledLagrange ψ t).evalAt (1 : ℝ)) := by
      rw [evalAt_def]
      simpa only [smul_eq_mul] using hsum1.hasSum
    exact (h1.sub hsum_z.hasSum).congr_fun fun n ↦ by ring
  have hc1_pos : 0 < coeff 1 (rescaledLagrange ψ t) := by
    rw [coeff_rescaledLagrange hψ ht0 htR]
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, mul_one, pow_one,
      coeff_one_lagrangeSolution hψ.isUnit_constantCoeff]
    exact div_pos hψ.coeff_zero_pos (hψ.evalAt_pos ht0.le htR)
  have hterm_pos : 0 < coeff 1 (rescaledLagrange ψ t) * ((1 : ℝ) ^ 1 - ‖z‖ ^ 1) := by
    simp only [pow_one]
    exact mul_pos hc1_pos (sub_pos.mpr hz)
  have hterm_nn :
      ∀ n : ℕ, 0 ≤ coeff n (rescaledLagrange ψ t) * ((1 : ℝ) ^ n - ‖z‖ ^ n) := fun n ↦
    mul_nonneg (hc_nn n) (sub_nonneg.mpr <| by
      simpa only [one_pow] using pow_le_one₀ (norm_nonneg z) hz.le)
  have hpos_diff : 0 < (rescaledLagrange ψ t).evalAt (1 : ℝ) -
      ∑' n : ℕ, coeff n (rescaledLagrange ψ t) * ‖z‖ ^ n := by
    rw [← hdiff.tsum_eq]
    exact hdiff.summable.tsum_pos hterm_nn 1 hterm_pos
  linarith [evalAt_rescaledLagrange_one_le_one hψ ht0 htR]

/-- **Proposition 6.2 (PGF identification, $\mathcal{K}^\star$ regime, `main.tex:696`)**:
for $\psi \in \mathcal{K}^\star$, $t \in [0, \tau]$, and $z \in [-1, 1]$, $g_t(z)$ equals the PGF of
$Z_{t/\psi(t)}$. -/
theorem rescaledLagrange_eq_pgf_totalProgeny_of_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ)
    {t z : ℝ} (ht : t ∈ Set.Icc 0 (apex ψ)) (hz : |z| ≤ 1) :
    (rescaledLagrange ψ t).evalAt z =
      TauCeti.Probability.pgf id (shiftedKhinchinLaw (lagrangeSolution ψ) (t / ψ.evalAt t)) z := by
  have hk := hψ.inKhinchinClass
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [rescaledLagrange_zero_eq_X hk.isUnit_constantCoeff, evalAt_X, zero_div,
      shiftedKhinchinLaw_zero, shiftOrder_lagrangeSolution hk, TauCeti.Probability.pgf_def]
    simp
  · have htR : ENNReal.ofReal t < ψ.radius :=
      (ENNReal.ofReal_le_ofReal ht.2).trans_lt (ofReal_apex_lt_radius hψ)
    have hψt : 0 < ψ.evalAt t := hk.evalAt_pos ht0.le htR
    have hr0 : 0 < t / ψ.evalAt t := div_pos ht0 hψt
    have hsum := summable_coeff_lagrangeSolution_div_evalAt hk ht0 htR
    rw [pgf_shiftedKhinchinLaw_of_abs_le_one_of_summable
      (inKhinchinShiftedClass_lagrangeSolution hk) hr0 hsum hz,
      evalAt_lagrangeSolution_div_evalAt_of_star hψ ht,
      evalAt_rescaledLagrange_real hk ht0 htR hz]
    ring_nf

/-- **Proposition 6.2 (PGF identification, $\mathcal{K} \setminus \mathcal{K}^\star$ regime,
`main.tex:696`)**: for $\psi \in \mathcal{K} \setminus \mathcal{K}^\star$, $t \in [0, R_\psi)$, and
$z \in [-1, 1]$, $g_t(z)$ equals the PGF of $Z_{t/\psi(t)}$. -/
theorem rescaledLagrange_eq_pgf_totalProgeny_of_not_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    (hnot : ¬ InKhinchinStarClass ψ) {t z : ℝ} (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius)
    (hz : |z| ≤ 1) :
    (rescaledLagrange ψ t).evalAt z =
      TauCeti.Probability.pgf id (shiftedKhinchinLaw (lagrangeSolution ψ) (t / ψ.evalAt t)) z := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · rw [rescaledLagrange_zero_eq_X hψ.isUnit_constantCoeff, evalAt_X, zero_div,
      shiftedKhinchinLaw_zero, shiftOrder_lagrangeSolution hψ, TauCeti.Probability.pgf_def]
    simp
  · have hψt : 0 < ψ.evalAt t := hψ.evalAt_pos ht_pos.le htR
    have hr0 : 0 < t / ψ.evalAt t := div_pos ht_pos hψt
    have hsum := summable_coeff_lagrangeSolution_div_evalAt hψ ht_pos htR
    obtain ⟨_, heval⟩ := evalAt_lagrangeSolution_div_evalAt_of_not_star hψ hnot ht_pos.le htR
    rw [pgf_shiftedKhinchinLaw_of_abs_le_one_of_summable
      (inKhinchinShiftedClass_lagrangeSolution hψ) hr0 hsum hz, heval,
      evalAt_rescaledLagrange_real hψ ht_pos htR hz]
    ring_nf

/-- Critical radius lower bound (`main.tex:714`): for $\psi \in \mathcal{K}^\star$ and
$t \in (0, R_\psi)$, $1 \le \rho / (t / \psi(t))$ (with strict inequality for $t \ne \tau$). -/
theorem one_le_rho_div_of_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    1 ≤ rho ψ / (t / ψ.evalAt t) := by
  have hr0 : 0 < t / ψ.evalAt t := div_pos ht0 (hψ.inKhinchinClass.evalAt_pos ht0.le htR)
  rw [one_le_div hr0, rho_def]
  exact div_evalAt_le_apex_of_star hψ ht0.le htR

/-- Radius of convergence of $g_t$ (`main.tex:712-715`): for $\psi \in \mathcal{K}^\star$ and
$t \in (0, R_\psi)$, $R_{g_t} = \rho / (t / \psi(t))$. -/
theorem radius_rescaledLagrange_of_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    (rescaledLagrange ψ t).radius = ENNReal.ofReal (rho ψ / (t / ψ.evalAt t)) := by
  have hk := hψ.inKhinchinClass
  have hψt : 0 < ψ.evalAt t := hk.evalAt_pos ht0.le htR
  set r : ℝ := t / ψ.evalAt t
  have hr0 : 0 < r := div_pos ht0 hψt
  have hrad_g : (lagrangeSolution ψ).radius = ENNReal.ofReal (rho ψ) :=
    radius_lagrangeSolution_of_star hψ
  have hres_iff : ∀ s : ℝ≥0,
      (rescaledLagrange ψ t).IsRestricted (s : ℝ) ↔
        (lagrangeSolution ψ).IsRestricted (r * (s : ℝ)) := fun s ↦ by
    rw [isRestricted_iff', isRestricted_iff', rescaledLagrange_eq_rescale hk ht0 htR]
    have hcongr : (fun n : ℕ ↦ ‖coeff n ((1 / t) • (lagrangeSolution ψ).rescale r)‖ *
        (s : ℝ) ^ n) =
        fun n : ℕ ↦ (1 / t) * (‖coeff n (lagrangeSolution ψ)‖ * (r * (s : ℝ)) ^ n) := by
      ext n
      rw [coeff_smul, coeff_rescale, smul_eq_mul, norm_mul, norm_mul,
        Real.norm_of_nonneg (one_div_nonneg.mpr ht0.le), Real.norm_of_nonneg (pow_nonneg hr0.le n),
        mul_pow]
      ring
    rw [hcongr]
    constructor
    · intro htend
      simpa [ht0.ne'] using htend.const_mul t
    · intro htend
      simpa using htend.const_mul (1 / t)
  rw [radius_def]
  refine le_antisymm (iSup₂_le fun s hs ↦ ?_) (ENNReal.le_of_forall_nnreal_lt fun s hs ↦ ?_)
  · by_contra hgt
    push Not at hgt
    have hs_pos : 0 < (s : ℝ) := by
      have h0 : (0 : ℝ≥0∞) < s := (zero_le.trans_lt hgt)
      exact NNReal.coe_pos.mpr (ENNReal.coe_pos.mp h0)
    have hlt_rad : (lagrangeSolution ψ).radius < ‖r * (s : ℝ)‖ₑ := by
      rw [hrad_g, Real.eNorm_eq_ofReal (mul_pos hr0 hs_pos).le]
      refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos hr0 hs_pos)).mpr ?_
      rw [← div_lt_iff₀' hr0]
      exact (ENNReal.ofReal_lt_ofReal_iff hs_pos).mp (by simpa using hgt)
    exact not_isRestricted_of_radius_lt hlt_rad ((hres_iff s).mp hs)
  · have hlt_rad : ‖r * (s : ℝ)‖ₑ < (lagrangeSolution ψ).radius := by
      rw [hrad_g, Real.eNorm_eq_ofReal (mul_nonneg hr0.le s.coe_nonneg)]
      refine (ENNReal.ofReal_lt_ofReal_iff (rho_pos hψ)).mpr ?_
      rw [← lt_div_iff₀' hr0]
      have hs_real : (s : ℝ) < rho ψ / r :=
        (ENNReal.ofReal_lt_ofReal_iff (div_pos (rho_pos hψ) hr0)).mp (by simpa using hs)
      exact hs_real
    exact le_iSup₂ (f := fun (q : ℝ≥0) (_ : (rescaledLagrange ψ t).IsRestricted q) ↦ (q : ℝ≥0∞))
      s ((hres_iff s).mpr (isRestricted_of_lt_radius hlt_rad))

/-- General lower bound `1 ≤ (rescaledLagrange ψ t).radius` for $\psi \in \mathcal{K}$ and
$t \in (0, R_\psi)$ (with `1 <` whenever $\psi \notin \mathcal{K}^\star$ or $t \ne \tau$). -/
theorem one_le_radius_rescaledLagrange {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    (1 : ℝ≥0∞) ≤ (rescaledLagrange ψ t).radius := by
  by_cases hstar : InKhinchinStarClass ψ
  · rw [radius_rescaledLagrange_of_star hstar ht0 htR, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_rho_div_of_star hstar ht0 htR)
  · obtain ⟨hr_rad, _⟩ := evalAt_lagrangeSolution_div_evalAt_of_not_star hψ hstar ht0.le htR
    have hψt : 0 < ψ.evalAt t := hψ.evalAt_pos ht0.le htR
    set r : ℝ := t / ψ.evalAt t
    have hr0 : 0 < r := div_pos ht0 hψt
    have hbase := (inKhinchinShiftedClass_lagrangeSolution hψ).shiftBase_spec
    have hr_base : ENNReal.ofReal r < (shiftBase (lagrangeSolution ψ)).radius := by
      rwa [← hbase.2.2.2]
    obtain ⟨R₁, hrR₁, hR₁_base, _⟩ := hbase.2.1.exists_onOpenDisc_gt hr_base
    have hR₁_rad : ENNReal.ofReal R₁ ≤ (lagrangeSolution ψ).radius := by
      rwa [hbase.2.2.2]
    have hr₁_gt : 1 < R₁ / r := (one_lt_div hr0).mpr hrR₁
    set q : ℝ := (1 + R₁ / r) / 2
    have hq_gt : 1 < q := by dsimp only [q]; linarith
    have hq_lt : q < R₁ / r := by dsimp only [q]; linarith
    have hq_pos : 0 < q := zero_lt_one.trans hq_gt
    have hres_q : (lagrangeSolution ψ).IsRestricted (r * q) := by
      refine isRestricted_of_lt_radius ?_
      rw [Real.eNorm_eq_ofReal (mul_pos hr0 hq_pos).le]
      have hrq_lt : r * q < R₁ := by rwa [← lt_div_iff₀' hr0]
      exact ((ENNReal.ofReal_lt_ofReal_iff (hr0.trans hrR₁)).mpr hrq_lt).trans_le hR₁_rad
    have hres_gt : (rescaledLagrange ψ t).IsRestricted q := by
      rw [isRestricted_iff', rescaledLagrange_eq_rescale hψ ht0 htR]
      have hcongr : (fun n : ℕ ↦ ‖coeff n ((1 / t) • (lagrangeSolution ψ).rescale r)‖ * q ^ n) =
          fun n : ℕ ↦ (1 / t) * (‖coeff n (lagrangeSolution ψ)‖ * (r * q) ^ n) := by
        ext n
        rw [coeff_smul, coeff_rescale, smul_eq_mul, norm_mul, norm_mul,
          Real.norm_of_nonneg (one_div_nonneg.mpr ht0.le),
          Real.norm_of_nonneg (pow_nonneg hr0.le n), mul_pow]
        ring
      rw [hcongr]
      simpa using ((isRestricted_iff' (r * q) _).mp hres_q).const_mul (1 / t)
    have hle := le_radius_of_isRestricted hres_gt
    rw [Real.eNorm_eq_ofReal hq_pos.le] at hle
    exact (le_of_lt (by simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff hq_pos).mpr hq_gt)).trans hle

/-- Boundary evaluation of $g_t$ at its critical radius (`main.tex:716`): for
$\psi \in \mathcal{K}^\star$ and $t \in (0, R_\psi)$,
$g_t(R_{g_t}) = g_t(\rho / (t/\psi(t))) = \tau / t$. -/
theorem evalAt_rescaledLagrange_radius_of_star {ψ : ℝ⟦X⟧} (hψ : InKhinchinStarClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) :
    (rescaledLagrange ψ t).evalAt (rho ψ / (t / ψ.evalAt t)) = apex ψ / t := by
  have hk := hψ.inKhinchinClass
  have hψt : 0 < ψ.evalAt t := hk.evalAt_pos ht0.le htR
  set r : ℝ := t / ψ.evalAt t
  have hr0 : 0 < r := div_pos ht0 hψt
  rw [rescaledLagrange_eq_rescale hk ht0 htR, evalAt_def]
  have heq : (fun n : ℕ ↦ coeff n ((1 / t) • (lagrangeSolution ψ).rescale r) • (rho ψ / r) ^ n) =
      fun n : ℕ ↦ (1 / t) * (coeff n (lagrangeSolution ψ) * rho ψ ^ n) := by
    ext n
    rw [coeff_smul, coeff_rescale, smul_eq_mul, smul_eq_mul]
    dsimp only [r]
    simp only [div_pow]
    field_simp [ht0.ne', hψt.ne']
  rw [heq, tsum_mul_left, ← smul_eq_mul]
  have hrho : (∑' n : ℕ, coeff n (lagrangeSolution ψ) * rho ψ ^ n) = apex ψ := by
    rw [← evalAt_lagrangeSolution_rho hψ, evalAt_def]
    simp only [smul_eq_mul]
  rw [hrho, smul_eq_mul, one_div_mul_eq_div]

end RescaledGeneratingSeries

end Papers.arxiv_2506_18370
