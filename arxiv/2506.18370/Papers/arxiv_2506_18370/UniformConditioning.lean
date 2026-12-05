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

public import Papers.arxiv_2506_18370.Extinction

import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Uniform Conditioning on Tree Size and Conditioning upon Extinction

This module formalizes Section 6.4 (`main.tex:937-1007`) of `arXiv:2506.18370` (Víctor J. Maciá,
*"Galton-Watson processes, simple varieties of trees and Khinchin families"*):

1. **Probabilistic weights and Boltzmann measure on finite trees (`main.tex:946-954`,
   Eq. (6.10))**: `probTreeWeight` ($\omega_{\mathbf{P}}(a) = \prod_{j=0}^\infty
   \mathbf{P}(Y_t = j)^{k_j(a)} = \omega(a) t^{|a|-1} / \psi(t)^{|a|} = \mathbf{P}(T_t = a)$)
   and `boltzmannTreeMeasure` ($\mu_t = \mathbf{P}(T_t \in \cdot \mid T_t \in \mathcal{G})$),
   whose singleton weights equal $\omega_{\mathbf{P}}(a) / q(t) = \mathbf{P}(T_t = a) / q(t)$.
2. **Fixed-size tree distributions (`main.tex:958-965`)**: coincidence on $\mathcal{G}_n$ of
   the combinatorial normalized measure `combFixedSizeMeasure` (mass $\omega(a) / A_n$) and the
   conditioned Galton–Watson law `probFixedSizeMeasure` ($\mathbf{P}(T_t \in \cdot \mid |T_t| = n)$)
   whenever $A_n > 0$.
3. **Theorem 3 (`main.tex:967-994`)**: for any subclass $\mathcal{R} \subseteq \mathbb{T}$ with
   weight sum `subclassWeightSum` ($R_n = \sum_{a \in \mathcal{R} \cap \mathcal{G}_n} \omega(a)$),
   $\mathbf{P}(T_t \in \mathcal{R} \mid |T_t| = n) = R_n / A_n$, independent of $t \in (0, R_\psi)$
   (stated both sharply under `0 < coeff n (lagrangeSolution ψ)` and eventually along
   $n \equiv 1 \pmod{Q_\psi}$).
4. **Theorem 4 (`main.tex:996-1004`)**: conditioning on the extinction event yields
   $\mathbf{P}(T_t \in \mathcal{R} \mid \text{extinction}) = \frac{1}{q(t)} \sum_{n=1}^\infty
   R_n t^{n-1} / \psi(t)^n = \mu_t(\mathcal{R})$.

## Main declarations

- `Papers.arxiv_2506_18370.probTreeWeight`,
  `Papers.arxiv_2506_18370.probTreeWeight_eq_treeWeight_mul`,
  `Papers.arxiv_2506_18370.probTreeWeight_eq_parametricGWTreeMeasure`,
  `Papers.arxiv_2506_18370.tsum_probTreeWeight_eq_extinctionProb`
- `Papers.arxiv_2506_18370.boltzmannTreeMeasure`,
  `Papers.arxiv_2506_18370.boltzmannTreeMeasure_real_singleton`,
  `Papers.arxiv_2506_18370.boltzmannTreeMeasure_real_singleton_eq_probTreeWeight`,
  `Papers.arxiv_2506_18370.boltzmannTreeMeasure_eq_sum_dirac`
- `Papers.arxiv_2506_18370.combFixedSizeMeasure`,
  `Papers.arxiv_2506_18370.probFixedSizeMeasure`,
  `Papers.arxiv_2506_18370.combFixedSizeMeasure_eq_probFixedSizeMeasure`
- `Papers.arxiv_2506_18370.subclassWeightSum`,
  `Papers.arxiv_2506_18370.parametricGWTreeMeasure_real_inter_finiteTreesOfSize`,
  `Papers.arxiv_2506_18370.cond_finiteTreesOfSize_real`,
  `Papers.arxiv_2506_18370.cond_finiteTreesOfSize_eq_of_mem`,
  `Papers.arxiv_2506_18370.eventually_cond_finiteTreesOfSize_real_of_modEq`
- `Papers.arxiv_2506_18370.summable_subclassWeightSum_series`,
  `Papers.arxiv_2506_18370.cond_finitePlaneTreeSet_real`,
  `Papers.arxiv_2506_18370.cond_finitePlaneTreeSet_eq_boltzmannTreeMeasure`

## Source correspondence

- Section 6.4 (`main.tex:937-1007`):
  - `main.tex:946-954` (Eq. (6.10)): `probTreeWeight`, `probTreeWeight_eq_treeWeight_mul`,
    `probTreeWeight_eq_parametricGWTreeMeasure`, `tsum_probTreeWeight_eq_extinctionProb`,
    `boltzmannTreeMeasure`, `boltzmannTreeMeasure_real_singleton`,
    `boltzmannTreeMeasure_real_singleton_eq_probTreeWeight`, `boltzmannTreeMeasure_eq_sum_dirac`.
  - `main.tex:958-965`: `combFixedSizeMeasure`, `probFixedSizeMeasure`,
    `combFixedSizeMeasure_real_singleton`, `probFixedSizeMeasure_real_singleton`,
    `combFixedSizeMeasure_eq_probFixedSizeMeasure`.
  - Theorem 3 (`main.tex:967-994`): `subclassWeightSum`,
    `parametricGWTreeMeasure_real_inter_finiteTreesOfSize`, `cond_finiteTreesOfSize_real`,
    `cond_finiteTreesOfSize_eq_of_mem`, `eventually_cond_finiteTreesOfSize_real_of_modEq`.
  - Theorem 4 (`main.tex:996-1004`): `summable_subclassWeightSum_series`,
    `cond_finitePlaneTreeSet_real`, `cond_finitePlaneTreeSet_eq_boltzmannTreeMeasure`,
    `boltzmannTreeMeasure_eq_sum_dirac`.

## Formalization notes

- At `main.tex:950, 975`, the prose states that restricting $n \ge 1$ to $n \equiv 1 \pmod{Q_\psi}$
  ensures $A_n \neq 0$; for $\psi(z) = 1 + z^2 + z^3$ (`coeffPeriod = 1`), $A_2 = 0$ even though
  $2 \equiv 1 \pmod{1}$. Accordingly `combFixedSizeMeasure_eq_probFixedSizeMeasure` and
  `cond_finiteTreesOfSize_real` take the sharp condition `0 < coeff n (lagrangeSolution ψ)`, and
  `eventually_cond_finiteTreesOfSize_real_of_modEq` holds for all sufficiently large
  $n \equiv 1 \pmod{Q_\psi}$ (see `Papers/arxiv_2506_18370/README.md` under
  `## Formalization Notes`, and `Witnesses.lean`).
-/

public section

namespace Papers.arxiv_2506_18370

open Filter MeasureTheory PowerSeries ProbabilityTheory Set
open scoped ENNReal NNReal PowerSeries ProbabilityTheory

/-! ### Probabilistic Tree Weights and Boltzmann Measure Conditioned on Extinction -/

section BoltzmannMeasure

/-- Probabilistic weight $\omega_{\mathbf{P}}(V) = \prod_{j=0}^\infty
\mathbf{P}(Y_t = j)^{k_j(V)}$ of a finite rooted ordered tree (`main.tex:948`). -/
noncomputable def probTreeWeight (ψ : ℝ⟦X⟧) (t : ℝ) (V : Finset (List ℕ)) : ℝ :=
  ∏' j : ℕ, ((khinchinLaw ψ t).real {j}) ^ treeOutdegreeCount V j

/-- Definitional unfolding of `probTreeWeight`. -/
theorem probTreeWeight_def (ψ : ℝ⟦X⟧) (t : ℝ) (V : Finset (List ℕ)) :
    probTreeWeight ψ t V =
      ∏' j : ℕ, ((khinchinLaw ψ t).real {j}) ^ treeOutdegreeCount V j := by
  rw [probTreeWeight]

/-- Nonnegativity of `probTreeWeight ψ t V`. -/
theorem probTreeWeight_nonneg (ψ : ℝ⟦X⟧) (t : ℝ) (V : Finset (List ℕ)) :
    0 ≤ probTreeWeight ψ t V := by
  rw [probTreeWeight_def]
  exact tprod_nonneg fun j ↦ pow_nonneg measureReal_nonneg _

/-- Finite-product representation of `probTreeWeight`:
$\omega_{\mathbf{P}}(V) = \prod_{j=0}^{|V|-1} \mathbf{P}(Y_t = j)^{k_j(V)}$. -/
theorem probTreeWeight_eq_prod_range (ψ : ℝ⟦X⟧) (t : ℝ) (V : Finset (List ℕ)) :
    probTreeWeight ψ t V =
      ∏ j ∈ Finset.range V.card, ((khinchinLaw ψ t).real {j}) ^ treeOutdegreeCount V j := by
  rw [probTreeWeight_def, tprod_eq_prod]
  intro j hj
  rw [Finset.mem_range, not_lt] at hj
  rw [treeOutdegreeCount_eq_zero_of_card_le V hj, pow_zero]

/-- Identification of `probTreeWeight` with the singleton probability
`(parametricGWTreeMeasure ψ t).real {a}` for finite `a : PlaneTree` (`main.tex:948`). -/
theorem probTreeWeight_eq_parametricGWTreeMeasure {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) {a : PlaneTree} (ha : a.IsFinite) :
    probTreeWeight ψ t (finitePlaneTreeEquiv ⟨a, ha⟩).1 =
      (parametricGWTreeMeasure ψ t).real {a} := by
  rw [probTreeWeight_def, parametricGWTreeMeasure_singleton_finite_eq_tprod hψ ht0 htR ha]

/-- Combinatorial weight bridge (`main.tex:948`): for `ψ ∈ K`, `t ∈ (0, R_ψ)`, and a rooted
ordered tree `V`,
$\omega_{\mathbf{P}}(V) = \omega(V) t^{|V| - 1} / \psi(t)^{|V|}$. -/
theorem probTreeWeight_eq_treeWeight_mul {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) {V : Finset (List ℕ)}
    (hV : IsRootedOrderedTree V) :
    probTreeWeight ψ t V = treeWeight ψ V * t ^ (V.card - 1) / ψ.evalAt t ^ V.card := by
  let a : PlaneTree := (finitePlaneTreeEquiv.symm ⟨V, hV⟩).1
  have ha : a.IsFinite := (finitePlaneTreeEquiv.symm ⟨V, hV⟩).2
  have heqV : (finitePlaneTreeEquiv ⟨a, ha⟩).1 = V := by
    have hsub : (⟨a, ha⟩ : {p : PlaneTree // p.IsFinite}) =
        finitePlaneTreeEquiv.symm ⟨V, hV⟩ := Subtype.ext rfl
    rw [hsub, Equiv.apply_symm_apply]
  have h1 := probTreeWeight_eq_parametricGWTreeMeasure hψ ht0.le htR ha
  have h2 := parametricGWTreeMeasure_singleton_finite_eq_treeWeight hψ ht0 htR ha
    (by rw [heqV] : (finitePlaneTreeEquiv ⟨a, ha⟩).1.card = V.card)
  rw [heqV] at h1 h2
  exact h1.trans h2

/-- The Boltzmann probability measure $\mu_t = \mathbf{P}(T_t \in \cdot \mid T_t \in \mathcal{G})$
on rooted plane trees conditioned on extinction (`main.tex:951-954`, Eq. (6.10)). -/
noncomputable def boltzmannTreeMeasure (ψ : ℝ⟦X⟧) (t : ℝ) : Measure PlaneTree :=
  (parametricGWTreeMeasure ψ t)[|finitePlaneTreeSet]

/-- Definitional unfolding of `boltzmannTreeMeasure`. -/
theorem boltzmannTreeMeasure_def (ψ : ℝ⟦X⟧) (t : ℝ) :
    boltzmannTreeMeasure ψ t = (parametricGWTreeMeasure ψ t)[|finitePlaneTreeSet] := by
  rw [boltzmannTreeMeasure]

/-- For `ψ ∈ K` and `t ∈ [0, R_ψ)`, `boltzmannTreeMeasure ψ t` is a probability measure. -/
theorem isProbabilityMeasure_boltzmannTreeMeasure {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) :
    IsProbabilityMeasure (boltzmannTreeMeasure ψ t) := by
  rw [boltzmannTreeMeasure_def]
  refine cond_isProbabilityMeasure ?_
  intro hzero
  have hpos := extinctionProb_pos hψ ht0 htR
  rw [extinctionProb_def, Measure.real, hzero, ENNReal.toReal_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma cond_real_apply_of_measurableSet (μ : Measure PlaneTree) {s : Set PlaneTree}
    (hs : MeasurableSet s) (R : Set PlaneTree) :
    (μ[|s]).real R = (μ.real s)⁻¹ * μ.real (s ∩ R) := by
  rw [Measure.real, cond_apply hs μ R, ENNReal.toReal_mul, ENNReal.toReal_inv]
  rfl

/-- Eq. (6.10) (`main.tex:952`): for `ψ ∈ K`, `t ∈ [0, R_ψ)`, and any finite plane tree
$a \in \mathcal{G}$, $\mu_t(\{a\}) = \mathbf{P}(T_t = a) / q(t)$. -/
theorem boltzmannTreeMeasure_real_singleton {ψ : ℝ⟦X⟧} (_hψ : InKhinchinClass ψ)
    {t : ℝ} (_ht0 : 0 ≤ t) (_htR : ENNReal.ofReal t < ψ.radius)
    {a : PlaneTree} (ha : a.IsFinite) :
    (boltzmannTreeMeasure ψ t).real {a} =
      (parametricGWTreeMeasure ψ t).real {a} / extinctionProb ψ t := by
  rw [boltzmannTreeMeasure_def, cond_real_apply_of_measurableSet _ measurableSet_finitePlaneTreeSet,
    ← extinctionProb_def]
  have hinter : finitePlaneTreeSet ∩ ({a} : Set PlaneTree) = {a} :=
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (mem_finitePlaneTreeSet.mpr ha))
  rw [hinter, div_eq_inv_mul]

/-- Eq. (6.10) in combinatorial and probabilistic weight form (`main.tex:952`): for `ψ ∈ K`,
`t ∈ (0, R_ψ)`, and finite $a \in \mathcal{G}$,
$\mu_t(\{a\}) = \frac{\omega_{\mathbf{P}}(a)}{q(t)} =
\frac{\omega(a) t^{|a|-1} / \psi(t)^{|a|}}{\sum_{k=0}^\infty A_{k+1} t^k / \psi(t)^{k+1}}$. -/
theorem boltzmannTreeMeasure_real_singleton_eq_probTreeWeight {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius)
    {a : PlaneTree} (ha : a.IsFinite) :
    (boltzmannTreeMeasure ψ t).real {a} =
      probTreeWeight ψ t (finitePlaneTreeEquiv ⟨a, ha⟩).1 / extinctionProb ψ t ∧
      (boltzmannTreeMeasure ψ t).real {a} =
        (treeWeight ψ (finitePlaneTreeEquiv ⟨a, ha⟩).1 *
            t ^ ((finitePlaneTreeEquiv ⟨a, ha⟩).1.card - 1) /
            ψ.evalAt t ^ (finitePlaneTreeEquiv ⟨a, ha⟩).1.card) /
          ∑' k : ℕ, coeff (k + 1) (lagrangeSolution ψ) * t ^ k / ψ.evalAt t ^ (k + 1) := by
  have h1 := boltzmannTreeMeasure_real_singleton hψ ht0.le htR ha
  refine ⟨?_, ?_⟩
  · rw [h1, probTreeWeight_eq_parametricGWTreeMeasure hψ ht0.le htR ha]
  · rw [h1, parametricGWTreeMeasure_singleton_finite_eq_treeWeight hψ ht0 htR ha rfl,
      extinctionProb_eq_tsum hψ ht0 htR]

/-- Infinite plane trees carry zero measure under `boltzmannTreeMeasure ψ t`. -/
theorem boltzmannTreeMeasure_singleton_infinite {ψ : ℝ⟦X⟧} (t : ℝ) {a : PlaneTree}
    (ha : a.IsInfinite) : boltzmannTreeMeasure ψ t {a} = 0 := by
  rw [boltzmannTreeMeasure_def, cond_apply measurableSet_finitePlaneTreeSet]
  have hinter : finitePlaneTreeSet ∩ ({a} : Set PlaneTree) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hx hxa
    subst hxa
    rw [mem_finitePlaneTreeSet_iff] at hx
    exact ha hx
  rw [hinter, measure_empty, mul_zero]

/-- Normalization identity for Eq. (6.10) (`main.tex:952`):
$\sum_{a \in \mathcal{G}} \omega_{\mathbf{P}}(a) = q(t)$. -/
theorem tsum_probTreeWeight_eq_extinctionProb {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) :
    (∑' a : {a : PlaneTree // a.IsFinite},
      probTreeWeight ψ t (finitePlaneTreeEquiv a).1) = extinctionProb ψ t := by
  have hinter : finitePlaneTreeSet =
      ⋃ a : {a : PlaneTree // a.IsFinite}, ({a.1} : Set PlaneTree) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists, mem_finitePlaneTreeSet]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨a, ha, hax⟩ ↦ hax ▸ ha⟩
  have hdisj : Pairwise fun a b : {a : PlaneTree // a.IsFinite} ↦
      Disjoint ({a.1} : Set PlaneTree) ({b.1} : Set PlaneTree) :=
    fun _ _ hab ↦ Set.disjoint_singleton.mpr fun h ↦ hab (Subtype.ext h)
  have hUnion : (parametricGWTreeMeasure ψ t) finitePlaneTreeSet =
      ∑' a : {a : PlaneTree // a.IsFinite}, (parametricGWTreeMeasure ψ t) {a.1} := by
    rw [hinter, measure_iUnion hdisj fun _ ↦ measurableSet_singleton _]
  rw [extinctionProb_def, Measure.real, hUnion, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]
  refine tsum_congr fun a ↦ ?_
  rw [← measureReal_def, probTreeWeight_eq_parametricGWTreeMeasure hψ ht0 htR a.2]

/-- Explicit measure-level Eq. (6.10) identity (`main.tex:951-954`):
$\mu_t = \sum_{a \in \mathcal{G}} \frac{\omega_{\mathbf{P}}(a)}{\sum_{b \in \mathcal{G}}
\omega_{\mathbf{P}}(b)} \delta_a$. -/
theorem boltzmannTreeMeasure_eq_sum_dirac {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 ≤ t) (htR : ENNReal.ofReal t < ψ.radius) :
    boltzmannTreeMeasure ψ t =
      Measure.sum fun a : {a : PlaneTree // a.IsFinite} ↦
        ENNReal.ofReal (probTreeWeight ψ t (finitePlaneTreeEquiv a).1 /
          ∑' b : {b : PlaneTree // b.IsFinite},
            probTreeWeight ψ t (finitePlaneTreeEquiv b).1) • Measure.dirac a.1 := by
  have hprob : IsProbabilityMeasure (boltzmannTreeMeasure ψ t) :=
    isProbabilityMeasure_boltzmannTreeMeasure hψ ht0 htR
  rw [tsum_probTreeWeight_eq_extinctionProb hψ ht0 htR]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.sum_apply _ hs]
  have hs_eq : boltzmannTreeMeasure ψ t s = boltzmannTreeMeasure ψ t (s ∩ finitePlaneTreeSet) := by
    rw [boltzmannTreeMeasure_def, cond_apply measurableSet_finitePlaneTreeSet,
      cond_apply measurableSet_finitePlaneTreeSet]
    have hinter : finitePlaneTreeSet ∩ (s ∩ finitePlaneTreeSet) = finitePlaneTreeSet ∩ s := by
      ext x
      simp only [Set.mem_inter_iff]
      tauto
    rw [hinter]
  have hf_union : s ∩ finitePlaneTreeSet =
      ⋃ a : {a : PlaneTree // a.IsFinite}, (s ∩ ({a.1} : Set PlaneTree)) := by
    have htree : finitePlaneTreeSet =
        ⋃ a : {a : PlaneTree // a.IsFinite}, ({a.1} : Set PlaneTree) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists, mem_finitePlaneTreeSet]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨a, ha, hax⟩ ↦ hax ▸ ha⟩
    rw [htree, Set.inter_iUnion]
  have hf_disj : Pairwise fun a b : {a : PlaneTree // a.IsFinite} ↦
      Disjoint (s ∩ ({a.1} : Set PlaneTree)) (s ∩ ({b.1} : Set PlaneTree)) := fun a b hab ↦
    (Set.disjoint_singleton.mpr fun h ↦ hab (Subtype.ext h)).mono
      Set.inter_subset_right Set.inter_subset_right
  have hf_meas : ∀ a : {a : PlaneTree // a.IsFinite},
      MeasurableSet (s ∩ ({a.1} : Set PlaneTree)) := fun _ ↦
    hs.inter (measurableSet_singleton _)
  rw [hs_eq, hf_union, measure_iUnion hf_disj hf_meas]
  refine tsum_congr fun a ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' a.1 hs]
  have hwt : ENNReal.ofReal
      (probTreeWeight ψ t (finitePlaneTreeEquiv a).1 / extinctionProb ψ t) =
      boltzmannTreeMeasure ψ t {a.1} := by
    rw [probTreeWeight_eq_parametricGWTreeMeasure hψ ht0 htR a.2,
      ← boltzmannTreeMeasure_real_singleton hψ ht0 htR a.2, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top (boltzmannTreeMeasure ψ t) {a.1})]
  rw [hwt]
  classical
  by_cases ha : a.1 ∈ s
  · rw [Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ha), Set.indicator_of_mem ha,
      Pi.one_apply, mul_one]
  · rw [Set.inter_singleton_eq_empty.mpr ha, measure_empty, Set.indicator_of_notMem ha, mul_zero]

end BoltzmannMeasure

/-! ### Fixed-Size Tree Distributions ($\mu_{\omega, n}$ and $\mu_{\omega_{\mathbf{P}}, n}$) -/

section FixedSizeMeasures

/-- Combinatorial probability measure $\mu_{\omega, n}$ on $\mathcal{G}_n \subseteq \mathbb{T}$
assigning weight $\omega(a) / A_n$ to each $n$-node finite plane tree $a$ (`main.tex:960`). -/
noncomputable def combFixedSizeMeasure (ψ : ℝ⟦X⟧) (n : ℕ) : Measure PlaneTree :=
  ∑ V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n},
    ENNReal.ofReal (treeWeight ψ V.1 / coeff n (lagrangeSolution ψ)) •
      Measure.dirac (planeTreeOfFinset n V)

/-- Definitional unfolding of `combFixedSizeMeasure`. -/
theorem combFixedSizeMeasure_def (ψ : ℝ⟦X⟧) (n : ℕ) :
    combFixedSizeMeasure ψ n =
      ∑ V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n},
        ENNReal.ofReal (treeWeight ψ V.1 / coeff n (lagrangeSolution ψ)) •
          Measure.dirac (planeTreeOfFinset n V) := by
  rw [combFixedSizeMeasure]

/-- Conditioning the parametric Galton–Watson tree on $|T_t| = n$:
$\mu_{\omega_{\mathbf{P}}, n} = \mathbf{P}(T_t \in \cdot \mid |T_t| = n)$ (`main.tex:961`). -/
noncomputable def probFixedSizeMeasure (ψ : ℝ⟦X⟧) (t : ℝ) (n : ℕ) : Measure PlaneTree :=
  (parametricGWTreeMeasure ψ t)[|finiteTreesOfSize n]

/-- Definitional unfolding of `probFixedSizeMeasure`. -/
theorem probFixedSizeMeasure_def (ψ : ℝ⟦X⟧) (t : ℝ) (n : ℕ) :
    probFixedSizeMeasure ψ t n = (parametricGWTreeMeasure ψ t)[|finiteTreesOfSize n] := by
  rw [probFixedSizeMeasure]

private lemma combFixedSizeMeasure_apply (ψ : ℝ⟦X⟧) (n : ℕ) (R : Set PlaneTree) :
    combFixedSizeMeasure ψ n R =
      ∑ V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n},
        ENNReal.ofReal (treeWeight ψ V.1 / coeff n (lagrangeSolution ψ)) *
          R.indicator 1 (planeTreeOfFinset n V) := by
  classical
  rw [combFixedSizeMeasure_def, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply]

private lemma isFiniteMeasure_combFixedSizeMeasure (ψ : ℝ⟦X⟧) (n : ℕ) :
    IsFiniteMeasure (combFixedSizeMeasure ψ n) := by
  refine ⟨?_⟩
  rw [combFixedSizeMeasure_apply]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

/-- `combFixedSizeMeasure ψ n` is a probability measure whenever `ψ ∈ K` and `A_n > 0`. -/
theorem isProbabilityMeasure_combFixedSizeMeasure {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {n : ℕ} (hAn : 0 < coeff n (lagrangeSolution ψ)) :
    IsProbabilityMeasure (combFixedSizeMeasure ψ n) := by
  refine ⟨?_⟩
  rw [combFixedSizeMeasure_apply]
  have hsum :
      (∑ V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n},
          ENNReal.ofReal (treeWeight ψ V.1 / coeff n (lagrangeSolution ψ)) *
            (Set.univ : Set PlaneTree).indicator 1 (planeTreeOfFinset n V)) =
        ENNReal.ofReal (∑ V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n},
          treeWeight ψ V.1 / coeff n (lagrangeSolution ψ)) := by
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    exact (ENNReal.ofReal_sum_of_nonneg fun V _ ↦
      div_nonneg (treeWeight_nonneg hψ.hasNonnegCoeffs V.1) hAn.le).symm
  rw [hsum, ← Finset.sum_div,
    Finset.sum_coe_sort (finsetRootedOrderedTrees n) (treeWeight ψ),
    ← coeff_lagrangeSolution_eq_sum_treeWeight hψ.isUnit_constantCoeff n, div_self hAn.ne',
    ENNReal.ofReal_one]

/-- `probFixedSizeMeasure ψ t n` is a probability measure whenever `ψ ∈ K`, `t ∈ (0, R_ψ)`,
`n ≥ 1`, and `A_n > 0`. -/
theorem isProbabilityMeasure_probFixedSizeMeasure {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) {n : ℕ} (hn : 1 ≤ n)
    (hAn : 0 < coeff n (lagrangeSolution ψ)) :
    IsProbabilityMeasure (probFixedSizeMeasure ψ t n) := by
  rw [probFixedSizeMeasure_def]
  refine cond_isProbabilityMeasure ?_
  intro hzero
  have hreal := parametricGWTreeMeasure_real_finiteTreesOfSize hψ ht0 htR hn
  rw [Measure.real, hzero, ENNReal.toReal_zero] at hreal
  have hpos : 0 < coeff n (lagrangeSolution ψ) * t ^ (n - 1) / ψ.evalAt t ^ n :=
    div_pos (mul_pos hAn (pow_pos ht0 (n - 1))) (pow_pos (hψ.evalAt_pos ht0.le htR) n)
  linarith

/-- Singleton mass under `combFixedSizeMeasure` (`main.tex:960`): for `ψ ∈ K`, `A_n > 0`, and
$a \in \mathcal{G}_n$, $\mu_{\omega, n}(\{a\}) = \omega(a) / A_n$. -/
theorem combFixedSizeMeasure_real_singleton {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {n : ℕ}
    (hAn : 0 < coeff n (lagrangeSolution ψ)) {a : PlaneTree} (ha : a.IsFinite)
    (hcard : (finitePlaneTreeEquiv ⟨a, ha⟩).1.card = n) :
    (combFixedSizeMeasure ψ n).real {a} =
      treeWeight ψ (finitePlaneTreeEquiv ⟨a, ha⟩).1 / coeff n (lagrangeSolution ψ) := by
  let V₀ : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n} :=
    ⟨(finitePlaneTreeEquiv ⟨a, ha⟩).1,
      mem_finsetRootedOrderedTrees_iff.mpr ⟨(finitePlaneTreeEquiv ⟨a, ha⟩).2, hcard⟩⟩
  have ha_eq : planeTreeOfFinset n V₀ = a := by
    rw [planeTreeOfFinset_def]
    have hinv := finitePlaneTreeEquiv.symm_apply_apply ⟨a, ha⟩
    exact congrArg Subtype.val hinv
  have ha_iff : ∀ V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n},
      planeTreeOfFinset n V = a ↔ V = V₀ := fun V ↦
    ⟨fun h ↦ planeTreeOfFinset_injective n (h.trans ha_eq.symm), fun h ↦ h ▸ ha_eq⟩
  rw [Measure.real, combFixedSizeMeasure_apply]
  have hsum :
      (∑ V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n},
          ENNReal.ofReal (treeWeight ψ V.1 / coeff n (lagrangeSolution ψ)) *
            ({a} : Set PlaneTree).indicator 1 (planeTreeOfFinset n V)) =
        ENNReal.ofReal (treeWeight ψ V₀.1 / coeff n (lagrangeSolution ψ)) := by
    refine (Finset.sum_eq_single V₀ (fun V _ hne ↦ ?_)
      (fun hnot ↦ absurd (Finset.mem_univ V₀) hnot)).trans ?_
    · have hnot_mem : planeTreeOfFinset n V ∉ ({a} : Set PlaneTree) := by
        rw [Set.mem_singleton_iff, ha_iff]
        exact hne
      rw [Set.indicator_of_notMem hnot_mem, mul_zero]
    · rw [Set.indicator_of_mem (ha_eq.symm ▸ Set.mem_singleton a), Pi.one_apply, mul_one]
  rw [hsum, ENNReal.toReal_ofReal (div_nonneg (treeWeight_nonneg hψ.hasNonnegCoeffs V₀.1) hAn.le)]

/-- Singleton mass under `probFixedSizeMeasure` (`main.tex:961-962`): for `ψ ∈ K`,
`t ∈ (0, R_ψ)`, `n ≥ 1`, `A_n > 0`, and $a \in \mathcal{G}_n$,
$\mu_{\omega_{\mathbf{P}}, n}(\{a\}) = \omega(a) / A_n$. -/
theorem probFixedSizeMeasure_real_singleton {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) {n : ℕ} (hn : 1 ≤ n)
    (hAn : 0 < coeff n (lagrangeSolution ψ)) {a : PlaneTree} (ha : a.IsFinite)
    (hcard : (finitePlaneTreeEquiv ⟨a, ha⟩).1.card = n) :
    (probFixedSizeMeasure ψ t n).real {a} =
      treeWeight ψ (finitePlaneTreeEquiv ⟨a, ha⟩).1 / coeff n (lagrangeSolution ψ) := by
  rw [probFixedSizeMeasure_def,
    cond_real_apply_of_measurableSet _ (measurableSet_finiteTreesOfSize n)]
  have ha_mem : a ∈ finiteTreesOfSize n := mem_finiteTreesOfSize_iff.mpr ⟨ha, hcard⟩
  have hinter : finiteTreesOfSize n ∩ ({a} : Set PlaneTree) = {a} :=
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ha_mem)
  rw [hinter, parametricGWTreeMeasure_real_finiteTreesOfSize hψ ht0 htR hn,
    parametricGWTreeMeasure_singleton_finite_eq_treeWeight hψ ht0 htR ha hcard]
  have hψt : 0 < ψ.evalAt t := hψ.evalAt_pos ht0.le htR
  field_simp [hAn.ne', ht0.ne', hψt.ne']

/-- Equality of fixed-size combinatorial and conditioned Galton–Watson measures (`main.tex:963`):
for `ψ ∈ K`, `t ∈ (0, R_ψ)`, `n ≥ 1`, and `A_n > 0`,
`combFixedSizeMeasure ψ n = probFixedSizeMeasure ψ t n`. -/
theorem combFixedSizeMeasure_eq_probFixedSizeMeasure {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) {n : ℕ} (hn : 1 ≤ n)
    (hAn : 0 < coeff n (lagrangeSolution ψ)) :
    combFixedSizeMeasure ψ n = probFixedSizeMeasure ψ t n := by
  have hfin_c := isFiniteMeasure_combFixedSizeMeasure ψ n
  have hfin_p := isProbabilityMeasure_probFixedSizeMeasure hψ ht0 htR hn hAn
  have hsing : ∀ a : PlaneTree,
      combFixedSizeMeasure ψ n {a} = probFixedSizeMeasure ψ t n {a} := fun a ↦ by
    by_cases hamem : a ∈ finiteTreesOfSize n
    · obtain ⟨ha, hcard⟩ := mem_finiteTreesOfSize_iff.mp hamem
      have hreal : (combFixedSizeMeasure ψ n).real {a} =
          (probFixedSizeMeasure ψ t n).real {a} := by
        rw [combFixedSizeMeasure_real_singleton hψ hAn ha hcard,
          probFixedSizeMeasure_real_singleton hψ ht0 htR hn hAn ha hcard]
      rw [Measure.real, Measure.real] at hreal
      rw [← ENNReal.ofReal_toReal (measure_ne_top (combFixedSizeMeasure ψ n) {a}),
        ← ENNReal.ofReal_toReal (measure_ne_top (probFixedSizeMeasure ψ t n) {a}), hreal]
    · have hc0 : combFixedSizeMeasure ψ n {a} = 0 := by
        rw [combFixedSizeMeasure_apply]
        refine Finset.sum_eq_zero fun V _ ↦ ?_
        have hmemV : planeTreeOfFinset n V ∈ finiteTreesOfSize n := by
          obtain ⟨haV, _, hcardV⟩ := planeTreeOfFinset_spec n V
          exact mem_finiteTreesOfSize_iff.mpr ⟨haV, hcardV⟩
        have hnot : planeTreeOfFinset n V ∉ ({a} : Set PlaneTree) := by
          intro hmem
          rw [Set.mem_singleton_iff] at hmem
          exact hamem (hmem ▸ hmemV)
        rw [Set.indicator_of_notMem hnot, mul_zero]
      have hp0 : probFixedSizeMeasure ψ t n {a} = 0 := by
        rw [probFixedSizeMeasure_def, cond_apply (measurableSet_finiteTreesOfSize n)]
        have hinter : finiteTreesOfSize n ∩ ({a} : Set PlaneTree) = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro hx hxa
          subst hxa
          exact hamem hx
        rw [hinter, measure_empty, mul_zero]
      rw [hc0, hp0]
  have hc_compl : combFixedSizeMeasure ψ n (finiteTreesOfSize n)ᶜ = 0 := by
    rw [combFixedSizeMeasure_apply]
    refine Finset.sum_eq_zero fun V _ ↦ ?_
    have hmemV : planeTreeOfFinset n V ∈ finiteTreesOfSize n := by
      obtain ⟨haV, _, hcardV⟩ := planeTreeOfFinset_spec n V
      exact mem_finiteTreesOfSize_iff.mpr ⟨haV, hcardV⟩
    rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmemV), mul_zero]
  have hp_compl : probFixedSizeMeasure ψ t n (finiteTreesOfSize n)ᶜ = 0 := by
    rw [probFixedSizeMeasure_def, cond_apply (measurableSet_finiteTreesOfSize n),
      Set.inter_compl_self, measure_empty, mul_zero]
  have heval : ∀ (μ : Measure PlaneTree) (hcompl : μ (finiteTreesOfSize n)ᶜ = 0)
      {s : Set PlaneTree} (hs : MeasurableSet s),
      μ s = ∑' a : ↑(s ∩ finiteTreesOfSize n), μ {a.1} := fun μ hcompl s _ ↦ by
    have hsplit : μ s = μ (s ∩ finiteTreesOfSize n) + μ (s \ finiteTreesOfSize n) := by
      rw [← measure_inter_add_sdiff s (measurableSet_finiteTreesOfSize n)]
    have hdiff0 : μ (s \ finiteTreesOfSize n) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) hcompl
    have hcount : (s ∩ finiteTreesOfSize n).Countable :=
      (countable_finiteTreesOfSize n).mono Set.inter_subset_right
    have hdisj : (s ∩ finiteTreesOfSize n).PairwiseDisjoint
        fun a : PlaneTree ↦ ({a} : Set PlaneTree) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    have hbi : μ (s ∩ finiteTreesOfSize n) = ∑' a : ↑(s ∩ finiteTreesOfSize n), μ {a.1} := by
      conv_lhs => rw [← Set.biUnion_of_singleton (s ∩ finiteTreesOfSize n)]
      exact measure_biUnion hcount hdisj fun _ _ ↦ measurableSet_singleton _
    rw [hsplit, hdiff0, add_zero, hbi]
  refine Measure.ext fun s hs ↦ ?_
  rw [heval _ hc_compl hs, heval _ hp_compl hs]
  exact tsum_congr fun a ↦ hsing a.1

end FixedSizeMeasures

/-! ### Subclass Weight Sums and Theorem 3 (Uniform Conditioning on Size) -/

section TheoremThree

/-- Subclass weight sum $R_n = \sum_{a \in \mathcal{R} \cap \mathcal{G}_n} \omega(a)$
for any subset $\mathcal{R} \subseteq \mathbb{T}$ (`main.tex:967-971`). -/
noncomputable def subclassWeightSum (ψ : ℝ⟦X⟧) (R : Set PlaneTree) (n : ℕ) : ℝ :=
  let _ := Classical.propDecidable
  ∑ V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n},
    if planeTreeOfFinset n V ∈ R then treeWeight ψ V.1 else 0

/-- Definitional unfolding of `subclassWeightSum`. -/
theorem subclassWeightSum_def (ψ : ℝ⟦X⟧) (R : Set PlaneTree) (n : ℕ) :
    subclassWeightSum ψ R n =
      let _ := Classical.propDecidable
      ∑ V : {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n},
        if planeTreeOfFinset n V ∈ R then treeWeight ψ V.1 else 0 := by
  rw [subclassWeightSum]

/-- At `n = 0`, `subclassWeightSum ψ R 0 = 0`. -/
@[simp]
theorem subclassWeightSum_zero (ψ : ℝ⟦X⟧) (R : Set PlaneTree) :
    subclassWeightSum ψ R 0 = 0 := by
  rw [subclassWeightSum_def]
  refine Finset.sum_eq_zero fun V _ ↦ ?_
  exact absurd (finsetRootedOrderedTrees_zero ▸ V.2) (Finset.notMem_empty V.1)

/-- Nonnegativity of `subclassWeightSum ψ R n` when `ψ` has nonnegative coefficients. -/
theorem subclassWeightSum_nonneg {ψ : ℝ⟦X⟧} (hψ : HasNonnegCoeffs ψ) (R : Set PlaneTree)
    (n : ℕ) : 0 ≤ subclassWeightSum ψ R n := by
  classical
  rw [subclassWeightSum_def]
  refine Finset.sum_nonneg fun V _ ↦ ?_
  split_ifs
  · exact treeWeight_nonneg hψ V.1
  · exact le_rfl

/-- Bound $R_n \le A_n$ when `ψ` has nonnegative coefficients and invertible constant term. -/
theorem subclassWeightSum_le {ψ : ℝ⟦X⟧} (hψ : HasNonnegCoeffs ψ) (hψ₀ : IsUnit (constantCoeff ψ))
    (R : Set PlaneTree) (n : ℕ) :
    subclassWeightSum ψ R n ≤ coeff n (lagrangeSolution ψ) := by
  classical
  rw [subclassWeightSum_def, coeff_lagrangeSolution_eq_sum_treeWeight hψ₀ n,
    (Finset.sum_coe_sort (finsetRootedOrderedTrees n) (treeWeight ψ)).symm]
  refine Finset.sum_le_sum fun V _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact treeWeight_nonneg hψ V.1

/-- For `R = Set.univ`, `subclassWeightSum ψ Set.univ n = A_n`. -/
theorem subclassWeightSum_univ {ψ : ℝ⟦X⟧} (hψ₀ : IsUnit (constantCoeff ψ)) (n : ℕ) :
    subclassWeightSum ψ Set.univ n = coeff n (lagrangeSolution ψ) := by
  classical
  rw [subclassWeightSum_def]
  simp only [Set.mem_univ, ↓reduceIte]
  rw [Finset.sum_coe_sort (finsetRootedOrderedTrees n) (treeWeight ψ)]
  exact (coeff_lagrangeSolution_eq_sum_treeWeight hψ₀ n).symm

/-- Restricting `R` to `finiteTreesOfSize n` leaves `subclassWeightSum ψ R n` unchanged. -/
@[simp]
theorem subclassWeightSum_inter_finiteTreesOfSize (ψ : ℝ⟦X⟧) (R : Set PlaneTree) (n : ℕ) :
    subclassWeightSum ψ (R ∩ finiteTreesOfSize n) n = subclassWeightSum ψ R n := by
  classical
  rw [subclassWeightSum_def, subclassWeightSum_def]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  obtain ⟨ha, _, hcard⟩ := planeTreeOfFinset_spec n V
  have hmem : planeTreeOfFinset n V ∈ finiteTreesOfSize n :=
    mem_finiteTreesOfSize_iff.mpr ⟨ha, hcard⟩
  simp [hmem]

/-- Restricting `R` to `finitePlaneTreeSet` leaves `subclassWeightSum ψ R n` unchanged. -/
@[simp]
theorem subclassWeightSum_inter_finitePlaneTreeSet (ψ : ℝ⟦X⟧) (R : Set PlaneTree) (n : ℕ) :
    subclassWeightSum ψ (R ∩ finitePlaneTreeSet) n = subclassWeightSum ψ R n := by
  classical
  rw [subclassWeightSum_def, subclassWeightSum_def]
  refine Finset.sum_congr rfl fun V _ ↦ ?_
  obtain ⟨ha, _, _⟩ := planeTreeOfFinset_spec n V
  have hmem : planeTreeOfFinset n V ∈ finitePlaneTreeSet := mem_finitePlaneTreeSet.mpr ha
  simp [hmem]

/-- Fixed-size subclass probability (`main.tex:987`): for `ψ ∈ K`, `t ∈ (0, R_ψ)`, `n : ℕ`, and
any `R : Set PlaneTree`,
$\mathbf{P}(T_t \in \mathcal{R} \cap \mathcal{G}_n) = R_n t^{n-1} / \psi(t)^n$. -/
theorem parametricGWTreeMeasure_real_inter_finiteTreesOfSize {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) (R : Set PlaneTree) (n : ℕ) :
    (parametricGWTreeMeasure ψ t).real (finiteTreesOfSize n ∩ R) =
      subclassWeightSum ψ R n * t ^ (n - 1) / ψ.evalAt t ^ n := by
  classical
  let F : Finset {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n} :=
    Finset.univ.filter fun V ↦ planeTreeOfFinset n V ∈ R
  have hinter : finiteTreesOfSize n ∩ R = ⋃ V ∈ F, ({planeTreeOfFinset n V} : Set PlaneTree) := by
    ext a
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_singleton_iff, F]
    rw [finiteTreesOfSize_eq_iUnion, Set.mem_iUnion]
    constructor
    · rintro ⟨⟨V, rfl⟩, haR⟩
      exact ⟨V, haR, rfl⟩
    · rintro ⟨V, hVR, rfl⟩
      exact ⟨⟨V, rfl⟩, hVR⟩
  have hdisj : (F : Set {V : Finset (List ℕ) // V ∈ finsetRootedOrderedTrees n}).PairwiseDisjoint
      fun V ↦ ({planeTreeOfFinset n V} : Set PlaneTree) := fun V₁ _ V₂ _ hne ↦
    Set.disjoint_singleton.mpr fun h ↦ hne (planeTreeOfFinset_injective n h)
  have hmeas : (parametricGWTreeMeasure ψ t) (finiteTreesOfSize n ∩ R) =
      ∑ V ∈ F, (parametricGWTreeMeasure ψ t) {planeTreeOfFinset n V} := by
    rw [hinter, measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _]
  have hreal : (parametricGWTreeMeasure ψ t).real (finiteTreesOfSize n ∩ R) =
      ∑ V ∈ F, (parametricGWTreeMeasure ψ t).real {planeTreeOfFinset n V} := by
    simp_rw [Measure.real, hmeas, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
  have hterm :
      (∑ V ∈ F, (parametricGWTreeMeasure ψ t).real {planeTreeOfFinset n V}) =
        ∑ V ∈ F, treeWeight ψ V.1 * t ^ (n - 1) / ψ.evalAt t ^ n := by
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    obtain ⟨ha, hval, hcard⟩ := planeTreeOfFinset_spec n V
    have hw := parametricGWTreeMeasure_singleton_finite_eq_treeWeight hψ ht0 htR ha hcard
    rwa [hval] at hw
  rw [hreal, hterm, ← Finset.sum_div, ← Finset.sum_mul]
  congr 2
  rw [subclassWeightSum_def, Finset.sum_filter]

/-- **Theorem 3 (sharp form, `main.tex:972-994`)**: for `ψ ∈ K`, `t ∈ (0, R_ψ)`, `n ≥ 1` with
$A_n > 0$, and any subclass $\mathcal{R} \subseteq \mathbb{T}$,
$\mathbf{P}(T_t \in \mathcal{R} \mid |T_t| = n) = R_n / A_n$. -/
theorem cond_finiteTreesOfSize_real {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) (R : Set PlaneTree) {n : ℕ}
    (hn : 1 ≤ n) (hAn : 0 < coeff n (lagrangeSolution ψ)) :
    ((parametricGWTreeMeasure ψ t)[|finiteTreesOfSize n]).real R =
      subclassWeightSum ψ R n / coeff n (lagrangeSolution ψ) := by
  rw [cond_real_apply_of_measurableSet _ (measurableSet_finiteTreesOfSize n),
    parametricGWTreeMeasure_real_finiteTreesOfSize hψ ht0 htR hn,
    parametricGWTreeMeasure_real_inter_finiteTreesOfSize hψ ht0 htR R n]
  have hψt : 0 < ψ.evalAt t := hψ.evalAt_pos ht0.le htR
  field_simp [hAn.ne', ht0.ne', hψt.ne']

/-- **Theorem 3 (parameter-independence part, `main.tex:977`)**: for `ψ ∈ K`, `n ≥ 1` with
$A_n > 0$, and any `R : Set PlaneTree`, the conditioned probability
$\mathbf{P}(T_t \in \mathcal{R} \mid |T_t| = n)$ is independent of $t \in (0, R_\psi)$. -/
theorem cond_finiteTreesOfSize_eq_of_mem {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t₁ t₂ : ℝ}
    (ht₁0 : 0 < t₁) (ht₁R : ENNReal.ofReal t₁ < ψ.radius) (ht₂0 : 0 < t₂)
    (ht₂R : ENNReal.ofReal t₂ < ψ.radius) (R : Set PlaneTree) {n : ℕ} (hn : 1 ≤ n)
    (hAn : 0 < coeff n (lagrangeSolution ψ)) :
    ((parametricGWTreeMeasure ψ t₁)[|finiteTreesOfSize n]).real R =
      ((parametricGWTreeMeasure ψ t₂)[|finiteTreesOfSize n]).real R := by
  rw [cond_finiteTreesOfSize_real hψ ht₁0 ht₁R R hn hAn,
    cond_finiteTreesOfSize_real hψ ht₂0 ht₂R R hn hAn]

/-- **Theorem 3 (asymptotic congruence form along $n \equiv 1 \pmod{Q_\psi}$,
`main.tex:975`)**: for every `ψ ∈ K`, for all sufficiently large `n` satisfying
$n \equiv 1 \pmod{Q_\psi}$ (so $A_n > 0$ automatically) and all `t ∈ (0, R_ψ)` and
`R : Set PlaneTree`,
$\mathbf{P}(T_t \in \mathcal{R} \mid |T_t| = n) = R_n / A_n$. -/
theorem eventually_cond_finiteTreesOfSize_real_of_modEq {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) :
    ∀ᶠ n : ℕ in Filter.atTop, n ≡ 1 [MOD ψ.coeffPeriod] →
      ∀ (R : Set PlaneTree) (t : ℝ), 0 < t → ENNReal.ofReal t < ψ.radius →
        ((parametricGWTreeMeasure ψ t)[|finiteTreesOfSize n]).real R =
          subclassWeightSum ψ R n / coeff n (lagrangeSolution ψ) := by
  filter_upwards [eventually_coeff_lagrangeSolution_pos_of_modEq hψ, Filter.eventually_ge_atTop 1]
    with n hpos hn1 hmod R t ht0 htR
  exact cond_finiteTreesOfSize_real hψ ht0 htR R hn1 (hpos hmod)

end TheoremThree

/-! ### Theorem 4: Conditioning upon Extinction -/

section TheoremFour

/-- Summability of the subclass extinction series
$\sum_{k=0}^\infty R_{k+1} t^k / \psi(t)^{k+1}$ for `ψ ∈ K`, `t ∈ (0, R_ψ)`, and any
`R : Set PlaneTree` (`main.tex:999`). -/
theorem summable_subclassWeightSum_series {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) (R : Set PlaneTree) :
    Summable fun k : ℕ ↦ subclassWeightSum ψ R (k + 1) * t ^ k / ψ.evalAt t ^ (k + 1) := by
  have hψt : 0 < ψ.evalAt t := hψ.evalAt_pos ht0.le htR
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
    (summable_extinctionProb_series hψ ht0 htR)
  · exact div_nonneg (mul_nonneg (subclassWeightSum_nonneg hψ.hasNonnegCoeffs R (k + 1))
      (pow_nonneg ht0.le k)) (pow_nonneg hψt.le (k + 1))
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (subclassWeightSum_le hψ.hasNonnegCoeffs
        hψ.isUnit_constantCoeff R (k + 1)) (pow_nonneg ht0.le k))
      (pow_nonneg hψt.le (k + 1))

/-- Intersecting `R` with `finitePlaneTreeSet` gives the probability formula from Theorem 4
(`main.tex:999`):
$\mathbf{P}(T_t \in \mathcal{R} \cap \mathcal{G}) =
\sum_{k=0}^\infty R_{k+1} t^k / \psi(t)^{k+1}$. -/
theorem parametricGWTreeMeasure_real_inter_finitePlaneTreeSet {ψ : ℝ⟦X⟧}
    (hψ : InKhinchinClass ψ) {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius)
    (R : Set PlaneTree) :
    (parametricGWTreeMeasure ψ t).real (finitePlaneTreeSet ∩ R) =
      ∑' k : ℕ, subclassWeightSum ψ R (k + 1) * t ^ k / ψ.evalAt t ^ (k + 1) := by
  have hinter : finitePlaneTreeSet ∩ R = ⋃ k : ℕ, finiteTreesOfSize (k + 1) ∩ R := by
    rw [finitePlaneTreeSet_eq_iUnion_succ, Set.iUnion_inter]
  have hdisj : Pairwise fun i j : ℕ ↦
      Disjoint (finiteTreesOfSize (i + 1) ∩ R) (finiteTreesOfSize (j + 1) ∩ R) := by
    intro i j hij
    exact (pairwise_disjoint_finiteTreesOfSize (by omega : i + 1 ≠ j + 1)).mono
      Set.inter_subset_left Set.inter_subset_left
  have hmeas : ∀ k : ℕ, MeasurableSet (finiteTreesOfSize (k + 1) ∩ R) := fun k ↦
    ((countable_finiteTreesOfSize (k + 1)).mono Set.inter_subset_left).measurableSet
  have hUnion : (parametricGWTreeMeasure ψ t) (finitePlaneTreeSet ∩ R) =
      ∑' k : ℕ, (parametricGWTreeMeasure ψ t) (finiteTreesOfSize (k + 1) ∩ R) := by
    rw [hinter, measure_iUnion hdisj hmeas]
  rw [Measure.real, hUnion, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]
  refine tsum_congr fun k ↦ ?_
  have hp := parametricGWTreeMeasure_real_inter_finiteTreesOfSize hψ ht0 htR R (k + 1)
  simpa only [Measure.real, Nat.add_sub_cancel] using hp

/-- **Theorem 4 (`main.tex:997-1004`)**: for `ψ ∈ K`, `t ∈ (0, R_ψ)`, and any subclass
$\mathcal{R} \subseteq \mathbb{T}$, conditioning on the extinction event gives
$\mathbf{P}(T_t \in \mathcal{R} \mid \text{extinction}) =
\frac{1}{q(t)} \sum_{k=0}^\infty R_{k+1} t^k / \psi(t)^{k+1}$. -/
theorem cond_finitePlaneTreeSet_real {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ) {t : ℝ}
    (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) (R : Set PlaneTree) :
    ((parametricGWTreeMeasure ψ t)[|finitePlaneTreeSet]).real R =
      (extinctionProb ψ t)⁻¹ *
        ∑' k : ℕ, subclassWeightSum ψ R (k + 1) * t ^ k / ψ.evalAt t ^ (k + 1) := by
  rw [cond_real_apply_of_measurableSet _ measurableSet_finitePlaneTreeSet,
    ← extinctionProb_def, parametricGWTreeMeasure_real_inter_finitePlaneTreeSet hψ ht0 htR R]

/-- **Theorem 4 (Boltzmann measure coincidence, `main.tex:951-954, 1003`)**: for `ψ ∈ K`,
`t ∈ (0, R_ψ)`, and any `R : Set PlaneTree`, the conditioned Galton–Watson measure
$\mathbf{P}(T_t \in \cdot \mid \text{extinction})$ coincides with `boltzmannTreeMeasure ψ t` and
equals both $(q(t))^{-1} \sum_{a \in \mathcal{R} \cap \mathcal{G}} \omega_{\mathbf{P}}(a)$ and
$(q(t))^{-1} \sum_{k=0}^\infty R_{k+1} t^k / \psi(t)^{k+1}$. -/
theorem cond_finitePlaneTreeSet_eq_boltzmannTreeMeasure {ψ : ℝ⟦X⟧} (hψ : InKhinchinClass ψ)
    {t : ℝ} (ht0 : 0 < t) (htR : ENNReal.ofReal t < ψ.radius) (R : Set PlaneTree) :
    ((parametricGWTreeMeasure ψ t)[|finitePlaneTreeSet]).real R =
        (boltzmannTreeMeasure ψ t).real R ∧
      (boltzmannTreeMeasure ψ t).real R =
        (extinctionProb ψ t)⁻¹ *
          ∑' k : ℕ, subclassWeightSum ψ R (k + 1) * t ^ k / ψ.evalAt t ^ (k + 1) ∧
      (boltzmannTreeMeasure ψ t).real R =
        ∑' a : ↑(R ∩ finitePlaneTreeSet),
          probTreeWeight ψ t (finitePlaneTreeEquiv ⟨a.1, mem_finitePlaneTreeSet.mp a.2.2⟩).1 /
            extinctionProb ψ t := by
  refine ⟨by rw [boltzmannTreeMeasure_def], ?_, ?_⟩
  · rw [boltzmannTreeMeasure_def]
    exact cond_finitePlaneTreeSet_real hψ ht0 htR R
  · rw [boltzmannTreeMeasure_def,
      cond_real_apply_of_measurableSet _ measurableSet_finitePlaneTreeSet,
      ← extinctionProb_def, Set.inter_comm finitePlaneTreeSet R]
    have hcount : (R ∩ finitePlaneTreeSet).Countable :=
      countable_finitePlaneTreeSet.mono Set.inter_subset_right
    have hdisj : (R ∩ finitePlaneTreeSet).PairwiseDisjoint
        fun a : PlaneTree ↦ ({a} : Set PlaneTree) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    have hUnion : (parametricGWTreeMeasure ψ t) (R ∩ finitePlaneTreeSet) =
        ∑' a : ↑(R ∩ finitePlaneTreeSet), (parametricGWTreeMeasure ψ t) {a.1} := by
      conv_lhs => rw [← Set.biUnion_of_singleton (R ∩ finitePlaneTreeSet)]
      exact measure_biUnion hcount hdisj fun _ _ ↦ measurableSet_singleton _
    rw [Measure.real, hUnion, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top _ _]
    rw [← tsum_mul_left]
    refine tsum_congr fun a ↦ ?_
    have ha : a.1.IsFinite := mem_finitePlaneTreeSet.mp a.2.2
    rw [← measureReal_def, ← probTreeWeight_eq_parametricGWTreeMeasure hψ ht0.le htR ha,
      div_eq_inv_mul, mul_comm]

end TheoremFour

end Papers.arxiv_2506_18370
