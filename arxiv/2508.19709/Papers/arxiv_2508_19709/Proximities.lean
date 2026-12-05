module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Arnau, A. González Cortés, E. A. Sánchez
   Pérez, S. Sanjuan, "Metric spaces of walks and Lipschitz duality on graphs", arXiv:2508.19709
   (v1), https://arxiv.org/abs/2508.19709v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Papers.arxiv_2508_19709.LipschitzDuality

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Proximities on Spaces of Walks and Dominated Atomic Representations

This module formalizes Section 4.1, tail-vanishing countable additivity (line 732), and Lemma
4.4 of R. Arnau, A. González Cortés, E. A. Sánchez Pérez, and S. Sanjuan,
*Metric spaces of walks and Lipschitz duality on graphs* (`arXiv:2508.19709v1`).

## Main declarations

- `Papers.arxiv_2508_19709.IsProximity`, `Papers.arxiv_2508_19709.IsAdditiveProximity`
  (Definition 4.1): proximity functions $P : W(G) \times W(G) \times \Sigma_0 \to \mathbb{R}$ on an
  arbitrary sub-$\sigma$-algebra `m₀ : MeasurableSpace ℕ`.
- `Papers.arxiv_2508_19709.atomSet`, `Papers.arxiv_2508_19709.isAtomRep`,
  `Papers.arxiv_2508_19709.atomRep`, `Papers.arxiv_2508_19709.setFun_eq_tsum_atomRep`,
  `Papers.arxiv_2508_19709.setFun_tsum_iUnion`,
  `Papers.arxiv_2508_19709.exists_density_of_dominated_additive`,
  `Papers.arxiv_2508_19709.exists_nonneg_density_of_dominated_additive`: atomic decomposition of
  arbitrary `m₀ : MeasurableSpace ℕ` and Radon–Nikodym density existence for dominated finitely
  additive set functions.
- `Papers.arxiv_2508_19709.countablyAdditive_of_additive_tendsto_tail` (Section 4.2, line 732):
  countable additivity of non-negative additive proximities with vanishing tail mass.
- `Papers.arxiv_2508_19709.exists_seq_rep_of_le_walkDist`,
  `Papers.arxiv_2508_19709.exists_nonneg_seq_rep_of_le_walkDist` (Proposition 4.2, Section 4.1):
  atomic sequence representations for additive proximities dominated by $d_\tau$ on arbitrary `m₀`.
- `Papers.arxiv_2508_19709.outerEvalProximity`,
  `Papers.arxiv_2508_19709.errata_outer_eval_proximity_not_additive`,
  `Papers.arxiv_2508_19709.totalVarEvalProximity`,
  `Papers.arxiv_2508_19709.totalVarEvalProximity_isProximity_and_countablyAdditive`
  (Lemma 4.4), `Papers.arxiv_2508_19709.IsOneConcaveProximity`
  (Lemma 4.3), and `Papers.arxiv_2508_19709.bddAbove_fin_totalVar_sum`.

## Formalization notes

- **Lemma 4.4 (`\label{stdmeasure}`, line 720)**: `arXiv:2508.19709v1` writes
  $P_\varphi(w_1, w_2, A) = |\langle w_1(A) \circleddash w_2(A), \varphi \rangle|$ with the
  absolute value outside the sum, equating it in lines 710–712 with
  $\sum_{i \in A} \tau_i |\varphi(w_1(i)) - \varphi(w_2(i))|$. When
  $\varphi(w_1(i)) - \varphi(w_2(i))$ changes sign across $A$, the outer-absolute-value formula
  fails finite additivity (`errata_outer_eval_proximity_not_additive` on $K_2$), whereas placing the
  absolute value inside the sum (`totalVarEvalProximity`) yields a countably additive proximity.
-/

public section

namespace Papers.arxiv_2508_19709

open Filter Function Metric Set Topology
open scoped BigOperators MeasureTheory NNReal Pointwise

/-! ### Definition 4.1: Proximities and Additivity -/

section ProximityDefs

variable {V : Type*} {G : SimpleGraph V}

/-- **Definition 4.1 (lines 591–601)**: $P : W(G) \times W(G) \times \Sigma_0 \to \mathbb{R}$
on `m₀ : MeasurableSpace ℕ` is a *proximity* if for every `MeasurableSet[m₀] A`, `P w₁ w₂ A`
depends only on `w₁(A), w₂(A)`, is continuous with respect to `d_τ`, and vanishes on `(w, w)`. -/
@[expose]
def IsProximity [Fact G.Connected] (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V) (m₀ : MeasurableSpace ℕ)
    (P : GraphWalk G → GraphWalk G → Set ℕ → ℝ) : Prop :=
  let _ : MetricSpace (GraphWalk G) := walkMetricSpace τ hD
  ∀ A : Set ℕ, MeasurableSet[m₀] A →
    (∀ w₁ w₂ u₁ u₂ : GraphWalk G,
      walkRestrict v₀ w₁ A = walkRestrict v₀ u₁ A →
      walkRestrict v₀ w₂ A = walkRestrict v₀ u₂ A →
      P w₁ w₂ A = P u₁ u₂ A) ∧
    Continuous (fun p : GraphWalk G × GraphWalk G ↦ P p.1 p.2 A) ∧
    (∀ w : GraphWalk G, P w w A = 0)

theorem isProximity_def [Fact G.Connected] (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V) (m₀ : MeasurableSpace ℕ)
    (P : GraphWalk G → GraphWalk G → Set ℕ → ℝ) :
    IsProximity τ hD v₀ m₀ P =
      (let _ : MetricSpace (GraphWalk G) := walkMetricSpace τ hD
       ∀ A : Set ℕ, MeasurableSet[m₀] A →
         (∀ w₁ w₂ u₁ u₂ : GraphWalk G,
           walkRestrict v₀ w₁ A = walkRestrict v₀ u₁ A →
           walkRestrict v₀ w₂ A = walkRestrict v₀ u₂ A →
           P w₁ w₂ A = P u₁ u₂ A) ∧
         Continuous (fun p : GraphWalk G × GraphWalk G ↦ P p.1 p.2 A) ∧
         (∀ w : GraphWalk G, P w w A = 0)) :=
  rfl

/-- **Definition 4.1 (additivity, line 605)**: `P` is *additive* if
$P(w_1, w_2, A \cup B) = P(w_1, w_2, A) + P(w_1, w_2, B)$ for all disjoint $A, B \in \Sigma_0$. -/
@[expose]
def IsAdditiveProximity (m₀ : MeasurableSpace ℕ)
    (P : GraphWalk G → GraphWalk G → Set ℕ → ℝ) : Prop :=
  ∀ (w₁ w₂ : GraphWalk G) (A B : Set ℕ),
    MeasurableSet[m₀] A → MeasurableSet[m₀] B → Disjoint A B →
    P w₁ w₂ (A ∪ B) = P w₁ w₂ A + P w₁ w₂ B

theorem isAdditiveProximity_def (m₀ : MeasurableSpace ℕ)
    (P : GraphWalk G → GraphWalk G → Set ℕ → ℝ) :
    IsAdditiveProximity m₀ P =
      (∀ (w₁ w₂ : GraphWalk G) (A B : Set ℕ),
        MeasurableSet[m₀] A → MeasurableSet[m₀] B → Disjoint A B →
        P w₁ w₂ (A ∪ B) = P w₁ w₂ A + P w₁ w₂ B) :=
  rfl

theorem IsAdditiveProximity.map_empty {m₀ : MeasurableSpace ℕ}
    {P : GraphWalk G → GraphWalk G → Set ℕ → ℝ}
    (hadd : IsAdditiveProximity m₀ P) (w₁ w₂ : GraphWalk G) :
    P w₁ w₂ ∅ = 0 := by
  have h := hadd w₁ w₂ ∅ ∅ MeasurableSet.empty MeasurableSet.empty (disjoint_self.mpr rfl)
  rw [union_self] at h; linarith

theorem IsAdditiveProximity.map_finset_sum
    {P : GraphWalk G → GraphWalk G → Set ℕ → ℝ}
    (hadd : IsAdditiveProximity ⊤ P) (w₁ w₂ : GraphWalk G) (s : Finset ℕ) :
    P w₁ w₂ (s : Set ℕ) = ∑ i ∈ s, P w₁ w₂ {i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hadd.map_empty w₁ w₂
  | @insert a s ha ih =>
    have hdisj : Disjoint ({a} : Set ℕ) (s : Set ℕ) :=
      Set.disjoint_singleton_left.mpr (Finset.mem_coe.not.mpr ha)
    have hunion : ((insert a s : Finset ℕ) : Set ℕ) = ({a} : Set ℕ) ∪ (s : Set ℕ) := by
      ext x; simp
    rw [hunion, hadd w₁ w₂ {a} (s : Set ℕ) trivial trivial hdisj, Finset.sum_insert ha, ih]

end ProximityDefs

/-! ### Atomic Decomposition of Sub-$\sigma$-Algebras of $\mathbb{N}$ -/

section AtomicDecomposition

/-- The `m₀`-atom containing `i : ℕ`: indices indistinguishable from `i` by sets in `m₀`. -/
def atomSet (m₀ : MeasurableSpace ℕ) (i : ℕ) : Set ℕ :=
  { j : ℕ | ∀ B : Set ℕ, MeasurableSet[m₀] B → (i ∈ B ↔ j ∈ B) }

theorem atomSet_def (m₀ : MeasurableSpace ℕ) (i : ℕ) :
    atomSet m₀ i = { j : ℕ | ∀ B : Set ℕ, MeasurableSet[m₀] B → (i ∈ B ↔ j ∈ B) } := by
  unfold atomSet; rfl

@[simp]
theorem mem_atomSet_iff {m₀ : MeasurableSpace ℕ} {i j : ℕ} :
    j ∈ atomSet m₀ i ↔ ∀ B : Set ℕ, MeasurableSet[m₀] B → (i ∈ B ↔ j ∈ B) := by
  unfold atomSet; rfl

theorem mem_atomSet_self (m₀ : MeasurableSpace ℕ) (i : ℕ) : i ∈ atomSet m₀ i :=
  fun _ _ ↦ Iff.rfl

theorem atomSet_eq_of_mem {m₀ : MeasurableSpace ℕ} {i j : ℕ} (hj : j ∈ atomSet m₀ i) :
    atomSet m₀ j = atomSet m₀ i :=
  Set.ext fun _ ↦
    ⟨fun hk B hB ↦ (hj B hB).trans (hk B hB), fun hk B hB ↦ (hj B hB).symm.trans (hk B hB)⟩

theorem disjoint_atomSet_of_notMem {m₀ : MeasurableSpace ℕ} {i j : ℕ}
    (hj : j ∉ atomSet m₀ i) : Disjoint (atomSet m₀ i) (atomSet m₀ j) :=
  Set.disjoint_left.mpr fun _ hki hkj ↦ hj fun B hB ↦ (hki B hB).trans (hkj B hB).symm

theorem measurableSet_atomSet (m₀ : MeasurableSpace ℕ) (i : ℕ) :
    MeasurableSet[m₀] (atomSet m₀ i) := by
  classical
  have hsep : ∀ j : ℕ, j ∉ atomSet m₀ i →
      ∃ S : Set ℕ, MeasurableSet[m₀] S ∧ i ∈ S ∧ j ∉ S := by
    intro j hj; rw [mem_atomSet_iff] at hj; push Not at hj
    obtain ⟨B, hB, ⟨hi, hjB⟩ | ⟨hi, hjB⟩⟩ := hj
    · exact ⟨B, hB, hi, hjB⟩
    · exact ⟨Bᶜ, hB.compl, hi, not_not.mpr hjB⟩
  choose S hS_meas hSi hSj using hsep
  have heq : atomSet m₀ i = ⋂ (j : ℕ) (hj : j ∉ atomSet m₀ i), S j hj := by
    ext k; simp only [mem_iInter]
    refine ⟨fun hk j hj ↦ (hk (S j hj) (hS_meas j hj)).mp (hSi j hj), fun hk ↦ ?_⟩
    by_contra hknot; exact hSj k hknot (hk k hknot)
  rw [heq]; exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun hj ↦ hS_meas j hj

theorem atomSet_subset_of_mem {m₀ : MeasurableSpace ℕ} {A : Set ℕ}
    (hA : MeasurableSet[m₀] A) {i : ℕ} (hi : i ∈ A) : atomSet m₀ i ⊆ A :=
  fun _ hj ↦ (hj A hA).mp hi

/-- Predicate stating that `r : ℕ` is the canonical (least) representative of its `m₀`-atom. -/
def isAtomRep (m₀ : MeasurableSpace ℕ) (r : ℕ) : Prop :=
  ∀ j ∈ atomSet m₀ r, r ≤ j

theorem isAtomRep_def (m₀ : MeasurableSpace ℕ) (r : ℕ) :
    isAtomRep m₀ r = ∀ j ∈ atomSet m₀ r, r ≤ j := by
  unfold isAtomRep; rfl

/-- Canonical representative `atomRep m₀ i : ℕ` (least element of `atomSet m₀ i`). -/
noncomputable def atomRep (m₀ : MeasurableSpace ℕ) (i : ℕ) : ℕ := by
  classical exact Nat.find ⟨i, mem_atomSet_self m₀ i⟩

theorem atomRep_def (m₀ : MeasurableSpace ℕ) (i : ℕ) :
    atomRep m₀ i = by classical exact Nat.find ⟨i, mem_atomSet_self m₀ i⟩ := by
  unfold atomRep; rfl

theorem atomRep_le (m₀ : MeasurableSpace ℕ) (i : ℕ) : atomRep m₀ i ≤ i := by
  classical exact Nat.find_min' ⟨i, mem_atomSet_self m₀ i⟩ (mem_atomSet_self m₀ i)

theorem atomRep_mem (m₀ : MeasurableSpace ℕ) (i : ℕ) : atomRep m₀ i ∈ atomSet m₀ i := by
  classical exact Nat.find_spec ⟨i, mem_atomSet_self m₀ i⟩

theorem atomSet_atomRep (m₀ : MeasurableSpace ℕ) (i : ℕ) :
    atomSet m₀ (atomRep m₀ i) = atomSet m₀ i :=
  atomSet_eq_of_mem (atomRep_mem m₀ i)

theorem isAtomRep_atomRep (m₀ : MeasurableSpace ℕ) (i : ℕ) : isAtomRep m₀ (atomRep m₀ i) := by
  classical
  exact fun j hj ↦ Nat.find_min' ⟨i, mem_atomSet_self m₀ i⟩ (by rwa [← atomSet_atomRep m₀ i])

theorem eq_of_isAtomRep_of_mem {m₀ : MeasurableSpace ℕ} {r₁ r₂ : ℕ}
    (hr₁ : isAtomRep m₀ r₁) (hr₂ : isAtomRep m₀ r₂) (hmem : r₂ ∈ atomSet m₀ r₁) :
    r₁ = r₂ :=
  le_antisymm (hr₁ r₂ hmem)
    (hr₂ r₁ (by rw [atomSet_eq_of_mem hmem]; exact mem_atomSet_self m₀ r₁))

theorem atomRep_eq_of_mem {m₀ : MeasurableSpace ℕ} {i j : ℕ} (hj : j ∈ atomSet m₀ i) :
    atomRep m₀ j = atomRep m₀ i :=
  eq_of_isAtomRep_of_mem (isAtomRep_atomRep m₀ j) (isAtomRep_atomRep m₀ i)
    (by rw [atomSet_atomRep, atomSet_eq_of_mem hj]; exact atomRep_mem m₀ i)

theorem mem_iff_atomRep_mem {m₀ : MeasurableSpace ℕ} {A : Set ℕ}
    (hA : MeasurableSet[m₀] A) (i : ℕ) : i ∈ A ↔ atomRep m₀ i ∈ A :=
  atomRep_mem m₀ i A hA

private theorem atomRep_eq_self_of_isAtomRep {m₀ : MeasurableSpace ℕ} {r : ℕ}
    (hr : isAtomRep m₀ r) : atomRep m₀ r = r :=
  eq_of_isAtomRep_of_mem (isAtomRep_atomRep m₀ r) hr
    (by rw [atomSet_atomRep]; exact mem_atomSet_self m₀ r)

private theorem setFun_finset_biUnion {m₀ : MeasurableSpace ℕ} {μ : Set ℕ → ℝ}
    (hμ_add : ∀ A B : Set ℕ, MeasurableSet[m₀] A → MeasurableSet[m₀] B → Disjoint A B →
      μ (A ∪ B) = μ A + μ B)
    (s : Finset ℕ) (f : ℕ → Set ℕ)
    (hf_meas : ∀ r ∈ s, MeasurableSet[m₀] (f r))
    (hf_disj : (s : Set ℕ).PairwiseDisjoint f) :
    μ (⋃ r ∈ s, f r) = ∑ r ∈ s, μ (f r) := by
  classical
  have hμ0 : μ ∅ = 0 := by
    have h := hμ_add ∅ ∅ MeasurableSet.empty MeasurableSet.empty (disjoint_self.mpr rfl)
    rw [union_self] at h; linarith
  induction s using Finset.induction_on with
  | empty => simpa using hμ0
  | @insert a s ha ih =>
    have hmeas_s : MeasurableSet[m₀] (⋃ r ∈ s, f r) :=
      Finset.measurableSet_biUnion s fun r hr ↦ hf_meas r (Finset.mem_insert_of_mem hr)
    have hdisj_as : Disjoint (f a) (⋃ r ∈ s, f r) := by
      rw [Set.disjoint_left]; intro x hxa hxs
      rcases mem_iUnion₂.mp hxs with ⟨r, hr, hxr⟩
      exact Set.disjoint_left.mp
        (hf_disj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hr)) (fun h ↦ ha (h ▸ hr))) hxa hxr
    have hunion : (⋃ r ∈ insert a s, f r) = f a ∪ (⋃ r ∈ s, f r) := by
      ext x; simp only [mem_iUnion, Finset.mem_insert, exists_prop, mem_union]
      constructor
      · rintro ⟨r, rfl | hr, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨r, hr, hx⟩
      · rintro (hx | ⟨r, hr, hx⟩)
        · exact ⟨a, Or.inl rfl, hx⟩
        · exact ⟨r, Or.inr hr, hx⟩
    rw [hunion, hμ_add _ _ (hf_meas a (Finset.mem_insert_self a s)) hmeas_s hdisj_as,
      Finset.sum_insert ha, ih (fun r hr ↦ hf_meas r (Finset.mem_insert_of_mem hr))
      (hf_disj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

private theorem ind_nonneg {B : Set ℕ} {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (i : ℕ) :
    0 ≤ B.indicator f i := by
  by_cases hi : i ∈ B
  · rw [Set.indicator_of_mem hi]; exact hf i
  · rw [Set.indicator_of_notMem hi]

private theorem tsum_ite_eq_ind {α : Type*} (B : Set α) (f : α → ℝ) (d : DecidablePred (· ∈ B)) :
    (∑' i : α, @ite ℝ (i ∈ B) (d i) (f i) 0) = ∑' i : α, B.indicator f i := by
  congr 1 with i; by_cases hi : i ∈ B
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), Set.indicator_of_mem hi]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), Set.indicator_of_notMem hi]

private theorem summable_ind {M : ℕ → ℝ} (hM_nonneg : ∀ i, 0 ≤ M i) (hM_sum : Summable M)
    (B : Set ℕ) : Summable (B.indicator M) :=
  Summable.of_nonneg_of_le (ind_nonneg hM_nonneg)
    (fun i ↦ by by_cases hi : i ∈ B <;> simp [hi, hM_nonneg i]) hM_sum

private theorem tsum_ind_tail {M : ℕ → ℝ} (hM_nonneg : ∀ i, 0 ≤ M i) (hM_sum : Summable M)
    (n : ℕ) :
    (∑' i : ℕ, ({ k : ℕ | n ≤ k }).indicator M i) =
      (∑' i : ℕ, M i) - ∑ i ∈ Finset.range n, M i := by
  let T : Set ℕ := { k : ℕ | n ≤ k }
  have hpart : ∀ N : ℕ,
      (∑ i ∈ Finset.range (N + n), T.indicator M i) = ∑ k ∈ Finset.range N, M (k + n) := by
    intro N; induction N with
    | zero =>
      simp only [zero_add, Finset.range_zero, Finset.sum_empty]
      exact Finset.sum_eq_zero fun i hi ↦
        Set.indicator_of_notMem (not_le.mpr (Finset.mem_range.mp hi)) M
    | succ N ih =>
      have hsucc : N + 1 + n = N + n + 1 := by omega
      rw [hsucc, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Set.indicator_of_mem (Nat.le_add_left n N)]
  have ht1 : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + n), T.indicator M i)
      atTop (𝓝 (∑' i : ℕ, T.indicator M i)) :=
    (summable_ind hM_nonneg hM_sum T).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat n)
  have ht2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, M (k + n))
      atTop (𝓝 (∑' k : ℕ, M (k + n))) :=
    ((summable_nat_add_iff n).mpr hM_sum).hasSum.tendsto_sum_nat
  linarith [tendsto_nhds_unique (ht1.congr' (Filter.Eventually.of_forall hpart)) ht2,
    hM_sum.sum_add_tsum_nat_add n]

private noncomputable def atomMajorant (m₀ : MeasurableSpace ℕ) (M : ℕ → ℝ) (r : ℕ) : ℝ := by
  classical exact if isAtomRep m₀ r then ∑' i : ℕ, (atomSet m₀ r).indicator M i else 0

private theorem atomMajorant_of_isAtomRep {m₀ : MeasurableSpace ℕ} {M : ℕ → ℝ} {r : ℕ}
    (hr : isAtomRep m₀ r) : atomMajorant m₀ M r = ∑' i : ℕ, (atomSet m₀ r).indicator M i := by
  classical
  unfold atomMajorant
  exact ite_eq_left_iff.mpr fun h ↦ absurd hr h

private theorem atomMajorant_nonneg {m₀ : MeasurableSpace ℕ} {M : ℕ → ℝ}
    (hM_nonneg : ∀ i, 0 ≤ M i) (r : ℕ) : 0 ≤ atomMajorant m₀ M r := by
  classical
  unfold atomMajorant
  split_ifs
  · exact tsum_nonneg (ind_nonneg hM_nonneg)
  · exact le_rfl

private theorem summable_atomMajorant {m₀ : MeasurableSpace ℕ} {M : ℕ → ℝ}
    (hM_nonneg : ∀ i, 0 ≤ M i) (hM_sum : Summable M) : Summable (atomMajorant m₀ M) := by
  classical
  refine summable_of_sum_range_le (c := ∑' i : ℕ, M i) (atomMajorant_nonneg hM_nonneg) fun N ↦ ?_
  let f : ℕ → ℕ → ℝ := fun r i ↦
    if isAtomRep m₀ r then (atomSet m₀ r).indicator M i else 0
  have hf_sum : ∀ r ∈ Finset.range N, Summable (f r) := fun r _ ↦ by
    by_cases hr : isAtomRep m₀ r
    · simp only [f, hr, ↓reduceIte]; exact summable_ind hM_nonneg hM_sum _
    · simp [f, hr, summable_zero]
  calc (∑ r ∈ Finset.range N, atomMajorant m₀ M r)
    _ = ∑ r ∈ Finset.range N, ∑' i : ℕ, f r i :=
      Finset.sum_congr rfl fun r _ ↦ by
        by_cases hr : isAtomRep m₀ r <;> simp [atomMajorant, f, hr]
    _ = ∑' i : ℕ, ∑ r ∈ Finset.range N, f r i := (Summable.tsum_finsetSum hf_sum).symm
    _ ≤ ∑' i : ℕ, M i := by
      refine (summable_sum hf_sum).tsum_le_tsum (fun i ↦ ?_) hM_sum
      by_cases hi : ∃ r₀ ∈ Finset.range N, isAtomRep m₀ r₀ ∧ i ∈ atomSet m₀ r₀
      · obtain ⟨r₀, hr₀, hrep₀, hir₀⟩ := hi
        rw [Finset.sum_eq_single r₀]
        · simp [f, hrep₀, hir₀]
        · intro r _ hne
          by_cases hrep : isAtomRep m₀ r
          · have hnot : i ∉ atomSet m₀ r := fun hir ↦
              hne (eq_of_isAtomRep_of_mem hrep hrep₀
                fun B hB ↦ (hir B hB).trans (hir₀ B hB).symm)
            simp [f, hrep, hnot]
          · simp [f, hrep]
        · intro hnot; exact absurd hr₀ hnot
      · push Not at hi
        rw [Finset.sum_eq_zero fun r hr ↦ by
          by_cases hrep : isAtomRep m₀ r
          · simp [f, hrep, hi r hr hrep]
          · simp [f, hrep]]
        exact hM_nonneg i

private theorem summable_disjoint_atomMajorant {m₀ : MeasurableSpace ℕ} {M : ℕ → ℝ}
    (hM_nonneg : ∀ i, 0 ≤ M i) (hM_sum : Summable M) {A : ℕ → Set ℕ}
    (hdisj : Pairwise (Disjoint on A)) {F : ℕ → ℕ → ℝ}
    (hF_le : ∀ n r, |F n r| ≤ (A n).indicator (atomMajorant m₀ M) r) :
    Summable (Function.uncurry F) := by
  let maj := atomMajorant m₀ M
  have hmaj_sum : Summable maj := summable_atomMajorant hM_nonneg hM_sum
  have hrow : ∀ n, Summable (fun r ↦ |F n r|) := fun n ↦
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hF_le n)
      (summable_ind (atomMajorant_nonneg hM_nonneg) hmaj_sum (A n))
  refine Summable.of_abs ((summable_prod_of_nonneg fun _ ↦ abs_nonneg _).mpr ⟨hrow, ?_⟩)
  refine summable_of_sum_range_le (c := ∑' r : ℕ, maj r)
    (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) fun N ↦ ?_
  calc (∑ n ∈ Finset.range N, ∑' r : ℕ, |F n r|)
    _ ≤ ∑ n ∈ Finset.range N, ∑' r : ℕ, (A n).indicator maj r :=
      Finset.sum_le_sum fun n _ ↦
        (hrow n).tsum_le_tsum (hF_le n)
          (summable_ind (atomMajorant_nonneg hM_nonneg) hmaj_sum (A n))
    _ = ∑' r : ℕ, ∑ n ∈ Finset.range N, (A n).indicator maj r :=
      (Summable.tsum_finsetSum fun n _ ↦
        summable_ind (atomMajorant_nonneg hM_nonneg) hmaj_sum (A n)).symm
    _ ≤ ∑' r : ℕ, maj r := by
      refine (summable_sum fun n _ ↦
        summable_ind (atomMajorant_nonneg hM_nonneg) hmaj_sum (A n)).tsum_le_tsum
        (fun r ↦ ?_) hmaj_sum
      by_cases hn : ∃ n₀ ∈ Finset.range N, r ∈ A n₀
      · obtain ⟨n₀, hn₀, hrn₀⟩ := hn
        rw [Finset.sum_eq_single n₀]
        · rw [Set.indicator_of_mem hrn₀]
        · intro n _ hne
          exact Set.indicator_of_notMem (fun hrn ↦ Set.disjoint_left.mp (hdisj hne) hrn hrn₀) _
        · intro hnot; exact absurd hn₀ hnot
      · push Not at hn
        rw [Finset.sum_eq_zero fun n hn' ↦ Set.indicator_of_notMem (hn n hn') _]
        exact atomMajorant_nonneg hM_nonneg r

/-- **Atomic expansion of dominated finitely additive set functions**: any finitely additive
`μ : Set ℕ → ℝ` on an arbitrary `m₀ : MeasurableSpace ℕ` dominated by a summable majorant
`M ≥ 0` decomposes as the unconditional sum over canonical atom representatives `r ∈ A`. -/
theorem setFun_eq_tsum_atomRep {m₀ : MeasurableSpace ℕ} {μ : Set ℕ → ℝ}
    (hμ_add : ∀ A B : Set ℕ, MeasurableSet[m₀] A → MeasurableSet[m₀] B → Disjoint A B →
      μ (A ∪ B) = μ A + μ B)
    {M : ℕ → ℝ} (hM_nonneg : ∀ i : ℕ, 0 ≤ M i) (hM_sum : Summable M)
    (hdom : ∀ A : Set ℕ, MeasurableSet[m₀] A →
      |μ A| ≤ ∑' i : ℕ, by classical exact if i ∈ A then M i else 0)
    {A : Set ℕ} (hA : MeasurableSet[m₀] A) :
    μ A = ∑' r : ℕ, by
      classical exact if isAtomRep m₀ r ∧ r ∈ A then μ (atomSet m₀ r) else 0 := by
  classical
  have hdom_ind : ∀ B : Set ℕ, MeasurableSet[m₀] B → |μ B| ≤ ∑' i : ℕ, B.indicator M i :=
    fun B hB ↦ (hdom B hB).trans_eq (tsum_ite_eq_ind B M _)
  let S : Set ℕ := { r : ℕ | isAtomRep m₀ r ∧ r ∈ A }
  let g : ℕ → ℝ := S.indicator fun r ↦ μ (atomSet m₀ r)
  have hg_abs_sum : Summable (fun r : ℕ ↦ |g r|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun r ↦ ?_)
      (summable_atomMajorant (m₀ := m₀) hM_nonneg hM_sum)
    by_cases hr : r ∈ S
    · simp only [g, Set.indicator_of_mem hr, atomMajorant_of_isAtomRep hr.1]
      exact hdom_ind (atomSet m₀ r) (measurableSet_atomSet m₀ r)
    · simp [g, hr, atomMajorant_nonneg hM_nonneg r]
  have htail_tendsto : Tendsto (fun N : ℕ ↦
      μ (A \ ⋃ r ∈ (Finset.range N).filter (· ∈ S), atomSet m₀ r)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' i : ℕ, M i)).sub hM_sum.hasSum.tendsto_sum_nat)
    let sN := (Finset.range N).filter (· ∈ S)
    let UN := ⋃ r ∈ sN, atomSet m₀ r
    have hUN_meas : MeasurableSet[m₀] UN :=
      Finset.measurableSet_biUnion sN fun r _ ↦ measurableSet_atomSet m₀ r
    rw [Real.norm_eq_abs]
    calc |μ (A \ UN)|
      _ ≤ ∑' i : ℕ, (A \ UN).indicator M i := hdom_ind (A \ UN) (hA.diff hUN_meas)
      _ ≤ ∑' i : ℕ, ({ k : ℕ | N ≤ k }).indicator M i := by
        refine (summable_ind hM_nonneg hM_sum _).tsum_le_tsum (fun i ↦ ?_)
          (summable_ind hM_nonneg hM_sum _)
        by_cases hi : i ∈ A \ UN
        · have hNle : N ≤ i := by
            by_contra hlt
            have hr_mem : atomRep m₀ i ∈ sN := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (lt_of_le_of_lt (atomRep_le m₀ i) (not_le.mp hlt)),
                isAtomRep_atomRep m₀ i, (mem_iff_atomRep_mem hA i).mp hi.1⟩
            exact hi.2 (mem_iUnion₂.mpr ⟨atomRep m₀ i, hr_mem,
              (atomSet_atomRep m₀ i).symm ▸ mem_atomSet_self m₀ i⟩)
          rw [Set.indicator_of_mem hi, Set.indicator_of_mem hNle]
        · rw [Set.indicator_of_notMem hi]; exact ind_nonneg hM_nonneg i
      _ = (∑' i : ℕ, M i) - ∑ i ∈ Finset.range N, M i := tsum_ind_tail hM_nonneg hM_sum N
  have heq_const : ∀ N : ℕ,
      (∑ r ∈ Finset.range N, g r) +
        μ (A \ ⋃ r ∈ (Finset.range N).filter (· ∈ S), atomSet m₀ r) = μ A := by
    intro N
    let sN := (Finset.range N).filter (· ∈ S)
    let UN := ⋃ r ∈ sN, atomSet m₀ r
    have hUN_meas : MeasurableSet[m₀] UN :=
      Finset.measurableSet_biUnion sN fun r _ ↦ measurableSet_atomSet m₀ r
    have hUN_sub : UN ⊆ A := fun i hi ↦ by
      rcases mem_iUnion₂.mp hi with ⟨r, hr, hir⟩
      exact atomSet_subset_of_mem hA (Finset.mem_filter.mp hr).2.2 hir
    have hsum_UN : μ UN = ∑ r ∈ Finset.range N, g r := by
      have hdisj : (sN : Set ℕ).PairwiseDisjoint (atomSet m₀) := fun r₁ hr₁ r₂ hr₂ hne ↦
        disjoint_atomSet_of_notMem fun hmem ↦ hne (eq_of_isAtomRep_of_mem
          (Finset.mem_filter.mp hr₁).2.1 (Finset.mem_filter.mp hr₂).2.1 hmem)
      rw [setFun_finset_biUnion hμ_add sN (atomSet m₀)
        (fun r _ ↦ measurableSet_atomSet m₀ r) hdisj]
      simp [sN, g, Finset.sum_filter, Set.indicator_apply]
    rw [← hsum_UN, ← hμ_add UN (A \ UN) hUN_meas (hA.diff hUN_meas) disjoint_sdiff_self_right,
      Set.union_sdiff_cancel hUN_sub]
  have hlim : μ A = (∑' r : ℕ, g r) + 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun N ↦ (heq_const N).symm))
      (hg_abs_sum.of_abs.hasSum.tendsto_sum_nat.add htail_tendsto)
  rw [hlim, add_zero]
  congr 1 with r
  by_cases hr : r ∈ S
  · simp [g, hr, hr.1, hr.2]
  · simp only [g, Set.indicator_of_notMem hr]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hr).symm

/-- **Countable additivity from domination on arbitrary `m₀ : MeasurableSpace ℕ`**: any finitely
additive `μ : Set ℕ → ℝ` dominated by a summable majorant `M ≥ 0` satisfies
`μ (⋃ n, A n) = ∑' n, μ (A n)` for every pairwise disjoint `m₀`-measurable sequence `A`. -/
theorem setFun_tsum_iUnion {m₀ : MeasurableSpace ℕ} {μ : Set ℕ → ℝ}
    (hμ_add : ∀ A B : Set ℕ, MeasurableSet[m₀] A → MeasurableSet[m₀] B → Disjoint A B →
      μ (A ∪ B) = μ A + μ B)
    {M : ℕ → ℝ} (hM_nonneg : ∀ i : ℕ, 0 ≤ M i) (hM_sum : Summable M)
    (hdom : ∀ A : Set ℕ, MeasurableSet[m₀] A →
      |μ A| ≤ ∑' i : ℕ, by classical exact if i ∈ A then M i else 0)
    (A : ℕ → Set ℕ) (hA_meas : ∀ n : ℕ, MeasurableSet[m₀] (A n))
    (hdisj : Pairwise (Disjoint on A)) :
    μ (⋃ n : ℕ, A n) = ∑' n : ℕ, μ (A n) := by
  classical
  have hdom_ind : ∀ B : Set ℕ, MeasurableSet[m₀] B → |μ B| ≤ ∑' i : ℕ, B.indicator M i :=
    fun B hB ↦ (hdom B hB).trans_eq (tsum_ite_eq_ind B M _)
  let F : ℕ → ℕ → ℝ := fun n r ↦
    if isAtomRep m₀ r ∧ r ∈ A n then μ (atomSet m₀ r) else 0
  have hF_sum : Summable (Function.uncurry F) :=
    summable_disjoint_atomMajorant hM_nonneg hM_sum hdisj fun n r ↦ by
      dsimp only [F]
      split_ifs with hr
      · rw [Set.indicator_of_mem hr.2, atomMajorant_of_isAtomRep hr.1]
        exact hdom_ind (atomSet m₀ r) (measurableSet_atomSet m₀ r)
      · rw [abs_zero]; exact ind_nonneg (atomMajorant_nonneg hM_nonneg) r
  rw [setFun_eq_tsum_atomRep hμ_add hM_nonneg hM_sum hdom (MeasurableSet.iUnion hA_meas)]
  simp_rw [setFun_eq_tsum_atomRep hμ_add hM_nonneg hM_sum hdom (hA_meas _)]
  rw [← Summable.tsum_comm hF_sum]
  congr 1 with r
  by_cases hrep : isAtomRep m₀ r
  · by_cases hu : r ∈ ⋃ n : ℕ, A n
    · obtain ⟨n₀, hrn₀⟩ := mem_iUnion.mp hu
      have heq_col : (fun n : ℕ ↦ F n r) =
          fun n : ℕ ↦ if n = n₀ then μ (atomSet m₀ r) else 0 := by
        ext n; by_cases hn : n = n₀
        · subst hn; simp [F, hrep, hrn₀]
        · have hnot : r ∉ A n := fun hrn ↦ Set.disjoint_left.mp (hdisj hn) hrn hrn₀
          simp [F, hrep, hn, hnot]
      rw [heq_col, tsum_ite_eq]; simp [hrep, hu]
    · have hall0 : ∀ n : ℕ, F n r = 0 := fun n ↦ by
        simp only [F, hrep, true_and]
        exact ite_eq_right_iff.mpr fun hrn ↦ absurd (mem_iUnion.mpr ⟨n, hrn⟩) hu
      simp [hu, hall0]
  · simp [F, hrep]

private theorem exists_density_of_dominated_additive_aux {m₀ : MeasurableSpace ℕ} {μ : Set ℕ → ℝ}
    (hμ_add : ∀ A B : Set ℕ, MeasurableSet[m₀] A → MeasurableSet[m₀] B → Disjoint A B →
      μ (A ∪ B) = μ A + μ B)
    {w : ℕ → ℝ} (hw_nonneg : ∀ i : ℕ, 0 ≤ w i) (hw_sum : Summable w)
    {K : ℝ} (hK : 0 ≤ K)
    (hdom : ∀ A : Set ℕ, MeasurableSet[m₀] A →
      |μ A| ≤ K * ∑' i : ℕ, by classical exact if i ∈ A then w i else 0) :
    ∃ s : ℕ → ℝ, (∀ i : ℕ, |s i| ≤ K) ∧
      ((∀ A : Set ℕ, MeasurableSet[m₀] A → 0 ≤ μ A) → ∀ i : ℕ, 0 ≤ s i) ∧
      ∀ A : Set ℕ, MeasurableSet[m₀] A →
        μ A = ∑' i : ℕ, by classical exact if i ∈ A then s i * w i else 0 := by
  classical
  have hdom_ind : ∀ B : Set ℕ, MeasurableSet[m₀] B → |μ B| ≤ K * ∑' i : ℕ, B.indicator w i :=
    fun B hB ↦ (hdom B hB).trans_eq (by rw [tsum_ite_eq_ind B w _])
  let W : ℕ → ℝ := fun r ↦ ∑' j : ℕ, (atomSet m₀ r).indicator w j
  let s : ℕ → ℝ := fun i ↦
    if W (atomRep m₀ i) = 0 then 0 else μ (atomSet m₀ (atomRep m₀ i)) / W (atomRep m₀ i)
  have hW_nonneg : ∀ r : ℕ, 0 ≤ W r := fun r ↦ tsum_nonneg (ind_nonneg hw_nonneg)
  have hs_bound : ∀ i : ℕ, |s i| ≤ K := by
    intro i; let r := atomRep m₀ i; dsimp only [s]
    by_cases hW0 : W r = 0
    · simp [r, hW0, hK]
    · simp only [r, hW0, ↓reduceIte]
      have hW_pos : 0 < W r := lt_of_le_of_ne (hW_nonneg r) (Ne.symm hW0)
      rw [abs_div, abs_of_pos hW_pos, div_le_iff₀ hW_pos]
      exact hdom_ind (atomSet m₀ r) (measurableSet_atomSet m₀ r)
  have hs_nonneg : (∀ A : Set ℕ, MeasurableSet[m₀] A → 0 ≤ μ A) → ∀ i : ℕ, 0 ≤ s i := by
    intro hμ_nonneg i; dsimp only [s]; split_ifs with hW0
    · exact le_rfl
    · exact div_nonneg (hμ_nonneg _ (measurableSet_atomSet m₀ _)) (hW_nonneg _)
  have hM_nonneg : ∀ i : ℕ, 0 ≤ K * w i := fun i ↦ mul_nonneg hK (hw_nonneg i)
  have hM_sum : Summable (fun i : ℕ ↦ K * w i) := hw_sum.mul_left K
  have hdom_M : ∀ A : Set ℕ, MeasurableSet[m₀] A →
      |μ A| ≤ ∑' i : ℕ, by classical exact if i ∈ A then K * w i else 0 := by
    intro A hA; rw [tsum_ite_eq_ind]
    calc |μ A| ≤ K * ∑' i : ℕ, A.indicator w i := hdom_ind A hA
      _ = ∑' i : ℕ, A.indicator (fun j ↦ K * w j) i := by
        rw [← tsum_mul_left]; congr 1 with i; by_cases hi : i ∈ A <;> simp [hi]
  refine ⟨s, hs_bound, hs_nonneg, fun A hA ↦ ?_⟩
  let F : ℕ → ℕ → ℝ := fun r j ↦
    if isAtomRep m₀ r ∧ j ∈ atomSet m₀ r ∧ j ∈ A then s j * w j else 0
  have hF_abs_le : ∀ r j, |F r j| ≤
      if isAtomRep m₀ r then (atomSet m₀ r).indicator (fun k ↦ K * w k) j else 0 := by
    intro r j; dsimp only [F]
    split_ifs with h1 hrep
    · rw [Set.indicator_of_mem h1.2.1, abs_mul, abs_of_nonneg (hw_nonneg j)]
      exact mul_le_mul_of_nonneg_right (hs_bound j) (hw_nonneg j)
    · exact False.elim (hrep h1.1)
    · rw [abs_zero]; exact ind_nonneg hM_nonneg j
    · simp
  have hF_sum : Summable (Function.uncurry F) := by
    refine Summable.of_abs ((summable_prod_of_nonneg fun _ ↦ abs_nonneg _).mpr ⟨fun r ↦ ?_, ?_⟩)
    · refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hF_abs_le r) ?_
      by_cases hr : isAtomRep m₀ r
      · simp only [hr, ↓reduceIte]; exact summable_ind hM_nonneg hM_sum _
      · simp [hr, summable_zero]
    · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) (fun r ↦ ?_)
        (summable_atomMajorant (m₀ := m₀) hM_nonneg hM_sum)
      by_cases hr : isAtomRep m₀ r
      · rw [atomMajorant_of_isAtomRep hr]
        refine (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hF_abs_le r)
          (by simp only [hr, ↓reduceIte]; exact summable_ind hM_nonneg hM_sum _)).tsum_le_tsum
          (fun j ↦ ?_) (summable_ind hM_nonneg hM_sum _)
        exact (hF_abs_le r j).trans_eq (ite_eq_left_iff.mpr fun h ↦ absurd hr h)
      · simp [F, hr, atomMajorant_nonneg hM_nonneg r]
  have h_lhs : (∑' r : ℕ, if isAtomRep m₀ r ∧ r ∈ A then μ (atomSet m₀ r) else 0) =
      ∑' r : ℕ, ∑' j : ℕ, F r j := by
    congr 1 with r
    by_cases hr : isAtomRep m₀ r ∧ r ∈ A
    · simp only [hr, and_self, ↓reduceIte]
      have hsubA : atomSet m₀ r ⊆ A := atomSet_subset_of_mem hA hr.2
      have hrow_eq : (fun j : ℕ ↦ F r j) =
          fun j : ℕ ↦ (atomSet m₀ r).indicator (fun k ↦ s r * w k) j := by
        ext j; by_cases hj : j ∈ atomSet m₀ r
        · have hs_eq : s j = s r := by dsimp only [s]; rw [atomRep_eq_of_mem hj]
          simp only [F, hr.1, hj, hsubA hj, and_self, ↓reduceIte, hs_eq,
            Set.indicator_of_mem hj]
        · simp only [F, hj, false_and, and_false, ↓reduceIte, Set.indicator_of_notMem hj]
      rw [hrow_eq]
      have htsum_row : (∑' j : ℕ, (atomSet m₀ r).indicator (fun k ↦ s r * w k) j) = s r * W r := by
        dsimp only [W]; rw [← tsum_mul_left]; congr 1 with j
        by_cases hj : j ∈ atomSet m₀ r <;> simp [hj]
      rw [htsum_row]; dsimp only [s]; rw [atomRep_eq_self_of_isAtomRep hr.1]
      by_cases hW0 : W r = 0
      · simp only [hW0, ↓reduceIte, mul_zero]
        have h0 := hdom_ind (atomSet m₀ r) (measurableSet_atomSet m₀ r)
        change |μ (atomSet m₀ r)| ≤ K * W r at h0; rw [hW0, mul_zero] at h0
        exact abs_nonpos_iff.mp h0
      · simp only [hW0, ↓reduceIte]; exact (div_mul_cancel₀ _ hW0).symm
    · have hall0 : ∀ j : ℕ, F r j = 0 := fun j ↦ by
        have hnot : ¬ (isAtomRep m₀ r ∧ j ∈ atomSet m₀ r ∧ j ∈ A) := by
          rintro ⟨hrep, hj, hjA⟩
          rw [mem_iff_atomRep_mem hA j, atomRep_eq_of_mem hj,
            atomRep_eq_self_of_isAtomRep hrep] at hjA
          exact hr ⟨hrep, hjA⟩
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
      simp [hr, hall0]
  have h_rhs : (∑' j : ℕ, ∑' r : ℕ, F r j) =
      ∑' j : ℕ, if j ∈ A then s j * w j else 0 := by
    congr 1 with j
    have heq_col : (fun r : ℕ ↦ F r j) =
        fun r : ℕ ↦ if r = atomRep m₀ j then (if j ∈ A then s j * w j else 0) else 0 := by
      ext r; by_cases hr : r = atomRep m₀ j
      · subst hr
        have hj_mem : j ∈ atomSet m₀ (atomRep m₀ j) :=
          (atomSet_atomRep m₀ j).symm ▸ mem_atomSet_self m₀ j
        simp only [F, isAtomRep_atomRep m₀ j, hj_mem, true_and, ↓reduceIte]
      · have hnot : ¬ (isAtomRep m₀ r ∧ j ∈ atomSet m₀ r) := by
          rintro ⟨hrep, hj⟩
          exact hr ((atomRep_eq_self_of_isAtomRep hrep).symm.trans (atomRep_eq_of_mem hj).symm)
        simp only [F, hr, ↓reduceIte]
        exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hnot
    rw [heq_col, tsum_ite_eq]
  rw [setFun_eq_tsum_atomRep hμ_add hM_nonneg hM_sum hdom_M hA]
  exact (h_lhs.trans (Summable.tsum_comm hF_sum).symm).trans h_rhs

/-- **Radon–Nikodym density for dominated finitely additive set functions on arbitrary `m₀`**:
any finitely additive `μ : Set ℕ → ℝ` dominated by `K * ∑_{i ∈ A} w i` admits an atomic density
`s : ℕ → ℝ` with `|s i| ≤ K` representing `μ A = ∑_{i ∈ A} s i * w i` on all `m₀`-measurable
sets `A`. -/
theorem exists_density_of_dominated_additive {m₀ : MeasurableSpace ℕ} {μ : Set ℕ → ℝ}
    (hμ_add : ∀ A B : Set ℕ, MeasurableSet[m₀] A → MeasurableSet[m₀] B → Disjoint A B →
      μ (A ∪ B) = μ A + μ B)
    {w : ℕ → ℝ} (hw_nonneg : ∀ i : ℕ, 0 ≤ w i) (hw_sum : Summable w)
    {K : ℝ} (hK : 0 ≤ K)
    (hdom : ∀ A : Set ℕ, MeasurableSet[m₀] A →
      |μ A| ≤ K * ∑' i : ℕ, by classical exact if i ∈ A then w i else 0) :
    ∃ s : ℕ → ℝ, (∀ i : ℕ, |s i| ≤ K) ∧
      ∀ A : Set ℕ, MeasurableSet[m₀] A →
        μ A = ∑' i : ℕ, by classical exact if i ∈ A then s i * w i else 0 := by
  obtain ⟨s, hs_abs, _, hrep⟩ :=
    exists_density_of_dominated_additive_aux hμ_add hw_nonneg hw_sum hK hdom
  exact ⟨s, hs_abs, hrep⟩

/-- **Non-negative Radon–Nikodym density for dominated non-negative additive set functions**:
when `0 ≤ μ A` for all `m₀`-measurable `A`, the density `s : ℕ → ℝ` satisfies `0 ≤ s i ≤ K`. -/
theorem exists_nonneg_density_of_dominated_additive {m₀ : MeasurableSpace ℕ} {μ : Set ℕ → ℝ}
    (hμ_add : ∀ A B : Set ℕ, MeasurableSet[m₀] A → MeasurableSet[m₀] B → Disjoint A B →
      μ (A ∪ B) = μ A + μ B)
    (hμ_nonneg : ∀ A : Set ℕ, MeasurableSet[m₀] A → 0 ≤ μ A)
    {w : ℕ → ℝ} (hw_nonneg : ∀ i : ℕ, 0 ≤ w i) (hw_sum : Summable w)
    {K : ℝ} (hK : 0 ≤ K)
    (hdom : ∀ A : Set ℕ, MeasurableSet[m₀] A →
      μ A ≤ K * ∑' i : ℕ, by classical exact if i ∈ A then w i else 0) :
    ∃ s : ℕ → ℝ, (∀ i : ℕ, 0 ≤ s i ∧ s i ≤ K) ∧
      ∀ A : Set ℕ, MeasurableSet[m₀] A →
        μ A = ∑' i : ℕ, by classical exact if i ∈ A then s i * w i else 0 := by
  obtain ⟨s, hs_abs, hs_nonneg, hrep⟩ :=
    exists_density_of_dominated_additive_aux hμ_add hw_nonneg hw_sum hK
      (fun A hA ↦ by rw [abs_of_nonneg (hμ_nonneg A hA)]; exact hdom A hA)
  exact ⟨s, fun i ↦ ⟨hs_nonneg hμ_nonneg i, (le_abs_self _).trans (hs_abs i)⟩, hrep⟩

private theorem atomSet_top (i : ℕ) : atomSet ⊤ i = {i} := by
  ext j; simp only [mem_atomSet_iff, mem_singleton_iff]
  refine ⟨fun h ↦ (h {i} trivial).mp rfl, fun h ↦ ?_⟩
  subst h; exact fun _ _ ↦ Iff.rfl

private theorem isAtomRep_top (r : ℕ) : isAtomRep ⊤ r := by
  intro j hj; rw [atomSet_top, mem_singleton_iff] at hj; subst hj; exact le_rfl

/-- Singleton series expansion on `⊤` for an additive proximity dominated by a summable
majorant `M : ℕ → ℝ`. -/
theorem tsum_singleton_of_additive_dominated {V : Type*} {G : SimpleGraph V}
    {P : GraphWalk G → GraphWalk G → Set ℕ → ℝ}
    (hadd : IsAdditiveProximity ⊤ P) {M : ℕ → ℝ} (hM_nonneg : ∀ i : ℕ, 0 ≤ M i)
    (hM_sum : Summable M) (w₁ w₂ : GraphWalk G)
    (hdom : ∀ A : Set ℕ, |P w₁ w₂ A| ≤ ∑' i : ℕ, @ite _ (i ∈ A) (Classical.propDecidable _) (M i) 0)
    (A : Set ℕ) :
    P w₁ w₂ A = ∑' i : ℕ, @ite _ (i ∈ A) (Classical.propDecidable _) (P w₁ w₂ {i}) 0 := by
  classical
  rw [setFun_eq_tsum_atomRep (m₀ :=
    ⊤) (fun B₁ B₂ _ _ hdisj ↦ hadd w₁ w₂ B₁ B₂ trivial trivial hdisj)
    hM_nonneg hM_sum (fun B _ ↦ hdom B) trivial]
  congr 1 with i
  by_cases hi : i ∈ A <;> simp [hi, isAtomRep_top, atomSet_top]

/-- Countable additivity on `⊤` over pairwise-disjoint families for a finitely additive set
function dominated by a summable majorant `M : ℕ → ℝ`. -/
theorem tsum_iUnion_of_additive_dominated {V : Type*} {G : SimpleGraph V}
    {P : GraphWalk G → GraphWalk G → Set ℕ → ℝ}
    (hadd : IsAdditiveProximity ⊤ P) {M : ℕ → ℝ} (hM_nonneg : ∀ i : ℕ, 0 ≤ M i)
    (hM_sum : Summable M) (w₁ w₂ : GraphWalk G)
    (hdom : ∀ A : Set ℕ, |P w₁ w₂ A| ≤ ∑' i : ℕ, @ite _ (i ∈ A) (Classical.propDecidable _) (M i) 0)
    (A : ℕ → Set ℕ) (hdisj : Pairwise (Disjoint on A)) :
    P w₁ w₂ (⋃ n : ℕ, A n) = ∑' n : ℕ, P w₁ w₂ (A n) :=
  setFun_tsum_iUnion (m₀ := ⊤) (fun B₁ B₂ _ _ hdisjB ↦ hadd w₁ w₂ B₁ B₂ trivial trivial hdisjB)
    hM_nonneg hM_sum (fun B _ ↦ hdom B) A (fun _ ↦ trivial) hdisj

end AtomicDecomposition

/-! ### Tail-Vanishing Countable Additivity (Section 4.2, Line 732) -/

section TailVanishing

/-- **Tail-vanishing countable additivity (`arXivMetWalks.tex`, line 732)**: on any
sub-$\sigma$-algebra `m₀ : MeasurableSpace ℕ` containing all tails `{ k : ℕ | n ≤ k }`,
a non-negative finitely additive proximity `P` with `lim_{n → ∞} P(w₁, w₂, { k | n ≤ k }) = 0`
is countably additive. -/
theorem countablyAdditive_of_additive_tendsto_tail {V : Type*} {G : SimpleGraph V}
    {m₀ : MeasurableSpace ℕ} (htail_meas : ∀ n : ℕ, MeasurableSet[m₀] { k : ℕ | n ≤ k })
    {P : GraphWalk G → GraphWalk G → Set ℕ → ℝ} (hadd : IsAdditiveProximity m₀ P)
    (w₁ w₂ : GraphWalk G) (hnonneg : ∀ A : Set ℕ, MeasurableSet[m₀] A → 0 ≤ P w₁ w₂ A)
    (htail : Tendsto (fun n : ℕ ↦ P w₁ w₂ { k : ℕ | n ≤ k }) atTop (𝓝 0))
    (A : ℕ → Set ℕ) (hA_meas : ∀ m : ℕ, MeasurableSet[m₀] (A m))
    (hdisj : Pairwise (Disjoint on A)) :
    P w₁ w₂ (⋃ m : ℕ, A m) = ∑' m : ℕ, P w₁ w₂ (A m) := by
  classical
  let U : Set ℕ := ⋃ m : ℕ, A m
  have hU_meas : MeasurableSet[m₀] U := MeasurableSet.iUnion hA_meas
  have hfin_add : ∀ N : ℕ,
      P w₁ w₂ (⋃ m ∈ Finset.range N, A m) = ∑ m ∈ Finset.range N, P w₁ w₂ (A m) := fun N ↦
    setFun_finset_biUnion (fun B₁ B₂ hB₁ hB₂ hd ↦ hadd w₁ w₂ B₁ B₂ hB₁ hB₂ hd)
      (Finset.range N) A (fun m _ ↦ hA_meas m) (fun m₁ _ m₂ _ hne ↦ hdisj hne)
  have hsplit : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, P w₁ w₂ (A m)) + P w₁ w₂ (U \ ⋃ m ∈ Finset.range N, A m) =
        P w₁ w₂ U := by
    intro N
    let UN := ⋃ m ∈ Finset.range N, A m
    have hUN_meas : MeasurableSet[m₀] UN := Finset.measurableSet_biUnion _ fun m _ ↦ hA_meas m
    have hUN_sub : UN ⊆ U := fun _ hk ↦ by
      rcases mem_iUnion₂.mp hk with ⟨m, _, hkm⟩; exact mem_iUnion.mpr ⟨m, hkm⟩
    rw [← hfin_add N, ← hadd w₁ w₂ UN (U \ UN) hUN_meas (hU_meas.diff hUN_meas)
      disjoint_sdiff_self_right, Set.union_sdiff_cancel hUN_sub]
  have hP_sum : Summable (fun m : ℕ ↦ P w₁ w₂ (A m)) := by
    refine summable_of_sum_range_le (c := P w₁ w₂ U) (fun m ↦ hnonneg (A m) (hA_meas m)) fun N ↦ ?_
    have hUN_meas : MeasurableSet[m₀] (⋃ m ∈ Finset.range N, A m) :=
      Finset.measurableSet_biUnion _ fun m _ ↦ hA_meas m
    linarith [hsplit N, hnonneg (U \ ⋃ m ∈ Finset.range N, A m) (hU_meas.diff hUN_meas)]
  let idx : ℕ → ℕ := fun k ↦ if h : ∃ m : ℕ, k ∈ A m then Classical.choose h else 0
  have hidx_spec : ∀ {k m : ℕ}, k ∈ A m → m = idx k := by
    intro k m hkm
    have hex : ∃ m' : ℕ, k ∈ A m' := ⟨m, hkm⟩
    have hchoose : k ∈ A (idx k) := by dsimp only [idx]; split_ifs; exact Classical.choose_spec hex
    by_contra hne; exact Set.disjoint_left.mp (hdisj hne) hkm hchoose
  have htail_diff : Tendsto (fun N : ℕ ↦ P w₁ w₂ (U \ ⋃ m ∈ Finset.range N, A m)) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp htail ε hε
    refine ⟨((Finset.range n).sup idx) + 1, fun N hN ↦ ?_⟩
    let UN := ⋃ m ∈ Finset.range N, A m
    have hUN_meas : MeasurableSet[m₀] UN := Finset.measurableSet_biUnion _ fun m _ ↦ hA_meas m
    have hsub_tail : U \ UN ⊆ { k : ℕ | n ≤ k } := by
      intro k hk; rcases mem_iUnion.mp hk.1 with ⟨m, hkm⟩
      have hm_ge_N : N ≤ m := by
        by_contra hlt; exact hk.2 (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (not_le.mp hlt), hkm⟩)
      by_contra hk_lt
      have hm_eq : m = idx k := hidx_spec hkm
      have hidx_le : idx k ≤ (Finset.range n).sup idx :=
        Finset.le_sup (Finset.mem_range.mpr (not_le.mp hk_lt))
      omega
    have hle_tail : P w₁ w₂ (U \ UN) ≤ P w₁ w₂ { k : ℕ | n ≤ k } := by
      have hdiff_meas : MeasurableSet[m₀] ({ k : ℕ | n ≤ k } \ (U \ UN)) :=
        (htail_meas n).diff (hU_meas.diff hUN_meas)
      have hadd_tail := hadd w₁ w₂ (U \ UN) ({ k : ℕ | n ≤ k } \ (U \ UN))
        (hU_meas.diff hUN_meas) hdiff_meas disjoint_sdiff_self_right
      rw [Set.union_sdiff_cancel hsub_tail] at hadd_tail
      linarith [hnonneg ({ k : ℕ | n ≤ k } \ (U \ UN)) hdiff_meas]
    have h0 : 0 ≤ P w₁ w₂ (U \ UN) := hnonneg (U \ UN) (hU_meas.diff hUN_meas)
    have hn_lt : P w₁ w₂ { k : ℕ | n ≤ k } < ε := by
      have htn := hn n le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg _ (htail_meas n))] at htn; exact htn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact hle_tail.trans_lt hn_lt
  have hlim : P w₁ w₂ U = (∑' m : ℕ, P w₁ w₂ (A m)) + 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun N ↦ (hsplit N).symm))
      (hP_sum.hasSum.tendsto_sum_nat.add htail_diff)
  linarith

end TailVanishing

/-! ### Section 4.1: Proximities Dominated by $d_\tau$ (Proposition 4.2) -/

section DominatedByWalkDist

variable {V : Type*} {G : SimpleGraph V}

/-- **Proposition 4.2 (Section 4.1, lines 618–631)**: every additive proximity `P` on an arbitrary
sub-$\sigma$-algebra `m₀ : MeasurableSpace ℕ` dominated by `K * d_τ(w₁(A), w₂(A))` admits for
every pair `w₁, w₂ ∈ W(G)` a `K`-bounded weight sequence `(sᵢ)_i` such that
$P(w_1, w_2, A) =
  \sum_{i \in A} s_i^{w_1, w_2} \tau_i d(w_1(i), w_2(i))$ for all $A \in \Sigma_0$. -/
theorem exists_seq_rep_of_le_walkDist (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V) {m₀ : MeasurableSpace ℕ}
    {P : GraphWalk G → GraphWalk G → Set ℕ → ℝ}
    (hadd : IsAdditiveProximity m₀ P) {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ (w₁ w₂ : GraphWalk G) (A : Set ℕ), MeasurableSet[m₀] A →
      |P w₁ w₂ A| ≤ K * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A))
    (w₁ w₂ : GraphWalk G) :
    ∃ s : ℕ → ℝ, (∀ i : ℕ, |s i| ≤ K) ∧
      ∀ A : Set ℕ, MeasurableSet[m₀] A →
        P w₁ w₂ A = ∑' i : ℕ, by
          classical exact if i ∈ A then s i * τ i * (G.dist (w₁ i) (w₂ i) : ℝ) else 0 := by
  classical
  let w : ℕ → ℝ := fun i ↦ τ i * (G.dist (w₁ i) (w₂ i) : ℝ)
  have hw_nonneg : ∀ i : ℕ, 0 ≤ w i := fun i ↦ mul_nonneg (τ.nonneg i) (Nat.cast_nonneg _)
  obtain ⟨s, hs_bound, hrep⟩ := exists_density_of_dominated_additive
    (fun A B hA hB hd ↦ hadd w₁ w₂ A B hA hB hd) hw_nonneg (summable_seqGraphDist τ hD w₁ w₂) hK
    (fun A hA ↦ by simpa only [seqGraphDist_walkRestrict_eq] using hbound w₁ w₂ A hA)
  refine ⟨s, hs_bound, fun A hA ↦ ?_⟩
  rw [hrep A hA]; congr 1 with i; by_cases hi : i ∈ A <;> simp [hi, w, mul_assoc]

/-- Non-negative variant of **Proposition 4.2**: when `0 ≤ P w₁ w₂ A` for all $A \in \Sigma_0$,
the representing sequence `(sᵢ)_i` satisfies `0 ≤ sᵢ ≤ K`. -/
theorem exists_nonneg_seq_rep_of_le_walkDist (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (v₀ : V) {m₀ : MeasurableSpace ℕ}
    {P : GraphWalk G → GraphWalk G → Set ℕ → ℝ}
    (hadd : IsAdditiveProximity m₀ P)
    (hnonneg : ∀ (w₁ w₂ : GraphWalk G) (A : Set ℕ), MeasurableSet[m₀] A → 0 ≤ P w₁ w₂ A)
    {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ (w₁ w₂ : GraphWalk G) (A : Set ℕ), MeasurableSet[m₀] A →
      P w₁ w₂ A ≤ K * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A))
    (w₁ w₂ : GraphWalk G) :
    ∃ s : ℕ → ℝ, (∀ i : ℕ, 0 ≤ s i ∧ s i ≤ K) ∧
      ∀ A : Set ℕ, MeasurableSet[m₀] A →
        P w₁ w₂ A = ∑' i : ℕ, by
          classical exact if i ∈ A then s i * τ i * (G.dist (w₁ i) (w₂ i) : ℝ) else 0 := by
  classical
  let w : ℕ → ℝ := fun i ↦ τ i * (G.dist (w₁ i) (w₂ i) : ℝ)
  have hw_nonneg : ∀ i : ℕ, 0 ≤ w i := fun i ↦ mul_nonneg (τ.nonneg i) (Nat.cast_nonneg _)
  obtain ⟨s, hs_bound, hrep⟩ := exists_nonneg_density_of_dominated_additive
    (fun A B hA hB hd ↦ hadd w₁ w₂ A B hA hB hd) (fun A hA ↦ hnonneg w₁ w₂ A hA)
    hw_nonneg (summable_seqGraphDist τ hD w₁ w₂) hK
    (fun A hA ↦ by simpa only [seqGraphDist_walkRestrict_eq] using hbound w₁ w₂ A hA)
  refine ⟨s, hs_bound, fun A hA ↦ ?_⟩
  rw [hrep A hA]; congr 1 with i; by_cases hi : i ∈ A <;> simp [hi, w, mul_assoc]

end DominatedByWalkDist

/-! ### Total-Variation Evaluation Functional, Lemma 4.4, and 1-Concavity -/

section TotalVarAndOneConcave

variable {V : Type*} {G : SimpleGraph V} [Fact G.Connected]

/-- The total-variation evaluation functional
$\nu_\varphi(w_1, w_2, A) = \sum_{i \in A} \tau_i |\varphi(w_1(i)) - \varphi(w_2(i))|$
(corrected form of Equation (line 712) and Lemma 4.4 of `arXiv:2508.19709v1`). -/
noncomputable def totalVarEvalProximity {v₀ : V} (τ : WeightSeq) (φ : GraphEval G v₀)
    (w₁ w₂ : GraphWalk G) (A : Set ℕ) : ℝ :=
  ∑' i : ℕ, @ite _ (i ∈ A) (Classical.propDecidable _)
    (τ i * |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))|) 0

theorem totalVarEvalProximity_def {v₀ : V} (τ : WeightSeq) (φ : GraphEval G v₀)
    (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    totalVarEvalProximity τ φ w₁ w₂ A =
      ∑' i : ℕ, @ite _ (i ∈ A) (Classical.propDecidable _)
        (τ i * |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))|) 0 := by
  unfold totalVarEvalProximity; rfl

theorem summable_totalVarEvalProximity_term {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (φ : GraphEval G v₀)
    (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    Summable (fun i : ℕ ↦
      @ite _ (i ∈ A) (Classical.propDecidable _)
        (τ i * |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))|) 0) := by
  classical
  refine Summable.of_nonneg_of_le
    (fun i ↦ by by_cases hi : i ∈ A <;> simp [hi, mul_nonneg, τ.nonneg i, abs_nonneg])
    (fun i ↦ ?_) (τ.summable.mul_left (2 * (‖φ‖ * (D : ℝ))))
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte]
    have h1 := eval_apply_abs_le_diam φ hD (w₁ i)
    have h2 := eval_apply_abs_le_diam φ hD (w₂ i)
    have hsub : |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))| ≤ 2 * (‖φ‖ * (D : ℝ)) :=
      (abs_sub _ _).trans (by linarith)
    calc τ i * |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))|
      _ ≤ τ i * (2 * (‖φ‖ * (D : ℝ))) := mul_le_mul_of_nonneg_left hsub (τ.nonneg i)
      _ = 2 * (‖φ‖ * (D : ℝ)) * τ i := by ring
  · simp [hi, mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (norm_nonneg φ) (Nat.cast_nonneg _)))
      (τ.nonneg i)]

theorem totalVarEvalProximity_nonneg {v₀ : V} (τ : WeightSeq) (φ : GraphEval G v₀)
    (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    0 ≤ totalVarEvalProximity τ φ w₁ w₂ A := by
  classical
  rw [totalVarEvalProximity_def]
  exact tsum_nonneg fun i ↦ by
    by_cases hi : i ∈ A <;> simp [hi, mul_nonneg, τ.nonneg i, abs_nonneg]

@[simp]
theorem totalVarEvalProximity_self {v₀ : V} (τ : WeightSeq) (φ : GraphEval G v₀)
    (w : GraphWalk G) (A : Set ℕ) :
    totalVarEvalProximity τ φ w w A = 0 := by
  classical
  simp [totalVarEvalProximity_def]

theorem totalVarEvalProximity_le_norm_mul_seqGraphDist {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (φ : GraphEval G v₀)
    (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    totalVarEvalProximity τ φ w₁ w₂ A ≤
      ‖φ‖ * seqGraphDist G τ (walkRestrict v₀ w₁ A) (walkRestrict v₀ w₂ A) := by
  classical
  rw [totalVarEvalProximity_def, seqGraphDist_walkRestrict_eq, ← tsum_mul_left]
  refine (summable_totalVarEvalProximity_term τ hD φ w₁ w₂ A).tsum_le_tsum (fun i ↦ ?_)
    (Summable.of_nonneg_of_le
      (fun i ↦ by by_cases hi : i ∈ A <;>
        simp [hi, mul_nonneg, norm_nonneg φ, τ.nonneg i, Nat.cast_nonneg])
      (fun i ↦ by
        by_cases hi : i ∈ A
        · simp only [hi, ↓reduceIte]
          calc ‖φ‖ * (τ i * (G.dist (w₁ i) (w₂ i) : ℝ))
            _ ≤ ‖φ‖ * (τ i * (D : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (by exact_mod_cast hD (w₁ i) (w₂ i)) (τ.nonneg i))
                (norm_nonneg φ)
            _ = ‖φ‖ * (D : ℝ) * τ i := by ring
        · simp [hi, mul_nonneg (mul_nonneg (norm_nonneg φ) (Nat.cast_nonneg D)) (τ.nonneg i)])
      (τ.summable.mul_left (‖φ‖ * (D : ℝ))))
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte]
    calc τ i * |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))|
      _ ≤ τ i * (‖φ‖ * (G.dist (w₁ i) (w₂ i) : ℝ)) :=
        mul_le_mul_of_nonneg_left (eval_apply_abs_sub_le φ (w₁ i) (w₂ i)) (τ.nonneg i)
      _ = ‖φ‖ * (τ i * (G.dist (w₁ i) (w₂ i) : ℝ)) := by ring
  · simp [hi]

theorem totalVarEvalProximity_le_norm_mul_walkDist {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (φ : GraphEval G v₀)
    (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    totalVarEvalProximity τ φ w₁ w₂ A ≤ ‖φ‖ * walkDist τ w₁ w₂ :=
  (totalVarEvalProximity_le_norm_mul_seqGraphDist τ hD φ w₁ w₂ A).trans
    (mul_le_mul_of_nonneg_left (seqGraphDist_walkRestrict_le_walkDist τ hD v₀ w₁ w₂ A)
      (norm_nonneg φ))

theorem totalVarEvalProximity_convex {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (w₁ w₂ : GraphWalk G) (A : Set ℕ)
    (φ₁ φ₂ : GraphEval G v₀) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    totalVarEvalProximity τ (a • φ₁ + b • φ₂) w₁ w₂ A ≤
      a * totalVarEvalProximity τ φ₁ w₁ w₂ A + b * totalVarEvalProximity τ φ₂ w₁ w₂ A := by
  classical
  rw [totalVarEvalProximity_def, totalVarEvalProximity_def, totalVarEvalProximity_def,
    ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_totalVarEvalProximity_term τ hD φ₁ w₁ w₂ A).mul_left a).tsum_add
      ((summable_totalVarEvalProximity_term τ hD φ₂ w₁ w₂ A).mul_left b)]
  refine (summable_totalVarEvalProximity_term τ hD (a • φ₁ + b • φ₂) w₁ w₂ A).tsum_le_tsum
    (fun i ↦ ?_)
    (((summable_totalVarEvalProximity_term τ hD φ₁ w₁ w₂ A).mul_left a).add
      ((summable_totalVarEvalProximity_term τ hD φ₂ w₁ w₂ A).mul_left b))
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte, LipZeroMap.add_apply, LipZeroMap.smul_apply]
    have habs :
        |(a * φ₁ (.ofVert (w₁ i)) + b * φ₂ (.ofVert (w₁ i))) -
          (a * φ₁ (.ofVert (w₂ i)) + b * φ₂ (.ofVert (w₂ i)))| ≤
        a * |φ₁ (.ofVert (w₁ i)) - φ₁ (.ofVert (w₂ i))| +
          b * |φ₂ (.ofVert (w₁ i)) - φ₂ (.ofVert (w₂ i))| := by
      have heq :
          (a * φ₁ (.ofVert (w₁ i)) + b * φ₂ (.ofVert (w₁ i))) -
            (a * φ₁ (.ofVert (w₂ i)) + b * φ₂ (.ofVert (w₂ i))) =
          a * (φ₁ (.ofVert (w₁ i)) - φ₁ (.ofVert (w₂ i))) +
            b * (φ₂ (.ofVert (w₁ i)) - φ₂ (.ofVert (w₂ i))) := by ring
      rw [heq]
      calc |a * (φ₁ (.ofVert (w₁ i)) - φ₁ (.ofVert (w₂ i))) +
            b * (φ₂ (.ofVert (w₁ i)) - φ₂ (.ofVert (w₂ i)))|
        _ ≤ |a * (φ₁ (.ofVert (w₁ i)) - φ₁ (.ofVert (w₂ i)))| +
              |b * (φ₂ (.ofVert (w₁ i)) - φ₂ (.ofVert (w₂ i)))| := abs_add_le _ _
        _ = a * |φ₁ (.ofVert (w₁ i)) - φ₁ (.ofVert (w₂ i))| +
              b * |φ₂ (.ofVert (w₁ i)) - φ₂ (.ofVert (w₂ i))| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    calc τ i * |(a * φ₁ (.ofVert (w₁ i)) + b * φ₂ (.ofVert (w₁ i))) -
          (a * φ₁ (.ofVert (w₂ i)) + b * φ₂ (.ofVert (w₂ i)))|
      _ ≤ τ i * (a * |φ₁ (.ofVert (w₁ i)) - φ₁ (.ofVert (w₂ i))| +
            b * |φ₂ (.ofVert (w₁ i)) - φ₂ (.ofVert (w₂ i))|) :=
        mul_le_mul_of_nonneg_left habs (τ.nonneg i)
      _ = a * (τ i * |φ₁ (.ofVert (w₁ i)) - φ₁ (.ofVert (w₂ i))|) +
            b * (τ i * |φ₂ (.ofVert (w₁ i)) - φ₂ (.ofVert (w₂ i))|) := by ring
  · simp [hi]

theorem continuousOn_closedBall_totalVarEvalProximity {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    @ContinuousOn (GraphEval G v₀) ℝ (walkPointwiseTopology τ v₀) _
      (fun φ ↦ totalVarEvalProximity τ φ w₁ w₂ A)
      (Metric.closedBall (0 : GraphEval G v₀) 1) := by
  classical
  let tP := walkPointwiseTopology (G := G) τ v₀
  let _ : TopologicalSpace (GraphEval G v₀) := tP
  have hunif := tendstoUniformlyOn_tsum
    (f := fun (i : ℕ) (φ : GraphEval G v₀) ↦
      if i ∈ A then τ i * |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))| else 0)
    (u := fun i : ℕ ↦ 2 * (D : ℝ) * τ i)
    (s := Metric.closedBall (0 : GraphEval G v₀) 1)
    (τ.summable.mul_left (2 * (D : ℝ))) fun i φ hφ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hφ
      by_cases hi : i ∈ A
      · simp only [hi, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_nonneg (τ.nonneg i), abs_abs]
        have h1 : |φ (.ofVert (w₁ i))| ≤ (D : ℝ) :=
          (eval_apply_abs_le_diam φ hD (w₁ i)).trans
            ((mul_le_mul_of_nonneg_right hφ (Nat.cast_nonneg D)).trans_eq (one_mul _))
        have h2 : |φ (.ofVert (w₂ i))| ≤ (D : ℝ) :=
          (eval_apply_abs_le_diam φ hD (w₂ i)).trans
            ((mul_le_mul_of_nonneg_right hφ (Nat.cast_nonneg D)).trans_eq (one_mul _))
        have hsub : |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))| ≤ 2 * (D : ℝ) :=
          (abs_sub _ _).trans (by linarith)
        calc τ i * |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))|
          _ ≤ τ i * (2 * (D : ℝ)) := mul_le_mul_of_nonneg_left hsub (τ.nonneg i)
          _ = 2 * (D : ℝ) * τ i := by ring
      · simp [hi, mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg D)) (τ.nonneg i)]
  have hunif' : TendstoUniformlyOn
      (fun (s : Finset ℕ) (φ : GraphEval G v₀) ↦
        ∑ i ∈ s, if i ∈ A then τ i * |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))| else 0)
      (fun φ ↦ totalVarEvalProximity τ φ w₁ w₂ A) atTop
      (Metric.closedBall (0 : GraphEval G v₀) 1) := by
    simpa only [totalVarEvalProximity_def] using hunif
  refine hunif'.continuousOn (Filter.Frequently.of_forall fun t ↦ ?_)
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  let B := Metric.closedBall (0 : GraphEval G v₀) 1
  change @Continuous ↥B ℝ (@TopologicalSpace.induced ↥B (GraphEval G v₀) Subtype.val tP) _
    fun y : ↥B ↦
      ∑ i ∈ t, if i ∈ A then τ i * |y.1 (.ofVert (w₁ i)) - y.1 (.ofVert (w₂ i))| else 0
  let g : GraphEval G v₀ → (GraphWalk G × GraphWalk G × Set ℕ → ℝ) :=
    fun φ p ↦ walkDiffPairingSet τ v₀ p.1 p.2.1 p.2.2 φ
  have hg_cont : @Continuous (GraphEval G v₀) (GraphWalk G × GraphWalk G × Set ℕ → ℝ)
      tP Pi.topologicalSpace g :=
    (show tP = TopologicalSpace.induced g Pi.topologicalSpace from walkPointwiseTopology_def τ v₀) ▸
      @continuous_induced_dom _ _ g Pi.topologicalSpace
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hcoord : @Continuous (GraphEval G v₀) ℝ tP _
        (fun φ : GraphEval G v₀ ↦ φ (.ofVert (w₁ a)) - φ (.ofVert (w₂ a))) := by
      have heq : (fun φ : GraphEval G v₀ ↦ φ (.ofVert (w₁ a)) - φ (.ofVert (w₂ a))) =
          fun φ ↦ g φ (GraphWalk.const (w₁ a), GraphWalk.const (w₂ a), Set.univ) := by
        ext φ; dsimp only [g]
        rw [walkDiffPairingSet_univ τ hD, walkDiffPairing_eq_tsum τ hD]
        simp [tsum_mul_right, τ.tsum_eq_one]
      rw [heq]
      exact (@continuous_apply (GraphWalk G × GraphWalk G × Set ℕ) (fun _ ↦ ℝ) _
        (GraphWalk.const (w₁ a), GraphWalk.const (w₂ a), Set.univ)).comp hg_cont
    have hterm : @Continuous ↥B ℝ (@TopologicalSpace.induced ↥B (GraphEval G v₀) Subtype.val tP) _
        (fun y : ↥B ↦ if a ∈ A then τ a * |y.1 (.ofVert (w₁ a)) -
          y.1 (.ofVert (w₂ a))| else 0) := by
      by_cases hi : a ∈ A
      · simp only [hi, ↓reduceIte]
        exact continuous_const.mul (hcoord.comp continuous_subtype_val).abs
      · simp only [hi, ↓reduceIte]; exact continuous_const
    have hsum_eq : (fun y : ↥B ↦
        ∑ i ∈ insert a s, if i ∈ A then τ i * |y.1 (.ofVert (w₁ i)) -
          y.1 (.ofVert (w₂ i))| else 0) =
        fun y : ↥B ↦ (if a ∈ A then τ a * |y.1 (.ofVert (w₁ a)) - y.1 (.ofVert (w₂ a))| else 0) +
          ∑ i ∈ s, if i ∈ A then τ i * |y.1 (.ofVert (w₁ i)) - y.1 (.ofVert (w₂ i))| else 0 := by
      ext y; exact Finset.sum_insert ha
    rw [hsum_eq]; exact hterm.add ih

/-! #### Lemma 4.4: Outer vs. Inner Absolute Value -/

/-- The outer-absolute-value evaluation expression
$|\langle w_1(A) \circleddash w_2(A), \varphi \rangle|$ written in Lemma 4.4 (`\label{stdmeasure}`,
line 720) of `arXiv:2508.19709v1`. -/
noncomputable def outerEvalProximity (τ : WeightSeq) (v₀ : V) (φ : GraphEval G v₀)
    (w₁ w₂ : GraphWalk G) (A : Set ℕ) : ℝ :=
  |walkDiffPairingSet τ v₀ w₁ w₂ A φ|

theorem outerEvalProximity_def (τ : WeightSeq) (v₀ : V) (φ : GraphEval G v₀)
    (w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    outerEvalProximity τ v₀ φ w₁ w₂ A = |walkDiffPairingSet τ v₀ w₁ w₂ A φ| := by
  unfold outerEvalProximity; rfl

/-- **Erratum (`\label{stdmeasure}`, Lemma 4.4, line 720)**: on $K_2$
(`SimpleGraph (Fin 2)` with `⊤`), $|\langle w_1(A) \circleddash w_2(A), \varphi \rangle|$ fails
finite additivity whenever $\varphi(w_1(i)) - \varphi(w_2(i))$ changes sign across $A$. -/
theorem errata_outer_eval_proximity_not_additive :
    ∃ (hconn : Fact (⊤ : SimpleGraph (Fin 2)).Connected)
      (φ : @GraphEval (Fin 2) ⊤ hconn (0 : Fin 2))
      (w₁ w₂ : GraphWalk (⊤ : SimpleGraph (Fin 2)))
      (A B : Set ℕ),
      Disjoint A B ∧
      @outerEvalProximity (Fin 2) ⊤ hconn
          WeightSeq.geometricTwo (0 : Fin 2) φ w₁ w₂ (A ∪ B) ≠
        @outerEvalProximity (Fin 2) ⊤ hconn
            WeightSeq.geometricTwo (0 : Fin 2) φ w₁ w₂ A +
          @outerEvalProximity (Fin 2) ⊤ hconn
              WeightSeq.geometricTwo (0 : Fin 2) φ w₁ w₂ B := by
  have : Fact (⊤ : SimpleGraph (Fin 2)).Connected := ⟨SimpleGraph.connected_top⟩
  have hd01 : (⊤ : SimpleGraph (Fin 2)).dist 0 1 = 1 :=
    (⊤ : SimpleGraph (Fin 2)).dist_eq_one_iff_adj.mpr (by decide)
  have hd10 : (⊤ : SimpleGraph (Fin 2)).dist 1 0 = 1 :=
    (⊤ : SimpleGraph (Fin 2)).dist_eq_one_iff_adj.mpr (by decide)
  let φ : GraphEval (⊤ : SimpleGraph (Fin 2)) (0 : Fin 2) :=
    LipZeroMap.mkOfIsLipschitz
      (fun x : (⊤ : SimpleGraph (Fin 2)).WithGraphDist ↦ if x.toVert = 0 then (0 : ℝ) else 1)
      (Metric.isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun x y ↦ by
        rcases x with ⟨x⟩; rcases y with ⟨y⟩
        fin_cases x <;> fin_cases y <;>
          (rw [Real.dist_eq, @SimpleGraph.dist_withGraphDist (Fin 2) ⊤ this,
             SimpleGraph.realDist_def]
           norm_num [hd01, hd10])⟩)
      rfl
  let w₁ : GraphWalk (⊤ : SimpleGraph (Fin 2)) :=
    GraphWalk.ofDistSuccLeOne (fun i ↦ if i = 1 then 1 else 0) fun i ↦ by
      rcases eq_or_ne i 0 with rfl | h0
      · simp [hd01]
      · rcases eq_or_ne i 1 with rfl | h1
        · simp [hd10]
        · have hi1 : i + 1 ≠ 1 := by omega
          simp [h0, h1]
  let w₂ : GraphWalk (⊤ : SimpleGraph (Fin 2)) :=
    GraphWalk.ofDistSuccLeOne (fun i ↦ if i = 0 then 1 else 0) fun i ↦ by
      rcases eq_or_ne i 0 with rfl | h0
      · simp [hd10]
      · have hi1 : i + 1 ≠ 0 := by omega
        simp [h0]
  refine ⟨this, φ, w₁, w₂, {0}, {1}, by simp, ?_⟩
  have hAB : outerEvalProximity WeightSeq.geometricTwo (0 : Fin 2) φ w₁ w₂ ({0} ∪ {1}) = 1 / 4 := by
    rw [outerEvalProximity_def, walkDiffPairingSet_def]
    have hinner :
        (∑' i : ℕ, WeightSeq.geometricTwo i *
          (φ (.ofVert (walkRestrict (0 : Fin 2) w₁ ({0} ∪ {1}) i)) -
           φ (.ofVert (walkRestrict (0 : Fin 2) w₂ ({0} ∪ {1}) i)))) = -(1 / 4) := by
      refine (tsum_eq_sum (s := Finset.range 2) fun i hi ↦ ?_).trans ?_
      · simp only [Finset.mem_range, not_lt] at hi
        have hnot : i ∉ ({0} ∪ {1} : Set ℕ) := by simp only [mem_union, mem_singleton_iff]; omega
        rw [walkRestrict_of_notMem _ hnot, walkRestrict_of_notMem _ hnot, sub_self, mul_zero]
      · rw [Finset.sum_range_succ, Finset.sum_range_one]
        have h0in : (0 : ℕ) ∈ ({0} ∪ {1} : Set ℕ) := Or.inl rfl
        have h1in : (1 : ℕ) ∈ ({0} ∪ {1} : Set ℕ) := Or.inr rfl
        rw [walkRestrict_of_mem _ h0in, walkRestrict_of_mem _ h1in,
          walkRestrict_of_mem _ h0in, walkRestrict_of_mem _ h1in]
        simp [φ, w₁, w₂, WeightSeq.geometricTwo_apply]
        norm_num
    rw [hinner]; norm_num
  have hA : outerEvalProximity WeightSeq.geometricTwo (0 : Fin 2) φ w₁ w₂ {0} = 1 / 2 := by
    rw [outerEvalProximity_def, walkDiffPairingSet_def]
    have hinner :
        (∑' i : ℕ, WeightSeq.geometricTwo i *
          (φ (.ofVert (walkRestrict (0 : Fin 2) w₁ {0} i)) -
           φ (.ofVert (walkRestrict (0 : Fin 2) w₂ {0} i)))) = -(1 / 2) := by
      refine (tsum_eq_sum (s := {0}) fun i hi ↦ ?_).trans ?_
      · simp only [Finset.mem_singleton] at hi
        have hnot : i ∉ ({0} : Set ℕ) := by simp [hi]
        rw [walkRestrict_of_notMem _ hnot, walkRestrict_of_notMem _ hnot, sub_self, mul_zero]
      · rw [Finset.sum_singleton, walkRestrict_of_mem _ (rfl : (0 : ℕ) ∈ ({0} : Set ℕ)),
          walkRestrict_of_mem _ (rfl : (0 : ℕ) ∈ ({0} : Set ℕ))]
        simp [φ, w₁, w₂, WeightSeq.geometricTwo_apply]
    rw [hinner]; norm_num
  have hB : outerEvalProximity WeightSeq.geometricTwo (0 : Fin 2) φ w₁ w₂ {1} = 1 / 4 := by
    rw [outerEvalProximity_def, walkDiffPairingSet_def]
    have hinner :
        (∑' i : ℕ, WeightSeq.geometricTwo i *
          (φ (.ofVert (walkRestrict (0 : Fin 2) w₁ {1} i)) -
           φ (.ofVert (walkRestrict (0 : Fin 2) w₂ {1} i)))) = 1 / 4 := by
      refine (tsum_eq_sum (s := {1}) fun i hi ↦ ?_).trans ?_
      · simp only [Finset.mem_singleton] at hi
        have hnot : i ∉ ({1} : Set ℕ) := by simp [hi]
        rw [walkRestrict_of_notMem _ hnot, walkRestrict_of_notMem _ hnot, sub_self, mul_zero]
      · rw [Finset.sum_singleton, walkRestrict_of_mem _ (rfl : (1 : ℕ) ∈ ({1} : Set ℕ)),
          walkRestrict_of_mem _ (rfl : (1 : ℕ) ∈ ({1} : Set ℕ))]
        simp [φ, w₁, w₂, WeightSeq.geometricTwo_apply]
        norm_num
    rw [hinner]; norm_num
  rw [hAB, hA, hB]; norm_num

private theorem abs_totalVarEvalProximity_sub_le {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (φ : GraphEval G v₀) (u₁ u₂ w₁ w₂ : GraphWalk G) (A : Set ℕ) :
    |totalVarEvalProximity τ φ u₁ u₂ A - totalVarEvalProximity τ φ w₁ w₂ A| ≤
      ‖φ‖ * (walkDist τ u₁ w₁ + walkDist τ u₂ w₂) := by
  classical
  rw [totalVarEvalProximity_def, totalVarEvalProximity_def,
    ← (summable_totalVarEvalProximity_term τ hD φ u₁ u₂ A).tsum_sub
      (summable_totalVarEvalProximity_term τ hD φ w₁ w₂ A),
    walkDist_def, walkDist_def,
    ← (summable_seqGraphDist τ hD u₁ w₁).tsum_add (summable_seqGraphDist τ hD u₂ w₂),
    ← tsum_mul_left]
  have hsub_sum := (summable_totalVarEvalProximity_term τ hD φ u₁ u₂ A).sub
    (summable_totalVarEvalProximity_term τ hD φ w₁ w₂ A)
  calc |∑' i : ℕ, ((if i ∈ A then τ i * |φ (.ofVert (u₁ i)) - φ (.ofVert (u₂ i))| else 0) -
        (if i ∈ A then τ i * |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))| else 0))|
    _ ≤ ∑' i : ℕ, ‖(if i ∈ A then τ i * |φ (.ofVert (u₁ i)) - φ (.ofVert (u₂ i))| else 0) -
          (if i ∈ A then τ i * |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))| else 0)‖ :=
      norm_tsum_le_tsum_norm hsub_sum.norm
    _ ≤ ∑' i : ℕ, ‖φ‖ * (τ i * (G.dist (u₁ i) (w₁ i) : ℝ) +
          τ i * (G.dist (u₂ i) (w₂ i) : ℝ)) := by
      refine hsub_sum.norm.tsum_le_tsum (fun i ↦ ?_)
        (((summable_seqGraphDist τ hD u₁ w₁).add
          (summable_seqGraphDist τ hD u₂ w₂)).mul_left ‖φ‖)
      by_cases hi : i ∈ A
      · simp only [hi, ↓reduceIte, Real.norm_eq_abs, ← mul_sub]
        rw [abs_mul, abs_of_nonneg (τ.nonneg i)]
        have habs :
            |(|φ (.ofVert (u₁ i)) - φ (.ofVert (u₂ i))| -
              |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))|)| ≤
            |φ (.ofVert (u₁ i)) - φ (.ofVert (w₁ i))| +
              |φ (.ofVert (u₂ i)) - φ (.ofVert (w₂ i))| := by
          have h1 :
              |(|φ (.ofVert (u₁ i)) - φ (.ofVert (u₂ i))| -
                |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))|)| ≤
              |(φ (.ofVert (u₁ i)) - φ (.ofVert (u₂ i))) -
                (φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i)))| := by
            rw [abs_le]
            refine ⟨?_, abs_sub_abs_le_abs_sub _ _⟩
            linarith [abs_sub_abs_le_abs_sub
                (φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i)))
                (φ (.ofVert (u₁ i)) - φ (.ofVert (u₂ i))),
              abs_sub_comm (φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i)))
                (φ (.ofVert (u₁ i)) - φ (.ofVert (u₂ i)))]
          calc |(|φ (.ofVert (u₁ i)) - φ (.ofVert (u₂ i))| -
                |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))|)|
            _ ≤ |(φ (.ofVert (u₁ i)) - φ (.ofVert (u₂ i))) -
                  (φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i)))| := h1
            _ = |(φ (.ofVert (u₁ i)) - φ (.ofVert (w₁ i))) -
                  (φ (.ofVert (u₂ i)) - φ (.ofVert (w₂ i)))| := by ring_nf
            _ ≤ |φ (.ofVert (u₁ i)) - φ (.ofVert (w₁ i))| +
                  |φ (.ofVert (u₂ i)) - φ (.ofVert (w₂ i))| := abs_sub _ _
        calc τ i * |(|φ (.ofVert (u₁ i)) - φ (.ofVert (u₂ i))| -
              |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))|)|
          _ ≤ τ i * (|φ (.ofVert (u₁ i)) - φ (.ofVert (w₁ i))| +
                |φ (.ofVert (u₂ i)) - φ (.ofVert (w₂ i))|) :=
            mul_le_mul_of_nonneg_left habs (τ.nonneg i)
          _ ≤ τ i * (‖φ‖ * (G.dist (u₁ i) (w₁ i) : ℝ) +
                ‖φ‖ * (G.dist (u₂ i) (w₂ i) : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (eval_apply_abs_sub_le φ _ _) (eval_apply_abs_sub_le φ _ _))
              (τ.nonneg i)
          _ = ‖φ‖ * (τ i * (G.dist (u₁ i) (w₁ i) : ℝ) +
                τ i * (G.dist (u₂ i) (w₂ i) : ℝ)) := by ring
      · simp only [hi, ↓reduceIte, sub_self, norm_zero]
        exact mul_nonneg (norm_nonneg φ) (add_nonneg
          (mul_nonneg (τ.nonneg i) (Nat.cast_nonneg _))
          (mul_nonneg (τ.nonneg i) (Nat.cast_nonneg _)))

/-- **Lemma 4.4 (repaired, line 720)**: for every $\varphi \in E(G)$ and
every sub-$\sigma$-algebra `m₀ : MeasurableSpace ℕ`, the total-variation evaluation function
$P_\varphi(w_1, w_2, A) = \sum_{i \in A} \tau_i |\varphi(w_1(i)) - \varphi(w_2(i))|$
is a proximity on `m₀` that is finitely and countably additive. -/
theorem totalVarEvalProximity_isProximity_and_countablyAdditive (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) {v₀ : V} (m₀ : MeasurableSpace ℕ) (φ : GraphEval G v₀) :
    IsProximity τ hD v₀ m₀ (totalVarEvalProximity τ φ) ∧
    IsAdditiveProximity m₀ (totalVarEvalProximity τ φ) ∧
    (∀ (w₁ w₂ : GraphWalk G) (A : ℕ → Set ℕ),
      (∀ n : ℕ, MeasurableSet[m₀] (A n)) →
      Pairwise (Disjoint on A) →
      totalVarEvalProximity τ φ w₁ w₂ (⋃ n : ℕ, A n) =
        ∑' n : ℕ, totalVarEvalProximity τ φ w₁ w₂ (A n)) := by
  classical
  have hprox : IsProximity τ hD v₀ m₀ (totalVarEvalProximity τ φ) := by
    refine fun A _ ↦ ⟨fun w₁ w₂ u₁ u₂ hw₁ hw₂ ↦ ?_, ?_, fun w ↦ totalVarEvalProximity_self τ φ w A⟩
    · rw [totalVarEvalProximity_def, totalVarEvalProximity_def]
      congr 1 with i
      by_cases hi : i ∈ A
      · have h1 : w₁ i = u₁ i := by simpa [walkRestrict_of_mem _ hi] using congrFun hw₁ i
        have h2 : w₂ i = u₂ i := by simpa [walkRestrict_of_mem _ hi] using congrFun hw₂ i
        simp [hi, h1, h2]
      · simp [hi]
    · let _ : MetricSpace (GraphWalk G) := walkMetricSpace τ hD
      refine Metric.continuous_iff.mpr fun ⟨w₁, w₂⟩ ε hε ↦ ?_
      by_cases hφ0 : ‖φ‖ = 0
      · refine ⟨1, zero_lt_one, fun ⟨u₁, u₂⟩ _ ↦ ?_⟩
        dsimp only; rw [Real.dist_eq]
        have h0a : totalVarEvalProximity τ φ u₁ u₂ A = 0 := le_antisymm
          (by simpa [hφ0] using totalVarEvalProximity_le_norm_mul_walkDist τ hD φ u₁ u₂ A)
          (totalVarEvalProximity_nonneg τ φ u₁ u₂ A)
        have h0b : totalVarEvalProximity τ φ w₁ w₂ A = 0 := le_antisymm
          (by simpa [hφ0] using totalVarEvalProximity_le_norm_mul_walkDist τ hD φ w₁ w₂ A)
          (totalVarEvalProximity_nonneg τ φ w₁ w₂ A)
        simpa [h0a, h0b] using hε
      · have hφ_pos : 0 < ‖φ‖ := lt_of_le_of_ne (norm_nonneg φ) (Ne.symm hφ0)
        refine ⟨ε / (2 * ‖φ‖), div_pos hε (by positivity), fun ⟨u₁, u₂⟩ hdist ↦ ?_⟩
        dsimp only
        have hd1 : walkDist τ u₁ w₁ < ε / (2 * ‖φ‖) := by
          simpa only [walkMetricSpace_dist] using (le_max_left _ _).trans_lt hdist
        have hd2 : walkDist τ u₂ w₂ < ε / (2 * ‖φ‖) := by
          simpa only [walkMetricSpace_dist] using (le_max_right _ _).trans_lt hdist
        rw [Real.dist_eq]
        calc |totalVarEvalProximity τ φ u₁ u₂ A - totalVarEvalProximity τ φ w₁ w₂ A|
          _ ≤ ‖φ‖ * (walkDist τ u₁ w₁ + walkDist τ u₂ w₂) :=
            abs_totalVarEvalProximity_sub_le τ hD φ u₁ u₂ w₁ w₂ A
          _ < ‖φ‖ * (ε / (2 * ‖φ‖) + ε / (2 * ‖φ‖)) :=
            mul_lt_mul_of_pos_left (add_lt_add hd1 hd2) hφ_pos
          _ = ε := by field_simp [ne_of_gt hφ_pos]; ring
  have hadd : IsAdditiveProximity m₀ (totalVarEvalProximity τ φ) := by
    intro w₁ w₂ A B _ _ hdisj
    rw [totalVarEvalProximity_def, totalVarEvalProximity_def, totalVarEvalProximity_def,
      ← (summable_totalVarEvalProximity_term τ hD φ w₁ w₂ A).tsum_add
        (summable_totalVarEvalProximity_term τ hD φ w₁ w₂ B)]
    congr 1 with i
    by_cases hiA : i ∈ A
    · have hiB : i ∉ B := Set.disjoint_left.mp hdisj hiA
      simp [hiA, hiB]
    · by_cases hiB : i ∈ B <;> simp [hiA, hiB]
  refine ⟨hprox, hadd, fun w₁ w₂ A hA_meas hdisj ↦ ?_⟩
  let M : ℕ → ℝ := fun i ↦ 2 * (‖φ‖ * (D : ℝ)) * τ i
  have hM_nonneg : ∀ i : ℕ, 0 ≤ M i := fun i ↦
    mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (norm_nonneg φ) (Nat.cast_nonneg D)))
      (τ.nonneg i)
  have hM_sum : Summable M := τ.summable.mul_left (2 * (‖φ‖ * (D : ℝ)))
  have hdom : ∀ B : Set ℕ, MeasurableSet[m₀] B →
      |totalVarEvalProximity τ φ w₁ w₂ B| ≤ ∑' i : ℕ, if i ∈ B then M i else 0 := by
    intro B _
    rw [abs_of_nonneg (totalVarEvalProximity_nonneg τ φ w₁ w₂ B), totalVarEvalProximity_def]
    refine (summable_totalVarEvalProximity_term τ hD φ w₁ w₂ B).tsum_le_tsum (fun i ↦ ?_)
      (Summable.of_nonneg_of_le
        (fun i ↦ by by_cases hi : i ∈ B <;> simp [hi, hM_nonneg i])
        (fun i ↦ by by_cases hi : i ∈ B <;> simp [hi, hM_nonneg i]) hM_sum)
    by_cases hi : i ∈ B
    · simp only [hi, ↓reduceIte, M]
      have h1 := eval_apply_abs_le_diam φ hD (w₁ i)
      have h2 := eval_apply_abs_le_diam φ hD (w₂ i)
      have hsub : |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))| ≤ 2 * (‖φ‖ * (D : ℝ)) :=
        (abs_sub _ _).trans (by linarith)
      calc τ i * |φ (.ofVert (w₁ i)) - φ (.ofVert (w₂ i))|
        _ ≤ τ i * (2 * (‖φ‖ * (D : ℝ))) := mul_le_mul_of_nonneg_left hsub (τ.nonneg i)
        _ = 2 * (‖φ‖ * (D : ℝ)) * τ i := by ring
    · simp [hi]
  exact setFun_tsum_iUnion (m₀ := m₀)
    (fun B₁ B₂ hB₁ hB₂ hdisjB ↦ hadd w₁ w₂ B₁ B₂ hB₁ hB₂ hdisjB)
    hM_nonneg hM_sum hdom A hA_meas hdisj

/-- **1-concavity (Lemma 4.3, lines 640–644 and 688–692)**:
there exists $K > 0$ such that for every finite sequence
$(w^1_1, w^2_1, A_1), \dots, (w^1_n, w^2_n, A_n)$ with $A_k \in \Sigma_0$,
$\sum_{k=1}^n P(w^1_k, w^2_k, A_k) \le
K \sup_{\varphi \in B_{E(G)}} \sum_{k=1}^n \nu_\varphi(w^1_k, w^2_k, A_k)$. -/
@[expose]
def IsOneConcaveProximity (τ : WeightSeq) (v₀ : V) (m₀ : MeasurableSpace ℕ)
    (P : GraphWalk G → GraphWalk G → Set ℕ → ℝ) (K : ℝ) : Prop :=
  0 < K ∧
  ∀ (n : ℕ) (w₁ w₂ : Fin n → GraphWalk G) (A : Fin n → Set ℕ),
    (∀ k : Fin n, MeasurableSet[m₀] (A k)) →
    (∑ k : Fin n, P (w₁ k) (w₂ k) (A k)) ≤
      K * sSup { r : ℝ | ∃ φ : GraphEval G v₀, ‖φ‖ ≤ 1 ∧
        r = ∑ k : Fin n, totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k) }

theorem bddAbove_fin_totalVar_sum {v₀ : V} (τ : WeightSeq) {D : ℕ}
    (hD : IsGraphBounded G D) (n : ℕ)
    (w₁ w₂ : Fin n → GraphWalk G) (A : Fin n → Set ℕ) :
    BddAbove { r : ℝ | ∃ φ : GraphEval G v₀, ‖φ‖ ≤ 1 ∧
      r = ∑ k : Fin n, totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k) } := by
  refine ⟨∑ k : Fin n, walkDist τ (w₁ k) (w₂ k), ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hwd : 0 ≤ walkDist τ (w₁ k) (w₂ k) := by
    rw [walkDist_def]
    exact tsum_nonneg fun i ↦ mul_nonneg (τ.nonneg i) (Nat.cast_nonneg _)
  calc totalVarEvalProximity τ φ (w₁ k) (w₂ k) (A k)
    _ ≤ ‖φ‖ * walkDist τ (w₁ k) (w₂ k) := totalVarEvalProximity_le_norm_mul_walkDist τ hD φ _ _ _
    _ ≤ 1 * walkDist τ (w₁ k) (w₂ k) := mul_le_mul_of_nonneg_right hφ hwd
    _ = walkDist τ (w₁ k) (w₂ k) := one_mul _

end TotalVarAndOneConcave

end Papers.arxiv_2508_19709
