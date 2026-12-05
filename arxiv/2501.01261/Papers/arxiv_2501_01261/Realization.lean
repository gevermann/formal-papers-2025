module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Maslyuchenko, Anastasiia Lianha,
   "On stable pairs of Hahn and extremal sections of separately continuous functions on the
   products with a scattered multiplier", arXiv:2501.01261, https://arxiv.org/abs/2501.01261v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Semicontinuity.KatetovTong
public import Papers.arxiv_2501_01261.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.PerfectlyNormal

/-!
# Realization of Stable Pairs as Extremal Sections

This module formalizes Sections 5–8 of Maslyuchenko and Lianha (`arXiv:2501.01261`), establishing
that every stable pair of Hahn $(g, h)$ on an arbitrary topological space $X$ can be realized as the
minimal and maximal sections $(\wedge_f, \vee_f)$ of a separately continuous function
$f : X \to Y \to \overline{\mathbb{R}}$ whenever $Y$ is an infinite completely regular $T_1$
space.

## Main declarations

- `Papers.arxiv_2501_01261.exists_pairwise_disjoint_closure_open_seq`: existence of a sequence
  of nonempty open subsets inside an infinite open set in a regular $T_1$ space whose closures are
  pairwise disjoint.
- `Papers.arxiv_2501_01261.exists_pairwise_disjoint_infinite_open_seq`: partition of an infinite
  regular $T_1$ space into a sequence of pairwise disjoint infinite open subsets.
- `Papers.arxiv_2501_01261.continuous_tsum_of_disjoint_closure_support`: continuity of the
  pointwise sum of continuous functions supported in open sets with pairwise disjoint closures whose
  suprema tend to $0$.
- `Papers.arxiv_2501_01261.exists_continuous_Icc_neg_one_one_seq`: construction of a continuous
  function $\beta : Y \to [-1, 1]$ supported in an infinite open set $G$ taking values
  $\pm 1 / (k + 1)$ along a sequence in $G$.
- `Papers.arxiv_2501_01261.exists_isSeparatelyContinuous_support_subset_eq_min_max`: realization
  of continuous functions $g \le 0 \le h$ outside a functionally closed set $A \subseteq X$ by a
  separately continuous function supported in $A^c \times G$.
- `Papers.arxiv_2501_01261.exists_isSeparatelyContinuous_minSection_maxSection_eq`: realization
  of an arbitrary stable pair of Hahn $(g, h)$ on $X$ as $(\wedge_f, \vee_f)$ for a separately
  continuous $f : X \to Y \to \overline{\mathbb{R}}$ when $Y$ is infinite completely regular $T_1$.

## Source correspondence

- `main.tex` (`arXiv:2501.01261`):
  - Section 5 (`\label{secCDSRS}`, lines 441–467):
    - Lemma 5.1: `exists_pairwise_disjoint_closure_open_seq`
    - Lemma 5.2: `exists_pairwise_disjoint_infinite_open_seq`
  - Section 6 (lines 473–509):
    - Lemma 6.1: `continuous_tsum_of_disjoint_closure_support`
    - Lemma 6.2: `exists_continuous_Icc_neg_one_one_seq`
  - Section 7 (lines 512–579):
    - Lemma 7.1: `exists_isSeparatelyContinuous_support_subset_eq_min_max`
  - Section 8 (`\label{secConstrWithGiwenPH}`, lines 585–694):
    - Theorem 8.1: `exists_isSeparatelyContinuous_minSection_maxSection_eq`

## Formalization Notes

None.
-/

public section

open Filter Function PaperLib.Topology Set Topology

namespace Papers.arxiv_2501_01261

section DisjointSequences

/-- **Lemma 5.1**: In a regular $T_1$ space $X$, every infinite open subset $G$
contains a sequence of nonempty open subsets $U_n \subseteq G$ whose closures are pairwise
disjoint. -/
theorem exists_pairwise_disjoint_closure_open_seq
    {X : Type*} [TopologicalSpace X] [T1Space X] [RegularSpace X]
    {G : Set X} (hGo : IsOpen G) (hGinf : G.Infinite) :
    ∃ U : ℕ → Set X,
      (∀ n, IsOpen (U n)) ∧
      (∀ n, (U n).Nonempty) ∧
      (∀ n, U n ⊆ G) ∧
      Pairwise (fun m n ↦ Disjoint (closure (U m)) (closure (U n))) := by
  by_cases hiso : ∀ x ∈ G, ∃ V, IsOpen V ∧ V ∩ G = {x}
  · have : Infinite G := hGinf.to_subtype
    let e : ℕ ↪ G := Infinite.natEmbedding G
    refine ⟨fun n ↦ {(e n : X)}, fun n ↦ ?_, fun n ↦ singleton_nonempty _, fun n ↦ ?_, ?_⟩
    · dsimp only
      obtain ⟨V, hVo, hVG⟩ := hiso (e n) (e n).2
      rw [← hVG]
      exact hVo.inter hGo
    · exact singleton_subset_iff.mpr (e n).2
    · intro m n hmn
      dsimp only
      rw [isClosed_singleton.closure_eq, isClosed_singleton.closure_eq, disjoint_singleton]
      exact fun h ↦ hmn (e.injective (Subtype.ext h))
  · push Not at hiso
    obtain ⟨x₀, hx₀G, hx₀⟩ := hiso
    have hnoniso : ∀ W : Set X, IsOpen W → x₀ ∈ W → ((W ∩ G) \ {x₀}).Nonempty := by
      intro W hWo hx₀W
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
      exact hx₀ W hWo (Subset.antisymm hempty (singleton_subset_iff.mpr ⟨hx₀W, hx₀G⟩))
    have hex_step : ∀ (n : ℕ) (prev : ℕ → Set X),
        (∀ k < n, x₀ ∉ closure (prev k)) →
        ∃ U_n : Set X, IsOpen U_n ∧ U_n.Nonempty ∧
          closure U_n ⊆ (G \ ⋃ k ∈ Finset.range n, closure (prev k)) \ {x₀} := by
      intro n prev hprev_x₀
      let W : Set X := G \ ⋃ k ∈ Finset.range n, closure (prev k)
      have hW_closed : IsClosed (⋃ k ∈ Finset.range n, closure (prev k)) :=
        (Finset.finite_toSet (Finset.range n)).isClosed_biUnion fun _ _ ↦ isClosed_closure
      have hWo : IsOpen W := hGo.sdiff hW_closed
      have hx₀W : x₀ ∈ W := by
        refine ⟨hx₀G, ?_⟩
        simp only [mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and]
        exact hprev_x₀
      have hWG : W ∩ G = W := inter_eq_left.mpr sdiff_subset
      obtain ⟨x_n, hx_n⟩ := hWG ▸ hnoniso W hWo hx₀W
      let V : Set X := W \ {x₀}
      have hVo : IsOpen V := hWo.sdiff isClosed_singleton
      obtain ⟨C, hC_nhds, hC_closed, hCV⟩ := exists_mem_nhds_isClosed_subset (hVo.mem_nhds hx_n)
      obtain ⟨U_n, hUC, hUo, hxU⟩ := mem_nhds_iff.mp hC_nhds
      have hcl_sub : closure U_n ⊆ V := (closure_minimal hUC hC_closed).trans hCV
      exact ⟨U_n, hUo, ⟨x_n, hxU⟩, hcl_sub⟩
    let step : (n : ℕ) →
        {f : ∀ k ≤ n, Set X //
          (∀ k (hk : k ≤ n), IsOpen (f k hk)) ∧
          (∀ k (hk : k ≤ n), (f k hk).Nonempty) ∧
          (∀ k (hk : k ≤ n), closure (f k hk) ⊆ G) ∧
          (∀ k (hk : k ≤ n), x₀ ∉ closure (f k hk)) ∧
          (∀ j (hj : j ≤ n) k (hk : k ≤ n), j ≠ k →
            Disjoint (closure (f j hj)) (closure (f k hk)))} :=
      Nat.rec
        (by
          let hex₀ := hex_step 0 (fun _ ↦ ∅) (fun _ hk ↦ (Nat.not_lt_zero _ hk).elim)
          let U₀ := hex₀.choose
          have hUo : IsOpen U₀ := hex₀.choose_spec.1
          have hUne : U₀.Nonempty := hex₀.choose_spec.2.1
          have hcl_sub : closure U₀ ⊆ (G \ ⋃ k ∈ Finset.range 0, closure ∅) \ {x₀} :=
            hex₀.choose_spec.2.2
          refine ⟨fun _ _ ↦ U₀, fun _ _ ↦ hUo, fun _ _ ↦ hUne,
            fun _ _ ↦ hcl_sub.trans (sdiff_subset.trans sdiff_subset),
            fun _ _ hx₀_cl ↦ (hcl_sub hx₀_cl).2 (mem_singleton x₀),
            fun j hj k hk hjk ↦ absurd (le_antisymm (Nat.le_zero.mp hj ▸ Nat.zero_le k)
              (Nat.le_zero.mp hk ▸ Nat.zero_le j)) hjk⟩)
        (fun n ih ↦ by
          let prev : ℕ → Set X :=
            fun k ↦ if hk : k < n + 1 then ih.1 k (Nat.lt_succ_iff.mp hk) else ∅
          have hprev_x₀ : ∀ k < n + 1, x₀ ∉ closure (prev k) := by
            intro k hk
            have hprev : prev k = ih.1 k (Nat.lt_succ_iff.mp hk) := dite_eq_left hk
            rw [hprev]
            exact ih.2.2.2.2.1 k (Nat.lt_succ_iff.mp hk)
          let hex := hex_step (n + 1) prev hprev_x₀
          let U_next := hex.choose
          have hUo : IsOpen U_next := hex.choose_spec.1
          have hUne : U_next.Nonempty := hex.choose_spec.2.1
          have hcl_sub :
              closure U_next ⊆ (G \ ⋃ k ∈ Finset.range (n + 1), closure (prev k)) \ {x₀} :=
            hex.choose_spec.2.2
          let f' : ∀ k ≤ n + 1, Set X := fun k hk ↦
            if hlt : k < n + 1 then ih.1 k (Nat.lt_succ_iff.mp hlt) else U_next
          have hf'_lt : ∀ k (hlt : k < n + 1) (hk : k ≤ n + 1),
              f' k hk = ih.1 k (Nat.lt_succ_iff.mp hlt) := fun k hlt hk ↦ dite_eq_left hlt
          have hf'_eq : ∀ (hk : n + 1 ≤ n + 1), f' (n + 1) hk = U_next := fun hk ↦
            dite_eq_right (lt_irrefl (n + 1))
          have hdisj_next : ∀ k (hlt : k < n + 1),
              Disjoint (closure U_next) (closure (ih.1 k (Nat.lt_succ_iff.mp hlt))) := by
            intro k hlt
            rw [Set.disjoint_left]
            intro z hz_next hz_k
            have hz_not : z ∉ ⋃ j ∈ Finset.range (n + 1), closure (prev j) := (hcl_sub hz_next).1.2
            have hprev : prev k = ih.1 k (Nat.lt_succ_iff.mp hlt) := dite_eq_left hlt
            refine hz_not (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hlt, ?_⟩)
            rwa [hprev]
          refine ⟨f',
            fun k hk ↦ by
              by_cases hlt : k < n + 1
              · rw [hf'_lt k hlt hk]; exact ih.2.1 k _
              · obtain rfl : k = n + 1 := le_antisymm hk (not_lt.mp hlt)
                rw [hf'_eq hk]; exact hUo,
            fun k hk ↦ by
              by_cases hlt : k < n + 1
              · rw [hf'_lt k hlt hk]; exact ih.2.2.1 k _
              · obtain rfl : k = n + 1 := le_antisymm hk (not_lt.mp hlt)
                rw [hf'_eq hk]; exact hUne,
            fun k hk ↦ by
              by_cases hlt : k < n + 1
              · rw [hf'_lt k hlt hk]; exact ih.2.2.2.1 k _
              · obtain rfl : k = n + 1 := le_antisymm hk (not_lt.mp hlt)
                rw [hf'_eq hk]; exact hcl_sub.trans (sdiff_subset.trans sdiff_subset),
            fun k hk ↦ by
              by_cases hlt : k < n + 1
              · rw [hf'_lt k hlt hk]; exact ih.2.2.2.2.1 k _
              · obtain rfl : k = n + 1 := le_antisymm hk (not_lt.mp hlt)
                rw [hf'_eq hk]; exact fun hx₀_cl ↦ (hcl_sub hx₀_cl).2 (mem_singleton x₀),
            fun j hj k hk hjk ↦ by
              by_cases hjlt : j < n + 1 <;> by_cases hklt : k < n + 1
              · rw [hf'_lt j hjlt hj, hf'_lt k hklt hk]
                exact ih.2.2.2.2.2 j _ k _ hjk
              · obtain rfl : k = n + 1 := le_antisymm hk (not_lt.mp hklt)
                rw [hf'_lt j hjlt hj, hf'_eq hk]
                exact (hdisj_next j hjlt).symm
              · obtain rfl : j = n + 1 := le_antisymm hj (not_lt.mp hjlt)
                rw [hf'_eq hj, hf'_lt k hklt hk]
                exact hdisj_next k hklt
              · obtain rfl : j = n + 1 := le_antisymm hj (not_lt.mp hjlt)
                obtain rfl : k = n + 1 := le_antisymm hk (not_lt.mp hklt)
                exact (hjk rfl).elim⟩)
    have hstep_succ : ∀ (k m : ℕ) (hlt : m < k + 1) (hle : m ≤ k + 1),
        (step (k + 1)).1 m hle = (step k).1 m (Nat.lt_succ_iff.mp hlt) :=
      fun k m hlt hle ↦ dite_eq_left hlt
    refine ⟨fun n ↦ (step n).1 n le_rfl,
      fun n ↦ (step n).2.1 n le_rfl,
      fun n ↦ (step n).2.2.1 n le_rfl,
      fun n ↦ subset_closure.trans ((step n).2.2.2.1 n le_rfl), ?_⟩
    intro m n hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hm_eq : (step n).1 m hlt.le = (step m).1 m le_rfl := by
        induction n, hlt using Nat.le_induction with
        | base => exact hstep_succ m m (Nat.lt_succ_self m) _
        | succ k hmk ih_k =>
          exact (hstep_succ k m (Nat.lt_succ_of_lt hmk) _).trans (ih_k (Nat.ne_of_lt hmk))
      have hdisj := (step n).2.2.2.2.2 m hlt.le n le_rfl hmn
      rwa [hm_eq] at hdisj
    · exact (hmn rfl).elim
    · have hn_eq : (step m).1 n hgt.le = (step n).1 n le_rfl := by
        induction m, hgt using Nat.le_induction with
        | base => exact hstep_succ n n (Nat.lt_succ_self n) _
        | succ k hnk ih_k =>
          exact (hstep_succ k n (Nat.lt_succ_of_lt hnk) _).trans (ih_k (Nat.ne_of_gt hnk))
      have hdisj := (step m).2.2.2.2.2 m le_rfl n hgt.le hmn
      rwa [hn_eq] at hdisj

/-- **Lemma 5.2**: Every infinite regular $T_1$ space $X$ admits a sequence of
pairwise disjoint infinite open subsets $G_n \subseteq X$. -/
theorem exists_pairwise_disjoint_infinite_open_seq
    {X : Type*} [TopologicalSpace X] [T1Space X] [RegularSpace X] [Infinite X] :
    ∃ G : ℕ → Set X,
      (∀ n, IsOpen (G n)) ∧
      (∀ n, (G n).Infinite) ∧
      Pairwise (Disjoint on G) := by
  obtain ⟨U, hUo, hUne, _, hUcl_disj⟩ :=
    exists_pairwise_disjoint_closure_open_seq isOpen_univ (Set.infinite_univ (α := X))
  have hUdisj : Pairwise (Disjoint on U) := fun m n hmn ↦
    (hUcl_disj hmn).mono subset_closure subset_closure
  let G : ℕ → Set X := fun k ↦ ⋃ m : ℕ, U (Nat.pair k m)
  refine ⟨G, fun k ↦ isOpen_iUnion fun m ↦ hUo _, fun k ↦ ?_, fun k₁ k₂ hk ↦ ?_⟩
  · let y : ℕ → X := fun m ↦ (hUne (Nat.pair k m)).some
    have hy_mem : ∀ m, y m ∈ G k := fun m ↦
      mem_iUnion.mpr ⟨m, (hUne (Nat.pair k m)).some_mem⟩
    have hy_inj : Function.Injective y := by
      intro m₁ m₂ heq
      by_contra hne
      have hpair_ne : Nat.pair k m₁ ≠ Nat.pair k m₂ := fun hp ↦
        hne ((Nat.pair_eq_pair.mp hp).2)
      have hm₁ : y m₁ ∈ U (Nat.pair k m₁) := (hUne (Nat.pair k m₁)).some_mem
      have hm₂ : y m₂ ∈ U (Nat.pair k m₂) := (hUne (Nat.pair k m₂)).some_mem
      rw [← heq] at hm₂
      exact Set.disjoint_left.mp (hUdisj hpair_ne) hm₁ hm₂
    exact Set.infinite_of_injective_forall_mem hy_inj hy_mem
  · change Disjoint (G k₁) (G k₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨m₁, hm₁⟩ := mem_iUnion.mp hx₁
    obtain ⟨m₂, hm₂⟩ := mem_iUnion.mp hx₂
    have hpair_ne : Nat.pair k₁ m₁ ≠ Nat.pair k₂ m₂ := fun hp ↦
      hk ((Nat.pair_eq_pair.mp hp).1)
    exact Set.disjoint_left.mp (hUdisj hpair_ne) hm₁ hm₂

end DisjointSequences

section SpecialFunctionsRegular

/-- **Lemma 6.1**: Let $(U_n)_{n \in \mathbb{N}}$ be subsets of a topological
space $X$ with pairwise disjoint closures, and let $f_n \in C(X, \mathbb{R})$ satisfy
$\mathrm{supp}(f_n) \subseteq U_n$ and $|f_n(x)| \le \varepsilon_n$ on $U_n$ with
$\varepsilon_n \to 0$. Then $\sum_{n=0}^{\infty} f_n(x)$ converges for all $x \in X$ and defines a
continuous function on $X$. -/
theorem continuous_tsum_of_disjoint_closure_support
    {X : Type*} [TopologicalSpace X]
    {U : ℕ → Set X}
    (hUdisj : Pairwise (fun m n ↦ Disjoint (closure (U m)) (closure (U n))))
    {f : ℕ → C(X, ℝ)} (hsupp : ∀ n, Function.support (f n) ⊆ U n)
    {ε : ℕ → ℝ} (hε_bound : ∀ n, ∀ x ∈ U n, |f n x| ≤ ε n)
    (hε_tendsto : Tendsto ε atTop (𝓝 0)) :
    (∀ x, Summable (fun n ↦ f n x)) ∧ Continuous (fun x ↦ ∑' n, f n x) := by
  have hU_set_disj : Pairwise (Disjoint on U) := fun m n hmn ↦
    (hUdisj hmn).mono subset_closure subset_closure
  have hf_zero_of_not_mem : ∀ n x, x ∉ U n → f n x = 0 := by
    intro n x hx
    by_contra hne
    exact hx (hsupp n hne)
  have hsumm : ∀ x, Summable (fun n ↦ f n x) := by
    intro x
    have hsub : (Function.support (fun n ↦ f n x)).Subsingleton := by
      intro n₁ hn₁ n₂ hn₂
      by_contra hne
      exact Set.disjoint_left.mp (hU_set_disj hne) (hsupp n₁ hn₁) (hsupp n₂ hn₂)
    refine summable_of_ne_finset_zero (s := hsub.finite.toFinset) fun n hn ↦ ?_
    by_contra hne
    exact hn (hsub.finite.mem_toFinset.mpr hne)
  refine ⟨hsumm, continuous_iff_continuousAt.mpr fun x₀ ↦ ?_⟩
  rw [Metric.continuousAt_iff']
  intro δ hδ
  have hδ3 : 0 < δ / 3 := by linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε_tendsto (δ / 3) hδ3
  classical
  let n : ℕ := if h : ∃ n, x₀ ∈ closure (U n) then h.choose else 0
  have hx₀_not_cl : ∀ k ≠ n, x₀ ∉ closure (U k) := by
    intro k hk
    by_cases hex : ∃ n', x₀ ∈ closure (U n')
    · have hn_spec : x₀ ∈ closure (U n) := by
        have heq : n = hex.choose := dite_eq_left hex
        rw [heq]
        exact hex.choose_spec
      exact Set.disjoint_left.mp (hUdisj hk.symm) hn_spec
    · push Not at hex
      exact hex k
  let m : ℕ := max (N + 1) (n + 1)
  have hnm : n < m := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _)
  have hε_lt : ∀ k ≥ m, ε k < δ / 3 := by
    intro k hk
    have hkN : N ≤ k := le_trans (le_of_lt (Nat.lt_succ_self N)) ((le_max_left _ _).trans hk)
    have hdist := hN k hkN
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self (ε k)).trans_lt hdist
  let S : Finset ℕ := (Finset.range m).erase n
  let V : Set X := (⋃ k ∈ S, closure (U k))ᶜ
  have hVo : IsOpen V :=
    (S.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl
  have hx₀V : x₀ ∈ V := by
    simp only [V, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
    intro k hk
    exact hx₀_not_cl k (Finset.ne_of_mem_erase hk)
  let W : Set X := V ∩ {x | |f n x - f n x₀| < δ / 3}
  have hWo : IsOpen W :=
    hVo.inter (isOpen_lt (continuous_abs.comp ((f n).continuous.sub continuous_const))
      continuous_const)
  have hx₀W : x₀ ∈ W := ⟨hx₀V, by simp [hδ3]⟩
  have htail_bound : ∀ x, |∑' k, f (k + m) x| < δ / 3 := by
    intro x
    by_cases hex_tail : ∃ j, f (j + m) x ≠ 0
    · obtain ⟨j, hj⟩ := hex_tail
      have hsingle : (∑' k, f (k + m) x) = f (j + m) x := by
        refine tsum_eq_single j fun k hk ↦ ?_
        refine hf_zero_of_not_mem (k + m) x fun hmem ↦ ?_
        have hne : k + m ≠ j + m := Nat.add_right_cancel.mt hk
        exact Set.disjoint_left.mp (hU_set_disj hne) hmem (hsupp (j + m) hj)
      rw [hsingle]
      exact (hε_bound (j + m) x (hsupp (j + m) hj)).trans_lt (hε_lt (j + m) (Nat.le_add_left m j))
    · push Not at hex_tail
      have hzero : (∑' k, f (k + m) x) = 0 := by
        simp [hex_tail]
      rw [hzero, abs_zero]
      exact hδ3
  have hprefix_eq : ∀ x ∈ V, (∑ k ∈ Finset.range m, f k x) = f n x := by
    intro x hxV
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hnm)]
    have hsum0 : ∑ k ∈ S, f k x = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      refine hf_zero_of_not_mem k x fun hmem ↦ ?_
      simp only [V, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and] at hxV
      exact hxV k hk (subset_closure hmem)
    rw [hsum0, add_zero]
  refine Filter.eventually_of_mem (hWo.mem_nhds hx₀W) fun x hxW ↦ ?_
  have hx_split := ((hsumm x).sum_add_tsum_nat_add m).symm
  have hx₀_split := ((hsumm x₀).sum_add_tsum_nat_add m).symm
  rw [hprefix_eq x hxW.1] at hx_split
  rw [hprefix_eq x₀ hx₀V] at hx₀_split
  rw [Real.dist_eq, hx_split, hx₀_split]
  have htri :
      |(f n x + ∑' k, f (k + m) x) - (f n x₀ + ∑' k, f (k + m) x₀)| ≤
        |f n x - f n x₀| + |∑' k, f (k + m) x| + |∑' k, f (k + m) x₀| := by
    have heq :
        (f n x + ∑' k, f (k + m) x) - (f n x₀ + ∑' k, f (k + m) x₀) =
          (f n x - f n x₀) + (∑' k, f (k + m) x) + (-(∑' k, f (k + m) x₀)) := by ring
    rw [heq]
    calc
      |(f n x - f n x₀) + (∑' k, f (k + m) x) + -(∑' k, f (k + m) x₀)|
          ≤ |(f n x - f n x₀) + ∑' k, f (k + m) x| + |-(∑' k, f (k + m) x₀)| := abs_add_le _ _
      _ ≤ |f n x - f n x₀| + |∑' k, f (k + m) x| + |∑' k, f (k + m) x₀| := by
          rw [abs_neg]
          gcongr
          exact abs_add_le _ _
  have h1 : |(f n) x - (f n) x₀| < δ / 3 := hxW.2
  exact htri.trans_lt (by linarith [h1, htail_bound x, htail_bound x₀])

/-- **Lemma 6.2**: In a completely regular $T_1$ space $X$, for every infinite open
set $G \subseteq X$ there exist a sequence $(y_n)_{n \in \mathbb{N}}$ in $G$ and a continuous
function $\beta : X \to [-1, 1]$ supported in $G$ such that $\beta(y_{2k}) = \frac{1}{k + 1}$ and
$\beta(y_{2k + 1}) = -\frac{1}{k + 1}$ for all $k \in \mathbb{N}$. -/
theorem exists_continuous_Icc_neg_one_one_seq
    {X : Type*} [TopologicalSpace X] [T1Space X] [CompletelyRegularSpace X]
    {G : Set X} (hGo : IsOpen G) (hGinf : G.Infinite) :
    ∃ (y : ℕ → X) (β : C(X, Icc (-1 : ℝ) 1)),
      (∀ n, y n ∈ G) ∧
      Function.support (fun x ↦ (β x : ℝ)) ⊆ G ∧
      (∀ k : ℕ, (β (y (2 * k)) : ℝ) = 1 / (k + 1 : ℝ)) ∧
      (∀ k : ℕ, (β (y (2 * k + 1)) : ℝ) = -(1 / (k + 1 : ℝ))) := by
  obtain ⟨U, hUo, hUne, hUG, hUcl_disj⟩ := exists_pairwise_disjoint_closure_open_seq hGo hGinf
  have hU_set_disj : Pairwise (Disjoint on U) := fun m n hmn ↦
    (hUcl_disj hmn).mono subset_closure subset_closure
  let y : ℕ → X := fun n ↦ (hUne n).some
  have hyU : ∀ n, y n ∈ U n := fun n ↦ (hUne n).some_mem
  have hex_bump : ∀ n, ∃ φ : C(X, ℝ),
      φ (y n) = 1 ∧ (∀ x ∉ U n, φ x = 0) ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := by
    intro n
    obtain ⟨ψ, hψ_cont, hψ_y, hψ_compl⟩ :=
      CompletelyRegularSpace.completely_regular (y n) (U n)ᶜ (hUo n).isClosed_compl
        (not_not.mpr (hyU n))
    refine ⟨⟨fun x ↦ 1 - (ψ x : ℝ), continuous_const.sub (continuous_subtype_val.comp hψ_cont)⟩,
      ?_, ?_, ?_⟩
    · simp [hψ_y]
    · intro x hx
      have h1 : ψ x = 1 := hψ_compl hx
      simp [h1]
    · intro x
      simp only [ContinuousMap.coe_mk]
      exact ⟨by linarith [(ψ x).2.2], by linarith [(ψ x).2.1]⟩
  choose φ hφ_y hφ_out hφ_Icc using hex_bump
  let c : ℕ → ℝ := fun n ↦
    if Even n then 1 / ((n / 2 : ℕ) + 1 : ℝ) else -(1 / ((n / 2 : ℕ) + 1 : ℝ))
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n / 2 : ℕ) + 1 : ℝ)
  have hc_abs : ∀ n, |c n| = ε n := by
    intro n
    by_cases hev : Even n
    · simp only [c, ε, hev, ↓reduceIte, abs_of_pos (by positivity : 0 < 1 / ((n / 2 : ℕ) + 1 : ℝ))]
    · simp only [c, ε, hev, ↓reduceIte, abs_neg,
        abs_of_pos (by positivity : 0 < 1 / ((n / 2 : ℕ) + 1 : ℝ))]
  let f : ℕ → C(X, ℝ) := fun n ↦ ⟨fun x ↦ c n * φ n x, continuous_const.mul (φ n).continuous⟩
  have hsupp : ∀ n, Function.support (f n) ⊆ U n := by
    intro n x hx
    by_contra hxU
    exact hx (by simp [f, hφ_out n x hxU])
  have hε_bound : ∀ n, ∀ x ∈ U n, |f n x| ≤ ε n := by
    intro n x _
    simp only [f, ContinuousMap.coe_mk, abs_mul, hc_abs]
    rw [abs_of_nonneg (hφ_Icc n x).1]
    exact mul_le_of_le_one_right (by positivity) (hφ_Icc n x).2
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop :=
      Nat.tendsto_div_const_atTop (by norm_num)
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hdiv
  obtain ⟨_, hcont⟩ :=
    continuous_tsum_of_disjoint_closure_support hUcl_disj hsupp hε_bound hε_tendsto
  have hsum_eq_single : ∀ x n, x ∈ U n → (∑' m, f m x) = f n x := by
    intro x n hxU
    refine tsum_eq_single n fun m hm ↦ ?_
    have hxUm : x ∉ U m := fun hmem ↦ Set.disjoint_left.mp (hU_set_disj hm) hmem hxU
    simp [f, hφ_out m x hxUm]
  have hsum_Icc : ∀ x, (∑' n, f n x) ∈ Icc (-1 : ℝ) 1 := by
    intro x
    by_cases hex : ∃ n, x ∈ U n
    · obtain ⟨n, hxU⟩ := hex
      rw [hsum_eq_single x n hxU]
      have habs : |f n x| ≤ 1 := by
        refine (hε_bound n x hxU).trans ?_
        have hpos : (1 : ℝ) ≤ (n / 2 : ℕ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (n / 2)]
        exact div_le_one_of_le₀ hpos (by positivity)
      exact abs_le.mp habs
    · push Not at hex
      have hzero : (∑' n, f n x) = 0 := by
        simp [f, fun n ↦ hφ_out n x (hex n)]
      rw [hzero]
      exact ⟨by norm_num, by norm_num⟩
  let β : C(X, Icc (-1 : ℝ) 1) := ⟨fun x ↦ ⟨∑' n, f n x, hsum_Icc x⟩, hcont.subtype_mk hsum_Icc⟩
  refine ⟨y, β, fun n ↦ hUG n (hyU n), ?_, ?_, ?_⟩
  · intro x hx
    by_contra hxG
    have hzero : (β x : ℝ) = 0 := by
      simp [β, f, fun n ↦ hφ_out n x fun hxU ↦ hxG (hUG n hxU)]
    exact hx hzero
  · intro k
    have heq := hsum_eq_single (y (2 * k)) (2 * k) (hyU (2 * k))
    change (∑' n, f n (y (2 * k))) = 1 / ((k : ℝ) + 1)
    rw [heq]
    simp only [f, ContinuousMap.coe_mk, hφ_y, mul_one, c, even_two_mul, ↓reduceIte,
      Nat.mul_div_right _ (by norm_num : 0 < 2)]
  · intro k
    have heq := hsum_eq_single (y (2 * k + 1)) (2 * k + 1) (hyU (2 * k + 1))
    have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
    have hdiv : (2 * k + 1) / 2 = k := by omega
    change (∑' n, f n (y (2 * k + 1))) = -(1 / ((k : ℝ) + 1))
    rw [heq]
    simp [f, hφ_y, c, hodd, hdiv]

end SpecialFunctionsRegular

section HahnPairLocalRealization

/-- **Lemma 7.1**: Let $X$ be a topological space, $Y$ a completely regular $T_1$
space, $G \subseteq Y$ an infinite open set, $g, h \in C(X, \mathbb{R})$ with $g \le 0 \le h$, and
$A \subseteq X$ functionally closed. Then there exists a separately continuous function
$f : X \to Y \to \mathbb{R}$ with $\mathrm{supp}(f) \subseteq A^c \times G$ such that for
every $x \notin A$, $g(x) \le f(x, y) \le h(x)$ on $G$ and both bounds are attained in $G$. -/
theorem exists_isSeparatelyContinuous_support_subset_eq_min_max
    {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] [CompletelyRegularSpace Y]
    {G : Set Y} (hGo : IsOpen G) (hGinf : G.Infinite)
    {g h : C(X, ℝ)} (hg : ∀ x, g x ≤ 0) (hh : ∀ x, 0 ≤ h x)
    {A : Set X} (hA : IsFunctionallyClosed A) :
    ∃ f : X → Y → ℝ,
      IsSeparatelyContinuous f ∧
      Function.support (Function.uncurry f) ⊆ Aᶜ ×ˢ G ∧
      (∀ x ∉ A, ∀ y ∈ G, g x ≤ f x y ∧ f x y ≤ h x) ∧
      (∀ x ∉ A, ∃ y₁ ∈ G, f x y₁ = g x) ∧
      (∀ x ∉ A, ∃ y₂ ∈ G, f x y₂ = h x) := by
  obtain ⟨α, hα⟩ := hA
  obtain ⟨y, β, hyG, hβsupp, hβ_even, hβ_odd⟩ := exists_continuous_Icc_neg_one_one_seq hGo hGinf
  let φ : ℝ → ℝ → ℝ := fun s t ↦ min 1 (2 * |schwartzFun s t|)
  have hφ_nonneg : ∀ s t, 0 ≤ φ s t := fun s t ↦ le_min zero_le_one (by positivity)
  have hφ_le_one : ∀ s t, φ s t ≤ 1 := fun s t ↦ min_le_left _ _
  have hφ_zero_left : ∀ t, φ 0 t = 0 := fun t ↦ by simp [φ]
  have hφ_zero_right : ∀ s, φ s 0 = 0 := fun s ↦ by simp [φ]
  have hφ_sep : IsSeparatelyContinuous φ := by
    refine ⟨fun s ↦ ?_, fun t ↦ ?_⟩
    · exact continuous_const.min
        (continuous_const.mul (isSeparatelyContinuous_schwartzFun.continuous_right s).abs)
    · exact continuous_const.min
        (continuous_const.mul (isSeparatelyContinuous_schwartzFun.continuous_left t).abs)
  let f : X → Y → ℝ := fun x y' ↦
    (if (β y' : ℝ) < 0 then g x else h x) * φ (α x : ℝ) (β y' : ℝ)
  have hf_sep : IsSeparatelyContinuous f := by
    refine ⟨fun x ↦ ?_, fun y' ↦ ?_⟩
    · have heq : f x = fun y' ↦
          if (β y' : ℝ) ≤ 0 then g x * φ (α x : ℝ) (β y' : ℝ)
          else h x * φ (α x : ℝ) (β y' : ℝ) := by
        ext y'
        dsimp only [f]
        rcases lt_trichotomy (β y' : ℝ) 0 with hlt | heq0 | hgt
        · simp [hlt, hlt.le]
        · simp [heq0, hφ_zero_right]
        · simp [not_lt.mpr hgt.le, not_le.mpr hgt]
      rw [heq]
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp β.continuous) continuous_const ?_
      · exact continuous_const.mul
          ((hφ_sep.continuous_right (α x : ℝ)).comp (continuous_subtype_val.comp β.continuous))
      · exact continuous_const.mul
          ((hφ_sep.continuous_right (α x : ℝ)).comp (continuous_subtype_val.comp β.continuous))
      · intro y' hy'
        simp [hy', hφ_zero_right]
    · by_cases hβ : (β y' : ℝ) < 0
      · have heq : (fun x ↦ f x y') = fun x ↦ g x * φ (α x : ℝ) (β y' : ℝ) := by
          ext x
          simp [f, hβ]
        rw [heq]
        exact g.continuous.mul
          ((hφ_sep.continuous_left (β y' : ℝ)).comp (continuous_subtype_val.comp α.continuous))
      · have heq : (fun x ↦ f x y') = fun x ↦ h x * φ (α x : ℝ) (β y' : ℝ) := by
          ext x
          simp [f, hβ]
        rw [heq]
        exact h.continuous.mul
          ((hφ_sep.continuous_left (β y' : ℝ)).comp (continuous_subtype_val.comp α.continuous))
  refine ⟨f, hf_sep, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x, y'⟩ hxy
    simp only [Function.mem_support, Function.uncurry_apply_pair, ne_eq] at hxy
    refine ⟨fun hxA ↦ hxy ?_, ?_⟩
    · have hα0 : (α x : ℝ) = 0 := by
        have hmem : x ∈ {z : X | (α z : ℝ) = 0} := hα ▸ hxA
        exact hmem
      simp [f, hα0, hφ_zero_left]
    · by_contra hyG'
      have hβ0 : (β y' : ℝ) = 0 := by
        by_contra hne
        exact hyG' (hβsupp hne)
      exact hxy (by simp [f, hβ0, hφ_zero_right])
  · intro x _ y' _
    dsimp only [f]
    have h0 := hφ_nonneg (α x : ℝ) (β y' : ℝ)
    have h1 := hφ_le_one (α x : ℝ) (β y' : ℝ)
    by_cases hβ : (β y' : ℝ) < 0
    · simp only [hβ, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · calc
          g x = g x * 1 := (mul_one _).symm
          _ ≤ g x * φ (α x : ℝ) (β y' : ℝ) := mul_le_mul_of_nonpos_left h1 (hg x)
      · calc
          g x * φ (α x : ℝ) (β y' : ℝ) ≤ g x * 0 := mul_le_mul_of_nonpos_left h0 (hg x)
          _ = 0 := mul_zero _
          _ ≤ h x := hh x
    · simp only [hβ, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · calc
          g x ≤ 0 := hg x
          _ = h x * 0 := (mul_zero _).symm
          _ ≤ h x * φ (α x : ℝ) (β y' : ℝ) := mul_le_mul_of_nonneg_left h0 (hh x)
      · calc
          h x * φ (α x : ℝ) (β y' : ℝ) ≤ h x * 1 := mul_le_mul_of_nonneg_left h1 (hh x)
          _ = h x := mul_one _
  · intro x hxA
    have hs_ne : (α x : ℝ) ≠ 0 := by
      intro h0
      exact hxA (hα ▸ h0)
    set s : ℝ := (α x : ℝ)
    have hs_pos : 0 < s := lt_of_le_of_ne (α x).2.1 hs_ne.symm
    have hs_le_one : s ≤ 1 := (α x).2.2
    have hinv_ge_one : ((1 : ℕ) : ℝ) ≤ 1 / s := by
      simpa using one_le_one_div hs_pos hs_le_one
    have hfloor_ge_one : 1 ≤ ⌊1 / s⌋₊ := Nat.le_floor hinv_ge_one
    let n : ℕ := ⌊1 / s⌋₊ - 1
    have hn_cast : (n : ℝ) + 1 = (⌊1 / s⌋₊ : ℝ) := by
      dsimp only [n]
      rw [Nat.cast_sub hfloor_ge_one]
      push_cast
      ring
    have hs_le_t : s ≤ 1 / ((n : ℝ) + 1) := by
      rw [hn_cast, le_one_div hs_pos (by positivity)]
      exact Nat.floor_le (by positivity)
    have ht2_le_s : 1 / ((n : ℝ) + 2) ≤ s := by
      rw [div_le_iff₀ (by positivity)]
      have hlt : 1 / s < (⌊1 / s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
      have hlt' : 1 < s * ((⌊1 / s⌋₊ : ℝ) + 1) := by
        linarith [(div_lt_iff₀ hs_pos).mp hlt]
      have hfl : (⌊1 / s⌋₊ : ℝ) + 1 = (n : ℝ) + 2 := by linarith
      rw [hfl] at hlt'
      exact hlt'.le
    set t : ℝ := 1 / ((n : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have hsp_ge : (1 / 2 : ℝ) ≤ schwartzFun s t := by
      have hne : ¬ (s = 0 ∧ t = 0) := fun h ↦ hs_pos.ne' h.1
      simp only [schwartzFun_def, hne, ↓reduceIte]
      have hden_le : s ^ 2 + t ^ 2 ≤ 2 * t ^ 2 := by
        have hs2 : s ^ 2 ≤ t ^ 2 := by nlinarith
        linarith
      have hnum_ge : 2 * (1 / ((n : ℝ) + 2)) * t ≤ 2 * s * t := by nlinarith
      calc
        (1 / 2 : ℝ) ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        _ = (2 * (1 / ((n : ℝ) + 2)) * t) / (2 * t ^ 2) := by
          dsimp only [t]
          field_simp
        _ ≤ (2 * s * t) / (s ^ 2 + t ^ 2) := by
          refine div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le
    have hφ_neg : φ s (-t) = 1 := by
      have hsp_neg : schwartzFun s (-t) = -schwartzFun s t := by
        have hne1 : ¬ (s = 0 ∧ -t = 0) := fun h ↦ hs_pos.ne' h.1
        have hne2 : ¬ (s = 0 ∧ t = 0) := fun h ↦ hs_pos.ne' h.1
        simp only [schwartzFun_def, hne1, hne2, ↓reduceIte]
        ring
      have habs : 1 ≤ 2 * |schwartzFun s (-t)| := by
        rw [hsp_neg, abs_neg, abs_of_pos (by linarith)]
        linarith
      exact min_eq_left habs
    refine ⟨y (2 * n + 1), hyG (2 * n + 1), ?_⟩
    dsimp only [f]
    rw [hβ_odd n]
    change (if -t < 0 then g x else h x) * φ s (-t) = g x
    simp [ht_pos, hφ_neg]
  · intro x hxA
    have hs_ne : (α x : ℝ) ≠ 0 := fun h0 ↦ hxA (hα ▸ h0)
    set s : ℝ := (α x : ℝ)
    have hs_pos : 0 < s := lt_of_le_of_ne (α x).2.1 hs_ne.symm
    have hs_le_one : s ≤ 1 := (α x).2.2
    have hinv_ge_one : ((1 : ℕ) : ℝ) ≤ 1 / s := by
      simpa using one_le_one_div hs_pos hs_le_one
    have hfloor_ge_one : 1 ≤ ⌊1 / s⌋₊ := Nat.le_floor hinv_ge_one
    let n : ℕ := ⌊1 / s⌋₊ - 1
    have hn_cast : (n : ℝ) + 1 = (⌊1 / s⌋₊ : ℝ) := by
      dsimp only [n]
      rw [Nat.cast_sub hfloor_ge_one, Nat.cast_one]
      ring
    have hs_le_t : s ≤ 1 / ((n : ℝ) + 1) := by
      rw [hn_cast, le_one_div hs_pos (by positivity)]
      exact Nat.floor_le (by positivity)
    have ht2_le_s : 1 / ((n : ℝ) + 2) ≤ s := by
      rw [div_le_iff₀ (by positivity)]
      have hlt : 1 / s < (⌊1 / s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 / s)
      have hlt' : 1 < (⌊1 / s⌋₊ + 1 : ℝ) * s := (div_lt_iff₀ hs_pos).mp hlt
      nlinarith
    set t : ℝ := 1 / ((n : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have hsp_ge : (1 / 2 : ℝ) ≤ schwartzFun s t := by
      have hne : ¬ (s = 0 ∧ t = 0) := fun h ↦ hs_pos.ne' h.1
      simp only [schwartzFun_def, hne, ↓reduceIte]
      have hden_le : s ^ 2 + t ^ 2 ≤ 2 * t ^ 2 := by
        have hs2 : s ^ 2 ≤ t ^ 2 := by nlinarith
        linarith
      have hnum_ge : 2 * (1 / ((n : ℝ) + 2)) * t ≤ 2 * s * t := by nlinarith
      calc
        (1 / 2 : ℝ) ≤ ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        _ = (2 * (1 / ((n : ℝ) + 2)) * t) / (2 * t ^ 2) := by
          dsimp only [t]
          field_simp
        _ ≤ (2 * s * t) / (s ^ 2 + t ^ 2) :=
          div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le
    have hφ_pos : φ s t = 1 := by
      have habs : 1 ≤ 2 * |schwartzFun s t| := by
        rw [abs_of_pos (by linarith)]
        linarith
      exact min_eq_left habs
    refine ⟨y (2 * n), hyG (2 * n), ?_⟩
    dsimp only [f]
    rw [hβ_even n]
    change (if t < 0 then g x else h x) * φ s t = h x
    simp [not_lt.mpr ht_pos.le, hφ_pos]

end HahnPairLocalRealization

section StablePairRealization

/-- Specialized Katětov–Tong extension on a normal space: if $F \subseteq Z$ is closed and
$g : Z \to \mathbb{R}$ is upper semicontinuous with $g \le 0$ everywhere and $g|_F$ continuous,
there exists $f \in C(Z, \mathbb{R})$ with $g \le f \le 0$ and $f|_F = g|_F$. -/
private lemma exists_continuous_real_le_zero_eq_on_of_normalSpace
    {Z : Type*} [TopologicalSpace Z] [NormalSpace Z]
    {F : Set Z} (hF : IsClosed F)
    {g : Z → ℝ} (hg_usc : UpperSemicontinuous g) (hg_le : ∀ z, g z ≤ 0)
    (hg_cont : ContinuousOn g F) :
    ∃ f : C(Z, ℝ), (∀ z, g z ≤ f z ∧ f z ≤ 0) ∧ ∀ z ∈ F, f z = g z := by
  classical
  let htilde : Z → ℝ := fun z ↦ if z ∈ F then g z else 0
  have hle : g ≤ htilde := by
    intro z
    dsimp only [htilde]
    split_ifs with hz
    · exact le_rfl
    · exact hg_le z
  have htilde_le : ∀ z, htilde z ≤ 0 := by
    intro z
    dsimp only [htilde]
    split_ifs with hz
    · exact hg_le z
    · exact le_rfl
  have htilde_lsc : LowerSemicontinuous htilde := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro c
    by_cases hc : 0 ≤ c
    · have hempty : htilde ⁻¹' Ioi c = ∅ := by
        ext z
        simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_lt]
        exact (htilde_le z).trans hc
      rw [hempty]
      exact isOpen_empty
    · push Not at hc
      have hopen_sub : IsOpen ((F.domRestrict g) ⁻¹' Ioi c) :=
        isOpen_Ioi.preimage hg_cont.domRestrict
      rw [isOpen_induced_iff] at hopen_sub
      obtain ⟨U, hUo, hFU⟩ := hopen_sub
      have heq : htilde ⁻¹' Ioi c = Fᶜ ∪ U := by
        ext z
        simp only [htilde, mem_preimage, mem_Ioi, mem_union, mem_compl_iff]
        by_cases hz : z ∈ F
        · simp only [hz, ↓reduceIte, not_true_eq_false, false_or]
          have hmem : (⟨z, hz⟩ : F) ∈ Subtype.val ⁻¹' U ↔
              (⟨z, hz⟩ : F) ∈ (F.domRestrict g) ⁻¹' Ioi c := by rw [hFU]
          simp only [mem_preimage, Set.domRestrict_apply, mem_Ioi] at hmem
          exact hmem.symm
        · simp [hz, hc]
      rw [heq]
      exact hF.isOpen_compl.union hUo
  obtain ⟨f, hgf, hfht⟩ := exists_continuous_between_of_normalSpace g htilde hg_usc htilde_lsc hle
  refine ⟨f, fun z ↦ ⟨hgf z, (hfht z).trans (htilde_le z)⟩, fun z hz ↦ ?_⟩
  have h1 : g z ≤ f z := hgf z
  have h2 : f z ≤ g z := by
    have := hfht z
    simpa [htilde, hz] using this
  exact le_antisymm h2 h1

/-- Dual Katětov–Tong extension on a normal space: if $F \subseteq Z$ is closed and
$h : Z \to \mathbb{R}$ is lower semicontinuous with $0 \le h$ everywhere and $h|_F$ continuous,
there exists $f \in C(Z, \mathbb{R})$ with $0 \le f \le h$ and $f|_F = h|_F$. -/
private lemma exists_continuous_real_ge_zero_eq_on_of_normalSpace
    {Z : Type*} [TopologicalSpace Z] [NormalSpace Z]
    {F : Set Z} (hF : IsClosed F)
    {h : Z → ℝ} (hh_lsc : LowerSemicontinuous h) (hh_ge : ∀ z, 0 ≤ h z)
    (hh_cont : ContinuousOn h F) :
    ∃ f : C(Z, ℝ), (∀ z, 0 ≤ f z ∧ f z ≤ h z) ∧ ∀ z ∈ F, f z = h z := by
  obtain ⟨f₀, hf₀_bounds, hf₀_eq⟩ := exists_continuous_real_le_zero_eq_on_of_normalSpace hF
    hh_lsc.neg (fun z ↦ neg_nonpos.mpr (hh_ge z)) hh_cont.neg
  refine ⟨-f₀, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hf₀_bounds z
    simp only [Pi.neg_apply] at h1
    simp only [ContinuousMap.neg_apply]
    exact ⟨by linarith, by linarith⟩
  · have := hf₀_eq z hz
    simp only [Pi.neg_apply] at this
    simp only [ContinuousMap.neg_apply]
    linarith

/-- Every closed subset of a pseudometric space is functionally closed. -/
private lemma isClosed_isFunctionallyClosed_of_pseudoMetricSpace
    {Z : Type*} [PseudoMetricSpace Z] {F : Set Z} (hF : IsClosed F) :
    IsFunctionallyClosed F := by
  by_cases hne : F.Nonempty
  · refine ⟨⟨fun z ↦ ⟨min 1 (Metric.infDist z F),
        le_min zero_le_one Metric.infDist_nonneg, min_le_left _ _⟩,
      (continuous_const.min (Metric.continuous_infDist_pt F)).subtype_mk _⟩, ?_⟩
    ext z
    simp only [Set.mem_ofPred_eq, ContinuousMap.coe_mk]
    constructor
    · intro hz
      have h0 : Metric.infDist z F = 0 := (hF.mem_iff_infDist_zero hne).mp hz
      simp [h0]
    · intro hmin
      have h0 : Metric.infDist z F = 0 := by
        rcases min_cases (1 : ℝ) (Metric.infDist z F) with ⟨_, h⟩ | ⟨_, h⟩
        · linarith
        · linarith
      exact (hF.mem_iff_infDist_zero hne).mpr h0
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨⟨fun _ ↦ ⟨1, zero_le_one, le_rfl⟩, continuous_const⟩, by ext; simp⟩

/-- **Theorem 8.1**: Let $X$ be a topological space, $Y$ an infinite completely
regular $T_1$ space, and $(g, h)$ a stable pair of Hahn on $X$. Then there exists a separately
continuous function $f : X \to Y \to \overline{\mathbb{R}}$ such that $\wedge_f = g$ and
$\vee_f = h$. -/
theorem exists_isSeparatelyContinuous_minSection_maxSection_eq
    {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] [CompletelyRegularSpace Y] [Infinite Y]
    {g h : X → EReal} (hgh : IsStablePairOfHahn g h) :
    ∃ f : X → Y → EReal,
      IsSeparatelyContinuous f ∧ minSection f = g ∧ maxSection f = h := by
  let g₀ : X → Icc (0 : ℝ) 1 := fun x ↦ erealHomeomorphUnit (g x)
  let h₀ : X → Icc (0 : ℝ) 1 := fun x ↦ erealHomeomorphUnit (h x)
  obtain ⟨u, hu⟩ := isStablePairOfHahn_iff_unit.mp hgh
  let _ : MetricSpace (ℕ → Icc (0 : ℝ) 1) := PiCountable.metricSpace
  let H₀ : Set (ℕ → Icc (0 : ℝ) 1) :=
    {t | (∃ n, ∀ m, t n ≤ t m) ∧ (∃ n, ∀ m, t m ≤ t n)}
  let φ : X → H₀ := fun x ↦
    ⟨fun n ↦ u n x,
      ⟨⟨(hu x).2.1.choose, fun m ↦ (hu x).2.1.choose_spec ▸ (hu x).1 m |>.1⟩,
       ⟨(hu x).2.2.choose, fun m ↦ (hu x).2.2.choose_spec ▸ (hu x).1 m |>.2⟩⟩⟩
  have hφ_cont : Continuous φ := Continuous.subtype_mk (continuous_pi fun n ↦ (u n).continuous) _
  let g₁ : H₀ → Icc (0 : ℝ) 1 := fun t ↦ ⨅ n, t.1 n
  let h₁ : H₀ → Icc (0 : ℝ) 1 := fun t ↦ ⨆ n, t.1 n
  have hg₁_le : ∀ t n, g₁ t ≤ t.1 n := fun t n ↦ iInf_le (fun m ↦ t.1 m) n
  have hle_h₁ : ∀ t n, t.1 n ≤ h₁ t := fun t n ↦ le_iSup (fun m ↦ t.1 m) n
  have hg₁_att : ∀ t : H₀, ∃ n, t.1 n = g₁ t := by
    intro t
    obtain ⟨n, hn⟩ := t.2.1
    dsimp only [g₁]
    exact ⟨n, le_antisymm (le_iInf hn) (iInf_le (fun m ↦ t.1 m) n)⟩
  have hh₁_att : ∀ t : H₀, ∃ n, t.1 n = h₁ t := by
    intro t
    obtain ⟨n, hn⟩ := t.2.2
    dsimp only [h₁]
    exact ⟨n, le_antisymm (le_iSup (fun m ↦ t.1 m) n) (iSup_le hn)⟩
  have hg₁_φ : ∀ x, g₁ (φ x) = g₀ x := by
    intro x
    obtain ⟨n, hn⟩ := (hu x).2.1
    dsimp only [g₁, g₀, φ] at hn ⊢
    refine le_antisymm ?_ (le_iInf fun m ↦ (hu x).1 m |>.1)
    rw [← hn]
    exact iInf_le (fun m ↦ u m x) n
  have hh₁_φ : ∀ x, h₁ (φ x) = h₀ x := by
    intro x
    obtain ⟨n, hn⟩ := (hu x).2.2
    dsimp only [h₁, h₀, φ] at hn ⊢
    refine le_antisymm (iSup_le fun m ↦ (hu x).1 m |>.2) ?_
    rw [← hn]
    exact le_iSup (fun m ↦ u m x) n
  let g₁R : H₀ → ℝ := fun t ↦ (g₁ t : ℝ)
  let h₁R : H₀ → ℝ := fun t ↦ (h₁ t : ℝ)
  have hg₁R_eq_iInf : g₁R = fun t ↦ ⨅ n, (t.1 n : ℝ) := by
    ext t
    obtain ⟨n, hn⟩ := hg₁_att t
    have hbdd : BddBelow (range fun m ↦ (t.1 m : ℝ)) := ⟨0, by rintro _ ⟨m, rfl⟩; exact (t.1 m).2.1⟩
    have hle_n : (⨅ m, (t.1 m : ℝ)) ≤ (t.1 n : ℝ) := ciInf_le hbdd n
    have hval : (t.1 n : ℝ) = g₁R t := congrArg Subtype.val hn
    have hge_n : g₁R t ≤ ⨅ m, (t.1 m : ℝ) := le_ciInf fun m ↦ Subtype.coe_le_coe.mpr (hg₁_le t m)
    exact le_antisymm hge_n (hval ▸ hle_n)
  have hh₁R_eq_iSup : h₁R = fun t ↦ ⨆ n, (t.1 n : ℝ) := by
    ext t
    obtain ⟨n, hn⟩ := hh₁_att t
    have hbdd : BddAbove (range fun m ↦ (t.1 m : ℝ)) := ⟨1, by rintro _ ⟨m, rfl⟩; exact (t.1 m).2.2⟩
    have hn_le : (t.1 n : ℝ) ≤ ⨆ m, (t.1 m : ℝ) := le_ciSup hbdd n
    have hval : (t.1 n : ℝ) = h₁R t := congrArg Subtype.val hn
    have hle_n : (⨆ m, (t.1 m : ℝ)) ≤ h₁R t := ciSup_le fun m ↦ Subtype.coe_le_coe.mpr (hle_h₁ t m)
    exact le_antisymm (hval ▸ hn_le) hle_n
  have hg₁_usc : UpperSemicontinuous g₁ :=
    upperSemicontinuous_iInf fun n ↦
      ((continuous_apply n).comp continuous_subtype_val).upperSemicontinuous
  have hh₁_lsc : LowerSemicontinuous h₁ :=
    lowerSemicontinuous_iSup fun n ↦
      ((continuous_apply n).comp continuous_subtype_val).lowerSemicontinuous
  have hg₁R_usc : UpperSemicontinuous g₁R :=
    continuous_subtype_val.comp_upperSemicontinuous hg₁_usc (fun _ _ h ↦ h)
  have hh₁R_lsc : LowerSemicontinuous h₁R :=
    continuous_subtype_val.comp_lowerSemicontinuous hh₁_lsc (fun _ _ h ↦ h)
  have hle₁ : g₁R ≤ h₁R := fun t ↦ (hg₁_le t 0).trans (hle_h₁ t 0)
  obtain ⟨θ, hg₁θ, hθh₁⟩ := exists_continuous_between_of_normalSpace g₁R h₁R hg₁R_usc hh₁R_lsc hle₁
  let g₂ : H₀ → ℝ := fun t ↦ g₁R t - θ t
  let h₂ : H₀ → ℝ := fun t ↦ h₁R t - θ t
  let v : ℕ → C(H₀, ℝ) := fun n ↦
    ⟨fun t ↦ (t.1 n : ℝ) - θ t,
      (continuous_subtype_val.comp ((continuous_apply n).comp continuous_subtype_val)).sub
        θ.continuous⟩
  have hg₂_le_zero : ∀ t, g₂ t ≤ 0 := fun t ↦ sub_nonpos.mpr (hg₁θ t)
  have hzero_le_h₂ : ∀ t, 0 ≤ h₂ t := fun t ↦ sub_nonneg.mpr (hθh₁ t)
  have hg₂_usc : UpperSemicontinuous g₂ := hg₁R_usc.add θ.continuous.neg.upperSemicontinuous
  have hh₂_lsc : LowerSemicontinuous h₂ := hh₁R_lsc.add θ.continuous.neg.lowerSemicontinuous
  have hv_between : ∀ t n, g₂ t ≤ v n t ∧ v n t ≤ h₂ t := fun t n ↦
    ⟨sub_le_sub_right (Subtype.coe_le_coe.mpr (hg₁_le t n)) _,
      sub_le_sub_right (Subtype.coe_le_coe.mpr (hle_h₁ t n)) _⟩
  let A : ℕ → Set H₀ := fun j ↦ {t : H₀ | v j t = g₂ t}
  let B : ℕ → Set H₀ := fun k ↦ {t : H₀ | v k t = h₂ t}
  have hA_closed : ∀ j, IsClosed (A j) := by
    intro j
    have heq : A j = (fun t ↦ g₂ t - v j t) ⁻¹' Ici 0 := by
      ext t
      simp only [A, Set.mem_ofPred_eq, mem_preimage, mem_Ici, sub_nonneg]
      exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (hv_between t j).1⟩
    rw [heq]
    exact (hg₂_usc.add (v j).continuous.neg.upperSemicontinuous).isClosed_preimage 0
  have hB_closed : ∀ k, IsClosed (B k) := by
    intro k
    have heq : B k = (fun t ↦ h₂ t - v k t) ⁻¹' Iic 0 := by
      ext t
      simp only [B, Set.mem_ofPred_eq, mem_preimage, mem_Iic, sub_nonpos]
      exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (hv_between t k).2 h⟩
    rw [heq]
    exact (hh₂_lsc.add (v k).continuous.neg.lowerSemicontinuous).isClosed_preimage 0
  have hA_cont : ∀ j, ContinuousOn g₂ (A j) := fun j ↦
    (v j).continuous.continuousOn.congr fun _ ht ↦ ht.symm
  have hB_cont : ∀ k, ContinuousOn h₂ (B k) := fun k ↦
    (v k).continuous.continuousOn.congr fun _ ht ↦ ht.symm
  let C : ℕ → Set H₀ := fun p ↦ A (Nat.unpair p).1 ∩ B (Nat.unpair p).2
  have hC_closed : ∀ p, IsClosed (C p) := fun p ↦ (hA_closed _).inter (hB_closed _)
  have hC_cont_g : ∀ p, ContinuousOn g₂ (C p) := fun p ↦ (hA_cont _).mono inter_subset_left
  have hC_cont_h : ∀ p, ContinuousOn h₂ (C p) := fun p ↦ (hB_cont _).mono inter_subset_right
  let F : ℕ → Set H₀ := Nat.rec ∅ (fun n prev ↦ prev ∪ C n)
  have hF_closed : ∀ n, IsClosed (F n) := by
    intro n
    induction n with
    | zero => exact isClosed_empty
    | succ n ih => exact ih.union (hC_closed n)
  have hF_mono : Monotone F := monotone_nat_of_le_succ fun _ ↦ subset_union_left
  have hF_cont_g : ∀ n, ContinuousOn g₂ (F n) := by
    intro n
    induction n with
    | zero => exact continuousOn_empty _
    | succ n ih => exact ih.union_of_isClosed (hC_cont_g n) (hF_closed n) (hC_closed n)
  have hF_cont_h : ∀ n, ContinuousOn h₂ (F n) := by
    intro n
    induction n with
    | zero => exact continuousOn_empty _
    | succ n ih => exact ih.union_of_isClosed (hC_cont_h n) (hF_closed n) (hC_closed n)
  have hF_union : (⋃ n : ℕ, F n) = Set.univ := by
    ext t
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨j, hj⟩ := hg₁_att t
    obtain ⟨k, hk⟩ := hh₁_att t
    refine ⟨Nat.pair j k + 1, Or.inr ⟨?_, ?_⟩⟩
    · simp only [A, v, g₂, g₁R, ContinuousMap.coe_mk, Nat.unpair_pair, Set.mem_ofPred_eq]
      rw [hj]
    · simp only [B, v, h₂, h₁R, ContinuousMap.coe_mk, Nat.unpair_pair, Set.mem_ofPred_eq]
      rw [hk]
  have hex_gn : ∀ n, ∃ gn : C(H₀, ℝ),
      (∀ t, g₂ t ≤ gn t ∧ gn t ≤ 0) ∧ ∀ t ∈ F (n + 1), gn t = g₂ t := fun n ↦
    exists_continuous_real_le_zero_eq_on_of_normalSpace (hF_closed (n + 1)) hg₂_usc hg₂_le_zero
      (hF_cont_g (n + 1))
  have hex_hn : ∀ n, ∃ hn : C(H₀, ℝ),
      (∀ t, 0 ≤ hn t ∧ hn t ≤ h₂ t) ∧ ∀ t ∈ F (n + 1), hn t = h₂ t := fun n ↦
    exists_continuous_real_ge_zero_eq_on_of_normalSpace (hF_closed (n + 1)) hh₂_lsc hzero_le_h₂
      (hF_cont_h (n + 1))
  choose gn hgn_bounds hgn_eq using hex_gn
  choose hn hhn_bounds hhn_eq using hex_hn
  obtain ⟨G, hGo, hGinf, hGdisj⟩ := exists_pairwise_disjoint_infinite_open_seq (X := Y)
  have hex_fn : ∀ n, ∃ fn : H₀ → Y → ℝ,
      IsSeparatelyContinuous fn ∧
      Function.support (Function.uncurry fn) ⊆ (F n)ᶜ ×ˢ G n ∧
      (∀ t ∉ F n, ∀ y ∈ G n, gn n t ≤ fn t y ∧ fn t y ≤ hn n t) ∧
      (∀ t ∉ F n, ∃ y₁ ∈ G n, fn t y₁ = gn n t) ∧
      (∀ t ∉ F n, ∃ y₂ ∈ G n, fn t y₂ = hn n t) := fun n ↦
    exists_isSeparatelyContinuous_support_subset_eq_min_max (hGo n) (hGinf n)
      (fun t ↦ (hgn_bounds n t).2) (fun t ↦ (hhn_bounds n t).1)
      (@isClosed_isFunctionallyClosed_of_pseudoMetricSpace H₀ Subtype.pseudoMetricSpace
        (F n) (hF_closed n))
  choose fn hfn_sep hfn_supp hfn_bounds hfn_min hfn_max using hex_fn
  have hfn_zero_of_mem_F : ∀ n t y, t ∈ F n → fn n t y = 0 := by
    intro n t y htF
    by_contra hne
    have hmem : (t, y) ∈ Function.support (Function.uncurry (fn n)) := hne
    exact (hfn_supp n hmem).1 htF
  have hfn_zero_of_not_mem_G : ∀ n t y, y ∉ G n → fn n t y = 0 := by
    intro n t y hyG
    by_contra hne
    have hmem : (t, y) ∈ Function.support (Function.uncurry (fn n)) := hne
    exact hyG (hfn_supp n hmem).2
  let f₂ : H₀ → Y → ℝ := fun t y ↦ ∑' n, fn n t y
  have hex_level : ∀ t : H₀, ∃ n : ℕ, t ∈ F (n + 1) ∧ t ∉ F n := by
    intro t
    have hex : ∃ m : ℕ, t ∈ F (m + 1) := by
      have hmem : t ∈ ⋃ m, F m := hF_union ▸ mem_univ t
      obtain ⟨m, hm⟩ := mem_iUnion.mp hmem
      cases m with
      | zero => simp [F] at hm
      | succ m => exact ⟨m, hm⟩
    let n := @Nat.find (fun m ↦ t ∈ F (m + 1)) (Classical.decPred _) hex
    have hn_mem : t ∈ F (n + 1) := @Nat.find_spec (fun m ↦ t ∈ F (m + 1)) (Classical.decPred _) hex
    have hn_not : t ∉ F n := by
      cases hfind : n with
      | zero => simp [F]
      | succ n' =>
        have hlt : n' < @Nat.find (fun m ↦ t ∈ F (m + 1)) (Classical.decPred _) hex := by
          change n' < n
          omega
        exact @Nat.find_min (fun m ↦ t ∈ F (m + 1)) (Classical.decPred _) hex n' hlt
    exact ⟨n, hn_mem, hn_not⟩
  have hf₂_eq_range : ∀ t n y, t ∈ F (n + 1) → f₂ t y = ∑ k ∈ Finset.range (n + 1), fn k t y := by
    intro t n y ht
    refine tsum_eq_sum fun k hk ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk
    exact hfn_zero_of_mem_F k t y (hF_mono hk ht)
  have hf₂_sep : IsSeparatelyContinuous f₂ := by
    refine ⟨fun t ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨n, ht_mem, _⟩ := hex_level t
      have heq : f₂ t = fun y ↦ ∑ k ∈ Finset.range (n + 1), fn k t y :=
        funext fun y ↦ hf₂_eq_range t n y ht_mem
      rw [heq]
      induction (Finset.range (n + 1)) using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((hfn_sep a).continuous_right t).add ih
    · by_cases hexG : ∃ n, y ∈ G n
      · obtain ⟨n, hyG⟩ := hexG
        have heq : (fun t ↦ f₂ t y) = fun t ↦ fn n t y := by
          ext t
          refine tsum_eq_single n fun k hk ↦ ?_
          exact hfn_zero_of_not_mem_G k t y fun hmem ↦
            Set.disjoint_left.mp (hGdisj hk) hmem hyG
        rw [heq]
        exact (hfn_sep n).continuous_left y
      · push Not at hexG
        have heq : (fun t ↦ f₂ t y) = fun _ ↦ 0 := by
          ext t
          simp [f₂, fun k ↦ hfn_zero_of_not_mem_G k t y (hexG k)]
        rw [heq]
        exact continuous_const
  have hf₂_bounds : ∀ t y, g₂ t ≤ f₂ t y ∧ f₂ t y ≤ h₂ t := by
    intro t y
    obtain ⟨n, ht_mem, ht_not⟩ := hex_level t
    rw [hf₂_eq_range t n y ht_mem]
    by_cases hexG : ∃ m ∈ Finset.range (n + 1), y ∈ G m
    · obtain ⟨m, hm_range, hyG⟩ := hexG
      have hsum_single : (∑ k ∈ Finset.range (n + 1), fn k t y) = fn m t y := by
        refine Finset.sum_eq_single m (fun k _ hkm ↦ ?_) (fun hm_not ↦ (hm_not hm_range).elim)
        exact hfn_zero_of_not_mem_G k t y fun hmem ↦
          Set.disjoint_left.mp (hGdisj hkm) hmem hyG
      rw [hsum_single]
      have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_range)
      have ht_not_m : t ∉ F m := fun hmem ↦ ht_not (hF_mono hm_le hmem)
      obtain ⟨hlow, hhigh⟩ := hfn_bounds m t ht_not_m y hyG
      exact ⟨(hgn_bounds m t).1.trans hlow, hhigh.trans (hhn_bounds m t).2⟩
    · push Not at hexG
      have hsum0 : (∑ k ∈ Finset.range (n + 1), fn k t y) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hfn_zero_of_not_mem_G k t y (hexG k hk)
      rw [hsum0]
      exact ⟨hg₂_le_zero t, hzero_le_h₂ t⟩
  have hf₂_att : ∀ t, (∃ y₁, f₂ t y₁ = g₂ t) ∧ (∃ y₂, f₂ t y₂ = h₂ t) := by
    intro t
    obtain ⟨n, ht_mem, ht_not⟩ := hex_level t
    obtain ⟨y₁, hy₁G, hy₁_eq⟩ := hfn_min n t ht_not
    obtain ⟨y₂, hy₂G, hy₂_eq⟩ := hfn_max n t ht_not
    have heq_y₁ : f₂ t y₁ = fn n t y₁ := by
      refine tsum_eq_single n fun k hk ↦ ?_
      exact hfn_zero_of_not_mem_G k t y₁ fun hmem ↦
        Set.disjoint_left.mp (hGdisj hk) hmem hy₁G
    have heq_y₂ : f₂ t y₂ = fn n t y₂ := by
      refine tsum_eq_single n fun k hk ↦ ?_
      exact hfn_zero_of_not_mem_G k t y₂ fun hmem ↦
        Set.disjoint_left.mp (hGdisj hk) hmem hy₂G
    exact ⟨⟨y₁, by rw [heq_y₁, hy₁_eq, hgn_eq n t ht_mem]⟩,
      ⟨y₂, by rw [heq_y₂, hy₂_eq, hhn_eq n t ht_mem]⟩⟩
  have hf₁_mem : ∀ t y, f₂ t y + θ t ∈ Icc (0 : ℝ) 1 := by
    intro t y
    obtain ⟨hlow, hhigh⟩ := hf₂_bounds t y
    refine ⟨?_, ?_⟩
    · have : (0 : ℝ) ≤ g₁R t := (g₁ t).2.1
      dsimp only [g₂] at hlow
      linarith
    · have : h₁R t ≤ 1 := (h₁ t).2.2
      dsimp only [h₂] at hhigh
      linarith
  let f₁ : H₀ → Y → Icc (0 : ℝ) 1 := fun t y ↦ ⟨f₂ t y + θ t, hf₁_mem t y⟩
  have hf₁_sep : IsSeparatelyContinuous f₁ := by
    refine ⟨fun t ↦ ?_, fun y ↦ ?_⟩
    · exact ((hf₂_sep.continuous_right t).add continuous_const).subtype_mk _
    · exact ((hf₂_sep.continuous_left y).add θ.continuous).subtype_mk _
  let f : X → Y → EReal := fun x y ↦ erealHomeomorphUnit.symm (f₁ (φ x) y)
  have hf_sep : IsSeparatelyContinuous f :=
    Continuous.comp_isSeparatelyContinuous erealHomeomorphUnit.symm.continuous
      (hf₁_sep.comp_continuous hφ_cont continuous_id)
  refine ⟨f, hf_sep, funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · apply erealOrderIsoUnit.injective
    have hcomm : erealOrderIsoUnit (minSection f x) = minSectionUnit f₁ (φ x) := by
      rw [erealOrderIsoUnit_minSection, minSectionUnit_apply]
      dsimp only [f]
      simp_rw [← erealHomeomorphUnit_apply, erealHomeomorphUnit.apply_symm_apply]
      rfl
    change erealOrderIsoUnit (minSection f x) = g₀ x
    rw [hcomm, ← hg₁_φ x]
    apply Subtype.ext
    obtain ⟨y₁, hy₁⟩ := (hf₂_att (φ x)).1
    have hle_inf : (g₁ (φ x) : ℝ) ≤ (minSectionUnit f₁ (φ x) : ℝ) := by
      have hle_all : ∀ y, g₁ (φ x) ≤ f₁ (φ x) y := by
        intro y
        rw [← Subtype.coe_le_coe]
        have := (hf₂_bounds (φ x) y).1
        dsimp only [f₁, g₂, g₁R] at this ⊢
        linarith
      exact Subtype.coe_le_coe.mpr (le_iInf hle_all)
    have hinf_le : (minSectionUnit f₁ (φ x) : ℝ) ≤ (g₁ (φ x) : ℝ) := by
      have hle_y₁ : minSectionUnit f₁ (φ x) ≤ f₁ (φ x) y₁ := iInf_le (f₁ (φ x)) y₁
      have hval : (f₁ (φ x) y₁ : ℝ) = (g₁ (φ x) : ℝ) := by
        dsimp only [f₁, g₂, g₁R] at hy₁ ⊢
        linarith
      exact hval ▸ Subtype.coe_le_coe.mpr hle_y₁
    exact le_antisymm hinf_le hle_inf
  · apply erealOrderIsoUnit.injective
    have hcomm : erealOrderIsoUnit (maxSection f x) = maxSectionUnit f₁ (φ x) := by
      rw [erealOrderIsoUnit_maxSection, maxSectionUnit_apply]
      dsimp only [f]
      simp_rw [← erealHomeomorphUnit_apply, erealHomeomorphUnit.apply_symm_apply]
      rfl
    change erealOrderIsoUnit (maxSection f x) = h₀ x
    rw [hcomm, ← hh₁_φ x]
    apply Subtype.ext
    obtain ⟨y₂, hy₂⟩ := (hf₂_att (φ x)).2
    have hsup_le : (maxSectionUnit f₁ (φ x) : ℝ) ≤ (h₁ (φ x) : ℝ) := by
      have hall_le : ∀ y, f₁ (φ x) y ≤ h₁ (φ x) := by
        intro y
        rw [← Subtype.coe_le_coe]
        have := (hf₂_bounds (φ x) y).2
        dsimp only [f₁, h₂, h₁R] at this ⊢
        linarith
      exact Subtype.coe_le_coe.mpr (iSup_le hall_le)
    have hle_sup : (h₁ (φ x) : ℝ) ≤ (maxSectionUnit f₁ (φ x) : ℝ) := by
      have hy₂_le : f₁ (φ x) y₂ ≤ maxSectionUnit f₁ (φ x) := le_iSup (f₁ (φ x)) y₂
      have hval : (f₁ (φ x) y₂ : ℝ) = (h₁ (φ x) : ℝ) := by
        dsimp only [f₁, h₂, h₁R] at hy₂ ⊢
        linarith
      exact hval ▸ Subtype.coe_le_coe.mpr hy₂_le
    exact le_antisymm hsup_le hle_sup

/-- Intended-domain sanity check: on `X = ℝ` and `Y = ℕ`, any two continuous functions
`g ≤ h` form a stable pair of Hahn and are realized as the minimal and maximal sections of a
separately continuous function `f : ℝ → ℕ → EReal`. -/
theorem exists_isSeparatelyContinuous_nat_real_pair (g h : C(ℝ, EReal)) (hle : g ≤ h) :
    ∃ f : ℝ → ℕ → EReal,
      IsSeparatelyContinuous f ∧ minSection f = g ∧ maxSection f = h := by
  have hstable : IsStablePairOfHahn g h := by
    let u : ℕ → C(ℝ, EReal) := fun n ↦ if Even n then g else h
    refine ⟨u, fun x ↦ ?_⟩
    refine ⟨fun n ↦ ?_, ⟨0, by dsimp [u]⟩, ⟨1, by dsimp [u]⟩⟩
    by_cases hn : Even n
    · simp only [u, hn, ↓reduceIte]
      exact ⟨le_rfl, hle x⟩
    · simp only [u, hn, ↓reduceIte]
      exact ⟨hle x, le_rfl⟩
  exact exists_isSeparatelyContinuous_minSection_maxSection_eq hstable

end StablePairRealization

end Papers.arxiv_2501_01261
