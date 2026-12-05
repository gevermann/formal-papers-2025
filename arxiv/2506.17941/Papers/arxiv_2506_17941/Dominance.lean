module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huitao Yang, "Greedy Selection under
   Independent Increments: A Toy Model Analysis", arXiv:2506.17941,
   https://arxiv.org/abs/2506.17941. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2506_17941.MeasurePreserving

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Greedy Dominance and Main Optimality Theorem

This module formalizes Appendix A.2 (`orderStatistic_add_le_add`), Proposition
`prop:greedy-dominance` (`greedy_dominance`), the main expectation theorem
(`expected_alg_le_greedy`), a tail/lintegral dominance variant without integrability
(`lintegral_posPart_alg_le_greedy`), and an explicit nontrivial intended-domain witness verifying
joint consistency of all hypotheses, for Huitao Yang's *Greedy Selection under Independent
Increments: A Toy Model Analysis* (`arXiv:2506.17941`).

## Main declarations

- `Papers.arxiv_2506_17941.orderStatistic_add_le_add`: Appendix A.2 order-statistic
  monotonicity lemma `(A + C)_(m) ≤ (B + C)_(m)` whenever `A ≤ B`.
- `Papers.arxiv_2506_17941.surviving_rank_le_aligned_greedy`: repaired stagewise inductive
  dominance invariant on surviving ranks `0 ≤ r < s.sizes j`.
- `Papers.arxiv_2506_17941.greedy_dominance`: Proposition `prop:greedy-dominance`,
  `alg.eval x ≤ (greedyAlg s).eval (alignMap s alg x)`.
- `Papers.arxiv_2506_17941.expected_alg_le_greedy`: main theorem (Section 4),
  `∫ ω, alg.eval (fun i t ↦ X i t ω) ∂P ≤ ∫ ω, (greedyAlg s).eval (fun i t ↦ X i t ω) ∂P`.
- `Papers.arxiv_2506_17941.lintegral_posPart_alg_le_greedy`: nonnegative positive-part
  Lebesgue integral dominance without integrability assumptions.
- `Papers.arxiv_2506_17941.witnessSchedule`, `witnessProcess`,
  `witness_expected_alg_le_greedy`: non-vacuity verification on `N = 3, T = 2, k = 2` with
  independent Bernoulli increments on a product space.

## Source correspondence

- Appendix A.2 (`Proof for Proposition prop:greedy-dominance`): `orderStatistic_add_le_add`,
  `surviving_rank_le_aligned_greedy`.
- Proposition `prop:greedy-dominance`: `greedy_dominance`.
- Section 4 (`Main Result`), Theorem: `expected_alg_le_greedy`.

## Formalization Notes

- Appendix A.2's stronger proposition asserts `Y_m(t_j) ≥ X_n(t_j)` for all paired indices
  including rejected processes (`r ≥ n_j`), which fails in general; restricting the inductive
  invariant to surviving ranks `r < s.sizes j` (`surviving_rank_le_aligned_greedy`) suffices for
  `greedy_dominance`. See `Papers.arxiv_2506_17941.Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2506_17941

open MeasureTheory ProbabilityTheory

/-! ### 1. Appendix A.2 order-statistic monotonicity lemma -/

/-- Appendix A.2 Lemma: if `a i ≤ b i` for all `i : Fin n`, then for every order-statistic
position `m : Fin n` (in ascending order via `TauCeti.orderStatistic`),
`orderStatistic m (a + c) ≤ orderStatistic m (b + c)`. -/
lemma orderStatistic_add_le_add {n : ℕ} (a b c : Fin n → ℝ) (hab : ∀ i, a i ≤ b i) (m : Fin n) :
    TauCeti.orderStatistic m (a + c) ≤ TauCeti.orderStatistic m (b + c) := by
  by_contra hnot
  have hlt : TauCeti.orderStatistic m (b + c) < TauCeti.orderStatistic m (a + c) :=
    lt_of_not_ge hnot
  set α := TauCeti.orderStatistic m (a + c)
  set β := TauCeti.orderStatistic m (b + c)
  have h_not_lt_a : ¬ TauCeti.orderStatistic m (a + c) < α := lt_irrefl α
  rw [TauCeti.orderStatistic_lt_iff] at h_not_lt_a
  have hlt_a_le : (Finset.univ.filter fun i ↦ (a + c) i < α).card ≤ m.1 :=
    Nat.le_of_not_lt h_not_lt_a
  have hge_a_card : n - m.1 ≤ (Finset.univ.filter fun i ↦ α ≤ (a + c) i).card := by
    have hsum : (Finset.univ.filter fun i ↦ (a + c) i < α).card +
        (Finset.univ.filter fun i ↦ ¬ (a + c) i < α).card = n := by
      simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i ↦ (a + c) i < α)
    have heq : Finset.univ.filter (fun i ↦ α ≤ (a + c) i) =
        Finset.univ.filter (fun i ↦ ¬ (a + c) i < α) := by
      ext i
      simp [not_lt]
    rw [heq]
    omega
  have hsub_ge : Finset.univ.filter (fun i ↦ α ≤ (a + c) i) ⊆
      Finset.univ.filter (fun i ↦ β < (b + c) i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply] at hi ⊢
    exact lt_of_lt_of_le hlt (hi.trans (add_le_add (hab i) le_rfl))
  have hgt_b_card : n - m.1 ≤ (Finset.univ.filter fun i ↦ β < (b + c) i).card :=
    hge_a_card.trans (Finset.card_le_card hsub_ge)
  have hle_b_card : (Finset.univ.filter fun i ↦ (b + c) i ≤ β).card ≤ m.1 := by
    have hsum : (Finset.univ.filter fun i ↦ (b + c) i ≤ β).card +
        (Finset.univ.filter fun i ↦ ¬ (b + c) i ≤ β).card = n := by
      simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i ↦ (b + c) i ≤ β)
    have heq : Finset.univ.filter (fun i ↦ β < (b + c) i) =
        Finset.univ.filter (fun i ↦ ¬ (b + c) i ≤ β) := by
      ext i
      simp [not_le]
    rw [heq] at hgt_b_card
    omega
  have h_le_b : TauCeti.orderStatistic m (b + c) ≤ β := le_rfl
  rw [TauCeti.orderStatistic_le_iff] at h_le_b
  omega

/-! ### 2. Surviving-rank invariant and Proposition `prop:greedy-dominance` -/

private lemma rankOrderPerm_surviving_le_orderStatistic {N : ℕ} (v : Fin N → ℝ)
    {S : Finset (Fin N)} {nPrev : ℕ} (e : Fin nPrev ≃ S) {S' : Finset (Fin N)} (hsub : S' ⊆ S)
    {r : Fin N} (hr : r.1 < S'.card) (K : Fin nPrev) (hK : K.1 + r.1 + 1 = nPrev) :
    v (rankOrderPerm v S' r) ≤ TauCeti.orderStatistic K (fun i ↦ v (e i).1) := by
  by_contra hnot
  have hlt : TauCeti.orderStatistic K (fun i ↦ v (e i).1) < v (rankOrderPerm v S' r) :=
    lt_of_not_ge hnot
  rw [TauCeti.orderStatistic_lt_iff] at hlt
  have hSN : S'.card ≤ N := by simpa using Finset.card_le_univ S'
  let A : Finset (Fin nPrev) := Finset.univ.filter fun i ↦ v (e i).1 < v (rankOrderPerm v S' r)
  let B : Finset (Fin nPrev) :=
    (Finset.range (r.1 + 1)).attach.image fun q ↦
      e.symm ⟨rankOrderPerm v S' ⟨q.1, by
          have := Finset.mem_range.mp q.2
          omega⟩,
        hsub ((rankOrderPerm_mem_iff v S' _).mpr
          (by
            have hq_mem : q.1 < r.1 + 1 := Finset.mem_range.mp q.2
            change q.1 < S'.card
            omega))⟩
  have hA_card : K.1 < A.card := hlt
  have hB_card : B.card = r.1 + 1 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_range]
    · intro q₁ q₂ hq
      have h1 := e.symm.injective hq
      have h2 := congrArg Subtype.val h1
      have h3 := (rankOrderPerm v S').injective h2
      exact Subtype.ext (congrArg Fin.val h3)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    rw [Finset.mem_filter] at hiA
    rw [Finset.mem_image] at hiB
    obtain ⟨q, _, rfl⟩ := hiB
    have hq_lt : q.1 < r.1 + 1 := Finset.mem_range.mp q.2
    have hq_N : q.1 < N := by omega
    have hq_S : q.1 < S'.card := by omega
    have hanti : v (rankOrderPerm v S' r) ≤ v (rankOrderPerm v S' ⟨q.1, hq_N⟩) :=
      rankOrderPerm_antitone v S' (Fin.mk_le_mk.mpr (by omega)) hr
    have heval : (e (e.symm ⟨rankOrderPerm v S' ⟨q.1, hq_N⟩,
        hsub ((rankOrderPerm_mem_iff v S' _).mpr hq_S)⟩)).1 =
        rankOrderPerm v S' ⟨q.1, hq_N⟩ := by
      simp
    rw [heval] at hiA
    exact absurd (lt_of_lt_of_le hiA.2 hanti) (lt_irrefl _)
  have hle : A.card + B.card ≤ nPrev := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin nPrev)
  omega

private lemma orderStatistic_le_greedyRank {N : ℕ} (v : Fin N → ℝ)
    {S : Finset (Fin N)} {nPrev nCur : ℕ} (hcard : S.card = nPrev) (e : Fin nPrev ≃ S)
    (hm : nCur ≤ nPrev) {r : Fin N} (hr : r.1 < nCur) (K : Fin nPrev)
    (hK : K.1 + r.1 + 1 = nPrev) :
    TauCeti.orderStatistic K (fun i ↦ v (e i).1) ≤
      v (rankOrderPerm v (topByValue v S nCur) r) := by
  let S' := topByValue v S nCur
  have hsub : S' ⊆ S := topByValue_subset v S nCur
  have hS'_card : S'.card = nCur := topByValue_card v (hcard ▸ hm)
  have hS'_N : S'.card ≤ N := by simpa using Finset.card_le_univ S'
  let tVal := v (rankOrderPerm v S' r)
  let T₁ : Finset (Fin nPrev) := Finset.univ.filter fun i ↦ (e i).1 ∈ S \ S'
  let T₂ : Finset (Fin nPrev) :=
    (Finset.Ico r.1 nCur).attach.image fun q ↦
      e.symm ⟨rankOrderPerm v S' ⟨q.1, by have := (Finset.mem_Ico.mp q.2).2; omega⟩,
        hsub ((rankOrderPerm_mem_iff v S' _).mpr
          (by have := (Finset.mem_Ico.mp q.2).2; rw [hS'_card]; exact this))⟩
  have hdisj : Disjoint T₁ T₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rw [Finset.mem_filter] at hi1
    rw [Finset.mem_image] at hi2
    obtain ⟨q, _, rfl⟩ := hi2
    have hq2 := (Finset.mem_Ico.mp q.2).2
    have hmem : (e (e.symm ⟨rankOrderPerm v S' ⟨q.1, by omega⟩,
        hsub ((rankOrderPerm_mem_iff v S' _).mpr (by rw [hS'_card]; exact hq2))⟩)).1 ∈ S' := by
      rw [Equiv.apply_symm_apply]
      exact (rankOrderPerm_mem_iff v S' _).mpr (by rw [hS'_card]; exact hq2)
    exact (Finset.mem_sdiff.mp hi1.2).2 hmem
  have hT₁_card : T₁.card = nPrev - nCur := by
    have hbij : T₁ = (S \ S').attach.image fun a ↦ e.symm ⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ := by
      ext i
      simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach]
      constructor
      · intro hi
        refine ⟨⟨(e i).1, hi⟩, by ext; simp⟩
      · rintro ⟨a, -, rfl⟩
        have ha := a.2
        simp [ha]
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_sdiff_of_subset hsub, hcard, hS'_card]
    · intro a b hab
      have h1 : (⟨a.1, (Finset.mem_sdiff.mp a.2).1⟩ : S) =
          ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩ := e.symm.injective hab
      exact Subtype.ext (congrArg (fun x : S ↦ x.1) h1)
  have hT₂_card : T₂.card = nCur - r.1 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Nat.card_Ico]
    · intro q₁ q₂ hq
      have h1 := e.symm.injective hq
      have h2 := congrArg Subtype.val h1
      have h3 := (rankOrderPerm v S').injective h2
      exact Subtype.ext (congrArg Fin.val h3)
  have hr_mem : rankOrderPerm v S' r ∈ S' :=
    (rankOrderPerm_mem_iff v S' r).mpr (by rw [hS'_card]; exact hr)
  have hle_sub : T₁ ∪ T₂ ⊆ Finset.univ.filter fun i ↦ v (e i).1 ≤ tVal := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, ?_⟩
    rcases Finset.mem_union.mp hi with hi1 | hi2
    · rw [Finset.mem_filter] at hi1
      obtain ⟨hbS, hb_not⟩ := Finset.mem_sdiff.mp hi1.2
      exact topByValue_ge_of_mem_notMem v hr_mem hbS hb_not
    · rw [Finset.mem_image] at hi2
      obtain ⟨q, _, rfl⟩ := hi2
      have hq_mem := Finset.mem_Ico.mp q.2
      have hanti : v (rankOrderPerm v S' ⟨q.1, by omega⟩) ≤ v (rankOrderPerm v S' r) :=
        rankOrderPerm_antitone v S' (Fin.mk_le_mk.mpr hq_mem.1) (by rw [hS'_card]; exact hq_mem.2)
      simpa using hanti
  have hcard_union : (T₁ ∪ T₂).card = nPrev - r.1 := by
    rw [Finset.card_union_of_disjoint hdisj, hT₁_card, hT₂_card]
    omega
  have hlt_card : K.1 < (Finset.univ.filter fun i ↦ v (e i).1 ≤ tVal).card := by
    have h1 : (T₁ ∪ T₂).card ≤ (Finset.univ.filter fun i ↦ v (e i).1 ≤ tVal).card :=
      Finset.card_le_card hle_sub
    omega
  exact (TauCeti.orderStatistic_le_iff K (fun i ↦ v (e i).1) tVal).mpr hlt_card

/-- Repaired inductive invariant for Appendix A.2: at every stage `j` and every surviving rank
`r.1 < s.sizes j`, the `r`-th best surviving process under `alg` at time `t_j` is dominated by
the `r`-th best surviving process under `greedyAlg s` on `alignMap s alg x` at time `t_j`. -/
theorem surviving_rank_le_aligned_greedy {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (x : PathSpace N T) :
    ∀ j : Fin k, ∀ r : Fin N, r.1 < s.sizes j →
      x (stagePerm s alg x j r) (s.timeFin j) ≤
        alignMap s alg x (greedyPerm s (alignMap s alg x) j r) (s.timeFin j) := by
  let y := alignMap s alg x
  have hbase : ∀ (m : ℕ) (hm : m < k),
      ∀ r : Fin N, r.1 < s.sizes ⟨m, hm⟩ →
        x (stagePerm s alg x ⟨m, hm⟩ r) (s.timeFin ⟨m, hm⟩) ≤
          y (greedyPerm s y ⟨m, hm⟩ r) (s.timeFin ⟨m, hm⟩) := by
    intro m hm
    induction m with
    | zero =>
      intro r hr
      let j₀ : Fin k := ⟨0, hm⟩
      let Sx := alg.selected x j₀
      let Sy := (greedyAlg s).selected y j₀
      have hy_eq : ∀ i, y i (s.timeFin j₀) = x i (s.timeFin j₀) := fun i ↦
        alignMap_eq_of_le_first s alg x i le_rfl
      have hSy_eq : Sy = topByValue (fun i ↦ x i (s.timeFin j₀)) Finset.univ (s.sizes j₀) := by
        simp only [Sy]
        rw [greedyAlg_selected_zero]
        exact topByValue_congr (s.sizes j₀) fun i _ ↦ hy_eq i
      have he : Fin N ≃ (Finset.univ : Finset (Fin N)) :=
        ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, fun i ↦ i.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have hsz_lt : s.sizes j₀ < N := s.sizes_lt_N j₀
      have hr_lt : r.1 < s.sizes j₀ := hr
      have hrN : r.1 < N := r.2
      let K : Fin N := ⟨N - 1 - r.1, by omega⟩
      have hK : K.1 + r.1 + 1 = N := by
        change (N - 1 - r.1) + r.1 + 1 = N
        omega
      have h1 : x (stagePerm s alg x j₀ r) (s.timeFin j₀) ≤
          TauCeti.orderStatistic K (fun i ↦ x (he i).1 (s.timeFin j₀)) :=
        rankOrderPerm_surviving_le_orderStatistic (fun i ↦ x i (s.timeFin j₀))
          he (Finset.subset_univ Sx) (by rw [alg.selected_card]; exact hr) K hK
      have h2 : TauCeti.orderStatistic K (fun i ↦ x (he i).1 (s.timeFin j₀)) ≤
          x (rankOrderPerm (fun i ↦ x i (s.timeFin j₀)) Sy r) (s.timeFin j₀) := by
        rw [hSy_eq]
        exact orderStatistic_le_greedyRank (fun i ↦ x i (s.timeFin j₀))
          (Finset.card_fin N) he hsz_lt.le hr K hK
      have hperm_eq : greedyPerm s y j₀ = rankOrderPerm (fun i ↦ x i (s.timeFin j₀)) Sy := by
        rw [greedyPerm_def, stagePerm_def]
        exact rankOrderPerm_congr Sy fun i _ ↦ hy_eq i
      rw [hperm_eq, hy_eq]
      exact h1.trans h2
    | succ m ih =>
      intro r hr
      have hm_lt : m < k := by omega
      let jPrev : Fin k := ⟨m, hm_lt⟩
      let jCur : Fin k := ⟨m + 1, hm⟩
      let nPrev := s.sizes jPrev
      let nCur := s.sizes jCur
      have hn_lt : nCur < nPrev := s.sizes_strictAnti (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have hnPrev_lt : nPrev < N := s.sizes_lt_N jPrev
      have hr_nCur : r.1 < nCur := hr
      have hnCur_pos : 0 < nCur := s.one_le_sizes jCur
      have hnPrev_pos : 0 < nPrev := lt_trans hnCur_pos hn_lt
      have hK_lt : nPrev - 1 - r.1 < nPrev := by omega
      let K : Fin nPrev := ⟨nPrev - 1 - r.1, hK_lt⟩
      have hK : K.1 + r.1 + 1 = nPrev := by
        change (nPrev - 1 - r.1) + r.1 + 1 = nPrev
        omega
      let SxPrev := alg.selected x jPrev
      let SyPrev := (greedyAlg s).selected y jPrev
      let SxCur := alg.selected x jCur
      let SyCur := (greedyAlg s).selected y jCur
      have hSxPrev_card : SxPrev.card = nPrev := alg.selected_card x jPrev
      have hSyPrev_card : SyPrev.card = nPrev := (greedyAlg s).selected_card y jPrev
      have hSxCur_sub : SxCur ⊆ SxPrev := alg.selected_succ_subset x hm
      have hSyCur_eq : SyCur = topByValue (fun i ↦ y i (s.timeFin jCur)) SyPrev nCur :=
        greedyAlg_selected_succ s y hm
      let ex : Fin nPrev ≃ SxPrev :=
        ⟨fun i ↦ ⟨stagePerm s alg x jPrev ⟨i.1, lt_trans i.2 hnPrev_lt⟩,
            (stagePerm_mem_iff s alg x jPrev _).mpr i.2⟩,
          fun a ↦ ⟨((stagePerm s alg x jPrev).symm a.1).1, by
            have ha := a.2
            rw [← (stagePerm_mem_iff s alg x jPrev _), Equiv.apply_symm_apply]
            exact ha⟩,
          fun i ↦ by ext; simp,
          fun a ↦ by ext; simp⟩
      let ey : Fin nPrev ≃ SyPrev :=
        ⟨fun i ↦ ⟨greedyPerm s y jPrev ⟨i.1, lt_trans i.2 hnPrev_lt⟩,
            (greedyPerm_mem_iff s y jPrev _).mpr i.2⟩,
          fun b ↦ ⟨((greedyPerm s y jPrev).symm b.1).1, by
            have hb := b.2
            rw [← (greedyPerm_mem_iff s y jPrev _), Equiv.apply_symm_apply]
            exact hb⟩,
          fun i ↦ by ext; simp,
          fun b ↦ by ext; simp⟩
      let a : Fin nPrev → ℝ := fun i ↦ x (ex i).1 (s.timeFin jPrev)
      let b : Fin nPrev → ℝ := fun i ↦ y (ey i).1 (s.timeFin jPrev)
      let c : Fin nPrev → ℝ := fun i ↦
        x (ex i).1 (s.timeFin jCur) - x (ex i).1 (s.timeFin jPrev)
      have hab : ∀ i, a i ≤ b i := fun i ↦ ih hm_lt ⟨i.1, lt_trans i.2 hnPrev_lt⟩ i.2
      have hac : (a + c) = fun i ↦ x (ex i).1 (s.timeFin jCur) := by
        ext i
        simp [a, c]
      have hbc : (b + c) = fun i ↦ y (ey i).1 (s.timeFin jCur) := by
        ext i
        have hlt1 : s.times jPrev < (s.timeFin jCur : ℕ) :=
          s.times_strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
        have hdiff := alignMap_increment_eq s alg x (r := m) hm (ey i).1 hlt1 le_rfl
        have hperm_y :
            stagePerm s alg x jPrev ((greedyPerm s y jPrev)⁻¹ (ey i).1) = (ex i).1 := by
          dsimp [ey, ex]
          rw [Equiv.symm_apply_apply]
        change y (ey i).1 (s.timeFin jCur) - y (ey i).1 (s.timeFin jPrev) = _ at hdiff
        rw [hperm_y] at hdiff
        dsimp [b, c]
        linarith
      have h1 : x (stagePerm s alg x jCur r) (s.timeFin jCur) ≤
          TauCeti.orderStatistic K (a + c) := by
        rw [hac]
        exact rankOrderPerm_surviving_le_orderStatistic (fun n ↦ x n (s.timeFin jCur))
          ex hSxCur_sub (by rw [alg.selected_card]; exact hr) K hK
      have h2 : TauCeti.orderStatistic K (a + c) ≤ TauCeti.orderStatistic K (b + c) :=
        orderStatistic_add_le_add a b c hab K
      have h3 : TauCeti.orderStatistic K (b + c) ≤
          y (greedyPerm s y jCur r) (s.timeFin jCur) := by
        rw [hbc, greedyPerm_def, stagePerm_def]
        change TauCeti.orderStatistic K (fun i ↦ y (ey i).1 (s.timeFin jCur)) ≤
          y (rankOrderPerm (fun n ↦ y n (s.timeFin jCur)) SyCur r) (s.timeFin jCur)
        rw [hSyCur_eq]
        exact orderStatistic_le_greedyRank (fun n ↦ y n (s.timeFin jCur))
          hSyPrev_card ey hn_lt.le hr K hK
      exact (h1.trans h2).trans h3
  intro j r hr
  exact hbase j.1 j.2 r hr

/-- Proposition `prop:greedy-dominance` (`Greedy Dominance under Alignment`): for every iterative
selection algorithm `alg` and every sample path `x : PathSpace N T`,
`alg.eval x ≤ (greedyAlg s).eval (alignMap s alg x)`. -/
theorem greedy_dominance {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (x : PathSpace N T) :
    alg.eval x ≤ (greedyAlg s).eval (alignMap s alg x) := by
  have hk_N : 0 < N := lt_of_lt_of_le (by omega) s.two_le_N
  let r₀ : Fin N := ⟨0, hk_N⟩
  have hr₀ : r₀.1 < s.sizes s.lastStage := by
    rw [s.sizes_lastStage]
    exact Nat.one_pos
  have hx_mem : stagePerm s alg x s.lastStage r₀ ∈ alg.selected x s.lastStage :=
    (stagePerm_mem_iff s alg x s.lastStage r₀).mpr hr₀
  have hy_mem : greedyPerm s (alignMap s alg x) s.lastStage r₀ ∈
      (greedyAlg s).selected (alignMap s alg x) s.lastStage :=
    (greedyPerm_mem_iff s (alignMap s alg x) s.lastStage r₀).mpr hr₀
  rw [alg.selected_lastStage_eq_singleton x, Finset.mem_singleton] at hx_mem
  rw [(greedyAlg s).selected_lastStage_eq_singleton (alignMap s alg x),
    Finset.mem_singleton] at hy_mem
  have hdom := surviving_rank_le_aligned_greedy s alg x s.lastStage r₀ hr₀
  rw [hx_mem, hy_mem, s.timeFin_lastStage] at hdom
  exact hdom

/-! ### 3. Main Theorem (`expected_alg_le_greedy`) and tail variant -/

private lemma abs_eval_le_sum_abs {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) (x : PathSpace N T) :
    |alg.eval x| ≤ ∑ i : Fin N, |x i (Fin.last T)| := by
  rw [IterativeSelectionAlg.eval_apply]
  exact Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i (Fin.last T)))
    (Finset.mem_univ (alg.evalIndex x))

private lemma integrable_eval_process {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : Fin N → Fin (T + 1) → Ω → ℝ) (hX_meas : ∀ i t, Measurable (X i t))
    (hX_int : ∀ i, Integrable (X i (Fin.last T)) P) :
    Integrable (fun ω ↦ alg.eval (fun i t ↦ X i t ω)) P := by
  have hmeas_proc : Measurable (fun ω (i : Fin N) (t : Fin (T + 1)) ↦ X i t ω) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦ hX_meas i t
  have hmeas_eval : Measurable (fun ω ↦ alg.eval (fun i t ↦ X i t ω)) :=
    alg.measurable_eval.comp hmeas_proc
  have hsum_int : Integrable (fun ω ↦ ∑ i : Fin N, ‖X i (Fin.last T) ω‖) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hX_int i).norm
  refine hsum_int.mono' hmeas_eval.aestronglyMeasurable ?_
  refine ae_of_all P fun ω ↦ ?_
  simpa [Real.norm_eq_abs] using abs_eval_le_sum_abs s alg (fun i t ↦ X i t ω)

/-- Main Theorem (Section 4): for `N` i.i.d. discrete-time processes `X i t ω` starting a.s. at `0`
with independent increments and integrable terminal values `X i (Fin.last T)`, the greedy selection
algorithm maximizes the expected value of the final selected process:
`∫ ω, alg.eval (fun i t ↦ X i t ω) ∂P ≤ ∫ ω, (greedyAlg s).eval (fun i t ↦ X i t ω) ∂P`. -/
theorem expected_alg_le_greedy {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin N → Fin (T + 1) → Ω → ℝ)
    (hX_meas : ∀ i t, Measurable (X i t))
    (hX_zero : ∀ i, ∀ᵐ ω ∂P, X i 0 ω = 0)
    (hX_indep : iIndepFun (fun i ω t ↦ X i t ω) P)
    (hX_ident : ∀ i j, IdentDistrib (fun ω t ↦ X i t ω) (fun ω t ↦ X j t ω) P P)
    (hX_inc : ∀ i, HasIndepIncrements (fun t ω ↦ X i t ω) P)
    (hX_int : ∀ i, Integrable (X i (Fin.last T)) P) :
    ∫ ω, alg.eval (fun i t ↦ X i t ω) ∂P ≤
      ∫ ω, (greedyAlg s).eval (fun i t ↦ X i t ω) ∂P := by
  have hmeas_proc : Measurable (fun ω (i : Fin N) (t : Fin (T + 1)) ↦ X i t ω) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦ hX_meas i t
  have hmeas_align : Measurable (fun ω ↦ alignMap s alg (fun i t ↦ X i t ω)) :=
    (measurable_alignMap s alg).comp hmeas_proc
  have hlaw := law_alignMap_eq s alg X hX_meas hX_zero hX_indep hX_ident hX_inc
  have hInt1 : Integrable (fun ω ↦ alg.eval (fun i t ↦ X i t ω)) P :=
    integrable_eval_process s alg X hX_meas hX_int
  have hIntGreedy : Integrable (fun ω ↦ (greedyAlg s).eval (fun i t ↦ X i t ω)) P :=
    integrable_eval_process s (greedyAlg s) X hX_meas hX_int
  have hIntGreedyPath : Integrable (greedyAlg s).eval (P.map (fun ω i t ↦ X i t ω)) :=
    (integrable_map_measure (greedyAlg s).measurable_eval.aestronglyMeasurable
      hmeas_proc.aemeasurable).mpr hIntGreedy
  have hInt2 : Integrable (fun ω ↦ (greedyAlg s).eval (alignMap s alg (fun i t ↦ X i t ω))) P :=
    (integrable_map_measure (greedyAlg s).measurable_eval.aestronglyMeasurable
      hmeas_align.aemeasurable).mp (hlaw ▸ hIntGreedyPath)
  have hmono : ∫ ω, alg.eval (fun i t ↦ X i t ω) ∂P ≤
      ∫ ω, (greedyAlg s).eval (alignMap s alg (fun i t ↦ X i t ω)) ∂P :=
    integral_mono hInt1 hInt2 fun ω ↦ greedy_dominance s alg (fun i t ↦ X i t ω)
  have heq : ∫ ω, (greedyAlg s).eval (alignMap s alg (fun i t ↦ X i t ω)) ∂P =
      ∫ ω, (greedyAlg s).eval (fun i t ↦ X i t ω) ∂P := by
    rw [← integral_map hmeas_align.aemeasurable (greedyAlg s).measurable_eval.aestronglyMeasurable,
      hlaw, integral_map hmeas_proc.aemeasurable (greedyAlg s).measurable_eval.aestronglyMeasurable]
  exact hmono.trans_eq heq

/-- Nonnegative positive-part Lebesgue integral dominance without any integrability hypothesis. -/
theorem lintegral_posPart_alg_le_greedy {N T k : ℕ} (s : SelectionSchedule N T k)
    (alg : IterativeSelectionAlg s)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin N → Fin (T + 1) → Ω → ℝ)
    (hX_meas : ∀ i t, Measurable (X i t))
    (hX_zero : ∀ i, ∀ᵐ ω ∂P, X i 0 ω = 0)
    (hX_indep : iIndepFun (fun i ω t ↦ X i t ω) P)
    (hX_ident : ∀ i j, IdentDistrib (fun ω t ↦ X i t ω) (fun ω t ↦ X j t ω) P P)
    (hX_inc : ∀ i, HasIndepIncrements (fun t ω ↦ X i t ω) P) :
    ∫⁻ ω, ENNReal.ofReal (alg.eval (fun i t ↦ X i t ω)) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal ((greedyAlg s).eval (fun i t ↦ X i t ω)) ∂P := by
  have hmeas_proc : Measurable (fun ω (i : Fin N) (t : Fin (T + 1)) ↦ X i t ω) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦ hX_meas i t
  have hmeas_align : Measurable (fun ω ↦ alignMap s alg (fun i t ↦ X i t ω)) :=
    (measurable_alignMap s alg).comp hmeas_proc
  have hlaw := law_alignMap_eq s alg X hX_meas hX_zero hX_indep hX_ident hX_inc
  have hmono : ∫⁻ ω, ENNReal.ofReal (alg.eval (fun i t ↦ X i t ω)) ∂P ≤
      ∫⁻ ω, ENNReal.ofReal ((greedyAlg s).eval (alignMap s alg (fun i t ↦ X i t ω))) ∂P :=
    lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (greedy_dominance s alg _)
  have heq :
      ∫⁻ ω, ENNReal.ofReal ((greedyAlg s).eval (alignMap s alg (fun i t ↦ X i t ω))) ∂P =
        ∫⁻ ω, ENNReal.ofReal ((greedyAlg s).eval (fun i t ↦ X i t ω)) ∂P := by
    have hmeas_ofReal :
        Measurable (fun y : PathSpace N T ↦ ENNReal.ofReal ((greedyAlg s).eval y)) :=
      ENNReal.measurable_ofReal.comp (greedyAlg s).measurable_eval
    rw [← lintegral_map hmeas_ofReal hmeas_align, hlaw, lintegral_map hmeas_ofReal hmeas_proc]
  exact hmono.trans_eq heq

/-! ### 4. Joint non-vacuity witness on a genuine i.i.d. process with independent increments -/

/-- Non-degenerate 2-stage schedule with `N = 3, T = 2, k = 2`, times `(1, 2)`, sizes `(2, 1)`. -/
def witnessSchedule : SelectionSchedule 3 2 2 where
  times := ![1, 2]
  sizes := ![2, 1]
  k_pos := by omega
  times_pos j := by fin_cases j <;> simp
  times_strictMono := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  times_last := rfl
  sizes_zero_lt := by decide
  sizes_strictAnti := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  sizes_last := rfl

/-- Fair symmetric Rademacher (`±1`) increment probability measure on `ℝ`. -/
noncomputable def witnessIncrementMeasure : Measure ℝ :=
  bernoulliMeasure (1 : ℝ) (-1 : ℝ) ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩

private instance : IsProbabilityMeasure witnessIncrementMeasure := by
  dsimp [witnessIncrementMeasure]
  infer_instance

/-- Joint product probability measure on `(Fin 3 → Fin 2 → ℝ)` giving `3` i.i.d. processes with
symmetric `±1` increments. -/
noncomputable def witnessProbMeasure : Measure (Fin 3 → Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 3 ↦ Measure.pi fun _ : Fin 2 ↦ witnessIncrementMeasure

private instance : IsProbabilityMeasure witnessProbMeasure := by
  dsimp [witnessProbMeasure]
  infer_instance

/-- Random-walk processes `X i t ω = ∑_{u < t} ω i u` starting at `X i 0 = 0`. -/
def witnessProcess (i : Fin 3) (t : Fin 3) (ω : Fin 3 → Fin 2 → ℝ) : ℝ :=
  ∑ u : Fin 2, if u.1 < t.1 then ω i u else 0

private lemma witness_hasIndepIncrements (i : Fin 3) :
    HasIndepIncrements (fun t ω ↦ witnessProcess i t ω) witnessProbMeasure := by
  intro n τ hτ
  have heval_i : MeasurePreserving (fun ω : Fin 3 → Fin 2 → ℝ ↦ ω i) witnessProbMeasure
      (Measure.pi fun _ : Fin 2 ↦ witnessIncrementMeasure) :=
    measurePreserving_eval
      (fun _ : Fin 3 ↦ Measure.pi fun _ : Fin 2 ↦ witnessIncrementMeasure) i
  have hpi : iIndepFun (fun (u : Fin 2) (d : Fin 2 → ℝ) ↦ d u)
      (Measure.pi fun _ : Fin 2 ↦ witnessIncrementMeasure) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hind_u : iIndepFun (fun (u : Fin 2) (ω : Fin 3 → Fin 2 → ℝ) ↦ ω i u)
      witnessProbMeasure := by
    have hm1 : ∀ u : Fin 2,
        AEMeasurable (fun ω : Fin 3 → Fin 2 → ℝ ↦ ω i u) witnessProbMeasure := fun u ↦
      ((measurable_pi_apply u).comp (measurable_pi_apply i)).aemeasurable
    have hm2 : ∀ u : Fin 2, AEMeasurable (fun d : Fin 2 → ℝ ↦ d u)
        (Measure.pi fun _ : Fin 2 ↦ witnessIncrementMeasure) := fun u ↦
      (measurable_pi_apply u).aemeasurable
    rw [iIndepFun_iff_map_fun_eq_pi_map hm2] at hpi
    rw [iIndepFun_iff_map_fun_eq_pi_map hm1]
    have hLHS :
        witnessProbMeasure.map (fun ω (u : Fin 2) ↦ ω i u) =
          (Measure.pi fun _ : Fin 2 ↦ witnessIncrementMeasure).map
            (fun (d : Fin 2 → ℝ) (u : Fin 2) ↦ d u) := by
      have hcomp :
          (fun (ω : Fin 3 → Fin 2 → ℝ) (u : Fin 2) ↦ ω i u) =
            (fun (d : Fin 2 → ℝ) (u : Fin 2) ↦ d u) ∘ (fun ω : Fin 3 → Fin 2 → ℝ ↦ ω i) := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
        (measurable_pi_apply i), heval_i.map_eq]
    rw [hLHS, hpi]
    congr 1
    ext u : 1
    have hu : (fun ω : Fin 3 → Fin 2 → ℝ ↦ ω i u) = (fun d : Fin 2 → ℝ ↦ d u) ∘ fun ω ↦ ω i :=
      rfl
    rw [hu, ← Measure.map_map (measurable_pi_apply u) (measurable_pi_apply i), heval_i.map_eq]
  let S : Fin n → Finset (Fin 2) := fun m ↦
    Finset.univ.filter fun u ↦ (τ m.castSucc).1 ≤ u.1 ∧ u.1 < (τ m.succ).1
  have hS_disj : Pairwise fun m₁ m₂ ↦ Disjoint (S m₁) (S m₂) := by
    intro m₁ m₂ hne
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hgt
    · have hle : τ m₁.succ ≤ τ m₂.castSucc := hτ (Fin.mk_le_mk.mpr (by omega))
      have hval : (τ m₁.succ).1 ≤ (τ m₂.castSucc).1 := hle
      omega
    · have hle : τ m₂.succ ≤ τ m₁.castSucc := hτ (Fin.mk_le_mk.mpr (by omega))
      have hval : (τ m₂.succ).1 ≤ (τ m₁.castSucc).1 := hle
      omega
  have hinc_eq : ∀ (m : Fin n) (ω : Fin 3 → Fin 2 → ℝ),
      witnessProcess i (τ m.succ) ω - witnessProcess i (τ m.castSucc) ω =
        ∑ u ∈ S m, ω i u := by
    intro m ω
    have hle : (τ m.castSucc).1 ≤ (τ m.succ).1 := hτ m.castSucc_le_succ
    simp only [witnessProcess, S]
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h1 : (τ m.castSucc).1 ≤ u.1 <;> by_cases h2 : u.1 < (τ m.succ).1
    · have h3 : ¬ u.1 < (τ m.castSucc).1 := by omega
      simp [h1, h2, h3]
    · have h3 : ¬ u.1 < (τ m.castSucc).1 := by omega
      simp [h1, h2, h3]
    · have h3 : u.1 < (τ m.castSucc).1 := by omega
      simp [h1, h2, h3]
    · have h4 : ¬ u.1 < (τ m.castSucc).1 := by omega
      simp [h1, h2, h4]
  simp_rw [hinc_eq]
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro Tsets s hs
  have hm_u : ∀ u : Fin 2, Measurable (fun ω : Fin 3 → Fin 2 → ℝ ↦ ω i u) := fun u ↦
    (measurable_pi_apply u).comp (measurable_pi_apply i)
  have hsum_meas : ∀ (A : Finset (Fin 2)),
      Measurable (fun ω : Fin 3 → Fin 2 → ℝ ↦ ∑ u ∈ A, ω i u) := fun A ↦
    Finset.measurable_sum A fun u _ ↦ hm_u u
  have hcomb_meas : ∀ (T₀ : Finset (Fin n)),
      Measurable (fun (ω : Fin 3 → Fin 2 → ℝ) (m : T₀) ↦ ∑ u ∈ S m.1, ω i u) := fun T₀ ↦
    measurable_pi_iff.mpr fun m ↦ hsum_meas (S m.1)
  have hind_set : ∀ (T₀ : Finset (Fin n)) (m : Fin n), m ∉ T₀ →
      IndepFun (fun (ω : Fin 3 → Fin 2 → ℝ) (k' : T₀) ↦ ∑ u ∈ S k'.1, ω i u)
        (fun ω ↦ ∑ u ∈ S m, ω i u) witnessProbMeasure := by
    intro T₀ m hm
    let B : Finset (Fin 2) := T₀.biUnion S
    have hdisj : Disjoint B (S m) := by
      rw [Finset.disjoint_left]
      intro u huB hum
      rw [Finset.mem_biUnion] at huB
      obtain ⟨k', hk', huk'⟩ := huB
      have hne : k' ≠ m := fun heq ↦ hm (heq ▸ hk')
      exact Finset.disjoint_left.mp (hS_disj hne) huk' hum
    have hind_BS := hind_u.indepFun_finset B (S m) hdisj hm_u
    let φ₁ : (B → ℝ) → (T₀ → ℝ) := fun d k' ↦
      ∑ u ∈ S k'.1, if h : u ∈ B then d ⟨u, h⟩ else 0
    let φ₂ : (S m → ℝ) → ℝ := fun d ↦ ∑ u : S m, d u
    have hφ₁ : Measurable φ₁ := measurable_pi_iff.mpr fun k' ↦
      Finset.measurable_sum (S k'.1) fun u _ ↦ by
        by_cases hu : u ∈ B
        · simp [hu, measurable_pi_apply]
        · simp [hu, measurable_const]
    have hφ₂ : Measurable φ₂ :=
      Finset.measurable_sum Finset.univ fun u _ ↦ measurable_pi_apply u
    have hc1 : (fun (ω : Fin 3 → Fin 2 → ℝ) (k' : T₀) ↦ ∑ u ∈ S k'.1, ω i u) =
        φ₁ ∘ (fun ω (u : B) ↦ ω i u.1) := by
      ext ω k'
      simp only [Function.comp_apply, φ₁]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have huB : u ∈ B := Finset.mem_biUnion.mpr ⟨k'.1, k'.2, hu⟩
      simp [huB]
    have hc2 : (fun ω : Fin 3 → Fin 2 → ℝ ↦ ∑ u ∈ S m, ω i u) =
        φ₂ ∘ (fun ω (u : S m) ↦ ω i u.1) := by
      ext ω
      simp only [Function.comp_apply, φ₂]
      exact (Finset.sum_coe_sort (S m) (fun u ↦ ω i u)).symm
    rw [hc1, hc2]
    exact hind_BS.comp hφ₁ hφ₂
  clear_value S
  induction Tsets using Finset.induction with
  | empty => simp
  | @insert m T₀ hm ih =>
    have hs_m : MeasurableSet (s m) := hs m (Finset.mem_insert_self m T₀)
    have hs_T₀ : ∀ k' ∈ T₀, MeasurableSet (s k') := fun k' hk' ↦
      hs k' (Finset.mem_insert_of_mem hk')
    have h_inter :
        (⋂ k' ∈ insert m T₀, (fun ω ↦ ∑ u ∈ S k', ω i u) ⁻¹' s k') =
          (fun ω ↦ ∑ u ∈ S m, ω i u) ⁻¹' s m ∩
            ((fun (ω : Fin 3 → Fin 2 → ℝ) (k' : T₀) ↦ ∑ u ∈ S k'.1, ω i u) ⁻¹'
              (Set.univ.pi fun k' : T₀ ↦ s k'.1)) := by
      ext ω
      simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_iInter, Set.mem_pi, Set.mem_univ, forall_true_left,
        Subtype.forall]
    have hpi_set : MeasurableSet (Set.univ.pi fun k' : T₀ ↦ s k'.1) :=
      MeasurableSet.univ_pi fun k' ↦ hs_T₀ k'.1 k'.2
    have hind_m := (hind_set T₀ m hm).symm
    have hind_meas := hind_m.measure_inter_preimage_eq_mul _ _ hs_m hpi_set
    have hT₀_eq :
        ((fun (ω : Fin 3 → Fin 2 → ℝ) (k' : T₀) ↦ ∑ u ∈ S k'.1, ω i u) ⁻¹'
            (Set.univ.pi fun k' : T₀ ↦ s k'.1)) =
          ⋂ k' ∈ T₀, (fun ω ↦ ∑ u ∈ S k', ω i u) ⁻¹' s k' := by
      ext ω
      simp
    rw [h_inter, hind_meas, hT₀_eq, ih hs_T₀, Finset.prod_insert hm]

/-- Joint consistency verification: every hypothesis of `expected_alg_le_greedy` holds on
`(witnessSchedule, witnessProbMeasure, witnessProcess)` for any `alg`, yielding the inequality. -/
theorem witness_expected_alg_le_greedy (alg : IterativeSelectionAlg witnessSchedule) :
    ∫ ω, alg.eval (fun i t ↦ witnessProcess i t ω) ∂witnessProbMeasure ≤
      ∫ ω, (greedyAlg witnessSchedule).eval (fun i t ↦ witnessProcess i t ω)
        ∂witnessProbMeasure := by
  have hX_meas : ∀ i t, Measurable (witnessProcess i t) := fun i t ↦ by
    refine Finset.measurable_sum Finset.univ fun u _ ↦ ?_
    by_cases hu : u.1 < t.1
    · simp only [hu, ↓reduceIte]
      exact (measurable_pi_apply u).comp (measurable_pi_apply i)
    · simp only [hu, ↓reduceIte]
      exact measurable_const
  have hX_zero : ∀ i, ∀ᵐ ω ∂witnessProbMeasure, witnessProcess i 0 ω = 0 := fun i ↦ by
    refine ae_of_all _ fun ω ↦ ?_
    simp [witnessProcess]
  have hX_indep : iIndepFun (fun i ω t ↦ witnessProcess i t ω) witnessProbMeasure := by
    let g : Fin 3 → (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun _ d t ↦
      ∑ u : Fin 2, if u.1 < t.1 then d u else 0
    have hg_meas : ∀ i, Measurable (g i) := fun i ↦ by
      refine measurable_pi_iff.mpr fun t ↦ Finset.measurable_sum Finset.univ fun u _ ↦ ?_
      by_cases hu : u.1 < t.1
      · simp [hu, measurable_pi_apply]
      · simp [hu, measurable_const]
    have hbase : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → Fin 2 → ℝ) ↦ ω i) witnessProbMeasure :=
      iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    exact hbase.comp g hg_meas
  have hX_ident : ∀ i j : Fin 3,
      IdentDistrib (fun ω t ↦ witnessProcess i t ω) (fun ω t ↦ witnessProcess j t ω)
        witnessProbMeasure witnessProbMeasure := by
    intro i j
    let φ : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun d t ↦ ∑ u : Fin 2, if u.1 < t.1 then d u else 0
    have hφ : Measurable φ := measurable_pi_iff.mpr fun t ↦
      Finset.measurable_sum Finset.univ fun u _ ↦ by
        by_cases hu : u.1 < t.1
        · simp [hu, measurable_pi_apply]
        · simp [hu, measurable_const]
    have heval_i : MeasurePreserving (fun ω : Fin 3 → Fin 2 → ℝ ↦ ω i) witnessProbMeasure
        (Measure.pi fun _ : Fin 2 ↦ witnessIncrementMeasure) :=
      measurePreserving_eval (fun _ : Fin 3 ↦ Measure.pi fun _ : Fin 2 ↦ witnessIncrementMeasure) i
    have heval_j : MeasurePreserving (fun ω : Fin 3 → Fin 2 → ℝ ↦ ω j) witnessProbMeasure
        (Measure.pi fun _ : Fin 2 ↦ witnessIncrementMeasure) :=
      measurePreserving_eval (fun _ : Fin 3 ↦ Measure.pi fun _ : Fin 2 ↦ witnessIncrementMeasure) j
    have hid_coord : IdentDistrib (fun ω : Fin 3 → Fin 2 → ℝ ↦ ω i)
        (fun ω : Fin 3 → Fin 2 → ℝ ↦ ω j) witnessProbMeasure witnessProbMeasure :=
      ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply j).aemeasurable,
        by rw [heval_i.map_eq, heval_j.map_eq]⟩
    exact hid_coord.comp hφ
  have hX_inc : ∀ i : Fin 3,
      HasIndepIncrements (fun t ω ↦ witnessProcess i t ω) witnessProbMeasure :=
    witness_hasIndepIncrements
  have hX_int : ∀ i : Fin 3,
      Integrable (witnessProcess i (Fin.last 2)) witnessProbMeasure := by
    intro i
    have hsupp : ∀ᵐ ω ∂witnessProbMeasure, |witnessProcess i (Fin.last 2) ω| ≤ 2 := by
      have hcoord : ∀ u : Fin 2, ∀ᵐ ω ∂witnessProbMeasure, ω i u = 1 ∨ ω i u = -1 := by
        intro u
        have heval_iu : MeasurePreserving (fun ω : Fin 3 → Fin 2 → ℝ ↦ ω i u) witnessProbMeasure
            witnessIncrementMeasure :=
          (measurePreserving_eval (fun _ : Fin 2 ↦ witnessIncrementMeasure) u).comp
            (measurePreserving_eval
              (fun _ : Fin 3 ↦ Measure.pi fun _ : Fin 2 ↦ witnessIncrementMeasure) i)
        have hmset : MeasurableSet ({1, -1} : Set ℝ) := by simp
        have hmeas_one : witnessIncrementMeasure ({1, -1} : Set ℝ) = 1 := by
          rw [witnessIncrementMeasure, bernoulliMeasure_apply_of_mem_of_mem] <;> simp
        have hae : ∀ᵐ x ∂witnessIncrementMeasure, x ∈ ({1, -1} : Set ℝ) := by
          rw [ae_iff]
          have hc : {a : ℝ | a ∉ ({1, -1} : Set ℝ)} = ({1, -1} : Set ℝ)ᶜ := rfl
          rw [hc, measure_compl hmset (measure_ne_top _ _), hmeas_one, measure_univ, tsub_self]
        exact heval_iu.quasiMeasurePreserving.ae hae
      have hall : ∀ᵐ ω ∂witnessProbMeasure, ∀ u : Fin 2, ω i u = 1 ∨ ω i u = -1 :=
        ae_all_iff.mpr hcoord
      filter_upwards [hall] with ω hω
      calc |witnessProcess i (Fin.last 2) ω|
          ≤ ∑ u : Fin 2, |if u.1 < (Fin.last 2).1 then ω i u else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u : Fin 2, (1 : ℝ) := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            rcases hω u with hu | hu <;> split_ifs <;> norm_num [hu]
        _ = 2 := by norm_num
    refine (integrable_const (2 : ℝ)).mono' (hX_meas i (Fin.last 2)).aestronglyMeasurable ?_
    filter_upwards [hsupp] with ω hω
    simpa [Real.norm_eq_abs] using hω
  exact expected_alg_le_greedy witnessSchedule alg witnessProcess hX_meas hX_zero hX_indep
    hX_ident hX_inc hX_int

end Papers.arxiv_2506_17941
