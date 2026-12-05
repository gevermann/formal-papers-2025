module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey A. Dobrynin, Aleksey N. Glebov, and
   H. Golmohammadi, "On restrained coalitions in graphs: bounds and exact values",
   arXiv:2512.11440 (v1), https://arxiv.org/abs/2512.11440v1. Original paper copyright (c) 2025 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2512_11440/README.md.
-/

public import PaperLib.Combinatorics.Domination.Coalition
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Restrained Coalition Numbers of Small Cycles

Exact evaluations and lower bounds for the restrained coalition number $RC(C_n)$ of small
cycles `cycleGraph n` for $3 \le n \le 11$:
- $RC(C_3) = 3$, $RC(C_4) = 4$ (the $n = 4$ case is recalled from
  `SimpleGraph.restrainedCoalitionNumber_cycleGraph_four`),
- $RC(C_5) = 3$, $RC(C_6) = 6$, $RC(C_7) = 5$, $RC(C_8) = 4$,
- $6 \le RC(C_9)$ and $6 \le RC(C_{10})$,
- $RC(C_{11}) = 5$.

## Main declarations

- `Papers.arxiv_2512_11440.restrainedCoalitionNumber_cycleGraph_three`
- `Papers.arxiv_2512_11440.restrainedCoalitionNumber_cycleGraph_four` (recalled from
  `PaperLib.Combinatorics.Domination.Coalition`)
- `Papers.arxiv_2512_11440.restrainedCoalitionNumber_cycleGraph_five`
- `Papers.arxiv_2512_11440.restrainedCoalitionNumber_cycleGraph_six`
- `Papers.arxiv_2512_11440.restrainedCoalitionNumber_cycleGraph_seven`
- `Papers.arxiv_2512_11440.restrainedCoalitionNumber_cycleGraph_eight`
- `Papers.arxiv_2512_11440.six_le_restrainedCoalitionNumber_cycleGraph_nine`
- `Papers.arxiv_2512_11440.six_le_restrainedCoalitionNumber_cycleGraph_ten`
- `Papers.arxiv_2512_11440.restrainedCoalitionNumber_cycleGraph_eleven`

## Source correspondence

Corresponds to the small-cycle cases ($3 \le n \le 11$) of `\label{HE}` (and the explicit
RD-partitions illustrated in `\label{Fig6}`, and `\label{Fig9}`)
in `Restrained_coalition.tex` (`arXiv:2512.11440v1`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_11440

open SimpleGraph

section Helpers

private lemma cycleGraph_closedNeighborFinset_card_le (n : ℕ) (v : Fin n) :
    ((cycleGraph n).closedNeighborFinset v).card ≤ 3 := by
  by_cases hn : n < 2
  · exact (Finset.card_le_univ _).trans (by simp; omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [closedNeighborFinset_def, cycleGraph_neighborFinset]
    exact (Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le (v - 1) ({v + 1} : Finset (Fin (m + 2)))
      simp at this ⊢
      omega)

private lemma card_le_three_mul_card_of_isDominatingSet_cycleGraph {n : ℕ} {D : Finset (Fin n)}
    (hD : (cycleGraph n).IsDominatingSet (D : Set (Fin n))) : n ≤ 3 * D.card := by
  rw [isDominatingSet_coe_iff_finsetClosedNeighborFinset_eq_univ,
    finsetClosedNeighborFinset_eq_biUnion_closedNeighborFinset] at hD
  calc
    n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
    _ = (D.biUnion (cycleGraph n).closedNeighborFinset).card := by rw [hD]
    _ ≤ ∑ v ∈ D, ((cycleGraph n).closedNeighborFinset v).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ D, 3 := Finset.sum_le_sum fun v _ ↦ cycleGraph_closedNeighborFinset_card_le n v
    _ = 3 * D.card := by simp [Nat.mul_comm]

private lemma cycleGraph_adj_iff_sub_or_add {n : ℕ} [NeZero n] (hn : 3 ≤ n) (v w : Fin n) :
    (cycleGraph n).Adj v w ↔ w = v - 1 ∨ w = v + 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (eq_sub_iff_add_eq.mpr rfl)
  · rcases h with rfl | rfl
    · have hadj := TauCeti.cycleGraph_adj_add_one hn (v - 1)
      rw [sub_add_cancel] at hadj
      exact hadj.symm
    · exact TauCeti.cycleGraph_adj_add_one hn v

private lemma even_card_sdiff_of_isRestrainedDominatingSet_cycleGraph {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) {R : Finset (Fin n)}
    (hR : (cycleGraph n).IsRestrainedDominatingSet (R : Set (Fin n))) :
    Even (Finset.univ \ R).card := by
  let U : Finset (Fin n) := Finset.univ \ R
  let A : Finset (Fin n) := U.filter fun v ↦ v + 1 ∉ R
  let B : Finset (Fin n) := U.filter fun v ↦ v - 1 ∉ R
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have hvU : v ∈ U := (Finset.mem_filter.mp hvA).1
    have hvR : v ∉ R := (Finset.mem_sdiff.mp hvU).2
    have h1 : v + 1 ∉ R := (Finset.mem_filter.mp hvA).2
    have h2 : v - 1 ∉ R := (Finset.mem_filter.mp hvB).2
    obtain ⟨w, hwR, hadj⟩ := hR.1 v (by simpa using hvR)
    rcases (cycleGraph_adj_iff_sub_or_add hn v w).mp hadj with rfl | rfl
    · exact h2 (by simpa using hwR)
    · exact h1 (by simpa using hwR)
  have hunion : A ∪ B = U := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, A, B]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hvU ↦ ?_⟩
    have hvR : v ∉ R := (Finset.mem_sdiff.mp hvU).2
    obtain ⟨w, hwR, hadj⟩ := hR.2 v (by simpa using hvR)
    rcases (cycleGraph_adj_iff_sub_or_add hn v w).mp hadj with rfl | rfl
    · exact Or.inr ⟨hvU, by simpa using hwR⟩
    · exact Or.inl ⟨hvU, by simpa using hwR⟩
  have hB_eq : B = A.image (· + 1) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image,
      U, A, B]
    refine ⟨fun ⟨hwR, hw1⟩ ↦ ⟨w - 1, ⟨hw1, by simpa [sub_add_cancel] using hwR⟩,
      sub_add_cancel w 1⟩, ?_⟩
    rintro ⟨v, ⟨hvR, hv1⟩, rfl⟩
    exact ⟨hv1, by simpa [add_sub_cancel_right] using hvR⟩
  have hcardB : B.card = A.card := by
    rw [hB_eq]
    exact Finset.card_image_of_injective A (add_left_injective 1)
  have hcardU : U.card = A.card + A.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hcardB]
  exact ⟨A.card, hcardU⟩

private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn : 4 ≤ n) (u : Fin n) : u + 1 ≠ u := by
  intro h
  have h1 : (1 : Fin n) = 0 := by simpa using congrArg (· - u) h
  have hv : (1 : Fin n).val = (0 : Fin n).val := congrArg Fin.val h1
  change 1 % n = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma fin_sub_one_ne_self {n : ℕ} [NeZero n] (hn : 4 ≤ n) (u : Fin n) : u - 1 ≠ u := by
  intro h
  exact fin_add_one_ne_self hn (u - 1) (by simpa using h.symm)

private lemma fin_one_add_one_eq_two {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    (1 + 1 : Fin n) = 2 := by
  ext
  change (1 % n + 1 % n) % n = 2 % n
  rw [Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt (show 1 + 1 < n by omega)]

private lemma fin_sub_one_ne_add_one {n : ℕ} [NeZero n] (hn : 4 ≤ n) (u : Fin n) :
    u - 1 ≠ u + 1 := by
  intro h
  have h2 : (1 + 1 : Fin n) = 0 := by
    have := congrArg (· + 1 - u) h
    simpa [sub_add_cancel, add_assoc] using this.symm
  rw [fin_one_add_one_eq_two hn] at h2
  have hv : (2 : Fin n).val = (0 : Fin n).val := congrArg Fin.val h2
  change 2 % n = 0 at hv
  rw [Nat.mod_eq_of_lt (show 2 < n by omega)] at hv
  omega

private lemma fin_sub_two_ne_add_one {n : ℕ} [NeZero n] (hn : 4 ≤ n) (u : Fin n) :
    u - 2 ≠ u + 1 := by
  intro h
  have h3 : (1 + 2 : Fin n) = 0 := by
    have := congrArg (· + 2 - u) h
    simpa [sub_add_cancel, add_assoc] using this.symm
  have h12 : (1 + 2 : Fin n) = 3 := by
    ext
    change (1 % n + 2 % n) % n = 3 % n
    rw [Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt (show 2 < n by omega),
      Nat.mod_eq_of_lt (show 1 + 2 < n by omega)]
  rw [h12] at h3
  have hv : (3 : Fin n).val = (0 : Fin n).val := congrArg Fin.val h3
  change 3 % n = 0 at hv
  rw [Nat.mod_eq_of_lt (show 3 < n by omega)] at hv
  omega

private lemma not_three_singletons_rdCoalition_cycleGraph {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {P : Finset (Fin n)} (hPn : ¬ (cycleGraph n).IsRestrainedDominatingSet (P : Set (Fin n)))
    {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haP : a ∉ P) (hbP : b ∉ P) (hcP : c ∉ P)
    (ha : (cycleGraph n).IsRestrainedDominatingSet ((P ∪ {a} : Finset (Fin n)) : Set (Fin n)))
    (hb : (cycleGraph n).IsRestrainedDominatingSet ((P ∪ {b} : Finset (Fin n)) : Set (Fin n)))
    (hc : (cycleGraph n).IsRestrainedDominatingSet ((P ∪ {c} : Finset (Fin n)) : Set (Fin n))) :
    False := by
  by_cases hPdom : (cycleGraph n).IsDominatingSet (P : Set (Fin n))
  · have hnres : ¬ ∀ v : Fin n, v ∉ (P : Set (Fin n)) →
        ∃ u : Fin n, u ∉ (P : Set (Fin n)) ∧ (cycleGraph n).Adj v u :=
      fun h ↦ hPn ⟨hPdom, h⟩
    push Not at hnres
    obtain ⟨y, hyP, hy_iso⟩ := hnres
    by_cases hay : a = y
    · have hby : b ≠ y := fun h ↦ hab (hay.trans h.symm)
      have hyPb : y ∉ ((P ∪ {b} : Finset (Fin n)) : Set (Fin n)) := by simp [hyP, hby.symm]
      obtain ⟨w, hwPb, hadj⟩ := hb.2 y hyPb
      exact hy_iso w (fun hwP ↦ hwPb (by simp [hwP])) hadj
    · have hyPa : y ∉ ((P ∪ {a} : Finset (Fin n)) : Set (Fin n)) := by
        simp [hyP, Ne.symm hay]
      obtain ⟨w, hwPa, hadj⟩ := ha.2 y hyPa
      exact hy_iso w (fun hwP ↦ hwPa (by simp [hwP])) hadj
  · rw [isDominatingSet_iff] at hPdom
    push Not at hPdom
    obtain ⟨u, huP, hu_n⟩ := hPdom
    have hmemN : ∀ {x : Fin n},
        (cycleGraph n).IsRestrainedDominatingSet ((P ∪ {x} : Finset (Fin n)) : Set (Fin n)) →
        x ∈ ({u - 1, u, u + 1} : Finset (Fin n)) := by
      intro x hx
      by_cases hux : u = x
      · simp [hux]
      · have huPx : u ∉ ((P ∪ {x} : Finset (Fin n)) : Set (Fin n)) := by simp [huP, hux]
        obtain ⟨w, hwPx, hadj⟩ := hx.1 u huPx
        have hwx : w = x := by
          rcases (by simpa using hwPx : w = x ∨ w ∈ P) with rfl | hwP
          · rfl
          · exact absurd hadj (hu_n w hwP)
        subst hwx
        rcases (cycleGraph_adj_iff_sub_or_add (by omega) u w).mp hadj with rfl | rfl <;> simp
    have hsub : ({a, b, c} : Finset (Fin n)) ⊆ {u - 1, u, u + 1} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hmemN ha
      · exact hmemN hb
      · exact hmemN hc
    have hcard3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have hcardN : ({u - 1, u, u + 1} : Finset (Fin n)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le u ({u + 1} : Finset (Fin n))
        simp at this ⊢
        omega)
    have heq : ({a, b, c} : Finset (Fin n)) = {u - 1, u, u + 1} :=
      Finset.eq_of_subset_of_card_le hsub (hcard3 ▸ hcardN)
    have hnotP : ∀ x ∈ ({u - 1, u, u + 1} : Finset (Fin n)), x ∉ P := by
      intro x hx
      rw [← heq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hRD : ∀ x ∈ ({u - 1, u, u + 1} : Finset (Fin n)),
        (cycleGraph n).IsRestrainedDominatingSet ((P ∪ {x} : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx
      rw [← heq] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hu_notP : u ∉ P := hnotP u (by simp)
    have hum_notP : u - 1 ∉ P := hnotP (u - 1) (by simp)
    have hup_notP : u + 1 ∉ P := hnotP (u + 1) (by simp)
    have hRDu : (cycleGraph n).IsRestrainedDominatingSet
        ((P ∪ {u} : Finset (Fin n)) : Set (Fin n)) := hRD u (by simp)
    have hRDup : (cycleGraph n).IsRestrainedDominatingSet
        ((P ∪ {u + 1} : Finset (Fin n)) : Set (Fin n)) := hRD (u + 1) (by simp)
    have hum_notPu : u - 1 ∉ ((P ∪ {u} : Finset (Fin n)) : Set (Fin n)) := by
      simp [hum_notP, fin_sub_one_ne_self hn u]
    obtain ⟨w₁, hw₁, hadj₁⟩ := hRDu.2 (u - 1) hum_notPu
    have hw₁_eq : w₁ = u - 2 := by
      rcases (cycleGraph_adj_iff_sub_or_add (by omega) (u - 1) w₁).mp hadj₁ with rfl | hwu
      · rw [sub_sub, fin_one_add_one_eq_two hn]
      · exfalso
        have : w₁ = u := by simpa [sub_add_cancel] using hwu
        exact hw₁ (by simp [this])
    have hum2_notP : u - 2 ∉ P := by
      intro hm
      exact hw₁ (by simp [hw₁_eq, hm])
    have hum_notPup : u - 1 ∉ ((P ∪ {u + 1} : Finset (Fin n)) : Set (Fin n)) := by
      simp [hum_notP, fin_sub_one_ne_add_one hn u]
    obtain ⟨w₂, hw₂, hadj₂⟩ := hRDup.1 (u - 1) hum_notPup
    have hw₂_eq : w₂ = u - 2 := by
      rcases (cycleGraph_adj_iff_sub_or_add (by omega) (u - 1) w₂).mp hadj₂ with rfl | hwu
      · rw [sub_sub, fin_one_add_one_eq_two hn]
      · exfalso
        have hw_u : w₂ = u := by simpa [sub_add_cancel] using hwu
        have hu_mem : u ∈ ((P ∪ {u + 1} : Finset (Fin n)) : Set (Fin n)) := hw_u ▸ hw₂
        simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff,
          Finset.mem_coe] at hu_mem
        rcases hu_mem with huP' | hup
        · exact hu_notP huP'
        · exact fin_add_one_ne_self hn u hup.symm
    have hum2_mem : u - 2 ∈ ((P ∪ {u + 1} : Finset (Fin n)) : Set (Fin n)) := hw₂_eq ▸ hw₂
    rcases (by simpa using hum2_mem : u - 2 = u + 1 ∨ u - 2 ∈ P) with hm_eq | hmP
    · exact fin_sub_two_ne_add_one hn u hm_eq
    · exact hum2_notP hmP

private lemma restrainedCoalitionNumber_cycleGraph_lt_of_bounds {n m k : ℕ} [NeZero n]
    (hn : 4 ≤ n) (hm : 3 ≤ m) (hrd : m ≤ (cycleGraph n).restrainedDominationNumber)
    (hk1 : n < 2 * k) (hk2 : n - k < 2 * (m - 2)) (hk3 : n + 6 ≤ 2 * k + m) :
    (cycleGraph n).restrainedCoalitionNumber < k := by
  by_contra hle
  push Not at hle
  obtain ⟨π, hπ, hcard⟩ :=
    (cycleGraph n).exists_isRDPartition_card_eq_restrainedCoalitionNumber
  have hkπ : k ≤ π.parts.card := hcard ▸ hle
  have hnondom : ∀ A ∈ π.parts,
      ¬ (cycleGraph n).IsRestrainedDominatingSet (A : Set (Fin n)) := by
    intro A hA hArd
    have h1 : A.card = 1 := hπ.2 A hA hArd
    have hmA : m ≤ A.card :=
      hrd.trans ((cycleGraph n).restrainedDominationNumber_le_of_isRestrainedDominatingSet hArd)
    omega
  have hcoal : ∀ A ∈ π.parts, ∃ B ∈ π.parts,
      B ≠ A ∧ (cycleGraph n).IsRDCoalition (A : Set (Fin n)) (B : Set (Fin n)) := by
    intro A hA
    obtain ⟨B, hB, hAB⟩ := hπ.1 A hA (hnondom A hA)
    exact ⟨B, hB, fun h ↦ hAB.ne (congrArg (fun X : Finset (Fin n) ↦ (X : Set (Fin n))) h.symm),
      hAB⟩
  let S₁ : Finset (Finset (Fin n)) := π.parts.filter fun A ↦ A.card = 1
  let S₂ : Finset (Finset (Fin n)) := π.parts.filter fun A ↦ 2 ≤ A.card ∧ A.card < m - 1
  let S₃ : Finset (Finset (Fin n)) := π.parts.filter fun A ↦ m - 1 ≤ A.card
  have h_split : π.parts.card = S₁.card + S₂.card + S₃.card := by
    simp only [S₁, S₂, S₃, Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hA)
    split_ifs <;> omega
  have h_sum_parts : ∑ A ∈ π.parts, A.card = n := by
    have := π.sum_card_parts
    simpa using this
  have h_weighted : S₁.card + 2 * S₂.card + (m - 1) * S₃.card ≤ n := by
    conv_rhs => rw [← h_sum_parts]
    simp only [S₁, S₂, S₃, Finset.card_filter, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun A hA ↦ ?_
    have hpos : 1 ≤ A.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hA)
    split_ifs <;> omega
  have hS₁_pos : 1 ≤ S₁.card := by
    by_contra h0
    have hS₁0 : S₁.card = 0 := by omega
    have htwo : ∀ A ∈ π.parts, 2 ≤ A.card := by
      intro A hA
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr (π.nonempty_of_mem_parts hA)
      by_contra hlt
      have hA1 : A ∈ S₁ := Finset.mem_filter.mpr ⟨hA, by omega⟩
      exact absurd (Finset.card_pos.mpr ⟨A, hA1⟩) (by omega)
    have h2n : 2 * π.parts.card ≤ n := by
      calc
        2 * π.parts.card = ∑ _ ∈ π.parts, 2 := by simp [Nat.mul_comm]
        _ ≤ ∑ A ∈ π.parts, A.card := Finset.sum_le_sum htwo
        _ = n := h_sum_parts
    omega
  have hS₃_pos : 1 ≤ S₃.card := by
    obtain ⟨A, hAS₁⟩ := Finset.card_pos.mp hS₁_pos
    have hAπ : A ∈ π.parts := (Finset.mem_filter.mp hAS₁).1
    have hA1 : A.card = 1 := (Finset.mem_filter.mp hAS₁).2
    obtain ⟨P, hPπ, _, hAP⟩ := hcoal A hAπ
    have hPcard : m - 1 ≤ P.card := by
      have hmAP : m ≤ (A ∪ P).card := hrd.trans <|
        (cycleGraph n).restrainedDominationNumber_le_of_isRestrainedDominatingSet
          (by simpa [Finset.coe_union] using hAP.isRestrainedDominatingSet_union)
      have hun : (A ∪ P).card ≤ A.card + P.card := Finset.card_union_le A P
      omega
    exact Finset.card_pos.mpr ⟨P, Finset.mem_filter.mpr ⟨hPπ, hPcard⟩⟩
  have hS₃_eq1 : S₃.card = 1 := by
    by_contra hne
    have h2 : 2 ≤ S₃.card := by omega
    have hmul : 2 * (m - 2) ≤ (m - 2) * S₃.card :=
      (Nat.mul_le_mul_left (m - 2) h2).trans_eq' (Nat.mul_comm (m - 2) 2)
    have hineq : S₂.card + (m - 2) * S₃.card ≤ n - k := by
      have : S₁.card + 2 * S₂.card + (S₃.card + (m - 2) * S₃.card) ≤ n := by
        calc
          S₁.card + 2 * S₂.card + (S₃.card + (m - 2) * S₃.card)
              = S₁.card + 2 * S₂.card + (1 + (m - 2)) * S₃.card := by ring
          _ = S₁.card + 2 * S₂.card + (m - 1) * S₃.card := by
              congr 2; omega
          _ ≤ n := h_weighted
      omega
    omega
  obtain ⟨P, hPS₃_eq⟩ := Finset.card_eq_one.mp hS₃_eq1
  have hP_in_S₃ : P ∈ S₃ := by simp [hPS₃_eq]
  have hPπ : P ∈ π.parts := (Finset.mem_filter.mp hP_in_S₃).1
  have hPm : m - 1 ≤ P.card := (Finset.mem_filter.mp hP_in_S₃).2
  have hS₁_ge3 : 3 ≤ S₁.card := by
    have hineq : S₂.card + (m - 2) * S₃.card ≤ n - k := by
      have : S₁.card + 2 * S₂.card + (S₃.card + (m - 2) * S₃.card) ≤ n := by
        calc
          S₁.card + 2 * S₂.card + (S₃.card + (m - 2) * S₃.card)
              = S₁.card + 2 * S₂.card + (1 + (m - 2)) * S₃.card := by ring
          _ = S₁.card + 2 * S₂.card + (m - 1) * S₃.card := by
              congr 2; omega
          _ ≤ n := h_weighted
      omega
    rw [hS₃_eq1, mul_one] at hineq
    omega
  obtain ⟨A₁, hA₁, A₂, hA₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < S₁.card)
  have hS₁_rem : 0 < ((S₁.erase A₁).erase A₂).card := by
    have hc1 := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨h12.symm, hA₂⟩)
    have hc2 := Finset.card_erase_add_one hA₁
    omega
  obtain ⟨A₃, hA₃'⟩ := Finset.card_pos.mp hS₁_rem
  have hA₃ : A₃ ∈ S₁ := Finset.erase_subset _ _ (Finset.erase_subset _ _ hA₃')
  have h23 : A₂ ≠ A₃ := (Finset.mem_erase.mp hA₃').1.symm
  have h13 : A₁ ≠ A₃ := (Finset.mem_erase.mp (Finset.erase_subset _ _ hA₃')).1.symm
  have get_pt : ∀ {A : Finset (Fin n)}, A ∈ S₁ → ∃ a : Fin n,
      A = {a} ∧ a ∉ P ∧
        (cycleGraph n).IsRestrainedDominatingSet ((P ∪ {a} : Finset (Fin n)) : Set (Fin n)) := by
    intro A hAS₁
    have hAπ : A ∈ π.parts := (Finset.mem_filter.mp hAS₁).1
    have hA1 : A.card = 1 := (Finset.mem_filter.mp hAS₁).2
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hA1
    have hAP_ne : A ≠ P := fun heq ↦ by rw [heq] at hA1; omega
    have hdisj : Disjoint A P := π.disjoint hAπ hPπ hAP_ne
    have haP : a ∉ P := Finset.disjoint_left.mp hdisj (by simp [ha_eq])
    obtain ⟨Q, hQπ, _, hAQ⟩ := hcoal A hAπ
    have hQm : m - 1 ≤ Q.card := by
      have hmAQ : m ≤ (A ∪ Q).card := hrd.trans <|
        (cycleGraph n).restrainedDominationNumber_le_of_isRestrainedDominatingSet
          (by simpa [Finset.coe_union] using hAQ.isRestrainedDominatingSet_union)
      have hun : (A ∪ Q).card ≤ A.card + Q.card := Finset.card_union_le A Q
      omega
    have hQP : Q = P := by
      have hQS₃ : Q ∈ S₃ := Finset.mem_filter.mpr ⟨hQπ, hQm⟩
      rwa [hPS₃_eq, Finset.mem_singleton] at hQS₃
    rw [hQP] at hAQ
    refine ⟨a, ha_eq, haP, ?_⟩
    have hrd' : (cycleGraph n).IsRestrainedDominatingSet
        ((A : Set (Fin n)) ∪ (P : Set (Fin n))) := hAQ.isRestrainedDominatingSet_union
    rw [ha_eq, Set.union_comm] at hrd'
    simpa [Finset.coe_union] using hrd'
  obtain ⟨a, rfl, haP, haRD⟩ := get_pt hA₁
  obtain ⟨b, rfl, hbP, hbRD⟩ := get_pt hA₂
  obtain ⟨c, rfl, hcP, hcRD⟩ := get_pt hA₃
  have hab : a ≠ b := fun h ↦ h12 (by simp [h])
  have hac : a ≠ c := fun h ↦ h13 (by simp [h])
  have hbc : b ≠ c := fun h ↦ h23 (by simp [h])
  exact not_three_singletons_rdCoalition_cycleGraph hn (hnondom P hPπ)
    hab hac hbc haP hbP hcP haRD hbRD hcRD

private def colorPart {n k : ℕ} (c : Fin n → Fin k) (j : Fin k) : Finset (Fin n) :=
  Finset.univ.filter fun v ↦ c v = j

private lemma le_restrainedCoalitionNumber_of_coloring {n k : ℕ} (c : Fin n → Fin k)
    (p : Fin k → Fin k)
    (hsurj : ∀ j : Fin k, ∃ v : Fin n, c v = j)
    (hcoal : ∀ j : Fin k, (cycleGraph n).IsRDCoalition
      ((colorPart c j : Finset (Fin n)) : Set (Fin n))
      ((colorPart c (p j) : Finset (Fin n)) : Set (Fin n))) :
    k ≤ (cycleGraph n).restrainedCoalitionNumber := by
  let parts : Finset (Finset (Fin n)) := Finset.univ.image (colorPart c)
  have hinj : Function.Injective (colorPart c) := by
    intro j₁ j₂ heq
    obtain ⟨v, hv⟩ := hsurj j₁
    have hv1 : v ∈ colorPart c j₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    have hv2 : v ∈ colorPart c j₂ := heq ▸ hv1
    exact hv.symm.trans (Finset.mem_filter.mp hv2).2
  let π : Finpartition (Finset.univ : Finset (Fin n)) :=
    Finpartition.ofExistsUnique parts (fun _ _ ↦ Finset.subset_univ _)
      (fun v _ ↦ ⟨colorPart c (c v),
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩,
        by
          rintro t ⟨ht, hvt⟩
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
          have hcj : c v = j := (Finset.mem_filter.mp hvt).2
          rw [hcj]⟩)
      (by
        intro hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        obtain ⟨v, hv⟩ := hsurj j
        exact Finset.notMem_empty v (hj ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩))
  have hpart : (cycleGraph n).IsRDPartition π := by
    refine ⟨fun A hA _ ↦ ?_, fun A hA hArd ↦ ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA
      exact ⟨colorPart c (p j), Finset.mem_image_of_mem _ (Finset.mem_univ _), hcoal j⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hA
      exact absurd hArd (hcoal j).not_isRestrainedDominatingSet_left
  have hcard : π.parts.card = k := by
    change parts.card = k
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  exact hcard ▸ card_le_restrainedCoalitionNumber_of_isRDPartition hpart

private lemma le_restrainedDominationNumber_cycleGraph_of_parity {n m : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hparity : ∀ r : ℕ, r ≤ n → n ≤ 3 * r → Even (n - r) → m ≤ r) :
    m ≤ (cycleGraph n).restrainedDominationNumber := by
  obtain ⟨R, hR, hcard⟩ :=
    (cycleGraph n).exists_isRestrainedDominatingSet_card_eq_restrainedDominationNumber
  have hdom := card_le_three_mul_card_of_isDominatingSet_cycleGraph hR.isDominatingSet
  have hev := even_card_sdiff_of_isRestrainedDominatingSet_cycleGraph hn hR
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ,
    Fintype.card_fin] at hev
  have hle : R.card ≤ n := (Finset.card_le_univ R).trans_eq (Fintype.card_fin n)
  exact hcard ▸ hparity R.card hle hdom hev

end Helpers

/-! ### Explicit Small-Cycle Restrained Coalition Numbers (`3 ≤ n ≤ 11`) -/

/-- The cycle $C_3 \cong K_3$ has restrained coalition number `3`. -/
theorem restrainedCoalitionNumber_cycleGraph_three :
    (cycleGraph 3).restrainedCoalitionNumber = 3 := by
  rw [cycleGraph_three_eq_top, restrainedCoalitionNumber_top, Fintype.card_fin]

/-- The cycle $C_4$ has restrained coalition number `4`. -/
theorem restrainedCoalitionNumber_cycleGraph_four :
    (cycleGraph 4).restrainedCoalitionNumber = 4 :=
  SimpleGraph.restrainedCoalitionNumber_cycleGraph_four

/-- The cycle $C_5$ has restrained coalition number `3`. -/
theorem restrainedCoalitionNumber_cycleGraph_five :
    (cycleGraph 5).restrainedCoalitionNumber = 3 := by
  have hlower : 3 ≤ (cycleGraph 5).restrainedCoalitionNumber := by
    let c : Fin 5 → Fin 3 := ![0, 1, 1, 2, 0]
    let p : Fin 3 → Fin 3 := ![2, 2, 0]
    exact le_restrainedCoalitionNumber_of_coloring c p (by decide) (by decide)
  have hrd : 3 ≤ (cycleGraph 5).restrainedDominationNumber :=
    le_restrainedDominationNumber_cycleGraph_of_parity (by omega)
      fun r _ _ ⟨t, ht⟩ ↦ by omega
  have hlt := restrainedCoalitionNumber_cycleGraph_lt_of_bounds (n := 5) (m := 3) (k := 4)
    (by omega) (by omega) hrd (by omega) (by omega) (by omega)
  omega

/-- The cycle $C_6$ has restrained coalition number `6`. -/
theorem restrainedCoalitionNumber_cycleGraph_six :
    (cycleGraph 6).restrainedCoalitionNumber = 6 := by
  refine le_antisymm ((cycleGraph 6).restrainedCoalitionNumber_le_card.trans_eq (by simp)) ?_
  have hpart :
      (cycleGraph 6).IsRDPartition (⊥ : Finpartition (Finset.univ : Finset (Fin 6))) := by
    refine ⟨fun A hA _ ↦ ?_, fun A hA _ ↦ ?_⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      have hex : ∀ x : Fin 6, (cycleGraph 6).IsRDCoalition
          (({x} : Finset (Fin 6)) : Set (Fin 6))
          (({x + 3} : Finset (Fin 6)) : Set (Fin 6)) := by decide
      exact ⟨{u + 3}, Finpartition.mem_bot_iff.mpr ⟨u + 3, Finset.mem_univ _, rfl⟩, hex u⟩
    · obtain ⟨u, _, rfl⟩ := Finpartition.mem_bot_iff.mp hA
      simp
  simpa [Finpartition.card_bot] using card_le_restrainedCoalitionNumber_of_isRDPartition hpart

/-- The cycle $C_7$ has restrained coalition number `5`. -/
theorem restrainedCoalitionNumber_cycleGraph_seven :
    (cycleGraph 7).restrainedCoalitionNumber = 5 := by
  have hlower : 5 ≤ (cycleGraph 7).restrainedCoalitionNumber := by
    let c : Fin 7 → Fin 5 := ![0, 1, 2, 3, 4, 1, 0]
    let p : Fin 5 → Fin 5 := ![3, 2, 1, 0, 1]
    exact le_restrainedCoalitionNumber_of_coloring c p (by decide) (by decide)
  have hrd : 3 ≤ (cycleGraph 7).restrainedDominationNumber :=
    le_restrainedDominationNumber_cycleGraph_of_parity (by omega)
      fun r _ _ _ ↦ by omega
  have hlt := restrainedCoalitionNumber_cycleGraph_lt_of_bounds (n := 7) (m := 3) (k := 6)
    (by omega) (by omega) hrd (by omega) (by omega) (by omega)
  omega

/-- The cycle $C_8$ has restrained coalition number `4`. -/
theorem restrainedCoalitionNumber_cycleGraph_eight :
    (cycleGraph 8).restrainedCoalitionNumber = 4 := by
  have hlower : 4 ≤ (cycleGraph 8).restrainedCoalitionNumber := by
    let c : Fin 8 → Fin 4 := ![0, 1, 2, 3, 0, 1, 1, 0]
    let p : Fin 4 → Fin 4 := ![3, 2, 1, 0]
    exact le_restrainedCoalitionNumber_of_coloring c p (by decide) (by decide)
  have hrd : 4 ≤ (cycleGraph 8).restrainedDominationNumber :=
    le_restrainedDominationNumber_cycleGraph_of_parity (by omega)
      fun r _ _ ⟨t, ht⟩ ↦ by omega
  have hlt := restrainedCoalitionNumber_cycleGraph_lt_of_bounds (n := 8) (m := 4) (k := 5)
    (by omega) (by omega) hrd (by omega) (by omega) (by omega)
  omega

/-- The cycle $C_9$ admits a 6-part RD-partition, so $6 \le RC(C_9)$. -/
theorem six_le_restrainedCoalitionNumber_cycleGraph_nine :
    6 ≤ (cycleGraph 9).restrainedCoalitionNumber := by
  let c : Fin 9 → Fin 6 := ![0, 1, 2, 3, 4, 5, 0, 1, 2]
  let p : Fin 6 → Fin 6 := ![3, 4, 5, 0, 1, 2]
  exact le_restrainedCoalitionNumber_of_coloring c p (by decide) (by decide)

/-- The cycle $C_{10}$ admits a 6-part RD-partition, so $6 \le RC(C_{10})$. -/
theorem six_le_restrainedCoalitionNumber_cycleGraph_ten :
    6 ≤ (cycleGraph 10).restrainedCoalitionNumber := by
  let c : Fin 10 → Fin 6 := ![0, 1, 2, 3, 0, 2, 4, 0, 5, 2]
  let p : Fin 6 → Fin 6 := ![1, 0, 4, 0, 2, 2]
  exact le_restrainedCoalitionNumber_of_coloring c p (by decide) (by decide)

/-- The cycle $C_{11}$ has restrained coalition number `5`. -/
theorem restrainedCoalitionNumber_cycleGraph_eleven :
    (cycleGraph 11).restrainedCoalitionNumber = 5 := by
  have hlower : 5 ≤ (cycleGraph 11).restrainedCoalitionNumber := by
    let c : Fin 11 → Fin 5 := ![0, 1, 2, 3, 4, 1, 0, 0, 1, 1, 0]
    let p : Fin 5 → Fin 5 := ![3, 2, 1, 0, 1]
    exact le_restrainedCoalitionNumber_of_coloring c p (by decide) (by decide)
  have hrd : 5 ≤ (cycleGraph 11).restrainedDominationNumber :=
    le_restrainedDominationNumber_cycleGraph_of_parity (by omega)
      fun r _ _ ⟨t, ht⟩ ↦ by omega
  have hlt := restrainedCoalitionNumber_cycleGraph_lt_of_bounds (n := 11) (m := 5) (k := 6)
    (by omega) (by omega) hrd (by omega) (by omega) (by omega)
  omega

end Papers.arxiv_2512_11440
