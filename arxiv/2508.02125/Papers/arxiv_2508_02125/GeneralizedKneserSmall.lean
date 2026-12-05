module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hau-Yi Lin, Wu-Hsiung Lin, Gerard Jennhwa
   Chang, "The zero blocking numbers of generalized Kneser graphs and generalized Johnson
   graphs", arXiv:2508.02125 (v1), https://arxiv.org/abs/2508.02125v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02125.Basic

/-!
# Zero Blocking Numbers of Generalized Kneser Graphs: Small Values and Bounds

This module formalizes the Section 2 small-value characterizations and upper/lower bounds on the
zero blocking number `B(K(n, k, a))` from `arXiv:2508.02125v1`:

1. **Small values (`B ≤ 2` and `B ≥ 3` threshold)**: exact formulas when `n ≤ 2k - a - 1`,
   `a = k - 1`, or `(n, a) = (2k, 0)`, and the `B(K(n, k, a)) ≥ 3` characterization via absence
   of isolated vertices and twins.
2. **Disjoint-sets upper bound**: `B(K(n, k, a)) ≤ m` when `m * k ≤ n` and
   `k + 1 ≤ (a + 1) * (m - 1)`.
3. **Ceiling lower bound (`2 * k < n + a`)**: `⌈(k - a) / (a + 1)⌉ + 2 ≤ B(K(n, k, a))` when
   `a + 2 ≤ k` and `2 * k < n + a`.
4. **Weak upper bound (`1 ≤ a ∨ n = k`)**: `B(K(n, k, a)) ≤ k - a + 2`.

All results are proved under standard Lean axioms.

## Main declarations (in `Papers.arxiv_2508_02125`)

- `zeroBlockingNumber_generalizedKneserGraph_of_le_two_mul_sub_one`
- `zeroBlockingNumber_generalizedKneserGraph_pred`
- `zeroBlockingNumber_generalizedKneserGraph_two_mul_zero`
- `three_le_zeroBlockingNumber_generalizedKneserGraph`
- `zeroBlockingNumber_generalizedKneserGraph_le_of_mul_le`
- `ceil_sub_div_add_one_add_two_le_zeroBlockingNumber_generalizedKneserGraph_of_lt`
- `zeroBlockingNumber_generalizedKneserGraph_le_sub_add_two_of_one_le_or_eq`

## Source correspondence

Corresponds to `arXiv:2508.02125`
(`2025-07-18-zero_blocking-K_n,k,a_-J_n,k,a_-whlin.tex`):
- Proposition `\label{small}` (L147–197):
  `(1)` `zeroBlockingNumber_generalizedKneserGraph_of_le_two_mul_sub_one`,
  `(2)` `zeroBlockingNumber_generalizedKneserGraph_pred`,
  `(3)` `zeroBlockingNumber_generalizedKneserGraph_two_mul_zero`,
  `(4)` `three_le_zeroBlockingNumber_generalizedKneserGraph`.
- Lemma `\label{Lemma 1}` (L203–216): `zeroBlockingNumber_generalizedKneserGraph_le_of_mul_le`.
- Lemma `\label{Lemma 2}` (`n > 2k - a` core, L220, L231–286):
  `ceil_sub_div_add_one_add_two_le_zeroBlockingNumber_generalizedKneserGraph_of_lt`.
- Theorem `\label{weak bound}` (`a ≥ 1 ∨ n = k` part, L305–326):
  `zeroBlockingNumber_generalizedKneserGraph_le_sub_add_two_of_one_le_or_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02125

open SimpleGraph Finset Function

/-! ### 1. Small Values and the `B ≥ 3` Threshold -/

section SmallCases

private lemma nonempty_finset_card_eq {n k : ℕ} (hk : k ≤ n) :
    Nonempty {s : Finset (Fin n) // s.card = k} := by
  obtain ⟨s, _, hs⟩ := (Finset.univ : Finset (Fin n)).exists_subset_card_eq (by simpa using hk)
  exact ⟨⟨s, hs⟩⟩

/-- When `k ≤ n` and `n + a + 1 ≤ 2 * k`, `K(n, k, a)` is edgeless on a nonempty vertex set, so
`B(K(n, k, a)) = 1`. -/
theorem zeroBlockingNumber_generalizedKneserGraph_of_le_two_mul_sub_one {n k a : ℕ}
    (hk : k ≤ n) (hle : n + a + 1 ≤ 2 * k) :
    (generalizedKneserGraph (Fin n) k a).zeroBlockingNumber = 1 := by
  have _ : Nonempty {s : Finset (Fin n) // s.card = k} := nonempty_finset_card_eq hk
  rw [generalizedKneserGraph_eq_bot_of_two_mul_gt_add (V := Fin n) (by simpa using hle)]
  exact zeroBlockingNumber_bot

/-- When `1 ≤ k ≤ n`, `K(n, k, k - 1)` is complete, so `B(K(n, k, k - 1)) = min (n - k + 1) 2`. -/
theorem zeroBlockingNumber_generalizedKneserGraph_pred {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (generalizedKneserGraph (Fin n) k (k - 1)).zeroBlockingNumber = min (n - k + 1) 2 := by
  rw [generalizedKneserGraph_pred (Fin n) hk]
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · rw [show min (k - k + 1) 2 = 1 by omega]
    refine zeroBlockingNumber_top_of_card_eq_one ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
    exact ⟨⟨Finset.univ, by simp⟩,
      fun s ↦ Subtype.ext (Finset.eq_univ_of_card s.1 (by simpa using s.2))⟩
  · rw [show min (n - k + 1) 2 = 2 by omega]
    refine zeroBlockingNumber_top ?_
    rw [Nat.card_eq_fintype_card]
    let u₀ : Fin (k + 1) := ⟨0, by omega⟩
    let u₁ : Fin (k + 1) := ⟨1, by omega⟩
    have hne : eraseCastFin hlt u₀ ≠ eraseCastFin hlt u₁ := fun heq ↦ by
      have h01 : u₀.val = u₁.val := congrArg Fin.val (eraseCastFin_injective hlt heq)
      simp [u₀, u₁] at h01
    exact Fintype.one_lt_card_iff.mpr ⟨eraseCastFin hlt u₀, eraseCastFin hlt u₁, hne⟩

/-- When `1 ≤ k`, `K(2k, k, 0)` is a perfect matching, so `B(K(2k, k, 0)) = 2`. -/
theorem zeroBlockingNumber_generalizedKneserGraph_two_mul_zero {k : ℕ} (hk : 1 ≤ k) :
    (generalizedKneserGraph (Fin (2 * k)) k 0).zeroBlockingNumber = 2 := by
  rw [generalizedKneserGraph_zero_right, ← generalizedJohnsonGraph_zero_right]
  obtain ⟨m, hm, ⟨e⟩⟩ := exists_iso_disjointUnion_top_fin_two_of_two_mul_zero
    (V := Fin (2 * k)) (k := k) (Fintype.card_fin (2 * k)) hk
  have hm_pos : 0 < m := by
    have hch : 0 < (Fintype.card (Fin (2 * k))).choose k := by
      rw [Fintype.card_fin]; exact Nat.choose_pos (by omega)
    omega
  have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  rw [e.zeroBlockingNumber_eq, zeroBlockingNumber_disjointUnion]
  have htop : (⊤ : SimpleGraph (Fin 2)).zeroBlockingNumber = 2 := zeroBlockingNumber_top (by simp)
  simp [htop]

private lemma not_hasTwinPair_generalizedKneserGraph {n k a : ℕ} (hk : a + 2 ≤ k)
    (hna : 2 * k ≤ n + a) (hne : (n, a) ≠ (2 * k, 0)) :
    ¬ (generalizedKneserGraph (Fin n) k a).HasTwinPair := by
  rintro ⟨A, B, hAB⟩
  have hAnB : (A.1 \ B.1).Nonempty := Finset.sdiff_nonempty.mpr fun h ↦
    hAB.ne (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [A.2, B.2])))
  have hBnA : (B.1 \ A.1).Nonempty := Finset.sdiff_nonempty.mpr fun h ↦
    hAB.ne (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [A.2, B.2])).symm)
  obtain ⟨x, hx⟩ := hAnB
  obtain ⟨y, hy⟩ := hBnA
  have hxA : x ∈ A.1 := (Finset.mem_sdiff.mp hx).1
  have hxB : x ∉ B.1 := (Finset.mem_sdiff.mp hx).2
  have hyB : y ∈ B.1 := (Finset.mem_sdiff.mp hy).1
  have hadj_iff : ∀ C : {s : Finset (Fin n) // s.card = k}, C ≠ A → C ≠ B →
      ((C.1 ∩ A.1).card ≤ a ↔ (C.1 ∩ B.1).card ≤ a) := by
    intro C hCA hCB
    have h1 := hAB.adj_iff hCA hCB
    rw [adj_comm (generalizedKneserGraph (Fin n) k a) A C,
      adj_comm (generalizedKneserGraph (Fin n) k a) B C] at h1
    simpa only [generalizedKneserGraph_adj_iff_of_lt (by omega : a < k)] using h1
  have hswap : ∀ {u v : Fin n}, u ∈ B.1 → v ∉ B.1 → (insert v (B.1.erase u) ∩ A.1).card ≤ a →
      False := by
    intro u v huB hvB hCA_le
    have hv_not_er : v ∉ B.1.erase u := fun h ↦ hvB (Finset.mem_of_mem_erase h)
    let C : {s : Finset (Fin n) // s.card = k} := ⟨insert v (B.1.erase u), by
      rw [Finset.card_insert_of_notMem hv_not_er, Finset.card_erase_of_mem huB, B.2]; omega⟩
    have hCA : C ≠ A := fun h ↦ by
      have hc : (insert v (B.1.erase u) ∩ A.1).card = k := by
        change (C.1 ∩ A.1).card = k; rw [h]; simpa using A.2
      omega
    have hCB : C ≠ B := fun h ↦
      hvB (by have : v ∈ C.1 := Finset.mem_insert_self v _; rwa [h] at this)
    have heqB : C.1 ∩ B.1 = B.1.erase u := by
      ext z
      simp only [C, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨hz, hzB⟩ ↦ hz.elim (fun hzv ↦ absurd (hzv ▸ hzB) hvB) fun h ↦ ⟨h.1, hzB⟩,
        fun ⟨hzu, hzB⟩ ↦ ⟨Or.inr ⟨hzu, hzB⟩, hzB⟩⟩
    have hCB_not : ¬ (C.1 ∩ B.1).card ≤ a := by
      rw [heqB, Finset.card_erase_of_mem huB, B.2]; omega
    exact hCB_not ((hadj_iff C hCA hCB).mp hCA_le)
  rcases eq_or_ne (A.1 ∩ B.1).card 0 with h0 | hpos
  · have hdisj : Disjoint A.1 B.1 :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
    have h2k_le : 2 * k ≤ n := by
      have hcard : (A.1 ∪ B.1).card = 2 * k := by
        rw [Finset.card_union_of_disjoint hdisj, A.2, B.2]; omega
      simpa [hcard] using (Finset.card_le_univ (A.1 ∪ B.1))
    rcases lt_or_eq_of_le h2k_le with hgt | heq
    · obtain ⟨z, hz⟩ : ((A.1 ∪ B.1)ᶜ).Nonempty := by
        rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin,
          Finset.card_union_of_disjoint hdisj, A.2, B.2]
        omega
      have hzA : z ∉ A.1 := fun h ↦ Finset.mem_compl.mp hz (Finset.mem_union_left _ h)
      have hzB : z ∉ B.1 := fun h ↦ Finset.mem_compl.mp hz (Finset.mem_union_right _ h)
      have hdz : Disjoint (insert z (B.1.erase y)) A.1 :=
        Finset.disjoint_insert_left.mpr ⟨hzA, hdisj.symm.mono_left (Finset.erase_subset _ _)⟩
      exact hswap hyB hzB
        (by rw [Finset.disjoint_iff_inter_eq_empty.mp hdz, Finset.card_empty]; omega)
    · have ha_pos : 1 ≤ a := by
        by_contra ha0
        exact hne (Prod.ext heq.symm (by omega))
      have hdB : B.1.erase y ∩ A.1 = ∅ :=
        Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left (Finset.erase_subset _ _))
      have hinter : insert x (B.1.erase y) ∩ A.1 = {x} := by
        simp [Finset.insert_inter_of_mem hxA, hdB]
      exact hswap hyB hxB (by rw [hinter, Finset.card_singleton]; exact ha_pos)
  · have hpos' : 0 < (A.1 ∩ B.1).card := Nat.pos_of_ne_zero hpos
    rcases le_or_gt (A.1 ∩ B.1).card a with hle_a | hgt_a
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos'
      have hwB : w ∈ B.1 := (Finset.mem_inter.mp hw).2
      have hinter : insert x (B.1.erase w) ∩ A.1 = insert x ((A.1 ∩ B.1).erase w) := by
        rw [Finset.insert_inter_of_mem hxA, Finset.inter_comm, Finset.inter_erase]
      have hnx : x ∉ (A.1 ∩ B.1).erase w := fun h ↦
        hxB (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).2
      have hcard_inter : (insert x (B.1.erase w) ∩ A.1).card = (A.1 ∩ B.1).card := by
        rw [hinter, Finset.card_insert_of_notMem hnx, Finset.card_erase_of_mem hw]; omega
      exact hswap hwB hxB (by omega)
    · have hcompl_card : (A.1 ∩ B.1).card - a ≤ ((A.1 ∪ B.1)ᶜ).card := by
        have hsum := card_union_add_card_compl A.1 B.1
        rw [A.2, B.2, Fintype.card_fin] at hsum; omega
      obtain ⟨Cset, hCcard, hAC, hBC, _⟩ := exists_finset_card_inter_triple A.1 B.1
        (p := 0) (q := (B.1 \ A.1).card) (r := a) (t := (A.1 ∩ B.1).card - a)
        (Nat.zero_le _) le_rfl (le_of_lt hgt_a) hcompl_card
      have hBdecomp := Finset.card_sdiff_add_card_inter B.1 A.1
      rw [Finset.inter_comm, B.2] at hBdecomp
      let C : {s : Finset (Fin n) // s.card = k} := ⟨Cset, by omega⟩
      have hCA_inter : (C.1 ∩ A.1).card ≤ a := by rw [Finset.inter_comm, hAC]; omega
      have hCA : C ≠ A := fun h ↦ by
        have hc : (C.1 ∩ A.1).card = k := by rw [h]; simpa using A.2
        omega
      have hBA_pos : 1 ≤ (B.1 \ A.1).card := Finset.card_pos.mpr ⟨y, hy⟩
      have hCB_inter : a + 1 ≤ (C.1 ∩ B.1).card := by rw [Finset.inter_comm, hBC]; omega
      have hCB : C ≠ B := fun h ↦ by
        have hc : (C.1 ∩ B.1).card = k := by rw [h]; simpa using B.2
        rw [Finset.inter_comm, hBC] at hc; omega
      exact (not_le_of_gt hCB_inter) ((hadj_iff C hCA hCB).mp hCA_inter)

/-- When `a + 2 ≤ k`, `2 * k ≤ n + a`, and `(n, a) ≠ (2 * k, 0)`, `K(n, k, a)` has neither
isolated vertices nor twin pairs, so `3 ≤ B(K(n, k, a))`. -/
theorem three_le_zeroBlockingNumber_generalizedKneserGraph {n k a : ℕ} (hk : a + 2 ≤ k)
    (hna : 2 * k ≤ n + a) (hne : (n, a) ≠ (2 * k, 0)) :
    3 ≤ (generalizedKneserGraph (Fin n) k a).zeroBlockingNumber := by
  have _ : Nonempty {s : Finset (Fin n) // s.card = k} := nonempty_finset_card_eq (by omega)
  refine three_le_zeroBlockingNumber_of_no_isolated_no_twins ?_
    (not_hasTwinPair_generalizedKneserGraph hk hna hne)
  intro s hiso
  obtain ⟨t, ht⟩ := exists_finset_card_inter_le_of_le (V := Fin n) (by omega : a < k)
    (by simpa using hna) s
  exact hiso t ht

end SmallCases

/-! ### 2. Disjoint-Sets Upper Bound -/

section UpperBound

/-- If `1 ≤ m`, `m * k ≤ n`, and `k + 1 ≤ (a + 1) * (m - 1)`, taking `m` pairwise disjoint
`k`-subsets shows `B(K(n, k, a)) ≤ m`. -/
theorem zeroBlockingNumber_generalizedKneserGraph_le_of_mul_le {n k a m : ℕ} (hm : 1 ≤ m)
    (hn : m * k ≤ n) (hk : k + 1 ≤ (a + 1) * (m - 1)) :
    (generalizedKneserGraph (Fin n) k a).zeroBlockingNumber ≤ m := by
  classical
  obtain ⟨W, hWdisj⟩ := exists_pairwiseDisjoint_finset_card_eq (n := n) (m := m) (k := k) hn
  let Wfin : Finset {s : Finset (Fin n) // s.card = k} := Finset.univ.image W
  have hWne : Wfin.Nonempty := by
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (by omega)
    exact Finset.image_nonempty.mpr Finset.univ_nonempty
  have hWcard : Wfin.card ≤ m := by
    simpa [Wfin] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := W))
  have hWblock : (generalizedKneserGraph (Fin n) k a).IsZeroBlockingSet (Wfin : Set _) := by
    refine isZeroBlockingSet_finset_of_forall_exists_adj hWne fun S hSW w hw hadj ↦ ?_
    rcases eq_or_ne k 0 with rfl | hkpos
    · exfalso
      have hSw : S = w := Subtype.ext (by
        rw [Finset.card_eq_zero.mp S.2, Finset.card_eq_zero.mp w.2])
      exact (generalizedKneserGraph (Fin n) 0 a).ne_of_adj hadj hSw
    · have hWinj : Injective W := fun i j hij ↦ by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [(W i).2]; omega : 0 < (W i).1.card)
        have hxj : x ∈ (W j).1 := by rw [← hij]; exact hx
        exact Finset.disjoint_left.mp (hWdisj hne) hx hxj
      rw [Finset.mem_image] at hw
      obtain ⟨i₀, _, rfl⟩ := hw
      by_contra hno
      push Not at hno
      have hle_inter : ∀ j : Fin m, j ≠ i₀ → a + 1 ≤ (S.1 ∩ (W j).1).card := by
        intro j hj
        have hjW : W j ∈ Wfin := Finset.mem_image_of_mem W (Finset.mem_univ j)
        have hnadj := hno (W j) hjW (fun h ↦ hj (hWinj h))
        have hSne : S ≠ W j := fun h ↦ hSW (by simpa [h] using hjW)
        rw [generalizedKneserGraph_adj] at hnadj
        by_contra hlt
        exact hnadj ⟨hSne, by omega⟩
      have hdisj_inter : (Finset.univ.erase i₀ : Set (Fin m)).PairwiseDisjoint
          fun j ↦ S.1 ∩ (W j).1 := fun i _ j _ hij ↦
        (hWdisj hij).mono inter_subset_right inter_subset_right
      have hsum_le : ∑ j ∈ Finset.univ.erase i₀, (S.1 ∩ (W j).1).card ≤ S.1.card := by
        rw [← Finset.card_biUnion hdisj_inter]
        exact Finset.card_le_card fun x hx ↦
          (Finset.mem_inter.mp (Finset.mem_biUnion.mp hx).choose_spec.2).1
      have hsum_ge : (m - 1) * (a + 1) ≤ ∑ j ∈ Finset.univ.erase i₀, (S.1 ∩ (W j).1).card := by
        have hconst : ∑ _ ∈ Finset.univ.erase i₀, (a + 1) = (m - 1) * (a + 1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
            smul_eq_mul]
        rw [← hconst]
        exact Finset.sum_le_sum fun j hj ↦ hle_inter j (Finset.ne_of_mem_erase hj)
      rw [S.2] at hsum_le
      have hmul : (a + 1) * (m - 1) ≤ k := by rw [Nat.mul_comm]; exact hsum_ge.trans hsum_le
      omega
  exact ((generalizedKneserGraph (Fin n) k a).zeroBlockingNumber_le_finset_card hWblock).trans
    hWcard

end UpperBound

/-! ### 3. Ceiling Lower Bound for `2 * k < n + a` -/

section LowerBound

private lemma exists_nested_subsets_of_antitone {α : Type*}
    (X : ℕ → Finset α) (d₀ M : ℕ) (hanti : ∀ ⦃i j⦄, i ≤ j → X j ⊆ X i)
    (hcard : ∀ t, d₀ ≤ t → t ≤ M → M - t ≤ (X t).card) :
    ∃ X' : ℕ → Finset α,
      (∀ t, d₀ ≤ t → X' t ⊆ X t) ∧
      (∀ t, d₀ ≤ t → (X' t).card = M - t) ∧
      (∀ ⦃i j⦄, i ≤ j → X' j ⊆ X' i) := by
  classical
  let g : ℕ → Finset α := Nat.rec ∅ fun r s ↦
    if h : r < M - d₀ ∧ (X (M - (r + 1)) \ s).Nonempty then insert h.2.choose s else s
  have hg_step (r : ℕ) : g r ⊆ g (r + 1) := by
    change g r ⊆
      if h : r < M - d₀ ∧ (X (M - (r + 1)) \ g r).Nonempty then insert h.2.choose (g r) else g r
    split_ifs
    · exact Finset.subset_insert _ _
    · exact Subset.rfl
  have hg_mono : ∀ ⦃r₁ r₂⦄, r₁ ≤ r₂ → g r₁ ⊆ g r₂ := fun r₁ r₂ hr ↦ by
    induction hr with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (hg_step _)
  have hg_props : ∀ r, r ≤ M - d₀ → (g r).card = r ∧ g r ⊆ X (M - r) := fun r hr ↦ by
    induction r with
    | zero => simp [g]
    | succ r ih =>
      obtain ⟨ih_card, ih_sub⟩ := ih (by omega)
      have hsub' : g r ⊆ X (M - (r + 1)) := ih_sub.trans (hanti (by omega))
      have hXc := hcard (M - (r + 1)) (by omega) (by omega)
      have hne : (X (M - (r + 1)) \ g r).Nonempty := Finset.sdiff_nonempty.mpr fun hsubX ↦ by
        have hle := Finset.card_le_card hsubX; omega
      change (if h : r < M - d₀ ∧ (X (M - (r + 1)) \ g r).Nonempty then
          insert h.2.choose (g r) else g r).card = r + 1 ∧
        (if h : r < M - d₀ ∧ (X (M - (r + 1)) \ g r).Nonempty then
          insert h.2.choose (g r) else g r) ⊆ X (M - (r + 1))
      split_ifs with hcond
      · have hmem := Finset.mem_sdiff.mp hcond.2.choose_spec
        exact ⟨by rw [Finset.card_insert_of_notMem hmem.2, ih_card],
          Finset.insert_subset_iff.mpr ⟨hmem.1, hsub'⟩⟩
      · exact absurd ⟨by omega, hne⟩ hcond
  refine ⟨fun t ↦ g (M - t), fun t ht ↦ ?_, fun t ht ↦ (hg_props (M - t) (by omega)).1,
    fun i j hij ↦ hg_mono (Nat.sub_le_sub_left hij M)⟩
  dsimp only
  by_cases htM : t ≤ M
  · have hsub := (hg_props (M - t) (by omega)).2
    have hMM : M - (M - t) = t := by omega
    rwa [hMM] at hsub
  · rw [show M - t = 0 by omega]; simp [g]

private lemma exists_two_kSubset_extensions {n k a : ℕ} (hak : a ≤ k) (hna : 2 * k < n + a)
    {A U : Finset (Fin n)} (hA : A.card = k) (hUlt : U.card < k) (hUA : (U ∩ A).card ≤ a) :
    ∃ Z₁ Z₂ : Finset (Fin n), Z₁ ≠ Z₂ ∧
      (U ⊆ Z₁ ∧ Z₁.card = k ∧ (Z₁ ∩ A).card ≤ a) ∧
      (U ⊆ Z₂ ∧ Z₂.card = k ∧ (Z₂ ∩ A).card ≤ a) := by
  have hA0_le : a - (U ∩ A).card ≤ (A \ U).card := by
    have := Finset.card_sdiff_add_card_inter A U
    rw [Finset.inter_comm, hA] at this; omega
  obtain ⟨A₀, hA₀sub, hA₀card⟩ := (A \ U).exists_subset_card_eq hA0_le
  let B₀ : Finset (Fin n) := (U ∪ A)ᶜ
  have hA₀B₀_disj : Disjoint A₀ B₀ := Finset.disjoint_left.mpr fun _ hxA₀ hxB₀ ↦
    (Finset.mem_compl.mp hxB₀) (Finset.mem_union_right _ (Finset.mem_sdiff.mp (hA₀sub hxA₀)).1)
  have hU_disj : Disjoint U (A₀ ∪ B₀) := Finset.disjoint_left.mpr fun _ hxU hxAB ↦
    (Finset.mem_union.mp hxAB).elim (fun h ↦ (Finset.mem_sdiff.mp (hA₀sub h)).2 hxU)
      (fun h ↦ (Finset.mem_compl.mp h) (Finset.mem_union_left _ hxU))
  have hpool_card : k - U.card + 1 ≤ (A₀ ∪ B₀).card := by
    have hsum := card_union_add_card_compl U A
    rw [hA, Fintype.card_fin] at hsum
    rw [Finset.card_union_of_disjoint hA₀B₀_disj, hA₀card]
    dsimp only [B₀]; omega
  obtain ⟨T₁, hT₁sub, hT₁card⟩ :=
    (A₀ ∪ B₀).exists_subset_card_eq (by omega : k - U.card ≤ (A₀ ∪ B₀).card)
  obtain ⟨x, hxT₁⟩ := Finset.card_pos.mp (by omega : 0 < T₁.card)
  have hrem_ne : ((A₀ ∪ B₀) \ T₁).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦ by
    have := Finset.card_le_card hsub; omega
  obtain ⟨y, hy⟩ := hrem_ne
  have hy_pool : y ∈ A₀ ∪ B₀ := (Finset.mem_sdiff.mp hy).1
  have hyT₁ : y ∉ T₁ := (Finset.mem_sdiff.mp hy).2
  let T₂ : Finset (Fin n) := insert y (T₁.erase x)
  have hT₂sub : T₂ ⊆ A₀ ∪ B₀ :=
    Finset.insert_subset_iff.mpr ⟨hy_pool, (Finset.erase_subset x T₁).trans hT₁sub⟩
  have hT₂card : T₂.card = k - U.card := by
    have hyer : y ∉ T₁.erase x := fun h ↦ hyT₁ (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hyer, Finset.card_erase_of_mem hxT₁, hT₁card]; omega
  have hprops : ∀ T : Finset (Fin n), T ⊆ A₀ ∪ B₀ → T.card = k - U.card →
      U ⊆ U ∪ T ∧ (U ∪ T).card = k ∧ ((U ∪ T) ∩ A).card ≤ a := by
    intro T hTsub hTcard
    refine ⟨Finset.subset_union_left,
      by rw [Finset.card_union_of_disjoint (hU_disj.mono_right hTsub), hTcard]; omega, ?_⟩
    have hinter_sub : (U ∪ T) ∩ A ⊆ (U ∩ A) ∪ A₀ := by
      intro z hz
      rw [Finset.mem_inter] at hz
      rcases Finset.mem_union.mp hz.1 with hzU | hzT
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzU, hz.2⟩)
      · rcases Finset.mem_union.mp (hTsub hzT) with hzA₀ | hzB₀
        · exact Finset.mem_union_right _ hzA₀
        · exact absurd (Finset.mem_union_right _ hz.2) (Finset.mem_compl.mp hzB₀)
    have hcard_le := (Finset.card_le_card hinter_sub).trans (Finset.card_union_le _ _)
    rw [hA₀card] at hcard_le; omega
  refine ⟨U ∪ T₁, U ∪ T₂, ?_, hprops T₁ hT₁sub hT₁card, hprops T₂ hT₂sub hT₂card⟩
  intro heq
  have hy_in2 : y ∈ U ∪ T₂ := Finset.mem_union_right _ (Finset.mem_insert_self y _)
  rw [← heq] at hy_in2
  exact (Finset.mem_union.mp hy_in2).elim
    (fun hyU ↦ Finset.disjoint_left.mp hU_disj hyU hy_pool) (fun hyT₁' ↦ hyT₁ hyT₁')

private lemma exists_kSubset_extension {n k a : ℕ} (hak : a ≤ k) (hna : 2 * k < n + a)
    {A U : Finset (Fin n)} (hA : A.card = k) (hUle : U.card ≤ k) (hUA : (U ∩ A).card ≤ a) :
    ∃ Z : Finset (Fin n), U ⊆ Z ∧ Z.card = k ∧ (Z ∩ A).card ≤ a := by
  rcases eq_or_lt_of_le hUle with hUeq | hUlt
  · exact ⟨U, Subset.rfl, hUeq, hUA⟩
  · obtain ⟨Z₁, _, _, h1, _⟩ := exists_two_kSubset_extensions hak hna hA hUlt hUA
    exact ⟨Z₁, h1⟩

private lemma exists_mate_and_witnesses {n k a : ℕ} (hk : a + 2 ≤ k) (hna : 2 * k < n + a)
    {W : Finset {s : Finset (Fin n) // s.card = k}}
    (hW : (generalizedKneserGraph (Fin n) k a).IsMinimumZeroBlockingSet (W : Set _))
    (hm2 : 2 ≤ W.card) (hkm : (a + 1) * (W.card - 1) ≤ k)
    {w₁ : {s : Finset (Fin n) // s.card = k}} (hw₁ : w₁ ∈ W) :
    ∃ w₂ ∈ W.erase w₁,
      (generalizedKneserGraph (Fin n) k a).Adj w₂ w₁ ∧
      (∀ w ∈ W.erase w₁, w ≠ w₂ → a + 1 ≤ (w₂.1 ∩ w.1).card) ∧
      ∃ P : {s : Finset (Fin n) // s.card = k} → Finset (Fin n),
        (((W.erase w₁).biUnion P) ∩ w₁.1).card ≤ a ∧
        ∀ w ∈ W.erase w₁, P w ⊆ w₂.1 ∧ P w ⊆ w.1 ∧ (P w).card = a + 1 := by
  classical
  let W' := W.erase w₁
  have hW'ne : W'.Nonempty := by rw [← Finset.card_pos, Finset.card_erase_of_mem hw₁]; omega
  let d : {s : Finset (Fin n) // s.card = k} → ℕ := fun w ↦ (w.1 \ w₁.1).card
  let d₀ : ℕ := W'.inf' hW'ne d
  obtain ⟨w₀, hw₀, hd₀_eq⟩ := Finset.exists_mem_eq_inf' hW'ne d
  have hd_pos : ∀ w ∈ W', 0 < d w := fun w hw ↦ Finset.card_pos.mpr
    (Finset.sdiff_nonempty.mpr fun hsub ↦ Finset.ne_of_mem_erase hw
      (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [w.2, w₁.2]))))
  have hd₀_pos : 0 < d₀ := by dsimp only [d₀]; rw [hd₀_eq]; exact hd_pos w₀ hw₀
  have hY : ∀ w : {s : Finset (Fin n) // s.card = k},
      ∃ S : Finset (Fin n), S ⊆ w.1 \ w₁.1 ∧ S.card = min (a + 1) (d w) :=
    fun w ↦ (w.1 \ w₁.1).exists_subset_card_eq (Nat.min_le_right _ _)
  let Y : {s : Finset (Fin n) // s.card = k} → Finset (Fin n) := fun w ↦ (hY w).choose
  have hYsub (w) : Y w ⊆ w.1 \ w₁.1 := (hY w).choose_spec.1
  have hYcard (w) : (Y w).card = min (a + 1) (d w) := (hY w).choose_spec.2
  let S (t : ℕ) : Finset {s : Finset (Fin n) // s.card = k} := W'.filter (fun w ↦ d w ≤ t)
  let X (t : ℕ) : Finset (Fin n) := w₁.1 \ (S t).biUnion (fun w ↦ w₁.1 \ w.1)
  have hX_anti : ∀ ⦃i j⦄, i ≤ j → X j ⊆ X i := fun i j hij ↦
    Finset.sdiff_subset_sdiff Subset.rfl (Finset.biUnion_subset_biUnion_of_subset_left _ fun w hw ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hij⟩)
  have hsdiff_eq (w : {s : Finset (Fin n) // s.card = k}) : (w₁.1 \ w.1).card = d w := by
    have h1 := Finset.card_sdiff_add_card_inter w₁.1 w.1
    have h2 := Finset.card_sdiff_add_card_inter w.1 w₁.1
    rw [Finset.inter_comm] at h1; rw [w₁.2] at h1; rw [w.2] at h2; dsimp only [d]; omega
  have hX_card : ∀ t, d₀ ≤ t → t ≤ a + 1 → (a + 1) - t ≤ (X t).card := by
    intro t _ ht_le
    have hunion_card : ((S t).biUnion (fun w ↦ w₁.1 \ w.1)).card ≤ (W.card - 1) * t := by
      calc ((S t).biUnion (fun w ↦ w₁.1 \ w.1)).card
          ≤ ∑ w ∈ S t, (w₁.1 \ w.1).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ S t, t := Finset.sum_le_sum fun w hw ↦ by
            rw [hsdiff_eq]; exact (Finset.mem_filter.mp hw).2
        _ = (S t).card * t := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ W'.card * t := Nat.mul_le_mul_right t
            (Finset.card_le_card (Finset.filter_subset _ _))
        _ = (W.card - 1) * t := by rw [Finset.card_erase_of_mem hw₁]
    have hmul_le : (a + 1 - t) + (W.card - 1) * t ≤ k := by
      have h1 : (a + 1 - t) * 1 ≤ (a + 1 - t) * (W.card - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : (a + 1 - t) * (W.card - 1) + (W.card - 1) * t = (a + 1) * (W.card - 1) := by
        rw [Nat.mul_comm (W.card - 1) t, ← Nat.add_mul, Nat.sub_add_cancel ht_le]
      omega
    have hs1 := Finset.card_sdiff_add_card_inter w₁.1 ((S t).biUnion (fun w ↦ w₁.1 \ w.1))
    have hs2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := w₁.1)
      (s₂ := (S t).biUnion (fun w ↦ w₁.1 \ w.1)))
    rw [w₁.2] at hs1
    change a + 1 - t ≤ (w₁.1 \ (S t).biUnion fun w ↦ w₁.1 \ w.1).card; omega
  obtain ⟨X', hX'sub, hX'card, hX'anti⟩ :=
    exists_nested_subsets_of_antitone X d₀ (a + 1) hX_anti hX_card
  let P (w : {s : Finset (Fin n) // s.card = k}) : Finset (Fin n) := Y w ∪ X' (d w)
  have hP_sub_w (w : {s : Finset (Fin n) // s.card = k}) (hw : w ∈ W') : P w ⊆ w.1 := by
    refine Finset.union_subset ((hYsub w).trans Finset.sdiff_subset) fun x hx ↦ ?_
    have hxX := Finset.mem_sdiff.mp (hX'sub (d w) (Finset.inf'_le d hw) hx)
    by_contra hnw
    exact hxX.2 (Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, le_rfl⟩,
      Finset.mem_sdiff.mpr ⟨hxX.1, hnw⟩⟩)
  have hP_card (w : {s : Finset (Fin n) // s.card = k}) (hw : w ∈ W') :
      (P w).card = a + 1 := by
    have hd₀_w : d₀ ≤ d w := Finset.inf'_le d hw
    have hdisj : Disjoint (Y w) (X' (d w)) := Finset.disjoint_left.mpr fun _ hxY hxX' ↦
      (Finset.mem_sdiff.mp (hYsub w hxY)).2 (Finset.mem_sdiff.mp (hX'sub (d w) hd₀_w hxX')).1
    rw [Finset.card_union_of_disjoint hdisj, hYcard w, hX'card (d w) hd₀_w]; omega
  let Z : Finset (Fin n) := (W'.biUnion Y) ∪ X' d₀
  have hP_sub_Z (w : {s : Finset (Fin n) // s.card = k}) (hw : w ∈ W') : P w ⊆ Z :=
    Finset.union_subset (Finset.subset_union_left.trans' (Finset.subset_biUnion_of_mem Y hw))
      ((hX'anti (Finset.inf'_le d hw)).trans Finset.subset_union_right)
  have hZ_sub_biUnion : Z ⊆ W'.biUnion P := Finset.union_subset
    (fun _ hx ↦ let ⟨w, hw, hxw⟩ := Finset.mem_biUnion.mp hx
      Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_union_left _ hxw⟩)
    (fun _ hx ↦ by
      dsimp only [d₀] at hx; rw [hd₀_eq] at hx
      exact Finset.mem_biUnion.mpr ⟨w₀, hw₀, Finset.mem_union_right _ hx⟩)
  have hZ_card : Z.card ≤ k := by
    calc Z.card ≤ (W'.biUnion P).card := Finset.card_le_card hZ_sub_biUnion
      _ ≤ ∑ w ∈ W', (P w).card := Finset.card_biUnion_le
      _ = ∑ _ ∈ W', (a + 1) := Finset.sum_congr rfl fun w hw ↦ hP_card w hw
      _ = (W.card - 1) * (a + 1) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hw₁]
      _ ≤ k := by rw [Nat.mul_comm]; exact hkm
  have hZw₁_inter : (Z ∩ w₁.1).card ≤ a := by
    have hinter_sub : Z ∩ w₁.1 ⊆ X' d₀ := fun x hx ↦ by
      rw [Finset.mem_inter] at hx
      rcases Finset.mem_union.mp hx.1 with hxY | hxX'
      · obtain ⟨w, _, hxw⟩ := Finset.mem_biUnion.mp hxY
        exact absurd hx.2 (Finset.mem_sdiff.mp (hYsub w hxw)).2
      · exact hxX'
    have hcard := (Finset.card_le_card hinter_sub).trans (le_of_eq (hX'card d₀ le_rfl))
    omega
  obtain ⟨Z', hZZ', hZ'card, hZ'w₁⟩ :=
    exists_kSubset_extension (by omega : a ≤ k) hna w₁.2 hZ_card hZw₁_inter
  let w₂ : {s : Finset (Fin n) // s.card = k} := ⟨Z', hZ'card⟩
  have hw₂_ne_w₁ : w₂ ≠ w₁ := fun h ↦ by
    have hc : (Z' ∩ w₁.1).card = k := by change (w₂.1 ∩ w₁.1).card = k; rw [h]; simpa using w₁.2
    omega
  have hw₂_adj_w₁ : (generalizedKneserGraph (Fin n) k a).Adj w₂ w₁ :=
    (generalizedKneserGraph_adj_iff_of_lt (by omega : a < k) w₂ w₁).mpr hZ'w₁
  have hw₂_nonadj : ∀ w ∈ W', a + 1 ≤ (w₂.1 ∩ w.1).card := fun w hw ↦ by
    have hsub := Finset.subset_inter ((hP_sub_Z w hw).trans hZZ') (hP_sub_w w hw)
    simpa [hP_card w hw] using Finset.card_le_card hsub
  have hw₂_mem : w₂ ∈ W := by
    by_contra hnw₂
    obtain ⟨w', hw'W, hw'ne, hw'adj⟩ := hW.forall_exists_adj hnw₂ hw₁ hw₂_adj_w₁
    have hle := hw₂_nonadj w' (Finset.mem_erase.mpr ⟨hw'ne, hw'W⟩)
    rw [generalizedKneserGraph_adj_iff_of_lt (by omega : a < k)] at hw'adj; omega
  refine ⟨w₂, Finset.mem_erase.mpr ⟨hw₂_ne_w₁, hw₂_mem⟩, hw₂_adj_w₁,
    fun w hw _ ↦ hw₂_nonadj w hw, P, ?_, fun w hw ↦ ⟨(hP_sub_Z w hw).trans hZZ',
      hP_sub_w w hw, hP_card w hw⟩⟩
  have hbi_sub : W'.biUnion P ⊆ Z := Finset.biUnion_subset.mpr fun w hw ↦ hP_sub_Z w hw
  exact (Finset.card_le_card (Finset.inter_subset_inter_right hbi_sub)).trans hZw₁_inter

/-- When `a + 2 ≤ k` and `2 * k < n + a`, `⌈(k - a) / (a + 1)⌉ + 2 ≤ B(K(n, k, a))`. -/
theorem ceil_sub_div_add_one_add_two_le_zeroBlockingNumber_generalizedKneserGraph_of_lt
    {n k a : ℕ} (hk : a + 2 ≤ k) (hna : 2 * k < n + a) :
    Nat.ceil (((k - a : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ)) + 2 ≤
      (generalizedKneserGraph (Fin n) k a).zeroBlockingNumber := by
  classical
  have _ : Nonempty {s : Finset (Fin n) // s.card = k} := nonempty_finset_card_eq (by omega)
  by_contra hlt
  push Not at hlt
  obtain ⟨Wset, hWset⟩ := (generalizedKneserGraph (Fin n) k a).exists_isMinimumZeroBlockingSet
  let W : Finset {s : Finset (Fin n) // s.card = k} := Wset.toFinset
  have hW : (generalizedKneserGraph (Fin n) k a).IsMinimumZeroBlockingSet (W : Set _) :=
    (Set.coe_toFinset Wset).symm ▸ hWset
  have hWcard : W.card = (generalizedKneserGraph (Fin n) k a).zeroBlockingNumber := by
    have hc := (isMinimumZeroBlockingSet_iff_ncard_eq.mp hW).2
    rwa [Set.ncard_coe_finset] at hc
  have h3_le : 3 ≤ W.card := by
    rw [hWcard]
    refine three_le_zeroBlockingNumber_generalizedKneserGraph hk (le_of_lt hna) fun h ↦ ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp at h1 h2
    omega
  have hm_le : W.card ≤ Nat.ceil (((k - a : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ)) + 1 := by
    rw [hWcard]; omega
  have hkm : (a + 1) * (W.card - 1) ≤ k :=
    (le_ceil_sub_div_add_one_iff (by omega : a ≤ k) (by omega : 1 ≤ W.card)).mp hm_le
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  obtain ⟨w₂, hw₂_er, hw₂_adj, hw₂_nonadj, P, hPU_inter, hP⟩ :=
    exists_mate_and_witnesses hk hna hW (by omega) hkm hw₁
  have hw₂ : w₂ ∈ W := Finset.mem_of_mem_erase hw₂_er
  obtain ⟨u, hu_er, hu_adj, hu_nonadj, _⟩ :=
    exists_mate_and_witnesses hk hna hW (by omega) hkm hw₂
  have hu_eq : u = w₁ := by
    by_contra hne
    have h1 := hw₂_nonadj u (Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase hu_er⟩)
      (Finset.ne_of_mem_erase hu_er)
    rw [generalizedKneserGraph_adj_iff_of_lt (by omega : a < k), Finset.inter_comm] at hu_adj
    omega
  rw [hu_eq] at hu_nonadj
  let Wrem := (W.erase w₁).erase w₂
  let U₀ : Finset (Fin n) := Wrem.biUnion P
  have hU₀w₁ : (U₀ ∩ w₁.1).card ≤ a :=
    (Finset.card_le_card (Finset.inter_subset_inter_right
      (Finset.biUnion_subset_biUnion_of_subset_left P (Finset.erase_subset w₂ _)))).trans hPU_inter
  have hU₀_lt : U₀.card < k := by
    have hcard_rem : Wrem.card = W.card - 2 := by
      rw [Finset.card_erase_of_mem hw₂_er, Finset.card_erase_of_mem hw₁]; omega
    have hle : U₀.card ≤ (W.card - 2) * (a + 1) := by
      calc U₀.card ≤ ∑ w ∈ Wrem, (P w).card := Finset.card_biUnion_le
        _ = ∑ _ ∈ Wrem, (a + 1) := Finset.sum_congr rfl fun w hw ↦
            (hP w (Finset.mem_of_mem_erase hw)).2.2
        _ = (W.card - 2) * (a + 1) := by rw [Finset.sum_const, smul_eq_mul, hcard_rem]
    have hmul : (W.card - 2) * (a + 1) + (a + 1) = (a + 1) * (W.card - 1) := by
      have hsplit : W.card - 1 = (W.card - 2) + 1 := by omega
      rw [hsplit, Nat.mul_comm (a + 1), Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨Z₁, Z₂, hZne, ⟨hU₀Z₁, hZ₁card, hZ₁w₁⟩, ⟨hU₀Z₂, hZ₂card, hZ₂w₁⟩⟩ :=
    exists_two_kSubset_extensions (by omega : a ≤ k) hna w₁.2 hU₀_lt hU₀w₁
  have hWrem_ne : Wrem.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hw₂_er, Finset.card_erase_of_mem hw₁]; omega
  have hforce : ∀ Z : Finset (Fin n), ∀ hZc : Z.card = k,
      U₀ ⊆ Z → (Z ∩ w₁.1).card ≤ a → (⟨Z, hZc⟩ : {s : Finset (Fin n) // s.card = k}) = w₂ := by
    intro Z hZc hU₀Z hZw₁
    let z : {s : Finset (Fin n) // s.card = k} := ⟨Z, hZc⟩
    obtain ⟨w₃, hw₃⟩ := hWrem_ne
    have hZw₂ : a + 1 ≤ (Z ∩ w₂.1).card := by
      have hP₃ := hP w₃ (Finset.mem_of_mem_erase hw₃)
      have hsub := Finset.subset_inter ((Finset.subset_biUnion_of_mem P hw₃).trans hU₀Z) hP₃.1
      simpa [hP₃.2.2] using Finset.card_le_card hsub
    have hZw_rem : ∀ w ∈ Wrem, a + 1 ≤ (Z ∩ w.1).card := fun w hw ↦ by
      have hPw := hP w (Finset.mem_of_mem_erase hw)
      have hsub := Finset.subset_inter ((Finset.subset_biUnion_of_mem P hw).trans hU₀Z) hPw.2.1
      simpa [hPw.2.2] using Finset.card_le_card hsub
    have hz_ne_w₁ : z ≠ w₁ := fun h ↦ by
      have hc : (Z ∩ w₁.1).card = k := by
        change (z.1 ∩ w₁.1).card = k; rw [h]; simpa using w₁.2
      omega
    have hz_adj_w₁ : (generalizedKneserGraph (Fin n) k a).Adj z w₁ :=
      (generalizedKneserGraph_adj_iff_of_lt (by omega : a < k) z w₁).mpr hZw₁
    have hzW : z ∈ W := by
      by_contra hnz
      obtain ⟨w', hw'W, hw'ne, hw'adj⟩ := hW.forall_exists_adj hnz hw₁ hz_adj_w₁
      rw [generalizedKneserGraph_adj_iff_of_lt (by omega : a < k)] at hw'adj
      by_cases hw'2 : w' = w₂
      · rw [hw'2] at hw'adj; change (Z ∩ w₂.1).card ≤ a at hw'adj; omega
      · have := hZw_rem w' (Finset.mem_erase.mpr ⟨hw'2, Finset.mem_erase.mpr ⟨hw'ne, hw'W⟩⟩)
        change (Z ∩ w'.1).card ≤ a at hw'adj; omega
    by_contra hz_ne_w₂
    have h1 := hu_nonadj z (Finset.mem_erase.mpr ⟨hz_ne_w₂, hzW⟩) hz_ne_w₁
    rw [Finset.inter_comm] at h1; change a + 1 ≤ (Z ∩ w₁.1).card at h1; omega
  exact hZne (congrArg Subtype.val
    ((hforce Z₁ hZ₁card hU₀Z₁ hZ₁w₁).trans (hforce Z₂ hZ₂card hU₀Z₂ hZ₂w₁).symm))

end LowerBound

/-! ### 4. Weak Upper Bound for `1 ≤ a ∨ n = k` -/

section WeakBound

/-- For `a < k ≤ n` with `1 ≤ a ∨ n = k`, `B(K(n, k, a)) ≤ k - a + 2`. -/
theorem zeroBlockingNumber_generalizedKneserGraph_le_sub_add_two_of_one_le_or_eq
    {n k a : ℕ} (hak : a < k) (hkn : k ≤ n) (hcase : 1 ≤ a ∨ n = k) :
    (generalizedKneserGraph (Fin n) k a).zeroBlockingNumber ≤ k - a + 2 := by
  rcases eq_or_lt_of_le hkn with rfl | hk_lt
  · have h1 := zeroBlockingNumber_generalizedKneserGraph_of_le_two_mul_sub_one
      (le_refl k) (a := a) (by omega)
    omega
  · have ha : 1 ≤ a := by omega
    let m : ℕ := k - a + 2
    have hm_le : m ≤ k + 1 := by omega
    let idxFin : Finset (Fin (k + 1)) := Finset.univ.filter (fun i ↦ i.val < m)
    have hidxFin_card : idxFin.card = m := by
      have heq : idxFin = (Finset.univ : Finset (Fin m)).map (Fin.castLEEmb hm_le) := by
        ext i
        simp only [idxFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]
        exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
      rw [heq, Finset.card_map, Finset.card_fin]
    let W : Finset {s : Finset (Fin n) // s.card = k} := idxFin.image (eraseCastFin hk_lt)
    have hWne : W.Nonempty := Finset.image_nonempty.mpr ⟨⟨0, by omega⟩, by
      simp only [idxFin, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
    have hWcard : W.card ≤ m := (Finset.card_image_le).trans_eq hidxFin_card
    have hWblock : (generalizedKneserGraph (Fin n) k a).IsZeroBlockingSet (W : Set _) := by
      refine isZeroBlockingSet_finset_of_forall_exists_adj hWne fun S hSW w hw hadj ↦ ?_
      rw [Finset.mem_image] at hw
      obtain ⟨j, hj, rfl⟩ := hw
      rw [generalizedKneserGraph_adj_iff_of_lt hak] at hadj
      have hswap_sub (j' : Fin (k + 1)) : S.1 ∩ (eraseCastFin hk_lt j').1 ⊆
          (S.1 ∩ (eraseCastFin hk_lt j).1) ∪ {Fin.castLE hk_lt j} := by
        intro x hx
        rw [Finset.mem_inter] at hx
        obtain ⟨t, _, rfl⟩ := (mem_eraseCastFin_iff hk_lt j' x).mp hx.2
        by_cases htj : t = j
        · subst htj; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
        · exact Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hx.1, (castLE_mem_eraseCastFin hk_lt j t).mpr htj⟩)
      have hstep (j' : Fin (k + 1)) (hj' : j'.val < m) (hne : j' ≠ j)
          (hinter : (S.1 ∩ (eraseCastFin hk_lt j').1).card ≤ a) :
          ∃ w' ∈ W, w' ≠ eraseCastFin hk_lt j ∧
            (generalizedKneserGraph (Fin n) k a).Adj S w' :=
        ⟨eraseCastFin hk_lt j', Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hj'⟩), fun h ↦ hne (eraseCastFin_injective hk_lt h),
          (generalizedKneserGraph_adj_iff_of_lt hak S _).mpr hinter⟩
      rcases lt_or_eq_of_le hadj with hlt | heq
      · let j' : Fin (k + 1) := ⟨if j.val = 0 then 1 else 0, by split_ifs <;> omega⟩
        have hj'_lt : j'.val < m := by dsimp only [j']; split_ifs <;> omega
        have hj'_ne : j' ≠ j := fun h ↦ by
          have hv : j'.val = j.val := congrArg Fin.val h
          dsimp only [j'] at hv; split_ifs at hv <;> omega
        have h1 := Finset.card_le_card (hswap_sub j')
        have h2 := Finset.card_union_le (S.1 ∩ (eraseCastFin hk_lt j).1) {Fin.castLE hk_lt j}
        rw [Finset.card_singleton] at h2
        exact hstep j' hj'_lt hj'_ne (by omega)
      · have hex_j' : ∃ j' : Fin (k + 1), j'.val < m ∧
            Fin.castLE hk_lt j' ∈ S.1 ∩ (eraseCastFin hk_lt j).1 := by
          by_contra hnone; push Not at hnone
          let hiFin : Finset (Fin (k + 1)) := Finset.univ.filter (fun t ↦ m ≤ t.val)
          have hhiFin_card : hiFin.card = a - 1 := by
            have hdisj : Disjoint idxFin hiFin := Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
              have h1 := (Finset.mem_filter.mp ht1).2
              have h2 := (Finset.mem_filter.mp ht2).2
              omega
            have hunion : idxFin ∪ hiFin = Finset.univ := by
              ext t
              simp only [idxFin, hiFin, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and, iff_true]
              omega
            have hsum : idxFin.card + hiFin.card = k + 1 := by
              rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
            omega
          have hsub_hi : S.1 ∩ (eraseCastFin hk_lt j).1 ⊆ hiFin.map (Fin.castLEEmb hk_lt) := by
            intro x hx
            obtain ⟨t, _, rfl⟩ := (mem_eraseCastFin_iff hk_lt j x).mp (Finset.mem_inter.mp hx).2
            refine Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            by_contra hlt; exact hnone t (by omega) hx
          have hle_a1 := (Finset.card_le_card hsub_hi).trans (by rw [Finset.card_map, hhiFin_card])
          omega
        obtain ⟨j', hj'_lt, hxmem⟩ := hex_j'
        have hj'_ne : j' ≠ j :=
          (castLE_mem_eraseCastFin hk_lt j j').mp (Finset.mem_inter.mp hxmem).2
        have hinter_sub : S.1 ∩ (eraseCastFin hk_lt j').1 ⊆
            ((S.1 ∩ (eraseCastFin hk_lt j).1) ∪ {Fin.castLE hk_lt j}).erase
              (Fin.castLE hk_lt j') := by
          intro y hy
          refine Finset.mem_erase.mpr ⟨fun hy_eq ↦ ?_, hswap_sub j' hy⟩
          subst hy_eq
          exact ((castLE_mem_eraseCastFin hk_lt j' j').mp (Finset.mem_inter.mp hy).2) rfl
        have hmem_er : Fin.castLE hk_lt j' ∈
            (S.1 ∩ (eraseCastFin hk_lt j).1) ∪ {Fin.castLE hk_lt j} :=
          Finset.mem_union_left _ hxmem
        have h1 := Finset.card_le_card hinter_sub
        rw [Finset.card_erase_of_mem hmem_er] at h1
        have h2 := Finset.card_union_le (S.1 ∩ (eraseCastFin hk_lt j).1) {Fin.castLE hk_lt j}
        rw [Finset.card_singleton] at h2
        exact hstep j' hj'_lt hj'_ne (by omega)
    exact ((generalizedKneserGraph (Fin n) k a).zeroBlockingNumber_le_finset_card hWblock).trans
      hWcard

end WeakBound

end Papers.arxiv_2508_02125
