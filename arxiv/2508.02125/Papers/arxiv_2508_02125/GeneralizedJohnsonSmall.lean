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
# Small Zero Blocking Numbers and Upper Bound for Generalized Johnson Graphs

This module formalizes the characterization of generalized Johnson graphs `J(n, k, a)` with
zero blocking number at most `2`, the general upper bound `B(J(n, k, a)) ≤ max a (k - a) + 2`,
and the common-neighbor symmetric-difference bound in `J(n, k, a)`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_02125.zeroBlockingNumber_generalizedJohnsonGraph_of_le_two_mul_sub_one`
- `Papers.arxiv_2508_02125.zeroBlockingNumber_generalizedJohnsonGraph_one_or_pred`
- `Papers.arxiv_2508_02125.zeroBlockingNumber_generalizedJohnsonGraph_two_mul_zero`
- `Papers.arxiv_2508_02125.zeroBlockingNumber_generalizedJohnsonGraph_four_mul_pos`
- `Papers.arxiv_2508_02125.three_le_zeroBlockingNumber_generalizedJohnsonGraph`
- `Papers.arxiv_2508_02125.zeroBlockingNumber_generalizedJohnsonGraph_le_max_add_two`
- `Papers.arxiv_2508_02125.card_sdiff_le_two_mul_of_common_neighbor`

## Source correspondence

Corresponds to `arXiv:2508.02125`
(`2025-07-18-zero_blocking-K_n,k,a_-J_n,k,a_-whlin.tex`):
- Proposition `\label{small2}` (L356–438):
  - `(1)`: `zeroBlockingNumber_generalizedJohnsonGraph_of_le_two_mul_sub_one`
  - `(2)`: `zeroBlockingNumber_generalizedJohnsonGraph_one_or_pred`
  - `(3)`: `zeroBlockingNumber_generalizedJohnsonGraph_two_mul_zero`
  - `(4)`: `zeroBlockingNumber_generalizedJohnsonGraph_four_mul_pos`
  - `(5)`: `three_le_zeroBlockingNumber_generalizedJohnsonGraph`
- Theorem `\label{upper bound}` (L447–467):
  `zeroBlockingNumber_generalizedJohnsonGraph_le_max_add_two`
- Lemma `\label{bound}` (L477–485):
  `card_sdiff_le_two_mul_of_common_neighbor`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02125

open SimpleGraph Finset Function

/-! ### 1. Finite-Subset and Structural Helpers -/

section Helpers

private lemma nonempty_finset_card_eq {n k : ℕ} (hk : k ≤ n) :
    Nonempty {s : Finset (Fin n) // s.card = k} := by
  obtain ⟨s, -, hs⟩ := (Finset.univ : Finset (Fin n)).exists_subset_card_eq (by simpa using hk)
  exact ⟨⟨s, hs⟩⟩

private lemma exists_subset_superset_card_eq {α : Type*} {S U : Finset α}
    {r : ℕ} (hSU : S ⊆ U) (hSr : S.card ≤ r) (hrU : r ≤ U.card) :
    ∃ T : Finset α, S ⊆ T ∧ T ⊆ U ∧ T.card = r := by
  classical
  have hcard : (U \ S).card + S.card = U.card := Finset.card_sdiff_add_card_eq_card hSU
  have hle : r - S.card ≤ (U \ S).card := by omega
  obtain ⟨R, hRU, hRcard⟩ := (U \ S).exists_subset_card_eq hle
  refine ⟨S ∪ R, Finset.subset_union_left, Finset.union_subset hSU (hRU.trans sdiff_subset), ?_⟩
  have hdisj : Disjoint S R := disjoint_sdiff_self_right.mono_right hRU
  rw [Finset.card_union_of_disjoint hdisj, hRcard]
  omega

private lemma zeroBlockingNumber_generalizedJohnsonGraph_one_zero {n : ℕ} (hn : 2 ≤ n) :
    (generalizedJohnsonGraph (Fin n) 1 0).zeroBlockingNumber = 2 := by
  have hiso : generalizedJohnsonGraph (Fin n) 1 0 ≃g (⊤ : SimpleGraph (Fin n)) := by
    rw [generalizedJohnsonGraph_add_one_left]
    exact johnsonGraphOneIsoTop (Fin n)
  rw [hiso.zeroBlockingNumber_eq, zeroBlockingNumber_top (by simpa using hn)]

private lemma generalizedJohnsonGraph_no_isolated {n k a : ℕ} (hak : a < k)
    (hna : 2 * k ≤ n + a) (A : {s : Finset (Fin n) // s.card = k}) :
    ¬ (generalizedJohnsonGraph (Fin n) k a).IsIsolated A := by
  intro hiso
  obtain ⟨B, hAB⟩ := exists_finset_card_inter_eq (V := Fin n) (k := k) (x := a)
    hak.le (by simpa using hna) A
  exact hiso B ((generalizedJohnsonGraph_adj_iff_of_ne hak.ne' A B).mpr hAB)

private lemma exists_sdiff_pair_of_ne {n k : ℕ} {A B : {s : Finset (Fin n) // s.card = k}}
    (hne : A ≠ B) : (∃ x, x ∈ A.1 \ B.1) ∧ (∃ y, y ∈ B.1 \ A.1) := by
  have hne1 : A.1 ≠ B.1 := fun h ↦ hne (Subtype.ext h)
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    exact hne1 (Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by_contra fun hzB ↦ h z (mem_sdiff.mpr ⟨hz, hzB⟩)) (by rw [A.2, B.2]))
  · by_contra h
    push Not at h
    exact hne1 (Finset.eq_of_subset_of_card_le
      (fun z hz ↦ by_contra fun hzA ↦ h z (mem_sdiff.mpr ⟨hz, hzA⟩)) (by rw [A.2, B.2])).symm

private lemma card_union_eq_add_sdiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    (A ∪ B).card = A.card + (B \ A).card := by
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff_self_right
  rw [← Finset.card_union_of_disjoint hdisj, Finset.union_sdiff_self_eq_union]

end Helpers

/-! ### 2. Characterization of Generalized Johnson Graphs with `B(J(n, k, a)) ≤ 2` -/

section SmallCases

/-- **Isolated case (`B(J(n, k, a)) = 1`)**: when `k ≤ n` and `n + a + 1 ≤ 2 * k`,
`J(n, k, a)` is edgeless and `B(J(n, k, a)) = 1`. -/
theorem zeroBlockingNumber_generalizedJohnsonGraph_of_le_two_mul_sub_one {n k a : ℕ}
    (hk : k ≤ n) (hle : n + a + 1 ≤ 2 * k) :
    (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber = 1 := by
  have _ : Nonempty {s : Finset (Fin n) // s.card = k} := nonempty_finset_card_eq hk
  rw [generalizedJohnsonGraph_eq_bot_of_two_mul_gt_add (V := Fin n) (by simpa using hle)]
  exact zeroBlockingNumber_bot

/-- **Complete-graph cases (`B(J(n, k, a)) = 2`)**: if `a < k ≤ n` and either
`n ≥ 2, k = 1` or `n = k + 1 = a + 2`, then `B(J(n, k, a)) = 2`. -/
theorem zeroBlockingNumber_generalizedJohnsonGraph_one_or_pred {n k a : ℕ} (hak : a < k)
    (hkn : k ≤ n) (hcase : (2 ≤ n ∧ k = 1) ∨ (n = k + 1 ∧ k + 1 = a + 2)) :
    (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber = 2 := by
  rcases hcase with ⟨hn, rfl⟩ | ⟨hn, ha⟩
  · have ha0 : a = 0 := by omega
    subst ha0
    exact zeroBlockingNumber_generalizedJohnsonGraph_one_zero hn
  · have hna : 2 * k ≤ n + a := by omega
    rw [zeroBlockingNumber_generalizedJohnsonGraph_compl hkn hna]
    have hnk : n - k = 1 := by omega
    have hna2k : n + a - 2 * k = 0 := by omega
    rw [hnk, hna2k]
    exact zeroBlockingNumber_generalizedJohnsonGraph_one_zero (by omega)

/-- **Matching case (`B(J(2k, k, 0)) = 2`)**: for `k ≥ 1`, `J(2k, k, 0)` is a disjoint union of
edges, so `B(J(2k, k, 0)) = 2`. -/
theorem zeroBlockingNumber_generalizedJohnsonGraph_two_mul_zero {k : ℕ} (hk : 1 ≤ k) :
    (generalizedJohnsonGraph (Fin (2 * k)) k 0).zeroBlockingNumber = 2 := by
  obtain ⟨r, hr, ⟨hiso⟩⟩ := exists_iso_disjointUnion_top_fin_two_of_two_mul_zero
    (V := Fin (2 * k)) (k := k) (Fintype.card_fin (2 * k)) hk
  have hrpos : 0 < r := by
    have hchoose : 0 < (Fintype.card (Fin (2 * k))).choose k := by
      rw [Fintype.card_fin]
      exact Nat.choose_pos (by omega)
    omega
  have _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hrpos
  rw [hiso.zeroBlockingNumber_eq, zeroBlockingNumber_disjointUnion]
  have htop : (⊤ : SimpleGraph (Fin 2)).zeroBlockingNumber = 2 :=
    zeroBlockingNumber_top (by simp)
  simp [htop]

/-- **Self-complementary half-intersection case (`B(J(4a, 2a, a)) = 2`)**: for `a ≥ 1`,
every pair of disjoint `2a`-subsets forms a twin pair in `J(4a, 2a, a)`, giving
`B(J(4a, 2a, a)) = 2`. -/
theorem zeroBlockingNumber_generalizedJohnsonGraph_four_mul_pos {a : ℕ} (ha : 1 ≤ a) :
    (generalizedJohnsonGraph (Fin (4 * a)) (2 * a) a).zeroBlockingNumber = 2 := by
  have hno : ∀ v : {s : Finset (Fin (4 * a)) // s.card = 2 * a},
      ¬ (generalizedJohnsonGraph (Fin (4 * a)) (2 * a) a).IsIsolated v :=
    generalizedJohnsonGraph_no_isolated (by omega) (by omega)
  rw [zeroBlockingNumber_eq_two_iff_hasTwinPair hno]
  obtain ⟨W, hdisj⟩ := exists_pairwiseDisjoint_finset_card_eq (n := 4 * a) (m := 2) (k := 2 * a)
    (by omega)
  have h01 : Disjoint (W 0).1 (W 1).1 := hdisj (by decide)
  have huniv : (W 0).1 ∪ (W 1).1 = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint h01, (W 0).2, (W 1).2, Fintype.card_fin]
    omega
  have hne : W 0 ≠ W 1 := by
    intro heq
    have h0 : (W 0).1 = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x hx ↦ Finset.disjoint_left.mp h01 hx (heq ▸ hx)
    have hcard := (W 0).2
    rw [h0, Finset.card_empty] at hcard
    omega
  refine ⟨W 0, W 1, hne, fun C _ _ ↦ ?_⟩
  have hsum : ((W 0).1 ∩ C.1).card + ((W 1).1 ∩ C.1).card = 2 * a := by
    have hdisjC : Disjoint (C.1 ∩ (W 0).1) (C.1 ∩ (W 1).1) :=
      h01.mono inter_subset_right inter_subset_right
    rw [Finset.inter_comm (W 0).1, Finset.inter_comm (W 1).1,
      ← Finset.card_union_of_disjoint hdisjC, ← Finset.inter_union_distrib_left, huniv,
      Finset.inter_univ, C.2]
  have hne_ka : (2 * a : ℕ) ≠ a := by omega
  simp only [generalizedJohnsonGraph_adj_iff_of_ne hne_ka]
  omega

private lemma not_areTwins_of_inter_eq_zero {n k a : ℕ} (hk : 2 ≤ k) (hak : a < k)
    (hne1 : (n, a) ≠ (2 * k, 0)) (hne2 : ¬ (n = 2 * k ∧ n = 4 * a ∧ 0 < a))
    {A B : {s : Finset (Fin n) // s.card = k}}
    (htw : (generalizedJohnsonGraph (Fin n) k a).AreTwins A B)
    (hdisj : (A.1 ∩ B.1).card = 0) {y : Fin n} (hy : y ∈ B.1 \ A.1) : False := by
  have hABdisj : Disjoint A.1 B.1 := Finset.disjoint_iff_inter_eq_empty.mpr
    (Finset.card_eq_zero.mp hdisj)
  have hA'le : a ≤ A.1.card := by rw [A.2]; exact hak.le
  obtain ⟨A', hA'sub, hA'card⟩ := A.1.exists_subset_card_eq hA'le
  have hyB : y ∈ B.1 := (mem_sdiff.mp hy).1
  have hB''le : k - a - 1 ≤ (B.1.erase y).card := by
    rw [Finset.card_erase_of_mem hyB, B.2]
    omega
  obtain ⟨B'', hB''sub, hB''card⟩ := (B.1.erase y).exists_subset_card_eq hB''le
  let B' : Finset (Fin n) := insert y B''
  have hyB'' : y ∉ B'' := fun h ↦ (Finset.mem_erase.mp (hB''sub h)).1 rfl
  have hB'sub : B' ⊆ B.1 := Finset.insert_subset_iff.mpr ⟨hyB, hB''sub.trans (erase_subset _ _)⟩
  have hB'card : B'.card = k - a := by rw [Finset.card_insert_of_notMem hyB'', hB''card]; omega
  let C : {s : Finset (Fin n) // s.card = k} := ⟨A' ∪ B', by
    rw [Finset.card_union_of_disjoint (hABdisj.mono hA'sub hB'sub), hA'card, hB'card]; omega⟩
  have hACinter : A.1 ∩ C.1 = A' := by
    ext t
    simp only [C, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨htA, ht⟩ ↦ ht.elim id fun htB' ↦
        absurd (hB'sub htB') (Finset.disjoint_left.mp hABdisj htA),
      fun htA' ↦ ⟨hA'sub htA', Or.inl htA'⟩⟩
  have hACadj : (generalizedJohnsonGraph (Fin n) k a).Adj A C :=
    (generalizedJohnsonGraph_adj_iff_of_ne hak.ne' A C).mpr (by rw [hACinter, hA'card])
  have hCA : C ≠ A := (generalizedJohnsonGraph (Fin n) k a).ne_of_adj hACadj |>.symm
  have hBCinter : B.1 ∩ C.1 = B' := by
    ext t
    simp only [C, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨htB, ht⟩ ↦ ht.elim (fun htA' ↦
        absurd htB (Finset.disjoint_left.mp hABdisj (hA'sub htA'))) id,
      fun htB' ↦ ⟨hB'sub htB', Or.inr htB'⟩⟩
  have hBC_case : (C = B ∧ a = 0) ∨ (C ≠ B ∧ k - a = a ∧ 0 < a) := by
    by_cases hCB : C = B
    · have ha0 : a = 0 := by
        have hsub : A' ⊆ B.1 := hCB ▸ Finset.subset_union_left
        have h0 : A' = ∅ := by simpa using disjoint_self.mp (hABdisj.mono hA'sub hsub)
        rw [← hA'card, h0, Finset.card_empty]
      exact Or.inl ⟨hCB, ha0⟩
    · have hBCcard : (B.1 ∩ C.1).card = a :=
        (generalizedJohnsonGraph_adj_iff_of_ne hak.ne' B C).mp ((htw.adj_iff hCA hCB).mp hACadj)
      rw [hBCinter, hB'card] at hBCcard
      exact Or.inr ⟨hCB, hBCcard, by omega⟩
  have h2k_lt_n : 2 * k < n := by
    have h2k_le_n : 2 * k ≤ n := by
      have hcard : (A.1 ∪ B.1).card = 2 * k := by
        rw [Finset.card_union_of_disjoint hABdisj, A.2, B.2]; omega
      exact hcard ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    rcases lt_or_eq_of_le h2k_le_n with hlt | heq
    · exact hlt
    · rcases hBC_case with ⟨_, rfl⟩ | ⟨_, hka, ha0⟩
      · exact absurd (show (n, 0) = (2 * k, 0) from Prod.ext heq.symm rfl) hne1
      · exact absurd ⟨heq.symm, by omega, ha0⟩ hne2
  obtain ⟨z, hz⟩ : (A.1 ∪ B.1)ᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Finset.card_union_of_disjoint hABdisj, A.2, B.2,
      Fintype.card_fin]
    omega
  have hzAB : z ∉ A.1 ∪ B.1 := Finset.mem_compl.mp hz
  have hzA : z ∉ A.1 := fun h ↦ hzAB (Finset.mem_union_left _ h)
  have hzB : z ∉ B.1 := fun h ↦ hzAB (Finset.mem_union_right _ h)
  have hyC : y ∈ C.1 := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hCAB : C.1 ⊆ A.1 ∪ B.1 := Finset.union_subset
    (hA'sub.trans Finset.subset_union_left) (hB'sub.trans Finset.subset_union_right)
  have hzCer : z ∉ C.1.erase y := fun h ↦ hzAB (hCAB (Finset.erase_subset _ _ h))
  let C' : {s : Finset (Fin n) // s.card = k} := ⟨insert z (C.1.erase y), by
    rw [Finset.card_insert_of_notMem hzCer, Finset.card_erase_of_mem hyC, C.2]; omega⟩
  have hyA : y ∉ A.1 := (Finset.mem_sdiff.mp hy).2
  have hAC'inter : A.1 ∩ C'.1 = A' := by
    ext t
    simp only [C', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨htA, ht⟩ ↦ ht.elim (fun h ↦ absurd (h ▸ htA) hzA)
        (fun ⟨_, htC⟩ ↦ hACinter ▸ Finset.mem_inter.mpr ⟨htA, htC⟩),
      fun htA' ↦ ⟨hA'sub htA', Or.inr ⟨fun hty ↦ hyA (hty ▸ hA'sub htA'),
        Finset.mem_union_left _ htA'⟩⟩⟩
  have hAC'adj : (generalizedJohnsonGraph (Fin n) k a).Adj A C' :=
    (generalizedJohnsonGraph_adj_iff_of_ne hak.ne' A C').mpr (by rw [hAC'inter, hA'card])
  have hC'A : C' ≠ A := (generalizedJohnsonGraph (Fin n) k a).ne_of_adj hAC'adj |>.symm
  have hC'B : C' ≠ B := fun heq ↦ hzB (heq ▸ Finset.mem_insert_self z _)
  have hBC'card : (B.1 ∩ C'.1).card = a :=
    (generalizedJohnsonGraph_adj_iff_of_ne hak.ne' B C').mp ((htw.adj_iff hC'A hC'B).mp hAC'adj)
  have hBC'inter : B.1 ∩ C'.1 = B'.erase y := by
    ext t
    simp only [C', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨htB, ht⟩ ↦ ht.elim (fun h ↦ absurd (h ▸ htB) hzB)
        (fun ⟨hty, htC⟩ ↦ ⟨hty, hBCinter ▸ Finset.mem_inter.mpr ⟨htB, htC⟩⟩),
      fun ⟨hty, htB'⟩ ↦ ⟨hB'sub htB', Or.inr ⟨hty, Finset.mem_union_right _ htB'⟩⟩⟩
  rw [hBC'inter, Finset.card_erase_of_mem (Finset.mem_insert_self y B''), hB'card] at hBC'card
  omega

private lemma not_areTwins_of_inter_pos_le {n k a : ℕ} (hak : a < k)
    (hne3 : ¬ (n = k + 1 ∧ k + 1 = a + 2))
    {A B : {s : Finset (Fin n) // s.card = k}}
    (htw : (generalizedJohnsonGraph (Fin n) k a).AreTwins A B)
    (hpos : 0 < (A.1 ∩ B.1).card) (hle : (A.1 ∩ B.1).card ≤ a)
    {x y : Fin n} (hx : x ∈ A.1 \ B.1) (hy : y ∈ B.1 \ A.1) : False := by
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hwA : w ∈ A.1 := (Finset.mem_inter.mp hw).1
  have hwB : w ∈ B.1 := (Finset.mem_inter.mp hw).2
  have hxA : x ∈ A.1 := (Finset.mem_sdiff.mp hx).1
  have hxB : x ∉ B.1 := (Finset.mem_sdiff.mp hx).2
  let S₀ : Finset (Fin n) := insert x ((A.1 ∩ B.1).erase w)
  have hS₀sub : S₀ ⊆ A.1.erase w := Finset.insert_subset_iff.mpr
    ⟨Finset.mem_erase.mpr ⟨fun h ↦ hxB (h ▸ hwB), hxA⟩,
      Finset.erase_subset_erase w Finset.inter_subset_left⟩
  have hx_not_er : x ∉ (A.1 ∩ B.1).erase w :=
    fun h ↦ hxB (Finset.mem_inter.mp (Finset.erase_subset _ _ h)).2
  have hS₀card : S₀.card ≤ a := by
    rw [Finset.card_insert_of_notMem hx_not_er, Finset.card_erase_of_mem hw]; omega
  obtain ⟨A', hS₀A', hA'sub, hA'card⟩ := exists_subset_superset_card_eq hS₀sub hS₀card
    (by rw [Finset.card_erase_of_mem hwA, A.2]; omega)
  have hA'subA : A' ⊆ A.1 := hA'sub.trans (Finset.erase_subset _ _)
  have hwA' : w ∉ A' := fun h ↦ (Finset.mem_erase.mp (hA'sub h)).1 rfl
  have hxA' : x ∈ A' := hS₀A' (Finset.mem_insert_self _ _)
  have hBsdiff : k - a ≤ (B.1 \ A.1).card := by
    have hsum := Finset.card_sdiff_add_card_inter B.1 A.1
    rw [Finset.inter_comm, B.2] at hsum; omega
  obtain ⟨B', hB'sub, hB'card⟩ := (B.1 \ A.1).exists_subset_card_eq hBsdiff
  have hA'B'disj : Disjoint A' B' :=
    Finset.disjoint_left.mpr fun t htA' htB' ↦ (Finset.mem_sdiff.mp (hB'sub htB')).2 (hA'subA htA')
  let C : {s : Finset (Fin n) // s.card = k} := ⟨A' ∪ B', by
    rw [Finset.card_union_of_disjoint hA'B'disj, hA'card, hB'card]; omega⟩
  have hACinter : A.1 ∩ C.1 = A' := by
    ext t
    simp only [C, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨htA, ht⟩ ↦ ht.elim id fun htB' ↦
        absurd htA (Finset.mem_sdiff.mp (hB'sub htB')).2,
      fun htA' ↦ ⟨hA'subA htA', Or.inl htA'⟩⟩
  have hACadj : (generalizedJohnsonGraph (Fin n) k a).Adj A C :=
    (generalizedJohnsonGraph_adj_iff_of_ne hak.ne' A C).mpr (by rw [hACinter, hA'card])
  have hCA : C ≠ A := (generalizedJohnsonGraph (Fin n) k a).ne_of_adj hACadj |>.symm
  have hCB : C ≠ B := fun heq ↦ hxB (heq ▸ Finset.mem_union_left _ hxA')
  have hBCcard : (B.1 ∩ C.1).card = a :=
    (generalizedJohnsonGraph_adj_iff_of_ne hak.ne' B C).mp ((htw.adj_iff hCA hCB).mp hACadj)
  have hwC : w ∉ C.1 := fun h ↦
    (Finset.mem_union.mp h).elim hwA' fun htB' ↦ (Finset.mem_sdiff.mp (hB'sub htB')).2 hwA
  have hxC : x ∈ C.1 := Finset.mem_union_left _ hxA'
  let C' : {s : Finset (Fin n) // s.card = k} := ⟨insert w (C.1.erase x), by
    rw [Finset.card_insert_of_notMem (fun h ↦ hwC (Finset.erase_subset _ _ h)),
      Finset.card_erase_of_mem hxC, C.2]; omega⟩
  have hAC'inter : A.1 ∩ C'.1 = insert w (A'.erase x) := by
    ext t
    simp only [C', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨htA, ht⟩ ↦ ht.elim Or.inl fun ⟨htx, htC⟩ ↦
        Or.inr ⟨htx, hACinter ▸ Finset.mem_inter.mpr ⟨htA, htC⟩⟩,
      fun ht ↦ ht.elim (fun h ↦ ⟨h ▸ hwA, Or.inl h⟩)
        fun ⟨htx, htA'⟩ ↦ ⟨hA'subA htA', Or.inr ⟨htx, Finset.mem_union_left _ htA'⟩⟩⟩
  have hAC'adj : (generalizedJohnsonGraph (Fin n) k a).Adj A C' := by
    rw [generalizedJohnsonGraph_adj_iff_of_ne hak.ne' A C', hAC'inter,
      Finset.card_insert_of_notMem (fun h ↦ hwA' (Finset.erase_subset _ _ h)),
      Finset.card_erase_of_mem hxA', hA'card]
    omega
  have hC'A : C' ≠ A := (generalizedJohnsonGraph (Fin n) k a).ne_of_adj hAC'adj |>.symm
  have hBC'inter : B.1 ∩ C'.1 = insert w (B.1 ∩ C.1) := by
    ext t
    simp only [C', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨htB, ht⟩ ↦ ht.elim Or.inl fun ⟨_, htC⟩ ↦ Or.inr ⟨htB, htC⟩,
      fun ht ↦ ht.elim (fun h ↦ ⟨h ▸ hwB, Or.inl h⟩)
        fun ⟨htB, htC⟩ ↦ ⟨htB, Or.inr ⟨fun htx ↦ hxB (htx ▸ htB), htC⟩⟩⟩
  have hBC'not : ¬ (generalizedJohnsonGraph (Fin n) k a).Adj B C' := by
    rw [generalizedJohnsonGraph_adj_iff_of_ne hak.ne' B C', hBC'inter,
      Finset.card_insert_of_notMem (fun h ↦ hwC (Finset.mem_inter.mp h).2), hBCcard]
    omega
  have hB1 : B.1 = insert w (C.1.erase x) :=
    congrArg Subtype.val (by_contra fun hne ↦ hBC'not ((htw.adj_iff hC'A hne).mp hAC'adj)) |>.symm
  have hBC_eq : B.1 ∩ C.1 = C.1.erase x := by
    ext t
    simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨htB, htC⟩ ↦ ⟨fun htx ↦ hxB (htx ▸ htB), htC⟩, fun ⟨htx, htC⟩ ↦
      ⟨by rw [hB1]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨htx, htC⟩), htC⟩⟩
  have hak1 : a = k - 1 := by
    have hcard : (B.1 ∩ C.1).card = k - 1 := by rw [hBC_eq, Finset.card_erase_of_mem hxC, C.2]
    omega
  have hBdiff_sub : B.1 \ A.1 ⊆ B' := by
    intro t ht
    have htB := (Finset.mem_sdiff.mp ht).1
    have htA := (Finset.mem_sdiff.mp ht).2
    rw [hB1] at htB
    rcases Finset.mem_insert.mp htB with rfl | htCer
    · exact absurd hwA htA
    · exact (Finset.mem_union.mp (Finset.erase_subset _ _ htCer)).elim
        (fun htA' ↦ absurd (hA'subA htA') htA) id
  have hyC : y ∈ C.1 := Finset.mem_union_right _ (hBdiff_sub hy)
  have hBdiff_card : (B.1 \ A.1).card ≤ 1 := by
    have hle1 : (B.1 \ A.1).card ≤ B'.card := Finset.card_le_card hBdiff_sub
    omega
  have hk1_lt_n : k + 1 < n := by
    have hAB_le : (A.1 ∪ B.1).card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    have hcard := card_union_eq_add_sdiff A.1 B.1
    have hy_pos : 1 ≤ (B.1 \ A.1).card := Finset.card_pos.mpr ⟨y, hy⟩
    rw [A.2] at hcard
    rcases lt_or_eq_of_le (show k + 1 ≤ n by omega) with hlt | heq
    · exact hlt
    · exact absurd ⟨heq.symm, by omega⟩ hne3
  obtain ⟨z, hz⟩ : (A.1 ∪ B.1)ᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, card_union_eq_add_sdiff, A.2, Fintype.card_fin]
    omega
  have hzAB : z ∉ A.1 ∪ B.1 := Finset.mem_compl.mp hz
  have hzA : z ∉ A.1 := fun h ↦ hzAB (Finset.mem_union_left _ h)
  have hzB : z ∉ B.1 := fun h ↦ hzAB (Finset.mem_union_right _ h)
  have hCsubAB : C.1 ⊆ A.1 ∪ B.1 := Finset.union_subset
    (hA'subA.trans Finset.subset_union_left)
    (hB'sub.trans (sdiff_subset.trans Finset.subset_union_right))
  let C'' : {s : Finset (Fin n) // s.card = k} := ⟨insert z (C.1.erase y), by
    rw [Finset.card_insert_of_notMem (fun h ↦ hzAB (hCsubAB (Finset.erase_subset _ _ h))),
      Finset.card_erase_of_mem hyC, C.2]; omega⟩
  have hyA : y ∉ A.1 := (Finset.mem_sdiff.mp hy).2
  have hAC''inter : A.1 ∩ C''.1 = A' := by
    ext t
    simp only [C'', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨htA, ht⟩ ↦ ht.elim (fun h ↦ absurd (h ▸ htA) hzA)
        (fun ⟨_, htC⟩ ↦ hACinter ▸ Finset.mem_inter.mpr ⟨htA, htC⟩),
      fun htA' ↦ ⟨hA'subA htA', Or.inr ⟨fun hty ↦ hyA (hty ▸ hA'subA htA'),
        Finset.mem_union_left _ htA'⟩⟩⟩
  have hAC''adj : (generalizedJohnsonGraph (Fin n) k a).Adj A C'' :=
    (generalizedJohnsonGraph_adj_iff_of_ne hak.ne' A C'').mpr (by rw [hAC''inter, hA'card])
  have hC''A : C'' ≠ A := (generalizedJohnsonGraph (Fin n) k a).ne_of_adj hAC''adj |>.symm
  have hC''B : C'' ≠ B := fun heq ↦ hzB (heq ▸ Finset.mem_insert_self z _)
  have hBC''inter : B.1 ∩ C''.1 = (B.1 ∩ C.1).erase y := by
    ext t
    simp only [C'', Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨htB, ht⟩ ↦ ht.elim (fun h ↦ absurd (h ▸ htB) hzB) fun ⟨hty, htC⟩ ↦ ⟨hty, htB, htC⟩,
      fun ⟨hty, htB, htC⟩ ↦ ⟨htB, Or.inr ⟨hty, htC⟩⟩⟩
  have hyBC : y ∈ B.1 ∩ C.1 := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hyC⟩
  have hBC''not : ¬ (generalizedJohnsonGraph (Fin n) k a).Adj B C'' := by
    rw [generalizedJohnsonGraph_adj_iff_of_ne hak.ne' B C'', hBC''inter,
      Finset.card_erase_of_mem hyBC, hBCcard]
    omega
  exact hBC''not ((htw.adj_iff hC''A hC''B).mp hAC''adj)

private lemma not_areTwins_of_lt_inter {n k a : ℕ} (hak : a < k) (hna : 2 * k ≤ n + a)
    {A B : {s : Finset (Fin n) // s.card = k}}
    (htw : (generalizedJohnsonGraph (Fin n) k a).AreTwins A B)
    (hlt : a < (A.1 ∩ B.1).card) {y : Fin n} (hy : y ∈ B.1 \ A.1) : False := by
  obtain ⟨C', hC'sub, hC'card⟩ := (A.1 ∩ B.1).exists_subset_card_eq hlt.le
  have hBsdiff_lt : (B.1 \ A.1).card < k - a := by
    have hsum := Finset.card_sdiff_add_card_inter B.1 A.1
    rw [Finset.inter_comm, B.2] at hsum; omega
  have hAcompl_card : k - a ≤ A.1ᶜ.card := by
    rw [Finset.card_compl, Fintype.card_fin, A.2]; omega
  obtain ⟨C'', hBdiffC'', hC''compl, hC''card⟩ := exists_subset_superset_card_eq
    (S := B.1 \ A.1) (U := A.1ᶜ) (r := k - a)
    (fun t ht ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp ht).2) hBsdiff_lt.le hAcompl_card
  have hC'A : C' ⊆ A.1 := hC'sub.trans Finset.inter_subset_left
  have hC'B : C' ⊆ B.1 := hC'sub.trans Finset.inter_subset_right
  have hdisj : Disjoint C' C'' := Finset.disjoint_left.mpr fun t htC' htC'' ↦
    (Finset.mem_compl.mp (hC''compl htC'')) (hC'A htC')
  let C : {s : Finset (Fin n) // s.card = k} := ⟨C' ∪ C'', by
    rw [Finset.card_union_of_disjoint hdisj, hC'card, hC''card]; omega⟩
  have hACinter : A.1 ∩ C.1 = C' := by
    ext t
    simp only [C, Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨htA, ht⟩ ↦ ht.elim id fun htC'' ↦
        absurd htA (Finset.mem_compl.mp (hC''compl htC'')),
      fun htC' ↦ ⟨hC'A htC', Or.inl htC'⟩⟩
  have hACadj : (generalizedJohnsonGraph (Fin n) k a).Adj A C :=
    (generalizedJohnsonGraph_adj_iff_of_ne hak.ne' A C).mpr (by rw [hACinter, hC'card])
  have hCA : C ≠ A := (generalizedJohnsonGraph (Fin n) k a).ne_of_adj hACadj |>.symm
  have hCB : C ≠ B := fun heq ↦ by
    have hcard : (A.1 ∩ C.1).card = (A.1 ∩ B.1).card := by rw [heq]
    rw [hACinter, hC'card] at hcard; omega
  have hBCcard : (B.1 ∩ C.1).card = a :=
    (generalizedJohnsonGraph_adj_iff_of_ne hak.ne' B C).mp ((htw.adj_iff hCA hCB).mp hACadj)
  have hsub : insert y C' ⊆ B.1 ∩ C.1 := fun t ht ↦
    (Finset.mem_insert.mp ht).elim
      (fun h ↦ h ▸ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hy).1,
        Finset.mem_union_right _ (hBdiffC'' hy)⟩)
      (fun htC' ↦ Finset.mem_inter.mpr ⟨hC'B htC', Finset.mem_union_left _ htC'⟩)
  have hyC' : y ∉ C' := fun h ↦ (Finset.mem_sdiff.mp hy).2 (hC'A h)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hyC', hC'card] at hle
  omega

/-- **Lower bound `3 ≤ B(J(n, k, a))`**: outside the isolated and twin exceptions, `J(n, k, a)`
has neither isolated vertices nor twins, so `B(J(n, k, a)) ≥ 3`. -/
theorem three_le_zeroBlockingNumber_generalizedJohnsonGraph {n k a : ℕ} (hk : 2 ≤ k)
    (hak : a < k) (hna : 2 * k ≤ n + a) (hne1 : (n, a) ≠ (2 * k, 0))
    (hne2 : ¬ (n = 2 * k ∧ n = 4 * a ∧ 0 < a))
    (hne3 : ¬ (n = k + 1 ∧ k + 1 = a + 2)) :
    3 ≤ (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber := by
  have _ : Nonempty {s : Finset (Fin n) // s.card = k} := nonempty_finset_card_eq (by omega)
  refine three_le_zeroBlockingNumber_of_no_isolated_no_twins
    (generalizedJohnsonGraph_no_isolated hak hna) ?_
  rintro ⟨A, B, htw⟩
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := exists_sdiff_pair_of_ne htw.ne
  rcases Nat.eq_zero_or_pos (A.1 ∩ B.1).card with h0 | hpos
  · exact not_areTwins_of_inter_eq_zero hk hak hne1 hne2 htw h0 hy
  · rcases le_or_gt (A.1 ∩ B.1).card a with hle | hlt
    · exact not_areTwins_of_inter_pos_le hak hne3 htw hpos hle hx hy
    · exact not_areTwins_of_lt_inter hak hna htw hlt hy

end SmallCases

/-! ### 3. General Upper Bound and Common-Neighbor Difference Bound -/

section UpperBound

/-- **General upper bound**: for `1 ≤ a < k ≤ n`, `B(J(n, k, a)) ≤ max a (k - a) + 2`. -/
theorem zeroBlockingNumber_generalizedJohnsonGraph_le_max_add_two {n k a : ℕ} (ha : 1 ≤ a)
    (hak : a < k) (hkn : k ≤ n) :
    (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber ≤ max a (k - a) + 2 := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · rw [zeroBlockingNumber_generalizedJohnsonGraph_of_le_two_mul_sub_one le_rfl (by omega)]
    omega
  have hk_lt : k + 1 ≤ n := hlt
  let m : ℕ := max a (k - a) + 2
  have hm_le : m ≤ k + 1 := by omega
  let W : Finset {s : Finset (Fin n) // s.card = k} :=
    Finset.univ.image (fun j : Fin m ↦ eraseCastFin hk_lt (Fin.castLE hm_le j))
  have hW_ne : W.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩)⟩
  have hW_card : W.card ≤ m := Finset.card_image_le.trans (by simp)
  have hW_zbs : (generalizedJohnsonGraph (Fin n) k a).IsZeroBlockingSet (W : Set _) := by
    refine isZeroBlockingSet_finset_of_forall_exists_adj hW_ne fun S _ w hw hadj ↦ ?_
    obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.mp hw
    let i : Fin (k + 1) := Fin.castLE hm_le j₀
    have hSi : (S.1 ∩ (eraseCastFin hk_lt i).1).card = a :=
      (generalizedJohnsonGraph_adj_iff_of_ne hak.ne' S _).mp hadj
    let lowElems : Finset (Fin n) :=
      (Finset.univ.erase j₀).image (fun j : Fin m ↦ Fin.castLE hk_lt (Fin.castLE hm_le j))
    have hlow_sub : lowElems ⊆ (eraseCastFin hk_lt i).1 := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact (castLE_mem_eraseCastFin hk_lt i _).mpr
        fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext (by simpa [i] using congrArg Fin.val h))
    have hlow_card : lowElems.card = m - 1 := by
      dsimp only [lowElems]
      rw [Finset.card_image_of_injective _ fun j₁ j₂ h ↦
        Fin.ext (by simpa using congrArg Fin.val h)]
      simp
    have hhigh_lt : ((eraseCastFin hk_lt i).1 \ lowElems).card < a := by
      have hcard := Finset.card_sdiff_add_card_eq_card hlow_sub
      rw [(eraseCastFin hk_lt i).2, hlow_card] at hcard; omega
    have hex_in : ∃ x ∈ S.1 ∩ (eraseCastFin hk_lt i).1, x ∈ lowElems := by
      by_contra hnone
      push Not at hnone
      have hle := Finset.card_le_card (show S.1 ∩ (eraseCastFin hk_lt i).1 ⊆
        (eraseCastFin hk_lt i).1 \ lowElems from
        fun x hx ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, hnone x hx⟩)
      omega
    obtain ⟨_, hx₁_inter, hx₁_low⟩ := hex_in
    obtain ⟨j₁, hj₁_idx, rfl⟩ := Finset.mem_image.mp hx₁_low
    have hex_out : ∃ x ∈ lowElems, x ∉ S.1 := by
      by_contra hnone
      push Not at hnone
      have hle := Finset.card_le_card (show lowElems ⊆ S.1 ∩ (eraseCastFin hk_lt i).1 from
        fun x hx ↦ Finset.mem_inter.mpr ⟨hnone x hx, hlow_sub hx⟩)
      omega
    obtain ⟨_, hx₂_low, hx₂_notS⟩ := hex_out
    obtain ⟨j₂, hj₂_idx, rfl⟩ := Finset.mem_image.mp hx₂_low
    by_cases hiS : Fin.castLE hk_lt i ∈ S.1
    · let i₁ : Fin (k + 1) := Fin.castLE hm_le j₁
      let w₁ := eraseCastFin hk_lt i₁
      have hij₁ : i₁ ≠ i := fun h ↦
        (Finset.mem_erase.mp hj₁_idx).1 (Fin.ext (by simpa [i₁, i] using congrArg Fin.val h))
      have hSw₁_inter : S.1 ∩ w₁.1 = insert (Fin.castLE hk_lt i)
          ((S.1 ∩ (eraseCastFin hk_lt i).1).erase (Fin.castLE hk_lt i₁)) := by
        ext t
        simp only [w₁, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, mem_eraseCastFin_iff]
        constructor
        · rintro ⟨htS, u, hu_ne, rfl⟩
          by_cases hui : u = i
          · exact Or.inl (congrArg (Fin.castLE hk_lt) hui)
          · refine Or.inr ⟨fun h ↦ hu_ne ?_, htS, u, hui, rfl⟩
            exact Fin.ext (by simpa [i₁] using congrArg Fin.val h)
        · rintro (rfl | ⟨ht_ne, htS, u, hu_ne, rfl⟩)
          · exact ⟨hiS, i, hij₁.symm, rfl⟩
          · exact ⟨htS, u, fun h ↦ ht_ne (congrArg (Fin.castLE hk_lt) h), rfl⟩
      have hi_not_er : Fin.castLE hk_lt i ∉
          (S.1 ∩ (eraseCastFin hk_lt i).1).erase (Fin.castLE hk_lt i₁) :=
        fun h ↦ ((castLE_mem_eraseCastFin hk_lt i i).mp
          (Finset.mem_inter.mp (Finset.erase_subset _ _ h)).2) rfl
      have hSw₁_card : (S.1 ∩ w₁.1).card = a := by
        rw [hSw₁_inter, Finset.card_insert_of_notMem hi_not_er,
          Finset.card_erase_of_mem hx₁_inter, hSi]
        omega
      exact ⟨w₁, Finset.mem_image_of_mem _ (Finset.mem_univ j₁),
        fun h ↦ hij₁ (eraseCastFin_injective hk_lt h),
        (generalizedJohnsonGraph_adj_iff_of_ne hak.ne' S w₁).mpr hSw₁_card⟩
    · let i₂ : Fin (k + 1) := Fin.castLE hm_le j₂
      let w₂ := eraseCastFin hk_lt i₂
      have hij₂ : i₂ ≠ i := fun h ↦
        (Finset.mem_erase.mp hj₂_idx).1 (Fin.ext (by simpa [i₂, i] using congrArg Fin.val h))
      have hSw₂_inter : S.1 ∩ w₂.1 = S.1 ∩ (eraseCastFin hk_lt i).1 := by
        ext t
        simp only [w₂, Finset.mem_inter, mem_eraseCastFin_iff]
        constructor
        · rintro ⟨htS, u, _, rfl⟩
          exact ⟨htS, u, fun hui ↦ hiS (hui ▸ htS), rfl⟩
        · rintro ⟨htS, u, _, rfl⟩
          exact ⟨htS, u, fun hui₂ ↦ hx₂_notS (by simpa [i₂, hui₂] using htS), rfl⟩
      exact ⟨w₂, Finset.mem_image_of_mem _ (Finset.mem_univ j₂),
        fun h ↦ hij₂ (eraseCastFin_injective hk_lt h),
        (generalizedJohnsonGraph_adj_iff_of_ne hak.ne' S w₂).mpr (by rw [hSw₂_inter, hSi])⟩
  exact (zeroBlockingNumber_le_finset_card hW_zbs).trans hW_card

/-- **Common-neighbor set-difference bound**: if `A` and `B` share a neighbor `C` in `J(n, k, a)`,
then `|A \ B| ≤ 2 * (k - a)`. -/
theorem card_sdiff_le_two_mul_of_common_neighbor {n k a : ℕ}
    {A B C : {s : Finset (Fin n) // s.card = k}}
    (hAC : (generalizedJohnsonGraph (Fin n) k a).Adj A C)
    (hBC : (generalizedJohnsonGraph (Fin n) k a).Adj B C) :
    (A.1 \ B.1).card ≤ 2 * (k - a) := by
  have hAC_inter : (A.1 ∩ C.1).card = a := (generalizedJohnsonGraph_adj k a A C).mp hAC |>.2
  have hCB_inter : (C.1 ∩ B.1).card = a := by
    rw [Finset.inter_comm]
    exact (generalizedJohnsonGraph_adj k a B C).mp hBC |>.2
  have hsub : A.1 \ B.1 ⊆ (A.1 \ C.1) ∪ (C.1 \ B.1) := by
    intro x hx
    obtain ⟨hxA, hxB⟩ := Finset.mem_sdiff.mp hx
    by_cases hxC : x ∈ C.1
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxC, hxB⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxA, hxC⟩)
  have hAC_sdiff : (A.1 \ C.1).card = k - a := by
    have hsum := Finset.card_sdiff_add_card_inter A.1 C.1
    rw [hAC_inter, A.2] at hsum; omega
  have hCB_sdiff : (C.1 \ B.1).card = k - a := by
    have hsum := Finset.card_sdiff_add_card_inter C.1 B.1
    rw [hCB_inter, C.2] at hsum; omega
  calc
    (A.1 \ B.1).card ≤ ((A.1 \ C.1) ∪ (C.1 \ B.1)).card := Finset.card_le_card hsub
    _ ≤ (A.1 \ C.1).card + (C.1 \ B.1).card := Finset.card_union_le _ _
    _ = 2 * (k - a) := by rw [hAC_sdiff, hCB_sdiff]; omega

end UpperBound

end Papers.arxiv_2508_02125
