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

public import Papers.arxiv_2508_02125.GeneralizedKneserSmall
public import Papers.arxiv_2508_02125.GeneralizedJohnsonSmall

/-!
# Zero Blocking Numbers of Kneser and Johnson Graphs

Formalizes the exact zero blocking numbers `B(K(n, k))` and `B(J(n, k))` from Section 1 of
`arXiv:2508.02125v1`:
1. **Theorem `\label{2024agm}` (Afzali–Ghodrati–Maimani)**: `B(K(n, k)) = k + 2` (`k ≥ 2`,
   `n ≥ 2 * k + 1`), `B(J(n, k)) = k + 1` (`k ≥ 1`, `n ≥ 2 * k`, `(n, k) ≠ (4, 2)`), and
   `B(J(4, 2)) = 2`.
2. **Boundary remarks**: `B(K(n, 1)) = min n 2` (`1 ≤ n`), `B(K(2k, k)) = 2` (`1 ≤ k`),
   `B(K(n, k)) = 1` (`1 ≤ k ≤ n < 2 * k`), `B(J(n, 1)) = min n 2` (`1 ≤ n`), `B(J(k, k)) = 1`.
3. **Complement duality (`Proposition \label{change k a}`)**: `B(J(n, k)) = n - k + 1` for
   `k + 1 ≤ n < 2 * k`, and combined statement.

All results are proved under standard Lean axioms.

## Main declarations

- `zeroBlockingNumber_kneserGraph_eq_add_two`, `zeroBlockingNumber_kneserGraph_one`,
  `zeroBlockingNumber_kneserGraph_two_mul`, `zeroBlockingNumber_kneserGraph_of_le_two_mul_sub_one`
- `zeroBlockingNumber_johnsonGraph_fin_four_two`, `zeroBlockingNumber_johnsonGraph_eq_add_one`,
  `zeroBlockingNumber_kneserGraph_and_johnsonGraph_agm2024`
- `zeroBlockingNumber_johnsonGraph_one`, `zeroBlockingNumber_johnsonGraph_self`,
  `zeroBlockingNumber_johnsonGraph_of_lt_two_mul`,
  `zeroBlockingNumber_generalizedJohnsonGraph_compl_and_johnsonGraph`

## Source correspondence & errata

Corresponds to `arXiv:2508.02125`
(`2025-07-18-zero_blocking-K_n,k,a_-J_n,k,a_-whlin.tex`):
Theorem `\label{2024agm}` (L114–118), Boundary remarks (L120–121), and
Proposition `\label{change k a}` Part 2 and combined statement (L125–134). Source discrepancies:
None.
-/

public section

namespace Papers.arxiv_2508_02125

open SimpleGraph Finset Function

/-! ### 1. Kneser Graph Exact Values -/

section KneserBounds

/-- For `k ≥ 2` and `n ≥ 2 * k + 1`, `B(K(n, k)) = k + 2`. -/
theorem zeroBlockingNumber_kneserGraph_eq_add_two {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * k + 1 ≤ n) :
    (kneserGraph (Fin n) k).zeroBlockingNumber = k + 2 := by
  refine le_antisymm ?_ ?_
  · let A : Finset (Fin n) := (Finset.univ : Finset (Fin (k - 1))).map (Fin.castLEEmb (by omega))
    have hAcard : A.card = k - 1 := by simp [A]
    let b (i : Fin (k + 2)) : Fin n := ⟨k - 1 + i.val, by omega⟩
    have hbinj : Injective b := fun i j hij ↦ by
      have hval := congrArg Fin.val hij; dsimp only [b] at hval; exact Fin.ext (by omega)
    have hbA (i : Fin (k + 2)) : b i ∉ A := by
      intro hmem
      obtain ⟨t, _, ht⟩ := Finset.mem_map.mp hmem
      have hval := congrArg Fin.val ht
      rw [Fin.castLEEmb_apply] at hval
      change t.val = k - 1 + i.val at hval
      have hlt : t.val < k - 1 := t.isLt
      omega
    let Wfun (i : Fin (k + 2)) : {s : Finset (Fin n) // s.card = k} :=
      ⟨insert (b i) A, by rw [Finset.card_insert_of_notMem (hbA i), hAcard]; omega⟩
    have hWinj : Injective Wfun := fun i j hij ↦ by
      have hmem : b i ∈ (Wfun j).1 := hij ▸ Finset.mem_insert_self (b i) A
      rcases Finset.mem_insert.mp hmem with heq | hmemA
      · exact hbinj heq
      · exact absurd hmemA (hbA i)
    let W : Finset {s : Finset (Fin n) // s.card = k} := Finset.univ.image Wfun
    have hWne : W.Nonempty := ⟨Wfun ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hWcard : W.card ≤ k + 2 := Finset.card_image_le.trans (by simp)
    have hWblock : (kneserGraph (Fin n) k).IsZeroBlockingSet (W : Set _) := by
      refine isZeroBlockingSet_finset_of_forall_exists_adj hWne fun S _ w hw hadj ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
      have hdisj : Disjoint S.1 (Wfun i).1 :=
        (kneserGraph_adj_iff_disjoint (by omega) S (Wfun i)).mp hadj
      have hSA : Disjoint S.1 A := hdisj.mono_right (Finset.subset_insert _ _)
      have hbiS : b i ∉ S.1 := fun hmem ↦
        Finset.disjoint_left.mp hdisj hmem (Finset.mem_insert_self _ _)
      let hit : Finset (Fin (k + 2)) := Finset.univ.filter (fun j ↦ b j ∈ S.1)
      have hhit_sub : hit.map ⟨b, hbinj⟩ ⊆ S.1 := fun x hx ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx; exact (Finset.mem_filter.mp hj).2
      have hhit_card : hit.card ≤ k := by
        simpa [Finset.card_map, S.2] using Finset.card_le_card hhit_sub
      have hi_not_hit : i ∉ hit := fun h ↦ hbiS (Finset.mem_filter.mp h).2
      obtain ⟨j, hj⟩ : ((Finset.univ : Finset (Fin (k + 2))) \ insert i hit).Nonempty :=
        Finset.card_pos.mp (by
          have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert i hit))
          rw [Finset.card_insert_of_notMem hi_not_hit, Finset.card_fin] at hcard; omega)
      have hj_not : j ∉ insert i hit := (Finset.mem_sdiff.mp hj).2
      have hji : j ≠ i := fun h ↦ hj_not (h ▸ Finset.mem_insert_self i hit)
      have hbjS : b j ∉ S.1 := fun hmem ↦
        hj_not (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩))
      refine ⟨Wfun j, Finset.mem_image_of_mem _ (Finset.mem_univ j),
        fun h ↦ hji (hWinj h), ?_⟩
      exact (kneserGraph_adj_iff_disjoint (by omega) S (Wfun j)).mpr
        (Finset.disjoint_insert_right.mpr ⟨hbjS, hSA⟩)
    exact ((kneserGraph (Fin n) k).zeroBlockingNumber_le_finset_card hWblock).trans hWcard
  · rw [← generalizedKneserGraph_zero_right]
    have hlow := ceil_sub_div_add_one_add_two_le_zeroBlockingNumber_generalizedKneserGraph_of_lt
      (n := n) (k := k) (a := 0) hk (by omega)
    have hceil : k + 1 ≤ Nat.ceil (((k - 0 : ℕ) : ℚ) / ((0 + 1 : ℕ) : ℚ)) + 1 :=
      (le_ceil_sub_div_add_one_iff (Nat.zero_le k) (by omega : 1 ≤ k + 1)).mpr (by omega)
    omega

/-- When `1 ≤ n`, `B(K(n, 1)) = min n 2`. -/
theorem zeroBlockingNumber_kneserGraph_one {n : ℕ} (hn : 1 ≤ n) :
    (kneserGraph (Fin n) 1).zeroBlockingNumber = min n 2 := by
  rw [← generalizedKneserGraph_zero_right]
  have h := zeroBlockingNumber_generalizedKneserGraph_pred (n := n) (k := 1) le_rfl hn
  simpa [Nat.sub_add_cancel hn] using h

/-- When `1 ≤ k`, `B(K(2k, k)) = 2`. -/
theorem zeroBlockingNumber_kneserGraph_two_mul {k : ℕ} (hk : 1 ≤ k) :
    (kneserGraph (Fin (2 * k)) k).zeroBlockingNumber = 2 := by
  rw [← generalizedKneserGraph_zero_right]
  exact zeroBlockingNumber_generalizedKneserGraph_two_mul_zero hk

/-- When `k ≤ n < 2 * k`, `K(n, k)` is edgeless on a nonempty vertex set, so `B(K(n, k)) = 1`. -/
theorem zeroBlockingNumber_kneserGraph_of_le_two_mul_sub_one {n k : ℕ}
    (hkn : k ≤ n) (hlt : n < 2 * k) :
    (kneserGraph (Fin n) k).zeroBlockingNumber = 1 := by
  rw [← generalizedKneserGraph_zero_right]
  exact zeroBlockingNumber_generalizedKneserGraph_of_le_two_mul_sub_one hkn (by omega)

end KneserBounds

/-! ### 2. Johnson Graph Exact Values and Theorem `\label{2024agm}` -/

section JohnsonBounds

/-- Exceptional case `B(J(4, 2)) = 2`. -/
theorem zeroBlockingNumber_johnsonGraph_fin_four_two :
    (johnsonGraph (Fin 4) 2).zeroBlockingNumber = 2 := by
  rw [← generalizedJohnsonGraph_add_one_left]
  exact zeroBlockingNumber_generalizedJohnsonGraph_four_mul_pos (a := 1) le_rfl

private def johnsonNbrs {n k : ℕ} (W : Finset {s : Finset (Fin n) // s.card = k})
    (w₀ : {s : Finset (Fin n) // s.card = k}) :
    Finset {s : Finset (Fin n) // s.card = k} :=
  (W.erase w₀).filter (fun w ↦ (w₀.1 ∩ w.1).card = k - 1)

private def johnsonDistTwo {n k : ℕ} (W : Finset {s : Finset (Fin n) // s.card = k})
    (w₀ : {s : Finset (Fin n) // s.card = k}) :
    Finset {s : Finset (Fin n) // s.card = k} :=
  (W.erase w₀).filter (fun w ↦ (w₀.1 ∩ w.1).card = k - 2)

private def johnsonRowCover {n k : ℕ} (W : Finset {s : Finset (Fin n) // s.card = k})
    (w₀ : {s : Finset (Fin n) // s.card = k}) : Finset (Fin n) :=
  (johnsonNbrs W w₀).biUnion (fun w ↦ w₀.1 \ w.1)

private def johnsonColCover {n k : ℕ} (W : Finset {s : Finset (Fin n) // s.card = k})
    (w₀ : {s : Finset (Fin n) // s.card = k}) : Finset (Fin n) :=
  (johnsonNbrs W w₀).biUnion (fun w ↦ w.1 \ w₀.1)

private lemma johnsonGraph_cover_ineq {n k : ℕ} (hk : 3 ≤ k)
    {W : Finset {s : Finset (Fin n) // s.card = k}}
    (hW : (johnsonGraph (Fin n) k).IsMinimumZeroBlockingSet (W : Set _))
    {w₀ : {s : Finset (Fin n) // s.card = k}} (hw₀ : w₀ ∈ W) :
    johnsonRowCover W w₀ ⊆ w₀.1 ∧ johnsonColCover W w₀ ⊆ w₀.1ᶜ ∧
      (johnsonRowCover W w₀).card ≤ (johnsonNbrs W w₀).card ∧
      (johnsonColCover W w₀).card ≤ (johnsonNbrs W w₀).card ∧
      (w₀.1 \ johnsonRowCover W w₀) ×ˢ (w₀.1ᶜ \ johnsonColCover W w₀) ⊆
        (johnsonDistTwo W w₀).biUnion (fun w ↦ (w₀.1 \ w.1) ×ˢ (w.1 \ w₀.1)) ∧
      (k - (johnsonRowCover W w₀).card) * (n - k - (johnsonColCover W w₀).card) ≤
        4 * (johnsonDistTwo W w₀).card := by
  have hrow_sub : johnsonRowCover W w₀ ⊆ w₀.1 :=
    Finset.biUnion_subset.mpr fun _ _ ↦ Finset.sdiff_subset
  have hcol_sub : johnsonColCover W w₀ ⊆ w₀.1ᶜ :=
    Finset.biUnion_subset.mpr fun _ _ x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  have hrow_card : (johnsonRowCover W w₀).card ≤ (johnsonNbrs W w₀).card := by
    calc (johnsonRowCover W w₀).card
        ≤ ∑ w ∈ johnsonNbrs W w₀, (w₀.1 \ w.1).card := Finset.card_biUnion_le
      _ = ∑ _ ∈ johnsonNbrs W w₀, 1 := Finset.sum_congr rfl fun w hw ↦ by
          have h1 := Finset.card_sdiff_add_card_inter w₀.1 w.1
          have h2 : (w₀.1 ∩ w.1).card = k - 1 := (Finset.mem_filter.mp hw).2
          rw [w₀.2] at h1; omega
      _ = (johnsonNbrs W w₀).card := by simp
  have hcol_card : (johnsonColCover W w₀).card ≤ (johnsonNbrs W w₀).card := by
    calc (johnsonColCover W w₀).card
        ≤ ∑ w ∈ johnsonNbrs W w₀, (w.1 \ w₀.1).card := Finset.card_biUnion_le
      _ = ∑ _ ∈ johnsonNbrs W w₀, 1 := Finset.sum_congr rfl fun w hw ↦ by
          have h1 := Finset.card_sdiff_add_card_inter w.1 w₀.1
          have h2 : (w₀.1 ∩ w.1).card = k - 1 := (Finset.mem_filter.mp hw).2
          rw [Finset.inter_comm, w.2] at h1; omega
      _ = (johnsonNbrs W w₀).card := by simp
  have hprod_sub : (w₀.1 \ johnsonRowCover W w₀) ×ˢ (w₀.1ᶜ \ johnsonColCover W w₀) ⊆
      (johnsonDistTwo W w₀).biUnion (fun w ↦ (w₀.1 \ w.1) ×ˢ (w.1 \ w₀.1)) := by
    intro ⟨x, y⟩ hxy
    rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
    have hx₀ : x ∈ w₀.1 := (Finset.mem_sdiff.mp hx).1
    have hxrow : x ∉ johnsonRowCover W w₀ := (Finset.mem_sdiff.mp hx).2
    have hy₀ : y ∉ w₀.1 := Finset.mem_compl.mp (Finset.mem_sdiff.mp hy).1
    have hycol : y ∉ johnsonColCover W w₀ := (Finset.mem_sdiff.mp hy).2
    have hy_er : y ∉ w₀.1.erase x := fun h ↦ hy₀ (Finset.erase_subset _ _ h)
    let Sxy : {s : Finset (Fin n) // s.card = k} := ⟨insert y (w₀.1.erase x), by
      rw [Finset.card_insert_of_notMem hy_er, Finset.card_erase_of_mem hx₀, w₀.2]; omega⟩
    have hinter₀ : Sxy.1 ∩ w₀.1 = w₀.1.erase x := by
      ext z; simp only [Sxy, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun ⟨hz, hzw₀⟩ ↦ hz.elim (fun h ↦ absurd (h ▸ hzw₀) hy₀) id,
        fun ⟨hzx, hzw₀⟩ ↦ ⟨Or.inr ⟨hzx, hzw₀⟩, hzw₀⟩⟩
    have hadj₀ : (johnsonGraph (Fin n) k).Adj Sxy w₀ := by
      rw [johnsonGraph_adj, hinter₀, Finset.card_erase_of_mem hx₀, w₀.2]; omega
    by_cases hSxy : Sxy ∈ W
    · exfalso
      have hmemR : Sxy ∈ johnsonNbrs W w₀ := Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨fun h ↦ hy₀ (h ▸ Finset.mem_insert_self y _), hSxy⟩, by
          rw [Finset.inter_comm, hinter₀, Finset.card_erase_of_mem hx₀, w₀.2]⟩
      have hxS : x ∉ Sxy.1 := by
        simp only [Sxy, Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false, false_and,
          or_false]
        exact fun hxy_eq ↦ hy₀ (hxy_eq ▸ hx₀)
      exact hxrow (Finset.mem_biUnion.mpr ⟨Sxy, hmemR, Finset.mem_sdiff.mpr ⟨hx₀, hxS⟩⟩)
    · obtain ⟨w, hwW, hwne, hSw⟩ := hW.forall_exists_adj hSxy hw₀ hadj₀
      have hSw_card : (Sxy.1 ∩ w.1).card = k - 1 := by rw [johnsonGraph_adj] at hSw; omega
      by_cases hxw : x ∈ w.1 <;> by_cases hyw : y ∈ w.1
      · exfalso
        have heq : Sxy.1 ∩ w.1 = insert y ((w₀.1 ∩ w.1).erase x) := by
          ext z; simp only [Sxy, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun ⟨hz, hzw⟩ ↦ hz.elim Or.inl fun ⟨hzx, hzw₀⟩ ↦ Or.inr ⟨hzx, hzw₀, hzw⟩,
            fun hz ↦ hz.elim (fun h ↦ ⟨Or.inl h, h ▸ hyw⟩)
              fun ⟨hzx, hzw₀, hzw⟩ ↦ ⟨Or.inr ⟨hzx, hzw₀⟩, hzw⟩⟩
        have hy_not_er : y ∉ (w₀.1 ∩ w.1).erase x := fun h ↦
          hy₀ (Finset.mem_inter.mp (Finset.erase_subset _ _ h)).1
        have hcard_eq : (w₀.1 ∩ w.1).card = k - 1 := by
          rw [heq, Finset.card_insert_of_notMem hy_not_er,
            Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hx₀, hxw⟩)] at hSw_card; omega
        exact hycol (Finset.mem_biUnion.mpr ⟨w,
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwne, hwW⟩, hcard_eq⟩,
          Finset.mem_sdiff.mpr ⟨hyw, hy₀⟩⟩)
      · exfalso
        have heq : Sxy.1 ∩ w.1 = (w₀.1 ∩ w.1).erase x := by
          ext z; simp only [Sxy, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun ⟨hz, hzw⟩ ↦ hz.elim (fun h ↦ absurd (h ▸ hzw) hyw)
              fun ⟨hzx, hzw₀⟩ ↦ ⟨hzx, hzw₀, hzw⟩,
            fun ⟨hzx, hzw₀, hzw⟩ ↦ ⟨Or.inr ⟨hzx, hzw₀⟩, hzw⟩⟩
        have hle_k : (w₀.1 ∩ w.1).card ≤ k :=
          (Finset.card_le_card Finset.inter_subset_left).trans_eq w₀.2
        have hcard_eq : (w₀.1 ∩ w.1).card = k := by
          rw [heq, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨hx₀, hxw⟩)] at hSw_card; omega
        have hEq : w₀.1 ∩ w.1 = w₀.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard_eq, w₀.2])
        exact hwne (Subtype.ext (Finset.eq_of_subset_of_card_le (hEq ▸ Finset.inter_subset_right)
          (by rw [w₀.2, w.2])).symm)
      · have heq : Sxy.1 ∩ w.1 = insert y (w₀.1 ∩ w.1) := by
          ext z; simp only [Sxy, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun ⟨hz, hzw⟩ ↦ hz.elim Or.inl fun ⟨_, hzw₀⟩ ↦ Or.inr ⟨hzw₀, hzw⟩,
            fun hz ↦ hz.elim (fun h ↦ ⟨Or.inl h, h ▸ hyw⟩)
              fun ⟨hzw₀, hzw⟩ ↦ ⟨Or.inr ⟨fun h ↦ hxw (h ▸ hzw), hzw₀⟩, hzw⟩⟩
        have hy_not : y ∉ w₀.1 ∩ w.1 := fun h ↦ hy₀ (Finset.mem_inter.mp h).1
        have hcard_eq : (w₀.1 ∩ w.1).card = k - 2 := by
          rw [heq, Finset.card_insert_of_notMem hy_not] at hSw_card; omega
        exact Finset.mem_biUnion.mpr ⟨w,
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwne, hwW⟩, hcard_eq⟩,
          Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨hx₀, hxw⟩,
            Finset.mem_sdiff.mpr ⟨hyw, hy₀⟩⟩⟩
      · exfalso
        have heq : Sxy.1 ∩ w.1 = w₀.1 ∩ w.1 := by
          ext z; simp only [Sxy, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun ⟨hz, hzw⟩ ↦ hz.elim (fun h ↦ absurd (h ▸ hzw) hyw)
              fun ⟨_, hzw₀⟩ ↦ ⟨hzw₀, hzw⟩,
            fun ⟨hzw₀, hzw⟩ ↦ ⟨Or.inr ⟨fun h ↦ hxw (h ▸ hzw), hzw₀⟩, hzw⟩⟩
        exact hxrow (Finset.mem_biUnion.mpr ⟨w,
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwne, hwW⟩, heq ▸ hSw_card⟩,
          Finset.mem_sdiff.mpr ⟨hx₀, hxw⟩⟩)
  refine ⟨hrow_sub, hcol_sub, hrow_card, hcol_card, hprod_sub, ?_⟩
  have hlhs : ((w₀.1 \ johnsonRowCover W w₀) ×ˢ (w₀.1ᶜ \ johnsonColCover W w₀)).card =
      (k - (johnsonRowCover W w₀).card) * (n - k - (johnsonColCover W w₀).card) := by
    rw [Finset.card_product, Finset.card_sdiff_of_subset hrow_sub,
      Finset.card_sdiff_of_subset hcol_sub, w₀.2, Finset.card_compl, Fintype.card_fin, w₀.2]
  have hrhs : ((johnsonDistTwo W w₀).biUnion (fun w ↦ (w₀.1 \ w.1) ×ˢ (w.1 \ w₀.1))).card ≤
      4 * (johnsonDistTwo W w₀).card := by
    calc ((johnsonDistTwo W w₀).biUnion (fun w ↦ (w₀.1 \ w.1) ×ˢ (w.1 \ w₀.1))).card
        ≤ ∑ w ∈ johnsonDistTwo W w₀, ((w₀.1 \ w.1) ×ˢ (w.1 \ w₀.1)).card := Finset.card_biUnion_le
      _ = ∑ _ ∈ johnsonDistTwo W w₀, 4 := Finset.sum_congr rfl fun w hw ↦ by
          have hinter : (w₀.1 ∩ w.1).card = k - 2 := (Finset.mem_filter.mp hw).2
          have h1 := Finset.card_sdiff_add_card_inter w₀.1 w.1
          have h2 := Finset.card_sdiff_add_card_inter w.1 w₀.1
          rw [Finset.inter_comm, w.2] at h2; rw [w₀.2] at h1
          rw [Finset.card_product, show (w₀.1 \ w.1).card = 2 by omega,
            show (w.1 \ w₀.1).card = 2 by omega]
      _ = 4 * (johnsonDistTwo W w₀).card := by simp [Nat.mul_comm]
  exact hlhs ▸ (Finset.card_le_card hprod_sub).trans hrhs

private lemma pairwiseDisjoint_of_card_biUnion_eq {α β : Type*} [DecidableEq β]
    {R : Finset α} {f : α → Finset β} (h1 : ∀ w ∈ R, (f w).card = 1)
    (heq : (R.biUnion f).card = R.card) :
    ∀ w₁ ∈ R, ∀ w₂ ∈ R, w₁ ≠ w₂ → Disjoint (f w₁) (f w₂) := by
  classical
  intro w₁ hw₁ w₂ hw₂ hne
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hf1 : f w₁ = {x} := by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (h1 w₁ hw₁)
    rw [hy] at hx₁ ⊢
    rw [Finset.mem_singleton.mp hx₁]
  have hf2 : f w₂ = {x} := by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (h1 w₂ hw₂)
    rw [hy] at hx₂ ⊢
    rw [Finset.mem_singleton.mp hx₂]
  have hbi : R.biUnion f ⊆ (R.erase w₂).biUnion f := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := Finset.mem_biUnion.mp hz
    by_cases hww₂ : w = w₂
    · subst hww₂
      refine Finset.mem_biUnion.mpr ⟨w₁, Finset.mem_erase.mpr ⟨hne, hw₁⟩, ?_⟩
      rwa [hf1, ← hf2]
    · exact Finset.mem_biUnion.mpr ⟨w, Finset.mem_erase.mpr ⟨hww₂, hw⟩, hzw⟩
  have hle := Finset.card_le_card hbi
  have hsum : ((R.erase w₂).biUnion f).card ≤ ∑ w ∈ R.erase w₂, (f w).card := Finset.card_biUnion_le
  have hsum_eq : ∑ w ∈ R.erase w₂, (f w).card = R.card - 1 := by
    calc ∑ w ∈ R.erase w₂, (f w).card
        = ∑ _ ∈ R.erase w₂, 1 := Finset.sum_congr rfl fun w hw ↦ h1 w (Finset.erase_subset _ _ hw)
      _ = (R.erase w₂).card := by simp
      _ = R.card - 1 := Finset.card_erase_of_mem hw₂
  have hpos : 0 < R.card := Finset.card_pos.mpr ⟨w₂, hw₂⟩
  omega

private lemma johnson_inter_of_disj_sdiff {n k : ℕ} (hk : 3 ≤ k) {w₁ w₂ w : Finset (Fin n)}
    (hw₁ : w₁.card = k) (hi₂ : (w₁ ∩ w₂).card = k - 1) (hiw : (w₁ ∩ w).card = k - 1)
    (hd_row : Disjoint (w₁ \ w₂) (w₁ \ w)) (hd_col : Disjoint (w₂ \ w₁) (w \ w₁)) :
    (w₂ ∩ w).card = k - 2 := by
  have hsplit : w₂ ∩ w =
      (w₁ \ ((w₁ \ w₂) ∪ (w₁ \ w))) ∪ ((w₂ \ w₁) ∩ (w \ w₁)) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj_col : (w₂ \ w₁) ∩ (w \ w₁) = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hd_col
  have hsub_union : (w₁ \ w₂) ∪ (w₁ \ w) ⊆ w₁ :=
    Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset
  have h1 := Finset.card_sdiff_add_card_inter w₁ w₂
  have h2 := Finset.card_sdiff_add_card_inter w₁ w
  rw [hsplit, hdisj_col, Finset.union_empty, Finset.card_sdiff_of_subset hsub_union,
    Finset.card_union_of_disjoint hd_row, hw₁]
  omega

private lemma johnson_inter_ws {n k : ℕ} (hk : 3 ≤ k) {w₁ w₂ ws : Finset (Fin n)}
    (hw₁ : w₁.card = k) (hi₂ : (w₁ ∩ w₂).card = k - 1) (his : (w₁ ∩ ws).card = k - 2)
    (hrow : w₁ \ w₂ ⊆ ws) (hcol : Disjoint (w₂ \ w₁) ws) :
    (w₂ ∩ ws).card = k - 3 := by
  have hsplit : w₂ ∩ ws = ((w₁ ∩ ws) \ (w₁ \ w₂)) ∪ ((w₂ \ w₁) ∩ ws) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hdisj_ws : (w₂ \ w₁) ∩ ws = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hcol
  have hsub_ws : w₁ \ w₂ ⊆ w₁ ∩ ws := Finset.subset_inter Finset.sdiff_subset hrow
  have h1 := Finset.card_sdiff_add_card_inter w₁ w₂
  rw [hsplit, hdisj_ws, Finset.union_empty, Finset.card_sdiff_of_subset hsub_ws, his]
  omega

private lemma johnsonGraph_cover_tight {n k : ℕ} (hk3 : 3 ≤ k) (hn : 2 * k ≤ n)
    {W : Finset {s : Finset (Fin n) // s.card = k}}
    (hW : (johnsonGraph (Fin n) k).IsMinimumZeroBlockingSet (W : Set _))
    {w₁ : {s : Finset (Fin n) // s.card = k}} (hw₁ : w₁ ∈ W) (hWle : W.card ≤ k) :
    n = 2 * k ∧ (johnsonNbrs W w₁).card = k - 2 ∧ (johnsonDistTwo W w₁).card = 1 ∧
      (johnsonRowCover W w₁).card = (johnsonNbrs W w₁).card ∧
      (johnsonColCover W w₁).card = (johnsonNbrs W w₁).card ∧
      W.erase w₁ = johnsonNbrs W w₁ ∪ johnsonDistTwo W w₁ ∧
      ∃ w_s ∈ johnsonDistTwo W w₁, johnsonDistTwo W w₁ = {w_s} ∧
        johnsonRowCover W w₁ ⊆ w_s.1 ∧ Disjoint (johnsonColCover W w₁) w_s.1 := by
  obtain ⟨hrow_sub, hcol_sub, hrow_le, hcol_le, hprod_sub, hineq₁⟩ :=
    johnsonGraph_cover_ineq hk3 hW hw₁
  obtain ⟨R, hR⟩ : ∃ x, johnsonNbrs W w₁ = x := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ x, johnsonDistTwo W w₁ = x := ⟨_, rfl⟩
  obtain ⟨rowCover, hrow⟩ : ∃ x, johnsonRowCover W w₁ = x := ⟨_, rfl⟩
  obtain ⟨colCover, hcol⟩ : ∃ x, johnsonColCover W w₁ = x := ⟨_, rfl⟩
  rw [hR] at hrow_le hcol_le ⊢
  rw [hS₂] at hprod_sub hineq₁ ⊢
  rw [hrow] at hrow_sub hrow_le hprod_sub hineq₁ ⊢
  rw [hcol] at hcol_sub hcol_le hprod_sub hineq₁ ⊢
  have hRS₂_disj : Disjoint R S₂ := by
    rw [← hR, ← hS₂]
    exact Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      have h1 : (w₁.1 ∩ w.1).card = k - 1 := (Finset.mem_filter.mp hw1).2
      have h2 : (w₁.1 ∩ w.1).card = k - 2 := (Finset.mem_filter.mp hw2).2
      omega
  have hRS₂_sub : R ∪ S₂ ⊆ W.erase w₁ := by
    rw [← hR, ← hS₂]
    exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hRS₂_card : R.card + S₂.card ≤ k - 1 := by
    have hle := Finset.card_le_card hRS₂_sub
    rw [Finset.card_union_of_disjoint hRS₂_disj, Finset.card_erase_of_mem hw₁] at hle
    omega
  let t : ℕ := k - R.card
  have ht_pos : 1 ≤ t := by omega
  have ht_quad : t * t ≤ 4 * (t - 1) := by
    have h1 : t ≤ k - rowCover.card := by omega
    have h2 : t ≤ n - k - colCover.card := by omega
    have h3 : S₂.card ≤ t - 1 := by omega
    calc t * t ≤ (k - rowCover.card) * (n - k - colCover.card) := Nat.mul_le_mul h1 h2
      _ ≤ 4 * S₂.card := hineq₁
      _ ≤ 4 * (t - 1) := Nat.mul_le_mul_left 4 h3
  have ht_eq : t = 2 := by
    by_contra hne_t
    rcases (by omega : t = 1 ∨ 3 ≤ t) with ht1 | ht3
    · rw [ht1] at ht_quad; omega
    · have htu : t = (t - 2) + 2 := by omega
      have hmul : (t - 2 + 2) * (t - 2 + 2) = (t - 2) * (t - 2) + 4 * (t - 2) + 4 := by ring
      have hupos : 0 < (t - 2) * (t - 2) := Nat.mul_pos (by omega) (by omega)
      rw [htu, hmul] at ht_quad; omega
  have hR_card : R.card = k - 2 := by omega
  have hS₂_card : S₂.card = 1 := by
    have h1 : t * t ≤ (k - rowCover.card) * (n - k - colCover.card) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [ht_eq] at h1; omega
  have hrow_eq : rowCover.card = R.card := by
    have h2 : 2 ≤ n - k - colCover.card := by omega
    by_contra hlt_row
    have hmul : 3 * 2 ≤ (k - rowCover.card) * (n - k - colCover.card) :=
      Nat.mul_le_mul (by omega) h2
    omega
  have hcol_eq : colCover.card = R.card := by
    have h2 : k - rowCover.card = 2 := by omega
    rw [h2] at hineq₁; omega
  have hn_eq : n = 2 * k := by
    have h2 : k - rowCover.card = 2 := by omega
    rw [h2] at hineq₁; omega
  have hW_er_eq : W.erase w₁ = R ∪ S₂ := by
    refine (Finset.eq_of_subset_of_card_le hRS₂_sub ?_).symm
    rw [Finset.card_union_of_disjoint hRS₂_disj, hR_card, hS₂_card, Finset.card_erase_of_mem hw₁]
    omega
  obtain ⟨w_s, hw_s_eq⟩ := Finset.card_eq_one.mp hS₂_card
  have hw_s_mem : w_s ∈ S₂ := hw_s_eq ▸ Finset.mem_singleton_self w_s
  have hw_s_card : (w₁.1 ∩ w_s.1).card = k - 2 := by
    rw [← hS₂] at hw_s_mem; exact (Finset.mem_filter.mp hw_s_mem).2
  have hprod_eq : (w₁.1 \ rowCover) ×ˢ (w₁.1ᶜ \ colCover) =
      (w₁.1 \ w_s.1) ×ˢ (w_s.1 \ w₁.1) := by
    rw [hw_s_eq, Finset.singleton_biUnion] at hprod_sub
    refine Finset.eq_of_subset_of_card_le hprod_sub ?_
    have hlhs : ((w₁.1 \ rowCover) ×ˢ (w₁.1ᶜ \ colCover)).card = 4 := by
      rw [Finset.card_product, Finset.card_sdiff_of_subset hrow_sub,
        Finset.card_sdiff_of_subset hcol_sub, w₁.2, Finset.card_compl, Fintype.card_fin, w₁.2]
      rw [show k - rowCover.card = 2 by omega, show n - k - colCover.card = 2 by omega]
    have hrhs : ((w₁.1 \ w_s.1) ×ˢ (w_s.1 \ w₁.1)).card = 4 := by
      have h1 := Finset.card_sdiff_add_card_inter w₁.1 w_s.1
      have h2 := Finset.card_sdiff_add_card_inter w_s.1 w₁.1
      rw [Finset.inter_comm, w_s.2, hw_s_card] at h2
      rw [w₁.2, hw_s_card] at h1
      rw [Finset.card_product, show (w₁.1 \ w_s.1).card = 2 by omega,
        show (w_s.1 \ w₁.1).card = 2 by omega]
    omega
  have hrow_sub_ws : rowCover ⊆ w_s.1 := by
    obtain ⟨y₀, hy₀⟩ : (w₁.1ᶜ \ colCover).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset hcol_sub, Finset.card_compl, Fintype.card_fin, w₁.2]; omega)
    have hUrow_sub : w₁.1 \ rowCover ⊆ w₁.1 \ w_s.1 := fun x hx ↦ by
      have hp : (x, y₀) ∈ (w₁.1 \ w_s.1) ×ˢ (w_s.1 \ w₁.1) :=
        hprod_eq ▸ Finset.mem_product.mpr ⟨hx, hy₀⟩
      exact (Finset.mem_product.mp hp).1
    have hUrow_eq : w₁.1 \ rowCover = w₁.1 \ w_s.1 := by
      refine Finset.eq_of_subset_of_card_le hUrow_sub ?_
      have h1 := Finset.card_sdiff_add_card_inter w₁.1 w_s.1
      rw [w₁.2, hw_s_card] at h1
      rw [Finset.card_sdiff_of_subset hrow_sub, w₁.2]; omega
    intro x hx; by_contra hxws
    have hmem : x ∈ w₁.1 \ rowCover := hUrow_eq ▸ Finset.mem_sdiff.mpr ⟨hrow_sub hx, hxws⟩
    exact (Finset.mem_sdiff.mp hmem).2 hx
  have hcol_disj_ws : Disjoint colCover w_s.1 := by
    obtain ⟨x₀, hx₀⟩ : (w₁.1 \ rowCover).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_sdiff_of_subset hrow_sub, w₁.2]; omega)
    have hUcol_sub : w₁.1ᶜ \ colCover ⊆ w_s.1 \ w₁.1 := fun y hy ↦ by
      have hp : (x₀, y) ∈ (w₁.1 \ w_s.1) ×ˢ (w_s.1 \ w₁.1) :=
        hprod_eq ▸ Finset.mem_product.mpr ⟨hx₀, hy⟩
      exact (Finset.mem_product.mp hp).2
    have hUcol_eq : w₁.1ᶜ \ colCover = w_s.1 \ w₁.1 := by
      refine Finset.eq_of_subset_of_card_le hUcol_sub ?_
      have h2 := Finset.card_sdiff_add_card_inter w_s.1 w₁.1
      rw [Finset.inter_comm, w_s.2, hw_s_card] at h2
      rw [Finset.card_sdiff_of_subset hcol_sub, Finset.card_compl, Fintype.card_fin, w₁.2]; omega
    refine Finset.disjoint_left.mpr fun y hycol hyws ↦ ?_
    have hmem : y ∈ w₁.1ᶜ \ colCover :=
      hUcol_eq ▸ Finset.mem_sdiff.mpr ⟨hyws, Finset.mem_compl.mp (hcol_sub hycol)⟩
    exact (Finset.mem_sdiff.mp hmem).2 hycol
  exact ⟨hn_eq, hR_card, hS₂_card, hrow_eq, hcol_eq, hW_er_eq, w_s, hw_s_mem, hw_s_eq,
    hrow_sub_ws, hcol_disj_ws⟩

private lemma johnsonGraph_no_small_blocking_set {n k : ℕ} (hk3 : 3 ≤ k) (hn : 2 * k ≤ n)
    {W : Finset {s : Finset (Fin n) // s.card = k}}
    (hW : (johnsonGraph (Fin n) k).IsMinimumZeroBlockingSet (W : Set _))
    (hWpos : 0 < W.card) (hWle : W.card ≤ k) : False := by
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hWpos
  obtain ⟨hn_eq, hR_card, hS₂_card, hrow_eq, hcol_eq, hW_er_eq, w_s, hw_s_mem, hw_s_eq,
    hrow_sub_ws, hcol_disj_ws⟩ := johnsonGraph_cover_tight hk3 hn hW hw₁ hWle
  obtain ⟨R, hR⟩ : ∃ x, johnsonNbrs W w₁ = x := ⟨_, rfl⟩
  rw [hR] at hR_card hrow_eq hcol_eq hW_er_eq
  have hw_s_card : (w₁.1 ∩ w_s.1).card = k - 2 := (Finset.mem_filter.mp hw_s_mem).2
  have hrow_bi : (R.biUnion (fun w ↦ w₁.1 \ w.1)).card = R.card := by
    rw [← hR]; change (johnsonRowCover W w₁).card = (johnsonNbrs W w₁).card; rwa [hR]
  have hcol_bi : (R.biUnion (fun w ↦ w.1 \ w₁.1)).card = R.card := by
    rw [← hR]; change (johnsonColCover W w₁).card = (johnsonNbrs W w₁).card; rwa [hR]
  have hR_row_disj : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → Disjoint (w₁.1 \ a.1) (w₁.1 \ b.1) :=
    pairwiseDisjoint_of_card_biUnion_eq (fun w hw ↦ by
      rw [← hR] at hw
      have h1 := Finset.card_sdiff_add_card_inter w₁.1 w.1
      have h2 : (w₁.1 ∩ w.1).card = k - 1 := (Finset.mem_filter.mp hw).2
      rw [w₁.2] at h1; omega) hrow_bi
  have hR_col_disj : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → Disjoint (a.1 \ w₁.1) (b.1 \ w₁.1) :=
    pairwiseDisjoint_of_card_biUnion_eq (fun w hw ↦ by
      rw [← hR] at hw
      have h1 := Finset.card_sdiff_add_card_inter w.1 w₁.1
      have h2 : (w₁.1 ∩ w.1).card = k - 1 := (Finset.mem_filter.mp hw).2
      rw [Finset.inter_comm, w.2] at h1; omega) hcol_bi
  obtain ⟨w₂, hw₂_R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  have hw₂_nbr : w₂ ∈ johnsonNbrs W w₁ := hR.symm ▸ hw₂_R
  have hw₂_mem : w₂ ∈ W := Finset.mem_of_mem_erase (Finset.mem_filter.mp hw₂_nbr).1
  have hw₂_card : (w₁.1 ∩ w₂.1).card = k - 1 := (Finset.mem_filter.mp hw₂_nbr).2
  obtain ⟨_, _, hrow₂_le, hcol₂_le, _, hineq₂⟩ := johnsonGraph_cover_ineq hk3 hW hw₂_mem
  obtain ⟨R₂, hR₂⟩ : ∃ x, johnsonNbrs W w₂ = x := ⟨_, rfl⟩
  obtain ⟨S₂', hS₂'⟩ : ∃ x, johnsonDistTwo W w₂ = x := ⟨_, rfl⟩
  obtain ⟨rowCover₂, hrow₂⟩ : ∃ x, johnsonRowCover W w₂ = x := ⟨_, rfl⟩
  obtain ⟨colCover₂, hcol₂⟩ : ∃ x, johnsonColCover W w₂ = x := ⟨_, rfl⟩
  rw [hR₂] at hrow₂_le hcol₂_le; rw [hS₂'] at hineq₂
  rw [hrow₂] at hrow₂_le hineq₂; rw [hcol₂] at hcol₂_le hineq₂
  have hR_inter_other : ∀ w ∈ R, w ≠ w₂ → (w₂.1 ∩ w.1).card = k - 2 := fun w hw hne ↦ by
    have hwn : w ∈ johnsonNbrs W w₁ := hR.symm ▸ hw
    exact johnson_inter_of_disj_sdiff hk3 w₁.2 hw₂_card (Finset.mem_filter.mp hwn).2
      (hR_row_disj w₂ hw₂_R w hw hne.symm) (hR_col_disj w₂ hw₂_R w hw hne.symm)
  have hw₂_row_sub : w₁.1 \ w₂.1 ⊆ johnsonRowCover W w₁ := by
    rw [johnsonRowCover]; exact Finset.subset_biUnion_of_mem (fun w ↦ w₁.1 \ w.1) hw₂_nbr
  have hw₂_col_sub : w₂.1 \ w₁.1 ⊆ johnsonColCover W w₁ := by
    rw [johnsonColCover]; exact Finset.subset_biUnion_of_mem (fun w ↦ w.1 \ w₁.1) hw₂_nbr
  have hw₂_ws_card : (w₂.1 ∩ w_s.1).card = k - 3 :=
    johnson_inter_ws hk3 w₁.2 hw₂_card hw_s_card
      (hw₂_row_sub.trans hrow_sub_ws) (hcol_disj_ws.mono_left hw₂_col_sub)
  have hR₂_sub : R₂ ⊆ {w₁} := by
    intro w hw; rw [← hR₂] at hw
    have hw_er := (Finset.mem_filter.mp hw).1
    have hw_card : (w₂.1 ∩ w.1).card = k - 1 := (Finset.mem_filter.mp hw).2
    by_cases hw₁' : w = w₁
    · exact Finset.mem_singleton.mpr hw₁'
    · have hw_er₁ : w ∈ W.erase w₁ := Finset.mem_erase.mpr ⟨hw₁', Finset.mem_of_mem_erase hw_er⟩
      rw [hW_er_eq, hw_s_eq] at hw_er₁
      rcases Finset.mem_union.mp hw_er₁ with hwR | hwws
      · have h := hR_inter_other w hwR (Finset.ne_of_mem_erase hw_er); omega
      · rw [Finset.mem_singleton.mp hwws, hw₂_ws_card] at hw_card; omega
  have hS₂'_sub : S₂' ⊆ R.erase w₂ := by
    intro w hw; rw [← hS₂'] at hw
    have hw_er := (Finset.mem_filter.mp hw).1
    have hw_card : (w₂.1 ∩ w.1).card = k - 2 := (Finset.mem_filter.mp hw).2
    by_cases hw₁' : w = w₁
    · subst hw₁'; rw [Finset.inter_comm] at hw₂_card; omega
    · have hw_er₁ : w ∈ W.erase w₁ := Finset.mem_erase.mpr ⟨hw₁', Finset.mem_of_mem_erase hw_er⟩
      rw [hW_er_eq, hw_s_eq] at hw_er₁
      rcases Finset.mem_union.mp hw_er₁ with hwR | hwws
      · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hw_er, hwR⟩
      · rw [Finset.mem_singleton.mp hwws, hw₂_ws_card] at hw_card; omega
  have hR₂_le : R₂.card ≤ 1 := (Finset.card_le_card hR₂_sub).trans (by simp)
  have hS₂'_le : S₂'.card ≤ k - 3 := by
    have hle := Finset.card_le_card hS₂'_sub
    rwa [Finset.card_erase_of_mem hw₂_R, hR_card] at hle
  have hcontra : (k - 1) * (k - 1) ≤ 4 * (k - 3) := by
    calc (k - 1) * (k - 1)
        ≤ (k - rowCover₂.card) * (n - k - colCover₂.card) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ 4 * S₂'.card := hineq₂
      _ ≤ 4 * (k - 3) := Nat.mul_le_mul_left 4 hS₂'_le
  have hmul : ((k - 3) + 2) * ((k - 3) + 2) = (k - 3) * (k - 3) + 4 * (k - 3) + 4 := by ring
  have h1 : k - 1 = (k - 3) + 2 := by omega
  rw [h1, hmul] at hcontra
  have hvpos : 0 ≤ (k - 3) * (k - 3) := Nat.zero_le _
  omega

private lemma le_johnsonGraph_zeroBlockingNumber_of_two_le {n k : ℕ} (hk : 2 ≤ k)
    (hn : 2 * k ≤ n) (hne : (n, k) ≠ (4, 2)) :
    k + 1 ≤ (johnsonGraph (Fin n) k).zeroBlockingNumber := by
  classical
  have hnon : Nonempty {s : Finset (Fin n) // s.card = k} := by
    obtain ⟨s, -, hs⟩ :=
      (Finset.univ : Finset (Fin n)).exists_subset_card_eq (by simpa using (by omega : k ≤ n))
    exact ⟨⟨s, hs⟩⟩
  by_contra hlt; push Not at hlt
  have h3_le : 3 ≤ (johnsonGraph (Fin n) k).zeroBlockingNumber := by
    rw [← generalizedJohnsonGraph_eq_johnsonGraph (Fin n) (by omega)]
    refine three_le_zeroBlockingNumber_generalizedJohnsonGraph hk (by omega) (by omega) ?_ ?_ ?_
    · intro h; have h2 := congrArg Prod.snd h; dsimp at h2; omega
    · rintro ⟨hn2k, hn4a, _⟩; exact hne (Prod.ext (by omega) (by omega : k = 2))
    · rintro ⟨hnk1, _⟩; omega
  obtain ⟨Wset, hWset⟩ := (johnsonGraph (Fin n) k).exists_isMinimumZeroBlockingSet
  have hW : (johnsonGraph (Fin n) k).IsMinimumZeroBlockingSet (Wset.toFinset : Set _) :=
    (Set.coe_toFinset Wset).symm ▸ hWset
  have hWcard : Wset.toFinset.card = (johnsonGraph (Fin n) k).zeroBlockingNumber := by
    have hc := (isMinimumZeroBlockingSet_iff_ncard_eq.mp hW).2
    rwa [Set.ncard_coe_finset] at hc
  exact johnsonGraph_no_small_blocking_set (by omega) hn hW (by omega) (by omega)

/-- For `k ≥ 1`, `n ≥ 2 * k`, and `(n, k) ≠ (4, 2)`, `B(J(n, k)) = k + 1`. -/
theorem zeroBlockingNumber_johnsonGraph_eq_add_one {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * k ≤ n)
    (hne : (n, k) ≠ (4, 2)) :
    (johnsonGraph (Fin n) k).zeroBlockingNumber = k + 1 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [← generalizedJohnsonGraph_add_one_left]
    exact zeroBlockingNumber_generalizedJohnsonGraph_one_or_pred (a := 0) (k := 1) (n := n)
      (by omega) (by omega) (Or.inl ⟨by omega, rfl⟩)
  · refine le_antisymm ?_ (le_johnsonGraph_zeroBlockingNumber_of_two_le hk2 hn hne)
    rw [← generalizedJohnsonGraph_eq_johnsonGraph (Fin n) hk]
    have hup := zeroBlockingNumber_generalizedJohnsonGraph_le_max_add_two (n := n) (k := k)
      (a := k - 1) (by omega) (by omega) (by omega)
    omega

/-- **Afzali–Ghodrati–Maimani theorem** (`Theorem \label{2024agm}`): exact zero blocking numbers
of Kneser graphs `K(n, k)` (`k ≥ 2`, `n ≥ 2 * k + 1`) and Johnson graphs `J(n, k)` (`k ≥ 1`,
`n ≥ 2 * k`), with the unique exception `B(J(4, 2)) = 2`. -/
theorem zeroBlockingNumber_kneserGraph_and_johnsonGraph_agm2024 :
    (∀ {n k : ℕ}, 2 ≤ k → 2 * k + 1 ≤ n →
      (kneserGraph (Fin n) k).zeroBlockingNumber = k + 2) ∧
    (∀ {n k : ℕ}, 1 ≤ k → 2 * k ≤ n → (n, k) ≠ (4, 2) →
      (johnsonGraph (Fin n) k).zeroBlockingNumber = k + 1) ∧
    (johnsonGraph (Fin 4) 2).zeroBlockingNumber = 2 :=
  ⟨fun hk hn ↦ zeroBlockingNumber_kneserGraph_eq_add_two hk hn,
   fun hk hn hne ↦ zeroBlockingNumber_johnsonGraph_eq_add_one hk hn hne,
   zeroBlockingNumber_johnsonGraph_fin_four_two⟩

end JohnsonBounds

/-! ### 3. Boundary Remarks and Complement Duality (`Proposition \label{change k a}`) -/

section ComplementAndBoundary

/-- When `1 ≤ n`, `B(J(n, 1)) = min n 2`. -/
theorem zeroBlockingNumber_johnsonGraph_one {n : ℕ} (hn : 1 ≤ n) :
    (johnsonGraph (Fin n) 1).zeroBlockingNumber = min n 2 := by
  rw [johnsonGraph_one_eq_kneserGraph_one]
  exact zeroBlockingNumber_kneserGraph_one hn

/-- For all `k : ℕ`, `B(J(k, k)) = 1`. -/
theorem zeroBlockingNumber_johnsonGraph_self (k : ℕ) :
    (johnsonGraph (Fin k) k).zeroBlockingNumber = 1 := by
  let _ : Unique {s : Finset (Fin k) // s.card = k} :=
    ⟨⟨Finset.univ, by simp⟩, fun s ↦ Subtype.ext (Finset.eq_univ_of_card s.1 (by simpa using s.2))⟩
  have h1 := (johnsonGraph (Fin k) k).one_le_zeroBlockingNumber
  have h2 := (johnsonGraph (Fin k) k).zeroBlockingNumber_le_card
  rw [Fintype.card_unique] at h2
  omega

/-- When `k + 1 ≤ n < 2 * k`, `B(J(n, k)) = n - k + 1`. -/
theorem zeroBlockingNumber_johnsonGraph_of_lt_two_mul {n k : ℕ} (hk : k + 1 ≤ n)
    (hn : n < 2 * k) :
    (johnsonGraph (Fin n) k).zeroBlockingNumber = n - k + 1 := by
  rw [← generalizedJohnsonGraph_eq_johnsonGraph (Fin n) (by omega),
    zeroBlockingNumber_generalizedJohnsonGraph_compl (by omega) (by omega)]
  have ha : n + (k - 1) - 2 * k = n - k - 1 := by omega
  rw [ha, generalizedJohnsonGraph_eq_johnsonGraph (Fin n) (by omega)]
  exact zeroBlockingNumber_johnsonGraph_eq_add_one (by omega) (by omega) fun h ↦ by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp at h1 h2
    omega

/-- **Complement duality (`Proposition \label{change k a}`)**:
1. If `k ≤ n` and `2 * k ≤ n + a`, then `B(J(n, k, a)) = B(J(n, n - k, n + a - 2 * k))`.
2. Consequently, if `k + 1 ≤ n < 2 * k`, then `B(J(n, k)) = n - k + 1`. -/
theorem zeroBlockingNumber_generalizedJohnsonGraph_compl_and_johnsonGraph :
    (∀ {n k a : ℕ}, k ≤ n → 2 * k ≤ n + a →
      (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber =
        (generalizedJohnsonGraph (Fin n) (n - k) (n + a - 2 * k)).zeroBlockingNumber) ∧
    (∀ {n k : ℕ}, k + 1 ≤ n → n < 2 * k →
      (johnsonGraph (Fin n) k).zeroBlockingNumber = n - k + 1) :=
  ⟨fun hk ha ↦ zeroBlockingNumber_generalizedJohnsonGraph_compl hk ha,
   fun hk hn ↦ zeroBlockingNumber_johnsonGraph_of_lt_two_mul hk hn⟩

end ComplementAndBoundary

end Papers.arxiv_2508_02125
