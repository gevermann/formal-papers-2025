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

public import Papers.arxiv_2508_02125.KneserJohnsonBounds

import Mathlib.Data.Rat.Cast.Order

/-!
# Exact Zero Blocking Numbers and Monotonicity for Generalized Kneser Graphs

This module completes the Section 2 and Section 3 results for `arXiv:2508.02125v1`:

1. **Full ceiling lower bound (`Lemma \label{Lemma 2}`)**: combines the `2 * k = n + a` boundary
   (via `K(2k - a, k, a) = J(2k - a, k, a) ≃g K(2k - a, k - a)`) with the `2 * k < n + a`
   descent to prove `⌈(k - a) / (a + 1)⌉ + 2 ≤ B(K(n, k, a))` for `a + 2 ≤ k`,
   `2 * k ≤ n + a`, and `(n, a) ≠ (2 * k, 0)`.
2. **Exact value (`Theorem \label{exact value}`)**: `B(K(n, k, a)) = ⌈(k - a) / (a + 1)⌉ + 2`
   for `a + 2 ≤ k` and `k * (⌈(k - a) / (a + 1)⌉ + 2) ≤ n`.
3. **Full weak upper bound (`Theorem \label{weak bound}`)**: `B(K(n, k, a)) ≤ k - a + 2` for all
   `a < k ≤ n`.
4. **Monotonicity in `n` (Section 2, Theorem at L331)**: `B(K(n + 1, k, a)) ≤ B(K(n, k, a))`
   whenever `a < k` and `3 * k - 2 * a + 1 ≤ n`.
5. **Complement upper bound for generalized Johnson graphs (Section 3, L469–470)**:
   `B(J(n, k, a)) ≤ max (k - a) (n + a - 2 * k) + 2` for `a < k ≤ n` and `2 * k ≤ n + a`.

All results are proved under standard Lean axioms.

## Main declarations (in `Papers.arxiv_2508_02125`)

- `ceil_sub_div_add_one_add_two_le_zeroBlockingNumber_generalizedKneserGraph`
- `zeroBlockingNumber_generalizedKneserGraph_eq_ceil_add_two`
- `zeroBlockingNumber_generalizedKneserGraph_le_sub_add_two`
- `zeroBlockingNumber_generalizedKneserGraph_succ_le`
- `zeroBlockingNumber_generalizedJohnsonGraph_le_compl_max_add_two`

## Source correspondence

Corresponds to `arXiv:2508.02125`
(`2025-07-18-zero_blocking-K_n,k,a_-J_n,k,a_-whlin.tex`):
- Lemma `\label{Lemma 2}` (L220–230, full L220–286):
  `ceil_sub_div_add_one_add_two_le_zeroBlockingNumber_generalizedKneserGraph`.
- Theorem `\label{exact value}` (L289–296):
  `zeroBlockingNumber_generalizedKneserGraph_eq_ceil_add_two`.
- Theorem `\label{weak bound}` (L305–326):
  `zeroBlockingNumber_generalizedKneserGraph_le_sub_add_two`.
- Theorem (L331–346): `zeroBlockingNumber_generalizedKneserGraph_succ_le`.
- Section 3 upper bound via complement duality (L469–470):
  `zeroBlockingNumber_generalizedJohnsonGraph_le_compl_max_add_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02125

open SimpleGraph Finset Function

/-! ### 1. Full Ceiling Lower Bound and Exact Value for `K(n, k, a)` -/

section GeneralizedKneserExactValues

private lemma ceil_sub_div_add_one_le_sub (k a : ℕ) :
    Nat.ceil (((k - a : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ)) ≤ k - a := by
  refine Nat.ceil_le.mpr ?_
  have h1 : (1 : ℚ) ≤ ((a + 1 : ℕ) : ℚ) := by norm_cast; omega
  exact div_le_self (Nat.cast_nonneg (k - a)) h1

/-- **Full ceiling lower bound (`Lemma \label{Lemma 2}`)**: if `a + 2 ≤ k`, `2 * k ≤ n + a`, and
`(n, a) ≠ (2 * k, 0)`, then `⌈(k - a) / (a + 1)⌉ + 2 ≤ B(K(n, k, a))`. -/
theorem ceil_sub_div_add_one_add_two_le_zeroBlockingNumber_generalizedKneserGraph
    {n k a : ℕ} (hk : a + 2 ≤ k) (hna : 2 * k ≤ n + a) (hne : (n, a) ≠ (2 * k, 0)) :
    Nat.ceil (((k - a : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ)) + 2 ≤
      (generalizedKneserGraph (Fin n) k a).zeroBlockingNumber := by
  rcases eq_or_lt_of_le hna with heq | hlt
  · have ha_pos : 1 ≤ a := by
      by_contra ha0
      exact hne (Prod.ext (by omega) (by omega))
    have hkn : k ≤ n := by omega
    have hcard : Fintype.card (Fin n) + a = 2 * k := by simpa [Fintype.card_fin] using heq.symm
    rw [generalizedKneserGraph_eq_generalizedJohnsonGraph_of_card_eq hcard,
      zeroBlockingNumber_generalizedJohnsonGraph_compl hkn hna]
    have hnk : n - k = k - a := by omega
    have hna2k : n + a - 2 * k = 0 := by omega
    rw [hnk, hna2k, generalizedJohnsonGraph_zero_right,
      zeroBlockingNumber_kneserGraph_eq_add_two (by omega : 2 ≤ k - a)
        (by omega : 2 * (k - a) + 1 ≤ n)]
    have hceil := ceil_sub_div_add_one_le_sub k a
    omega
  · exact ceil_sub_div_add_one_add_two_le_zeroBlockingNumber_generalizedKneserGraph_of_lt hk hlt

/-- **Exact value for large `n` (`Theorem \label{exact value}`)**: if `a + 2 ≤ k` and
`k * (⌈(k - a) / (a + 1)⌉ + 2) ≤ n`, then `B(K(n, k, a)) = ⌈(k - a) / (a + 1)⌉ + 2`. -/
theorem zeroBlockingNumber_generalizedKneserGraph_eq_ceil_add_two {n k a : ℕ}
    (hk : a + 2 ≤ k)
    (hn : k * (Nat.ceil (((k - a : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ)) + 2) ≤ n) :
    (generalizedKneserGraph (Fin n) k a).zeroBlockingNumber =
      Nat.ceil (((k - a : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ)) + 2 := by
  let c : ℕ := Nat.ceil (((k - a : ℕ) : ℚ) / ((a + 1 : ℕ) : ℚ))
  let m : ℕ := c + 2
  have hc_pos : 1 ≤ c := by
    refine Nat.ceil_pos.mpr ?_
    have hnum : (0 : ℚ) < ((k - a : ℕ) : ℚ) := by norm_cast; omega
    have hden : (0 : ℚ) < ((a + 1 : ℕ) : ℚ) := by norm_cast; omega
    exact div_pos hnum hden
  have h3k_le : 3 * k ≤ n := by
    have h3m : 3 ≤ m := by omega
    calc 3 * k ≤ m * k := Nat.mul_le_mul_right k h3m
      _ = k * m := Nat.mul_comm m k
      _ ≤ n := hn
  refine le_antisymm ?_ ?_
  · refine zeroBlockingNumber_generalizedKneserGraph_le_of_mul_le (by omega : 1 ≤ m) ?_ ?_
    · rw [Nat.mul_comm]; exact hn
    · simpa [m, c] using add_one_le_mul_ceil_sub_div_add_one (by omega : a ≤ k)
  · refine ceil_sub_div_add_one_add_two_le_zeroBlockingNumber_generalizedKneserGraph hk
      (by omega) fun h ↦ ?_
    have h1 := congrArg Prod.fst h
    dsimp at h1
    omega

end GeneralizedKneserExactValues

/-! ### 2. Full Weak Upper Bound and Monotonicity in `n` for `K(n, k, a)` -/

section WeakBoundAndMonotonicity

/-- **Full weak upper bound (`Theorem \label{weak bound}`)**: for `a < k ≤ n`,
`B(K(n, k, a)) ≤ k - a + 2`. -/
theorem zeroBlockingNumber_generalizedKneserGraph_le_sub_add_two {n k a : ℕ}
    (hak : a < k) (hkn : k ≤ n) :
    (generalizedKneserGraph (Fin n) k a).zeroBlockingNumber ≤ k - a + 2 := by
  by_cases ha : 1 ≤ a
  · exact zeroBlockingNumber_generalizedKneserGraph_le_sub_add_two_of_one_le_or_eq hak hkn
      (Or.inl ha)
  · have ha0 : a = 0 := by omega
    subst ha0
    rw [generalizedKneserGraph_zero_right]
    rcases eq_or_lt_of_le (by omega : 1 ≤ k) with rfl | hk2
    · rw [zeroBlockingNumber_kneserGraph_one (by omega : 1 ≤ n)]
      omega
    · rcases lt_trichotomy n (2 * k) with hlt | rfl | hgt
      · rw [zeroBlockingNumber_kneserGraph_of_le_two_mul_sub_one hkn hlt]
        omega
      · rw [zeroBlockingNumber_kneserGraph_two_mul (by omega)]
        omega
      · rw [zeroBlockingNumber_kneserGraph_eq_add_two hk2 hgt]
        omega

/-- **Monotonicity in `n`**: for `a < k` and `n ≥ 3 * k - 2 * a + 1`,
`B(K(n + 1, k, a)) ≤ B(K(n, k, a))`. -/
theorem zeroBlockingNumber_generalizedKneserGraph_succ_le {n k a : ℕ}
    (hak : a < k) (hn : 3 * k - 2 * a + 1 ≤ n) :
    (generalizedKneserGraph (Fin (n + 1)) k a).zeroBlockingNumber ≤
      (generalizedKneserGraph (Fin n) k a).zeroBlockingNumber := by
  classical
  have hkn : k ≤ n := by omega
  have hnon : Nonempty {s : Finset (Fin n) // s.card = k} := by
    obtain ⟨s, -, hs⟩ := (Finset.univ : Finset (Fin n)).exists_subset_card_eq (by simpa using hkn)
    exact ⟨⟨s, hs⟩⟩
  obtain ⟨Wset, hW_min⟩ := (generalizedKneserGraph (Fin n) k a).exists_isMinimumZeroBlockingSet
  let W : Finset {s : Finset (Fin n) // s.card = k} := (Set.toFinite Wset).toFinset
  have hW_coe : (W : Set {s : Finset (Fin n) // s.card = k}) = Wset :=
    (Set.toFinite Wset).coe_toFinset
  have hW : (generalizedKneserGraph (Fin n) k a).IsMinimumZeroBlockingSet (W : Set _) := by
    rwa [hW_coe]
  have hW_card : W.card = (generalizedKneserGraph (Fin n) k a).zeroBlockingNumber := by
    rw [← Set.ncard_coe_finset W, hW_coe, (isMinimumZeroBlockingSet_iff_ncard_eq.mp hW_min).2]
  have hW_le : W.card ≤ k - a + 2 :=
    hW_card ▸ zeroBlockingNumber_generalizedKneserGraph_le_sub_add_two hak hkn
  let φ := generalizedKneserGraphMap (Fin.castSuccEmb (n := n)) k a
  let W' : Finset {s : Finset (Fin (n + 1)) // s.card = k} := W.image φ
  have hW_ne : W.Nonempty := by
    rw [← Finset.coe_nonempty]
    exact ((isMinimumZeroBlockingSet_iff _ _).mp hW).1.nonempty
  have hW'_ne : W'.Nonempty := Finset.image_nonempty.mpr hW_ne
  have hW'_card : W'.card ≤ W.card := Finset.card_image_le
  have hW'_zbs : (generalizedKneserGraph (Fin (n + 1)) k a).IsZeroBlockingSet (W' : Set _) := by
    refine isZeroBlockingSet_finset_of_forall_exists_adj hW'_ne fun S hSW' w' hw' hadj ↦ ?_
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp hw'
    by_cases hlast : Fin.last n ∈ S.1
    · by_contra hno
      push Not at hno
      let Srem : Finset (Fin (n + 1)) := S.1.erase (Fin.last n)
      have hSrem_sub : ∀ z ∈ Srem, z ≠ Fin.last n := fun z hz ↦ (Finset.mem_erase.mp hz).1
      let S₀rem : Finset (Fin n) :=
        Srem.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
      have hS₀rem_map : S₀rem.map Fin.castSuccEmb = Srem := by
        ext z
        simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply, S₀rem]
        refine ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun hz ↦ ?_⟩
        obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq.mpr (hSrem_sub z hz)
        exact ⟨u, hz, rfl⟩
      have hS₀rem_card : S₀rem.card = k - 1 := by
        have h1 : S₀rem.card = Srem.card := by rw [← hS₀rem_map, Finset.card_map]
        rw [h1, Finset.card_erase_of_mem hlast, S.2]
      have hinter_eq (w : {s : Finset (Fin n) // s.card = k}) :
          (S₀rem ∩ w.1).card = (S.1 ∩ (φ w).1).card := by
        have hmap : (S₀rem ∩ w.1).map Fin.castSuccEmb = S.1 ∩ (φ w).1 := by
          ext z
          simp only [Finset.mem_map, Finset.mem_inter, Fin.castSuccEmb_apply,
            generalizedKneserGraphMap_apply_val, φ]
          constructor
          · rintro ⟨u, ⟨huS, huw⟩, rfl⟩
            exact ⟨Finset.erase_subset _ _ (Finset.mem_preimage.mp huS), u, huw, rfl⟩
          · rintro ⟨hzS, u, huw, rfl⟩
            exact ⟨u, ⟨Finset.mem_preimage.mpr (Finset.mem_erase.mpr
              ⟨Fin.castSucc_ne_last u, hzS⟩), huw⟩, rfl⟩
        rw [← hmap, Finset.card_map]
      have hS₀w₁ : (S₀rem ∩ w₁.1).card ≤ a := by
        rw [hinter_eq w₁]
        exact (generalizedKneserGraph_adj_iff_of_lt hak S (φ w₁)).mp hadj
      have hS₀_other : ∀ w ∈ W.erase w₁, a + 1 ≤ (S₀rem ∩ w.1).card := fun w hw ↦ by
        have hwW : w ∈ W := Finset.erase_subset _ _ hw
        have hne : φ w ≠ φ w₁ := fun heq ↦ (Finset.mem_erase.mp hw).1 (φ.injective heq)
        have hnadj := hno (φ w) (Finset.mem_image_of_mem φ hwW) hne
        rw [generalizedKneserGraph_adj_iff_of_lt hak, ← hinter_eq w] at hnadj
        omega
      let Pool : Finset (Fin n) :=
        if (S₀rem ∩ w₁.1).card = a then Finset.univ \ (S₀rem ∪ w₁.1)
        else Finset.univ \ S₀rem
      have hPool_sub : Pool ⊆ Finset.univ \ S₀rem := by
        dsimp only [Pool]
        split_ifs
        · exact Finset.sdiff_subset_sdiff Subset.rfl Finset.subset_union_left
        · exact Subset.rfl
      have hPool_card : W.card ≤ Pool.card := by
        dsimp only [Pool]
        split_ifs with heq
        · have hu : (S₀rem ∪ w₁.1).card = 2 * k - 1 - a := by
            have h1 := Finset.card_union_add_card_inter S₀rem w₁.1
            rw [hS₀rem_card, w₁.2, heq] at h1
            omega
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hu]
          omega
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hS₀rem_card]
          omega
      let f : Fin n → {s : Finset (Fin n) // s.card = k} := fun x ↦
        if hx : x ∉ S₀rem then ⟨insert x S₀rem, by
          rw [Finset.card_insert_of_notMem hx, hS₀rem_card]; omega⟩
        else w₁
      have hf_spec (x : Fin n) (hx : x ∈ Pool) :
          (f x).1 = insert x S₀rem ∧ x ∉ S₀rem := by
        have hxS : x ∉ S₀rem := (Finset.mem_sdiff.mp (hPool_sub hx)).2
        exact ⟨by simp [f, hxS], hxS⟩
      have hf_inj : Set.InjOn f Pool := fun x₁ hx₁ x₂ hx₂ heq ↦ by
        obtain ⟨h1, hx₁S⟩ := hf_spec x₁ hx₁
        obtain ⟨h2, _⟩ := hf_spec x₂ hx₂
        have hmem : x₁ ∈ (f x₂).1 := by rw [← heq, h1]; exact Finset.mem_insert_self _ _
        rw [h2, Finset.mem_insert] at hmem
        exact hmem.elim id fun h ↦ absurd h hx₁S
      have hf_le_a : ∀ x ∈ Pool, ((f x).1 ∩ w₁.1).card ≤ a := fun x hx ↦ by
        obtain ⟨hfx, _⟩ := hf_spec x hx
        rw [hfx]
        dsimp only [Pool] at hx
        split_ifs at hx with heq_a
        · have hxw₁ : x ∉ w₁.1 := fun h ↦
            (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ h)
          have hinter : insert x S₀rem ∩ w₁.1 = S₀rem ∩ w₁.1 := by
            ext z; simp only [Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨hz, hzw₁⟩ ↦ ⟨hz.elim (fun h ↦ absurd (h ▸ hzw₁) hxw₁) id, hzw₁⟩,
              fun ⟨hzS, hzw₁⟩ ↦ ⟨Or.inr hzS, hzw₁⟩⟩
          rw [hinter]; exact heq_a.le
        · have hsub : insert x S₀rem ∩ w₁.1 ⊆ insert x (S₀rem ∩ w₁.1) := by
            intro z hz; simp only [Finset.mem_inter, Finset.mem_insert] at hz ⊢
            exact hz.1.elim Or.inl fun h ↦ Or.inr ⟨h, hz.2⟩
          have hle1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          omega
      have hf_ne_w₁ : ∀ x ∈ Pool, f x ≠ w₁ := fun x hx heq ↦ by
        have hle_a := hf_le_a x hx
        have hc : ((f x).1 ∩ w₁.1).card = k := by rw [heq, Finset.inter_self, w₁.2]
        omega
      let Img : Finset {s : Finset (Fin n) // s.card = k} := Pool.image f
      have hImg_card : W.card ≤ Img.card := by
        rw [Finset.card_image_of_injOn hf_inj]
        exact hPool_card
      have hex_notW : ∃ x ∈ Pool, f x ∉ W := by
        by_contra hnone
        push Not at hnone
        have hsub : Img ⊆ W.erase w₁ := by
          intro u hu
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          exact Finset.mem_erase.mpr ⟨hf_ne_w₁ x hx, hnone x hx⟩
        have hle : Img.card ≤ W.card - 1 := by
          simpa [Finset.card_erase_of_mem hw₁] using Finset.card_le_card hsub
        have hW_pos : 0 < W.card := Finset.card_pos.mpr hW_ne
        omega
      obtain ⟨x, hxPool, hfx_notW⟩ := hex_notW
      obtain ⟨hfx_val, _⟩ := hf_spec x hxPool
      have hadj_fx : (generalizedKneserGraph (Fin n) k a).Adj (f x) w₁ :=
        (generalizedKneserGraph_adj_iff_of_lt hak (f x) w₁).mpr (hf_le_a x hxPool)
      obtain ⟨w₂, hw₂_W, hw₂_ne, hw₂_adj⟩ := hW.forall_exists_adj hfx_notW hw₁ hadj_fx
      rw [generalizedKneserGraph_adj_iff_of_lt hak] at hw₂_adj
      have hsub : S₀rem ∩ w₂.1 ⊆ (f x).1 ∩ w₂.1 :=
        Finset.inter_subset_inter_right (hfx_val ▸ Finset.subset_insert x S₀rem)
      have hle_a : a + 1 ≤ ((f x).1 ∩ w₂.1).card :=
        (hS₀_other w₂ (Finset.mem_erase.mpr ⟨hw₂_ne, hw₂_W⟩)).trans (Finset.card_le_card hsub)
      omega
    · have hS_sub : ∀ z ∈ S.1, z ≠ Fin.last n := fun z hz heq ↦ hlast (heq ▸ hz)
      let S₀_set : Finset (Fin n) :=
        S.1.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
      have hS₀_map : S₀_set.map Fin.castSuccEmb = S.1 := by
        ext z
        simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply, S₀_set]
        refine ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu, fun hz ↦ ?_⟩
        obtain ⟨u, rfl⟩ := Fin.exists_castSucc_eq.mpr (hS_sub z hz)
        exact ⟨u, hz, rfl⟩
      let S₀ : {s : Finset (Fin n) // s.card = k} :=
        ⟨S₀_set, (Finset.card_map Fin.castSuccEmb).symm.trans (hS₀_map.symm ▸ S.2)⟩
      have hS_eq : φ S₀ = S := Subtype.ext (by
        change (φ S₀).1 = S.1
        simp only [φ, generalizedKneserGraphMap_apply_val]
        exact hS₀_map)
      have hS₀_notW : S₀ ∉ W := fun h ↦ hSW' (hS_eq ▸ Finset.mem_image_of_mem φ h)
      have hadj₀ : (generalizedKneserGraph (Fin n) k a).Adj S₀ w₁ := by
        rw [← φ.map_rel_iff, hS_eq]
        exact hadj
      obtain ⟨w₂, hw₂_W, hw₂_ne, hw₂_adj⟩ := hW.forall_exists_adj hS₀_notW hw₁ hadj₀
      refine ⟨φ w₂, Finset.mem_image_of_mem φ hw₂_W, fun h ↦ hw₂_ne (φ.injective h), ?_⟩
      rw [← hS_eq, φ.map_rel_iff]
      exact hw₂_adj
  exact ((generalizedKneserGraph (Fin (n + 1)) k a).zeroBlockingNumber_le_finset_card
    hW'_zbs).trans (hW'_card.trans hW_card.le)

end WeakBoundAndMonotonicity

/-! ### 3. Complement Upper Bound for Generalized Johnson Graphs -/

section GeneralizedJohnsonComplementBound

/-- **Complement upper bound for generalized Johnson graphs**: if `a < k ≤ n` and `2 * k ≤ n + a`,
then `B(J(n, k, a)) ≤ max (k - a) (n + a - 2 * k) + 2`. -/
theorem zeroBlockingNumber_generalizedJohnsonGraph_le_compl_max_add_two {n k a : ℕ}
    (hak : a < k) (hkn : k ≤ n) (hna : 2 * k ≤ n + a) :
    (generalizedJohnsonGraph (Fin n) k a).zeroBlockingNumber ≤
      max (k - a) (n + a - 2 * k) + 2 := by
  rw [zeroBlockingNumber_generalizedJohnsonGraph_compl hkn hna]
  rcases eq_or_lt_of_le hna with heq | hlt
  · have hna2k : n + a - 2 * k = 0 := by omega
    rw [hna2k, generalizedJohnsonGraph_zero_right]
    rcases eq_or_lt_of_le (by omega : 1 ≤ n - k) with hnk1 | hnk2
    · rw [← hnk1, zeroBlockingNumber_kneserGraph_one (by omega : 1 ≤ n)]
      omega
    · by_cases ha0 : a = 0
      · have hn2k : n = 2 * k := by omega
        subst hn2k
        rw [show 2 * k - k = k by omega, zeroBlockingNumber_kneserGraph_two_mul (by omega)]
        omega
      · rw [zeroBlockingNumber_kneserGraph_eq_add_two hnk2 (by omega : 2 * (n - k) + 1 ≤ n)]
        omega
  · have hle := zeroBlockingNumber_generalizedJohnsonGraph_le_max_add_two (n := n)
      (k := n - k) (a := n + a - 2 * k) (by omega) (by omega) (by omega)
    have hdiff : n - k - (n + a - 2 * k) = k - a := by omega
    rw [hdiff, max_comm] at hle
    exact hle

end GeneralizedJohnsonComplementBound

end Papers.arxiv_2508_02125
