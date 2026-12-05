module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09661.KasteleynCrossings

/-!
# Master Lattice Matching Sign Formula

Per-column `ZMod 2` crossing-sign identity (Lemma L4) and the unconditional master lattice matching
sign formula `lattice_termSign_eq` for Sections 3.2 and 3.4 of "Ising 100: review of solutions"
(`arXiv:2504.09661v1`), built on `Papers.«arxiv-2504.09661».KasteleynCrossings`.

## Main declarations
- `lattice_termSign_eq`: exact Pfaffian term sign `(-1)^(h + v + h * v) * s₁^h * s₂^v` for every
  lattice perfect matching on `G(2m, N)` under arbitrary boundary wrap parameters `(hw, vw)`.
- `horizWrapCount_eq_zero_of_false`, `vertWrapCount_eq_zero_of_false`: vanishing of wrap counts
  under open horizontal or vertical boundary conditions.
-/

public section

namespace Papers.arxiv_2504_09661

open scoped Matrix
open TauCeti Equiv

/-! ### 1. Lemma L4: Per-Column `ZMod 2` Crossing-Sign Identity -/

private lemma col_crossing_zmod2 {m N : ℕ} {hw vw : Bool}
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching hw vw M) (j : Fin N) :
    (((vcut vw M j).card.choose 2 : ℕ) : ZMod 2) +
      ((((vcut vw M (finPrev j) ×ˢ vcut vw M j).filter fun r ↦ r.2 < r.1).card : ℕ) : ZMod 2) +
      (∑ b ∈ vcut vw M j, ((b.val + 1 : ℕ) : ZMod 2)) =
      ((vcut vw M j).card : ZMod 2) * (if hwAt hw M j = true then 1 else 0) := by
  let A := vcut vw M (finPrev j)
  let B := vcut vw M j
  have hdisj : Disjoint A B := vcut_disjoint M j
  have hT_eq : A ∪ B = Finset.univ.filter fun i : Fin (2 * m) ↦
      ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).2 ≠ j := vcut_union_eq hM j
  have hAB_z2 : (A.card : ZMod 2) = (B.card : ZMod 2) := by
    obtain ⟨r, hr⟩ := col_T_even M j
    rw [← hT_eq, Finset.card_union_of_disjoint hdisj] at hr
    have h0 : (A.card : ZMod 2) + (B.card : ZMod 2) = 0 := by
      rw [← Nat.cast_add, hr]; push_cast; exact zmod2_add_self (r : ZMod 2)
    linear_combination h0 - zmod2_add_self (B.card : ZMod 2)
  have hSb : ∀ b ∈ B,
      (((A ∪ B).filter (· < b)).card : ZMod 2) =
        (b.val : ZMod 2) + (if hwAt hw M j = true then 1 else 0) := fun b hb ↦ by
    have hbT : b ∈ A ∪ B := Finset.mem_union_right A hb
    have hb_out : ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (b, j)))).2 ≠ j := by
      rw [hT_eq] at hbT; exact (Finset.mem_filter.mp hbT).2
    let LtB : Finset (Fin (2 * m)) := Finset.univ.filter (· < b)
    let S := LtB.filter fun i ↦ i ∉ A ∪ B
    have hLtB_card : LtB.card = b.val := by
      refine (Finset.card_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin b.val))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun k _ ↦ ⟨⟨k.val, lt_trans k.isLt b.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
    have hsplit : ((A ∪ B).filter (· < b)).card + S.card = b.val := by
      rw [← hLtB_card, ← Finset.card_union_of_disjoint]
      · congr 1; ext i
        simp only [LtB, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).1
    have hS_par : (S.card : ZMod 2) = if hwAt hw M j = true then 1 else 0 := by
      have hmaps_in : ∀ i ∈ S,
          ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).2 = j := fun i hi ↦ by
        have hnot : i ∉ A ∪ B := (Finset.mem_filter.mp hi).2
        rw [hT_eq] at hnot
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hnot
      have hnonwrap_lt : ∀ i ∈ S,
          ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).1.val = i.val + 1 ∨
          i.val = ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).1.val + 1 →
          ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).1 ∈ S := fun i hi hadj ↦ by
        have hi_lt : i < b := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        have hcol := hmaps_in i hi
        have hfi : M.val (evenGridEquiv m N (i, j)) = evenGridEquiv m N
            (((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).1, j) := by
          apply (evenGridEquiv m N).symm.injective
          rw [Equiv.symm_apply_apply]; exact Prod.ext rfl hcol
        have hnot_b : ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).1 ≠ b :=
          fun heq ↦ by
            rw [heq] at hfi
            have hM : M.val (evenGridEquiv m N (b, j)) = evenGridEquiv m N (i, j) := by
              rw [← hfi, M.apply_apply]
            rw [hM] at hb_out; simp at hb_out
        have hlt' : ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).1 < b := by
          have : i.val < b.val := hi_lt
          have hne : ((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).1.val ≠ b.val :=
            fun h ↦ hnot_b (Fin.ext h)
          exact Fin.lt_def.mpr (by omega)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩, ?_⟩
        rw [hT_eq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        rw [← hfi, M.apply_apply]; simp
      by_cases hhw : hwAt hw M j = true
      · have hm3 : 3 ≤ 2 * m := by
          rw [hwAt_def] at hhw; split_ifs at hhw with h
          exact h
        have hhw' : hw = true ∧ M.val (evenGridEquiv m N (⟨0, by omega⟩, j)) =
            evenGridEquiv m N (⟨2 * m - 1, by omega⟩, j) := by
          rw [hwAt_def] at hhw
          simp only [hm3, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hhw
          exact hhw
        have h0_mem : (⟨0, by omega⟩ : Fin (2 * m)) ∈ S := by
          have hb0 : 0 < b.val := by
            by_contra h0; have hb' : b = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [hb', hhw'.2] at hb_out; simp at hb_out
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0⟩, ?_⟩
          rw [hT_eq]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          rw [hhw'.2]; simp
        let S' := S.erase ⟨0, by omega⟩
        have hS'_even : Even S'.card := by
          have hev := M.prop.even_card_of_mapsTo
            (S := S'.image (fun i ↦ evenGridEquiv m N (i, j))) fun u hu ↦ by
            obtain ⟨i, hiS', rfl⟩ := Finset.mem_image.mp hu
            have hi0 : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hiS').1
            have hiS : i ∈ S := (Finset.mem_erase.mp hiS').2
            have hcol := hmaps_in i hiS
            have hfi : M.val (evenGridEquiv m N (i, j)) = evenGridEquiv m N
                (((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).1, j) := by
              apply (evenGridEquiv m N).symm.injective
              rw [Equiv.symm_apply_apply]; exact Prod.ext rfl hcol
            rw [hfi]; refine Finset.mem_image.mpr ⟨_, Finset.mem_erase.mpr ⟨?_, ?_⟩, rfl⟩
            · intro h0
              have : M.val (evenGridEquiv m N (i, j)) = evenGridEquiv m N (⟨0, by omega⟩, j) := by
                rw [hfi, h0]
              have : evenGridEquiv m N (i, j) = evenGridEquiv m N (⟨2 * m - 1, by omega⟩, j) := by
                rw [← hhw'.2, ← this, M.apply_apply]
              have hi_last : i.val = 2 * m - 1 := congrArg (fun p : Fin (2 * m) × Fin N ↦ p.1.val)
                ((evenGridEquiv m N).injective this)
              have hi_lt : i.val < b.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hiS).1).2
              have := b.isLt; omega
            · rcases lattice_edge_cases hM (evenGridEquiv m N (i, j)) with
                ⟨_, h1 | h1 | ⟨_, _, ⟨h1, _⟩ | ⟨_, h0⟩⟩⟩ | ⟨_, h2⟩
              · exact hnonwrap_lt i hiS (Or.inl (by simpa using h1.symm))
              · exact hnonwrap_lt i hiS (Or.inr (by simpa using h1.symm))
              · exfalso; simp only [Equiv.symm_apply_apply] at h1
                have hi_lt : i.val < b.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hiS).1).2
                have := b.isLt; omega
              · exfalso; simp only [Equiv.symm_apply_apply] at h0; exact hi0 (Fin.ext h0)
              · exfalso; simp only [Equiv.symm_apply_apply] at h2
                rw [hcol] at h2; rcases h2 with h | h | ⟨_, hN3, ⟨h1, h0⟩ | ⟨h1, h0⟩⟩ <;> omega
          rwa [Finset.card_image_of_injective _ (fun _ _ h ↦
            congrArg Prod.fst ((evenGridEquiv m N).injective h))] at hev
        have hSc : S.card = S'.card + 1 := (Finset.card_erase_add_one h0_mem).symm
        obtain ⟨k, hk⟩ := hS'_even
        simp only [hhw, ↓reduceIte]; rw [hSc, hk]
        push_cast; linear_combination zmod2_add_self (k : ZMod 2)
      · have hS_even : Even S.card := by
          have hev := M.prop.even_card_of_mapsTo
            (S := S.image (fun i ↦ evenGridEquiv m N (i, j))) fun u hu ↦ by
            obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hu
            have hcol := hmaps_in i hiS
            have hfi : M.val (evenGridEquiv m N (i, j)) = evenGridEquiv m N
                (((evenGridEquiv m N).symm (M.val (evenGridEquiv m N (i, j)))).1, j) := by
              apply (evenGridEquiv m N).symm.injective
              rw [Equiv.symm_apply_apply]; exact Prod.ext rfl hcol
            rw [hfi]; refine Finset.mem_image.mpr ⟨_, ?_, rfl⟩
            rcases lattice_edge_cases hM (evenGridEquiv m N (i, j)) with
              ⟨_, h1 | h1 | ⟨hhw', hm3, ⟨hlast, h0⟩ | ⟨hlast, h0⟩⟩⟩ | ⟨_, h2⟩
            · exact hnonwrap_lt i hiS (Or.inl (by simpa using h1.symm))
            · exact hnonwrap_lt i hiS (Or.inr (by simpa using h1.symm))
            · exfalso; apply hhw
              simp only [hwAt_def, hm3, ↓reduceDIte, hhw', Bool.true_and, decide_eq_true_eq]
              simp only [Equiv.symm_apply_apply] at hlast h0
              have hi_last : i = ⟨2 * m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hM0 : M.val (evenGridEquiv m N (⟨2 * m - 1, by omega⟩, j)) =
                  evenGridEquiv m N (⟨0, by omega⟩, j) := by
                rw [← hi_last, hfi]; congr 1; exact Prod.ext (Fin.ext h0) rfl
              rw [← hM0, M.apply_apply]
            · exfalso; apply hhw
              simp only [hwAt_def, hm3, ↓reduceDIte, hhw', Bool.true_and, decide_eq_true_eq]
              simp only [Equiv.symm_apply_apply] at hlast h0
              have hi_0 : i = ⟨0, by omega⟩ := Fin.ext h0
              rw [← hi_0, hfi]; congr 1; exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
            · exfalso; simp only [Equiv.symm_apply_apply] at h2
              rw [hcol] at h2; rcases h2 with h | h | ⟨_, hN3, ⟨h1, h0⟩ | ⟨h1, h0⟩⟩ <;> omega
          rwa [Finset.card_image_of_injective _ (fun _ _ h ↦
            congrArg Prod.fst ((evenGridEquiv m N).injective h))] at hev
        obtain ⟨k, hk⟩ := hS_even
        simp only [hhw]; rw [hk]; push_cast
        exact zmod2_add_self (k : ZMod 2)
    have hcast : ((((A ∪ B).filter (· < b)).card : ZMod 2) + (S.card : ZMod 2)) =
        (b.val : ZMod 2) := by
      rw [← Nat.cast_add, hsplit]
    rw [hS_par] at hcast
    linear_combination hcast - zmod2_add_self (if hwAt hw M j = true then (1 : ZMod 2) else 0)
  have hsum_eq : ∑ b ∈ B, ((((A ∪ B).filter (· < b)).card : ℕ) : ZMod 2) =
      ∑ b ∈ B, ((b.val : ZMod 2) + (if hwAt hw M j = true then 1 else 0)) :=
    Finset.sum_congr rfl hSb
  have hLHS : ∑ b ∈ B, ((((A ∪ B).filter (· < b)).card : ℕ) : ZMod 2) =
      (((B.card.choose 2 : ℕ) : ZMod 2) +
        (((A ×ˢ B).filter fun r ↦ r.2 < r.1).card : ZMod 2) + (B.card : ZMod 2)) := by
    have hsplit : ∀ b ∈ B, ((A ∪ B).filter (· < b)).card =
        (A.filter (· < b)).card + (B.filter (· < b)).card := fun b _ ↦ by
      rw [Finset.filter_union, Finset.card_union_of_disjoint
        (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
    have hnat : ∑ b ∈ B, ((A ∪ B).filter (· < b)).card =
        ((A ×ˢ B).filter fun r ↦ r.1 < r.2).card + ((B ×ˢ B).filter fun r ↦ r.1 < r.2).card := by
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ by
            obtain ⟨hb, ha⟩ := Finset.mem_sigma.mp hp
            obtain ⟨haA, hlt⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haA, hb⟩, hlt⟩)
          (fun p₁ _ p₂ _ h ↦ Sigma.ext (congrArg Prod.snd h) (heq_of_eq (congrArg Prod.fst h)))
          (fun r hr ↦ by
            obtain ⟨hrp, hlt⟩ := Finset.mem_filter.mp hr
            obtain ⟨haA, hbB⟩ := Finset.mem_product.mp hrp
            exact ⟨⟨r.2, r.1⟩, Finset.mem_sigma.mpr ⟨hbB, Finset.mem_filter.mpr ⟨haA, hlt⟩⟩, rfl⟩)
      · rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
          (fun p hp ↦ by
            obtain ⟨hb, ha⟩ := Finset.mem_sigma.mp hp
            obtain ⟨haB, hlt⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haB, hb⟩, hlt⟩)
          (fun p₁ _ p₂ _ h ↦ Sigma.ext (congrArg Prod.snd h) (heq_of_eq (congrArg Prod.fst h)))
          (fun r hr ↦ by
            obtain ⟨hrp, hlt⟩ := Finset.mem_filter.mp hr
            obtain ⟨haB, hbB⟩ := Finset.mem_product.mp hrp
            exact ⟨⟨r.2, r.1⟩, Finset.mem_sigma.mpr ⟨hbB, Finset.mem_filter.mpr ⟨haB, hlt⟩⟩, rfl⟩)
    have hAB_part : ((A ×ˢ B).filter fun r ↦ r.1 < r.2).card +
        ((A ×ˢ B).filter fun r ↦ r.2 < r.1).card = A.card * B.card := by
      rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2), ← Finset.card_product]
      congr 1; ext r; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hr; obtain ⟨ha, hb⟩ := Finset.mem_product.mp hr
        have hne : r.1 ≠ r.2 := fun h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ hb)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hr, h⟩
        · exact Or.inr ⟨hr, h⟩
    have hAB_z : (((A ×ˢ B).filter fun r ↦ r.1 < r.2).card : ZMod 2) +
        (((A ×ˢ B).filter fun r ↦ r.2 < r.1).card : ZMod 2) = (B.card : ZMod 2) := by
      rw [← Nat.cast_add, hAB_part, Nat.cast_mul, hAB_z2, zmod2_mul_self]
    rw [← Nat.cast_sum, hnat, card_lt_pairs_eq_choose_two, Nat.cast_add]
    linear_combination hAB_z - zmod2_add_self (((A ×ˢ B).filter fun r ↦ r.2 < r.1).card : ZMod 2)
  have hRHS : ∑ b ∈ B, ((b.val : ZMod 2) + (if hwAt hw M j = true then 1 else 0)) =
      (∑ b ∈ B, ((b.val + 1 : ℕ) : ZMod 2)) + (B.card : ZMod 2) +
        (B.card : ZMod 2) * (if hwAt hw M j = true then 1 else 0) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hshift : ∑ b ∈ B, ((b.val + 1 : ℕ) : ZMod 2) =
        (∑ b ∈ B, (b.val : ZMod 2)) + (B.card : ZMod 2) := by
      simp_rw [Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [hshift]; linear_combination -zmod2_add_self (B.card : ZMod 2)
  rw [hLHS, hRHS] at hsum_eq
  linear_combination hsum_eq + zmod2_add_self (∑ b ∈ B, ((b.val + 1 : ℕ) : ZMod 2))

/-! ### 2. Master Sign Formula and Boundary Wrap Vanishing -/

/-- **Master lattice matching sign formula**: for any boundary conditions `(hw, vw)` and wrap signs
`(s₁, s₂)` on `G(2m, N)`, every lattice perfect matching `M` has exact Pfaffian term sign
`(-1)^(h + v + h * v) * s₁^h * s₂^v`, where `h = horizWrapCount M` and `v = vertWrapCount M`. -/
theorem lattice_termSign_eq {m N : ℕ} {hw vw : Bool} (s₁ s₂ : ℤ)
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching hw vw M) :
    termSign (latticeSignMatrix m N hw vw s₁ s₂) M =
      (-1 : ℤ) ^ (horizWrapCount M + vertWrapCount M + horizWrapCount M * vertWrapCount M) *
        s₁ ^ horizWrapCount M * s₂ ^ vertWrapCount M := by
  by_cases hN : 0 < N
  · have hsign : (matchingSign M : ℤ) = (-1 : ℤ) ^ matchingCrossings M := by
      rw [matchingSign_eq_neg_one_pow_crossings]; push_cast; rfl
    rw [termSign_def, hsign, matchingWeight_latticeSignMatrix hN s₁ s₂ hM,
      ← mul_assoc, ← mul_assoc, ← pow_add]
    congr 2; apply neg_one_pow_eq_of_zmod2
    let C := (Finset.univ : Finset (Fin (2 * (m * N)) × Fin (2 * (m * N)))).filter fun p ↦
      p.1 < p.2 ∧ p.2 < M.val p.1 ∧ M.val p.1 < M.val p.2
    let isH : Fin (2 * (m * N)) → Prop := fun u ↦
      ((evenGridEquiv m N).symm u).2 = ((evenGridEquiv m N).symm (M.val u)).2
    have hHH_empty : C.filter (fun p ↦ isH p.1 ∧ isH p.2) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun p hp ⟨h1H, h2H⟩ ↦ ?_
      obtain ⟨_, h12, h2M1, hM1M2⟩ := Finset.mem_filter.mp hp
      have hsame_col : ((evenGridEquiv m N).symm p.1).2 = ((evenGridEquiv m N).symm p.2).2 := by
        have ha := (evenGridEquiv_symm_lt_iff p.1 p.2).mp h12
        have hb := (evenGridEquiv_symm_lt_iff p.2 (M.val p.1)).mp h2M1
        rcases ha with ha | ⟨ha, _⟩ <;> rcases hb with hb | ⟨hb, _⟩
        · exact absurd h1H (ne_of_lt (lt_trans ha hb))
        · exact absurd h1H (ne_of_lt (hb ▸ ha))
        · exact absurd h1H (ne_of_lt (ha.symm ▸ hb))
        · exact ha
      have hlt_all : ((evenGridEquiv m N).symm p.1).1.val < ((evenGridEquiv m N).symm p.2).1.val ∧
          ((evenGridEquiv m N).symm p.2).1.val < ((evenGridEquiv m N).symm (M.val p.1)).1.val ∧
          ((evenGridEquiv m N).symm (M.val p.1)).1.val <
            ((evenGridEquiv m N).symm (M.val p.2)).1.val := by
        have h1' := (evenGridEquiv_symm_lt_iff p.1 p.2).mp h12
        have h2' := (evenGridEquiv_symm_lt_iff p.2 (M.val p.1)).mp h2M1
        have h3' := (evenGridEquiv_symm_lt_iff (M.val p.1) (M.val p.2)).mp hM1M2
        refine ⟨?_, ?_, ?_⟩
        · rcases h1' with h | ⟨_, h⟩
          · exact absurd hsame_col (ne_of_lt h)
          · exact h
        · rcases h2' with h | ⟨_, h⟩
          · exact absurd (hsame_col.symm.trans h1H) (ne_of_lt h)
          · exact h
        · rcases h3' with h | ⟨_, h⟩
          · exact absurd (h1H.symm.trans (hsame_col.trans h2H)) (ne_of_lt h)
          · exact h
      rcases lattice_edge_lt_cases hM (lt_trans h12 h2M1) with
        ⟨_, h1 | ⟨_, _, _, h2m⟩⟩ | ⟨h1, _⟩
      · omega
      · have := ((evenGridEquiv m N).symm (M.val p.2)).1.isLt; omega
      · exact absurd h1H (by
          rcases (evenGridEquiv_symm_lt_iff p.1 (M.val p.1)).mp (lt_trans h12 h2M1) with h | ⟨_, h⟩
          · exact ne_of_lt h
          · exact absurd h1 (ne_of_lt h))
    have hC_split : matchingCrossings M =
        (C.filter fun p ↦ (isH p.1 ∧ ¬isH p.2) ∨ (¬isH p.1 ∧ isH p.2)).card +
        (C.filter fun p ↦ ¬isH p.1 ∧ ¬isH p.2).card := by
      rw [matchingCrossings_def, ← Finset.card_union_of_disjoint]
      · congr 1; ext p
        simp only [C, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, and_self]
        constructor
        · intro hp
          by_cases h1 : isH p.1 <;> by_cases h2 : isH p.2
          · exfalso
            have : p ∈ C.filter (fun p ↦ isH p.1 ∧ isH p.2) :=
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, h1, h2⟩
            rw [hHH_empty] at this; exact Finset.notMem_empty _ this
          · exact Or.inl ⟨hp, Or.inl ⟨h1, h2⟩⟩
          · exact Or.inl ⟨hp, Or.inr ⟨h1, h2⟩⟩
          · exact Or.inr ⟨hp, h1, h2⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · exact Finset.disjoint_filter.mpr fun p _ h1 h2 ↦ by
          rcases h1 with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact h2.1 ha
          · exact h2.2 hb
    have hHV_even : Even (C.filter fun p ↦ (isH p.1 ∧ ¬isH p.2) ∨ (¬isH p.1 ∧ isH p.2)).card := by
      have heq : C.filter (fun p ↦ (isH p.1 ∧ ¬isH p.2) ∨ (¬isH p.1 ∧ isH p.2)) =
          Finset.univ.filter fun p ↦
            p.1 < p.2 ∧ p.2 < M.val p.1 ∧ M.val p.1 < M.val p.2 ∧
              ((isH p.1 ∧ ¬isH p.2) ∨ (¬isH p.1 ∧ isH p.2)) := by
        ext p; simp [C, and_assoc]
      rw [heq]; exact even_hv_crossings hM
    have hVV_eq : (C.filter fun p ↦ ¬isH p.1 ∧ ¬isH p.2).card =
        (∑ j : Fin N, (vcut vw M j).card.choose 2) +
          ∑ j : Fin N, ((vcut vw M j ×ˢ vcut vw M (finNext j)).filter fun r ↦ r.2 < r.1).card := by
      have heq : C.filter (fun p ↦ ¬isH p.1 ∧ ¬isH p.2) =
          Finset.univ.filter fun p ↦
            p.1 < p.2 ∧ p.2 < M.val p.1 ∧ M.val p.1 < M.val p.2 ∧ ¬isH p.1 ∧ ¬isH p.2 := by
        ext p; simp [C, and_assoc]
      rw [heq]; exact vv_crossings_eq hN hM
    have hHV_z2 :
        ((C.filter fun p ↦ (isH p.1 ∧ ¬isH p.2) ∨ (¬isH p.1 ∧ isH p.2)).card : ZMod 2) = 0 := by
      obtain ⟨k, hk⟩ := hHV_even; rw [hk]; push_cast; exact zmod2_add_self (k : ZMod 2)
    have hsum_L4 :
        (∑ j : Fin N, (((vcut vw M j).card.choose 2 : ℕ) : ZMod 2)) +
          (∑ j : Fin N, ((((vcut vw M (finPrev j) ×ˢ vcut vw M j).filter
            fun r ↦ r.2 < r.1).card : ℕ) : ZMod 2)) +
          (∑ j : Fin N, ∑ b ∈ vcut vw M j, ((b.val + 1 : ℕ) : ZMod 2)) =
          ∑ j : Fin N, ((vcut vw M j).card : ZMod 2) * (if hwAt hw M j = true then 1 else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ col_crossing_zmod2 hM j
    have hreindex :
        ∑ j : Fin N, ((((vcut vw M (finPrev j) ×ˢ vcut vw M j).filter
          fun r ↦ r.2 < r.1).card : ℕ) : ZMod 2) =
        ∑ j : Fin N, ((((vcut vw M j ×ˢ vcut vw M (finNext j)).filter
          fun r ↦ r.2 < r.1).card : ℕ) : ZMod 2) := by
      rw [← Equiv.sum_comp (Equiv.ofBijective _ (finNext_bijective N))]
      exact Finset.sum_congr rfl fun j _ ↦ by dsimp; rw [finPrev_finNext]
    have hvcut_step : ∀ j : Fin N,
        ((vcut vw M (finPrev j)).card : ZMod 2) = ((vcut vw M j).card : ZMod 2) := fun j ↦ by
      obtain ⟨r, hr⟩ := col_T_even M j
      rw [← vcut_union_eq hM j, Finset.card_union_of_disjoint (vcut_disjoint M j)] at hr
      have h0 : ((vcut vw M (finPrev j)).card : ZMod 2) + ((vcut vw M j).card : ZMod 2) = 0 := by
        rw [← Nat.cast_add, hr]; push_cast; exact zmod2_add_self (r : ZMod 2)
      linear_combination h0 - zmod2_add_self ((vcut vw M j).card : ZMod 2)
    have hvcut_const : ∀ j : Fin N,
        ((vcut vw M j).card : ZMod 2) = (vertWrapCount M : ZMod 2) := by
      have hind : ∀ t (ht : t < N),
          ((vcut vw M ⟨t, ht⟩).card : ZMod 2) = ((vcut vw M ⟨0, hN⟩).card : ZMod 2) := by
        intro t; induction t with
        | zero => intro _; rfl
        | succ t ih =>
          intro ht
          have hpv : finPrev (⟨t + 1, ht⟩ : Fin N) = ⟨t, by omega⟩ := Fin.ext (by
            rw [finPrev_val]; dsimp only; rw [show t + 1 + N - 1 = t + N by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
          rw [← hvcut_step ⟨t + 1, ht⟩, hpv, ih (by omega)]
      intro j
      rw [vertWrapCount_eq_vcut_last hN hM, hind j.val j.isLt, hind (N - 1) (by omega)]
    have hRHS_eq :
        ∑ j : Fin N, ((vcut vw M j).card : ZMod 2) * (if hwAt hw M j = true then 1 else 0) =
          (horizWrapCount M : ZMod 2) * (vertWrapCount M : ZMod 2) := by
      simp_rw [hvcut_const, ← Finset.mul_sum, mul_comm (vertWrapCount M : ZMod 2)]
      congr 1; rw [horizWrapCount_eq_sum_hwAt hM, Finset.sum_boole]
    rw [hC_split, hVV_eq]; push_cast
    rw [hHV_z2, zero_add]
    rw [hreindex, hRHS_eq] at hsum_L4
    push_cast at hsum_L4
    linear_combination hsum_L4
  · have hN0 : N = 0 := by omega
    subst hN0
    have hhw : horizWrapCount M = 0 := by rw [horizWrapCount_def]; split_ifs <;> simp
    have hvw : vertWrapCount M = 0 := by rw [vertWrapCount_def]; split_ifs <;> omega
    have hL : (Finset.univ.filter fun u : Fin (2 * (m * 0)) ↦ u < M.val u) = ∅ := by
      ext u; exact Fin.elim0 u
    have hC : matchingCrossings M = 0 := by
      rw [matchingCrossings_def]; refine Finset.card_eq_zero.mpr ?_; ext p; exact Fin.elim0 p.1
    rw [termSign_def, matchingSign_eq_neg_one_pow_crossings, matchingWeight_def, hL, hC, hhw, hvw]
    simp

/-- A lattice matching with open horizontal boundaries (`hw = false`) has zero horizontal wraps. -/
lemma horizWrapCount_eq_zero_of_false {m N : ℕ} {vw : Bool}
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching false vw M) :
    horizWrapCount M = 0 := by
  rw [horizWrapCount_eq_sum_hwAt hM]
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ↦ ?_)
  rw [hwAt_def]; split_ifs <;> simp

/-- A lattice matching with open vertical boundaries (`vw = false`) has zero vertical wraps. -/
lemma vertWrapCount_eq_zero_of_false {m N : ℕ} {hw : Bool}
    {M : PerfectMatching (Fin (2 * (m * N)))} (hM : IsLatticeMatching hw false M) :
    vertWrapCount M = 0 := by
  by_cases hN : 0 < N
  · rw [vertWrapCount_eq_vcut_last hN hM, vcut_def]; simp; omega
  · have hN0 : N = 0 := by omega
    subst hN0; rw [vertWrapCount_def]; split_ifs <;> omega

end Papers.arxiv_2504_09661
