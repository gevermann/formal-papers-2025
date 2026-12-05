module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Cipriani, Ekaterina Fokina,
   Matthew Harrison-Trainor, Liling Ko, Dino Rossegger, "Dichotomy results for classes of
   countable graphs", arXiv:2512.09832 (v2), https://arxiv.org/abs/2512.09832. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09832.CycleFreeBase

/-!
# Cycle-Free Graph Reduction: Existential Witnesses and Uniqueness

This module defines the purely first-order existential witnesses on `cfGraphConfig n hn c`:
- `isDesig d x`: `x` has at least 5 distinct neighbors (characterizes `.dom v` = `3 * v`).
- `IsMarkerWitness d m a ws`: `ws` is a rigid marker `R_m` attached at `a` together with two
  external neighbors of `a` (uniquely recovers every `R_n`, `R_{n+1}`, `R_{n+2}` marker and
  forces its attachment vertex and orientation).
- `IsPathWitness d n a b ps`: `ps` is a simple `n`-vertex path from `a` to `b` (uniquely recovers
  the connecting path of `pairGad (pairIdx u v)` between `dom u` and `dom v`).
- `isNonDesig d n x`: existential characterization of all non-designated vertices, disjoint from
  `isDesig d x` and partitioning `ℕ` on every graph isomorphic to `cfGraphConfig n hn c`.
-/

public section

namespace Papers.arxiv_2512_09832

open FirstOrder SimpleGraph TauCeti TauCeti.RelationalConfiguration

section CycleFreeWitnesses

/-! ### 1. Designated-vertex predicate `isDesig` -/

/-- A vertex `x` is designated if it has at least 5 pairwise distinct neighbors. -/
@[expose] def isDesig (d : RelationalConfiguration Language.graph ℕ) (x : ℕ) : Prop :=
  ∃ ys : List ℕ, ys.length = 5 ∧ ys.Nodup ∧ ∀ y ∈ ys, d.eval (adjAtom x y) = true

theorem isDesig_of_perm_smul {c d : RelationalConfiguration Language.graph ℕ}
    {f : Equiv.Perm ℕ} (hf : f • c = d) (x : ℕ) :
    isDesig c x ↔ isDesig d (f x) := by
  subst hf
  constructor
  · rintro ⟨ys, hlen, hnd, hadj⟩
    refine ⟨ys.map f, by simp [hlen], hnd.map f.injective, fun y hy => ?_⟩
    rw [List.mem_map] at hy; obtain ⟨z, hz, rfl⟩ := hy
    simpa [eval_perm_smul_adjAtom] using hadj z hz
  · rintro ⟨ys, hlen, hnd, hadj⟩
    refine ⟨ys.map (⇑f⁻¹), by simp [hlen], hnd.map f⁻¹.injective, fun y hy => ?_⟩
    rw [List.mem_map] at hy; obtain ⟨z, hz, rfl⟩ := hy
    have := hadj z hz
    rwa [eval_perm_smul_adjAtom, Equiv.symm_apply_apply] at this

private theorem not_isDesig_of_nb_subset {n : ℕ} {hn : 4 ≤ n}
    {c : RelationalConfiguration Language.graph ℕ} {x : CFVertex n}
    (S : Finset (CFVertex n)) (hcard : S.card ≤ 4)
    (hnb : ∀ y : CFVertex n, cfVertexAdj n c x y = true → y ∈ S) :
    ¬ isDesig (cfGraphConfig n hn c) (cfVertexEquiv n hn x) := by
  rintro ⟨ys, hlen, hnd, hadj⟩
  let f : ℕ → CFVertex n := (cfVertexEquiv n hn).symm
  have hsub : (ys.map f).toFinset ⊆ S := by
    intro y hy
    rw [List.mem_toFinset, List.mem_map] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    have h1 := hadj u hu
    rw [eval_adjAtom_cfGraphConfig, (cfVertexEquiv n hn).symm_apply_apply] at h1
    exact hnb _ h1
  have hnd' : (ys.map f).Nodup := hnd.map (cfVertexEquiv n hn).symm.injective
  have hcard' : (ys.map f).toFinset.card = 5 := by
    rw [List.toFinset_card_of_nodup hnd', List.length_map, hlen]
  have := Finset.card_le_card hsub
  omega

theorem isDesig_cfGraphConfig_dom (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (v : ℕ) :
    isDesig (cfGraphConfig n hn c) (3 * v) := by
  let u₀ : ℕ := if 0 < v then 0 else 1
  let u₁ : ℕ := if 1 < v then 1 else 2
  let u₂ : ℕ := if 2 < v then 2 else 3
  have hu0 : u₀ ≠ v := by dsimp [u₀]; split_ifs <;> omega
  have hu1 : u₁ ≠ v := by dsimp [u₁]; split_ifs <;> omega
  have hu2 : u₂ ≠ v := by dsimp [u₂]; split_ifs <;> omega
  have h01 : u₀ < u₁ := by dsimp [u₀, u₁]; split_ifs <;> omega
  have h12 : u₁ < u₂ := by dsimp [u₁, u₂]; split_ifs <;> omega
  let mkP (u : ℕ) : CFVertex n :=
    .pairGad (pairIdx v u) ⟨if v < u then 0 else n - 1,
      by rw [cfPairSize_eq]; split_ifs <;> omega⟩
  have hmkP_adj : ∀ u, u ≠ v → cfVertexAdj n c (.dom v) (mkP u) = true := by
    intro u huv
    dsimp only [mkP]; rw [cfVertexAdj_dom_pairGad]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hlt : v < u
    · left; refine ⟨?_, by simp [hlt]⟩
      rw [pairU_pairIdx huv.symm, min_eq_left hlt.le]
    · right; refine ⟨?_, by simp [hlt]⟩
      have hgt : u < v := by omega
      rw [pairV_pairIdx huv.symm, max_eq_left hgt.le]
  have hmkP_inj : ∀ a b, a ≠ v → b ≠ v → mkP a = mkP b → a = b := by
    intro a b ha hb heq
    dsimp only [mkP] at heq
    injection heq with hp _
    have hmin : min v a = min v b := by rw [← pairU_pairIdx ha.symm, ← pairU_pairIdx hb.symm, hp]
    have hmax : max v a = max v b := by rw [← pairV_pairIdx ha.symm, ← pairV_pairIdx hb.symm, hp]
    omega
  let vs : List (CFVertex n) :=
    [.domMark v ⟨0, by omega⟩, .domMark v ⟨n - 2, by omega⟩, mkP u₀, mkP u₁, mkP u₂]
  have hnd : vs.Nodup := by
    simp only [vs, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h; injection h with _ h'; have := congrArg Fin.val h'; dsimp at this; omega
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; have := hmkP_inj u₀ u₁ hu0 hu1 h; omega
    · intro h; have := hmkP_inj u₀ u₂ hu0 hu2 h; omega
    · intro h; have := hmkP_inj u₁ u₂ hu1 hu2 h; omega
  refine ⟨vs.map (cfVertexEquiv n hn), by simp [vs],
    hnd.map (cfVertexEquiv n hn).injective, fun u hu => ?_⟩
  rw [List.mem_map] at hu; obtain ⟨y, hy, rfl⟩ := hu
  rw [eval_adjAtom_cfGraphConfig, cfVertexEquiv_symm_mul3, (cfVertexEquiv n hn).symm_apply_apply]
  simp only [vs, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl
  · simp [cfVertexAdj_dom_domMark, rmAttach_eq]
  · simp [cfVertexAdj_dom_domMark, rmAttach_eq]
  · exact hmkP_adj u₀ hu0
  · exact hmkP_adj u₁ hu1
  · exact hmkP_adj u₂ hu2

theorem not_isDesig_cfGraphConfig_domMark (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (v : ℕ) (i : Fin n) :
    ¬ isDesig (cfGraphConfig n hn c) (cfVertexEquiv n hn (.domMark v i)) := by
  let S : Finset (CFVertex n) :=
    {.dom v, .domMark v ⟨i.1 - 1, by omega⟩, .domMark v ⟨min (i.1 + 1) (n - 1), by omega⟩,
     .domMark v ⟨if i.1 = 0 then n - 1 else 0, by split_ifs <;> omega⟩}
  have hcard : S.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    simp
  refine not_isDesig_of_nb_subset S hcard fun y hy => ?_
  cases y with
  | dom w =>
    simp only [cfVertexAdj_domMark_dom, Bool.and_eq_true, decide_eq_true_eq] at hy
    obtain ⟨rfl, _⟩ := hy; simp [S]
  | domMark w j =>
    simp only [cfVertexAdj_domMark_domMark, rmLocalAdj_eq, rmLocalAdjDir_eq, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq] at hy
    obtain ⟨rfl, hloc⟩ := hy
    have hi := i.2; have hj := j.2
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rcases hloc with (⟨_, h⟩ | ⟨h0, hm⟩) | (⟨_, h⟩ | ⟨h0, hm⟩)
    · right; right; left; congr 1; apply Fin.ext; dsimp; omega
    · right; right; right; congr 1; apply Fin.ext; dsimp; simp [h0]; omega
    · right; left; congr 1; apply Fin.ext; dsimp; omega
    · right; right; right; congr 1; apply Fin.ext; dsimp
      have : i.1 ≠ 0 := by omega
      simp [this, h0]
  | pairGad p j => simp [cfVertexAdj_domMark_pairGad] at hy

private theorem pairLocalAdj_nb_card_le (n : ℕ) (hn : 4 ≤ n) (adj : Bool)
    (j : Fin (cfPairSize n)) :
    ∃ (S : Finset (Fin (cfPairSize n))),
      S.card ≤ (if j.1 = 0 ∨ j.1 = n - 1 then 3 else 4) ∧
      ∀ k : Fin (cfPairSize n), pairLocalAdj n adj j.1 k.1 = true → k ∈ S := by
  have hcard3 : ∀ a b c : Fin (cfPairSize n), ({a, b, c} : Finset _).card ≤ 3 := fun a b c => by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1; simp
  have hcard4 : ∀ a b c d : Fin (cfPairSize n), ({a, b, c, d} : Finset _).card ≤ 4 :=
    fun a b c d => by
      refine (Finset.card_insert_le _ _).trans ?_
      exact Nat.add_le_add_right (hcard3 b c d) 1
  -- Helper for the 4 marker regions: every marker vertex has ≤ 3 local neighbors.
  have hmark : ∀ (off m att : ℕ) (hm : 4 ≤ m) (hatt : att < cfPairSize n)
      (hlo : off ≤ j.1) (hhi : j.1 < off + m)
      (hspec :
        (off = n ∧ m = n + 1 ∧ att = if adj then 0 else 1) ∨
        (off = 2 * n + 1 ∧ m = n + 1 ∧ att = if adj then n - 1 else n - 2) ∨
        (off = 3 * n + 2 ∧ m = n + 2 ∧ att = if adj then 1 else 0) ∨
        (off = 4 * n + 4 ∧ m = n + 2 ∧ att = if adj then n - 2 else n - 1)),
      ∃ S : Finset (Fin (cfPairSize n)), S.card ≤ 4 ∧
        ∀ k : Fin (cfPairSize n), pairLocalAdj n adj j.1 k.1 = true → k ∈ S := by
    intro off m att hm hatt hlo hhi hspec
    obtain ⟨hcut_loc, _, hint_loc⟩ := pairLocalAdj_marker_helper n hn adj hspec
    have hsz : off + m ≤ cfPairSize n := by
      rw [cfPairSize_eq]
      rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        omega
    let S : Finset (Fin (cfPairSize n)) :=
      {⟨att, hatt⟩,
       ⟨j.1 - 1, by have := j.2; omega⟩,
       ⟨min (j.1 + 1) (cfPairSize n - 1), by have := cfPairSize_eq n; omega⟩,
       ⟨if j.1 = off then off + m - 1 else off, by split_ifs <;> omega⟩}
    refine ⟨S, hcard4 _ _ _ _, fun k hk => ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    have hj_eq : off + (j.1 - off) = j.1 := by omega
    rw [← hj_eq] at hk
    by_cases hk_in : off ≤ k.1 ∧ k.1 < off + m
    · have hk_eq : off + (k.1 - off) = k.1 := by omega
      rw [← hk_eq, hint_loc (j.1 - off) (by omega) (k.1 - off) (by omega)] at hk
      simp only [rmLocalAdj_eq, rmLocalAdjDir_eq, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hk
      have hcases : k.1 = j.1 - 1 ∨ k.1 = j.1 + 1 ∨
          (j.1 = off ∧ k.1 = off + m - 1) ∨ (j.1 = off + m - 1 ∧ k.1 = off) := by omega
      rcases hcases with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; left; exact Fin.ext h
      · right; right; left; apply Fin.ext; dsimp; have := k.2; omega
      · right; right; right; apply Fin.ext; dsimp; simp [h1, h2]
      · right; right; right; apply Fin.ext; dsimp
        have : j.1 ≠ off := by omega
        simp [this, h2]
    · left; exact Fin.ext (hcut_loc (j.1 - off) (by omega) k.1 (by omega) hk)
  by_cases hj_n : j.1 < n
  · -- Path vertex `j < n`: split on `0, 1, n - 2, n - 1`, or interior.
    by_cases hj0 : j.1 = 0
    · let off := if adj then n else 3 * n + 2
      let m := if adj then n + 1 else n + 2
      let S : Finset (Fin (cfPairSize n)) :=
        {⟨1, by rw [cfPairSize_eq]; omega⟩,
         ⟨off, by dsimp [off]; rw [cfPairSize_eq]; split_ifs <;> omega⟩,
         ⟨off + m - 2, by dsimp [off, m]; rw [cfPairSize_eq]; split_ifs <;> omega⟩}
      refine ⟨S, by simp only [hj0, true_or, ↓reduceIte]; exact hcard3 _ _ _, fun k hk => ?_⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      have hk' : k.1 = 1 ∨ k.1 = off ∨ k.1 = off + m - 2 := by
        dsimp only [off, m]
        cases adj <;>
        simp only [pairLocalAdj_eq, pairLocalAdjDir_eq, rmAttach_eq, rmLocalAdjDir_eq,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte,
          Bool.false_eq_true, hj0] at hk ⊢ <;> omega
      rcases hk' with h | h | h
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; exact Fin.ext h
    · by_cases hjn1 : j.1 = n - 1
      · let off := if adj then 2 * n + 1 else 4 * n + 4
        let m := if adj then n + 1 else n + 2
        let S : Finset (Fin (cfPairSize n)) :=
          {⟨n - 2, by rw [cfPairSize_eq]; omega⟩,
           ⟨off, by dsimp [off]; rw [cfPairSize_eq]; split_ifs <;> omega⟩,
           ⟨off + m - 2, by dsimp [off, m]; rw [cfPairSize_eq]; split_ifs <;> omega⟩}
        refine ⟨S, by simp only [hjn1, or_true, ↓reduceIte]; exact hcard3 _ _ _, fun k hk => ?_⟩
        simp only [S, Finset.mem_insert, Finset.mem_singleton]
        have hk' : k.1 = n - 2 ∨ k.1 = off ∨ k.1 = off + m - 2 := by
          dsimp only [off, m]
          cases adj <;>
          simp only [pairLocalAdj_eq, pairLocalAdjDir_eq, rmAttach_eq, rmLocalAdjDir_eq,
            Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte,
            Bool.false_eq_true, hjn1] at hk ⊢ <;> omega
        rcases hk' with h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; exact Fin.ext h
      · have hnot01 : ¬ (j.1 = 0 ∨ j.1 = n - 1) := by omega
        by_cases hj1 : j.1 = 1
        · let off := if adj then 3 * n + 2 else n
          let m := if adj then n + 2 else n + 1
          let S : Finset (Fin (cfPairSize n)) :=
            {⟨0, by rw [cfPairSize_eq]; omega⟩,
             ⟨2, by rw [cfPairSize_eq]; omega⟩,
             ⟨off, by dsimp [off]; rw [cfPairSize_eq]; split_ifs <;> omega⟩,
             ⟨off + m - 2, by dsimp [off, m]; rw [cfPairSize_eq]; split_ifs <;> omega⟩}
          refine ⟨S, by simp only [hnot01, ↓reduceIte]; exact hcard4 _ _ _ _, fun k hk => ?_⟩
          simp only [S, Finset.mem_insert, Finset.mem_singleton]
          have hk' : k.1 = 0 ∨ k.1 = 2 ∨ k.1 = off ∨ k.1 = off + m - 2 := by
            dsimp only [off, m]
            cases adj <;>
            simp only [pairLocalAdj_eq, pairLocalAdjDir_eq, rmAttach_eq, rmLocalAdjDir_eq,
              Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte,
              Bool.false_eq_true, hj1] at hk ⊢ <;> omega
          rcases hk' with h | h | h | h
          · left; exact Fin.ext h
          · right; left; exact Fin.ext h
          · right; right; left; exact Fin.ext h
          · right; right; right; exact Fin.ext h
        · by_cases hjn2 : j.1 = n - 2
          · let off := if adj then 4 * n + 4 else 2 * n + 1
            let m := if adj then n + 2 else n + 1
            let S : Finset (Fin (cfPairSize n)) :=
              {⟨n - 3, by rw [cfPairSize_eq]; omega⟩,
               ⟨n - 1, by rw [cfPairSize_eq]; omega⟩,
               ⟨off, by dsimp [off]; rw [cfPairSize_eq]; split_ifs <;> omega⟩,
               ⟨off + m - 2, by dsimp [off, m]; rw [cfPairSize_eq]; split_ifs <;> omega⟩}
            refine ⟨S, by simp only [hnot01, ↓reduceIte]; exact hcard4 _ _ _ _, fun k hk => ?_⟩
            simp only [S, Finset.mem_insert, Finset.mem_singleton]
            have hk' : k.1 = n - 3 ∨ k.1 = n - 1 ∨ k.1 = off ∨ k.1 = off + m - 2 := by
              dsimp only [off, m]
              cases adj <;>
              simp only [pairLocalAdj_eq, pairLocalAdjDir_eq, rmAttach_eq, rmLocalAdjDir_eq,
                Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte,
                Bool.false_eq_true, hjn2] at hk ⊢ <;> omega
            rcases hk' with h | h | h | h
            · left; exact Fin.ext h
            · right; left; exact Fin.ext h
            · right; right; left; exact Fin.ext h
            · right; right; right; exact Fin.ext h
          · -- Interior path vertex `2 ≤ j ≤ n - 3`: only 2 neighbors `j - 1` and `j + 1`.
            let S : Finset (Fin (cfPairSize n)) :=
              {⟨j.1 - 1, by have := cfPairSize_eq n; omega⟩,
               ⟨j.1 + 1, by have := cfPairSize_eq n; omega⟩}
            refine ⟨S, by
              simp only [hnot01, ↓reduceIte]
              exact (Finset.card_insert_le _ _).trans (by simp), fun k hk => ?_⟩
            simp only [S, Finset.mem_insert, Finset.mem_singleton]
            have hk' : k.1 = j.1 - 1 ∨ k.1 = j.1 + 1 := by
              cases adj <;>
              simp only [pairLocalAdj_eq, pairLocalAdjDir_eq, rmAttach_eq, rmLocalAdjDir_eq,
                Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte,
                Bool.false_eq_true] at hk <;> omega
            rcases hk' with h | h
            · left; exact Fin.ext h
            · right; exact Fin.ext h
  · have hnot01 : ¬ (j.1 = 0 ∨ j.1 = n - 1) := by omega
    simp only [hnot01, ↓reduceIte]
    have hj_lt : j.1 < 5 * n + 6 := by have := j.2; have := cfPairSize_eq n; omega
    by_cases h1 : j.1 < 2 * n + 1
    · exact hmark n (n + 1) (if adj then 0 else 1) (by omega)
        (by rw [cfPairSize_eq]; split_ifs <;> omega) (by omega) (by omega) (.inl ⟨rfl, rfl, rfl⟩)
    · by_cases h2 : j.1 < 3 * n + 2
      · exact hmark (2 * n + 1) (n + 1) (if adj then n - 1 else n - 2) (by omega)
          (by rw [cfPairSize_eq]; split_ifs <;> omega) (by omega) (by omega)
          (.inr (.inl ⟨rfl, rfl, rfl⟩))
      · by_cases h3 : j.1 < 4 * n + 4
        · exact hmark (3 * n + 2) (n + 2) (if adj then 1 else 0) (by omega)
            (by rw [cfPairSize_eq]; split_ifs <;> omega) (by omega) (by omega)
            (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
        · exact hmark (4 * n + 4) (n + 2) (if adj then n - 2 else n - 1) (by omega)
            (by rw [cfPairSize_eq]; split_ifs <;> omega) (by omega) (by omega)
            (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))

theorem not_isDesig_cfGraphConfig_pairGad (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (p : ℕ) (j : Fin (cfPairSize n)) :
    ¬ isDesig (cfGraphConfig n hn c) (cfVertexEquiv n hn (.pairGad p j)) := by
  obtain ⟨Sloc, hcard_loc, hnb_loc⟩ :=
    pairLocalAdj_nb_card_le n hn (symEdge c (pairU p) (pairV p)) j
  let Sbase : Finset (CFVertex n) := Sloc.image (CFVertex.pairGad p)
  have hbase_card : Sbase.card ≤ Sloc.card := Finset.card_image_le
  by_cases hj0 : j.1 = 0
  · refine not_isDesig_of_nb_subset (insert (.dom (pairU p)) Sbase)
      ((Finset.card_insert_le _ _).trans (by simp [hj0] at hcard_loc; omega)) fun y hy => ?_
    cases y with
    | dom v =>
      simp only [cfVertexAdj_pairGad_dom, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq, hj0] at hy
      have : v = pairU p := by omega
      subst this; simp
    | domMark _ _ => simp [cfVertexAdj_pairGad_domMark] at hy
    | pairGad q k =>
      simp only [cfVertexAdj_pairGad_pairGad, Bool.and_eq_true, decide_eq_true_eq] at hy
      obtain ⟨rfl, hloc⟩ := hy
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hnb_loc k hloc))
  · by_cases hjn1 : j.1 = n - 1
    · refine not_isDesig_of_nb_subset (insert (.dom (pairV p)) Sbase)
        ((Finset.card_insert_le _ _).trans (by simp [hjn1] at hcard_loc; omega)) fun y hy => ?_
      cases y with
      | dom v =>
        simp only [cfVertexAdj_pairGad_dom, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, hjn1] at hy
        have : v = pairV p := by omega
        subst this; simp
      | domMark _ _ => simp [cfVertexAdj_pairGad_domMark] at hy
      | pairGad q k =>
        simp only [cfVertexAdj_pairGad_pairGad, Bool.and_eq_true, decide_eq_true_eq] at hy
        obtain ⟨rfl, hloc⟩ := hy
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hnb_loc k hloc))
    · have hnot01 : ¬ (j.1 = 0 ∨ j.1 = n - 1) := by omega
      simp only [hnot01, ↓reduceIte] at hcard_loc
      refine not_isDesig_of_nb_subset Sbase (hbase_card.trans hcard_loc) fun y hy => ?_
      cases y with
      | dom v =>
        simp only [cfVertexAdj_pairGad_dom, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at hy
        omega
      | domMark _ _ => simp [cfVertexAdj_pairGad_domMark] at hy
      | pairGad q k =>
        simp only [cfVertexAdj_pairGad_pairGad, Bool.and_eq_true, decide_eq_true_eq] at hy
        obtain ⟨rfl, hloc⟩ := hy
        exact Finset.mem_image_of_mem _ (hnb_loc k hloc)

theorem isDesig_cfGraphConfig_iff (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (u : ℕ) :
    isDesig (cfGraphConfig n hn c) u ↔ u % 3 = 0 := by
  have heq : cfVertexEquiv n hn ((cfVertexEquiv n hn).symm u) = u :=
    (cfVertexEquiv n hn).apply_symm_apply u
  cases hx : (cfVertexEquiv n hn).symm u with
  | dom v =>
    have hu : u = 3 * v := by rw [← heq, hx]; rfl
    subst hu
    exact ⟨fun _ => by omega, fun _ => isDesig_cfGraphConfig_dom n hn c v⟩
  | domMark v i =>
    have hu : u = 3 * (v * n + i.1) + 1 := by rw [← heq, hx]; rfl
    have hnot := not_isDesig_cfGraphConfig_domMark n hn c v i
    rw [← hx, heq] at hnot
    exact ⟨fun h => absurd h hnot, fun h => by omega⟩
  | pairGad p j =>
    have hu : u = 3 * (p * cfPairSize n + j.1) + 2 := by rw [← heq, hx]; rfl
    have hnot := not_isDesig_cfGraphConfig_pairGad n hn c p j
    rw [← hx, heq] at hnot
    exact ⟨fun h => absurd h hnot, fun h => by omega⟩

theorem infinite_isDesig_cfGraphConfig (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) :
    {u | isDesig (cfGraphConfig n hn c) u}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun v => 3 * v)
    (fun a b h => by dsimp at h; omega) (fun v => ?_)
  change isDesig (cfGraphConfig n hn c) (3 * v)
  exact isDesig_cfGraphConfig_dom n hn c v

theorem count_isDesig_cfGraphConfig (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (v : ℕ) :
    let _ := Classical.dec
    Nat.count (isDesig (cfGraphConfig n hn c)) (3 * v) = v := by
  classical
  have hpred : isDesig (cfGraphConfig n hn c) = fun u => u % 3 = 0 :=
    funext fun u => propext (isDesig_cfGraphConfig_iff n hn c u)
  have hcnt : ∀ k, Nat.count (fun u => u % 3 = 0) (3 * k) = k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega,
        Nat.count_succ, Nat.count_succ, Nat.count_succ]
      simp [ih, show (3 * k) % 3 = 0 by omega]
  convert hcnt v using 1
  congr 1

theorem nth_isDesig_cfGraphConfig (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (v : ℕ) :
    Nat.nth (isDesig (cfGraphConfig n hn c)) v = 3 * v := by
  classical
  have hmem : isDesig (cfGraphConfig n hn c) (3 * v) := isDesig_cfGraphConfig_dom n hn c v
  have hcnt := count_isDesig_cfGraphConfig n hn c v
  conv_lhs => rw [← hcnt]
  exact Nat.nth_count hmem

/-! ### 2. Rigid marker witness `IsMarkerWitness` and exact classification -/

/-- Existential witness that `ws` is the `m`-vertex rigid marker `R_m` attached to `a`,
disambiguating `a` from the cycle vertices of `R_m` by requiring two distinct neighbors of `a`
outside `a :: ws`. -/
@[expose] def IsMarkerWitness (d : RelationalConfiguration Language.graph ℕ)
    (m a : ℕ) (ws : List ℕ) : Prop :=
  ws.length = m ∧ (a :: ws).Nodup ∧
  (∀ (h0 : 0 < ws.length), d.eval (adjAtom a ws[0]) = true) ∧
  (∀ (hm2 : m - 2 < ws.length), d.eval (adjAtom a ws[m - 2]) = true) ∧
  (∀ i (hi : i + 1 < m - 1) (h1 : i < ws.length) (h2 : i + 1 < ws.length),
    d.eval (adjAtom ws[i] ws[i + 1]) = true) ∧
  (∀ (h0 : 0 < ws.length) (hm1 : m - 1 < ws.length),
    d.eval (adjAtom ws[0] ws[m - 1]) = true) ∧
  ∃ u₁ u₂, u₁ ≠ u₂ ∧ u₁ ∉ a :: ws ∧ u₂ ∉ a :: ws ∧
    d.eval (adjAtom a u₁) = true ∧ d.eval (adjAtom a u₂) = true

theorem isMarkerWitness_of_perm_smul {c d : RelationalConfiguration Language.graph ℕ}
    {f : Equiv.Perm ℕ} (hf : f • c = d) (m a : ℕ) (ws : List ℕ) :
    IsMarkerWitness c m a ws ↔ IsMarkerWitness d m (f a) (ws.map f) := by
  subst hf
  constructor
  · rintro ⟨hlen, hnd, ha0, ham2, hstep, hleaf, u₁, u₂, hne, hu1, hu2, ha1, ha2⟩
    refine ⟨by simp [hlen], ?_, ?_, ?_, ?_, ?_, f u₁, f u₂, f.injective.ne hne, ?_, ?_, ?_, ?_⟩
    · simpa [List.map_cons] using hnd.map f.injective
    · intro h0; simpa [eval_perm_smul_adjAtom] using ha0 (by simpa using h0)
    · intro hm2; simpa [eval_perm_smul_adjAtom] using ham2 (by simpa using hm2)
    · intro i hi h1 h2
      simpa [eval_perm_smul_adjAtom] using hstep i hi (by simpa using h1) (by simpa using h2)
    · intro h0 hm1
      simpa [eval_perm_smul_adjAtom] using hleaf (by simpa using h0) (by simpa using hm1)
    · intro hm; apply hu1
      have : f u₁ ∈ (a :: ws).map f := by simpa [List.map_cons] using hm
      exact (List.mem_map_of_injective f.injective).mp this
    · intro hm; apply hu2
      have : f u₂ ∈ (a :: ws).map f := by simpa [List.map_cons] using hm
      exact (List.mem_map_of_injective f.injective).mp this
    · simpa [eval_perm_smul_adjAtom] using ha1
    · simpa [eval_perm_smul_adjAtom] using ha2
  · rintro ⟨hlen, hnd, ha0, ham2, hstep, hleaf, u₁, u₂, hne, hu1, hu2, ha1, ha2⟩
    have hlen' : ws.length = m := by simpa using hlen
    refine ⟨hlen', ?_, ?_, ?_, ?_, ?_, f⁻¹ u₁, f⁻¹ u₂, f⁻¹.injective.ne hne, ?_, ?_, ?_, ?_⟩
    · have hnd' := hnd.map f⁻¹.injective
      simpa [List.map_cons, List.map_map] using hnd'
    · intro h0; have := ha0 (by simpa using h0); simpa [eval_perm_smul_adjAtom] using this
    · intro hm2; have := ham2 (by simpa using hm2); simpa [eval_perm_smul_adjAtom] using this
    · intro i hi h1 h2
      have := hstep i hi (by simpa using h1) (by simpa using h2)
      simpa [eval_perm_smul_adjAtom] using this
    · intro h0 hm1
      have := hleaf (by simpa using h0) (by simpa using hm1)
      simpa [eval_perm_smul_adjAtom] using this
    · intro hm; apply hu1
      have : f (f⁻¹ u₁) ∈ (a :: ws).map f := List.mem_map_of_mem hm
      simpa [List.map_cons] using this
    · intro hm; apply hu2
      have : f (f⁻¹ u₂) ∈ (a :: ws).map f := List.mem_map_of_mem hm
      simpa [List.map_cons] using this
    · simpa [eval_perm_smul_adjAtom] using ha1
    · simpa [eval_perm_smul_adjAtom] using ha2

/-- Canonical witness list for the domain marker `R_n` on `dom v`. -/
@[expose] def canonDomMarkList (n : ℕ) (hn : 4 ≤ n) (v : ℕ) : List ℕ :=
  List.ofFn fun i : Fin n => cfVertexEquiv n hn (.domMark v i)

/-- Canonical witness list for `R_{n+1} #0` in pair gadget `p`. -/
@[expose] def canonPairMark1List (n : ℕ) (hn : 4 ≤ n) (p : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (n + 1) => cfVertexEquiv n hn (pairMark1Emb n hn p i)

/-- Canonical witness list for `R_{n+1} #1` in pair gadget `p`. -/
@[expose] def canonPairMark2List (n : ℕ) (hn : 4 ≤ n) (p : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (n + 1) => cfVertexEquiv n hn (pairMark2Emb n hn p i)

/-- Canonical witness list for `R_{n+2} #0` in pair gadget `p`. -/
@[expose] def canonPairMark3List (n : ℕ) (hn : 4 ≤ n) (p : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (n + 2) => cfVertexEquiv n hn (pairMark3Emb n hn p i)

/-- Canonical witness list for `R_{n+2} #1` in pair gadget `p`. -/
@[expose] def canonPairMark4List (n : ℕ) (hn : 4 ≤ n) (p : ℕ) : List ℕ :=
  List.ofFn fun i : Fin (n + 2) => cfVertexEquiv n hn (pairMark4Emb n hn p i)

theorem canonDomMarkList_eq (n : ℕ) (hn : 4 ≤ n) (v : ℕ) :
    canonDomMarkList n hn v = List.ofFn fun i : Fin n => cfVertexEquiv n hn (.domMark v i) := rfl
theorem canonPairMark1List_eq (n : ℕ) (hn : 4 ≤ n) (p : ℕ) :
    canonPairMark1List n hn p =
      List.ofFn fun i : Fin (n + 1) => cfVertexEquiv n hn (pairMark1Emb n hn p i) := rfl
theorem canonPairMark2List_eq (n : ℕ) (hn : 4 ≤ n) (p : ℕ) :
    canonPairMark2List n hn p =
      List.ofFn fun i : Fin (n + 1) => cfVertexEquiv n hn (pairMark2Emb n hn p i) := rfl
theorem canonPairMark3List_eq (n : ℕ) (hn : 4 ≤ n) (p : ℕ) :
    canonPairMark3List n hn p =
      List.ofFn fun i : Fin (n + 2) => cfVertexEquiv n hn (pairMark3Emb n hn p i) := rfl
theorem canonPairMark4List_eq (n : ℕ) (hn : 4 ≤ n) (p : ℕ) :
    canonPairMark4List n hn p =
      List.ofFn fun i : Fin (n + 2) => cfVertexEquiv n hn (pairMark4Emb n hn p i) := rfl

private theorem isMarkerWitness_of_emb {n m : ℕ} (hn : 4 ≤ n) (_hm : 4 ≤ m)
    (c : RelationalConfiguration Language.graph ℕ)
    (a : CFVertex n) (emb : Fin m → CFVertex n) (hemb_inj : Function.Injective emb)
    (ha_ne : ∀ i : Fin m, emb i ≠ a)
    (hadj_a : ∀ i : Fin m, cfVertexAdj n c a (emb i) = rmAttach m i.1)
    (hadj_f : ∀ i j : Fin m, cfVertexAdj n c (emb i) (emb j) = rmLocalAdj m i.1 j.1)
    (v₁ v₂ : CFVertex n) (hne : v₁ ≠ v₂) (hv1_a : v₁ ≠ a) (hv2_a : v₂ ≠ a)
    (hv1_e : ∀ i, v₁ ≠ emb i) (hv2_e : ∀ i, v₂ ≠ emb i)
    (ha1 : cfVertexAdj n c a v₁ = true) (ha2 : cfVertexAdj n c a v₂ = true) :
    IsMarkerWitness (cfGraphConfig n hn c) m (cfVertexEquiv n hn a)
      (List.ofFn fun i : Fin m => cfVertexEquiv n hn (emb i)) := by
  let e := cfVertexEquiv n hn
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, e v₁, e v₂, e.injective.ne hne, ?_, ?_, ?_, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_ofFn, not_exists]
      intro i hi; exact ha_ne i (e.injective hi)
    · rw [List.nodup_ofFn]; exact e.injective.comp hemb_inj
  · intro _
    simp only [List.getElem_ofFn, eval_adjAtom_cfGraphConfig, Equiv.symm_apply_apply,
      hadj_a, rmAttach_eq, decide_true, Bool.true_or]
  · intro _
    simp only [List.getElem_ofFn, eval_adjAtom_cfGraphConfig, Equiv.symm_apply_apply,
      hadj_a, rmAttach_eq, decide_true, Bool.or_true]
  · intro i hi _ _
    simp only [List.getElem_ofFn, eval_adjAtom_cfGraphConfig, Equiv.symm_apply_apply,
      hadj_f, rmLocalAdj_eq, rmLocalAdjDir_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; left; exact ⟨hi, trivial⟩
  · intro _ _
    simp only [List.getElem_ofFn, eval_adjAtom_cfGraphConfig, Equiv.symm_apply_apply,
      hadj_f, rmLocalAdj_eq, rmLocalAdjDir_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left; right; exact ⟨trivial, trivial⟩
  · simp only [List.mem_cons, List.mem_ofFn, not_or, not_exists]
    exact ⟨e.injective.ne hv1_a, fun i h => hv1_e i (e.injective h.symm)⟩
  · simp only [List.mem_cons, List.mem_ofFn, not_or, not_exists]
    exact ⟨e.injective.ne hv2_a, fun i h => hv2_e i (e.injective h.symm)⟩
  · simpa [e, eval_adjAtom_cfGraphConfig] using ha1
  · simpa [e, eval_adjAtom_cfGraphConfig] using ha2

theorem isMarkerWitness_canonDomMark (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (v : ℕ) :
    IsMarkerWitness (cfGraphConfig n hn c) n (3 * v) (canonDomMarkList n hn v) := by
  let u₀ := if 0 < v then 0 else 1
  let u₁ := if 1 < v then 1 else 2
  have hu0 : u₀ ≠ v := by dsimp [u₀]; split_ifs <;> omega
  have hu1 : u₁ ≠ v := by dsimp [u₁]; split_ifs <;> omega
  have h01 : u₀ < u₁ := by dsimp [u₀, u₁]; split_ifs <;> omega
  let mkP (u : ℕ) : CFVertex n :=
    .pairGad (pairIdx v u) ⟨if v < u then 0 else n - 1,
      by rw [cfPairSize_eq]; split_ifs <;> omega⟩
  have hmkP_adj : ∀ u, u ≠ v → cfVertexAdj n c (.dom v) (mkP u) = true := by
    intro u huv
    dsimp only [mkP]; rw [cfVertexAdj_dom_pairGad]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hlt : v < u
    · left; exact ⟨by rw [pairU_pairIdx huv.symm, min_eq_left hlt.le], by simp [hlt]⟩
    · right; have hgt : u < v := by omega
      exact ⟨by rw [pairV_pairIdx huv.symm, max_eq_left hgt.le], by simp [hlt]⟩
  have hne : mkP u₀ ≠ mkP u₁ := by
    intro heq; dsimp only [mkP] at heq; injection heq with hp _
    have hmin : min v u₀ = min v u₁ := by
      rw [← pairU_pairIdx hu0.symm, ← pairU_pairIdx hu1.symm, hp]
    have hmax : max v u₀ = max v u₁ := by
      rw [← pairV_pairIdx hu0.symm, ← pairV_pairIdx hu1.symm, hp]
    omega
  exact isMarkerWitness_of_emb hn hn c (.dom v) (.domMark v)
    (fun i j h => by injection h) (fun _ h => by cases h)
    (fun _ => by simp [cfVertexAdj_dom_domMark]) (fun _ _ => by simp [cfVertexAdj_domMark_domMark])
    (mkP u₀) (mkP u₁) hne (by intro h; cases h) (by intro h; cases h)
    (fun _ h => by cases h) (fun _ h => by cases h) (hmkP_adj u₀ hu0) (hmkP_adj u₁ hu1)

private theorem isMarkerWitness_canonPairMark_helper (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (p off m att : ℕ) (hm : 4 ≤ m)
    (hatt : att < cfPairSize n) (hoff : off + m ≤ cfPairSize n)
    (hspec :
      (off = n ∧ m = n + 1 ∧ att = if symEdge c (pairU p) (pairV p) then 0 else 1) ∨
      (off = 2 * n + 1 ∧ m = n + 1 ∧
        att = if symEdge c (pairU p) (pairV p) then n - 1 else n - 2) ∨
      (off = 3 * n + 2 ∧ m = n + 2 ∧ att = if symEdge c (pairU p) (pairV p) then 1 else 0) ∨
      (off = 4 * n + 4 ∧ m = n + 2 ∧
        att = if symEdge c (pairU p) (pairV p) then n - 2 else n - 1)) :
    IsMarkerWitness (cfGraphConfig n hn c) m
      (cfVertexEquiv n hn (.pairGad p ⟨att, hatt⟩))
      (List.ofFn fun i : Fin m => cfVertexEquiv n hn (.pairGad p ⟨off + i.1, by omega⟩)) := by
  obtain ⟨_, hatt_loc, hint_loc⟩ :=
    pairLocalAdj_marker_helper n hn (symEdge c (pairU p) (pairV p)) hspec
  have hatt_lt_n : att < n := by
    rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      (split_ifs <;> omega)
  have hoff_ge_n : n ≤ off := by
    rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      omega
  have hadj_a : ∀ i : Fin m, cfVertexAdj n c (.pairGad p ⟨att, hatt⟩)
      (.pairGad p ⟨off + i.1, by omega⟩) = rmAttach m i.1 := fun i => by
    simpa [cfVertexAdj_pairGad_pairGad] using hatt_loc i.1 i.2
  have hadj_f : ∀ i j : Fin m, cfVertexAdj n c (.pairGad p ⟨off + i.1, by omega⟩)
      (.pairGad p ⟨off + j.1, by omega⟩) = rmLocalAdj m i.1 j.1 := fun i j => by
    simpa [cfVertexAdj_pairGad_pairGad] using hint_loc i.1 i.2 j.1 j.2
  -- Pick two external neighbors `v₁, v₂` of `pairGad p att` (neither in `[off, off + m)`).
  let v₁ : CFVertex n :=
    if att = 0 then .dom (pairU p) else .pairGad p ⟨att - 1, by rw [cfPairSize_eq]; omega⟩
  let v₂ : CFVertex n :=
    if att = n - 1 then .dom (pairV p) else .pairGad p ⟨att + 1, by rw [cfPairSize_eq]; omega⟩
  have hv1_adj : cfVertexAdj n c (.pairGad p ⟨att, hatt⟩) v₁ = true := by
    dsimp only [v₁]; split_ifs with h0
    · simp [cfVertexAdj_pairGad_dom, h0]
    · simp only [cfVertexAdj_pairGad_pairGad, decide_true, Bool.true_and, pairLocalAdj_eq,
        Bool.or_eq_true]
      right; simp only [pairLocalAdjDir_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      left; left; left; left; left; left; left; left; exact ⟨by omega, by omega⟩
  have hv2_adj : cfVertexAdj n c (.pairGad p ⟨att, hatt⟩) v₂ = true := by
    dsimp only [v₂]; split_ifs with hn1
    · simp [cfVertexAdj_pairGad_dom, hn1]
    · simp only [cfVertexAdj_pairGad_pairGad, decide_true, Bool.true_and, pairLocalAdj_eq,
        Bool.or_eq_true]
      left; simp only [pairLocalAdjDir_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      left; left; left; left; left; left; left; left; exact ⟨by omega, trivial⟩
  refine isMarkerWitness_of_emb hn hm c (.pairGad p ⟨att, hatt⟩)
    (fun i : Fin m => .pairGad p ⟨off + i.1, by omega⟩)
    (fun i j h => by
      injection h with _ h'
      have := congrArg Fin.val h'; dsimp at this
      exact Fin.ext (by omega))
    (fun i h => by
      injection h with _ h'
      have := congrArg Fin.val h'; dsimp at this; omega)
    hadj_a hadj_f v₁ v₂ ?_ ?_ ?_ ?_ ?_ hv1_adj hv2_adj
  · dsimp only [v₁, v₂]; split_ifs with h0 hn1
    · omega
    · intro h; cases h
    · intro h; cases h
    · intro h; injection h with _ h'; have := congrArg Fin.val h'; dsimp at this; omega
  · dsimp only [v₁]; split_ifs with h0
    · intro h; cases h
    · intro h; injection h with _ h'; have := congrArg Fin.val h'; dsimp at this; omega
  · dsimp only [v₂]; split_ifs with hn1
    · intro h; cases h
    · intro h; injection h with _ h'; have := congrArg Fin.val h'; dsimp at this; omega
  · intro i; dsimp only [v₁]; split_ifs with h0
    · intro h; cases h
    · intro h; injection h with _ h'; have := congrArg Fin.val h'; dsimp at this; omega
  · intro i; dsimp only [v₂]; split_ifs with hn1
    · intro h; cases h
    · intro h; injection h with _ h'; have := congrArg Fin.val h'; dsimp at this; omega

theorem isMarkerWitness_canonPairMark1 (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (p : ℕ) :
    IsMarkerWitness (cfGraphConfig n hn c) (n + 1)
      (cfVertexEquiv n hn (pairMark1Att n hn c p)) (canonPairMark1List n hn p) :=
  isMarkerWitness_canonPairMark_helper n hn c p n (n + 1) _ (by omega)
    (by rw [cfPairSize_eq]; split_ifs <;> omega) (by rw [cfPairSize_eq]; omega)
    (.inl ⟨rfl, rfl, rfl⟩)

theorem isMarkerWitness_canonPairMark2 (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (p : ℕ) :
    IsMarkerWitness (cfGraphConfig n hn c) (n + 1)
      (cfVertexEquiv n hn (pairMark2Att n hn c p)) (canonPairMark2List n hn p) :=
  isMarkerWitness_canonPairMark_helper n hn c p (2 * n + 1) (n + 1) _ (by omega)
    (by rw [cfPairSize_eq]; split_ifs <;> omega) (by rw [cfPairSize_eq]; omega)
    (.inr (.inl ⟨rfl, rfl, rfl⟩))

theorem isMarkerWitness_canonPairMark3 (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (p : ℕ) :
    IsMarkerWitness (cfGraphConfig n hn c) (n + 2)
      (cfVertexEquiv n hn (pairMark3Att n hn c p)) (canonPairMark3List n hn p) :=
  isMarkerWitness_canonPairMark_helper n hn c p (3 * n + 2) (n + 2) _ (by omega)
    (by rw [cfPairSize_eq]; split_ifs <;> omega) (by rw [cfPairSize_eq]; omega)
    (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))

theorem isMarkerWitness_canonPairMark4 (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (p : ℕ) :
    IsMarkerWitness (cfGraphConfig n hn c) (n + 2)
      (cfVertexEquiv n hn (pairMark4Att n hn c p)) (canonPairMark4List n hn p) :=
  isMarkerWitness_canonPairMark_helper n hn c p (4 * n + 4) (n + 2) _ (by omega)
    (by rw [cfPairSize_eq]; split_ifs <;> omega) (by rw [cfPairSize_eq]; omega)
    (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))

/-- Helper: given an `IsMarkerCycleOf` characterization of the `m`-cycle extracted from an
`IsMarkerWitness`, the attachment vertex `a` and full witness list `ws` are uniquely forced. -/
private theorem marker_witness_eq_of_isMarkerCycleOf {n m m' : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (c : RelationalConfiguration Language.graph ℕ)
    {att : CFVertex n} {emb : Fin m' → CFVertex n}
    (hcut : ∀ i : Fin m', ∀ y : CFVertex n,
      cfVertexAdj n c (emb i) y = true →
      y = att ∨ ∃ j : Fin m', y = emb j)
    (hadj_f : ∀ i j : Fin m', cfVertexAdj n c (emb i) (emb j) = rmLocalAdj m' i.1 j.1)
    {a : ℕ} {ws : List ℕ} (hw : IsMarkerWitness (cfGraphConfig n hn c) m a ws)
    (hcyc : IsMarkerCycleOf m' att emb (fun i : Fin m =>
      (cfVertexEquiv n hn).symm (if i.1 = 0 then a else ws[i.1 - 1]'(by
        have := hw.1; have := i.2; omega)))) :
    m = m' ∧
    a = cfVertexEquiv n hn att ∧
    ws = List.ofFn (fun i : Fin m' => cfVertexEquiv n hn (emb i)) := by
  obtain ⟨hlen, hnd, _, _, _, hleaf, u₁, u₂, hne, hu1, hu2, ha1, ha2⟩ := hw
  obtain ⟨rfl, i₀, hi₀, hdir⟩ := hcyc
  let e := cfVertexEquiv n hn
  let w : Fin m → CFVertex n := fun i =>
    e.symm (if i.1 = 0 then a else ws[i.1 - 1]'(by have := i.2; omega))
  -- Every vertex of the cycle `{att} ∪ {emb r | r < m - 1}` lies in `e.symm '' (a :: ws)`.
  have hmem_cyc : ∀ r (hr : r < m - 1), e (emb ⟨r, by omega⟩) ∈ a :: ws := by
    intro r hr
    rcases hdir with hfwd | hrev
    · have hw' := hfwd r hr
      dsimp only [w] at hw'
      have h1 : e (emb ⟨r, by omega⟩) =
          (if (i₀.1 + r + 1) % m = 0 then a
           else ws[(i₀.1 + r + 1) % m - 1]'(by
             have := Nat.mod_lt (i₀.1 + r + 1) (by omega : 0 < m); omega)) := by
        rw [← hw', e.apply_symm_apply]
      rw [h1]; split_ifs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.getElem_mem _)
    · have hw' := hrev (m - 2 - r) (by omega)
      dsimp only [w] at hw'
      have hsub : m - 2 - (m - 2 - r) = r := by omega
      have h1 : e (emb ⟨r, by omega⟩) =
          (if (i₀.1 + (m - 2 - r) + 1) % m = 0 then a
           else ws[(i₀.1 + (m - 2 - r) + 1) % m - 1]'(by
             have := Nat.mod_lt (i₀.1 + (m - 2 - r) + 1) (by omega : 0 < m); omega)) := by
        have hfin : (⟨m - 2 - (m - 2 - r), by omega⟩ : Fin m) = ⟨r, by omega⟩ := Fin.ext hsub
        rw [hfin] at hw'
        rw [← hw', e.apply_symm_apply]
      rw [h1]; split_ifs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.getElem_mem _)
  have hatt_mem : e att ∈ a :: ws := by
    dsimp only [w] at hi₀
    have h1 : e att = if i₀.1 = 0 then a else ws[i₀.1 - 1]'(by have := i₀.2; omega) := by
      rw [← hi₀, e.apply_symm_apply]
    rw [h1]; split_ifs
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.getElem_mem _)
  -- Step 1: `i₀.1 = 0`, i.e., `e.symm a = att`! Otherwise `e.symm a = emb r` (`r < m - 1`),
  -- which has AT MOST 1 neighbor outside `a :: ws` (contradicting `u₁ ≠ u₂`).
  have hi0_zero : i₀.1 = 0 := by
    by_contra hi0_ne
    -- Find `r < m - 1` such that `w 0 = emb r`.
    have hex_r : ∃ r : ℕ, ∃ hr : r < m - 1, e.symm a = emb ⟨r, by omega⟩ := by
      have hk_lt : m - 1 - i₀.1 < m - 1 := by omega
      have hmod : (i₀.1 + (m - 1 - i₀.1) + 1) % m = 0 := by
        have := i₀.2; rw [show i₀.1 + (m - 1 - i₀.1) + 1 = m by omega, Nat.mod_self]
      rcases hdir with hfwd | hrev
      · refine ⟨m - 1 - i₀.1, hk_lt, ?_⟩
        have h1 := hfwd (m - 1 - i₀.1) hk_lt
        simpa [w, hmod] using h1
      · refine ⟨m - 2 - (m - 1 - i₀.1), by omega, ?_⟩
        have h1 := hrev (m - 1 - i₀.1) hk_lt
        simpa [w, hmod] using h1
    obtain ⟨r, hr, ha_emb⟩ := hex_r
    -- Every neighbor `u ∉ a :: ws` of `a` must satisfy `e.symm u = emb ⟨m - 1, _⟩`.
    have hnb_leaf : ∀ u, u ∉ a :: ws → (cfGraphConfig n hn c).eval (adjAtom a u) = true →
        e.symm u = emb ⟨m - 1, by omega⟩ := by
      intro u hu_nmem hadj
      rw [eval_adjAtom_cfGraphConfig, ha_emb] at hadj
      rcases hcut ⟨r, by omega⟩ (e.symm u) hadj with hatt_u | ⟨j, hj_u⟩
      · exact absurd (by rw [← e.apply_symm_apply u, hatt_u]; exact hatt_mem) hu_nmem
      · by_cases hj_lt : j.1 < m - 1
        · exact absurd (by rw [← e.apply_symm_apply u, hj_u]; exact hmem_cyc j.1 hj_lt) hu_nmem
        · have : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.2; omega)
          rwa [this] at hj_u
    have h1 := hnb_leaf u₁ hu1 ha1
    have h2 := hnb_leaf u₂ hu2 ha2
    exact hne (e.symm.injective (h1.trans h2.symm))
  have ha_eq : a = e att := by
    have h1 := hi₀; simp only [hi0_zero, ↓reduceIte] at h1
    rw [← e.apply_symm_apply a, h1]
  -- Step 2: `ws[0]` has a neighbor `ws[m - 1]` outside the cycle, forcing the forward orientation!
  have hleaf_nmem_cyc : ∀ r (hr : r < m - 1),
      ws[m - 1]'(by omega) ≠ e (emb ⟨r, by omega⟩) := by
    intro r hr heq
    have hmem_idx : ∀ s (hs : s < m - 1),
        e (emb ⟨s, by omega⟩) = ws[s]'(by omega) ∨
        e (emb ⟨s, by omega⟩) = ws[m - 2 - s]'(by omega) := by
      intro s hs
      rcases hdir with hfwd | hrev
      · left
        have h1 := hfwd s hs
        have hmod : (i₀.1 + s + 1) % m = s + 1 := by
          rw [hi0_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at h1
        rw [← h1, e.apply_symm_apply]
      · right
        have h1 := hrev (m - 2 - s) (by omega)
        have hmod : (i₀.1 + (m - 2 - s) + 1) % m = m - 1 - s := by
          rw [hi0_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        have hsub : m - 2 - (m - 2 - s) = s := by omega
        have hfin : (⟨m - 2 - (m - 2 - s), by omega⟩ : Fin m) = ⟨s, by omega⟩ := Fin.ext hsub
        rw [hfin] at h1
        simp only [hmod, show m - 1 - s ≠ 0 by omega, ↓reduceIte,
          show m - 1 - s - 1 = m - 2 - s by omega] at h1
        rw [← h1, e.apply_symm_apply]
    have hnd_ws : ws.Nodup := (List.nodup_cons.mp hnd).2
    rcases hmem_idx r hr with h | h
    · have := (List.nodup_iff_injective_getElem.mp hnd_ws)
        (a₁ := ⟨m - 1, by omega⟩) (a₂ := ⟨r, by omega⟩) (heq.trans h)
      have hv := congrArg Fin.val this; dsimp at hv; omega
    · have := (List.nodup_iff_injective_getElem.mp hnd_ws)
        (a₁ := ⟨m - 1, by omega⟩) (a₂ := ⟨m - 2 - r, by omega⟩) (heq.trans h)
      have hv := congrArg Fin.val this; dsimp at hv; omega
  have hleaf_ne_att : ws[m - 1]'(by omega) ≠ e att := by
    rw [← ha_eq]; intro h
    exact (List.nodup_cons.mp hnd).1 (h ▸ List.getElem_mem _)
  have hfwd_only : ∀ r (hr : r < m - 1),
      e.symm (ws[r]'(by omega)) = emb ⟨r, by omega⟩ := by
    rcases hdir with hfwd | hrev
    · intro r hr
      have h1 := hfwd r hr
      have hmod : (i₀.1 + r + 1) % m = r + 1 := by
        rw [hi0_zero, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      simpa [hmod] using h1
    · exfalso
      have h0 := hrev 0 (by omega)
      have hmod : (i₀.1 + 0 + 1) % m = 1 := by
        rw [hi0_zero]; exact Nat.mod_eq_of_lt (by omega)
      have hws0 : e.symm (ws[0]'(by omega)) = emb ⟨m - 2, by omega⟩ := by
        simpa [hmod] using h0
      have hl := hleaf (by omega) (by omega)
      rw [eval_adjAtom_cfGraphConfig, hws0] at hl
      rcases hcut ⟨m - 2, by omega⟩ _ hl with hatt_l | ⟨j, hj_l⟩
      · exact hleaf_ne_att (by rw [← e.apply_symm_apply (ws[m - 1]'(by omega)), hatt_l])
      · rw [hj_l, hadj_f] at hl
        simp only [rmLocalAdj_eq, rmLocalAdjDir_eq, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at hl
        have hj_lt : j.1 < m - 1 := by omega
        exact hleaf_nmem_cyc j.1 hj_lt (by rw [← e.apply_symm_apply (ws[m - 1]'(by omega)), hj_l])
  -- Step 3: `ws[m - 1]` must be `e (emb (m - 1))`.
  have hlast : e.symm (ws[m - 1]'(by omega)) = emb ⟨m - 1, by omega⟩ := by
    have hl := hleaf (by omega) (by omega)
    rw [eval_adjAtom_cfGraphConfig, hfwd_only 0 (by omega)] at hl
    rcases hcut ⟨0, by omega⟩ _ hl with hatt_l | ⟨j, hj_l⟩
    · exact absurd (by rw [← e.apply_symm_apply (ws[m - 1]'(by omega)), hatt_l]) hleaf_ne_att
    · by_cases hj_lt : j.1 < m - 1
      · exact absurd (by rw [← e.apply_symm_apply (ws[m - 1]'(by omega)), hj_l])
          (hleaf_nmem_cyc j.1 hj_lt)
      · have : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; have := j.2; omega)
        rwa [this] at hj_l
  refine ⟨rfl, ha_eq, ?_⟩
  apply List.ext_getElem (by simp [hlen])
  intro i hi _
  simp only [List.getElem_ofFn]
  by_cases hilt : i < m - 1
  · rw [← hfwd_only i hilt, e.apply_symm_apply]
  · have hi_eq : i = m - 1 := by omega
    subst hi_eq
    rw [← hlast, e.apply_symm_apply]

/-- Master classification of `IsMarkerWitness` on `cfGraphConfig n hn c` for `n ≤ m ≤ n + 2`. -/
theorem isMarkerWitness_cfGraphConfig_classify (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) {m a : ℕ} {ws : List ℕ}
    (hm_lo : n ≤ m) (hm_hi : m ≤ n + 2)
    (hw : IsMarkerWitness (cfGraphConfig n hn c) m a ws) :
    (m = n ∧ ∃ v, a = 3 * v ∧ ws = canonDomMarkList n hn v) ∨
    (m = n + 1 ∧ ∃ p,
      (a = cfVertexEquiv n hn (pairMark1Att n hn c p) ∧ ws = canonPairMark1List n hn p) ∨
      (a = cfVertexEquiv n hn (pairMark2Att n hn c p) ∧ ws = canonPairMark2List n hn p)) ∨
    (m = n + 2 ∧ ∃ p,
      (a = cfVertexEquiv n hn (pairMark3Att n hn c p) ∧ ws = canonPairMark3List n hn p) ∨
      (a = cfVertexEquiv n hn (pairMark4Att n hn c p) ∧ ws = canonPairMark4List n hn p)) := by
  have ⟨hlen, hnd, ha0, ham2, hstep, _, _⟩ := hw
  let e := cfVertexEquiv n hn
  let w : Fin m → CFVertex n := fun i =>
    e.symm (if i.1 = 0 then a else ws[i.1 - 1]'(by have := i.2; omega))
  have hinj : Function.Injective w := by
    intro i j hij
    have h1 := e.symm.injective hij
    rcases List.nodup_cons.mp hnd with ⟨ha_nmem, hnd_ws⟩
    by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
    · exact Fin.ext (by omega)
    · simp only [hi0, hj0, ↓reduceIte] at h1
      exact absurd (h1 ▸ List.getElem_mem _) ha_nmem
    · simp only [hi0, hj0, ↓reduceIte] at h1
      exact absurd (h1.symm ▸ List.getElem_mem _) ha_nmem
    · simp only [hi0, hj0, ↓reduceIte] at h1
      have hfin := (List.nodup_iff_injective_getElem.mp hnd_ws)
        (a₁ := ⟨i.1 - 1, by omega⟩) (a₂ := ⟨j.1 - 1, by omega⟩) h1
      have hv := congrArg Fin.val hfin; dsimp at hv
      exact Fin.ext (by omega)
  have hcyc_step : ∀ i : Fin m,
      cfVertexAdj n c (w i) (w ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) = true := by
    intro i
    dsimp only [w]
    by_cases hi0 : i.1 = 0
    · have hmod : (i.1 + 1) % m = 1 := by rw [hi0]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      simp only [hi0, ↓reduceIte, one_ne_zero, Nat.sub_self]
      simpa [e, eval_adjAtom_cfGraphConfig] using ha0 (by omega)
    · by_cases him1 : i.1 = m - 1
      · have hmod : (i.1 + 1) % m = 0 := by rw [him1, show m - 1 + 1 = m by omega, Nat.mod_self]
        rw [cfVertexAdj_symm]
        simp only [hmod, hi0, ↓reduceIte]
        simp only [him1, show m - 1 - 1 = m - 2 by omega]
        simpa [e, eval_adjAtom_cfGraphConfig] using ham2 (by omega)
      · have hmod : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod]
        simp only [hi0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        have h2 := hstep (i.1 - 1) (by omega) (by omega) (by omega)
        rw [eval_adjAtom_cfGraphConfig] at h2
        simpa [e, show i.1 - 1 + 1 = i.1 by omega] using h2
  have hpair_cut : ∀ (p off m' att : ℕ) (hatt : att < cfPairSize n) (hoff : off + m' ≤ cfPairSize n)
      (hspec :
        (off = n ∧ m' = n + 1 ∧ att = if symEdge c (pairU p) (pairV p) then 0 else 1) ∨
        (off = 2 * n + 1 ∧ m' = n + 1 ∧
          att = if symEdge c (pairU p) (pairV p) then n - 1 else n - 2) ∨
        (off = 3 * n + 2 ∧ m' = n + 2 ∧ att = if symEdge c (pairU p) (pairV p) then 1 else 0) ∨
        (off = 4 * n + 4 ∧ m' = n + 2 ∧
          att = if symEdge c (pairU p) (pairV p) then n - 2 else n - 1)),
      (∀ i : Fin m', ∀ y : CFVertex n,
        cfVertexAdj n c (.pairGad p ⟨off + i.1, by omega⟩) y = true →
        y = .pairGad p ⟨att, hatt⟩ ∨ ∃ j : Fin m', y = .pairGad p ⟨off + j.1, by omega⟩) ∧
      (∀ i j : Fin m',
        cfVertexAdj n c (.pairGad p ⟨off + i.1, by omega⟩) (.pairGad p ⟨off + j.1, by omega⟩) =
        rmLocalAdj m' i.1 j.1) := by
    intro p off m' att hatt hoff hspec
    obtain ⟨hcut_loc, _, hint_loc⟩ :=
      pairLocalAdj_marker_helper n hn (symEdge c (pairU p) (pairV p)) hspec
    constructor
    · intro i y hy
      cases y with
      | dom v =>
        simp only [cfVertexAdj_pairGad_dom, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at hy
        rcases hspec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          omega
      | domMark _ _ => simp [cfVertexAdj_pairGad_domMark] at hy
      | pairGad q k =>
        simp only [cfVertexAdj_pairGad_pairGad, Bool.and_eq_true, decide_eq_true_eq] at hy
        obtain ⟨rfl, hloc⟩ := hy
        by_cases hk : off ≤ k.1 ∧ k.1 < off + m'
        · right; exact ⟨⟨k.1 - off, by omega⟩, by congr 1; apply Fin.ext; dsimp; omega⟩
        · left; congr 1; exact Fin.ext (hcut_loc i.1 i.2 k.1 (by omega) hloc)
    · intro i j
      simpa [cfVertexAdj_pairGad_pairGad] using hint_loc i.1 i.2 j.1 j.2
  have hcl := cfGraph_cycle_in_marker n hn c (by omega) hm_hi w hinj hcyc_step
  rcases hcl with ⟨v, hv⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩ | ⟨p, hp⟩
  · have ⟨hm_eq, ha_eq, hws_eq⟩ := marker_witness_eq_of_isMarkerCycleOf hn (by omega) c
      (fun i y hy => by
        cases y with
        | dom u =>
          simp only [cfVertexAdj_domMark_dom, Bool.and_eq_true, decide_eq_true_eq] at hy
          exact .inl (congrArg CFVertex.dom hy.1)
        | domMark u j =>
          simp only [cfVertexAdj_domMark_domMark, Bool.and_eq_true, decide_eq_true_eq] at hy
          exact .inr ⟨j, by rw [hy.1]⟩
        | pairGad _ _ => simp [cfVertexAdj_domMark_pairGad] at hy)
      (fun _ _ => by simp [cfVertexAdj_domMark_domMark]) hw hv
    exact .inl ⟨hm_eq, v, ha_eq, hws_eq⟩
  · obtain ⟨hcut, hloc⟩ := hpair_cut p n (n + 1) _ (by rw [cfPairSize_eq]; split_ifs <;> omega)
      (by rw [cfPairSize_eq]; omega) (.inl ⟨rfl, rfl, rfl⟩)
    have ⟨hm_eq, ha_eq, hws_eq⟩ := marker_witness_eq_of_isMarkerCycleOf hn (by omega) c
      hcut hloc hw hp
    exact .inr (.inl ⟨hm_eq, p, .inl ⟨ha_eq, hws_eq⟩⟩)
  · obtain ⟨hcut, hloc⟩ := hpair_cut p (2 * n + 1) (n + 1) _
      (by rw [cfPairSize_eq]; split_ifs <;> omega) (by rw [cfPairSize_eq]; omega)
      (.inr (.inl ⟨rfl, rfl, rfl⟩))
    have ⟨hm_eq, ha_eq, hws_eq⟩ := marker_witness_eq_of_isMarkerCycleOf hn (by omega) c
      hcut hloc hw hp
    exact .inr (.inl ⟨hm_eq, p, .inr ⟨ha_eq, hws_eq⟩⟩)
  · obtain ⟨hcut, hloc⟩ := hpair_cut p (3 * n + 2) (n + 2) _
      (by rw [cfPairSize_eq]; split_ifs <;> omega) (by rw [cfPairSize_eq]; omega)
      (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))
    have ⟨hm_eq, ha_eq, hws_eq⟩ := marker_witness_eq_of_isMarkerCycleOf hn (by omega) c
      hcut hloc hw hp
    exact .inr (.inr ⟨hm_eq, p, .inl ⟨ha_eq, hws_eq⟩⟩)
  · obtain ⟨hcut, hloc⟩ := hpair_cut p (4 * n + 4) (n + 2) _
      (by rw [cfPairSize_eq]; split_ifs <;> omega) (by rw [cfPairSize_eq]; omega)
      (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))
    have ⟨hm_eq, ha_eq, hws_eq⟩ := marker_witness_eq_of_isMarkerCycleOf hn (by omega) c
      hcut hloc hw hp
    exact .inr (.inr ⟨hm_eq, p, .inr ⟨ha_eq, hws_eq⟩⟩)

theorem isMarkerWitness_dom_unique (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (v : ℕ) (ws : List ℕ)
    (hw : IsMarkerWitness (cfGraphConfig n hn c) n (3 * v) ws) :
    ws = canonDomMarkList n hn v := by
  rcases isMarkerWitness_cfGraphConfig_classify n hn c le_rfl (by omega) hw with
    ⟨_, u, huv, hws⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · have : v = u := by omega
    subst this; exact hws
  · omega
  · omega

theorem isMarkerWitness_pairMark1_unique (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (p : ℕ) (ws : List ℕ)
    (hw : IsMarkerWitness (cfGraphConfig n hn c) (n + 1)
      (cfVertexEquiv n hn (pairMark1Att n hn c p)) ws) :
    ws = canonPairMark1List n hn p := by
  rcases isMarkerWitness_cfGraphConfig_classify n hn c (by omega) (by omega) hw with
    ⟨h, _⟩ | ⟨_, q, ⟨ha, hws⟩ | ⟨ha, hws⟩⟩ | ⟨h, _⟩
  · omega
  · have hinj := (cfVertexEquiv n hn).injective ha
    rw [pairMark1Att_eq, pairMark1Att_eq] at hinj
    injection hinj with hpq _; subst hpq; exact hws
  · exfalso
    have hinj := (cfVertexEquiv n hn).injective ha
    rw [pairMark1Att_eq, pairMark2Att_eq] at hinj
    injection hinj with hpq hfin; subst hpq
    have hv := congrArg Fin.val hfin; dsimp at hv
    split_ifs at hv <;> omega
  · omega

theorem isMarkerWitness_pairMark2_unique (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (p : ℕ) (ws : List ℕ)
    (hw : IsMarkerWitness (cfGraphConfig n hn c) (n + 1)
      (cfVertexEquiv n hn (pairMark2Att n hn c p)) ws) :
    ws = canonPairMark2List n hn p := by
  rcases isMarkerWitness_cfGraphConfig_classify n hn c (by omega) (by omega) hw with
    ⟨h, _⟩ | ⟨_, q, ⟨ha, hws⟩ | ⟨ha, hws⟩⟩ | ⟨h, _⟩
  · omega
  · exfalso
    have hinj := (cfVertexEquiv n hn).injective ha
    rw [pairMark2Att_eq, pairMark1Att_eq] at hinj
    injection hinj with hpq hfin; subst hpq
    have hv := congrArg Fin.val hfin; dsimp at hv
    split_ifs at hv <;> omega
  · have hinj := (cfVertexEquiv n hn).injective ha
    rw [pairMark2Att_eq, pairMark2Att_eq] at hinj
    injection hinj with hpq _; subst hpq; exact hws
  · omega

theorem isMarkerWitness_pairMark3_unique (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (p : ℕ) (ws : List ℕ)
    (hw : IsMarkerWitness (cfGraphConfig n hn c) (n + 2)
      (cfVertexEquiv n hn (pairMark3Att n hn c p)) ws) :
    ws = canonPairMark3List n hn p := by
  rcases isMarkerWitness_cfGraphConfig_classify n hn c (by omega) (by omega) hw with
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, q, ⟨ha, hws⟩ | ⟨ha, hws⟩⟩
  · omega
  · omega
  · have hinj := (cfVertexEquiv n hn).injective ha
    rw [pairMark3Att_eq, pairMark3Att_eq] at hinj
    injection hinj with hpq _; subst hpq; exact hws
  · exfalso
    have hinj := (cfVertexEquiv n hn).injective ha
    rw [pairMark3Att_eq, pairMark4Att_eq] at hinj
    injection hinj with hpq hfin; subst hpq
    have hv := congrArg Fin.val hfin; dsimp at hv
    split_ifs at hv <;> omega

theorem isMarkerWitness_pairMark4_unique (n : ℕ) (hn : 4 ≤ n)
    (c : RelationalConfiguration Language.graph ℕ) (p : ℕ) (ws : List ℕ)
    (hw : IsMarkerWitness (cfGraphConfig n hn c) (n + 2)
      (cfVertexEquiv n hn (pairMark4Att n hn c p)) ws) :
    ws = canonPairMark4List n hn p := by
  rcases isMarkerWitness_cfGraphConfig_classify n hn c (by omega) (by omega) hw with
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, q, ⟨ha, hws⟩ | ⟨ha, hws⟩⟩
  · omega
  · omega
  · exfalso
    have hinj := (cfVertexEquiv n hn).injective ha
    rw [pairMark4Att_eq, pairMark3Att_eq] at hinj
    injection hinj with hpq hfin; subst hpq
    have hv := congrArg Fin.val hfin; dsimp at hv
    split_ifs at hv <;> omega
  · have hinj := (cfVertexEquiv n hn).injective ha
    rw [pairMark4Att_eq, pairMark4Att_eq] at hinj
    injection hinj with hpq _; subst hpq; exact hws

end CycleFreeWitnesses

end Papers.arxiv_2512_09832
