module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.Defs
public import Papers.arxiv_2501_01599.Tools
public import Papers.arxiv_2501_01599.MonotoneFibers
public import Papers.arxiv_2501_01599.WindReverse
public import Mathlib.Tactic.Ring

import Mathlib.Tactic.IntervalCases

/-!
# Section 3 Shift Up Edge and Monotone Push-Down Helpers

This helper module provides:
- `shiftUpEdge`: shifting any `α : SelectionSubword x y 1 i` right past an eligible `b > α (n - 1)`
  produces a one-step up edge into `Mon_1(C, D; i + 1)`,
- `reflTransGen_wind1_of_up`: lifts `ReflTransGen IsUpEdge` paths to wind-`1` paths when the
  target cycle `D` is strongly non-contractible,
- `monotonePushDown`: dual of `corollary_2_3_uptomono2`, reaching any `ψ ∈ Hom_1(C, D)` from an
  increasing wind-`1` homomorphism `ψ₀` by wind-`1` up edges,
strictly inside `namespace Papers.arxiv_2501_01599`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Finset Function Relation

/-- General inter-fiber shift up edge: for any `α : SelectionSubword x y 1 i` and any `b < m`
with `(α (n - 1)).val < b` and `(y i).leStar (x b)`, shifting `α` right by `1` to
`(α 1, ..., α (n-1), b)` gives a one-step up edge into `Mon_1(C, D; i + 1)`. -/
theorem shiftUpEdge {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym} (i : ZMod n)
    (α : SelectionSubword x y 1 i) (b : ℕ) (hb_lt : b < m)
    (hb_gt : (α.1 ⟨1 * n - 1, by omega⟩).val < b)
    (hb_match : (y i).leStar (x (b : ZMod m))) :
    ∃ α' : SelectionSubword x y 1 (i + 1),
      (∀ t : Fin (1 * n), α'.1 t =
        if ht : t.val + 1 < 1 * n then α.1 ⟨t.val + 1, ht⟩ else ⟨b, hb_lt⟩) ∧
      IsOneStepUpEdge (homOfSelection hm hn (le_refl 1) i α)
        (homOfSelection hm hn (le_refl 1) (i + 1) α') := by
  classical
  have h1n_pos : 0 < 1 * n := by omega
  let f' : Fin (1 * n) → Fin m := fun t ↦
    if ht : t.val + 1 < 1 * n then α.1 ⟨t.val + 1, ht⟩ else ⟨b, hb_lt⟩
  have hf'_sm : StrictMono f' := by
    intro u v huv
    have huv' : u.val < v.val := huv
    simp only [f']
    split_ifs with hu hv hv
    · exact α.1.strictMono (Fin.lt_def.mpr (by change u.val + 1 < v.val + 1; omega))
    · have hle_last : (α.1 ⟨u.val + 1, hu⟩).val ≤ (α.1 ⟨1 * n - 1, by omega⟩).val := by
        by_cases hu_eq : u.val + 1 = 1 * n - 1
        · have heq : (⟨u.val + 1, hu⟩ : Fin (1 * n)) = ⟨1 * n - 1, by omega⟩ := Fin.ext hu_eq
          rw [heq]
        · exact le_of_lt (Fin.lt_def.mp (α.1.strictMono (Fin.lt_def.mpr (by dsimp; omega))))
      exact Fin.lt_def.mpr (by dsimp; omega)
    · omega
    · have hu' := u.isLt; have hv' := v.isLt; omega
  let α' : SelectionSubword x y 1 (i + 1) :=
    ⟨OrderEmbedding.ofStrictMono f' hf'_sm, fun t ↦ by
      change (repeatStr 1 (shiftStr (i + 1) y) t).leStar (x ((f' t).val : ZMod m))
      rw [repeatStr_apply, shiftStr_apply]
      simp only [f']
      split_ifs with ht
      · have hα := α.2 ⟨t.val + 1, ht⟩
        rw [repeatStr_apply, shiftStr_apply] at hα
        convert hα using 2
        push_cast; ring
      · have ht_eq : t.val = 1 * n - 1 := by have := t.isLt; omega
        have hmod : i + 1 + (t.val : ZMod n) = i := by
          rw [ht_eq]
          have h1n : ((1 * n - 1 : ℕ) : ZMod n) + 1 = ((1 * n : ℕ) : ZMod n) := by
            have h1n' : (1 * n - 1) + 1 = 1 * n := by omega
            calc ((1 * n - 1 : ℕ) : ZMod n) + 1
                = ((1 * n - 1 + 1 : ℕ) : ZMod n) := by push_cast; ring
              _ = ((1 * n : ℕ) : ZMod n) := by rw [h1n']
          calc i + 1 + ((1 * n - 1 : ℕ) : ZMod n)
              = i + (((1 * n - 1 : ℕ) : ZMod n) + 1) := by ring
            _ = i + ((1 * n : ℕ) : ZMod n) := by rw [h1n]
            _ = i := by simp
        rw [hmod]; exact hb_match⟩
  let Φ := homOfSelection hm hn (le_refl 1) i α
  let φ' := homOfSelection hm hn (le_refl 1) (i + 1) α'
  let a0 := (α.1 ⟨0, h1n_pos⟩).val
  let len := (m - 1 - b) + (a0 + 1)
  have ha0_lt_b : a0 < b := by
    have hle_last : a0 ≤ (α.1 ⟨1 * n - 1, by omega⟩).val := by
      by_cases h1 : 1 * n - 1 = 0
      · have heq0 : (⟨1 * n - 1, by omega⟩ : Fin (1 * n)) = ⟨0, h1n_pos⟩ := Fin.ext h1
        rw [heq0]
      · exact le_of_lt (Fin.lt_def.mp (α.1.strictMono (Fin.lt_def.mpr (by
          change 0 < 1 * n - 1; omega))))
    omega
  have hlen1 : 1 ≤ len := by omega
  have hlenm : len ≤ m := by omega
  have h_card_diff : ∀ u : ZMod m,
      (u.val ≤ a0 → (Finset.univ.filter fun t : Fin (1 * n) ↦ (α.1 t).val < u.val).card = 0 ∧
        (Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val).card = 0) ∧
      (a0 < u.val ∧ u.val ≤ b →
        (Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val).card + 1 =
        (Finset.univ.filter fun t : Fin (1 * n) ↦ (α.1 t).val < u.val).card) ∧
      (b < u.val → (Finset.univ.filter fun t : Fin (1 * n) ↦ (α.1 t).val < u.val).card = 1 * n ∧
        (Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val).card = 1 * n) := by
    intro u
    refine ⟨fun hu ↦ ⟨?_, ?_⟩, fun hu ↦ ?_, fun hu ↦ ⟨?_, ?_⟩⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _
      have h0 : a0 ≤ (α.1 t).val := by
        rcases eq_or_lt_of_le (Nat.zero_le t.val) with ht0 | ht_pos
        · have : t = ⟨0, h1n_pos⟩ := Fin.ext ht0.symm; rw [this]
        · exact le_of_lt (Fin.lt_def.mp (α.1.strictMono (Fin.lt_def.mpr ht_pos)))
      omega
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _
      change ¬ (f' t).val < u.val
      simp only [f']
      split_ifs with ht
      · have h0 : a0 < (α.1 ⟨t.val + 1, ht⟩).val :=
          Fin.lt_def.mp (α.1.strictMono (Fin.lt_def.mpr (by change 0 < t.val + 1; omega)))
        omega
      · change ¬ b < u.val; omega
    · let S_M := Finset.univ.filter fun t : Fin (1 * n) ↦ (α.1 t).val < u.val
      let S' := Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val
      have h0_mem : (⟨0, h1n_pos⟩ : Fin (1 * n)) ∈ S_M := by
        simp only [S_M, Finset.mem_filter, Finset.mem_univ, true_and]; exact hu.1
      have hlt_of_mem_S' : ∀ t ∈ S', t.val + 1 < 1 * n := by
        intro t ht
        simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at ht
        change (f' t).val < u.val at ht; simp only [f'] at ht
        split_ifs at ht with ht1
        · exact ht1
        · exfalso; change b < u.val at ht; omega
      have hcard_bij : S'.card = (S_M.erase ⟨0, h1n_pos⟩).card := by
        refine Finset.card_bij (fun t _ ↦ if ht : t.val + 1 < 1 * n then
            ⟨t.val + 1, ht⟩ else ⟨0, h1n_pos⟩) ?_ ?_ ?_
        · intro t ht
          have ht1 := hlt_of_mem_S' t ht
          simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at ht
          change (f' t).val < u.val at ht; simp only [f', ht1, ↓reduceDIte] at ht
          simp only [ht1, ↓reduceDIte]; rw [Finset.mem_erase]
          refine ⟨Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
          simpa [S_M] using ht
        · intro t₁ ht₁ t₂ ht₂ hEq
          have h1 := hlt_of_mem_S' t₁ ht₁; have h2 := hlt_of_mem_S' t₂ ht₂
          simp only [h1, h2, ↓reduceDIte] at hEq
          exact Fin.ext (by have := congrArg Fin.val hEq; dsimp at this; omega)
        · intro s hs
          rw [Finset.mem_erase] at hs
          have hs_pos : 0 < s.val := by
            rcases Nat.eq_zero_or_pos s.val with h0 | hpos
            · exact absurd (Fin.ext h0) hs.1
            · exact hpos
          have hs_mem : (α.1 s).val < u.val := by simpa [S_M] using hs.2
          have ht1 : (⟨s.val - 1, by omega⟩ : Fin (1 * n)).val + 1 < 1 * n := by dsimp; omega
          refine ⟨⟨s.val - 1, by omega⟩, ?_, ?_⟩
          · simp only [S', Finset.mem_filter, Finset.mem_univ, true_and]
            change (f' ⟨s.val - 1, by omega⟩).val < u.val; simp only [f', ht1, ↓reduceDIte]
            have hmk : (⟨(⟨s.val - 1, by omega⟩ : Fin (1 * n)).val + 1, ht1⟩ : Fin (1 * n)) =
                s := by ext; dsimp; omega
            rwa [hmk]
          · simp only [ht1, ↓reduceDIte]; ext; dsimp; omega
      rw [hcard_bij, Finset.card_erase_add_one h0_mem]
    · have huniv : (Finset.univ.filter fun t : Fin (1 * n) ↦ (α.1 t).val < u.val) =
          Finset.univ := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hle_last : (α.1 t).val ≤ (α.1 ⟨1 * n - 1, by omega⟩).val := by
          by_cases ht : t.val = 1 * n - 1
          · have heq : t = ⟨1 * n - 1, by omega⟩ := Fin.ext ht
            rw [heq]
          · exact le_of_lt (Fin.lt_def.mp (α.1.strictMono (Fin.lt_def.mpr (by dsimp; omega))))
        omega
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · have huniv : (Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val) =
          Finset.univ := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        change (f' t).val < u.val; simp only [f']
        split_ifs with ht
        · have hle_last : (α.1 ⟨t.val + 1, ht⟩).val ≤ (α.1 ⟨1 * n - 1, by omega⟩).val := by
            by_cases h1 : t.val + 1 = 1 * n - 1
            · have heq : (⟨t.val + 1, ht⟩ : Fin (1 * n)) = ⟨1 * n - 1, by omega⟩ := Fin.ext h1
              rw [heq]
            · exact le_of_lt (Fin.lt_def.mp (α.1.strictMono (Fin.lt_def.mpr (by dsimp; omega))))
          omega
        · exact hu
      rw [huniv, Finset.card_univ, Fintype.card_fin]
  have h_in : ∀ k < len,
      Φ ((b + 1 + k : ℕ) : ZMod m) = i ∧ φ' ((b + 1 + k : ℕ) : ZMod m) = i + 1 := by
    intro k hk
    let u : ZMod m := ((b + 1 + k : ℕ) : ZMod m)
    by_cases hk1 : b + 1 + k < m
    · have hu_gt : b < u.val := by
        have : u.val = b + 1 + k := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk1]
        omega
      have hM := (h_card_diff u).2.2 hu_gt
      have hzero1n : ((1 * n : ℕ) : ZMod n) = 0 := by simp
      constructor
      · change i + ((Finset.univ.filter fun t : Fin (1 * n) ↦
          (α.1 t).val < u.val).card : ZMod n) = i
        rw [hM.1, hzero1n, add_zero]
      · change (i + 1) + ((Finset.univ.filter fun t : Fin (1 * n) ↦
          (α'.1 t).val < u.val).card : ZMod n) = i + 1
        rw [hM.2, hzero1n, add_zero]
    · have hge_m : m ≤ b + 1 + k := by omega
      let k' := b + 1 + k - m
      have hk'_le : k' ≤ a0 := by omega
      have hk'_lt : k' < m := by omega
      have hu_eq : u = (k' : ZMod m) := by
        have hadd : b + 1 + k = m + k' := by omega
        calc u = ((b + 1 + k : ℕ) : ZMod m) := rfl
          _ = ((m + k' : ℕ) : ZMod m) := by rw [hadd]
          _ = (k' : ZMod m) := by push_cast; simp
      have hu_le : u.val ≤ a0 := by
        rw [hu_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hk'_lt]; exact hk'_le
      have hM := (h_card_diff u).1 hu_le
      constructor
      · change i + ((Finset.univ.filter fun t : Fin (1 * n) ↦
          (α.1 t).val < u.val).card : ZMod n) = i
        rw [hM.1, Nat.cast_zero, add_zero]
      · change (i + 1) + ((Finset.univ.filter fun t : Fin (1 * n) ↦
          (α'.1 t).val < u.val).card : ZMod n) = i + 1
        rw [hM.2, Nat.cast_zero, add_zero]
  have h_out : ∀ u : ZMod m,
      (¬ ∃ k < len, u = ((b + 1 : ℕ) : ZMod m) + (k : ZMod m)) → φ' u = Φ u := by
    intro u hnot
    have hu_mid : a0 < u.val ∧ u.val ≤ b := by
      constructor
      · by_contra hle; push Not at hle; apply hnot
        refine ⟨(m - 1 - b) + u.val, by omega, ?_⟩
        have hsum : (b + 1) + ((m - 1 - b) + u.val) = m + u.val := by omega
        calc u = (u.val : ZMod m) := (ZMod.natCast_zmod_val u).symm
          _ = ((m + u.val : ℕ) : ZMod m) := by push_cast; simp
          _ = (((b + 1) + ((m - 1 - b) + u.val) : ℕ) : ZMod m) := by rw [← hsum]
          _ = ((b + 1 : ℕ) : ZMod m) + (((m - 1 - b) + u.val : ℕ) : ZMod m) := by
            push_cast; ring
      · by_contra hgt; push Not at hgt; apply hnot
        have hu_lt : u.val < m := ZMod.val_lt u
        refine ⟨u.val - (b + 1), by omega, ?_⟩
        have hsum : (b + 1) + (u.val - (b + 1)) = u.val := by omega
        calc u = (u.val : ZMod m) := (ZMod.natCast_zmod_val u).symm
          _ = (((b + 1) + (u.val - (b + 1)) : ℕ) : ZMod m) := by rw [hsum]
          _ = ((b + 1 : ℕ) : ZMod m) + ((u.val - (b + 1) : ℕ) : ZMod m) := by push_cast; ring
    have hcard := (h_card_diff u).2.1 hu_mid
    simp only [φ', Φ, homOfSelection_apply]
    calc (i + 1) + ((Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val).card : ZMod n)
        = i + (((Finset.univ.filter fun t : Fin (1 * n) ↦ (α'.1 t).val < u.val).card + 1 : ℕ) :
            ZMod n) := by push_cast; ring
      _ = i + ((Finset.univ.filter fun t : Fin (1 * n) ↦ (α.1 t).val < u.val).card : ZMod n) := by
          rw [hcard]
  exact ⟨α', fun _ ↦ rfl, lemma_2_1_pushup (by omega) (by omega) Φ φ' (b + 1) len hlen1 hlenm i
    (fun k hk ↦ (h_in k hk).1) (fun k hk ↦ (h_in k hk).2) h_out⟩

/-- Lift a `ReflTransGen IsUpEdge` path starting at a wind-`1` map to track `homWind = 1` at
every intermediate vertex (under strong non-contractibility `hnc`). -/
theorem reflTransGen_wind1_of_up {m n : ℕ} [NeZero m] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {a b : (reflexiveCycle m x).Hom (reflexiveCycle n y)}
    (hpath : Relation.ReflTransGen IsUpEdge a b) (ha : homWind a = 1) :
    Relation.ReflTransGen (fun p q ↦ homWind p = 1 ∧ homWind q = 1 ∧ IsUpEdge p q) a b := by
  induction hpath with
  | refl => exact .refl
  | @tail u v _ huv ih =>
    have hu : homWind u = 1 := by
      clear ih huv
      induction ‹Relation.ReflTransGen IsUpEdge a u› with
      | refl => exact ha
      | @tail p q _ hpq ihp =>
        rcases hpq.1.2 with hadj | hadj
        · rw [homWind_eq_of_adj hn hnc hadj]; exact ihp
        · rw [← homWind_eq_of_adj hn hnc hadj]; exact ihp
    have hv : homWind v = 1 := by
      rcases huv.1.2 with hadj | hadj
      · rw [homWind_eq_of_adj hn hnc hadj]; exact hu
      · rw [← homWind_eq_of_adj hn hnc hadj]; exact hu
    exact .tail ih ⟨hu, hv, huv⟩

private lemma reflTransGen_rev_wind1 {m n : ℕ} [NeZero m] [NeZero n] (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    {a b : (reflexiveCycle m (revStr x)).Hom (reflexiveCycle n (revStr y))}
    (hpath : Relation.ReflTransGen IsUpEdge a b) (ha : homWind a = 1) :
    Relation.ReflTransGen (fun p q ↦ homWind p = 1 ∧ homWind q = 1 ∧ IsUpEdge p q)
      (revCodomainBackHom (revDomainBackHom b))
      (revCodomainBackHom (revDomainBackHom a)) := by
  have hnc_rev : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, revStr y j = .fwd) ∨ (∀ j, revStr y j = .bwd))) :=
    (revStr_strongNC_iff y).mpr hnc
  have h1 := reflTransGen_wind1_of_up hn hnc_rev hpath ha
  clear hpath ha
  induction h1 with
  | refl => exact .refl
  | @tail u v _ huv ih =>
    have hw_u : homWind (revCodomainBackHom (revDomainBackHom u)) = 1 := by
      rw [homWind_revCodomainBackHom hn, homWind_revDomainBackHom hn, huv.1, neg_neg]
    have hw_v : homWind (revCodomainBackHom (revDomainBackHom v)) = 1 := by
      rw [homWind_revCodomainBackHom hn, homWind_revDomainBackHom hn, huv.2.1, neg_neg]
    have hup' := isUpEdge_revCodomainBackHom (isUpEdge_revDomainBackHom huv.2.2)
    exact .head ⟨hw_v, hw_u, hup'⟩ ih

/-- Dual of `corollary_2_3_uptomono2`: every `ψ ∈ Hom_1(C, D)` is reachable via a path of
`IsUpEdge`s of wind `1` from some increasing wind-`1` homomorphism `ψ₀`. -/
theorem monotonePushDown {m n : ℕ} [NeZero m] [NeZero n] (hm : 3 ≤ m) (hn : 3 ≤ n)
    {x : ZMod m → OrientationSym} {y : ZMod n → OrientationSym}
    (hnc : 4 ≤ n ∨ (n = 3 ∧ ((∀ j, y j = .fwd) ∨ (∀ j, y j = .bwd))))
    (ψ : (reflexiveCycle m x).Hom (reflexiveCycle n y)) (hw : homWind ψ = 1) :
    ∃ ψ₀ : (reflexiveCycle m x).Hom (reflexiveCycle n y),
      IsIncreasingHom ψ₀ ∧ homWind ψ₀ = 1 ∧
      Relation.ReflTransGen (fun a b ↦ homWind a = 1 ∧ homWind b = 1 ∧ IsUpEdge a b) ψ₀ ψ := by
  let ψrev : (reflexiveCycle m (revStr x)).Hom (reflexiveCycle n (revStr y)) :=
    revDomainHom (revCodomainHom ψ)
  have hwrev : homWind ψrev = 1 := by
    dsimp only [ψrev]
    rw [homWind_revDomainHom hn, homWind_revCodomainHom hn, hw, neg_neg]
  obtain ⟨χ', hpath, hinc_eq, _, hinc', _⟩ := corollary_2_3_uptomono2 hm hn ψrev (by omega)
  have hχ'_inc := hinc' (by omega)
  have hχ'_w : homWind χ' = 1 := by
    rw [homWind_def, hinc_eq, ← homWind_def, hwrev]
  let ψ₀ : (reflexiveCycle m x).Hom (reflexiveCycle n y) :=
    revCodomainBackHom (revDomainBackHom χ')
  have hψ₀_w : homWind ψ₀ = 1 := by
    dsimp only [ψ₀]
    rw [homWind_revCodomainBackHom hn, homWind_revDomainBackHom hn, hχ'_w, neg_neg]
  have hψ₀_inc : IsIncreasingHom ψ₀ := by
    have hstep_rev : ∀ u : ZMod m, ψ₀ (u + 1) = ψ₀ u ∨ ψ₀ (u + 1) = ψ₀ u + 1 := by
      intro u
      have heq : -(u + 1) + 1 = -u := by ring
      have hst : χ' (-u) = χ' (-(u + 1)) ∨ χ' (-u) = χ' (-(u + 1)) + 1 := by
        rcases hχ'_inc.1 (-(u + 1)) with h1 | h0
        · exact .inr (by have :=
          succ_of_cycleStepSign_eq_one hn χ' (-(u + 1)) h1; rwa [heq] at this)
        · exact .inl (by have := eq_of_cycleStepSign_eq_zero hn χ' (-(u + 1)) h0; rwa [heq] at this)
      rcases hst with h0 | h1
      · left; change -(χ' (-(u + 1))) = -(χ' (-u)); rw [h0]
      · right; change -(χ' (-(u + 1))) = -(χ' (-u)) + 1; rw [h1]; ring
    refine ⟨fun u ↦ ?_, ?_⟩
    · rcases hstep_rev u with h0 | h1
      · right; rw [h0, cycleStepSign_self hn]
      · left; rw [h1, cycleStepSign_succ]
    · obtain ⟨j, hj⟩ := hχ'_inc.2
      have hsucc := succ_of_cycleStepSign_eq_one hn χ' j hj
      refine ⟨-(j + 1), ?_⟩
      have hadd : -(j + 1) + 1 = -j := by ring
      have hst : ψ₀ (-(j + 1) + 1) = ψ₀ (-(j + 1)) + 1 := by
        change -(χ' (-(-(j + 1) + 1))) = -(χ' (-(-(j + 1)))) + 1
        rw [hadd, neg_neg, neg_neg, hsucc]
        ring
      rw [hst, cycleStepSign_succ]
  have hback : revCodomainBackHom (revDomainBackHom ψrev) = ψ :=
    RelHom.ext fun u ↦ by
      simp only [ψrev, revCodomainBackHom_apply, revDomainBackHom_apply,
        revDomainHom_apply, revCodomainHom_apply, neg_neg]
  have hreach := reflTransGen_rev_wind1 hn hnc hpath hwrev
  rw [hback] at hreach
  exact ⟨ψ₀, hψ₀_inc, hψ₀_w, hreach⟩

end Papers.arxiv_2501_01599
