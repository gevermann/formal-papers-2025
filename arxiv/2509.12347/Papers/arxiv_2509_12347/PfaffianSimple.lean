module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyan Akmal, Tomohiro Koana, "Graph
   Coloring Below Guarantees via Co-Triangle Packing", arXiv:2509.12347,
   https://arxiv.org/abs/2509.12347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12347.PfaffianDP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simple Alternating Clow Sequences and Perfect Matchings

This module establishes the weight-preserving bijection between simple valid alternating clow
sequences (`(clowSeqsFinset m).filter IsSimpleClowSeq`) and `TauCeti.PerfectMatching (Fin (2 * m))`,
proving `sum_simple_clowSeq_eq_pfaffianEven`.
-/

public section

namespace Papers.arxiv_2509_12347

open Finset TauCeti

/-! ### Simple clow sequences and bijection with `PerfectMatching (Fin (2 * m))` -/

/-- Cyclic shift on a contiguous interval `[a .. a + len - 1]` of `Fin N`. -/
private def finShift {N : ℕ} (a len : ℕ) (hlen : 1 ≤ len) (hbound : a + len ≤ N) :
    Equiv.Perm (Fin N) where
  toFun x :=
    if h1 : a ≤ x.val ∧ x.val < a + len then
      if h2 : x.val + 1 < a + len then ⟨x.val + 1, by omega⟩ else ⟨a, by omega⟩
    else x
  invFun x :=
    if h1 : a ≤ x.val ∧ x.val < a + len then
      if h2 : a < x.val then ⟨x.val - 1, by omega⟩ else ⟨a + len - 1, by omega⟩
    else x
  left_inv x := by
    have hx := x.isLt
    dsimp only
    by_cases h1 : a ≤ x.val ∧ x.val < a + len
    · by_cases h2 : x.val + 1 < a + len
      · have h3 : a ≤ x.val + 1 ∧ x.val + 1 < a + len := by omega
        have h4 : a < x.val + 1 := by omega
        rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left h4]
        ext; dsimp only; omega
      · have h3 : a ≤ a ∧ a < a + len := by omega
        have h4 : ¬ (a < a) := by omega
        rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left h3, dite_eq_right h4]
        ext; dsimp only; omega
    · rw [dite_eq_right h1, dite_eq_right h1]
  right_inv x := by
    have hx := x.isLt
    dsimp only
    by_cases h1 : a ≤ x.val ∧ x.val < a + len
    · by_cases h2 : a < x.val
      · have h3 : a ≤ x.val - 1 ∧ x.val - 1 < a + len := by omega
        have h4 : (x.val - 1) + 1 < a + len := by omega
        rw [dite_eq_left h1, dite_eq_left h2, dite_eq_left h3, dite_eq_left h4]
        ext; dsimp only; omega
      · have h3 : a ≤ a + len - 1 ∧ a + len - 1 < a + len := by omega
        have h4 : ¬ ((a + len - 1) + 1 < a + len) := by omega
        rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left h3, dite_eq_right h4]
        ext; dsimp only; omega
    · rw [dite_eq_right h1, dite_eq_right h1]

private lemma sign_finShift {N : ℕ} (a : ℕ) :
    ∀ (len : ℕ) (hlen : 1 ≤ len) (hbound : a + len ≤ N),
      Equiv.Perm.sign (finShift a len hlen hbound) = (-1 : ℤˣ) ^ (len - 1)
  | 0, hlen, _ => by omega
  | 1, _, hbound => by
    have h1 : finShift a 1 (by omega) hbound = 1 := by
      ext x
      simp only [finShift, Equiv.coe_fn_mk, Equiv.Perm.one_apply]
      by_cases h1 : a ≤ x.val ∧ x.val < a + 1
      · have h2 : ¬ (x.val + 1 < a + 1) := by omega
        rw [dite_eq_left h1, dite_eq_right h2]
        dsimp only; omega
      · rw [dite_eq_right h1]
    rw [h1, map_one]; rfl
  | len + 2, _, hbound => by
    let sw : Equiv.Perm (Fin N) := Equiv.swap ⟨a, by omega⟩ ⟨a + len + 1, by omega⟩
    have hmul : finShift a (len + 2) (by omega) hbound =
        sw * finShift a (len + 1) (by omega) (by omega) := by
      ext x
      simp only [Equiv.Perm.mul_apply, finShift, sw, Equiv.coe_fn_mk]
      by_cases hx1 : a ≤ x.val ∧ x.val < a + (len + 1)
      · by_cases hx2 : x.val + 1 < a + (len + 1)
        · have hne1 : (⟨x.val + 1, by omega⟩ : Fin N) ≠ ⟨a, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          have hne2 : (⟨x.val + 1, by omega⟩ : Fin N) ≠ ⟨a + len + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          have hx3 : a ≤ x.val ∧ x.val < a + (len + 2) := by omega
          have hx4 : x.val + 1 < a + (len + 2) := by omega
          rw [dite_eq_left hx3, dite_eq_left hx4, dite_eq_left hx1, dite_eq_left hx2,
            Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        · have hx3 : a ≤ x.val ∧ x.val < a + (len + 2) := by omega
          have hx4 : x.val + 1 < a + (len + 2) := by omega
          rw [dite_eq_left hx3, dite_eq_left hx4, dite_eq_left hx1, dite_eq_right hx2,
            Equiv.swap_apply_left]
          dsimp only; omega
      · by_cases hxlast : x.val = a + len + 1
        · have hxeq : x = ⟨a + len + 1, by omega⟩ := Fin.ext hxlast
          have hx3 : a ≤ x.val ∧ x.val < a + (len + 2) := by omega
          have hx4 : ¬ (x.val + 1 < a + (len + 2)) := by omega
          rw [dite_eq_left hx3, dite_eq_right hx4, dite_eq_right hx1]
          conv_rhs => rw [hxeq, Equiv.swap_apply_right]
        · have hne1 : x ≠ ⟨a, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          have hne2 : x ≠ ⟨a + len + 1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp only at this; omega
          have hx3 : ¬ (a ≤ x.val ∧ x.val < a + (len + 2)) := by omega
          rw [dite_eq_right hx3, dite_eq_right hx1, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    have hsw : Equiv.Perm.sign sw = -1 :=
      Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    have hih := sign_finShift (N := N) a (len + 1) (by omega) (by omega)
    rw [hmul, map_mul, hsw, hih, show len + 1 - 1 = len from by omega,
      show len + 2 - 1 = len + 1 from by omega, pow_succ']

/-- A cyclic shift on a contiguous block `[2 * off .. 2 * (off + L) - 1]` of `Fin (2 * m)`
sending `2 * off + t ↦ 2 * off + (t + 1) % (2 * L)`. -/
private def blockShift {m : ℕ} (off L : ℕ) (hL : 0 < L) (hbound : off + L ≤ m) :
    Equiv.Perm (Fin (2 * m)) :=
  finShift (2 * off) (2 * L) (by omega) (by omega)

private lemma sign_blockShift {m : ℕ} (off L : ℕ) (hL : 0 < L) (hbound : off + L ≤ m) :
    Equiv.Perm.sign (blockShift off L hL hbound) = -1 := by
  rw [blockShift, sign_finShift]
  have hodd : Odd (2 * L - 1) := ⟨L - 1, by omega⟩
  exact hodd.neg_one_pow

/-- Product of disjoint `blockShift`s corresponding to the clows in `cs` starting at block offset
`off`. -/
private def clowSeqShift {m : ℕ} :
    (off : ℕ) → (cs : List (Clow m)) → off + (cs.map Clow.len).sum ≤ m → Equiv.Perm (Fin (2 * m))
  | _, [], _ => 1
  | off, c :: cs, hb =>
    blockShift off c.len (by simp [Clow.len])
      (by simp only [List.map_cons, List.sum_cons] at hb; omega) *
    clowSeqShift (off + c.len) cs
      (by simp only [List.map_cons, List.sum_cons] at hb; omega)

private lemma clowSeqShift_congr_off {m : ℕ} {off₁ off₂ : ℕ} (h : off₁ = off₂)
    (cs : List (Clow m)) (hb₁ : off₁ + (cs.map Clow.len).sum ≤ m)
    (hb₂ : off₂ + (cs.map Clow.len).sum ≤ m) :
    clowSeqShift off₁ cs hb₁ = clowSeqShift off₂ cs hb₂ := by
  subst h; rfl

private lemma sign_clowSeqShift {m : ℕ} :
    ∀ (off : ℕ) (cs : List (Clow m)) (hb : off + (cs.map Clow.len).sum ≤ m),
      Equiv.Perm.sign (clowSeqShift off cs hb) = (-1 : ℤˣ) ^ cs.length
  | _, [], _ => by simp [clowSeqShift]
  | off, c :: cs, hb => by
    have hsb := sign_blockShift (m := m) off c.len c.len_pos
      (by simp only [List.map_cons, List.sum_cons] at hb; omega)
    rw [clowSeqShift, map_mul, hsb, sign_clowSeqShift, List.length_cons, pow_succ']

private lemma clowSeqShift_outside {m : ℕ} :
    ∀ (off : ℕ) (cs : List (Clow m)) (hb : off + (cs.map Clow.len).sum ≤ m) (x : Fin (2 * m)),
      x.val < 2 * off ∨ 2 * (off + (cs.map Clow.len).sum) ≤ x.val →
        clowSeqShift off cs hb x = x
  | _, [], _, _, _ => rfl
  | off, c :: cs, hb, x, hx => by
    simp only [List.map_cons, List.sum_cons] at hx
    simp only [clowSeqShift, Equiv.Perm.mul_apply]
    have hrec : clowSeqShift (off + c.len) cs
        (by simp only [List.map_cons, List.sum_cons] at hb; omega) x = x :=
      clowSeqShift_outside (off + c.len) cs _ x (by omega)
    rw [hrec]
    simp only [blockShift, finShift, Equiv.coe_fn_mk]
    exact dite_eq_right (by omega)

private lemma clowSeqShift_inside_head {m : ℕ} (off : ℕ) (c : Clow m) (cs : List (Clow m))
    (hb : off + ((c :: cs).map Clow.len).sum ≤ m) (x : Fin (2 * m))
    (hx : 2 * off ≤ x.val ∧ x.val < 2 * (off + c.len)) :
    clowSeqShift off (c :: cs) hb x =
      blockShift off c.len c.len_pos
        (by simp only [List.map_cons, List.sum_cons] at hb; omega) x := by
  simp only [clowSeqShift, Equiv.Perm.mul_apply]
  rw [clowSeqShift_outside (off + c.len) cs _ x (Or.inl (by omega))]

private lemma clowSeqShift_evenVert_eq_oddVert {m : ℕ} :
    ∀ (off : ℕ) (cs : List (Clow m)) (hb : off + (cs.map Clow.len).sum ≤ m) (r : Fin m),
      off ≤ r.val → r.val < off + (cs.map Clow.len).sum →
        clowSeqShift off cs hb (evenVert r) = oddVert r
  | _, [], _, r, h1, h2 => by simp at h2; omega
  | off, c :: cs, hb, r, h1, h2 => by
    simp only [List.map_cons, List.sum_cons] at h2
    by_cases hr : r.val < off + c.len
    · rw [clowSeqShift_inside_head off c cs hb (evenVert r) (by rw [evenVert_val]; omega)]
      ext
      simp only [blockShift, finShift, Equiv.coe_fn_mk]
      rw [dite_eq_left (by rw [evenVert_val]; omega), dite_eq_left (by rw [evenVert_val]; omega)]
      simp [evenVert_val, oddVert_val]
    · simp only [clowSeqShift, Equiv.Perm.mul_apply]
      rw [clowSeqShift_evenVert_eq_oddVert (off + c.len) cs _ r (by omega) (by omega)]
      simp only [blockShift, finShift, Equiv.coe_fn_mk]
      exact dite_eq_right (by rw [oddVert_val]; omega)

private lemma clowSeqShift_oddVert_head {m : ℕ} (off : ℕ) (c : Clow m) (cs : List (Clow m))
    (hb : off + ((c :: cs).map Clow.len).sum ≤ m) (j : ℕ) (hj : j < c.len) :
    clowSeqShift off (c :: cs) hb (oddVert ⟨off + j, by
        simp only [List.map_cons, List.sum_cons] at hb; omega⟩) =
      if h : j + 1 < c.len then
        evenVert ⟨off + j + 1, by simp only [List.map_cons, List.sum_cons] at hb; omega⟩
      else evenVert ⟨off, by simp only [List.map_cons, List.sum_cons] at hb; omega⟩ := by
  rw [clowSeqShift_inside_head off c cs hb _ (by rw [oddVert_val]; dsimp only; omega)]
  ext
  simp only [blockShift, finShift, Equiv.coe_fn_mk]
  by_cases hlt : j + 1 < c.len
  · rw [dite_eq_left (by rw [oddVert_val]; dsimp only; omega),
      dite_eq_left (by rw [oddVert_val]; dsimp only; omega), dite_eq_left hlt]
    simp only [oddVert_val, evenVert_val]; omega
  · rw [dite_eq_left (by rw [oddVert_val]; dsimp only; omega),
      dite_eq_right (by rw [oddVert_val]; dsimp only; omega), dite_eq_right hlt]
    simp only [evenVert_val]

lemma length_flatMap_verts {m : ℕ} (cs : List (Clow m)) :
    (cs.flatMap Clow.verts).length = (cs.map Clow.len).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.length_append, Clow.length_verts,
      List.map_cons, List.sum_cons, ih]

private lemma simple_getElem_pairIdx_inj {m : ℕ} {cs : List (Clow m)}
    (hsimp : IsSimpleClowSeq cs) {i j : ℕ}
    (hi : i < (cs.flatMap Clow.verts).length) (hj : j < (cs.flatMap Clow.verts).length)
    (h : pairIdx ((cs.flatMap Clow.verts)[i]'hi) = pairIdx ((cs.flatMap Clow.verts)[j]'hj)) :
    i = j := by
  have hnd := List.nodup_iff_injective_getElem.mp hsimp
  have hfin : (⟨i, by simpa using hi⟩ : Fin ((cs.flatMap Clow.verts).map pairIdx).length) =
      ⟨j, by simpa using hj⟩ :=
    hnd (by simp only [List.getElem_map]; exact h)
  exact congrArg Fin.val hfin

/-- Given a simple valid clow sequence `cs`, construct the permutation `π₀` sending
`evenVert r ↦ vs[r]` and `oddVert r ↦ pairMate vs[r]`, where `vs = cs.flatMap Clow.verts`. -/
private noncomputable def simpleBasePerm {m : ℕ} (cs : List (Clow m)) (hvalid : ValidClowSeq m cs)
    (hsimp : IsSimpleClowSeq cs) : Equiv.Perm (Fin (2 * m)) := by
  let vs := cs.flatMap Clow.verts
  have hlen : vs.length = m := (length_flatMap_verts cs).trans hvalid.2
  let f : Fin (2 * m) → Fin (2 * m) := fun x =>
    if x.val % 2 = 0 then vs[(pairIdx x).val]'(by rw [hlen]; exact (pairIdx x).isLt)
    else pairMate (vs[(pairIdx x).val]'(by rw [hlen]; exact (pairIdx x).isLt))
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hp_eq : pairIdx (f x) = pairIdx (f y) := congrArg pairIdx hxy
    have hpx : pairIdx (f x) =
        pairIdx (vs[(pairIdx x).val]'(by rw [hlen]; exact (pairIdx x).isLt)) := by
      dsimp only [f]; split_ifs <;> simp
    have hpy : pairIdx (f y) =
        pairIdx (vs[(pairIdx y).val]'(by rw [hlen]; exact (pairIdx y).isLt)) := by
      dsimp only [f]; split_ifs <;> simp
    rw [hpx, hpy] at hp_eq
    have hidx : pairIdx x = pairIdx y :=
      Fin.ext (simple_getElem_pairIdx_inj hsimp (by rw [hlen]; exact (pairIdx x).isLt)
        (by rw [hlen]; exact (pairIdx y).isLt) hp_eq)
    dsimp only [f] at hxy
    simp only [hidx] at hxy
    split_ifs at hxy with hx hy hy
    · have := congrArg Fin.val hidx; simp only [pairIdx_val] at this; exact Fin.ext (by omega)
    · exact absurd hxy.symm (pairMate_ne _)
    · exact absurd hxy (pairMate_ne _)
    · have := congrArg Fin.val hidx; simp only [pairIdx_val] at this; exact Fin.ext (by omega)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

private lemma simpleBasePerm_evenVert {m : ℕ} (cs : List (Clow m)) (hvalid : ValidClowSeq m cs)
    (hsimp : IsSimpleClowSeq cs) (r : Fin m) :
    simpleBasePerm cs hvalid hsimp (evenVert r) =
      (cs.flatMap Clow.verts)[r.val]'(by rw [length_flatMap_verts, hvalid.2]; exact r.isLt) := by
  change (if (evenVert r).val % 2 = 0 then _ else _) = _
  simp [evenVert_val_mod_two, pairIdx_evenVert]

private lemma simpleBasePerm_oddVert {m : ℕ} (cs : List (Clow m)) (hvalid : ValidClowSeq m cs)
    (hsimp : IsSimpleClowSeq cs) (r : Fin m) :
    simpleBasePerm cs hvalid hsimp (oddVert r) =
      pairMate ((cs.flatMap Clow.verts)[r.val]'(by
        rw [length_flatMap_verts, hvalid.2]; exact r.isLt)) := by
  change (if (oddVert r).val % 2 = 0 then _ else _) = _
  simp [oddVert_val_mod_two, pairIdx_oddVert]

private lemma sign_simpleBasePerm {m : ℕ} {R : Type*} [CommRing R] (cs : List (Clow m))
    (hvalid : ValidClowSeq m cs) (hsimp : IsSimpleClowSeq cs) :
    ((Equiv.Perm.sign (simpleBasePerm cs hvalid hsimp) : ℤ) : R) =
      ∏ r : Fin m, pairSign R
        ((cs.flatMap Clow.verts)[r.val]'(by
          rw [length_flatMap_verts, hvalid.2]; exact r.isLt)) := by
  let vs := cs.flatMap Clow.verts
  have hlen : vs.length = m := (length_flatMap_verts cs).trans hvalid.2
  let fτ : Fin m → Fin m := fun r =>
    pairIdx (vs[r.val]'(by rw [hlen]; exact r.isLt))
  have hfτ_inj : Function.Injective fτ := fun r₁ r₂ h =>
    Fin.ext (simple_getElem_pairIdx_inj hsimp (by rw [hlen]; exact r₁.isLt)
      (by rw [hlen]; exact r₂.isLt) h)
  let τ : Equiv.Perm (Fin m) :=
    Equiv.ofBijective fτ (Finite.injective_iff_bijective.mp hfτ_inj)
  have hτ_apply : ∀ r : Fin m,
      τ r = pairIdx (vs[r.val]'(by rw [hlen]; exact r.isLt)) :=
    fun _ => rfl
  let S : Finset (Fin m) :=
    Finset.univ.filter fun r => (vs[r.val]'(by rw [hlen]; exact r.isLt)).val % 2 = 1
  have heq : simpleBasePerm cs hvalid hsimp = blockPerm τ * flipPerm S := by
    ext x
    rcases eq_evenVert_or_oddVert x with hx | hx
    · rw [hx, simpleBasePerm_evenVert]
      set r := pairIdx x
      set w := vs[r.val]'(by rw [hlen]; exact r.isLt)
      by_cases hodd : w.val % 2 = 1
      · have hrS : r ∈ S := by simp [S, w, hodd]
        have hw : w = oddVert (τ r) := by
          rcases eq_evenVert_or_oddVert w with he | ho
          · have hmod : w.val % 2 = 0 := by rw [he, evenVert_val_mod_two]
            omega
          · simpa only [hτ_apply] using ho
        simp only [Equiv.Perm.mul_apply, flipPerm_evenVert, hrS, ↓reduceIte, blockPerm_oddVert]
        exact congrArg Fin.val hw
      · have hrS : r ∉ S := by simp [S, w, hodd]
        have hw : w = evenVert (τ r) := by
          rcases eq_evenVert_or_oddVert w with he | ho
          · simpa only [hτ_apply] using he
          · have hmod : w.val % 2 = 1 := by rw [ho, oddVert_val_mod_two]
            omega
        simp only [Equiv.Perm.mul_apply, flipPerm_evenVert, hrS, ↓reduceIte, blockPerm_evenVert]
        exact congrArg Fin.val hw
    · rw [hx, simpleBasePerm_oddVert]
      set r := pairIdx x
      set w := vs[r.val]'(by rw [hlen]; exact r.isLt)
      by_cases hodd : w.val % 2 = 1
      · have hrS : r ∈ S := by simp [S, w, hodd]
        have hw : pairMate w = evenVert (τ r) := by
          rcases eq_evenVert_or_oddVert w with he | ho
          · have hmod : w.val % 2 = 0 := by rw [he, evenVert_val_mod_two]
            omega
          · rw [ho, pairMate_oddVert, hτ_apply]
        simp only [Equiv.Perm.mul_apply, flipPerm_oddVert, hrS, ↓reduceIte, blockPerm_evenVert]
        exact congrArg Fin.val hw
      · have hrS : r ∉ S := by simp [S, w, hodd]
        have hw : pairMate w = oddVert (τ r) := by
          rcases eq_evenVert_or_oddVert w with he | ho
          · rw [he, pairMate_evenVert, hτ_apply]
          · have hmod : w.val % 2 = 1 := by rw [ho, oddVert_val_mod_two]
            omega
        simp only [Equiv.Perm.mul_apply, flipPerm_oddVert, hrS, ↓reduceIte, blockPerm_oddVert]
        exact congrArg Fin.val hw
  rw [heq, map_mul, sign_blockPerm, one_mul, sign_flipPerm]
  have hcast : (((∏ _r ∈ S, (-1 : ℤˣ) : ℤˣ) : ℤ) : R) = ∏ _r ∈ S, (-1 : R) := by
    rw [← Units.coeHom_apply, map_prod, Int.cast_prod]
    simp
  rw [hcast]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin m => r ∈ S)]
  have h1 : ∏ r ∈ Finset.univ.filter (fun r : Fin m => r ∈ S),
      pairSign R (vs[r.val]'(by rw [hlen]; exact r.isLt)) = ∏ _r ∈ S, (-1 : R) := by
    have hSf : Finset.univ.filter (fun r : Fin m => r ∈ S) = S := by ext r; simp
    rw [hSf]
    refine Finset.prod_congr rfl fun r hr => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact pairSign_of_odd R (by omega)
  have h2 : ∏ r ∈ Finset.univ.filter (fun r : Fin m => r ∉ S),
      pairSign R (vs[r.val]'(by rw [hlen]; exact r.isLt)) = 1 := by
    refine Finset.prod_eq_one fun r hr => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    have hev : (vs[r.val]'(by rw [hlen]; exact r.isLt)).val % 2 = 0 := by omega
    exact pairSign_of_even R hev
  rw [h1, h2, mul_one]

/-- Perfect matching associated to a simple valid clow sequence `cs`: conjugate `pairMatePerm m`
by `π = simpleBasePerm cs * clowSeqShift 0 cs`. -/
private noncomputable def matchingOfSimpleClowSeq {m : ℕ} (cs : List (Clow m))
    (hvalid : ValidClowSeq m cs) (hsimp : IsSimpleClowSeq cs) :
    PerfectMatching (Fin (2 * m)) :=
  let π := simpleBasePerm cs hvalid hsimp *
    clowSeqShift 0 cs (by rw [zero_add, hvalid.2])
  PerfectMatching.mk (π * pairMatePerm m * π⁻¹)
    (fun x => by
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
        pairMatePerm_apply, pairMate_pairMate, Equiv.apply_symm_apply])
    (fun x hx => by
      simp only [Equiv.Perm.mul_apply, pairMatePerm_apply] at hx
      have h1 := congrArg (π.symm : Fin (2 * m) → Fin (2 * m)) hx
      simp only [Equiv.symm_apply_apply] at h1
      exact pairMate_ne (π⁻¹ x) h1)

private lemma walkWeight_eq_prod_edges {m : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) (w0 : Fin (2 * m)) (ws : List (Fin (2 * m))) :
    cycleWeight A (w0 :: ws) =
      (∏ j : Fin (ws.length + 1), pairSign R ((w0 :: ws)[j.val]'j.isLt)) *
      ∏ j : Fin (ws.length + 1),
        A (pairMate ((w0 :: ws)[j.val]'j.isLt))
          ((w0 :: ws)[(j.val + 1) % (ws.length + 1)]'(Nat.mod_lt _ (Nat.succ_pos _))) := by
  suffices h : ∀ (u : Fin (2 * m)) (l : List (Fin (2 * m))) (target : Fin (2 * m)),
      walkWeight A u l target =
        (∏ j : Fin l.length, pairSign R (l[j.val]'j.isLt)) *
        (A u (if h0 : l.length = 0 then target else l[0]'(Nat.pos_of_ne_zero h0)) *
         ∏ j : Fin l.length,
           A (pairMate (l[j.val]'j.isLt))
             (if hlt : j.val + 1 < l.length then l[j.val + 1]'hlt else target)) by
    rw [cycleWeight_cons, h (pairMate w0) ws w0]
    rw [Fin.prod_univ_succ
        (f := fun j : Fin (ws.length + 1) => pairSign R ((w0 :: ws)[j.val]'j.isLt)),
      Fin.prod_univ_succ (f := fun j : Fin (ws.length + 1) =>
        A (pairMate ((w0 :: ws)[j.val]'j.isLt))
          ((w0 :: ws)[(j.val + 1) % (ws.length + 1)]'(Nat.mod_lt _ (Nat.succ_pos _))))]
    have hfirst :
        A (pairMate w0) (if h0 : ws.length = 0 then w0 else ws[0]'(Nat.pos_of_ne_zero h0)) =
        A (pairMate w0)
          ((w0 :: ws)[(0 + 1) % (ws.length + 1)]'(Nat.mod_lt _ (Nat.succ_pos _))) := by
      cases ws with
      | nil => simp
      | cons w₁ ws' => simp
    have hrest :
        (∏ j : Fin ws.length,
          A (pairMate (ws[j.val]'j.isLt))
            (if hlt : j.val + 1 < ws.length then ws[j.val + 1]'hlt else w0)) =
        (∏ j : Fin ws.length,
          A (pairMate ((w0 :: ws)[j.val + 1]'(Nat.succ_lt_succ j.isLt)))
            ((w0 :: ws)[(j.val + 1 + 1) % (ws.length + 1)]'(Nat.mod_lt _ (Nat.succ_pos _)))) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [List.getElem_cons_succ]
      split_ifs with hlt
      · have hmod : (j.val + 1 + 1) % (ws.length + 1) = j.val + 2 :=
          Nat.mod_eq_of_lt (by omega)
        congr 1
        simp only [hmod, List.getElem_cons_succ]
      · have hmod : (j.val + 1 + 1) % (ws.length + 1) = 0 := by
          have : j.val + 1 + 1 = ws.length + 1 := by omega
          rw [this, Nat.mod_self]
        congr 1
        simp only [hmod, List.getElem_cons_zero]
    rw [hfirst, hrest]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    ring
  intro u l target
  induction l generalizing u with
  | nil => simp [walkWeight_nil]
  | cons w rest ih =>
    simp only [walkWeight_cons, ih (pairMate w), List.length_cons, Fin.prod_univ_succ, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceDIte]
    have htail :
        (∏ i : Fin rest.length,
          A (pairMate (rest[i.val]'i.isLt))
            (if hlt : i.val + 1 + 1 < rest.length + 1 then rest[i.val + 1]'(by omega)
              else target)) =
        (∏ i : Fin rest.length,
          A (pairMate (rest[i.val]'i.isLt))
            (if hlt : i.val + 1 < rest.length then rest[i.val + 1]'hlt else target)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rfl
    rw [htail]
    cases rest with
    | nil => simp; ring
    | cons _ _ => simp; ring

/-- For a simple valid clow sequence `cs`, its weight `clowSeqWeight A cs` equals the exact
canonical Pfaffian summand of its associated perfect matching `matchingOfSimpleClowSeq cs`. -/
private lemma clowSeqWeight_eq_pfaffianTerm {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : IsAlternating A)
    (cs : List (Clow m)) (hvalid : ValidClowSeq m cs) (hsimp : IsSimpleClowSeq cs) :
    clowSeqWeight A cs =
      ((pfaffianSign (matchingOfSimpleClowSeq cs hvalid hsimp) : ℤ) : R) *
        ∏ r : Fin m, A (leftEnd (matchingOfSimpleClowSeq cs hvalid hsimp) r)
          ((matchingOfSimpleClowSeq cs hvalid hsimp).val
            (leftEnd (matchingOfSimpleClowSeq cs hvalid hsimp) r)) := by
  set M := matchingOfSimpleClowSeq cs hvalid hsimp
  set π₀ := simpleBasePerm cs hvalid hsimp
  set sh := clowSeqShift 0 cs (by rw [zero_add, hvalid.2])
  set π := π₀ * sh
  have hπ_M : ∀ r : Fin m, M.val (π (evenVert r)) = π (oddVert r) := by
    intro r
    dsimp only [M, matchingOfSimpleClowSeq]
    rw [PerfectMatching.val_mk]
    change (π * pairMatePerm m * π⁻¹) (π (evenVert r)) = π (oddVert r)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
      pairMatePerm_apply, pairMate_evenVert]
  rw [← pfaffianTerm_perm_eq hA M π hπ_M]
  have hsign : ((Equiv.Perm.sign π : ℤ) : R) =
      (-1 : R) ^ cs.length *
      ∏ r : Fin m, pairSign R
        ((cs.flatMap Clow.verts)[r.val]'(by
          rw [length_flatMap_verts, hvalid.2]; exact r.isLt)) := by
    rw [show π = π₀ * sh from rfl, map_mul]
    push_cast
    rw [sign_simpleBasePerm cs hvalid hsimp, sign_clowSeqShift]
    have hpow : ((((-1 : ℤˣ) ^ cs.length : ℤˣ) : ℤ) : R) = (-1 : R) ^ cs.length := by
      rw [← Units.coeHom_apply, map_pow]
      simp
    rw [hpow]
    ring
  rw [hsign]
  -- Now match the product over blocks of `cs`
  have hprod_blocks : ∀ (off : ℕ) (ds : List (Clow m))
      (hb : off + (ds.map Clow.len).sum ≤ m)
      (hsub : ∀ (j : ℕ) (hj : j < (ds.map Clow.len).sum),
        (cs.flatMap Clow.verts)[off + j]'(by rw [length_flatMap_verts, hvalid.2]; omega) =
        (ds.flatMap Clow.verts)[j]'(by rw [length_flatMap_verts]; exact hj))
      (hsh : ∀ (r : Fin m), off ≤ r.val → r.val < off + (ds.map Clow.len).sum →
        sh (evenVert r) = clowSeqShift off ds hb (evenVert r) ∧
        sh (oddVert r) = clowSeqShift off ds hb (oddVert r)),
      clowSeqWeight A ds =
        (-1 : R) ^ ds.length *
        (∏ j : Fin (ds.map Clow.len).sum,
          pairSign R ((cs.flatMap Clow.verts)[off + j.val]'(by
            rw [length_flatMap_verts, hvalid.2]; omega))) *
        (∏ j : Fin (ds.map Clow.len).sum,
          A (π (evenVert ⟨off + j.val, by omega⟩)) (π (oddVert ⟨off + j.val, by omega⟩))) := by
    intro off ds
    induction ds generalizing off with
    | nil =>
      intro _ _ _
      simp [clowSeqWeight_nil]
    | cons d rest ih =>
      intro hb hsub hsh
      have hlen_d : d.verts.length = d.len := rfl
      have hsum_cons : ((d :: rest).map Clow.len).sum = d.len + (rest.map Clow.len).sum := rfl
      have hih := ih (off + d.len) (by omega)
        (fun j hj => by
          have h1 := hsub (d.len + j) (by omega)
          have h1' : (cs.flatMap Clow.verts)[off + d.len + j]'(by
                rw [length_flatMap_verts, hvalid.2]; omega) =
              ((d :: rest).flatMap Clow.verts)[d.len + j]'(by
                rw [length_flatMap_verts]; omega) := by
            simpa only [← Nat.add_assoc] using h1
          rw [h1']
          simp only [List.flatMap_cons,
            List.getElem_append_right (show d.verts.length ≤ d.len + j by omega),
            hlen_d, Nat.add_sub_cancel_left])
        (fun r hr1 hr2 => by
          have h0 := hsh r (by omega) (by omega)
          refine ⟨?_, ?_⟩
          · rw [h0.1, clowSeqShift, Equiv.Perm.mul_apply]
            have hrec := clowSeqShift_evenVert_eq_oddVert (off + d.len) rest
              (by omega) r hr1 hr2
            rw [hrec]
            simp only [blockShift, finShift, Equiv.coe_fn_mk, oddVert_val]
            exact dite_eq_right (by omega)
          · rw [h0.2, clowSeqShift, Equiv.Perm.mul_apply]
            set pRest := clowSeqShift (off + d.len) rest (by omega)
            have hlt_r : 2 * (off + d.len) ≤ (pRest (oddVert r)).val := by
              by_contra hlt
              simp only [not_le] at hlt
              have hout : pRest (pRest (oddVert r)) = pRest (oddVert r) :=
                clowSeqShift_outside (off + d.len) rest (by omega)
                  (pRest (oddVert r)) (Or.inl hlt)
              have hinv : pRest (oddVert r) = oddVert r := by
                have := congrArg (pRest.symm : Fin (2 * m) → Fin (2 * m)) hout
                simpa only [Equiv.symm_apply_apply] using this
              have hval : (pRest (oddVert r)).val = 2 * r.val + 1 := congrArg Fin.val hinv
              omega
            simp only [blockShift, finShift, Equiv.coe_fn_mk]
            exact dite_eq_right (by omega))
      have hsplit_pair :
          (∏ j : Fin ((d :: rest).map Clow.len).sum,
            pairSign R ((cs.flatMap Clow.verts)[off + j.val]'(by
              rw [length_flatMap_verts, hvalid.2]; omega))) =
          (∏ j : Fin d.len, pairSign R (d.verts[j.val]'j.isLt)) *
          (∏ j : Fin (rest.map Clow.len).sum,
            pairSign R ((cs.flatMap Clow.verts)[off + d.len + j.val]'(by
              rw [length_flatMap_verts, hvalid.2]; omega))) := by
        change (∏ j : Fin (d.len + (rest.map Clow.len).sum),
            pairSign R ((cs.flatMap Clow.verts)[off + j.val]'(by
              rw [length_flatMap_verts, hvalid.2]; omega))) = _
        rw [Fin.prod_univ_add]
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          rw [hsub j.val (by simp only [List.map_cons, List.sum_cons]; omega)]
          simp only [List.flatMap_cons,
            List.getElem_append_left (show j.val < d.verts.length from j.isLt)]
          rfl
        · refine Finset.prod_congr rfl fun j _ => ?_
          congr 2; omega
      have hsplit_A :
          (∏ j : Fin ((d :: rest).map Clow.len).sum,
            A (π (evenVert ⟨off + j.val, by omega⟩)) (π (oddVert ⟨off + j.val, by omega⟩))) =
          (∏ j : Fin d.len,
            A (pairMate (d.verts[j.val]'j.isLt))
              (d.verts[(j.val + 1) % d.len]'(Nat.mod_lt _ d.len_pos))) *
          (∏ j : Fin (rest.map Clow.len).sum,
            A (π (evenVert ⟨off + d.len + j.val, by omega⟩))
              (π (oddVert ⟨off + d.len + j.val, by omega⟩))) := by
        change (∏ j : Fin (d.len + (rest.map Clow.len).sum),
            A (π (evenVert ⟨off + j.val, by omega⟩)) (π (oddVert ⟨off + j.val, by omega⟩))) = _
        rw [Fin.prod_univ_add]
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          set r : Fin m := ⟨off + j.val, by simp only [List.map_cons, List.sum_cons] at hb; omega⟩
          have hr_val : r.val = off + j.val := rfl
          have hr := hsh r (by omega) (by simp only [List.map_cons, List.sum_cons]; omega)
          have hev : π (evenVert r) = pairMate (d.verts[j.val]'j.isLt) := by
            simp only [π, Equiv.Perm.mul_apply, hr.1]
            rw [clowSeqShift_evenVert_eq_oddVert off (d :: rest) hb r (by omega)
              (by simp only [List.map_cons, List.sum_cons]; omega),
              simpleBasePerm_oddVert]
            congr 1
            simp only [hr_val]
            rw [hsub j.val (by simp only [List.map_cons, List.sum_cons]; omega)]
            simp only [List.flatMap_cons,
              List.getElem_append_left (show j.val < d.verts.length from j.isLt)]
            rfl
          have hodd : π (oddVert r) =
              d.verts[(j.val + 1) % d.len]'(Nat.mod_lt _ d.len_pos) := by
            simp only [π, Equiv.Perm.mul_apply, hr.2]
            rw [clowSeqShift_oddVert_head off d rest hb j.val j.isLt]
            split_ifs with hlt
            · rw [simpleBasePerm_evenVert]
              have hmod : (j.val + 1) % d.len = j.val + 1 := Nat.mod_eq_of_lt hlt
              have hsub1 := hsub (j.val + 1) (by simp only [List.map_cons, List.sum_cons]; omega)
              have hidx : off + j.val + 1 = off + (j.val + 1) := by omega
              simp only [hidx, hsub1, hmod, List.flatMap_cons,
                List.getElem_append_left (show j.val + 1 < d.verts.length from hlt)]
            · rw [simpleBasePerm_evenVert]
              have hmod : (j.val + 1) % d.len = 0 := by
                have : j.val + 1 = d.len := by omega
                rw [this, Nat.mod_self]
              have hsub0 := hsub 0
                (by simp only [List.map_cons, List.sum_cons, Clow.len_eq_succ]; omega)
              simp only [Nat.add_zero] at hsub0
              simp only [hsub0, hmod, List.flatMap_cons,
                List.getElem_append_left (show 0 < d.verts.length from d.len_pos)]
          change A (π (evenVert r)) (π (oddVert r)) = _
          rw [hev, hodd]
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hf : (⟨off + (d.len + j.val), by omega⟩ : Fin m) =
              ⟨off + d.len + j.val, by omega⟩ := Fin.ext (Nat.add_assoc off d.len j.val).symm
          simp only [hf]
      have hd_wt : d.weight A =
          (-1 : R) *
          (∏ j : Fin d.len, pairSign R (d.verts[j.val]'j.isLt)) *
          (∏ j : Fin d.len,
            A (pairMate (d.verts[j.val]'j.isLt))
              (d.verts[(j.val + 1) % d.len]'(Nat.mod_lt _ d.len_pos))) := by
        rw [Clow.weight_eq_neg_cycleWeight]
        change -cycleWeight A (evenVert d.head :: d.steps) = _
        rw [walkWeight_eq_prod_edges]
        change -((∏ j : Fin d.len, pairSign R (d.verts[j.val]'j.isLt)) *
          (∏ j : Fin d.len,
            A (pairMate (d.verts[j.val]'j.isLt))
              (d.verts[(j.val + 1) % d.len]'(Nat.mod_lt _ d.len_pos)))) = _
        ring
      rw [clowSeqWeight_cons, hd_wt, hih,
        hsplit_pair, hsplit_A, List.length_cons, pow_succ']
      ring
  have hfull := hprod_blocks 0 cs (by rw [zero_add, hvalid.2])
    (fun j hj => by simp)
    (fun r _ _ => ⟨rfl, rfl⟩)
  rw [hfull]
  have hsum_eq : (cs.map Clow.len).sum = m := hvalid.2
  have heq_p :
      (∏ j : Fin (cs.map Clow.len).sum,
        pairSign R ((cs.flatMap Clow.verts)[0 + j.val]'(by
          rw [length_flatMap_verts]; have := j.isLt; omega))) =
      ∏ r : Fin m, pairSign R ((cs.flatMap Clow.verts)[r.val]'(by
        rw [length_flatMap_verts, hsum_eq]; exact r.isLt)) := by
    refine Finset.prod_bij (fun j _ => (⟨j.val, by have := j.isLt; omega⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun r _ => ⟨⟨r.val, by have := r.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by simp)
  have heq_A :
      (∏ j : Fin (cs.map Clow.len).sum,
        A (π (evenVert ⟨0 + j.val, by have := j.isLt; omega⟩))
          (π (oddVert ⟨0 + j.val, by have := j.isLt; omega⟩))) =
      ∏ r : Fin m, A (π (evenVert r)) (π (oddVert r)) := by
    refine Finset.prod_bij (fun j _ => (⟨j.val, by have := j.isLt; omega⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun r _ => ⟨⟨r.val, by have := r.isLt; omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun j _ => by simp)
  rw [heq_p, heq_A]

/-- Next entry vertex `M (pairMate x)` when walking around alternating cycles of `M₀ ∪ M`. -/
private def nextEntry {m : ℕ} (M : PerfectMatching (Fin (2 * m))) : Equiv.Perm (Fin (2 * m)) :=
  M.val.trans (pairMatePerm m) |>.symm

private lemma nextEntry_apply {m : ℕ} (M : PerfectMatching (Fin (2 * m))) (x : Fin (2 * m)) :
    nextEntry M x = M.val (pairMate x) := by
  simp only [nextEntry, Equiv.symm_trans_apply]
  have h1 : (pairMatePerm m).symm x = pairMate x := rfl
  have h2 : M.val.symm (pairMate x) = M.val (pairMate x) := by
    apply M.val.injective
    rw [Equiv.apply_symm_apply, M.apply_apply]
  rw [h1, h2]

private lemma nextEntry_pairMate_inv {m : ℕ} (M : PerfectMatching (Fin (2 * m)))
    (x : Fin (2 * m)) :
    nextEntry M (pairMate x) = pairMate ((nextEntry M).symm x) := by
  rw [nextEntry_apply, pairMate_pairMate]
  apply pairMate_involutive.injective
  rw [pairMate_pairMate]
  symm
  rw [Equiv.symm_apply_eq, nextEntry_apply, pairMate_pairMate, M.apply_apply]

private lemma nextEntry_iterate_pairMate {m : ℕ} (M : PerfectMatching (Fin (2 * m))) :
    ∀ (k : ℕ) (x : Fin (2 * m)),
      (nextEntry M)^[k] (pairMate x) = pairMate (((nextEntry M).symm)^[k] x)
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply', nextEntry_iterate_pairMate M k x, nextEntry_pairMate_inv,
      Function.iterate_succ_apply']

private lemma nextEntry_symm_iterate_pairMate {m : ℕ} (M : PerfectMatching (Fin (2 * m))) :
    ∀ (k : ℕ) (x : Fin (2 * m)),
      ((nextEntry M).symm)^[k] (pairMate x) = pairMate ((nextEntry M)^[k] x)
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply', nextEntry_symm_iterate_pairMate M k x,
      Function.iterate_succ_apply']
    apply (nextEntry M).injective
    rw [Equiv.apply_symm_apply, nextEntry_pairMate_inv, Equiv.symm_apply_apply]

/-- No vertex `x` can ever reach `pairMate x` under iterates of `nextEntry M`. -/
private lemma nextEntry_iterate_ne_pairMate {m : ℕ} (M : PerfectMatching (Fin (2 * m))) :
    ∀ (k : ℕ) (x : Fin (2 * m)), (nextEntry M)^[k] x ≠ pairMate x := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hEq
    cases k with
    | zero => exact (pairMate_ne x).symm hEq
    | succ k' =>
      cases k' with
      | zero =>
        simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq,
          nextEntry_apply] at hEq
        exact M.apply_ne (pairMate x) hEq
      | succ k'' =>
        have hstep : (nextEntry M)^[k''] (nextEntry M x) = pairMate (nextEntry M x) := by
          have h1 : (nextEntry M) ((nextEntry M)^[k''] (nextEntry M x)) = pairMate x := by
            rw [← Function.iterate_succ_apply' (nextEntry M) k'' (nextEntry M x),
              ← Function.iterate_succ_apply (nextEntry M) (k'' + 1) x]
            exact hEq
          have h2 : (nextEntry M) (pairMate (nextEntry M x)) = pairMate x := by
            rw [nextEntry_pairMate_inv, Equiv.symm_apply_apply]
          exact (nextEntry M).injective (h1.trans h2.symm)
        exact ih k'' (by omega) (nextEntry M x) hstep

/-- Trace the alternating cycle starting from `v0` under `nextEntry M` for `fuel` steps, stopping
before revisiting `v0`. -/
private def traceSteps {m : ℕ} (M : PerfectMatching (Fin (2 * m))) (v0 : Fin (2 * m)) :
    ℕ → Fin (2 * m) → List (Fin (2 * m))
  | 0, _ => []
  | fuel + 1, curr =>
    let nxt := nextEntry M curr
    if nxt = v0 then [] else nxt :: traceSteps M v0 fuel nxt

private lemma traceSteps_getElem {m : ℕ} (M : PerfectMatching (Fin (2 * m))) (v0 : Fin (2 * m)) :
    ∀ (fuel : ℕ) (curr : Fin (2 * m)) (j : ℕ) (hj : j < (traceSteps M v0 fuel curr).length),
      (traceSteps M v0 fuel curr)[j]'hj = (nextEntry M)^[j + 1] curr
  | 0, _, _, hj => by simp [traceSteps] at hj
  | fuel + 1, curr, j, hj => by
    dsimp only [traceSteps] at hj ⊢
    split_ifs at hj ⊢ with h
    · simp at hj
    · cases j with
      | zero => simp
      | succ j' =>
        simp only [List.getElem_cons_succ]
        rw [traceSteps_getElem M v0 fuel (nextEntry M curr) j' (by simpa using hj),
          ← Function.iterate_succ_apply]

private lemma traceSteps_closed {m : ℕ} (M : PerfectMatching (Fin (2 * m))) (v0 : Fin (2 * m)) :
    ∀ (fuel : ℕ) (curr : Fin (2 * m)),
      (∃ k, 1 ≤ k ∧ k ≤ fuel ∧ (nextEntry M)^[k] curr = v0) →
        (nextEntry M)^[(traceSteps M v0 fuel curr).length + 1] curr = v0 ∧
        ∀ j, 1 ≤ j → j ≤ (traceSteps M v0 fuel curr).length → (nextEntry M)^[j] curr ≠ v0
  | 0, _, ⟨k, hk1, hk0, _⟩ => by omega
  | fuel + 1, curr, ⟨k, hk1, hkf, hk⟩ => by
    dsimp only [traceSteps]
    split_ifs with h0
    · refine ⟨by simpa using h0, fun j hj1 hj0 => by simp at hj0; omega⟩
    · have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1' : k = 1 := by omega
        subst hk1'
        exact h0 (by simpa using hk)
      have hrec := traceSteps_closed M v0 fuel (nextEntry M curr)
        ⟨k - 1, by omega, by omega, by
          have : k = (k - 1) + 1 := by omega
          rw [this, Function.iterate_succ_apply] at hk
          exact hk⟩
      refine ⟨?_, ?_⟩
      · simp only [List.length_cons]
        rw [show (traceSteps M v0 fuel (nextEntry M curr)).length + 1 + 1 =
          ((traceSteps M v0 fuel (nextEntry M curr)).length + 1) + 1 from rfl,
          Function.iterate_succ_apply]
        exact hrec.1
      · intro j hj1 hjlen
        simp only [List.length_cons] at hjlen
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => simpa using h0
          | succ j'' =>
            rw [Function.iterate_succ_apply]
            exact hrec.2 (j'' + 1) (by omega) (by omega)

private lemma exists_iterate_nextEntry_eq_self {m : ℕ} (M : PerfectMatching (Fin (2 * m)))
    (v : Fin (2 * m)) :
    ∃ k, 1 ≤ k ∧ k ≤ 2 * m ∧ (nextEntry M)^[k] v = v := by
  let f : Fin (2 * m + 1) → Fin (2 * m) := fun i => (nextEntry M)^[i.val] v
  obtain ⟨a, -, b, -, hne, hab⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin (2 * m + 1))))
    (t := (Finset.univ : Finset (Fin (2 * m))))
    (f := f) (by simp) (fun _ _ => Finset.mem_univ _)
  have hlt_or : a.val < b.val ∨ b.val < a.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
  have hcancel : ∀ {i j : ℕ}, i < j → j ≤ 2 * m →
      (nextEntry M)^[i] v = (nextEntry M)^[j] v →
      ∃ k, 1 ≤ k ∧ k ≤ 2 * m ∧ (nextEntry M)^[k] v = v := by
    intro i j hij hj heq
    refine ⟨j - i, by omega, by omega, ?_⟩
    have hsplit : j = i + (j - i) := by omega
    rw [hsplit, Function.iterate_add_apply] at heq
    exact (nextEntry M).injective.iterate i heq.symm
  rcases hlt_or with h | h
  · exact hcancel h (by omega) hab
  · exact hcancel h (by omega) hab.symm

/-- Entry vertices visited along the `nextEntry M`-orbit starting at `evenVert h`. -/
private def orbitVerts {m : ℕ} (M : PerfectMatching (Fin (2 * m))) (h : Fin m) :
    List (Fin (2 * m)) :=
  evenVert h :: traceSteps M (evenVert h) (2 * m) (evenVert h)

private lemma orbitVerts_getElem {m : ℕ} (M : PerfectMatching (Fin (2 * m))) (h : Fin m)
    (j : ℕ) (hj : j < (orbitVerts M h).length) :
    (orbitVerts M h)[j]'hj = (nextEntry M)^[j] (evenVert h) := by
  cases j with
  | zero => simp [orbitVerts]
  | succ j' =>
    simp only [orbitVerts, List.getElem_cons_succ]
    exact traceSteps_getElem M (evenVert h) (2 * m) (evenVert h) j' (by simpa [orbitVerts] using hj)

private lemma orbitVerts_closed {m : ℕ} (M : PerfectMatching (Fin (2 * m))) (h : Fin m) :
    (nextEntry M)^[(orbitVerts M h).length] (evenVert h) = evenVert h ∧
    ∀ j, 1 ≤ j → j < (orbitVerts M h).length → (nextEntry M)^[j] (evenVert h) ≠ evenVert h := by
  have hcl := traceSteps_closed M (evenVert h) (2 * m) (evenVert h)
    (exists_iterate_nextEntry_eq_self M (evenVert h))
  refine ⟨by simpa [orbitVerts] using hcl.1, fun j hj1 hjlt => hcl.2 j hj1 ?_⟩
  simp only [orbitVerts, List.length_cons] at hjlt; omega

private lemma orbitVerts_nodup_pairs {m : ℕ} (M : PerfectMatching (Fin (2 * m))) (h : Fin m) :
    ((orbitVerts M h).map pairIdx).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  simp only [List.getElem_map] at hab
  have ha : a.val < (orbitVerts M h).length := by simpa using a.isLt
  have hb : b.val < (orbitVerts M h).length := by simpa using b.isLt
  rw [orbitVerts_getElem M h a.val ha, orbitVerts_getElem M h b.val hb] at hab
  by_contra hne
  have hlt_or : a.val < b.val ∨ b.val < a.val :=
    lt_or_gt_of_ne (fun hEq => hne (Fin.ext hEq))
  have hcontra : ∀ {i j : ℕ}, i < j → j < (orbitVerts M h).length →
      pairIdx ((nextEntry M)^[i] (evenVert h)) = pairIdx ((nextEntry M)^[j] (evenVert h)) →
      False := by
    intro i j hij hj hp
    rcases (pairIdx_eq_iff _ _).mp hp with hEq | hEq
    · have hsplit : j = i + (j - i) := by omega
      rw [hsplit, Function.iterate_add_apply] at hEq
      have hret : (nextEntry M)^[j - i] (evenVert h) = evenVert h :=
        (nextEntry M).injective.iterate i hEq.symm
      exact (orbitVerts_closed M h).2 (j - i) (by omega) (by omega) hret
    · have hsplit : j = (j - i) + i := by omega
      rw [hsplit, Function.iterate_add_apply] at hEq
      exact nextEntry_iterate_ne_pairMate M (j - i) ((nextEntry M)^[i] (evenVert h))
        (by simpa [pairMate_pairMate] using (congrArg pairMate hEq).symm)
  rcases hlt_or with hlt | hlt
  · exact hcontra hlt hb hab
  · exact hcontra hlt ha hab.symm

private lemma iterate_mod_orbitLen {m : ℕ} (M : PerfectMatching (Fin (2 * m))) (h : Fin m)
    (k : ℕ) :
    (nextEntry M)^[k] (evenVert h) =
      (nextEntry M)^[k % (orbitVerts M h).length] (evenVert h) := by
  set L := (orbitVerts M h).length
  have hL : (nextEntry M)^[L] (evenVert h) = evenVert h := (orbitVerts_closed M h).1
  have hmul : ∀ q : ℕ, (nextEntry M)^[q * L] (evenVert h) = evenVert h := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (q + 1) * L = q * L + L from Nat.succ_mul q L, Function.iterate_add_apply, hL, ih]
  conv_lhs => rw [← Nat.div_add_mod k L, add_comm, Function.iterate_add_apply,
    mul_comm L (k / L), hmul]

private lemma mem_orbitVerts_iff_exists_iterate {m : ℕ} (M : PerfectMatching (Fin (2 * m)))
    (h : Fin m) (v : Fin (2 * m)) :
    v ∈ orbitVerts M h ↔ ∃ k : ℕ, (nextEntry M)^[k] (evenVert h) = v := by
  constructor
  · intro hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact ⟨j, (orbitVerts_getElem M h j hj).symm⟩
  · rintro ⟨k, rfl⟩
    rw [iterate_mod_orbitLen M h k]
    have hpos : 0 < (orbitVerts M h).length := by simp [orbitVerts]
    have hlt := Nat.mod_lt k hpos
    rw [← orbitVerts_getElem M h _ hlt]
    exact List.getElem_mem hlt

private lemma exists_iterate_inv {m : ℕ} (M : PerfectMatching (Fin (2 * m))) (v : Fin (2 * m))
    (k : ℕ) : ∃ t : ℕ, (nextEntry M)^[t] v = ((nextEntry M).symm)^[k] v := by
  obtain ⟨p, hp1, -, hp⟩ := exists_iterate_nextEntry_eq_self M v
  have hinv_step : ∀ j : ℕ, ∃ t : ℕ, (nextEntry M)^[t] v = ((nextEntry M).symm)^[j] v := by
    intro j
    induction j with
    | zero => exact ⟨0, rfl⟩
    | succ j ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t + (p - 1), ?_⟩
      rw [Function.iterate_succ_apply', ← ht]
      apply (nextEntry M).injective
      rw [Equiv.apply_symm_apply, ← Function.iterate_succ_apply' (nextEntry M) (t + (p - 1)) v,
        show (t + (p - 1)).succ = t + p from by omega, Function.iterate_add_apply, hp]
  exact hinv_step k

private lemma mem_orbitVerts_pairIdx_iff_same_orbit {m : ℕ} (M : PerfectMatching (Fin (2 * m)))
    (h₁ h₂ : Fin m) :
    h₁ ∈ (orbitVerts M h₂).map pairIdx →
      ∀ r : Fin m, r ∈ (orbitVerts M h₁).map pairIdx ↔ r ∈ (orbitVerts M h₂).map pairIdx := by
  intro hmem
  obtain ⟨u, hu, hup⟩ := List.mem_map.mp hmem
  obtain ⟨a, ha⟩ := (mem_orbitVerts_iff_exists_iterate M h₂ u).mp hu
  have hdir : ∀ hA hB : Fin m, hA ∈ (orbitVerts M hB).map pairIdx →
      ∀ r : Fin m, r ∈ (orbitVerts M hA).map pairIdx → r ∈ (orbitVerts M hB).map pairIdx := by
    intro hA hB hAB r hr
    obtain ⟨u₁, hu₁, hu₁p⟩ := List.mem_map.mp hAB
    obtain ⟨k₁, hk₁⟩ := (mem_orbitVerts_iff_exists_iterate M hB u₁).mp hu₁
    obtain ⟨v₁, hv₁, hv₁p⟩ := List.mem_map.mp hr
    obtain ⟨k₂, hk₂⟩ := (mem_orbitVerts_iff_exists_iterate M hA v₁).mp hv₁
    have hcase : u₁ = evenVert hA ∨ u₁ = pairMate (evenVert hA) :=
      (pairIdx_eq_iff u₁ (evenVert hA)).mp (by simpa using hu₁p)
    rcases hcase with rfl | rfl
    · refine List.mem_map.mpr ⟨v₁, (mem_orbitVerts_iff_exists_iterate M hB v₁).mpr ?_, hv₁p⟩
      exact ⟨k₂ + k₁, by rw [Function.iterate_add_apply, hk₁, hk₂]⟩
    · obtain ⟨t, ht⟩ := exists_iterate_inv M (pairMate (evenVert hA)) k₂
      have hv_eq : pairMate v₁ = (nextEntry M)^[t + k₁] (evenVert hB) := by
        rw [Function.iterate_add_apply, hk₁, ht, nextEntry_symm_iterate_pairMate, hk₂]
      refine List.mem_map.mpr ⟨pairMate v₁,
        (mem_orbitVerts_iff_exists_iterate M hB (pairMate v₁)).mpr ⟨t + k₁, hv_eq.symm⟩,
        by rw [pairIdx_pairMate, hv₁p]⟩
  have hback : h₂ ∈ (orbitVerts M h₁).map pairIdx := by
    have hcase : u = evenVert h₁ ∨ u = pairMate (evenVert h₁) :=
      (pairIdx_eq_iff u (evenVert h₁)).mp (by simpa using hup)
    obtain ⟨t, ht⟩ := exists_iterate_inv M (evenVert h₂) a
    have hret : (nextEntry M)^[t] u = evenVert h₂ := by
      rw [← ha]
      have hcomm : ∀ n : ℕ, (nextEntry M)^[n] ((nextEntry M)^[a] (evenVert h₂)) =
          (nextEntry M)^[a] ((nextEntry M)^[n] (evenVert h₂)) := fun n => by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
      rw [hcomm, ht]
      clear ha ht hcomm
      induction a with
      | zero => rfl
      | succ a ih =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
          Equiv.apply_symm_apply, ih]
    rcases hcase with rfl | rfl
    · exact List.mem_map.mpr ⟨evenVert h₂,
        (mem_orbitVerts_iff_exists_iterate M h₁ _).mpr ⟨t, hret⟩, pairIdx_evenVert h₂⟩
    · obtain ⟨s, hs⟩ := exists_iterate_inv M (evenVert h₁) t
      have heq : (nextEntry M)^[s] (evenVert h₁) = pairMate (evenVert h₂) := by
        rw [hs, ← pairMate_pairMate (((nextEntry M).symm)^[t] (evenVert h₁)),
          ← nextEntry_iterate_pairMate, hret]
      exact List.mem_map.mpr ⟨pairMate (evenVert h₂),
        (mem_orbitVerts_iff_exists_iterate M h₁ _).mpr ⟨s, heq⟩,
        by rw [pairIdx_pairMate, pairIdx_evenVert]⟩
  intro r
  exact ⟨hdir h₁ h₂ hmem r, hdir h₂ h₁ hback r⟩

private def isOrbitHead {m : ℕ} (M : PerfectMatching (Fin (2 * m))) (h : Fin m) : Bool :=
  (traceSteps M (evenVert h) (2 * m) (evenVert h)).all fun w => decide (h < pairIdx w)

private def clowOfHead {m : ℕ} (M : PerfectMatching (Fin (2 * m))) (h : Fin m)
    (hh : isOrbitHead M h = true) : Clow m where
  head := h
  steps := traceSteps M (evenVert h) (2 * m) (evenVert h)
  head_lt w hw := by
    simp only [isOrbitHead, List.all_eq_true, decide_eq_true_eq] at hh
    exact hh w hw

/-- Construct the canonical simple valid alternating clow sequence of a perfect matching `M`. -/
private def clowSeqOfMatching {m : ℕ} (M : PerfectMatching (Fin (2 * m))) : List (Clow m) :=
  ((List.finRange m).filter (isOrbitHead M)).attach.map fun ⟨h, hh⟩ =>
    clowOfHead M h (List.mem_filter.mp hh).2

private lemma clowSeqOfMatching_valid_and_simple {m : ℕ} (M : PerfectMatching (Fin (2 * m))) :
    ValidClowSeq m (clowSeqOfMatching M) ∧ IsSimpleClowSeq (clowSeqOfMatching M) := by
  have hpw_heads : ((List.finRange m).filter (isOrbitHead M)).Pairwise (· < ·) :=
    List.Pairwise.filter _ (List.pairwise_lt_finRange m)
  have hpw : (clowSeqOfMatching M).Pairwise (fun c₁ c₂ => c₁.head < c₂.head) := by
    have hmap : (clowSeqOfMatching M).map Clow.head =
        (List.finRange m).filter (isOrbitHead M) := by
      simp [clowSeqOfMatching, clowOfHead, List.map_map, Function.comp_def]
    exact List.pairwise_map.mp (hmap.symm ▸ hpw_heads)
  have hnd_pairs : IsSimpleClowSeq (clowSeqOfMatching M) := by
    rw [isSimpleClowSeq_iff, List.flatMap_def, List.map_flatten, List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl'
      simp only [clowSeqOfMatching, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hc
      obtain ⟨h, hh, rfl⟩ := hc
      exact orbitVerts_nodup_pairs M h
    · rw [List.pairwise_map, List.pairwise_map]
      refine hpw.imp_of_mem fun {c₁ c₂} hc₁ hc₂ hlt => ?_
      simp only [clowSeqOfMatching, List.mem_map, List.mem_attach, true_and,
        Subtype.exists] at hc₁ hc₂
      obtain ⟨h₁, hh₁, rfl⟩ := hc₁
      obtain ⟨h₂, hh₂, rfl⟩ := hc₂
      intro r hr₁ hr₂
      have h1in2 : h₁ ∈ (orbitVerts M h₂).map pairIdx := by
        have hrin := mem_orbitVerts_pairIdx_iff_same_orbit M r h₂
          (by simpa [clowOfHead, Clow.verts_eq_cons, orbitVerts] using hr₂)
        have hr1 : r ∈ (orbitVerts M h₁).map pairIdx := by
          simpa [clowOfHead, Clow.verts_eq_cons, orbitVerts] using hr₁
        have h1_in_r : h₁ ∈ (orbitVerts M r).map pairIdx :=
          (mem_orbitVerts_pairIdx_iff_same_orbit M r h₁ hr1 h₁).mpr
            (List.mem_map.mpr ⟨evenVert h₁, by simp [orbitVerts], pairIdx_evenVert h₁⟩)
        exact (hrin h₁).mp h1_in_r
      have hle : h₂ ≤ h₁ := by
        obtain ⟨v, hv, hvp⟩ := List.mem_map.mp h1in2
        rw [← hvp]
        exact (clowOfHead M h₂ (List.mem_filter.mp hh₂).2).head_le_pairIdx_of_mem_verts hv
      exact not_lt_of_ge hle hlt
  have hcover : ∀ r : Fin m, r ∈ ((clowSeqOfMatching M).flatMap Clow.verts).map pairIdx := by
    intro r
    let S : Finset (Fin m) := ((orbitVerts M r).map pairIdx).toFinset
    have hSne : S.Nonempty := ⟨r, List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨evenVert r, by simp [orbitVerts], pairIdx_evenVert r⟩)⟩
    let h := S.min' hSne
    have hh_mem : h ∈ (orbitVerts M r).map pairIdx := List.mem_toFinset.mp (Finset.min'_mem S hSne)
    have hsame := mem_orbitVerts_pairIdx_iff_same_orbit M h r hh_mem
    have hhead : isOrbitHead M h = true := by
      simp only [isOrbitHead, List.all_eq_true, decide_eq_true_eq]
      intro w hw
      have hwp : pairIdx w ∈ (orbitVerts M h).map pairIdx :=
        List.mem_map.mpr ⟨w, List.mem_cons_of_mem _ hw, rfl⟩
      have hle : h ≤ pairIdx w :=
        Finset.min'_le S (pairIdx w) (List.mem_toFinset.mpr ((hsame (pairIdx w)).mp hwp))
      have hne : pairIdx w ≠ h := by
        intro hEq
        have hnd := orbitVerts_nodup_pairs M h
        simp only [orbitVerts, List.map_cons, pairIdx_evenVert, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_map.mpr ⟨w, hw, hEq⟩)
      exact lt_of_le_of_ne hle hne.symm
    have hr_in_h : r ∈ (orbitVerts M h).map pairIdx :=
      (hsame r).mpr (List.mem_map.mpr ⟨evenVert r, by simp [orbitVerts], pairIdx_evenVert r⟩)
    obtain ⟨v, hv, hvp⟩ := List.mem_map.mp hr_in_h
    refine List.mem_map.mpr ⟨v, List.mem_flatMap.mpr ⟨clowOfHead M h hhead, ?_, hv⟩, hvp⟩
    simp only [clowSeqOfMatching, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    exact ⟨h, List.mem_filter.mpr ⟨List.mem_finRange h, hhead⟩, rfl⟩
  have hlen_eq : ((clowSeqOfMatching M).map Clow.len).sum = m := by
    rw [← length_flatMap_verts]
    have hcard : (((clowSeqOfMatching M).flatMap Clow.verts).map pairIdx).toFinset.card = m := by
      have huniv : (((clowSeqOfMatching M).flatMap Clow.verts).map pairIdx).toFinset =
          Finset.univ := by
        ext r; simp [hcover r]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    rw [List.toFinset_card_of_nodup hnd_pairs, List.length_map] at hcard
    exact hcard
  exact ⟨⟨hpw, hlen_eq⟩, hnd_pairs⟩

private lemma matchingOfSimpleClowSeq_edge {m : ℕ} (cs : List (Clow m))
    (hvalid : ValidClowSeq m cs) (hsimp : IsSimpleClowSeq cs)
    (c : Clow m) (hc : c ∈ cs) (j : ℕ) (hj : j < c.len) :
    nextEntry (matchingOfSimpleClowSeq cs hvalid hsimp) (c.verts[j]'hj) =
      c.verts[(j + 1) % c.len]'(Nat.mod_lt _ c.len_pos) := by
  obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hc
  set off := (pre.map Clow.len).sum
  have hsum_all : ((pre ++ c :: suf).map Clow.len).sum = m := hvalid.2
  have hbound : off + ((c :: suf).map Clow.len).sum ≤ m := by
    simp only [List.map_append, List.sum_append] at hsum_all; omega
  have hpos_j : off + j < m := by
    simp only [List.map_cons, List.sum_cons] at hbound; omega
  set r : Fin m := ⟨off + j, hpos_j⟩
  set π₀ := simpleBasePerm (pre ++ c :: suf) hvalid hsimp
  set sh := clowSeqShift 0 (pre ++ c :: suf) (by rw [zero_add, hvalid.2])
  set π := π₀ * sh
  have hsh_eq : ∀ x : Fin (2 * m), 2 * off ≤ x.val → x.val < 2 * (off + c.len) →
      sh x = blockShift off c.len c.len_pos
        (by simp only [List.map_cons, List.sum_cons] at hbound; omega) x := by
    have hgen : ∀ (a : ℕ) (l₁ l₂ : List (Clow m))
        (h12 : a + ((l₁ ++ l₂).map Clow.len).sum ≤ m) (x : Fin (2 * m)),
        2 * (a + (l₁.map Clow.len).sum) ≤ x.val →
          clowSeqShift a (l₁ ++ l₂) h12 x =
            clowSeqShift (a + (l₁.map Clow.len).sum) l₂
              (by simp only [List.map_append, List.sum_append] at h12; omega) x := by
      intro a l₁
      induction l₁ generalizing a with
      | nil =>
        intro l₂ h12 x _
        exact congrFun
          (congrArg DFunLike.coe (clowSeqShift_congr_off (Nat.add_zero a).symm l₂ _ _)) x
      | cons d ds ih =>
        intro l₂ h12 x hx
        simp only [List.cons_append, clowSeqShift, Equiv.Perm.mul_apply]
        have hstep := ih (a + d.len) l₂
          (by simp only [List.cons_append, List.map_cons, List.sum_cons] at h12; omega) x
          (by simp only [List.map_cons, List.sum_cons] at hx; omega)
        have hrew : a + ((d :: ds).map Clow.len).sum = a + d.len + (ds.map Clow.len).sum := by
          simp only [List.map_cons, List.sum_cons]; omega
        rw [hstep]
        set pTail := clowSeqShift (a + d.len + (ds.map Clow.len).sum) l₂
          (by simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at h12
              omega)
        have hge : 2 * (a + d.len) ≤ (pTail x).val := by
          by_contra hlt
          simp only [not_le] at hlt
          have hfix : pTail (pTail x) = pTail x :=
            clowSeqShift_outside (a + d.len + (ds.map Clow.len).sum) l₂ _
              (pTail x) (Or.inl (by omega))
          have hinv : pTail x = x := by
            have := congrArg (pTail.symm : Fin (2 * m) → Fin (2 * m)) hfix
            simpa only [Equiv.symm_apply_apply] using this
          have hval := congrArg Fin.val hinv
          simp only [List.map_cons, List.sum_cons] at hx
          omega
        simp only [blockShift, finShift, Equiv.coe_fn_mk]
        rw [dite_eq_right (by omega)]
        exact congrFun (congrArg DFunLike.coe (clowSeqShift_congr_off hrew.symm l₂ _ _)) x
    intro x hx1 hx2
    have h1 := hgen 0 pre (c :: suf) (by rw [zero_add, hvalid.2]) x (by simpa using hx1)
    simp only [zero_add] at h1
    rw [h1, clowSeqShift_inside_head off c suf hbound x ⟨hx1, hx2⟩]
  have hget_pre : ∀ k (hk : k < c.len),
      ((pre ++ c :: suf).flatMap Clow.verts)[off + k]'(by
          rw [length_flatMap_verts, hvalid.2]; simp only [List.map_cons, List.sum_cons] at hbound
          omega) =
        c.verts[k]'hk := by
    intro k hk
    simp only [List.flatMap_append,
      List.getElem_append_right (show (pre.flatMap Clow.verts).length ≤ off + k by
        rw [length_flatMap_verts]; omega),
      length_flatMap_verts, off, Nat.add_sub_cancel_left, List.flatMap_cons,
      List.getElem_append_left (show k < c.verts.length from hk)]
    rfl
  have hπ_even : π (evenVert r) = pairMate (c.verts[j]'hj) := by
    simp only [π, Equiv.Perm.mul_apply]
    rw [hsh_eq (evenVert r) (by simp [evenVert_val, r]) (by simp [evenVert_val, r]; omega)]
    have hsh_ev : blockShift off c.len c.len_pos
        (by simp only [List.map_cons, List.sum_cons] at hbound; omega) (evenVert r) =
        oddVert r := by
      ext
      simp only [blockShift, finShift, Equiv.coe_fn_mk]
      rw [dite_eq_left (by simp [evenVert_val, r]; omega),
        dite_eq_left (by simp [evenVert_val, r]; omega)]
      simp [evenVert_val, oddVert_val]
    rw [hsh_ev, simpleBasePerm_oddVert, hget_pre j hj]
  have hπ_odd : π (oddVert r) =
      c.verts[(j + 1) % c.len]'(Nat.mod_lt _ c.len_pos) := by
    simp only [π, Equiv.Perm.mul_apply]
    rw [hsh_eq (oddVert r) (by simp [oddVert_val, r]; omega) (by simp [oddVert_val, r]; omega)]
    by_cases hlt : j + 1 < c.len
    · have hsh_od : blockShift off c.len c.len_pos
          (by simp only [List.map_cons, List.sum_cons] at hbound; omega) (oddVert r) =
          evenVert ⟨off + (j + 1), by
            simp only [List.map_cons, List.sum_cons] at hbound; omega⟩ := by
        ext
        simp only [blockShift, finShift, Equiv.coe_fn_mk]
        rw [dite_eq_left (by simp [oddVert_val, r]; omega),
          dite_eq_left (by simp [oddVert_val, r]; omega)]
        simp only [oddVert_val, evenVert_val, r]; omega
      rw [hsh_od, simpleBasePerm_evenVert, hget_pre (j + 1) hlt]
      simp only [Nat.mod_eq_of_lt hlt]
      rfl
    · have hsh_od : blockShift off c.len c.len_pos
          (by simp only [List.map_cons, List.sum_cons] at hbound; omega) (oddVert r) =
          evenVert ⟨off + 0, by
            simp only [List.map_cons, List.sum_cons] at hbound; omega⟩ := by
        ext
        simp only [blockShift, finShift, Equiv.coe_fn_mk]
        rw [dite_eq_left (by simp [oddVert_val, r]; omega),
          dite_eq_right (by simp [oddVert_val, r]; omega)]
        simp only [evenVert_val]; omega
      have hmod : (j + 1) % c.len = 0 := by
        have : j + 1 = c.len := by omega
        rw [this, Nat.mod_self]
      rw [hsh_od, simpleBasePerm_evenVert, hget_pre 0 c.len_pos]
      simp only [hmod]
      rfl
  rw [nextEntry_apply, ← hπ_even]
  dsimp only [matchingOfSimpleClowSeq]
  rw [PerfectMatching.val_mk]
  change (π * pairMatePerm m * π⁻¹) (π (evenVert r)) = _
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, pairMatePerm_apply,
    pairMate_evenVert, hπ_odd]

private lemma matchingOfSimpleClowSeq_clowSeqOfMatching {m : ℕ}
    (M : PerfectMatching (Fin (2 * m))) :
    matchingOfSimpleClowSeq (clowSeqOfMatching M) (clowSeqOfMatching_valid_and_simple M).1
      (clowSeqOfMatching_valid_and_simple M).2 = M := by
  set cs := clowSeqOfMatching M
  have hvs := clowSeqOfMatching_valid_and_simple M
  set M' := matchingOfSimpleClowSeq cs hvs.1 hvs.2
  have hset : ∀ a : Fin (2 * m), a ∉ (cs.flatMap Clow.verts).map pairMate →
      M'.val a ∈ (cs.flatMap Clow.verts).map pairMate := by
    intro a ha
    have hcov : pairIdx a ∈ ((cs.flatMap Clow.verts).map pairIdx) := by
      have huniv : ((cs.flatMap Clow.verts).map pairIdx).toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hvs.2, List.length_map, length_flatMap_verts, hvs.1.2,
          Fintype.card_fin]
      exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ (pairIdx a))
    obtain ⟨v, hv, hvp⟩ := List.mem_map.mp hcov
    have hav : a = v := by
      rcases (pairIdx_eq_iff a v).mp hvp.symm with h | h
      · exact h
      · exact absurd (List.mem_map.mpr ⟨v, hv, h.symm⟩) ha
    subst hav
    obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvc
    have hj' : j < c.len := hj
    let prev := (j + c.len - 1) % c.len
    have hprev_lt : prev < c.len := Nat.mod_lt _ c.len_pos
    have hnext_prev : (prev + 1) % c.len = j := by
      by_cases hj0 : j = 0
      · subst hj0
        have hlt1 : c.len - 1 < c.len := Nat.sub_lt c.len_pos Nat.one_pos
        have hprev_eq : prev = c.len - 1 := by
          dsimp only [prev]; rw [zero_add, Nat.mod_eq_of_lt hlt1]
        rw [hprev_eq, Nat.sub_add_cancel c.len_pos, Nat.mod_self]
      · have hprev_eq : prev = j - 1 := by
          have : j + c.len - 1 = (j - 1) + c.len := by omega
          simp [prev, this, Nat.mod_eq_of_lt (by omega : j - 1 < c.len)]
        rw [hprev_eq, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hj']
    have hedge := matchingOfSimpleClowSeq_edge cs hvs.1 hvs.2 c hc prev hprev_lt
    rw [nextEntry_apply] at hedge
    have hM' : M'.val (c.verts[j]'hj) = pairMate (c.verts[prev]'hprev_lt) := by
      have h1 : M'.val (pairMate (c.verts[prev]'hprev_lt)) = c.verts[j]'hj := by
        simpa only [hnext_prev] using hedge
      exact (M'.apply_eq_comm.mp h1)
    rw [hM']
    exact List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem _⟩, rfl⟩
  refine PerfectMatching.ext_of_eqOn
    (s := {x | x ∈ (cs.flatMap Clow.verts).map pairMate}) hset fun x hx => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvc
  have hj' : j < c.len := hj
  have hedge := matchingOfSimpleClowSeq_edge cs hvs.1 hvs.2 c hc j hj'
  rw [nextEntry_apply] at hedge
  refine hedge.trans ?_
  simp only [cs, clowSeqOfMatching, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hc
  obtain ⟨h, hh, rfl⟩ := hc
  have horb_len : (clowOfHead M h (List.mem_filter.mp hh).2).len = (orbitVerts M h).length := rfl
  have hget1 : (clowOfHead M h (List.mem_filter.mp hh).2).verts[j]'hj =
      (nextEntry M)^[j] (evenVert h) := orbitVerts_getElem M h j (by simpa [horb_len] using hj')
  have hget2 : (clowOfHead M h (List.mem_filter.mp hh).2).verts[(j + 1) % (orbitVerts M h).length]'(
      Nat.mod_lt _ (by simp [orbitVerts])) =
      (nextEntry M)^[(j + 1) % (orbitVerts M h).length] (evenVert h) :=
    orbitVerts_getElem M h _ (Nat.mod_lt _ (by simp [orbitVerts]))
  refine hget2.trans ?_
  rw [← iterate_mod_orbitLen M h (j + 1), Function.iterate_succ_apply', ← hget1,
    nextEntry_apply]

private lemma list_eq_of_perm_of_pairwise_lt {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => absurd h.length_eq (by simp)
  | _ :: _, [], h, _, _ => absurd h.length_eq (by simp)
  | a :: l₁, b :: l₂, hperm, hpw1, hpw2 => by
    rw [List.pairwise_cons] at hpw1 hpw2
    have ha_mem : a ∈ b :: l₂ := hperm.subset (List.mem_cons_self ..)
    have hb_mem : b ∈ a :: l₁ := hperm.symm.subset (List.mem_cons_self ..)
    have hab : a = b := by
      rcases List.mem_cons.mp ha_mem with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb_mem with rfl | hb'
        · rfl
        · exact absurd (lt_trans (hpw2.1 a ha') (hpw1.1 b hb')) (lt_irrefl _)
    subst hab
    rw [list_eq_of_perm_of_pairwise_lt (hperm.cons_inv) hpw1.2 hpw2.2]

private lemma clowSeqOfMatching_matchingOfSimpleClowSeq {m : ℕ} (cs : List (Clow m))
    (hvalid : ValidClowSeq m cs) (hsimp : IsSimpleClowSeq cs) :
    clowSeqOfMatching (matchingOfSimpleClowSeq cs hvalid hsimp) = cs := by
  set M := matchingOfSimpleClowSeq cs hvalid hsimp
  have horb_of_mem : ∀ c ∈ cs,
      orbitVerts M c.head = c.verts ∧ isOrbitHead M c.head = true := by
    intro c hc
    have hiter : ∀ k : ℕ, (nextEntry M)^[k] (evenVert c.head) =
        c.verts[k % c.len]'(Nat.mod_lt _ c.len_pos) := by
      intro k
      induction k with
      | zero => simp [Clow.verts_eq_cons]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih,
          matchingOfSimpleClowSeq_edge cs hvalid hsimp c hc (k % c.len)
            (Nat.mod_lt _ c.len_pos)]
        congr 1
        simp [Nat.add_mod]
    have hlen_orb : (orbitVerts M c.head).length = c.len := by
      have hcl := orbitVerts_closed M c.head
      have hle1 : (orbitVerts M c.head).length ≤ c.len := by
        by_contra hgt
        simp only [not_le] at hgt
        have h1 := hcl.2 c.len c.len_pos hgt
        rw [hiter c.len] at h1
        simp only [Nat.mod_self] at h1
        exact h1 rfl
      have hle2 : c.len ≤ (orbitVerts M c.head).length := by
        by_contra hlt
        simp only [not_le] at hlt
        have h0 := hcl.1
        rw [hiter] at h0
        simp only [Nat.mod_eq_of_lt hlt] at h0
        have hpos : 0 < (orbitVerts M c.head).length := by simp [orbitVerts]
        obtain ⟨k, hkL⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        have hk : k < c.steps.length := by rw [Clow.len_eq_succ] at hlt; omega
        have hstep_mem : c.verts[(orbitVerts M c.head).length]'hlt ∈ c.steps := by
          simp only [hkL, Clow.verts_eq_cons, List.getElem_cons_succ]
          exact List.getElem_mem hk
        have hgt := c.head_lt _ hstep_mem
        have h0' : c.verts[(orbitVerts M c.head).length]'hlt = evenVert c.head := h0
        rw [h0', pairIdx_evenVert] at hgt
        exact lt_irrefl _ hgt
      omega
    have horb_eq : orbitVerts M c.head = c.verts := by
      refine List.ext_getElem (by rw [hlen_orb]; rfl) fun j hj₁ hj₂ => ?_
      rw [orbitVerts_getElem M c.head j hj₁, hiter j]
      simp only [Nat.mod_eq_of_lt (show j < c.len by omega)]
    refine ⟨horb_eq, ?_⟩
    simp only [isOrbitHead, List.all_eq_true, decide_eq_true_eq]
    intro w hw
    have htr : traceSteps M (evenVert c.head) (2 * m) (evenVert c.head) = c.steps :=
      (List.cons.inj horb_eq).2
    exact c.head_lt w (htr ▸ hw)
  have hhead_iff : ∀ h : Fin m, isOrbitHead M h = true ↔ h ∈ cs.map Clow.head := by
    intro h
    constructor
    · intro hh
      have hcov : h ∈ (cs.flatMap Clow.verts).map pairIdx := by
        have huniv : ((cs.flatMap Clow.verts).map pairIdx).toFinset = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [List.toFinset_card_of_nodup hsimp, List.length_map, length_flatMap_verts, hvalid.2,
            Fintype.card_fin]
        exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ h)
      obtain ⟨v, hv, hvp⟩ := List.mem_map.mp hcov
      obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hv
      have hsame := mem_orbitVerts_pairIdx_iff_same_orbit M h c.head
        (by rw [(horb_of_mem c hc).1]; exact List.mem_map.mpr ⟨v, hvc, hvp⟩)
      have hle1 : c.head ≤ h := hvp ▸ c.head_le_pairIdx_of_mem_verts hvc
      have hle2 : h ≤ c.head := by
        have hcin : c.head ∈ (orbitVerts M h).map pairIdx :=
          (hsame c.head).mpr (by rw [(horb_of_mem c hc).1]; simp [Clow.verts_eq_cons])
        obtain ⟨u, hu, hup⟩ := List.mem_map.mp hcin
        rw [← hup]
        exact (clowOfHead M h hh).head_le_pairIdx_of_mem_verts hu
      have heq : h = c.head := le_antisymm hle2 hle1
      exact List.mem_map.mpr ⟨c, hc, heq.symm⟩
    · intro hm
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
      exact (horb_of_mem c hc).2
  have hheads_eq : (List.finRange m).filter (isOrbitHead M) = cs.map Clow.head := by
    refine list_eq_of_perm_of_pairwise_lt ?_
      (List.Pairwise.filter _ (List.pairwise_lt_finRange m))
      (List.pairwise_map.mpr hvalid.1)
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _)
      ((List.pairwise_map.mpr hvalid.1).imp ne_of_lt).nodup).mpr fun h => ?_
    simp [hhead_iff]
  refine List.ext_getElem (by
      rw [clowSeqOfMatching, List.length_map, List.length_attach, hheads_eq, List.length_map])
    fun j hj₁ hj₂ => ?_
  have hj_f : j < ((List.finRange m).filter (isOrbitHead M)).length := by
    simpa [clowSeqOfMatching] using hj₁
  have hhj_eq : ((List.finRange m).filter (isOrbitHead M))[j]'hj_f = (cs[j]'hj₂).head := by
    have := congrArg (fun l => l[j]?) hheads_eq
    simp only [List.getElem?_eq_getElem hj_f, List.getElem?_map, List.getElem?_eq_getElem hj₂,
      Option.map_some, Option.some.injEq] at this
    exact this
  simp only [clowSeqOfMatching, List.getElem_map, List.getElem_attach]
  apply Clow.ext
  · exact hhj_eq
  · dsimp only [clowOfHead]
    rw [hhj_eq]
    exact (List.cons.inj (horb_of_mem (cs[j]'hj₂) (List.getElem_mem hj₂)).1).2

/-- **Simple clow sequences sum to the canonical Pfaffian**: over any commutative ring `R` and any
alternating matrix `A : Matrix (Fin (2 * m)) (Fin (2 * m)) R`, summing `clowSeqWeight A` over all
simple valid clow sequences yields `pfaffianEven A`. -/
theorem sum_simple_clowSeq_eq_pfaffianEven {m : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : IsAlternating A) :
    ∑ cs ∈ (clowSeqsFinset m).filter IsSimpleClowSeq, clowSeqWeight A cs = pfaffianEven A := by
  rw [pfaffianEven_eq_sum]
  refine Finset.sum_bij
    (fun cs hcs => matchingOfSimpleClowSeq cs
      ((mem_clowSeqsFinset_iff m cs).mp (Finset.mem_filter.mp hcs).1)
      (Finset.mem_filter.mp hcs).2)
    (fun _ _ => Finset.mem_univ _)
    (fun cs₁ h₁ cs₂ h₂ hEq => by
      have h1 := clowSeqOfMatching_matchingOfSimpleClowSeq cs₁
        ((mem_clowSeqsFinset_iff m cs₁).mp (Finset.mem_filter.mp h₁).1)
        (Finset.mem_filter.mp h₁).2
      have h2 := clowSeqOfMatching_matchingOfSimpleClowSeq cs₂
        ((mem_clowSeqsFinset_iff m cs₂).mp (Finset.mem_filter.mp h₂).1)
        (Finset.mem_filter.mp h₂).2
      rw [← h1, ← h2, hEq])
    (fun M _ => by
      have hvs := clowSeqOfMatching_valid_and_simple M
      exact ⟨clowSeqOfMatching M,
        Finset.mem_filter.mpr ⟨(mem_clowSeqsFinset_iff m _).mpr hvs.1, hvs.2⟩,
        matchingOfSimpleClowSeq_clowSeqOfMatching M⟩)
    (fun cs hcs => clowSeqWeight_eq_pfaffianTerm hA cs
      ((mem_clowSeqsFinset_iff m cs).mp (Finset.mem_filter.mp hcs).1)
      (Finset.mem_filter.mp hcs).2)

end Papers.arxiv_2509_12347
