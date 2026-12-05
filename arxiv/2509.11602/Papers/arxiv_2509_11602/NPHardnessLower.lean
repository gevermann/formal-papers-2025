module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11602.Factorization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Separated Length-3 Gadget Lower Bound for Theorem 1 (NP-Hardness of `ĉ(T)`)

This module develops the general digram-gadget lower bound used in our polynomial-time reduction
from Vertex Cover to computing `ĉ(T)` (**Theorem 1**, `main.tex:136-138`):

1. **Separated length-3 gadget string (`gadgetString`)**: given distinct 3-symbol gadgets
   `g_r = (x_r, y_r, z_r)` with pairwise distinct non-separator symbols (`% 4 ≠ 3`), concatenate
   `[x_r, y_r, z_r, 4 * r + 3]` for `0 ≤ r < M`.
2. **Exact ICS lower bound (`gadget_refStructure_lower`)**: for every `ValidReferenceStructure` on
   `gadgetString gs`, the set `D` of digrams appearing as length-2 factors satisfies
   `4 * gs.length + D.card ≤ F.length + S.numTypeC + (coveredGadgets gs D).card`.

## Main definitions

* `Papers.arxiv_2509_11602.gadgetString`: separated length-3 gadget string.
* `Papers.arxiv_2509_11602.GoodGadgets`: admissibility conditions for separated gadgets.
* `Papers.arxiv_2509_11602.coveredGadgets`: indices of gadgets covered by a digram set `D`.

## Main results

* `Papers.arxiv_2509_11602.length_gadgetString`: length formula `4 * gs.length`.
* `Papers.arxiv_2509_11602.gadgetString_getElem_0`, `_1`, `_2`, `_3`: exact offset lookups.
* `Papers.arxiv_2509_11602.gadget_refStructure_lower`: digram lower bound for any valid
  reference structure on `gadgetString gs`.
-/

public section

namespace Papers.arxiv_2509_11602

/-! ### Separated Length-3 Gadget String and Exact ICS Lower Bound -/

/-- Separated length-3 gadget string: concatenates `[x_r, y_r, z_r, 4 * r + 3]` for each
`((x_r, y_r, z_r), r) ∈ gs.zipIdx`. -/
@[expose]
def gadgetString (gs : List (ℕ × ℕ × ℕ)) : List ℕ :=
  gs.zipIdx.flatMap fun p => [p.1.1, p.1.2.1, p.1.2.2, 4 * p.2 + 3]

/-- Admissibility conditions on a list of length-3 gadgets: nonempty, deduplicated, each triple
consists of 3 pairwise distinct non-separator symbols (`% 4 ≠ 3`). -/
def GoodGadgets (gs : List (ℕ × ℕ × ℕ)) : Prop :=
  gs ≠ [] ∧ gs.Nodup ∧
  ∀ g ∈ gs, g.1 % 4 ≠ 3 ∧ g.2.1 % 4 ≠ 3 ∧ g.2.2 % 4 ≠ 3 ∧
    g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2

/-- Finset of gadget indices `r : Fin gs.length` covered by at least one digram in `D`. -/
def coveredGadgets (gs : List (ℕ × ℕ × ℕ)) (D : Finset (ℕ × ℕ)) : Finset (Fin gs.length) :=
  Finset.univ.filter fun r : Fin gs.length =>
    (gs[r.1].1, gs[r.1].2.1) ∈ D ∨ (gs[r.1].2.1, gs[r.1].2.2) ∈ D

/-- Unfolding characterization of `GoodGadgets`. -/
theorem goodGadgets_iff (gs : List (ℕ × ℕ × ℕ)) :
    GoodGadgets gs ↔
      gs ≠ [] ∧ gs.Nodup ∧
      ∀ g ∈ gs, g.1 % 4 ≠ 3 ∧ g.2.1 % 4 ≠ 3 ∧ g.2.2 % 4 ≠ 3 ∧
        g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2 :=
  Iff.rfl

/-- Membership characterization of `coveredGadgets`. -/
theorem mem_coveredGadgets_iff (gs : List (ℕ × ℕ × ℕ)) (D : Finset (ℕ × ℕ)) (r : Fin gs.length) :
    r ∈ coveredGadgets gs D ↔
      (gs[r.1].1, gs[r.1].2.1) ∈ D ∨ (gs[r.1].2.1, gs[r.1].2.2) ∈ D := by
  simp [coveredGadgets]

/-- Length of `gadgetString gs` is `4 * gs.length`. -/
theorem length_gadgetString (gs : List (ℕ × ℕ × ℕ)) :
    (gadgetString gs).length = 4 * gs.length := by
  unfold gadgetString
  have h : ∀ (l : List ((ℕ × ℕ × ℕ) × ℕ)),
      (l.flatMap fun p => [p.1.1, p.1.2.1, p.1.2.2, 4 * p.2 + 3]).length = 4 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons _ _ ih => simp [ih]; omega
  rw [h, List.length_zipIdx]

private theorem gadgetString_getElem_aux (gs : List (ℕ × ℕ × ℕ)) (r o : ℕ) (hr : r < gs.length)
    (ho : o < 4) :
    (gadgetString gs)[4 * r + o]'(by rw [length_gadgetString]; omega) =
      if o = 0 then (gs[r]'hr).1
      else if o = 1 then (gs[r]'hr).2.1
      else if o = 2 then (gs[r]'hr).2.2
      else 4 * r + 3 := by
  have hgen : ∀ (l : List ((ℕ × ℕ × ℕ) × ℕ)) (r o : ℕ) (hr : r < l.length) (ho : o < 4)
      (hpos : 4 * r + o < (l.flatMap fun p => [p.1.1, p.1.2.1, p.1.2.2, 4 * p.2 + 3]).length),
      (l.flatMap fun p => [p.1.1, p.1.2.1, p.1.2.2, 4 * p.2 + 3])[4 * r + o]'hpos =
        if o = 0 then (l[r]'hr).1.1
        else if o = 1 then (l[r]'hr).1.2.1
        else if o = 2 then (l[r]'hr).1.2.2
        else 4 * (l[r]'hr).2 + 3 := by
    intro l
    induction l with
    | nil => intro r _ hr; simp at hr
    | cons a tl ih =>
      intro r o hr ho hpos
      simp only [List.flatMap_cons] at hpos ⊢
      cases r with
      | zero =>
        rw [List.getElem_append_left (by simp; omega)]
        rcases (show o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
      | succ r =>
        rw [List.getElem_append_right (by simp; omega)]
        have hpos' : 4 * r + o <
            (tl.flatMap fun p => [p.1.1, p.1.2.1, p.1.2.2, 4 * p.2 + 3]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hpos; omega
        have hsub : 4 * (r + 1) + o - [a.1.1, a.1.2.1, a.1.2.2, 4 * a.2 + 3].length =
            4 * r + o := by
          simp; omega
        simp only [hsub]
        exact ih r o (by simp at hr; omega) ho hpos'
  have h1 := hgen gs.zipIdx r o (by simp [hr]) ho (by
    change 4 * r + o < (gadgetString gs).length; rw [length_gadgetString]; omega)
  have hzip : gs.zipIdx[r]'(by simp [hr]) = (gs[r]'hr, r) := by simp [List.getElem_zipIdx]
  simpa only [gadgetString, hzip] using h1

/-- Offset 0 in block `r` of `gadgetString gs` is `gs[r].1`. -/
theorem gadgetString_getElem_0 (gs : List (ℕ × ℕ × ℕ)) {r : ℕ} (hr : r < gs.length) :
    (gadgetString gs)[4 * r]'(by rw [length_gadgetString]; omega) = (gs[r]'hr).1 := by
  simpa using gadgetString_getElem_aux gs r 0 hr (by omega)

/-- Offset 1 in block `r` of `gadgetString gs` is `gs[r].2.1`. -/
theorem gadgetString_getElem_1 (gs : List (ℕ × ℕ × ℕ)) {r : ℕ} (hr : r < gs.length) :
    (gadgetString gs)[4 * r + 1]'(by rw [length_gadgetString]; omega) = (gs[r]'hr).2.1 := by
  simpa using gadgetString_getElem_aux gs r 1 hr (by omega)

/-- Offset 2 in block `r` of `gadgetString gs` is `gs[r].2.2`. -/
theorem gadgetString_getElem_2 (gs : List (ℕ × ℕ × ℕ)) {r : ℕ} (hr : r < gs.length) :
    (gadgetString gs)[4 * r + 2]'(by rw [length_gadgetString]; omega) = (gs[r]'hr).2.2 := by
  simpa using gadgetString_getElem_aux gs r 2 hr (by omega)

/-- Offset 3 in block `r` of `gadgetString gs` is the separator `4 * r + 3`. -/
theorem gadgetString_getElem_3 (gs : List (ℕ × ℕ × ℕ)) {r : ℕ} (hr : r < gs.length) :
    (gadgetString gs)[4 * r + 3]'(by rw [length_gadgetString]; omega) = 4 * r + 3 := by
  simpa using gadgetString_getElem_aux gs r 3 hr (by omega)

/-- Exact character lookup in `gadgetString gs` at arbitrary index `pos`. -/
theorem gadgetString_getElem (gs : List (ℕ × ℕ × ℕ)) {pos : ℕ}
    (hpos : pos < (gadgetString gs).length) :
    (gadgetString gs)[pos]'hpos =
      if pos % 4 = 0 then (gs[pos / 4]'(by rw [length_gadgetString] at hpos; omega)).1
      else if pos % 4 = 1 then (gs[pos / 4]'(by rw [length_gadgetString] at hpos; omega)).2.1
      else if pos % 4 = 2 then (gs[pos / 4]'(by rw [length_gadgetString] at hpos; omega)).2.2
      else 4 * (pos / 4) + 3 := by
  have hr : pos / 4 < gs.length := by rw [length_gadgetString] at hpos; omega
  have h := gadgetString_getElem_aux gs (pos / 4) (pos % 4) hr (Nat.mod_lt _ (by omega))
  have heq : 4 * (pos / 4) + pos % 4 = pos := Nat.div_add_mod pos 4
  simpa only [heq] using h

private theorem gadgetString_sep_unique {gs : List (ℕ × ℕ × ℕ)} (hgood : GoodGadgets gs)
    {r pos : ℕ} (_hr : r < gs.length) (hpos : pos < (gadgetString gs).length)
    (heq : (gadgetString gs)[pos]'hpos = 4 * r + 3) : pos = 4 * r + 3 := by
  rw [gadgetString_getElem gs hpos] at heq
  have hq : pos / 4 < gs.length := by rw [length_gadgetString] at hpos; omega
  have hg := hgood.2.2 (gs[pos / 4]'hq) (List.getElem_mem hq)
  rcases (show pos % 4 = 0 ∨ pos % 4 = 1 ∨ pos % 4 = 2 ∨ pos % 4 = 3 by omega) with
    h0 | h1 | h2 | h3
  · simp only [h0, ↓reduceIte] at heq; omega
  · simp only [h1, Nat.one_ne_zero, ↓reduceIte] at heq; omega
  · simp only [h2, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte] at heq; omega
  · simp only [h3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte] at heq; omega

private theorem gadgetString_triple_unique {gs : List (ℕ × ℕ × ℕ)} (hgood : GoodGadgets gs)
    {r p : ℕ} (hr : r < gs.length) (hp : p + 3 ≤ (gadgetString gs).length)
    (heq : slice (gadgetString gs) p (p + 3) =
      [(gs[r]'hr).1, (gs[r]'hr).2.1, (gs[r]'hr).2.2]) : p = 4 * r := by
  have hlen : (gadgetString gs).length = 4 * gs.length := length_gadgetString gs
  have hget : ∀ o (ho : o < 3), (gadgetString gs)[p + o]'(by omega) =
      ([(gs[r]'hr).1, (gs[r]'hr).2.1, (gs[r]'hr).2.2])[o]'(by simp [ho]) := by
    intro o ho
    have h0 : (slice (gadgetString gs) p (p + 3))[o]'(by rw [length_slice hp]; omega) =
        ([(gs[r]'hr).1, (gs[r]'hr).2.1, (gs[r]'hr).2.2])[o]'(by simp [ho]) := by
      simp [heq]
    rw [getElem_slice] at h0; exact h0
  have hgr := hgood.2.2 (gs[r]'hr) (List.getElem_mem hr)
  have hmod : ∀ o (ho : o < 3), ((gadgetString gs)[p + o]'(by omega)) % 4 ≠ 3 := by
    intro o ho
    rw [hget o ho]
    rcases (show o = 0 ∨ o = 1 ∨ o = 2 by omega) with rfl | rfl | rfl
    · exact hgr.1
    · exact hgr.2.1
    · exact hgr.2.2.1
  have hpmod : p % 4 = 0 := by
    by_contra hne
    have : (p + 0) % 4 = 3 ∨ (p + 1) % 4 = 3 ∨ (p + 2) % 4 = 3 := by omega
    rcases this with h0 | h1 | h2
    · have hc := hmod 0 (by omega)
      have hr' : (p + 0) / 4 < gs.length := by omega
      have hv : (gadgetString gs)[p + 0]'(by omega) =
          (gadgetString gs)[4 * ((p + 0) / 4) + 3]'(by rw [length_gadgetString]; omega) := by
        congr 1; omega
      rw [hv, gadgetString_getElem_3 gs hr'] at hc; omega
    · have hc := hmod 1 (by omega)
      have hr' : (p + 1) / 4 < gs.length := by omega
      have hv : (gadgetString gs)[p + 1]'(by omega) =
          (gadgetString gs)[4 * ((p + 1) / 4) + 3]'(by rw [length_gadgetString]; omega) := by
        congr 1; omega
      rw [hv, gadgetString_getElem_3 gs hr'] at hc; omega
    · have hc := hmod 2 (by omega)
      have hr' : (p + 2) / 4 < gs.length := by omega
      have hv : (gadgetString gs)[p + 2]'(by omega) =
          (gadgetString gs)[4 * ((p + 2) / 4) + 3]'(by rw [length_gadgetString]; omega) := by
        congr 1; omega
      rw [hv, gadgetString_getElem_3 gs hr'] at hc; omega
  have hq : p / 4 < gs.length := by omega
  have h0 : (gs[p / 4]'hq).1 = (gs[r]'hr).1 := by
    have h := hget 0 (by omega)
    have hv : (gadgetString gs)[p + 0]'(by omega) =
        (gadgetString gs)[4 * (p / 4)]'(by rw [length_gadgetString]; omega) := by congr 1; omega
    rw [hv, gadgetString_getElem_0 gs hq] at h; simpa using h
  have h1 : (gs[p / 4]'hq).2.1 = (gs[r]'hr).2.1 := by
    have h := hget 1 (by omega)
    have hv : (gadgetString gs)[p + 1]'(by omega) =
        (gadgetString gs)[4 * (p / 4) + 1]'(by rw [length_gadgetString]; omega) := by
      congr 1; omega
    rw [hv, gadgetString_getElem_1 gs hq] at h; simpa using h
  have h2 : (gs[p / 4]'hq).2.2 = (gs[r]'hr).2.2 := by
    have h := hget 2 (by omega)
    have hv : (gadgetString gs)[p + 2]'(by omega) =
        (gadgetString gs)[4 * (p / 4) + 2]'(by rw [length_gadgetString]; omega) := by
      congr 1; omega
    rw [hv, gadgetString_getElem_2 gs hq] at h; simpa using h
  have hgeq : gs[p / 4]'hq = gs[r]'hr := Prod.ext h0 (Prod.ext h1 h2)
  have hidx : p / 4 = r := (List.Nodup.getElem_inj_iff hgood.2.1).mp hgeq
  omega

/-- Every factor of length `> 1` in a valid reference structure on `gadgetString gs` has length
exactly `2` and starts at offset `0` or `1` inside a single gadget block `[4r, 4r + 3)`. -/
private theorem gadget_factors_len2 {gs : List (ℕ × ℕ × ℕ)} (hgood : GoodGadgets gs)
    {F : List (List ℕ)} (S : ValidReferenceStructure (gadgetString gs) F)
    (k : Fin F.length) (hk : 1 < F[k.1].length) :
    F[k.1].length = 2 ∧
    factorStarts F k.1 / 4 < gs.length ∧
    factorStarts F k.1 % 4 ≤ 1 := by
  have hTlen : (gadgetString gs).length = 4 * gs.length := length_gadgetString gs
  have hno_sep : ∀ (r : ℕ) (hr : r < gs.length),
      ¬ (factorStarts F k.1 ≤ 4 * r + 3 ∧ 4 * r + 3 < factorStarts F (k.1 + 1)) := by
    intro r hr ⟨hlo, hhi⟩
    have hmem_F : 4 * r + 3 ∈ F[k.1] := by
      rw [← slice_factorStarts_single S.isFac k.2]
      have hidx : 4 * r + 3 - factorStarts F k.1 <
          (slice (gadgetString gs) (factorStarts F k.1) (factorStarts F (k.1 + 1))).length := by
        rw [length_slice (factorStarts_le_length S.isFac _)]; omega
      have hget : (slice (gadgetString gs) (factorStarts F k.1) (factorStarts F (k.1 + 1)))[
          4 * r + 3 - factorStarts F k.1]'hidx = 4 * r + 3 := by
        rw [getElem_slice]
        have heq : factorStarts F k.1 + (4 * r + 3 - factorStarts F k.1) = 4 * r + 3 := by omega
        simp only [heq]
        exact gadgetString_getElem_3 gs hr
      rw [← hget]; exact List.getElem_mem hidx
    have hv := S.ref_valid k hk
    cases href : S.ref k with
    | typeA a b =>
      rw [href] at hv; dsimp only at hv
      rw [hv.2.2] at hmem_F
      obtain ⟨off, hoff, hval⟩ := List.getElem_of_mem hmem_F
      rw [getElem_slice] at hval
      have hle_b : factorStarts F (b + 1) ≤ factorStarts F k.1 := factorStarts_le_of_le (by omega)
      have hlen_sl := length_slice (T := gadgetString gs) (b := factorStarts F a)
        (e := factorStarts F (b + 1)) (factorStarts_le_length S.isFac _)
      have hpos_lt : factorStarts F a + off < (gadgetString gs).length := by
        have := factorStarts_le_length S.isFac (b + 1); omega
      have hu := gadgetString_sep_unique hgood hr hpos_lt hval
      omega
    | typeB a rep =>
      rw [href] at hv; dsimp only at hv
      rw [hv.2.2.2] at hmem_F
      have hmem_u : 4 * r + 3 ∈
          slice (gadgetString gs) (factorStarts F a) (factorStarts F k.1) :=
        (mem_repeatStr.mp hmem_F).2
      obtain ⟨off, hoff, hval⟩ := List.getElem_of_mem hmem_u
      rw [getElem_slice] at hval
      have hlen_sl := length_slice (T := gadgetString gs) (b := factorStarts F a)
        (e := factorStarts F k.1) (factorStarts_le_length S.isFac _)
      have hpos_lt : factorStarts F a + off < (gadgetString gs).length := by
        have := factorStarts_le_length S.isFac k.1; omega
      have hu := gadgetString_sep_unique hgood hr hpos_lt hval
      omega
    | typeC a b off0 =>
      rw [href] at hv; dsimp only at hv
      rw [hv.2.2.2.2, slice_slice hv.2.2.2.1] at hmem_F
      obtain ⟨off, hoff, hval⟩ := List.getElem_of_mem hmem_F
      rw [getElem_slice] at hval
      have hlen_sl : (slice (gadgetString gs) (factorStarts F a + off0)
          (factorStarts F a + (off0 + F[k.1].length))).length = F[k.1].length := by
        have hle := factorStarts_le_length S.isFac (b + 1)
        have ha_le : factorStarts F a ≤ factorStarts F (b + 1) := factorStarts_le_of_le (by omega)
        rw [length_slice (by omega)]; omega
      have hpos_lt : factorStarts F a + off0 + off < (gadgetString gs).length := by
        have hle := factorStarts_le_length S.isFac (b + 1)
        have ha_le : factorStarts F a ≤ factorStarts F (b + 1) := factorStarts_le_of_le (by omega)
        omega
      have hu := gadgetString_sep_unique hgood hr hpos_lt hval
      rcases hv.2.2.1 with hlt | hlt
      · have hle := factorStarts_le_of_le (F := F) (show k.1 + 1 ≤ a by omega); omega
      · have hle := factorStarts_le_of_le (F := F) (show b + 1 ≤ k.1 by omega)
        have ha_le : factorStarts F a ≤ factorStarts F (b + 1) := factorStarts_le_of_le (by omega)
        omega
  have hsk_lt : factorStarts F k.1 < 4 * gs.length := by
    rw [← hTlen]
    exact lt_of_lt_of_le (factorStarts_strictMono S.isFac (Nat.lt_succ_self _) k.2)
      (factorStarts_le_length S.isFac _)
  set r := factorStarts F k.1 / 4
  have hr : r < gs.length := by omega
  have hnot_sep := hno_sep r hr
  have hsk_succ := factorStarts_succ k.2
  have hnot3 : factorStarts F k.1 % 4 ≠ 3 := fun hm3 => hnot_sep ⟨by omega, by omega⟩
  have hend_le : factorStarts F (k.1 + 1) ≤ 4 * r + 3 := by
    by_contra hgt; push Not at hgt; exact hnot_sep ⟨by omega, by omega⟩
  have hne3 : F[k.1].length ≠ 3 := by
    intro h3
    have hsk_eq : factorStarts F k.1 = 4 * r := by omega
    have hsk1_eq : factorStarts F (k.1 + 1) = 4 * r + 3 := by omega
    have hFk_eq : F[k.1] = [(gs[r]'hr).1, (gs[r]'hr).2.1, (gs[r]'hr).2.2] := by
      rw [← slice_factorStarts_single S.isFac k.2, hsk_eq, hsk1_eq]
      apply List.ext_getElem
      · rw [length_slice (by rw [hTlen]; omega)]; simp
      · intro o ho1 ho2
        rw [getElem_slice]
        have ho3 : o < 3 := by simpa using ho2
        rcases (show o = 0 ∨ o = 1 ∨ o = 2 by omega) with rfl | rfl | rfl
        · simpa using gadgetString_getElem_0 gs hr
        · simpa using gadgetString_getElem_1 gs hr
        · simpa using gadgetString_getElem_2 gs hr
    have hv := S.ref_valid k hk
    cases href : S.ref k with
    | typeA a b =>
      rw [href] at hv; dsimp only at hv
      have hlen_ab : factorStarts F (b + 1) = factorStarts F a + 3 := by
        have := congrArg List.length hv.2.2
        rw [h3, length_slice (factorStarts_le_length S.isFac _)] at this
        have := factorStarts_le_of_le (F := F) (show a ≤ b + 1 by omega); omega
      have hle_b : factorStarts F (b + 1) ≤ 4 * r := by
        rw [← hsk_eq]; exact factorStarts_le_of_le (by omega)
      have htr := hv.2.2.symm.trans hFk_eq
      rw [hlen_ab] at htr
      have hu := gadgetString_triple_unique hgood hr (by rw [hTlen]; omega) htr
      omega
    | typeB a rep =>
      rw [href] at hv; dsimp only at hv
      have hlen_eq := congrArg List.length hv.2.2.2
      rw [h3, length_repeatStr] at hlen_eq
      have hu1 : (slice (gadgetString gs) (factorStarts F a) (factorStarts F k.1)).length = 1 := by
        have hrep2 : 2 ≤ rep - 1 := by omega
        have hpos :
            0 < (slice (gadgetString gs) (factorStarts F a) (factorStarts F k.1)).length := by
          rw [length_slice (factorStarts_le_length S.isFac _)]
          have := factorStarts_strictMono S.isFac (by omega : a < k.1) (le_of_lt k.2); omega
        nlinarith
      have hrep3 : rep - 1 = 3 := by nlinarith
      have hrep_eq := hv.2.2.2
      rw [hFk_eq, hrep3] at hrep_eq
      cases hu : slice (gadgetString gs) (factorStarts F a) (factorStarts F k.1) with
      | nil => rw [hu] at hu1; simp at hu1
      | cons c tl =>
        rw [hu] at hu1
        have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa using hu1)
        subst htl
        rw [hu, show (3 : ℕ) = 2 + 1 by rfl, repeatStr_succ_left, repeatStr_two] at hrep_eq
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrep_eq
        exact (hgood.2.2 _ (List.getElem_mem hr)).2.2.2.1 (hrep_eq.1.trans hrep_eq.2.1.symm)
    | typeC a b off0 =>
      rw [href] at hv; dsimp only at hv
      have htr := hv.2.2.2.2.symm.trans hFk_eq
      rw [slice_slice hv.2.2.2.1, h3] at htr
      have ha_le : factorStarts F a ≤ factorStarts F (b + 1) := factorStarts_le_of_le (by omega)
      have hb_le : factorStarts F (b + 1) ≤ (gadgetString gs).length :=
        factorStarts_le_length S.isFac _
      have hadd : factorStarts F a + (off0 + 3) = factorStarts F a + off0 + 3 := by omega
      rw [hadd] at htr
      have hu := gadgetString_triple_unique hgood hr (by omega) htr
      rcases hv.2.2.1 with hlt | hlt
      · have := factorStarts_le_of_le (F := F) (show k.1 + 1 ≤ a by omega); omega
      · have := factorStarts_le_of_le (F := F) (show b + 1 ≤ k.1 by omega); omega
  exact ⟨by omega, hr, by omega⟩

private theorem gadget_digram_at {gs : List (ℕ × ℕ × ℕ)} {p : ℕ}
    (hr : p / 4 < gs.length) (hmod : p % 4 ≤ 1)
    (hlt : p + 1 < (gadgetString gs).length) :
    ((gadgetString gs)[p]'(by omega), (gadgetString gs)[p + 1]'hlt) =
      if p % 4 = 0 then ((gs[p / 4]'hr).1, (gs[p / 4]'hr).2.1)
      else ((gs[p / 4]'hr).2.1, (gs[p / 4]'hr).2.2) := by
  set r := p / 4
  rcases (show p % 4 = 0 ∨ p % 4 = 1 by omega) with hm | hm
  · simp only [hm, ↓reduceIte]
    have h0 : (gadgetString gs)[p]'(by omega) =
        (gadgetString gs)[4 * r]'(by rw [length_gadgetString]; omega) := by congr 1; omega
    have h1 : (gadgetString gs)[p + 1]'hlt =
        (gadgetString gs)[4 * r + 1]'(by rw [length_gadgetString]; omega) := by congr 1; omega
    exact Prod.ext (h0.trans (gadgetString_getElem_0 gs hr))
      (h1.trans (gadgetString_getElem_1 gs hr))
  · simp only [hm, Nat.one_ne_zero, ↓reduceIte]
    have h0 : (gadgetString gs)[p]'(by omega) =
        (gadgetString gs)[4 * r + 1]'(by rw [length_gadgetString]; omega) := by congr 1; omega
    have h1 : (gadgetString gs)[p + 1]'hlt =
        (gadgetString gs)[4 * r + 2]'(by rw [length_gadgetString]; omega) := by congr 1; omega
    exact Prod.ext (h0.trans (gadgetString_getElem_1 gs hr))
      (h1.trans (gadgetString_getElem_2 gs hr))

private theorem sum_fin_length (L : List (List ℕ)) :
    ∑ k : Fin L.length, L[k.1].length = (L.map List.length).sum := by
  induction L with
  | nil => simp
  | cons w tl ih =>
    have h := Fin.sum_univ_succ (fun k : Fin (tl.length + 1) => (w :: tl)[k.1].length)
    simpa [List.map_cons, List.sum_cons, ih] using h

/-- **Exact digram lower bound on separated length-3 gadgets**:
For any `GoodGadgets gs` and any `ValidReferenceStructure (gadgetString gs) F`, there exists a
finset `D` of digrams such that `4 * gs.length + D.card ≤ F.length + S.numTypeC + |covered(D)|`. -/
theorem gadget_refStructure_lower {gs : List (ℕ × ℕ × ℕ)} (hgood : GoodGadgets gs)
    {F : List (List ℕ)} (S : ValidReferenceStructure (gadgetString gs) F) :
    ∃ D : Finset (ℕ × ℕ),
      4 * gs.length + D.card ≤ F.length + S.numTypeC + (coveredGadgets gs D).card := by
  classical
  have hTlen : (gadgetString gs).length = 4 * gs.length := length_gadgetString gs
  have hfac := (isFactorization_iff (gadgetString gs) F).mp S.isFac
  have hlen2_of_gt1 := gadget_factors_len2 hgood S
  let L2 : Finset (Fin F.length) := Finset.univ.filter fun k : Fin F.length => F[k.1].length = 2
  have hsum_F : F.length + L2.card = 4 * gs.length := by
    have hfin : ∑ k : Fin F.length, F[k.1].length = 4 * gs.length := by
      rw [sum_fin_length, ← List.length_flatten, hfac.1, hTlen]
    have hsplit : ∑ k : Fin F.length, F[k.1].length =
        ∑ k : Fin F.length, (1 + if F[k.1].length = 2 then 1 else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpos : 0 < F[k.1].length :=
        List.length_pos_of_ne_nil (hfac.2.2 _ (List.getElem_mem k.2))
      by_cases h1 : F[k.1].length = 1
      · simp [h1]
      · simp [(hlen2_of_gt1 k (by omega)).1]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
      smul_eq_mul, mul_one] at hfin
    exact hfin
  let digramOf (k : Fin F.length) : ℕ × ℕ :=
    if hk : factorStarts F k.1 + 1 < (gadgetString gs).length then
      ((gadgetString gs)[factorStarts F k.1]'(by omega),
       (gadgetString gs)[factorStarts F k.1 + 1]'hk)
    else (0, 0)
  have hdigram_eq : ∀ k ∈ L2, F[k.1] = [(digramOf k).1, (digramOf k).2] := by
    intro k hk
    have hk2 : F[k.1].length = 2 := (Finset.mem_filter.mp hk).2
    have hlt : factorStarts F k.1 + 1 < (gadgetString gs).length := by
      have := factorStarts_le_length S.isFac (k.1 + 1)
      rw [factorStarts_succ k.2, hk2] at this; omega
    simp only [digramOf, hlt, ↓reduceDIte]
    rw [← slice_factorStarts_single S.isFac k.2, factorStarts_succ k.2, hk2]
    apply List.ext_getElem
    · rw [length_slice (by omega)]; simp
    · intro o ho1 ho2
      rw [getElem_slice]
      have ho : o = 0 ∨ o = 1 := by simp at ho2; omega
      rcases ho with rfl | rfl <;> simp
  have hdigram_val : ∀ (k : Fin F.length) (hk : k ∈ L2),
      have hspec := hlen2_of_gt1 k (by have := (Finset.mem_filter.mp hk).2; omega)
      digramOf k = if factorStarts F k.1 % 4 = 0
        then ((gs[factorStarts F k.1 / 4]'hspec.2.1).1, (gs[factorStarts F k.1 / 4]'hspec.2.1).2.1)
        else ((gs[factorStarts F k.1 / 4]'hspec.2.1).2.1,
              (gs[factorStarts F k.1 / 4]'hspec.2.1).2.2) := by
    intro k hk
    have hk2 : F[k.1].length = 2 := (Finset.mem_filter.mp hk).2
    have hspec := hlen2_of_gt1 k (by omega)
    have hlt : factorStarts F k.1 + 1 < (gadgetString gs).length := by
      have := factorStarts_le_length S.isFac (k.1 + 1)
      rw [factorStarts_succ k.2, hk2] at this; omega
    simp only [digramOf, hlt, ↓reduceDIte]
    exact gadget_digram_at hspec.2.1 hspec.2.2 hlt
  let blockOf (k : Fin F.length) : Fin gs.length :=
    if hk : factorStarts F k.1 / 4 < gs.length then ⟨factorStarts F k.1 / 4, hk⟩
    else ⟨0, List.length_pos_of_ne_nil hgood.1⟩
  have hblock_inj : Set.InjOn blockOf ↑L2 := by
    intro k₁ hk1 k₂ hk2 hEq
    simp only [Finset.mem_coe, L2, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    have h1 := hlen2_of_gt1 k₁ (by omega)
    have h2 := hlen2_of_gt1 k₂ (by omega)
    simp only [blockOf, h1.2.1, h2.2.1, ↓reduceDIte, Fin.mk.injEq] at hEq
    by_contra hne
    have hne_val : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne_val with hlt | hlt
    · have := factorStarts_le_of_le (F := F) (show k₁.1 + 1 ≤ k₂.1 by omega)
      rw [factorStarts_succ k₁.2, hk1] at this; omega
    · have := factorStarts_le_of_le (F := F) (show k₂.1 + 1 ≤ k₁.1 by omega)
      rw [factorStarts_succ k₂.2, hk2] at this; omega
  let D : Finset (ℕ × ℕ) := L2.image digramOf
  let saved : Finset (Fin gs.length) := L2.image blockOf
  have hsaved_card : saved.card = L2.card := Finset.card_image_of_injOn hblock_inj
  have hsaved_sub : saved ⊆ coveredGadgets gs D := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    have hk2 : F[k.1].length = 2 := (Finset.mem_filter.mp hk).2
    have hspec := hlen2_of_gt1 k (by omega)
    have hd_mem : digramOf k ∈ D := Finset.mem_image_of_mem digramOf hk
    have hdv := hdigram_val k hk
    simp only [coveredGadgets, Finset.mem_filter, Finset.mem_univ, true_and, blockOf,
      hspec.2.1, ↓reduceDIte]
    split_ifs at hdv
    · left; exact hdv ▸ hd_mem
    · right; exact hdv ▸ hd_mem
  have hex_min : ∀ d ∈ D, ∃ k ∈ L2, digramOf k = d ∧
      ∀ k' ∈ L2, digramOf k' = d → S.depth k ≤ S.depth k' := by
    intro d hd
    let Sd := L2.filter fun k => digramOf k = d
    have hne : Sd.Nonempty := by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨k, Finset.mem_filter.mpr ⟨hk, rfl⟩⟩
    obtain ⟨k, hk_mem, hk_min⟩ := Finset.exists_min_image Sd S.depth hne
    rw [Finset.mem_filter] at hk_mem
    exact ⟨k, hk_mem.1, hk_mem.2, fun k' hk' hd' => hk_min k' (Finset.mem_filter.mpr ⟨hk', hd'⟩)⟩
  have hnot_typeB : ∀ k ∈ L2, (S.ref k).isTypeB = false := by
    intro k hk
    have hk2 : F[k.1].length = 2 := (Finset.mem_filter.mp hk).2
    have hspec := hlen2_of_gt1 k (by omega)
    have hv := S.ref_valid k (by omega)
    cases href : S.ref k with
    | typeA _ _ => rfl
    | typeC _ _ _ => rfl
    | typeB a rep =>
      rw [href] at hv; dsimp only at hv
      have hlen_eq := congrArg List.length hv.2.2.2
      rw [hk2, length_repeatStr] at hlen_eq
      have hrep_ge2 : 2 ≤ rep - 1 := by omega
      have hpos :
          0 < (slice (gadgetString gs) (factorStarts F a) (factorStarts F k.1)).length := by
        rw [length_slice (factorStarts_le_length S.isFac _)]
        have := factorStarts_strictMono S.isFac (by omega : a < k.1) (le_of_lt k.2); omega
      have hu1 :
          (slice (gadgetString gs) (factorStarts F a) (factorStarts F k.1)).length = 1 := by
        nlinarith
      have hrep2 : rep - 1 = 2 := by nlinarith
      have hrep_eq := hv.2.2.2
      rw [hdigram_eq k hk, hrep2] at hrep_eq
      cases hu : slice (gadgetString gs) (factorStarts F a) (factorStarts F k.1) with
      | nil => rw [hu] at hu1; simp at hu1
      | cons c tl =>
        rw [hu] at hu1
        have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa using hu1)
        subst htl; rw [hu, repeatStr_two] at hrep_eq
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hrep_eq
        have hd_eq : (digramOf k).1 = (digramOf k).2 := hrep_eq.1.trans hrep_eq.2.1.symm
        have hdv := hdigram_val k hk
        have hg := hgood.2.2 _ (List.getElem_mem hspec.2.1)
        split_ifs at hdv
        · rw [hdv] at hd_eq; exact False.elim (hg.2.2.2.1 hd_eq)
        · rw [hdv] at hd_eq; exact False.elim (hg.2.2.2.2.1 hd_eq)
  let pickK (d : ℕ × ℕ) : Fin F.length :=
    if hd : d ∈ D then (hex_min d hd).choose else ⟨0, List.length_pos_of_ne_nil hfac.2.1⟩
  let D_C : Finset (ℕ × ℕ) := D.filter fun d => (S.ref (pickK d)).isTypeC = true
  let D_A : Finset (ℕ × ℕ) := D.filter fun d => (S.ref (pickK d)).isTypeC = false
  have hD_part : D.card = D_A.card + D_C.card := by
    have hu : D = D_A ∪ D_C := by
      ext d; simp only [D_A, D_C, Finset.mem_union, Finset.mem_filter]
      cases (S.ref (pickK d)).isTypeC <;> simp
    have hdisj : Disjoint D_A D_C := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [D_A, D_C, Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    rw [hu, Finset.card_union_of_disjoint hdisj]
  have hDC_le : D_C.card ≤ S.numTypeC := by
    rw [ValidReferenceStructure.numTypeC_eq_card]
    have hsub : D_C.image pickK ⊆
        Finset.univ.filter fun k : Fin F.length =>
          decide (1 < F[k.1].length) && (S.ref k).isTypeC := by
      intro k hk
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
      simp only [D_C, Finset.mem_filter] at hd
      have hpk_mem : pickK d ∈ L2 := by
        simp only [pickK, hd.1, ↓reduceDIte]; exact (hex_min d hd.1).choose_spec.1
      have hk2 : F[(pickK d).1].length = 2 := (Finset.mem_filter.mp hpk_mem).2
      simp [hk2, hd.2]
    have hinj : Set.InjOn pickK ↑D_C := by
      intro d₁ hd1 d₂ hd2 hEq
      simp only [Finset.mem_coe, D_C, Finset.mem_filter] at hd1 hd2
      have h1 : digramOf (pickK d₁) = d₁ := by
        simp only [pickK, hd1.1, ↓reduceDIte]; exact (hex_min d₁ hd1.1).choose_spec.2.1
      have h2 : digramOf (pickK d₂) = d₂ := by
        simp only [pickK, hd2.1, ↓reduceDIte]; exact (hex_min d₂ hd2.1).choose_spec.2.1
      rw [← h1, hEq, h2]
    exact le_trans (Finset.card_image_of_injOn hinj).symm.le (Finset.card_le_card hsub)
  have hDA_target : ∀ d ∈ D_A, ∃ (a : ℕ) (ha : a + 1 < F.length), ∃ r : Fin gs.length,
      F[a]'(by omega) = [d.1] ∧ F[a + 1]'ha = [d.2] ∧
      factorStarts F a / 4 = r.1 ∧ factorStarts F a % 4 ≤ 1 ∧
      refCharIntervals F S.ref (factorStarts F a) (factorStarts F a + 2) ∧
      r ∈ coveredGadgets gs D ∧ r ∉ saved := by
    intro d hd
    simp only [D_A, Finset.mem_filter] at hd
    have hpk : pickK d = (hex_min d hd.1).choose := by simp only [pickK, hd.1, ↓reduceDIte]
    set k := pickK d
    have hsp : k ∈ L2 ∧ digramOf k = d ∧ ∀ k' ∈ L2, digramOf k' = d → S.depth k ≤ S.depth k' := by
      simpa only [k, hpk] using (hex_min d hd.1).choose_spec
    have hk_L2 : k ∈ L2 := hsp.1
    have hk2 : F[k.1].length = 2 := (Finset.mem_filter.mp hk_L2).2
    have hnotB := hnot_typeB k hk_L2
    have hv := S.ref_valid k (by omega)
    cases href : S.ref k with
    | typeB _ _ => rw [href] at hnotB; cases hnotB
    | typeC _ _ _ => rw [href] at hd; cases hd.2
    | typeA a b =>
      rw [href] at hv; dsimp only at hv
      have hlen_ab : factorStarts F (b + 1) - factorStarts F a = 2 := by
        have := congrArg List.length hv.2.2
        rw [hk2, length_slice (factorStarts_le_length S.isFac _)] at this; exact this.symm
      have hab_ne : a ≠ b := by
        intro hab; subst hab
        have hFa_eq : F[a]'(by omega) = F[k.1] := by
          rw [← slice_factorStarts_single S.isFac (show a < F.length by omega), ← hv.2.2]
        have ha_L2 : (⟨a, by omega⟩ : Fin F.length) ∈ L2 := by
          simp only [L2, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hFa_eq, hk2]
        have ha_dig : digramOf ⟨a, by omega⟩ = d := by
          have h1 := hdigram_eq ⟨a, by omega⟩ ha_L2
          have h2 := hdigram_eq k hk_L2
          rw [hFa_eq, h2, hsp.2.1] at h1
          injection h1 with h11 h12; injection h12 with h12' _
          exact Prod.ext h11.symm h12'.symm
        have hmin := hsp.2.2 ⟨a, by omega⟩ ha_L2 ha_dig
        have hdep := S.depth_gt k (by omega) ⟨a, by omega⟩
          (by simp [href]) (by simp [href])
        omega
      have hab_pos : ∀ m (hm : m < F.length), 1 ≤ F[m].length := fun m hm =>
        List.length_pos_of_ne_nil (hfac.2.2 _ (List.getElem_mem hm))
      have hb_eq : b = a + 1 := by
        by_contra hne
        have h1 : factorStarts F a < factorStarts F (a + 1) :=
          factorStarts_strictMono S.isFac (Nat.lt_succ_self _) (by omega)
        have h2 : factorStarts F (a + 1) < factorStarts F (a + 2) :=
          factorStarts_strictMono S.isFac (Nat.lt_succ_self _) (by omega)
        have h3 : factorStarts F (a + 2) < factorStarts F (b + 1) :=
          factorStarts_strictMono S.isFac (by omega) (by omega)
        omega
      subst hb_eq
      have hFa_len : (F[a]'(by omega)).length = 1 := by
        have h1 := factorStarts_succ (F := F) (show a < F.length by omega)
        have h2 := factorStarts_succ (F := F) (show a + 1 < F.length by omega)
        have := hab_pos a (by omega); have := hab_pos (a + 1) (by omega); omega
      have hFa1_len : (F[a + 1]'(by omega)).length = 1 := by
        have h1 := factorStarts_succ (F := F) (show a < F.length by omega)
        have h2 := factorStarts_succ (F := F) (show a + 1 < F.length by omega)
        omega
      have hslice_ab :
          slice (gadgetString gs) (factorStarts F a) (factorStarts F a + 2) = [d.1, d.2] := by
        have hadd : factorStarts F a + 2 = factorStarts F (a + 1 + 1) := by
          have := factorStarts_le_of_le (F := F) (show a ≤ a + 1 + 1 by omega); omega
        rw [hadd, ← hv.2.2, hdigram_eq k hk_L2, hsp.2.1]
      have hsa_le : factorStarts F a + 2 ≤ (gadgetString gs).length := by
        have := factorStarts_le_length S.isFac (a + 1 + 1)
        have := factorStarts_le_of_le (F := F) (show a ≤ a + 1 + 1 by omega); omega
      have hT0 : (gadgetString gs)[factorStarts F a]'(by omega) = d.1 := by
        have h0 : (slice (gadgetString gs) (factorStarts F a) (factorStarts F a + 2))[0]'(by
            rw [length_slice hsa_le]; omega) = d.1 := by simp [hslice_ab]
        rw [getElem_slice] at h0; simpa using h0
      have hT1 : (gadgetString gs)[factorStarts F a + 1]'(by omega) = d.2 := by
        have h0 : (slice (gadgetString gs) (factorStarts F a) (factorStarts F a + 2))[1]'(by
            rw [length_slice hsa_le]; omega) = d.2 := by simp [hslice_ab]
        rw [getElem_slice] at h0; exact h0
      have hFa_eq : F[a]'(by omega) = [d.1] := by
        rw [← slice_factorStarts_single S.isFac (show a < F.length by omega),
          factorStarts_succ (show a < F.length by omega), hFa_len]
        apply List.ext_getElem
        · rw [length_slice (by omega)]; simp
        · intro o ho1 ho2
          have ho0 : o = 0 := by simp at ho2; omega
          subst ho0; rw [getElem_slice]; simpa using hT0
      have hFa1_eq : F[a + 1]'(by omega) = [d.2] := by
        rw [← slice_factorStarts_single S.isFac (show a + 1 < F.length by omega),
          factorStarts_succ (show a + 1 < F.length by omega),
          factorStarts_succ (show a < F.length by omega), hFa_len, hFa1_len]
        apply List.ext_getElem
        · rw [length_slice (by omega)]; simp
        · intro o ho1 ho2
          have ho0 : o = 0 := by simp at ho2; omega
          subst ho0; rw [getElem_slice]; simpa using hT1
      have hd_nosep : d.1 % 4 ≠ 3 ∧ d.2 % 4 ≠ 3 := by
        have hspec := hlen2_of_gt1 k (by omega)
        have hdv := hdigram_val k hk_L2
        have hg := hgood.2.2 _ (List.getElem_mem hspec.2.1)
        have hdeq : d = digramOf k := hsp.2.1.symm
        split_ifs at hdv
        · rw [hdeq, hdv]; exact ⟨hg.1, hg.2.1⟩
        · rw [hdeq, hdv]; exact ⟨hg.2.1, hg.2.2.1⟩
      have hmod_a : factorStarts F a % 4 ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hr_a : factorStarts F a / 4 < gs.length := by omega
        rcases (show factorStarts F a % 4 = 2 ∨ factorStarts F a % 4 = 3 by omega) with hm | hm
        · have hv : (gadgetString gs)[factorStarts F a + 1]'(by omega) =
              (gadgetString gs)[4 * (factorStarts F a / 4) + 3]'(by rw [hTlen]; omega) := by
            congr 1; omega
          rw [hv, gadgetString_getElem_3 gs hr_a] at hT1; omega
        · have hv : (gadgetString gs)[factorStarts F a]'(by omega) =
              (gadgetString gs)[4 * (factorStarts F a / 4) + 3]'(by rw [hTlen]; omega) := by
            congr 1; omega
          rw [hv, gadgetString_getElem_3 gs hr_a] at hT0; omega
      have hr_lt : factorStarts F a / 4 < gs.length := by omega
      let r : Fin gs.length := ⟨factorStarts F a / 4, hr_lt⟩
      have hr_cov : r ∈ coveredGadgets gs D := by
        simp only [coveredGadgets, Finset.mem_filter, Finset.mem_univ, true_and, r]
        have hda := gadget_digram_at hr_lt hmod_a (by omega)
        have hpair : ((gadgetString gs)[factorStarts F a]'(by omega),
            (gadgetString gs)[factorStarts F a + 1]'(by omega)) = d := Prod.ext hT0 hT1
        rw [hpair] at hda
        split_ifs at hda
        · left; exact hda ▸ hd.1
        · right; exact hda ▸ hd.1
      have hr_not_saved : r ∉ saved := by
        intro hmem
        obtain ⟨k', hk', hblk⟩ := Finset.mem_image.mp hmem
        have hk'2 : F[k'.1].length = 2 := (Finset.mem_filter.mp hk').2
        have hsp' := hlen2_of_gt1 k' (by omega)
        simp only [blockOf, hsp'.2.1, ↓reduceDIte, r, Fin.mk.injEq] at hblk
        have hne1 : k'.1 ≠ a := by intro h; simp only [h] at hk'2; omega
        have hne2 : k'.1 ≠ a + 1 := by intro h; simp only [h] at hk'2; omega
        rcases (show k'.1 < a ∨ a + 1 < k'.1 by omega) with hlt | hlt
        · have hle := factorStarts_le_of_le (F := F) (show k'.1 + 1 ≤ a by omega)
          rw [factorStarts_succ k'.2, hk'2] at hle; omega
        · have hle := factorStarts_le_of_le (F := F) (show a + 1 + 1 ≤ k'.1 by omega)
          rw [factorStarts_succ (show a + 1 < F.length by omega),
            factorStarts_succ (show a < F.length by omega), hFa_len, hFa1_len] at hle
          omega
      have hci : refCharIntervals F S.ref (factorStarts F a) (factorStarts F a + 2) := by
        rw [refCharIntervals_iff]
        have hadd : factorStarts F a + 2 = factorStarts F (a + 1 + 1) := by
          have := factorStarts_le_of_le (F := F) (show a ≤ a + 1 + 1 by omega); omega
        refine ⟨a, a + 1 + 1, ?_, rfl, hadd⟩
        rw [refLeafIntervals_iff]
        exact ⟨k, by omega, by simp [href]⟩
      exact ⟨a, by omega, r, hFa_eq, hFa1_eq, rfl, hmod_a, hci, hr_cov, hr_not_saved⟩
  let anchorOf (d : ℕ × ℕ) : Fin gs.length :=
    if hd : d ∈ D_A then (hDA_target d hd).choose_spec.choose_spec.choose
    else ⟨0, List.length_pos_of_ne_nil hgood.1⟩
  have hanch_sub : D_A.image anchorOf ⊆ coveredGadgets gs D \ saved := by
    intro r hr
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hr
    have hsp := (hDA_target d hd).choose_spec.choose_spec.choose_spec
    simp only [anchorOf, hd, ↓reduceDIte, Finset.mem_sdiff]
    exact ⟨hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2⟩
  have hanch_inj : Set.InjOn anchorOf ↑D_A := by
    intro d₁ hd1 d₂ hd2 hEq
    simp only [Finset.mem_coe] at hd1 hd2
    set a₁ := (hDA_target d₁ hd1).choose
    set a₂ := (hDA_target d₂ hd2).choose
    have ha1 : a₁ + 1 < F.length := (hDA_target d₁ hd1).choose_spec.choose
    have ha2 : a₂ + 1 < F.length := (hDA_target d₂ hd2).choose_spec.choose
    set r₁ := (hDA_target d₁ hd1).choose_spec.choose_spec.choose
    set r₂ := (hDA_target d₂ hd2).choose_spec.choose_spec.choose
    have hsp1 := (hDA_target d₁ hd1).choose_spec.choose_spec.choose_spec
    have hsp2 := (hDA_target d₂ hd2).choose_spec.choose_spec.choose_spec
    simp only [anchorOf, hd1, hd2, ↓reduceDIte] at hEq
    have hnc : ParseTree.NonCrossing (factorStarts F a₁) (factorStarts F a₁ + 2)
        (factorStarts F a₂) (factorStarts F a₂ + 2) :=
      S.laminar _ _ _ _ hsp1.2.2.2.2.1 hsp2.2.2.2.2.1
    rw [ParseTree.nonCrossing_iff] at hnc
    have hr_eq : r₁.1 = r₂.1 := congrArg Fin.val hEq
    have hdiv1 : factorStarts F a₁ / 4 = r₁.1 := hsp1.2.2.1
    have hdiv2 : factorStarts F a₂ / 4 = r₂.1 := hsp2.2.2.1
    have hmod1 : factorStarts F a₁ % 4 ≤ 1 := hsp1.2.2.2.1
    have hmod2 : factorStarts F a₂ % 4 ≤ 1 := hsp2.2.2.2.1
    have hsa_eq : factorStarts F a₁ = factorStarts F a₂ := by omega
    have ha_eq : a₁ = a₂ := factorStarts_inj S.isFac (by omega) (by omega) hsa_eq
    have h1 : F[a₁]'(by omega) = [d₁.1] := hsp1.1
    have h2 : F[a₂]'(by omega) = [d₂.1] := hsp2.1
    have h3 : F[a₁ + 1]'ha1 = [d₁.2] := hsp1.2.1
    have h4 : F[a₂ + 1]'ha2 = [d₂.2] := hsp2.2.1
    have h12 : ([d₁.1] : List ℕ) = [d₂.1] := by
      rw [← h1, ← h2]; congr 1
    have h34 : ([d₁.2] : List ℕ) = [d₂.2] := by
      rw [← h3, ← h4]; congr 1; omega
    injection h12 with hd1_eq; injection h34 with hd2_eq
    exact Prod.ext hd1_eq hd2_eq
  have hDA_le : D_A.card ≤ (coveredGadgets gs D \ saved).card := by
    rw [← Finset.card_image_of_injOn hanch_inj]
    exact Finset.card_le_card hanch_sub
  have hdisj_card : saved.card + (coveredGadgets gs D \ saved).card =
      (coveredGadgets gs D).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsaved_sub]
    have hle := Finset.card_le_card hsaved_sub
    omega
  exact ⟨D, by omega⟩

end Papers.arxiv_2509_11602
