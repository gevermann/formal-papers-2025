module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Grzesik, Marek Skrzypczyk,
   "Antidirected paths in oriented graphs", arXiv:2506.11866, https://arxiv.org/abs/2506.11866.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_11866.Antipath

import Mathlib.Tactic.FinCases

/-!
# Double-Cover Antipath and Anticycle Transfer

This module establishes the antipath and anticycle transfer properties of the six-copy cyclic
double cover `doubleCover G` constructed in `Papers.arxiv_2506_11866.PseudoSemidegree`:

1. `containsSomeAntipathOfLength_doubleCover_iff`: for `m ≥ 1`, `doubleCover G` contains some
   antipath of length `m` if and only if `G` contains some antipath of length `m`.
2. `containsEachAntipathOfLength_doubleCover_iff`: for `k ≥ 1`, `doubleCover G` contains both
   antipaths of length `k` if and only if `G` contains some antipath of length `k`.
3. `hasLongestAntipathOfLength_doubleCover_iff`: preservation of longest antipath length `m ≥ 1`.
4. `doubleCover_copy_anticycle`: lifting an even anticycle copy `(anticycle m).Copy G` (`3 ≤ m`,
   `Even (m + 1)`) into layer `0` of `doubleCover G`.

## Main declarations

- `Papers.arxiv_2506_11866.containsSomeAntipathOfLength_doubleCover_iff`
- `Papers.arxiv_2506_11866.containsEachAntipathOfLength_doubleCover_iff`
- `Papers.arxiv_2506_11866.hasLongestAntipathOfLength_doubleCover_iff`
- `Papers.arxiv_2506_11866.doubleCover_copy_anticycle`

## Source correspondence

- `new_main.tex`:
  - Section 1 (lines 76–77): `containsSomeAntipathOfLength_doubleCover_iff`,
    `containsEachAntipathOfLength_doubleCover_iff`.
  - Section 2, Lemma 8 & Lemma 9:
    `hasLongestAntipathOfLength_doubleCover_iff`, `doubleCover_copy_anticycle`.

## Formalization Notes

None.
-/

public section

open Finset Function Digraph

namespace Papers.arxiv_2506_11866

section DoubleCoverTransfer

private lemma totalDegree_pos_of_out' {V : Type*} [Fintype V] {G : Digraph V} {u v : V}
    (h : G.Adj u v) : 0 < G.totalDegree u := by
  rw [Digraph.totalDegree_def]
  exact Nat.lt_of_lt_of_le (Digraph.outDegree_pos_iff.mpr ⟨v, h⟩) (Nat.le_add_right _ _)

private lemma totalDegree_pos_of_in' {V : Type*} [Fintype V] {G : Digraph V} {u v : V}
    (h : G.Adj u v) : 0 < G.totalDegree v := by
  rw [Digraph.totalDegree_def]
  exact Nat.lt_of_lt_of_le (Digraph.inDegree_pos_iff.mpr ⟨u, h⟩) (Nat.le_add_left _ _)

/-- In `doubleCover G`, whenever an arc `x → y` is witnessed in layer `i` with `x = [(i, u)]`,
and an arc `x → z` is witnessed in layer `j` with `x = [(j, w)]`, we must have `i = j` and
`u = w`. -/
private theorem doubleCover_same_out_layer {V : Type*} [Fintype V] {G : Digraph V}
    {i j : ZMod 6} {u v w z : NonIsolatedVert G}
    (hx : Quotient.mk (doubleCoverSetoid G) (i, u) = Quotient.mk (doubleCoverSetoid G) (j, w))
    (hi : if i.val % 2 = 0 then G.Adj u.1 v.1 else G.Adj v.1 u.1)
    (hj : if j.val % 2 = 0 then G.Adj w.1 z.1 else G.Adj z.1 w.1) :
    i = j ∧ u = w := by
  have hr := (Quotient.eq (r := doubleCoverSetoid G)).mp hx
  rcases hr with heq | ⟨h2, (⟨ho, hpair⟩ | ⟨hi0, hpair⟩)⟩
  · exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · exfalso
    dsimp only at h2 ho hpair
    rcases hpair with ⟨hi_even, _⟩ | ⟨hj_even, _⟩
    · simp only [hi_even, ↓reduceIte] at hi
      have hpos := Digraph.outDegree_pos_iff.mpr ⟨v.1, hi⟩
      omega
    · simp only [hj_even, ↓reduceIte] at hj
      have hpos := Digraph.outDegree_pos_iff.mpr ⟨z.1, hj⟩
      rw [h2] at ho
      omega
  · exfalso
    dsimp only at h2 hi0 hpair
    rcases hpair with ⟨hi_odd, _⟩ | ⟨hj_odd, _⟩
    · have hi_od : ¬ i.val % 2 = 0 := by omega
      simp only [hi_od, ↓reduceIte] at hi
      have hpos := Digraph.inDegree_pos_iff.mpr ⟨v.1, hi⟩
      omega
    · have hj_od : ¬ j.val % 2 = 0 := by omega
      simp only [hj_od, ↓reduceIte] at hj
      have hpos := Digraph.inDegree_pos_iff.mpr ⟨z.1, hj⟩
      rw [h2] at hi0
      omega

/-- Dual of `doubleCover_same_out_layer` for shared target `y = [(i, v)] = [(j, z)]`. -/
private theorem doubleCover_same_in_layer {V : Type*} [Fintype V] {G : Digraph V}
    {i j : ZMod 6} {u v w z : NonIsolatedVert G}
    (hy : Quotient.mk (doubleCoverSetoid G) (i, v) = Quotient.mk (doubleCoverSetoid G) (j, z))
    (hi : if i.val % 2 = 0 then G.Adj u.1 v.1 else G.Adj v.1 u.1)
    (hj : if j.val % 2 = 0 then G.Adj w.1 z.1 else G.Adj z.1 w.1) :
    i = j ∧ v = z := by
  have hr := (Quotient.eq (r := doubleCoverSetoid G)).mp hy
  rcases hr with heq | ⟨h2, (⟨ho, hpair⟩ | ⟨hi0, hpair⟩)⟩
  · exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · exfalso
    dsimp only at h2 ho hpair
    rcases hpair with ⟨hi_even, hq⟩ | ⟨hj_even, hp⟩
    · have hj_odd : ¬ j.val % 2 = 0 := by
        rw [hq]; fin_cases i <;> revert hi_even <;> decide
      simp only [hj_odd, ↓reduceIte] at hj
      have hpos := Digraph.outDegree_pos_iff.mpr ⟨w.1, hj⟩
      rw [h2] at ho
      omega
    · have hi_odd : ¬ i.val % 2 = 0 := by
        rw [hp]; fin_cases j <;> revert hj_even <;> decide
      simp only [hi_odd, ↓reduceIte] at hi
      have hpos := Digraph.outDegree_pos_iff.mpr ⟨u.1, hi⟩
      omega
  · exfalso
    dsimp only at h2 hi0 hpair
    rcases hpair with ⟨hi_odd, hq⟩ | ⟨hj_odd, hp⟩
    · have hj_even : j.val % 2 = 0 := by
        rw [hq]; fin_cases i <;> revert hi_odd <;> decide
      simp only [hj_even, ↓reduceIte] at hj
      have hpos := Digraph.inDegree_pos_iff.mpr ⟨w.1, hj⟩
      rw [h2] at hi0
      omega
    · have hi_even : i.val % 2 = 0 := by
        rw [hp]; fin_cases j <;> revert hj_odd <;> decide
      simp only [hi_even, ↓reduceIte] at hi
      have hpos := Digraph.inDegree_pos_iff.mpr ⟨u.1, hi⟩
      omega

/-- Every copy of an antipath of length `k + 1` inside `doubleCover G` stays within a single
copy layer `i₀ : ZMod 6`. -/
private theorem doubleCover_antipath_single_layer {V : Type*} [Fintype V] {G : Digraph V}
    {b : Bool} {k : ℕ} (f : (antipath b (k + 1)).Copy (doubleCover G)) :
    ∃ i₀ : ZMod 6, ∃ g : Fin (k + 2) → NonIsolatedVert G,
      (∀ t : Fin (k + 2), f t = Quotient.mk (doubleCoverSetoid G) (i₀, g t)) ∧
      (∀ t : Fin (k + 1),
        if antipathDirs b (k + 1) t then
          (if i₀.val % 2 = 0 then G.Adj (g t.castSucc).1 (g t.succ).1
            else G.Adj (g t.succ).1 (g t.castSucc).1)
        else
          (if i₀.val % 2 = 0 then G.Adj (g t.succ).1 (g t.castSucc).1
            else G.Adj (g t.castSucc).1 (g t.succ).1)) := by
  have hadj_edge : ∀ t : Fin (k + 1),
      if antipathDirs b (k + 1) t then
        (antipath b (k + 1)).Adj t.castSucc t.succ
      else
        (antipath b (k + 1)).Adj t.succ t.castSucc := fun t ↦ by
    cases hd : antipathDirs b (k + 1) t
    · simp only [Bool.false_eq_true, ↓reduceIte, antipath_def, Digraph.orientedPath_adj]
      exact .inr ⟨t.isLt, rfl, hd⟩
    · simp only [↓reduceIte, antipath_def, Digraph.orientedPath_adj]
      exact .inl ⟨t.isLt, rfl, hd⟩
  have hedge_rep : ∀ t : Fin (k + 1),
      ∃ i : ZMod 6, ∃ u v : NonIsolatedVert G,
        (if antipathDirs b (k + 1) t then
          f t.castSucc = Quotient.mk (doubleCoverSetoid G) (i, u) ∧
          f t.succ = Quotient.mk (doubleCoverSetoid G) (i, v)
        else
          f t.succ = Quotient.mk (doubleCoverSetoid G) (i, u) ∧
          f t.castSucc = Quotient.mk (doubleCoverSetoid G) (i, v)) ∧
        (if i.val % 2 = 0 then G.Adj u.1 v.1 else G.Adj v.1 u.1) := fun t ↦ by
    have ht := hadj_edge t
    cases hd : antipathDirs b (k + 1) t
    · simp only [hd, Bool.false_eq_true, ↓reduceIte] at ht ⊢
      obtain ⟨i, u, v, hx, hy, hadj⟩ := (doubleCover_adj G _ _).mp (f.map_adj ht)
      exact ⟨i, u, v, ⟨hx, hy⟩, hadj⟩
    · simp only [hd, ↓reduceIte] at ht ⊢
      obtain ⟨i, u, v, hx, hy, hadj⟩ := (doubleCover_adj G _ _).mp (f.map_adj ht)
      exact ⟨i, u, v, ⟨hx, hy⟩, hadj⟩
  choose ii uu vv hrep hadj_rep using hedge_rep
  let i₀ : ZMod 6 := ii ⟨0, Nat.zero_lt_succ k⟩
  have hii_eq : ∀ n : ℕ, ∀ hn : n < k + 1, ii ⟨n, hn⟩ = i₀ := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hr0 : r < k + 1 := Nat.lt_of_succ_lt hr
      have hih := ih hr0
      let tr : Fin (k + 1) := ⟨r, hr0⟩
      let ts : Fin (k + 1) := ⟨r + 1, hr⟩
      have heq_vert : tr.succ = ts.castSucc := by ext; simp [tr, ts]
      have hne_dir : antipathDirs b (k + 1) tr ≠ antipathDirs b (k + 1) ts := by
        simp only [antipathDirs_apply, tr, ts]
        by_cases hmod : r % 2 = 0
        · have hmod1 : (r + 1) % 2 ≠ 0 := by omega
          simp [hmod, hmod1]
        · have hmod1 : (r + 1) % 2 = 0 := by omega
          simp [hmod, hmod1]
      have hrep_r := hrep tr
      have hrep_s := hrep ts
      have hadj_r := hadj_rep tr
      have hadj_s := hadj_rep ts
      cases hdr : antipathDirs b (k + 1) tr <;> cases hds : antipathDirs b (k + 1) ts
      · exact absurd (hdr.trans hds.symm) hne_dir
      · simp only [hdr, Bool.false_eq_true, ↓reduceIte] at hrep_r
        simp only [hds, ↓reduceIte] at hrep_s
        have hq : Quotient.mk (doubleCoverSetoid G) (ii tr, uu tr) =
            Quotient.mk (doubleCoverSetoid G) (ii ts, uu ts) :=
          hrep_r.1.symm.trans (congrArg f heq_vert |>.trans hrep_s.1)
        exact (doubleCover_same_out_layer hq hadj_r hadj_s).1.symm.trans hih
      · simp only [hdr, ↓reduceIte] at hrep_r
        simp only [hds, Bool.false_eq_true, ↓reduceIte] at hrep_s
        have hq : Quotient.mk (doubleCoverSetoid G) (ii tr, vv tr) =
            Quotient.mk (doubleCoverSetoid G) (ii ts, vv ts) :=
          hrep_r.2.symm.trans (congrArg f heq_vert |>.trans hrep_s.2)
        exact (doubleCover_same_in_layer hq hadj_r hadj_s).1.symm.trans hih
      · exact absurd (hdr.trans hds.symm) hne_dir
  let g : Fin (k + 2) → NonIsolatedVert G := fun t ↦
    if ht : t.val < k + 1 then
      if antipathDirs b (k + 1) ⟨t.val, ht⟩ then uu ⟨t.val, ht⟩ else vv ⟨t.val, ht⟩
    else
      if antipathDirs b (k + 1) ⟨k, Nat.lt_succ_self k⟩ then vv ⟨k, Nat.lt_succ_self k⟩
      else uu ⟨k, Nat.lt_succ_self k⟩
  have hf_eq : ∀ t : Fin (k + 2), f t = Quotient.mk (doubleCoverSetoid G) (i₀, g t) := by
    intro t
    by_cases ht : t.val < k + 1
    · have hii := hii_eq t.val ht
      have hrep_t := hrep ⟨t.val, ht⟩
      have hcast : (⟨t.val, ht⟩ : Fin (k + 1)).castSucc = t := by ext; rfl
      dsimp only [g]
      simp only [ht, ↓reduceDIte]
      cases hd : antipathDirs b (k + 1) ⟨t.val, ht⟩ <;>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrep_t ⊢
      · rw [← hii, ← hrep_t.2, hcast]
      · rw [← hii, ← hrep_t.1, hcast]
    · have htk : t.val = k + 1 := by have := t.isLt; omega
      have hii := hii_eq k (Nat.lt_succ_self k)
      have hrep_k := hrep ⟨k, Nat.lt_succ_self k⟩
      have hsucc : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).succ = t := by
        ext; simp [htk]
      dsimp only [g]
      simp only [ht, ↓reduceDIte]
      cases hd : antipathDirs b (k + 1) ⟨k, Nat.lt_succ_self k⟩ <;>
        simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrep_k ⊢
      · rw [← hii, ← hrep_k.1, hsucc]
      · rw [← hii, ← hrep_k.2, hsucc]
  have hg_adj : ∀ t : Fin (k + 1),
      if antipathDirs b (k + 1) t then
        (if i₀.val % 2 = 0 then G.Adj (g t.castSucc).1 (g t.succ).1
          else G.Adj (g t.succ).1 (g t.castSucc).1)
      else
        (if i₀.val % 2 = 0 then G.Adj (g t.succ).1 (g t.castSucc).1
          else G.Adj (g t.castSucc).1 (g t.succ).1) := by
    intro t
    have hinj : Injective (fun w : NonIsolatedVert G ↦
        Quotient.mk (doubleCoverSetoid G) (i₀, w)) := by
      intro w₁ w₂ h
      have hr := (Quotient.eq (r := doubleCoverSetoid G)).mp h
      rcases hr with heq | ⟨h2, _⟩
      · exact congrArg Prod.snd heq
      · exact h2
    have hrep_t := hrep t
    have hii := hii_eq t.val t.isLt
    have hadj_t := hadj_rep t
    rw [hii] at hrep_t hadj_t
    have hg1 : Quotient.mk (doubleCoverSetoid G) (i₀, g t.castSucc) = f t.castSucc :=
      (hf_eq t.castSucc).symm
    have hg2 : Quotient.mk (doubleCoverSetoid G) (i₀, g t.succ) = f t.succ :=
      (hf_eq t.succ).symm
    cases hd : antipathDirs b (k + 1) t <;>
      simp only [hd, Bool.false_eq_true, ↓reduceIte] at hrep_t ⊢
    · have hu_eq : g t.succ = uu t := hinj (hg2.trans hrep_t.1)
      have hv_eq : g t.castSucc = vv t := hinj (hg1.trans hrep_t.2)
      rw [hu_eq, hv_eq]
      exact hadj_t
    · have hu_eq : g t.castSucc = uu t := hinj (hg1.trans hrep_t.1)
      have hv_eq : g t.succ = vv t := hinj (hg2.trans hrep_t.2)
      rw [hu_eq, hv_eq]
      exact hadj_t
  exact ⟨i₀, g, hf_eq, hg_adj⟩

private lemma antipath_copy_totalDegree_pos {V : Type*} [Fintype V] {G : Digraph V} {b : Bool}
    {m : ℕ} (hm : 1 ≤ m) (f : (antipath b m).Copy G) (t : Fin (m + 1)) :
    0 < G.totalDegree (f t) := by
  have hnb : ∃ t' : Fin (m + 1), (antipath b m).Adj t t' ∨ (antipath b m).Adj t' t := by
    rcases eq_or_ne t.val 0 with ht0 | hpos
    · have ht1 : t.val < m := by omega
      have h1 : (⟨1, by omega⟩ : Fin (m + 1)).val = t.val + 1 := by dsimp; omega
      have h0eq : (⟨t.val, ht1⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext ht0
      have hdir : antipathDirs b m ⟨t.val, ht1⟩ = b := by
        rw [h0eq]; simp [antipathDirs_apply]
      cases hb : b
      · refine ⟨⟨1, by omega⟩, .inr ?_⟩
        rw [antipath_def, Digraph.orientedPath_adj]
        exact .inr ⟨ht1, h1, by rw [← hb]; exact hdir⟩
      · refine ⟨⟨1, by omega⟩, .inl ?_⟩
        rw [antipath_def, Digraph.orientedPath_adj]
        exact .inl ⟨ht1, h1, by rw [← hb]; exact hdir⟩
    · have htpred : t.val - 1 < m := by have := t.isLt; omega
      let tp : Fin (m + 1) := ⟨t.val - 1, by omega⟩
      have hval : tp.val = t.val - 1 := rfl
      have hadd : t.val = tp.val + 1 := by rw [hval]; omega
      have htp_lt : tp.val < m := by rw [hval]; exact htpred
      have hidx : (⟨tp.val, htp_lt⟩ : Fin m) = ⟨t.val - 1, htpred⟩ := Fin.ext rfl
      cases hdir : antipathDirs b m ⟨t.val - 1, htpred⟩
      · refine ⟨tp, .inl ?_⟩
        rw [antipath_def, Digraph.orientedPath_adj]
        exact .inr ⟨htp_lt, hadd, by rw [hidx, hdir]⟩
      · refine ⟨tp, .inr ?_⟩
        rw [antipath_def, Digraph.orientedPath_adj]
        exact .inl ⟨htp_lt, hadd, by rw [hidx, hdir]⟩
  rcases hnb with ⟨t', h | h⟩
  · exact totalDegree_pos_of_out' (f.map_adj h)
  · exact totalDegree_pos_of_in' (f.map_adj h)

/-- Embedding a copy of `antipath b m` (`m ≥ 1`) from `G` into layer `i₀` (for even `i₀`) of
`doubleCover G`. -/
private theorem doubleCover_copy_of_copy_even {V : Type*} [Fintype V] {G : Digraph V}
    {b : Bool} {m : ℕ} (hm : 1 ≤ m) {i₀ : ZMod 6} (hi₀ : i₀.val % 2 = 0)
    (hcopy : (antipath b m).ContainsCopy G) :
    (antipath b m).ContainsCopy (doubleCover G) := by
  obtain ⟨f⟩ := hcopy
  have hnoniso : ∀ t : Fin (m + 1), 0 < G.totalDegree (f t) :=
    antipath_copy_totalDegree_pos hm f
  refine ⟨⟨⟨fun t ↦ Quotient.mk (doubleCoverSetoid G) (i₀, ⟨f t, hnoniso t⟩),
    fun {s t} hst ↦ ?_⟩, fun s t hst ↦ ?_⟩⟩
  · rw [doubleCover_adj]
    refine ⟨i₀, ⟨f s, hnoniso s⟩, ⟨f t, hnoniso t⟩, rfl, rfl, ?_⟩
    simpa [hi₀] using f.map_adj hst
  · have hrel := (Quotient.eq (r := doubleCoverSetoid G)).mp hst
    rcases hrel with heq | ⟨h2, _⟩
    · exact f.injective (congrArg (fun p ↦ p.2.1) heq)
    · exact f.injective (congrArg Subtype.val h2)

/-- For any `m ≥ 1`, `doubleCover G` contains some antipath of length `m` if and only if `G`
contains some antipath of length `m`. -/
theorem containsSomeAntipathOfLength_doubleCover_iff {V : Type*} [Fintype V] {G : Digraph V}
    {m : ℕ} (hm : 1 ≤ m) :
    ContainsSomeAntipathOfLength (doubleCover G) m ↔ ContainsSomeAntipathOfLength G m := by
  constructor
  · rintro ⟨b, ⟨f⟩⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨i₀, g, hf_eq, hg_adj⟩ := doubleCover_antipath_single_layer f
    have hg_inj : Injective (fun t : Fin (k + 2) ↦ (g t).1) := fun s t hst ↦ by
      apply f.injective
      rw [hf_eq s, hf_eq t]
      have hg_sub : g s = g t := Subtype.ext hst
      rw [hg_sub]
    by_cases hev : i₀.val % 2 = 0
    · refine ⟨b, ⟨⟨⟨fun t ↦ (g t).1, fun {s t} hst ↦ ?_⟩, hg_inj⟩⟩⟩
      rw [antipath_def, Digraph.orientedPath_adj] at hst
      rcases hst with ⟨hs, h1, hd⟩ | ⟨ht, h1, hd⟩
      · have hg_e := hg_adj ⟨s.val, hs⟩
        simp only [hd, ↓reduceIte, hev] at hg_e
        have hcast : (⟨s.val, hs⟩ : Fin (k + 1)).castSucc = s := by ext; rfl
        have hsucc : (⟨s.val, hs⟩ : Fin (k + 1)).succ = t := by ext; exact h1.symm
        rwa [hcast, hsucc] at hg_e
      · have hg_e := hg_adj ⟨t.val, ht⟩
        simp only [hd, Bool.false_eq_true, ↓reduceIte, hev] at hg_e
        have hcast : (⟨t.val, ht⟩ : Fin (k + 1)).castSucc = t := by ext; rfl
        have hsucc : (⟨t.val, ht⟩ : Fin (k + 1)).succ = s := by ext; exact h1.symm
        rwa [hcast, hsucc] at hg_e
    · have hrev_copy : (antipath b (k + 1)).ContainsCopy G.reverse := by
        refine ⟨⟨⟨fun t ↦ (g t).1, fun {s t} hst ↦ ?_⟩, hg_inj⟩⟩
        rw [antipath_def, Digraph.orientedPath_adj] at hst
        rcases hst with ⟨hs, h1, hd⟩ | ⟨ht, h1, hd⟩
        · have hg_e := hg_adj ⟨s.val, hs⟩
          simp only [hd, ↓reduceIte, hev] at hg_e
          have hcast : (⟨s.val, hs⟩ : Fin (k + 1)).castSucc = s := by ext; rfl
          have hsucc : (⟨s.val, hs⟩ : Fin (k + 1)).succ = t := by ext; exact h1.symm
          rw [hcast, hsucc] at hg_e
          exact hg_e
        · have hg_e := hg_adj ⟨t.val, ht⟩
          simp only [hd, Bool.false_eq_true, ↓reduceIte, hev] at hg_e
          have hcast : (⟨t.val, ht⟩ : Fin (k + 1)).castSucc = t := by ext; rfl
          have hsucc : (⟨t.val, ht⟩ : Fin (k + 1)).succ = s := by ext; exact h1.symm
          rw [hcast, hsucc] at hg_e
          exact hg_e
      rw [← Digraph.containsCopy_reverse_iff, antipath_reverse] at hrev_copy
      exact ⟨!b, hrev_copy⟩
  · rintro ⟨b, hcopy⟩
    exact ⟨b, doubleCover_copy_of_copy_even hm (i₀ := (0 : ZMod 6)) (by decide) hcopy⟩

/-- Because `doubleCover G` embeds both `G` (even layers) and `G.reverse` (odd layers) with
opposite arc orientations, `doubleCover G` contains **each** antipath of length `k` (`k ≥ 1`) if
and only if `G` contains **some** antipath of length `k`. -/
theorem containsEachAntipathOfLength_doubleCover_iff {V : Type*} [Fintype V] {G : Digraph V}
    {k : ℕ} (hk : 1 ≤ k) :
    ContainsEachAntipathOfLength (doubleCover G) k ↔ ContainsSomeAntipathOfLength G k := by
  constructor
  · intro hdc
    exact (containsSomeAntipathOfLength_doubleCover_iff hk).mp ⟨true, hdc true⟩
  · rintro ⟨b, hcopy⟩ c
    by_cases hcb : c = b
    · subst hcb
      exact doubleCover_copy_of_copy_even hk (i₀ := (0 : ZMod 6)) (by decide) hcopy
    · have hc_eq : c = !b := by cases c <;> cases b <;> simp_all
      subst hc_eq
      obtain ⟨f⟩ := hcopy
      have hnoniso : ∀ t : Fin (k + 1), 0 < G.totalDegree (f t) :=
        antipath_copy_totalDegree_pos hk f
      refine ⟨⟨⟨fun t ↦ Quotient.mk (doubleCoverSetoid G) (1, ⟨f t, hnoniso t⟩),
        fun {s t} hst ↦ ?_⟩, fun s t hst ↦ ?_⟩⟩
      · rw [doubleCover_adj]
        refine ⟨1, ⟨f s, hnoniso s⟩, ⟨f t, hnoniso t⟩, rfl, rfl, ?_⟩
        have hst_rev : (antipath b k).Adj t s := by
          have hrev := antipath_reverse b k
          have hst' : (antipath (!b) k).Adj s t := hst
          rw [← hrev] at hst'
          exact hst'
        have h1 : ¬ ((1 : ZMod 6).val % 2 = 0) := by decide
        simp only [h1, ↓reduceIte]
        exact f.map_adj hst_rev
      · have hrel := (Quotient.eq (r := doubleCoverSetoid G)).mp hst
        rcases hrel with heq | ⟨h2, _⟩
        · exact f.injective (congrArg (fun p ↦ p.2.1) heq)
        · exact f.injective (congrArg Subtype.val h2)

/-- For `m ≥ 1`, `doubleCover G` has a longest antipath of length `m` if and only if `G` has a
longest antipath of length `m`. -/
theorem hasLongestAntipathOfLength_doubleCover_iff {V : Type*} [Fintype V] {G : Digraph V}
    {m : ℕ} (hm : 1 ≤ m) :
    HasLongestAntipathOfLength (doubleCover G) m ↔ HasLongestAntipathOfLength G m := by
  constructor <;> intro ⟨h1, h2⟩
  · exact ⟨(containsSomeAntipathOfLength_doubleCover_iff hm).mp h1,
      fun m' hm' hc ↦ h2 m' hm'
        ((containsSomeAntipathOfLength_doubleCover_iff (by omega)).mpr hc)⟩
  · exact ⟨(containsSomeAntipathOfLength_doubleCover_iff hm).mpr h1,
      fun m' hm' hc ↦ h2 m' hm'
        ((containsSomeAntipathOfLength_doubleCover_iff (by omega)).mp hc)⟩

/-- Lifting an anticycle copy `(anticycle m).Copy G` into layer `0` of `doubleCover G`. -/
def doubleCover_copy_anticycle {V : Type*} [Fintype V] {G : Digraph V} {m : ℕ}
    (f : (anticycle m).Copy G) :
    (anticycle m).Copy (doubleCover G) :=
  have f_noniso : ∀ i : ZMod (m + 1), 0 < G.totalDegree (f i) := fun i ↦ by
    have hadj : (anticycle m).Adj i (i + 1) ∨ (anticycle m).Adj (i + 1) i := by
      simp only [anticycle_def, Digraph.orientedCycle_adj]
      by_cases hd : decide (i.val % 2 = 0) = true
      · left; exact .inl ⟨trivial, hd⟩
      · right; exact .inr ⟨trivial, Bool.eq_false_iff.mpr hd⟩
    rcases hadj with h | h
    · exact totalDegree_pos_of_out' (f.map_adj h)
    · exact totalDegree_pos_of_in' (f.map_adj h)
  { toHom :=
      { toFun := fun i ↦ Quotient.mk (doubleCoverSetoid G) (0, ⟨f i, f_noniso i⟩)
        map_rel' := fun {a b} hab ↦ by
          rw [doubleCover_adj]
          refine ⟨0, ⟨f a, f_noniso a⟩, ⟨f b, f_noniso b⟩, rfl, rfl, ?_⟩
          simpa using f.map_adj hab }
    injective' := fun a b hab ↦ by
      have hrel := (Quotient.eq (r := doubleCoverSetoid G)).mp hab
      rcases hrel with heq | ⟨h2, _⟩
      · exact f.injective (congrArg (fun p ↦ p.2.1) heq)
      · exact f.injective (congrArg Subtype.val h2) }

end DoubleCoverTransfer

end Papers.arxiv_2506_11866
