module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Upper Bounds for Sequence
   Saturation", arXiv:2512.17683, https://arxiv.org/abs/2512.17683. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.SequenceSaturation.GreedyCyclic

import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Sublists

/-!
# Finite Disjoint-Block Constructions for Irreducible Double-Ended Sequences

Formalization of the disjoint-block gluing lemma, small-$r$ ($r = 1, 2$) constructions, and the
linear saturation theorem $\mathrm{Sat}(n, u) = O(n)$ for irreducible sequences of the form
$aa \dots bb$ in Shihan Kanungo, *Upper Bounds for Sequence Saturation*
(`arXiv:2512.17683`).

## Main declarations

* `Papers.arxiv_2512_17683.seqSat_isBigO_of_irreducible_doubleEnds`: linear saturation bound
  $\mathrm{Sat}(n, u) = O(n)$ for every irreducible sequence $u$ of length at least $2$ starting
  and ending with equal consecutive letters.

All declarations in this module compile under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_17683

open Combinatorics.SequenceSaturation
open scoped List

/-! ### 1. Disjoint Block Gluing for Finite Sequence Saturation -/

private lemma isRSparse_flatten_disjoint {α : Type*} {r : ℕ} {bs : List (List α)}
    (hsp : ∀ b ∈ bs, IsRSparse r b)
    (hdisj : bs.Pairwise fun b₁ b₂ ↦ ∀ x ∈ b₁, x ∉ b₂) :
    IsRSparse r bs.flatten := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.pairwise_cons] at hdisj
    rw [List.flatten_cons]
    refine isRSparse_append_disjoint (hsp b (by simp))
      (ih (fun b' hb' ↦ hsp b' (List.mem_cons_of_mem b hb')) hdisj.2) ?_
    intro x hx hflat
    obtain ⟨b', hb', hxb'⟩ := List.mem_flatten.mp hflat
    exact hdisj.1 b' hb' x hx hxb'

private lemma not_isRSparse_append_left {α : Type*} {r : ℕ} {s₁ s₂ : List α}
    (h : ¬ IsRSparse r s₁) : ¬ IsRSparse r (s₁ ++ s₂) := fun hsp ↦ by
  have htake : (s₁ ++ s₂).take s₁.length = s₁ := List.take_left
  exact h (htake ▸ hsp.take s₁.length)

private lemma not_isRSparse_append_right {α : Type*} {r : ℕ} {s₁ s₂ : List α}
    (h : ¬ IsRSparse r s₂) : ¬ IsRSparse r (s₁ ++ s₂) := fun hsp ↦ by
  have hdrop : (s₁ ++ s₂).drop s₁.length = s₂ := List.drop_left
  exact h (hdrop ▸ hsp.drop s₁.length)

private lemma sublist_insertAt_of_le {α : Type*} {p m q : List α}
    {i : Fin ((p ++ m ++ q).length + 1)} {a : α} (hi : i.1 ≤ p.length) :
    a :: m <+ insertAt (p ++ m ++ q) i a := by
  have hi' : i.1 < p.length + 1 := Nat.lt_succ_of_le hi
  have heq : insertAt (p ++ m ++ q) i a = insertAt p ⟨i.1, hi'⟩ a ++ (m ++ q) := by
    simp [insertAt_def, List.take_append_of_le_length hi, List.drop_append_of_le_length hi,
      List.append_assoc]
  rw [heq, insertAt_def]
  have h1 : [a] <+ p.take i.1 ++ a :: p.drop i.1 := by
    have ha : [a] <+ a :: p.drop i.1 := List.cons_sublist_cons.mpr (List.nil_sublist _)
    exact ha.trans (List.sublist_append_right _ _)
  have h2 : m <+ m ++ q := List.sublist_append_left m q
  simpa using h1.append h2

private lemma sublist_insertAt_of_ge {α : Type*} {p m q : List α}
    {i : Fin ((p ++ m ++ q).length + 1)} {a : α} (hi : p.length + m.length ≤ i.1) :
    m ++ [a] <+ insertAt (p ++ m ++ q) i a := by
  let j : Fin (q.length + 1) :=
    ⟨i.1 - (p.length + m.length), by have := i.isLt; simp at this; omega⟩
  have hi_eq : i = ⟨(p ++ m).length + j.1, by simp; omega⟩ := by
    ext; simp [j]; omega
  rw [hi_eq, insertAt_append_right (s₁ := p ++ m) (s₂ := q) (i := j) a, List.append_assoc]
  have h1 : m <+ m := List.Sublist.refl m
  have h2 : [a] <+ insertAt q j a := by
    rw [insertAt_def]
    exact (List.cons_sublist_cons.mpr (List.nil_sublist _)).trans (List.sublist_append_right _ _)
  exact (h1.append h2).trans (List.sublist_append_right p _)

private lemma insertAt_middle {α : Type*} {p m q : List α}
    {j : Fin (m.length + 1)} (a : α) :
    insertAt (p ++ m ++ q) ⟨p.length + j.1, by simp; omega⟩ a =
      p ++ insertAt m j a ++ q := by
  have h1 := insertAt_append_left (s₁ := p ++ m) (s₂ := q)
    (i := ⟨p.length + j.1, by simp; omega⟩) a
  have h2 := insertAt_append_right (s₁ := p) (s₂ := m) (i := j) a
  simpa [h2] using h1

/-- Transport a `u`-saturated block on `Fin d` into an ambient alphabet `Fin n` via an injection
`f : Fin d → Fin n`, carrying endpoint copy-creation properties along `Set.range f`. -/
private lemma isSeqSaturated_map_inj {β : Type*} {u : List β} {d n : ℕ}
    {w : List (Fin d)} (f : Fin d → Fin n) (hf : Function.Injective f)
    (hsat : IsSeqSaturated Set.univ u w) :
    IsSeqSaturated (Set.range f) u (w.map f) := by
  refine ⟨⟨hsat.1.1.map_of_injOn (fun _ _ _ _ h ↦ hf h), ?_, ?_⟩,
    (avoidsSeq_map_of_injOn (fun _ _ _ _ h ↦ hf h)).mpr hsat.2⟩
  · intro y hy
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, rfl⟩
  · rintro i _ ⟨x, rfl⟩
    let i₀ : Fin (w.length + 1) := ⟨i.1, by simpa using i.isLt⟩
    have hmap : (insertAt w i₀ x).map f = insertAt (w.map f) i (f x) := insertAt_map f w i₀ x
    have hinj : Set.InjOn f {z | z ∈ insertAt w i₀ x} := fun _ _ _ _ h ↦ hf h
    rcases hsat.1.2.2 i₀ x trivial with hnot_sp | hcont
    · left
      intro hsp_map
      exact hnot_sp (hsp_map.of_isSeqIso (hmap ▸ (isSeqIso_of_injOn hinj).symm))
    · right
      rwa [← hmap, containsSeqCopy_map_of_injOn hinj]

private lemma containsSeqCopy_cons_map_inj {β : Type*} {u : List β} {d n : ℕ}
    {w : List (Fin d)} (f : Fin d → Fin n) (hf : Function.Injective f)
    (hcons : ∀ x : Fin d, ContainsSeqCopy (x :: w) u)
    {a : Fin n} (ha : a ∈ Set.range f) :
    ContainsSeqCopy (a :: w.map f) u := by
  obtain ⟨x, rfl⟩ := ha
  have hinj : Set.InjOn f {z | z ∈ x :: w} := fun _ _ _ _ h ↦ hf h
  have hmap : (x :: w).map f = f x :: w.map f := rfl
  rw [← hmap, containsSeqCopy_map_of_injOn hinj]
  exact hcons x

private lemma containsSeqCopy_concat_map_inj {β : Type*} {u : List β} {d n : ℕ}
    {w : List (Fin d)} (f : Fin d → Fin n) (hf : Function.Injective f)
    (hconcat : ∀ x : Fin d, ContainsSeqCopy (w ++ [x]) u)
    {a : Fin n} (ha : a ∈ Set.range f) :
    ContainsSeqCopy (w.map f ++ [a]) u := by
  obtain ⟨x, rfl⟩ := ha
  have hinj : Set.InjOn f {z | z ∈ w ++ [x]} := fun _ _ _ _ h ↦ hf h
  have hmap : (w ++ [x]).map f = w.map f ++ [f x] := by simp
  rw [← hmap, containsSeqCopy_map_of_injOn hinj]
  exact hconcat x

/-- General disjoint-block saturation principle: if `Fin n` is partitioned into sets `A_k` and each
block `B_k` is `u`-saturated on `A_k` and creates a copy of `u` whenever any element of `A_k` is
prepended or appended to `B_k`, then the flattened word is `u`-saturated over `Fin n`. -/
private lemma isSeqSaturated_of_block_partition {β : Type*} {u : List β} {n m : ℕ}
    (hu_irr : IsSeqIrreducible u) (hu_ne : u ≠ [])
    (A : Fin m → Set (Fin n)) (B : Fin m → List (Fin n))
    (hcov : ∀ a : Fin n, ∃ k : Fin m, a ∈ A k)
    (hdisj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → Disjoint (A k₁) (A k₂))
    (hsat : ∀ k : Fin m, IsSeqSaturated (A k) u (B k))
    (hcons : ∀ (k : Fin m) (a : Fin n), a ∈ A k → ContainsSeqCopy (a :: B k) u)
    (hconcat : ∀ (k : Fin m) (a : Fin n), a ∈ A k → ContainsSeqCopy (B k ++ [a]) u) :
    IsSeqSaturated Set.univ u ((List.ofFn B).flatten) := by
  let bs := List.ofFn B
  have hbs_mem : ∀ k : Fin m, ∀ x ∈ B k, x ∈ A k := fun k ↦ (hsat k).1.2.1
  have hbs_pw : bs.Pairwise fun b₁ b₂ ↦ ∀ x ∈ b₁, x ∉ b₂ := by
    rw [List.pairwise_ofFn]
    intro i j hij x hxi hxj
    exact Set.disjoint_left.mp (hdisj i j (ne_of_lt hij)) (hbs_mem i x hxi) (hbs_mem j x hxj)
  have hsp_all : IsRSparse (distinctLetterCount u) bs.flatten := by
    refine isRSparse_flatten_disjoint (fun b hb ↦ ?_) hbs_pw
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    exact (hsat k).1.1
  have hav_all : AvoidsSeq bs.flatten u := fun hcont ↦ by
    obtain ⟨b, hb, hcb⟩ :=
      hu_irr.exists_containsSeqCopy_of_flatten_disjoint hu_ne bs hbs_pw hcont
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hb
    exact (hsat k).2 hcb
  refine ⟨⟨hsp_all, fun _ _ ↦ trivial, fun i a _ ↦ ?_⟩, hav_all⟩
  obtain ⟨k, hak⟩ := hcov a
  let p := ((bs.take k.1).flatten)
  let q := ((bs.drop (k.1 + 1)).flatten)
  have hbs_split : bs = bs.take k.1 ++ B k :: bs.drop (k.1 + 1) := by
    have hk_lt : k.1 < bs.length := by simp [bs]
    have h1 := (List.take_append_drop k.1 bs).symm
    have h2 : bs.drop k.1 = bs[k.1]'hk_lt :: bs.drop (k.1 + 1) := List.drop_eq_getElem_cons hk_lt
    have h3 : bs[k.1]'hk_lt = B k := by simp [bs]
    rw [h2, h3] at h1
    exact h1
  have hflat_eq : bs.flatten = p ++ B k ++ q := by
    conv_lhs => rw [hbs_split]
    simp only [List.flatten_append, List.flatten_cons, List.append_assoc, p, q]
  let i' : Fin ((p ++ B k ++ q).length + 1) := Fin.cast (by rw [hflat_eq]) i
  have hins_eq : insertAt bs.flatten i a = insertAt (p ++ B k ++ q) i' a := by
    simp [insertAt_def, hflat_eq, i']
  rw [hins_eq]
  by_cases hi_left : i'.1 ≤ p.length
  · right
    exact (hcons k a hak).mono_sublist (sublist_insertAt_of_le hi_left)
  · by_cases hi_right : p.length + (B k).length ≤ i'.1
    · right
      exact (hconcat k a hak).mono_sublist (sublist_insertAt_of_ge hi_right)
    · let j : Fin ((B k).length + 1) := ⟨i'.1 - p.length, by omega⟩
      have hi'_eq : i' = ⟨p.length + j.1, by simp; omega⟩ := by
        ext; simp [j]; omega
      rw [hi'_eq, insertAt_middle (p := p) (m := B k) (q := q) (j := j) a]
      rcases (hsat k).1.2.2 j a hak with hnot_sp | hcont_bk
      · left
        exact not_isRSparse_append_left (not_isRSparse_append_right hnot_sp)
      · right
        have hsub : insertAt (B k) j a <+ p ++ insertAt (B k) j a ++ q :=
          (List.sublist_append_right p _).trans (List.sublist_append_left _ q)
        exact hcont_bk.mono_sublist hsub

/-! ### 2. Small-`r` Cases (`r = 1` and `r = 2`) for Double-Ended Patterns -/

/-- Case `distinctLetterCount u = 1`: repeating each letter of `Fin n` `(u.length - 1)` times is
`u`-saturated of length `(u.length - 1) * n`. -/
private lemma seqSat_le_of_distinctLetterCount_eq_one {β : Type*} {u : List β}
    (hu_len : 2 ≤ u.length) (hr : distinctLetterCount u = 1) (n : ℕ) :
    seqSat n u ≤ (u.length - 1) * n := by
  have hu_all_eq : ∀ i j : Fin u.length, u[i] = u[j] := by
    intro i j
    by_contra hne
    have hsub : ({u[i], u[j]} : Set β) ⊆ {x : β | x ∈ u} := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxj
      · exact List.getElem_mem _
      · rw [Set.mem_singleton_iff.mp hxj]; exact List.getElem_mem _
    have hfin : ({x : β | x ∈ u}).Finite := by
      classical
      simp
    have hcard := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_pair hne, ← distinctLetterCount_def, hr] at hcard
    omega
  let k := u.length - 1
  let B : Fin n → List (Fin n) := fun a ↦ List.replicate k a
  let s : List (Fin n) := (List.ofFn B).flatten
  have hs_len : s.length = k * n := by
    simp [s, B, List.length_flatten, List.map_ofFn, Function.comp_def, Nat.mul_comm]
  have hs_count_le : ∀ a : Fin n, s.count a ≤ k := by
    intro a
    have hcount_b : ∀ x : Fin n, (B x).count a = if x = a then k else 0 := by
      intro x
      by_cases hxa : x = a
      · subst hxa; simp [B]
      · rw [List.count_eq_zero_of_not_mem]
        · simp [hxa]
        · simp [B, Ne.symm hxa]
    have h1 : s.count a = ((List.ofFn B).map (List.count a)).sum := List.count_flatten
    rw [h1, List.map_ofFn]
    have hfn : (List.count a ∘ B) = fun x : Fin n ↦ if x = a then k else 0 := by
      ext x; exact hcount_b x
    rw [hfn, Fin.sum_ofFn]
    simp
  have hav : AvoidsSeq s u := by
    intro ⟨v, hv_sub, hv_iso⟩
    have hv_len : v.length = u.length := hv_iso.length_eq.symm
    have hv_pos : 0 < v.length := by omega
    let a0 : Fin n := v[0]'hv_pos
    have hv_all : ∀ idx (hidx : idx < v.length), v[idx]'hidx = a0 := by
      intro idx hidx
      have hidx_u : idx < u.length := hv_len ▸ hidx
      have h0_u : 0 < u.length := by omega
      exact (hv_iso.2 ⟨idx, hidx_u⟩ ⟨0, h0_u⟩).mp (hu_all_eq ⟨idx, hidx_u⟩ ⟨0, h0_u⟩)
    have hv_rep : v = List.replicate v.length a0 := by
      refine List.ext_getElem (by simp) fun idx h1 _ ↦ ?_
      simpa using hv_all idx h1
    have hcnt_v : v.count a0 = u.length := by
      rw [hv_rep, List.count_replicate_self, hv_len]
    have hle1 : v.count a0 ≤ s.count a0 := List.Sublist.count_le a0 hv_sub
    have hle2 : s.count a0 ≤ k := hs_count_le a0
    omega
  have hsp : IsRSparse (distinctLetterCount u) s := by
    rw [hr]; exact isRSparse_one s
  have hsat : IsSeqSaturated Set.univ u s := by
    refine ⟨⟨hsp, fun _ _ ↦ trivial, fun i a _ ↦ Or.inr ?_⟩, hav⟩
    have hmem_ofFn : B a ∈ List.ofFn B := List.mem_ofFn.mpr ⟨a, rfl⟩
    obtain ⟨l₁, l₂, hl_eq⟩ := List.append_of_mem hmem_ofFn
    have hs_split : s = l₁.flatten ++ B a ++ l₂.flatten := by
      change (List.ofFn B).flatten = _
      rw [hl_eq, List.flatten_append, List.flatten_cons, List.append_assoc]
    let p := l₁.flatten
    let q := l₂.flatten
    let i' : Fin ((p ++ B a ++ q).length + 1) := Fin.cast (by rw [hs_split]) i
    have hins_eq : insertAt s i a = insertAt (p ++ B a ++ q) i' a := by
      simp [insertAt_def, hs_split, i', p, q]
    rw [hins_eq]
    have hrep_sub : List.replicate u.length a <+ insertAt (p ++ B a ++ q) i' a := by
      have hu_eq_k1 : u.length = k + 1 := by omega
      by_cases hi_left : i'.1 ≤ p.length
      · have h1 := sublist_insertAt_of_le (p := p) (m := B a) (q := q) (a := a) hi_left
        simpa [B, hu_eq_k1, List.replicate_succ] using h1
      · by_cases hi_right : p.length + (B a).length ≤ i'.1
        · have h1 := sublist_insertAt_of_ge (p := p) (m := B a) (q := q) (a := a) hi_right
          have hrep_concat : B a ++ [a] = List.replicate u.length a := by
            rw [hu_eq_k1, List.replicate_succ']
          rwa [hrep_concat] at h1
        · let j : Fin ((B a).length + 1) := ⟨i'.1 - p.length, by omega⟩
          have hi'_eq : i' = ⟨p.length + j.1, by simp; omega⟩ := by ext; simp [j]; omega
          rw [hi'_eq, insertAt_middle (p := p) (m := B a) (q := q) (j := j) a]
          have hins_rep : insertAt (B a) j a = List.replicate u.length a := by
            have hj_le : j.1 ≤ k := by have := j.isLt; simp [B] at this; omega
            rw [insertAt_def]
            change (List.replicate k a).take j.1 ++ a :: (List.replicate k a).drop j.1 = _
            rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left hj_le,
              ← List.replicate_succ, ← List.replicate_add]
            congr 1; omega
          rw [hins_rep]
          exact (List.sublist_append_right p _).trans (List.sublist_append_left _ q)
    refine ⟨List.replicate u.length a, hrep_sub, ⟨by simp, fun x y ↦ ?_⟩⟩
    simp [hu_all_eq x y]
  exact hs_len ▸ seqSat_le_length_of_isSeqSaturated hsat

/-- Helper for `r = 2` odd `n`: filtering one letter from `cyclicWord 3 M` leaves a `2`-sparse
word of known length. -/
private lemma filter_cyclicWord_three_length (c : Fin 3) (M : ℕ) :
    ((cyclicWord 3 M).filter (· ≠ c)).length =
      2 * (M / 3) + if c.1 < M % 3 then M % 3 - 1 else M % 3 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [cyclicWord_succ, List.filter_append, List.length_append, ih]
    let q := M / 3
    let m := M % 3
    have hm : m < 3 := Nat.mod_lt M (by decide)
    have hdiv_eq : M = 3 * q + m := (Nat.div_add_mod M 3).symm
    change (2 * q + if c.1 < m then m - 1 else m) +
        ([⟨m, hm⟩].filter (· ≠ c)).length =
      2 * ((M + 1) / 3) +
        if c.1 < (M + 1) % 3 then (M + 1) % 3 - 1 else (M + 1) % 3
    have hc : c.1 < 3 := c.isLt
    by_cases hmc : m = c.1
    · have hflt : ([⟨m, hm⟩] : List (Fin 3)).filter (· ≠ c) = [] := by simp [hmc]
      rw [hflt, List.length_nil, Nat.add_zero]
      by_cases hm2 : m < 2
      · have hd : (M + 1) / 3 = q := by
          rw [hdiv_eq, Nat.add_assoc, Nat.mul_add_div (by decide),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmd : (M + 1) % 3 = m + 1 := by
          rw [hdiv_eq, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hd, hmd]; split_ifs <;> omega
      · have hm_eq : m = 2 := by omega
        have hd : (M + 1) / 3 = q + 1 := by
          rw [hdiv_eq, hm_eq, show 3 * q + 2 + 1 = 3 * (q + 1) by ring,
            Nat.mul_div_right _ (by decide)]
        have hmd : (M + 1) % 3 = 0 := by
          rw [hdiv_eq, hm_eq, show 3 * q + 2 + 1 = 3 * (q + 1) by ring, Nat.mul_mod_right]
        rw [hd, hmd, ← hmc, hm_eq]; simp; omega
    · have hflt : ([⟨m, hm⟩] : List (Fin 3)).filter (· ≠ c) = [⟨m, hm⟩] := by
        simp [Fin.ext_iff, hmc]
      rw [hflt, List.length_singleton]
      by_cases hm2 : m < 2
      · have hd : (M + 1) / 3 = q := by
          rw [hdiv_eq, Nat.add_assoc, Nat.mul_add_div (by decide),
            Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hmd : (M + 1) % 3 = m + 1 := by
          rw [hdiv_eq, Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        rw [hd, hmd]; split_ifs <;> omega
      · have hm_eq : m = 2 := by omega
        have hd : (M + 1) / 3 = q + 1 := by
          rw [hdiv_eq, hm_eq, show 3 * q + 2 + 1 = 3 * (q + 1) by ring,
            Nat.mul_div_right _ (by decide)]
        have hmd : (M + 1) % 3 = 0 := by
          rw [hdiv_eq, hm_eq, show 3 * q + 2 + 1 = 3 * (q + 1) by ring, Nat.mul_mod_right]
        rw [hd, hmd, hm_eq]
        split_ifs <;> omega

private def collapseThreeToTwo (c z : Fin 3) : Fin 2 :=
  if hz : z.1 < c.1 then ⟨z.1, by have := c.isLt; omega⟩
  else ⟨z.1 - 1, by have := z.isLt; omega⟩

private lemma collapseThreeToTwo_injOn (c : Fin 3) :
    Set.InjOn (collapseThreeToTwo c) {z : Fin 3 | z ≠ c} := fun z₁ hz₁ z₂ hz₂ hxy ↦ by
  apply Fin.ext
  have h1 : z₁.1 ≠ c.1 := fun h ↦ hz₁ (Fin.ext h)
  have h2 : z₂.1 ≠ c.1 := fun h ↦ hz₂ (Fin.ext h)
  have hval : (collapseThreeToTwo c z₁).1 = (collapseThreeToTwo c z₂).1 := congrArg Fin.val hxy
  dsimp only [collapseThreeToTwo] at hval
  split_ifs at hval <;> dsimp only at hval <;> omega

private lemma isRSparse_two_filter_cyclicWord_three (c : Fin 3) (M : ℕ) :
    IsRSparse 2 ((cyclicWord 3 M).filter (· ≠ c)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [cyclicWord_succ, List.filter_append]
    let m := M % 3
    have hm : m < 3 := Nat.mod_lt M (by decide)
    by_cases hmc : m = c.1
    · have hflt : ([⟨m, hm⟩] : List (Fin 3)).filter (· ≠ c) = [] := by simp [hmc]
      rw [hflt, List.append_nil]; exact ih
    · have hflt : ([⟨m, hm⟩] : List (Fin 3)).filter (· ≠ c) = [⟨m, hm⟩] := by
        simp [Fin.ext_iff, hmc]
      rw [hflt]
      rw [isRSparse_two_iff_isChain] at ih ⊢
      rcases eq_or_ne ((cyclicWord 3 M).filter (· ≠ c)) [] with hnil | hne
      · rw [hnil]; simp
      · refine List.IsChain.append ih (List.isChain_singleton _) fun z hz y hy ↦ ?_
        have hy_eq : y = ⟨m, hm⟩ := (by simpa using hy : ⟨m, hm⟩ = y).symm
        rw [hy_eq]
        rcases Nat.eq_zero_or_pos M with rfl | hM_pos
        · simp at hne
        · have hM1 : M = (M - 1) + 1 := (Nat.sub_add_cancel hM_pos).symm
          let m' := (M - 1) % 3
          have hm' : m' < 3 := Nat.mod_lt _ (by decide)
          have hcw_split : cyclicWord 3 M = cyclicWord 3 (M - 1) ++ [⟨m', hm'⟩] := by
            conv_lhs => rw [hM1]
            exact cyclicWord_succ 3 (M - 1)
          by_cases hm'c : m' = c.1
          · have hM2_pos : 1 < M := by
              by_contra hle1
              have hM_eq1 : M = 1 := by omega
              subst hM_eq1
              have hc0 : c = 0 := Fin.ext (by simpa [m'] using hm'c.symm)
              subst hc0
              simp [cyclicWord_def] at hne
            have hM2 : M - 1 = (M - 2) + 1 := by omega
            let m'' := (M - 2) % 3
            have hm'' : m'' < 3 := Nat.mod_lt _ (by decide)
            have hm''_ne_c : m'' ≠ c.1 := by
              rw [← hm'c]; dsimp only [m', m'']; omega
            have hflt_eq : (cyclicWord 3 M).filter (· ≠ c) =
                (cyclicWord 3 (M - 2)).filter (· ≠ c) ++ [⟨m'', hm''⟩] := by
              rw [hcw_split, hM2, cyclicWord_succ, List.filter_append, List.filter_append]
              have hf1 : ([⟨m', hm'⟩] : List (Fin 3)).filter (· ≠ c) = [] := by simp [hm'c]
              have hf2 : ([⟨m'', hm''⟩] : List (Fin 3)).filter (· ≠ c) = [⟨m'', hm''⟩] := by
                simp [Fin.ext_iff, hm''_ne_c]
              rw [hf1, hf2, List.append_nil]
            have hz_eq : z = ⟨m'', hm''⟩ := by
              have : ((cyclicWord 3 M).filter (· ≠ c)).getLast? = some z := hz
              rw [hflt_eq, List.getLast?_append_of_ne_nil _ (by simp)] at this
              simpa using this.symm
            rw [hz_eq]
            intro heq
            have hval := congrArg Fin.val heq
            dsimp only [m'', m] at hval
            omega
          · have hflt_eq : (cyclicWord 3 M).filter (· ≠ c) =
                (cyclicWord 3 (M - 1)).filter (· ≠ c) ++ [⟨m', hm'⟩] := by
              rw [hcw_split, List.filter_append]
              have hf1 : ([⟨m', hm'⟩] : List (Fin 3)).filter (· ≠ c) = [⟨m', hm'⟩] := by
                simp [Fin.ext_iff, hm'c]
              rw [hf1]
            have hz_eq : z = ⟨m', hm'⟩ := by
              have : ((cyclicWord 3 M).filter (· ≠ c)).getLast? = some z := hz
              rw [hflt_eq, List.getLast?_append_of_ne_nil _ (by simp)] at this
              simpa using this.symm
            rw [hz_eq]
            intro heq
            have hval := congrArg Fin.val heq
            dsimp only [m', m] at hval
            omega

/-- Existence of a `u`-saturated block `B₃ : List (Fin 3)` for `distinctLetterCount u = 2` with
both left and right boundary copy-creation for all `x : Fin 3`. -/
private lemma exists_saturated_three_block_of_r_eq_two {β : Type*} {u : List β}
    (hu_len : 2 ≤ u.length) (hhead : u[0] = u[1]) (hlast : u[u.length - 2] = u[u.length - 1])
    (hr : distinctLetterCount u = 2) :
    ∃ B₃ : List (Fin 3),
      IsSeqSaturated Set.univ u B₃ ∧
      (∀ x : Fin 3, ContainsSeqCopy (x :: B₃) u) ∧
      (∀ x : Fin 3, ContainsSeqCopy (B₃ ++ [x]) u) := by
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have : NeZero (distinctLetterCount u) := ⟨by omega⟩
  let L := greedyCyclicLength u
  let M := 3 * (L / 2) + L % 2
  let w₀ : List (Fin 3) := cyclicWord 3 M
  have hmod2 : L % 2 < 2 := Nat.mod_lt L (by decide)
  have hM_div : M / 3 = L / 2 := by
    dsimp only [M]
    rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt (lt_trans hmod2 (by decide)), Nat.add_zero]
  have hM_mod : M % 3 = L % 2 := by
    dsimp only [M]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_trans hmod2 (by decide))]
  have hw₀_sp : IsRSparse (distinctLetterCount u) w₀ := by
    rw [hr]; exact (isRSparse_cyclicWord 3 M).mono (by decide)
  have hw₀_av : AvoidsSeq w₀ u := by
    intro ⟨v, hv_sub, hv_iso⟩
    have hv_card : v.toFinset.card = 2 := by
      rw [← distinctLetterCount_eq_toFinset_card, ← hv_iso.distinctLetterCount_eq, hr]
    have hv_ne : v.toFinset ≠ Finset.univ := fun h ↦ by
      rw [h, Finset.card_univ, Fintype.card_fin] at hv_card; omega
    obtain ⟨c, hc⟩ : ∃ c : Fin 3, c ∉ v.toFinset := by
      by_contra hall; push Not at hall; exact hv_ne (Finset.eq_univ_iff_forall.mpr hall)
    have hcv : c ∉ v := by simpa using hc
    have hv_flt : v <+ w₀.filter (· ≠ c) := by
      have hall : ∀ x ∈ v, decide (x ≠ c) = true := fun x hx ↦
        decide_eq_true fun heq ↦ hcv (heq ▸ hx)
      exact (List.filter_eq_self.mpr hall) ▸ hv_sub.filter (· ≠ c)
    let f := collapseThreeToTwo c
    have hinj : Set.InjOn f {z | z ∈ w₀.filter (· ≠ c)} := fun z₁ hz₁ z₂ hz₂ hxy ↦
      collapseThreeToTwo_injOn c (by simpa using (List.mem_filter.mp hz₁).2)
        (by simpa using (List.mem_filter.mp hz₂).2) hxy
    have hsp2 : IsRSparse 2 ((w₀.filter (· ≠ c)).map f) :=
      (isRSparse_two_filter_cyclicWord_three c M).map_of_injOn hinj
    have hiso2 := isSeqIso_cyclicWord_of_isRSparse 2 hsp2
    let len_flt := ((w₀.filter (· ≠ c)).map f).length
    have hlen_le : len_flt ≤ L := by
      dsimp only [len_flt]
      rw [List.length_map, filter_cyclicWord_three_length c M, hM_div, hM_mod]
      have hdm := Nat.div_add_mod L 2
      split_ifs <;> omega
    have hcont2 : ContainsSeqCopy (cyclicWordNat 2 len_flt) u := by
      rw [← ContainsSeqCopy.congr_left (isSeqIso_cyclicWord_cyclicWordNat 2 _),
        ← ContainsSeqCopy.congr_left hiso2, containsSeqCopy_map_of_injOn hinj]
      exact ⟨v, hv_flt, hv_iso⟩
    have hav2 : AvoidsSeq (cyclicWordNat 2 len_flt) u := by
      have hav_u := (avoidsSeq_cyclicWordNat_iff hu_ne len_flt).mpr hlen_le
      rwa [hr] at hav_u
    exact hav2 hcont2
  have hw₀_ends : ∀ x : Fin 3,
      ContainsSeqCopy (x :: w₀) u ∧ ContainsSeqCopy (w₀ ++ [x]) u := by
    intro x
    let c : Fin 3 := if x = 2 then 1 else 2
    have hcx : c ≠ x := by fin_cases x <;> decide
    have hc_ge_mod : L % 2 ≤ c.1 := by fin_cases x <;> dsimp [c] <;> omega
    let flt := w₀.filter (· ≠ c)
    have hflt_len : flt.length = L := by
      rw [filter_cyclicWord_three_length c M, hM_div, hM_mod,
        ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr hc_ge_mod))]
      exact Nat.div_add_mod L 2
    let f := collapseThreeToTwo c
    have hinj_flt : Set.InjOn f {z | z ∈ flt} := fun z₁ hz₁ z₂ hz₂ hxy ↦
      collapseThreeToTwo_injOn c (by simpa using (List.mem_filter.mp hz₁).2)
        (by simpa using (List.mem_filter.mp hz₂).2) hxy
    have hsp_flt : IsRSparse 2 (flt.map f) :=
      (isRSparse_two_filter_cyclicWord_three c M).map_of_injOn hinj_flt
    have hiso_flt : IsSeqIso (flt.map f) (cyclicWord 2 L) := by
      have h := isSeqIso_cyclicWord_of_isRSparse 2 hsp_flt
      simpa [hflt_len] using h
    have hL_ge_2 : 2 ≤ L := by
      have h := greedyCyclicLength_eq_add_tail hu_len hhead
      dsimp only [L]; omega
    have hflt_surj : ∀ y : Fin 2, y ∈ flt.map f := by
      intro y
      have hnd : ((flt.map f).take 2).Nodup := hsp_flt 0
      have hlen_t : ((flt.map f).take 2).length = 2 := by
        rw [List.length_take, List.length_map, hflt_len]; omega
      have hcard : ((flt.map f).take 2).toFinset.card = Fintype.card (Fin 2) := by
        rw [List.toFinset_card_of_nodup hnd, hlen_t, Fintype.card_fin]
      have huniv : ((flt.map f).take 2).toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ hcard
      have hmem_t : y ∈ (flt.map f).take 2 := by
        rw [← List.mem_toFinset, huniv]; exact Finset.mem_univ y
      exact List.mem_of_mem_take hmem_t
    obtain ⟨e₂, he₂_map⟩ := (isSeqIso_iff_exists_injOn_of_ne_nil
      (List.ne_nil_of_length_pos (by simp [hflt_len]; omega))).mp hiso_flt
    have he₂_inj : Function.Injective e₂ := fun y₁ y₂ hy ↦
      he₂_map.1 (hflt_surj y₁) (hflt_surj y₂) hy
    let g : Fin 3 → Fin (distinctLetterCount u) :=
      fun z ↦ Fin.cast hr.symm (e₂ (f z))
    have hg_inj : Set.InjOn g {z | z ≠ c} := fun z₁ hz₁ z₂ hz₂ hgz ↦ by
      have heq2 : e₂ (f z₁) = e₂ (f z₂) := Fin.cast_injective hr.symm hgz
      exact collapseThreeToTwo_injOn c hz₁ hz₂ (he₂_inj heq2)
    have hflt_g : flt.map g = greedyCyclicWord u := by
      rw [greedyCyclicWord_eq_cyclicWord u]
      have h1 : flt.map g = ((flt.map f).map e₂).map (Fin.cast hr.symm) := by
        simp [List.map_map, g, Function.comp_def]
      rw [h1, he₂_map.2]
      refine List.ext_getElem (by simp [L]) fun idx hidx1 hidx2 ↦ ?_
      simp only [List.getElem_map, getElem_cyclicWord]
      ext
      simp [hr]
    constructor
    · have hsub : x :: flt <+ x :: w₀ := List.cons_sublist_cons.mpr List.filter_sublist
      have hinj_cons : Set.InjOn g {z | z ∈ x :: flt} := fun z₁ hz₁ z₂ hz₂ hgz ↦ by
        have h1 : z₁ ≠ c := by
          rcases List.mem_cons.mp hz₁ with rfl | hz
          · exact hcx.symm
          · simpa using (List.mem_filter.mp hz).2
        have h2 : z₂ ≠ c := by
          rcases List.mem_cons.mp hz₂ with rfl | hz
          · exact hcx.symm
          · simpa using (List.mem_filter.mp hz).2
        exact hg_inj h1 h2 hgz
      have hcons_gc := containsSeqCopy_cons_greedyCyclicWord hu_len hhead (g x)
      rw [← hflt_g, ← List.map_cons, containsSeqCopy_map_of_injOn hinj_cons] at hcons_gc
      exact hcons_gc.mono_sublist hsub
    · have hsub : flt ++ [x] <+ w₀ ++ [x] := List.filter_sublist.append_right [x]
      have hinj_cat : Set.InjOn g {z | z ∈ flt ++ [x]} := fun z₁ hz₁ z₂ hz₂ hgz ↦ by
        have h1 : z₁ ≠ c := by
          rcases List.mem_append.mp hz₁ with hz | hz
          · simpa using (List.mem_filter.mp hz).2
          · rw [List.mem_singleton.mp hz]; exact hcx.symm
        have h2 : z₂ ≠ c := by
          rcases List.mem_append.mp hz₂ with hz | hz
          · simpa using (List.mem_filter.mp hz).2
          · rw [List.mem_singleton.mp hz]; exact hcx.symm
        exact hg_inj h1 h2 hgz
      have hcat_gc := containsSeqCopy_greedyCyclicWord_concat hu_len hlast (g x)
      have hmap_cat : (flt ++ [x]).map g = greedyCyclicWord u ++ [g x] := by
        rw [List.map_append, List.map_singleton, hflt_g]
      rw [← hmap_cat, containsSeqCopy_map_of_injOn hinj_cat] at hcat_gc
      exact hcat_gc.mono_sublist hsub
  let S : Set ℕ := {k : ℕ | ∃ s : List (Fin 3), s.length = k ∧ w₀ <+ s ∧
    IsRSparse (distinctLetterCount u) s ∧ AvoidsSeq s u}
  have hS_ne : S.Nonempty := ⟨w₀.length, w₀, rfl, List.Sublist.refl w₀, hw₀_sp, hw₀_av⟩
  have hS_bdd : BddAbove S := ⟨seqEx 3 u, fun k ⟨s, hlen, _, hsp, hav⟩ ↦
    hlen ▸ length_le_seqEx hu_ne hsp hav⟩
  obtain ⟨B₃, hB₃_len, hw₀_sub, hB₃_sp, hB₃_av⟩ := Nat.sSup_mem hS_ne hS_bdd
  have hB₃_sat : IsSeqSaturated Set.univ u B₃ := by
    refine ⟨⟨hB₃_sp, fun _ _ ↦ trivial, fun i a _ ↦ ?_⟩, hB₃_av⟩
    by_contra hboth
    push Not at hboth
    have hmem : (insertAt B₃ i a).length ∈ S :=
      ⟨insertAt B₃ i a, rfl, hw₀_sub.trans (sublist_insertAt B₃ i a), hboth.1, hboth.2⟩
    have hle : (insertAt B₃ i a).length ≤ sSup S := le_csSup hS_bdd hmem
    rw [length_insertAt, hB₃_len] at hle
    omega
  refine ⟨B₃, hB₃_sat, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hw₀_ends x).1.mono_sublist (List.cons_sublist_cons.mpr hw₀_sub)
  · exact (hw₀_ends x).2.mono_sublist (hw₀_sub.append_right [x])

/-! ### 3. Main Finite Disjoint-Block Linear Saturation Theorem (`thm: aa...bb`) -/

/-- Case `distinctLetterCount u = 2`: linear upper bound on `seqSat n u` for irreducible
double-ended patterns `u`. -/
private lemma seqSat_isBigO_of_r_eq_two {β : Type*} {u : List β}
    (hu_irr : IsSeqIrreducible u) (hu_len : 2 ≤ u.length)
    (hhead : u[0] = u[1]) (hlast : u[u.length - 2] = u[u.length - 1])
    (hr : distinctLetterCount u = 2) :
    (fun n : ℕ ↦ (seqSat n u : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨B₃, hB₃_sat, hB₃_cons, hB₃_cat⟩ :=
    exists_saturated_three_block_of_r_eq_two hu_len hhead hlast hr
  let L := greedyCyclicLength u
  let C := max B₃.length (max L (seqSat 1 u))
  rw [isBigO_nat_iff_exists_linear_bound (seqSat_zero u)]
  refine ⟨C, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [C]
  -- Now `n ≥ 2`. Split on parity `n % 2 = 0` vs `n % 2 = 1`.
  by_cases heven : n % 2 = 0
  · let m := n / 2
    have hm_eq : 2 * m = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero heven)
    let f : Fin m → Fin (distinctLetterCount u) → Fin n :=
      fun k z ↦ ⟨2 * k.1 + z.1, by have := k.isLt; have := z.isLt; omega⟩
    have hf_inj : ∀ k : Fin m, Function.Injective (f k) := fun k z₁ z₂ hz ↦
      Fin.ext (by have := congrArg Fin.val hz; dsimp [f] at this; omega)
    let A : Fin m → Set (Fin n) := fun k ↦ Set.range (f k)
    let B : Fin m → List (Fin n) := fun k ↦ (greedyCyclicWord u).map (f k)
    have hcov : ∀ a : Fin n, ∃ k : Fin m, a ∈ A k := fun a ↦ by
      refine ⟨⟨a.1 / 2, by omega⟩, ⟨⟨a.1 % 2, by omega⟩, ?_⟩⟩
      ext; dsimp [f]; exact Nat.div_add_mod a.1 2
    have hdisj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → Disjoint (A k₁) (A k₂) := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      rintro _ ⟨z₁, rfl⟩ ⟨z₂, hfk⟩
      have hv := congrArg Fin.val hfk
      dsimp [f] at hv
      have : z₁.1 < 2 := hr ▸ z₁.isLt
      have : z₂.1 < 2 := hr ▸ z₂.isLt
      exact hne (Fin.ext (by omega))
    have hsat_all := isSeqSaturated_of_block_partition hu_irr hu_ne A B hcov hdisj
      (fun k ↦ isSeqSaturated_map_inj (f k) (hf_inj k) (isSeqSaturated_greedyCyclicWord hu_ne))
      (fun k _ ha ↦ containsSeqCopy_cons_map_inj (f k) (hf_inj k)
        (containsSeqCopy_cons_greedyCyclicWord hu_len hhead) ha)
      (fun k _ ha ↦ containsSeqCopy_concat_map_inj (f k) (hf_inj k)
        (containsSeqCopy_greedyCyclicWord_concat hu_len hlast) ha)
    have hlen_flat : ((List.ofFn B).flatten).length = m * L := by
      simp [B, L, List.length_flatten, List.map_ofFn, Function.comp_def]
    have hle1 := seqSat_le_length_of_isSeqSaturated hsat_all
    rw [hlen_flat] at hle1
    have hL_le_C : L ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    have hm_le_n : m ≤ n := Nat.div_le_self n 2
    calc seqSat n u ≤ m * L := hle1
      _ ≤ n * C := Nat.mul_le_mul hm_le_n hL_le_C
      _ = C * n := Nat.mul_comm n C
  · -- Odd `n ≥ 3`: write `n = 2 * m + 1` with `m = n / 2 ≥ 1`.
    let m := n / 2
    have hmod1 : n % 2 = 1 := by omega
    have hn_eq : n = 2 * m + 1 := by have := Nat.div_add_mod n 2; omega
    have hm_pos : 1 ≤ m := by omega
    let f₀ : Fin 3 → Fin n := fun z ↦ ⟨z.1, by have := z.isLt; omega⟩
    have hf₀_inj : Function.Injective f₀ := fun z₁ z₂ hz ↦
      Fin.ext (by simpa [f₀] using congrArg Fin.val hz)
    let f_rest : Fin (m - 1) → Fin (distinctLetterCount u) → Fin n :=
      fun t z ↦ ⟨3 + 2 * t.1 + z.1, by
        have := t.isLt; have : z.1 < 2 := hr ▸ z.isLt; omega⟩
    have hf_rest_inj : ∀ t : Fin (m - 1), Function.Injective (f_rest t) := fun t z₁ z₂ hz ↦
      Fin.ext (by have := congrArg Fin.val hz; dsimp [f_rest] at this; omega)
    let A : Fin m → Set (Fin n) := fun k ↦
      if hk0 : k.1 = 0 then Set.range f₀
      else Set.range (f_rest ⟨k.1 - 1, by have := k.isLt; omega⟩)
    let B : Fin m → List (Fin n) := fun k ↦
      if hk0 : k.1 = 0 then B₃.map f₀
      else (greedyCyclicWord u).map (f_rest ⟨k.1 - 1, by have := k.isLt; omega⟩)
    have hcov : ∀ a : Fin n, ∃ k : Fin m, a ∈ A k := fun a ↦ by
      by_cases ha3 : a.1 < 3
      · refine ⟨⟨0, hm_pos⟩, ?_⟩
        simp only [A, ↓reduceDIte]
        exact ⟨⟨a.1, ha3⟩, Fin.ext rfl⟩
      · let t := (a.1 - 3) / 2
        have ht_lt : t < m - 1 := by have := a.isLt; dsimp [t]; omega
        refine ⟨⟨t + 1, by omega⟩, ?_⟩
        simp only [A, Nat.add_one_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        refine ⟨⟨(a.1 - 3) % 2, by rw [hr]; exact Nat.mod_lt _ (by decide)⟩, ?_⟩
        ext; dsimp [f_rest, t]; have := Nat.div_add_mod (a.1 - 3) 2; omega
    have hdisj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → Disjoint (A k₁) (A k₂) := by
      intro k₁ k₂ hne
      rw [Set.disjoint_left]
      intro a ha₁ ha₂
      dsimp only [A] at ha₁ ha₂
      split_ifs at ha₁ ha₂ with h1 h2
      · exact hne (Fin.ext (h1.trans h2.symm))
      · obtain ⟨z₁, rfl⟩ := ha₁; obtain ⟨z₂, hfk⟩ := ha₂
        have hv := congrArg Fin.val hfk
        dsimp [f₀, f_rest] at hv; have := z₁.isLt; omega
      · obtain ⟨z₁, rfl⟩ := ha₁; obtain ⟨z₂, hfk⟩ := ha₂
        have hv := congrArg Fin.val hfk
        dsimp [f₀, f_rest] at hv; have := z₂.isLt; omega
      · obtain ⟨z₁, rfl⟩ := ha₁; obtain ⟨z₂, hfk⟩ := ha₂
        have hv := congrArg Fin.val hfk
        dsimp [f_rest] at hv
        have : z₁.1 < 2 := hr ▸ z₁.isLt
        have : z₂.1 < 2 := hr ▸ z₂.isLt
        exact hne (Fin.ext (by omega))
    have hsat_k : ∀ k : Fin m, IsSeqSaturated (A k) u (B k) := fun k ↦ by
      dsimp only [A, B]
      split_ifs
      · exact isSeqSaturated_map_inj f₀ hf₀_inj hB₃_sat
      · exact isSeqSaturated_map_inj _ (hf_rest_inj _) (isSeqSaturated_greedyCyclicWord hu_ne)
    have hcons_k : ∀ (k : Fin m) (a : Fin n), a ∈ A k → ContainsSeqCopy (a :: B k) u :=
      fun k a ha ↦ by
        dsimp only [A, B] at ha ⊢
        split_ifs at ha ⊢
        · exact containsSeqCopy_cons_map_inj f₀ hf₀_inj hB₃_cons ha
        · exact containsSeqCopy_cons_map_inj _ (hf_rest_inj _)
            (containsSeqCopy_cons_greedyCyclicWord hu_len hhead) ha
    have hcat_k : ∀ (k : Fin m) (a : Fin n), a ∈ A k → ContainsSeqCopy (B k ++ [a]) u :=
      fun k a ha ↦ by
        dsimp only [A, B] at ha ⊢
        split_ifs at ha ⊢
        · exact containsSeqCopy_concat_map_inj f₀ hf₀_inj hB₃_cat ha
        · exact containsSeqCopy_concat_map_inj _ (hf_rest_inj _)
            (containsSeqCopy_greedyCyclicWord_concat hu_len hlast) ha
    have hsat_all := isSeqSaturated_of_block_partition hu_irr hu_ne A B hcov hdisj
      hsat_k hcons_k hcat_k
    have hlen_le : ((List.ofFn B).flatten).length ≤ C * n := by
      have hB_le : ∀ k : Fin m, (B k).length ≤ C := fun k ↦ by
        dsimp only [B]
        split_ifs
        · simp only [List.length_map]; exact le_max_left _ _
        · simp only [List.length_map, length_greedyCyclicWord]
          exact le_trans (le_max_left L _) (le_max_right _ _)
      have h1 : ((List.ofFn B).flatten).length = ((List.ofFn B).map List.length).sum :=
        List.length_flatten
      rw [h1, List.map_ofFn, Fin.sum_ofFn]
      calc ∑ k : Fin m, (List.length ∘ B) k
          ≤ ∑ _k : Fin m, C := Finset.sum_le_sum fun k _ ↦ hB_le k
        _ = m * C := by simp
        _ ≤ n * C := Nat.mul_le_mul_right C (by omega)
        _ = C * n := Nat.mul_comm n C
    exact (seqSat_le_length_of_isSeqSaturated hsat_all).trans hlen_le

/-- Case `3 ≤ distinctLetterCount u`: paper's exact disjoint-block construction on `j` blocks of
size `r + 1` carrying `greedyCyclicExpandedWord u` and `q - j` blocks of size `r` carrying
`greedyCyclicWord u` whenever `n ≥ r * (r - 1)`. -/
private lemma seqSat_le_of_r_ge_three {β : Type*} {u : List β}
    (hu_irr : IsSeqIrreducible u) (hu_len : 2 ≤ u.length)
    (hhead : u[0] = u[1]) (hlast : u[u.length - 2] = u[u.length - 1])
    (hr : 3 ≤ distinctLetterCount u) {n : ℕ}
    (hn : distinctLetterCount u * (distinctLetterCount u - 1) ≤ n) :
    seqSat n u ≤
      (greedyCyclicLength u + greedyCyclicLength u / distinctLetterCount u + 1) * n := by
  let r := distinctLetterCount u
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  let q := n / r
  let j := n % r
  have hj_lt_r : j < r := Nat.mod_lt n (by omega)
  have hdiv_eq : r * q + j = n := Nat.div_add_mod n r
  have hj_le_q : j ≤ q := by
    have hr1 : r * (r - 1) ≤ r * q + j := hdiv_eq ▸ hn
    by_contra hgt
    have hq_le : q + 1 ≤ r - 1 := by omega
    have hmul : r * (q + 1) ≤ r * (r - 1) := Nat.mul_le_mul_left r hq_le
    rw [Nat.mul_add_one] at hmul
    omega
  have hn_decomp : j * (r + 1) + (q - j) * r = n := by
    have : j * (r + 1) + (q - j) * r = r * (j + (q - j)) + j := by ring
    rw [this, Nat.add_sub_of_le hj_le_q, hdiv_eq]
  let f_exp : Fin j → Fin (r + 1) → Fin n :=
    fun k z ↦ ⟨k.1 * (r + 1) + z.1, by
      have hk : k.1 + 1 ≤ j := k.isLt
      have hz : z.1 < r + 1 := z.isLt
      have h1 : k.1 * (r + 1) + z.1 < (k.1 + 1) * (r + 1) := by ring_nf; omega
      have h2 : (k.1 + 1) * (r + 1) ≤ j * (r + 1) := Nat.mul_le_mul_right (r + 1) hk
      omega⟩
  have hf_exp_inj : ∀ k : Fin j, Function.Injective (f_exp k) := fun k z₁ z₂ hz ↦
    Fin.ext (by have := congrArg Fin.val hz; dsimp [f_exp] at this; omega)
  let f_std : Fin (q - j) → Fin r → Fin n :=
    fun t z ↦ ⟨j * (r + 1) + t.1 * r + z.1, by
      have ht : t.1 + 1 ≤ q - j := t.isLt
      have hz : z.1 < r := z.isLt
      have h1 : t.1 * r + z.1 < (t.1 + 1) * r := by ring_nf; omega
      have h2 : (t.1 + 1) * r ≤ (q - j) * r := Nat.mul_le_mul_right r ht
      omega⟩
  have hf_std_inj : ∀ t : Fin (q - j), Function.Injective (f_std t) := fun t z₁ z₂ hz ↦
    Fin.ext (by have := congrArg Fin.val hz; dsimp [f_std] at this; omega)
  let A : Fin q → Set (Fin n) := fun k ↦
    if hk : k.1 < j then Set.range (f_exp ⟨k.1, hk⟩)
    else Set.range (f_std ⟨k.1 - j, by have := k.isLt; omega⟩)
  let B : Fin q → List (Fin n) := fun k ↦
    if hk : k.1 < j then (greedyCyclicExpandedWord u).map (f_exp ⟨k.1, hk⟩)
    else (greedyCyclicWord u).map (f_std ⟨k.1 - j, by have := k.isLt; omega⟩)
  have hcov : ∀ a : Fin n, ∃ k : Fin q, a ∈ A k := fun a ↦ by
    by_cases ha_exp : a.1 < j * (r + 1)
    · let k₀ := a.1 / (r + 1)
      have hk₀_lt : k₀ < j := (Nat.div_lt_iff_lt_mul (by omega)).mpr ha_exp
      refine ⟨⟨k₀, lt_of_lt_of_le hk₀_lt hj_le_q⟩, ?_⟩
      simp only [A, hk₀_lt, ↓reduceDIte]
      refine ⟨⟨a.1 % (r + 1), Nat.mod_lt _ (by omega)⟩, ?_⟩
      ext; dsimp [f_exp, k₀]
      have hdm := Nat.div_add_mod a.1 (r + 1)
      linarith
    · have ha_ge : j * (r + 1) ≤ a.1 := Nat.le_of_not_lt ha_exp
      let rem := a.1 - j * (r + 1)
      have hrem_lt : rem < (q - j) * r := by have := a.isLt; omega
      let t₀ := rem / r
      have ht₀_lt : t₀ < q - j := (Nat.div_lt_iff_lt_mul (by omega)).mpr hrem_lt
      refine ⟨⟨j + t₀, lt_of_lt_of_eq (Nat.add_lt_add_left ht₀_lt j)
        (Nat.add_sub_of_le hj_le_q)⟩, ?_⟩
      have hnot_lt : ¬ j + t₀ < j := Nat.not_lt.mpr (Nat.le_add_right j t₀)
      simp only [A, hnot_lt, ↓reduceDIte, Nat.add_sub_cancel_left]
      refine ⟨⟨rem % r, Nat.mod_lt _ (by omega)⟩, ?_⟩
      ext; dsimp [f_std, t₀, rem]
      have hdm := Nat.div_add_mod (a.1 - j * (r + 1)) r
      have hmul : (a.1 - j * (r + 1)) / r * r = r * ((a.1 - j * (r + 1)) / r) := Nat.mul_comm _ _
      omega
  have hdisj : ∀ k₁ k₂ : Fin q, k₁ ≠ k₂ → Disjoint (A k₁) (A k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro a ha₁ ha₂
    dsimp only [A] at ha₁ ha₂
    split_ifs at ha₁ ha₂ with h1 h2 h2
    · obtain ⟨z₁, rfl⟩ := ha₁; obtain ⟨z₂, hfk⟩ := ha₂
      have hv := congrArg Fin.val hfk
      dsimp [f_exp] at hv
      have hz1 : z₁.1 < r + 1 := z₁.isLt
      have hz2 : z₂.1 < r + 1 := z₂.isLt
      have hkeq : k₁.1 = k₂.1 := by
        by_contra hkne
        rcases lt_or_gt_of_ne hkne with hlt | hlt
        · have : (k₁.1 + 1) * (r + 1) ≤ k₂.1 * (r + 1) := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_one_mul] at this; omega
        · have : (k₂.1 + 1) * (r + 1) ≤ k₁.1 * (r + 1) := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_one_mul] at this; omega
      exact hne (Fin.ext hkeq)
    · obtain ⟨z₁, rfl⟩ := ha₁; obtain ⟨z₂, hfk⟩ := ha₂
      have hv := congrArg Fin.val hfk
      dsimp [f_exp, f_std] at hv
      have hk1 : (k₁.1 + 1) * (r + 1) ≤ j * (r + 1) := Nat.mul_le_mul_right _ h1
      have hz1 : z₁.1 < r + 1 := z₁.isLt
      rw [Nat.add_one_mul] at hk1; omega
    · obtain ⟨z₁, rfl⟩ := ha₁; obtain ⟨z₂, hfk⟩ := ha₂
      have hv := congrArg Fin.val hfk
      dsimp [f_exp, f_std] at hv
      have hk2 : (k₂.1 + 1) * (r + 1) ≤ j * (r + 1) := Nat.mul_le_mul_right _ h2
      have hz2 : z₂.1 < r + 1 := z₂.isLt
      rw [Nat.add_one_mul] at hk2; omega
    · obtain ⟨z₁, rfl⟩ := ha₁; obtain ⟨z₂, hfk⟩ := ha₂
      have hv := congrArg Fin.val hfk
      dsimp [f_std] at hv
      have hz1 : z₁.1 < r := z₁.isLt
      have hz2 : z₂.1 < r := z₂.isLt
      have hteq : k₁.1 - j = k₂.1 - j := by
        by_contra htne
        rcases lt_or_gt_of_ne htne with hlt | hlt
        · have : (k₁.1 - j + 1) * r ≤ (k₂.1 - j) * r := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_one_mul] at this; omega
        · have : (k₂.1 - j + 1) * r ≤ (k₁.1 - j) * r := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_one_mul] at this; omega
      exact hne (Fin.ext (by omega))
  have hsat_k : ∀ k : Fin q, IsSeqSaturated (A k) u (B k) := fun k ↦ by
    dsimp only [A, B]
    split_ifs with hk
    · exact isSeqSaturated_map_inj _ (hf_exp_inj _)
        (isSeqSaturated_greedyCyclicExpandedWord hr hu_len hhead hlast)
    · exact isSeqSaturated_map_inj _ (hf_std_inj _) (isSeqSaturated_greedyCyclicWord hu_ne)
  have hcons_k : ∀ (k : Fin q) (a : Fin n), a ∈ A k → ContainsSeqCopy (a :: B k) u :=
    fun k a ha ↦ by
      dsimp only [A, B] at ha ⊢
      split_ifs at ha ⊢
      · exact containsSeqCopy_cons_map_inj _ (hf_exp_inj _)
          (containsSeqCopy_cons_greedyCyclicExpandedWord hu_len hhead) ha
      · exact containsSeqCopy_cons_map_inj _ (hf_std_inj _)
          (containsSeqCopy_cons_greedyCyclicWord hu_len hhead) ha
  have hcat_k : ∀ (k : Fin q) (a : Fin n), a ∈ A k → ContainsSeqCopy (B k ++ [a]) u :=
    fun k a ha ↦ by
      dsimp only [A, B] at ha ⊢
      split_ifs at ha ⊢
      · exact containsSeqCopy_concat_map_inj _ (hf_exp_inj _)
          (containsSeqCopy_greedyCyclicExpandedWord_concat hu_len hlast) ha
      · exact containsSeqCopy_concat_map_inj _ (hf_std_inj _)
          (containsSeqCopy_greedyCyclicWord_concat hu_len hlast) ha
  have hsat_all := isSeqSaturated_of_block_partition hu_irr hu_ne A B hcov hdisj
    hsat_k hcons_k hcat_k
  let K := greedyCyclicLength u + greedyCyclicLength u / r + 1
  have hlen_le : ((List.ofFn B).flatten).length ≤ K * n := by
    have hB_le : ∀ k : Fin q, (B k).length ≤ K := fun k ↦ by
      dsimp only [B, K]
      split_ifs
      · simp only [List.length_map, length_greedyCyclicExpandedWord]
        exact Nat.le_succ _
      · rw [List.length_map]
        change (greedyCyclicWord u).length ≤ K
        rw [length_greedyCyclicWord]
        exact le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
    have h1 : ((List.ofFn B).flatten).length = ((List.ofFn B).map List.length).sum :=
      List.length_flatten
    rw [h1, List.map_ofFn, Fin.sum_ofFn]
    have hq_le_n : q ≤ n := Nat.div_le_self n r
    calc ∑ k : Fin q, (List.length ∘ B) k
        ≤ ∑ _k : Fin q, K := Finset.sum_le_sum fun k _ ↦ hB_le k
      _ = q * K := by simp
      _ ≤ n * K := Nat.mul_le_mul_right K hq_le_n
      _ = K * n := Nat.mul_comm n K
  exact (seqSat_le_length_of_isSeqSaturated hsat_all).trans hlen_le

/-- **Linear saturation for irreducible double-ended sequences**: if `u` is irreducible, has length
at least `2`, and both starts and ends with two equal consecutive letters, then
$\mathrm{Sat}(n, u) = O(n)$ as $n \to \infty$. -/
theorem seqSat_isBigO_of_irreducible_doubleEnds {β : Type*} {u : List β}
    (hu_irr : IsSeqIrreducible u) (hu_len : 2 ≤ u.length)
    (hhead : u[0] = u[1]) (hlast : u[u.length - 2] = u[u.length - 1]) :
    (fun n : ℕ ↦ (seqSat n u : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
  have hu_ne : u ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hr_pos : 0 < distinctLetterCount u := distinctLetterCount_pos_iff.mpr hu_ne
  rcases lt_trichotomy (distinctLetterCount u) 2 with hr1 | hr2 | hr3
  · have hr_eq1 : distinctLetterCount u = 1 := by omega
    rw [isBigO_nat_iff_exists_linear_bound (seqSat_zero u)]
    exact ⟨u.length - 1, seqSat_le_of_distinctLetterCount_eq_one hu_len hr_eq1⟩
  · exact seqSat_isBigO_of_r_eq_two hu_irr hu_len hhead hlast hr2
  · have hr_ge3 : 3 ≤ distinctLetterCount u := hr3
    let r := distinctLetterCount u
    let N₀ := r * (r - 1)
    let K := greedyCyclicLength u + greedyCyclicLength u / r + 1
    let M := (Finset.range N₀).sup (fun m ↦ seqSat m u)
    rw [isBigO_nat_iff_exists_linear_bound (seqSat_zero u)]
    refine ⟨K + M, fun n ↦ ?_⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · by_cases hlt : n < N₀
      · have hle_M : seqSat n u ≤ M := Finset.le_sup (f := fun m ↦ seqSat m u)
          (Finset.mem_range.mpr hlt)
        have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        calc seqSat n u ≤ M := hle_M
          _ ≤ K + M := Nat.le_add_left M K
          _ = (K + M) * 1 := (Nat.mul_one _).symm
          _ ≤ (K + M) * n := Nat.mul_le_mul_left _ hn1
      · have hn_ge : N₀ ≤ n := Nat.le_of_not_lt hlt
        have hle_K := seqSat_le_of_r_ge_three hu_irr hu_len hhead hlast hr_ge3 hn_ge
        calc seqSat n u ≤ K * n := hle_K
          _ ≤ (K + M) * n := Nat.mul_le_mul_right n (Nat.le_add_right K M)


end Papers.arxiv_2512_17683
