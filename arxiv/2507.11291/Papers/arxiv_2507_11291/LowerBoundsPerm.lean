module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aram Berendsohn, "Permutation
   patterns in streams", arXiv:2507.11291, https://arxiv.org/abs/2507.11291. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11291.LowerBoundsSeq
import Mathlib.Tactic.Linarith

/-!
# Linear Space Lower Bounds for Non-Monotone `PPM` Patterns

This module formalizes Section 4.1 (`sec:disj-hardness`) and Theorem `p:lb-non-mon`
(`main.tex:218`, multi-pass at `main.tex:534`) of Benjamin Aram Berendsohn,
*Permutation patterns in streams* (`arXiv:2507.11291`).

## Main results

* `isKHard_intersects_ppm_4abc`: Lemma `prop:OLPPM_lower_bound_4abc` (`main.tex:541`) for
  `4231`, `4213`, `4132`, `4123`.
* `isKHard_intersects_ppm_pat4312`: Lemma `prop:OLPPM_lower_bound_4213` (`main.tex:709`) for
  `4312`.
* `isKHard_intersects_ppm_3142_or_2143`: Lemma `prop:OLPPM_lower_bound_2143_2413`
  (`main.tex:731`) for `3142` and `2143`.
* `theorem_lb_non_mon_passes`, `theorem_lb_non_mon`: multi-pass (`main.tex:534`) and 1-pass
  (Theorem `p:lb-non-mon`, `main.tex:218`) $\Omega_\pi(n / p)$ and $\Omega_\pi(n)$ lower
  bounds for every non-monotone pattern of length at least $4$.
-/

public section

namespace Papers.arxiv_2507_11291

open Cslib Cslib.Streaming Cslib.Communication

/-! ### Section 4.1: `intersectsFun`-hardness for length-4 non-monotone patterns -/

/-- Generic 2-element block stream helper: given `n` blocks of width `w` (`2 ≤ w`) and disjoint
offsets `u, v < w`, `blockStream` emits for `i = 0, ..., n - 1` (in ascending order if `asc = true`,
or descending order if `asc = false`) either `(w * r + u, w * r + v)` if `X r = true` or
`(w * r + v, w * r + u)` otherwise. -/
private def blockStream (n w : ℕ) (u v : Fin w) (asc : Bool) (X : BitString n) :
    List (Fin (w * n)) :=
  let idx := if asc then List.finRange n else (List.finRange n).reverse
  idx.flatMap fun r ↦
    if X r = true then [⟨w * r.val + u.val, by nlinarith [r.isLt, u.isLt]⟩,
      ⟨w * r.val + v.val, by nlinarith [r.isLt, v.isLt]⟩]
    else [⟨w * r.val + v.val, by nlinarith [r.isLt, v.isLt]⟩,
      ⟨w * r.val + u.val, by nlinarith [r.isLt, u.isLt]⟩]

private theorem blockStream_length (n w : ℕ) (u v : Fin w) (asc : Bool) (X : BitString n) :
    (blockStream n w u v asc X).length = 2 * n := by
  have hmap : ∀ xs : List (Fin n),
      (xs.flatMap fun r ↦
        if X r = true then [(⟨w * r.val + u.val, by nlinarith [r.isLt, u.isLt]⟩ : Fin (w * n)),
          ⟨w * r.val + v.val, by nlinarith [r.isLt, v.isLt]⟩]
        else [⟨w * r.val + v.val, by nlinarith [r.isLt, v.isLt]⟩,
          ⟨w * r.val + u.val, by nlinarith [r.isLt, u.isLt]⟩]).length = 2 * xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      split_ifs <;> simp [ih] <;> omega
  dsimp only [blockStream]
  rw [hmap]
  cases asc <;> simp

private theorem blockStream_getElem_even (n w : ℕ) (u v : Fin w) (asc : Bool)
    (X : BitString n) (i : Fin n) :
    (blockStream n w u v asc X)[2 * i.val]'(by rw [blockStream_length]; omega) =
      let r : Fin n := if asc then i else i.rev
      if X r = true then ⟨w * r.val + u.val, by nlinarith [r.isLt, u.isLt]⟩
      else ⟨w * r.val + v.val, by nlinarith [r.isLt, v.isLt]⟩ := by
  let blk : Fin n → List (Fin (w * n)) := fun r ↦
    if X r = true then [⟨w * r.val + u.val, by nlinarith [r.isLt, u.isLt]⟩,
      ⟨w * r.val + v.val, by nlinarith [r.isLt, v.isLt]⟩]
    else [⟨w * r.val + v.val, by nlinarith [r.isLt, v.isLt]⟩,
      ⟨w * r.val + u.val, by nlinarith [r.isLt, u.isLt]⟩]
  have hlen_blk : ∀ l : List (Fin n), (l.flatMap blk).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
      dsimp only [blk]
      split_ifs <;> simp <;> omega
  have hgen : ∀ (xs : List (Fin n)) (j : ℕ) (hj : j < xs.length),
      (xs.flatMap blk)[2 * j]'(by rw [hlen_blk]; omega) =
      if X (xs[j]'hj) = true then
        ⟨w * (xs[j]'hj).val + u.val, by nlinarith [(xs[j]'hj).isLt, u.isLt]⟩
      else ⟨w * (xs[j]'hj).val + v.val, by nlinarith [(xs[j]'hj).isLt, v.isLt]⟩ := by
    intro xs
    induction xs with
    | nil => intro j hj; simp at hj
    | cons x xs ih =>
      intro j hj
      cases j with
      | zero =>
        simp only [List.flatMap_cons, blk, Nat.mul_zero, List.getElem_cons_zero]
        split_ifs <;> rfl
      | succ j' =>
        have hstep : 2 * (j' + 1) = (2 * j' + 1) + 1 := by omega
        have hcons : (x :: xs).flatMap blk = blk x ++ xs.flatMap blk := List.flatMap_cons
        simp only [hcons, hstep]
        dsimp only [blk]
        split_ifs with hx <;>
          simpa [List.getElem_cons_succ] using ih j' (by simp at hj; omega)
  dsimp only [blockStream]
  cases asc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := hgen (List.finRange n).reverse i.val (by simp)
    have hrev : (List.finRange n).reverse[i.val]'(by simp) = i.rev :=
      Fin.ext (by simp [List.getElem_reverse, Fin.val_rev]; omega)
    rw [hrev] at h1
    exact h1
  · simp only [↓reduceIte]
    have h1 := hgen (List.finRange n) i.val (by simp)
    simpa [blk] using h1

private theorem blockStream_getElem_odd (n w : ℕ) (u v : Fin w) (asc : Bool)
    (X : BitString n) (i : Fin n) :
    (blockStream n w u v asc X)[2 * i.val + 1]'(by rw [blockStream_length]; omega) =
      let r : Fin n := if asc then i else i.rev
      if X r = true then ⟨w * r.val + v.val, by nlinarith [r.isLt, v.isLt]⟩
      else ⟨w * r.val + u.val, by nlinarith [r.isLt, u.isLt]⟩ := by
  let blk : Fin n → List (Fin (w * n)) := fun r ↦
    if X r = true then [⟨w * r.val + u.val, by nlinarith [r.isLt, u.isLt]⟩,
      ⟨w * r.val + v.val, by nlinarith [r.isLt, v.isLt]⟩]
    else [⟨w * r.val + v.val, by nlinarith [r.isLt, v.isLt]⟩,
      ⟨w * r.val + u.val, by nlinarith [r.isLt, u.isLt]⟩]
  have hlen_blk : ∀ l : List (Fin n), (l.flatMap blk).length = 2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
      dsimp only [blk]
      split_ifs <;> simp <;> omega
  have hgen : ∀ (xs : List (Fin n)) (j : ℕ) (hj : j < xs.length),
      (xs.flatMap blk)[2 * j + 1]'(by rw [hlen_blk]; omega) =
      if X (xs[j]'hj) = true then
        ⟨w * (xs[j]'hj).val + v.val, by nlinarith [(xs[j]'hj).isLt, v.isLt]⟩
      else ⟨w * (xs[j]'hj).val + u.val, by nlinarith [(xs[j]'hj).isLt, u.isLt]⟩ := by
    intro xs
    induction xs with
    | nil => intro j hj; simp at hj
    | cons x xs ih =>
      intro j hj
      cases j with
      | zero =>
        simp only [List.flatMap_cons, blk, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
        split_ifs <;> rfl
      | succ j' =>
        have hstep : 2 * (j' + 1) + 1 = (2 * j' + 1) + 2 := by omega
        have hcons : (x :: xs).flatMap blk = blk x ++ xs.flatMap blk := List.flatMap_cons
        simp only [hcons, hstep]
        dsimp only [blk]
        split_ifs with hx <;>
          simpa [List.getElem_cons_succ] using ih j' (by simp at hj; omega)
  dsimp only [blockStream]
  cases asc
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := hgen (List.finRange n).reverse i.val (by simp)
    have hrev : (List.finRange n).reverse[i.val]'(by simp) = i.rev :=
      Fin.ext (by simp [List.getElem_reverse, Fin.val_rev]; omega)
    rw [hrev] at h1
    exact h1
  · simp only [↓reduceIte]
    have h1 := hgen (List.finRange n) i.val (by simp)
    simpa [blk] using h1

private theorem blockStream_nodup {n w : ℕ} {u v : Fin w} (huv : u ≠ v) (asc : Bool)
    (X : BitString n) : (blockStream n w u v asc X).Nodup := by
  dsimp only [blockStream]
  rw [List.nodup_flatMap]
  have hnd : (if asc then List.finRange n else (List.finRange n).reverse).Nodup := by
    cases asc <;> simp [List.nodup_finRange]
  refine ⟨fun r _ ↦ ?_, hnd.imp fun {a b} hab x hx1 hx2 ↦ ?_⟩
  · split_ifs <;>
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true]
    · exact ⟨fun h ↦ huv (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)),
        not_false⟩
    · exact ⟨fun h ↦ huv.symm (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)),
        not_false⟩
  · have hval : ∀ (r : Fin n) (z : Fin (w * n)),
        z ∈ (if X r = true then
            [(⟨w * r.val + u.val, by nlinarith [r.isLt, u.isLt]⟩ : Fin (w * n)),
             ⟨w * r.val + v.val, by nlinarith [r.isLt, v.isLt]⟩]
          else [⟨w * r.val + v.val, by nlinarith [r.isLt, v.isLt]⟩,
            ⟨w * r.val + u.val, by nlinarith [r.isLt, u.isLt]⟩]) →
        z.val / w = r.val := by
      intro r z hz
      have hw : 0 < w := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact u.elim0)
      split_ifs at hz <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
        rcases hz with rfl | rfl <;>
        simp [Nat.mul_add_div hw, Nat.div_eq_of_lt u.isLt, Nat.div_eq_of_lt v.isLt]
    exact hab (Fin.ext ((hval a x hx1).symm.trans (hval b x hx2)))

private theorem blockStream_mem_iff {n w : ℕ} {u v : Fin w} (asc : Bool) (X : BitString n)
    (z : Fin (w * n)) :
    z ∈ blockStream n w u v asc X ↔ z.val % w = u.val ∨ z.val % w = v.val := by
  have hw : 0 < w := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact u.elim0)
  dsimp only [blockStream]
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, -, hz⟩
    split_ifs at hz <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
      rcases hz with rfl | rfl <;>
      simp [Nat.mod_eq_of_lt u.isLt, Nat.mod_eq_of_lt v.isLt]
  · intro hmod
    let r : Fin n := ⟨z.val / w, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using z.isLt)⟩
    refine ⟨r, by cases asc <;> simp, ?_⟩
    have hz_eq : w * r.val + z.val % w = z.val := Nat.div_add_mod z.val w
    rcases hmod with hu | hv
    · split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] <;> omega
    · split_ifs <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] <;> omega

/-- Every element at index `p` of `blockStream n w u v asc X` lies in block `r = ip` (ascending)
or `r = ip.rev` (descending), where `ip = p / 2`. -/
private theorem blockStream_val_bounds (n w : ℕ) (u v : Fin w) (asc : Bool) (X : BitString n)
    (p : ℕ) (hp : p < (blockStream n w u v asc X).length) :
    let ip : Fin n := ⟨p / 2, by rw [blockStream_length] at hp; omega⟩
    let r : Fin n := if asc then ip else ip.rev
    w * r.val ≤ ((blockStream n w u v asc X)[p]'hp).val ∧
      ((blockStream n w u v asc X)[p]'hp).val < w * (r.val + 1) := by
  have hlen := blockStream_length n w u v asc X
  have hp_n : p / 2 < n := by omega
  let ip : Fin n := ⟨p / 2, hp_n⟩
  let r : Fin n := if asc then ip else ip.rev
  rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
  · have hk : k = ip.val := by simp [ip]
    have hget := blockStream_getElem_even n w u v asc X ip
    have hidx : (blockStream n w u v asc X)[2 * k]'hp =
        (blockStream n w u v asc X)[2 * ip.val]'(by omega) := by congr 1; omega
    dsimp only
    rw [hidx, hget]
    rcases asc with _ | _ <;> dsimp only [ip] <;> split_ifs <;> dsimp only <;>
      exact ⟨by omega, by nlinarith [u.isLt, v.isLt]⟩
  · have hk : k = ip.val := by simp [ip]; omega
    have hget := blockStream_getElem_odd n w u v asc X ip
    have hidx : (blockStream n w u v asc X)[2 * k + 1]'hp =
        (blockStream n w u v asc X)[2 * ip.val + 1]'(by omega) := by congr 1; omega
    dsimp only
    rw [hidx, hget]
    rcases asc with _ | _ <;> dsimp only [ip] <;> split_ifs <;> dsimp only <;>
      exact ⟨by omega, by nlinarith [u.isLt, v.isLt]⟩

/-- In an ascending `blockStream` with `v < u`, any decreasing pair `(p, q)` (`p < q`) lies in the
same block `i` with `X i = true` (`p = 2i, q = 2i + 1`, values `(w*i + u, w*i + v)`). -/
private theorem blockStream_asc_desc_pair {n w : ℕ} {u v : Fin w} (hvu : v < u)
    {X : BitString n} {p q : ℕ} (hp : p < (blockStream n w u v true X).length)
    (hq : q < (blockStream n w u v true X).length) (hpq : p < q)
    (hgt : (blockStream n w u v true X)[q]'hq < (blockStream n w u v true X)[p]'hp) :
    ∃ i : Fin n, X i = true ∧ p = 2 * i.val ∧ q = 2 * i.val + 1 ∧
      (blockStream n w u v true X)[p]'hp = ⟨w * i.val + u.val, by nlinarith [i.isLt, u.isLt]⟩ ∧
      (blockStream n w u v true X)[q]'hq = ⟨w * i.val + v.val, by nlinarith [i.isLt, v.isLt]⟩ := by
  have hlen := blockStream_length n w u v true X
  have hp_n : p / 2 < n := by omega
  have hq_n : q / 2 < n := by omega
  let ip : Fin n := ⟨p / 2, hp_n⟩
  let iq : Fin n := ⟨q / 2, hq_n⟩
  have hbp := blockStream_val_bounds n w u v true X p hp
  have hbq := blockStream_val_bounds n w u v true X q hq
  simp only [↓reduceIte] at hbp hbq
  have hi_eq : ip = iq := by
    apply Fin.ext
    have hle : p / 2 ≤ q / 2 := by omega
    rcases hle.eq_or_lt with h | hlt
    · exact h
    · exfalso
      have h1 : w * (p / 2 + 1) ≤ w * (q / 2) := Nat.mul_le_mul_left w hlt
      have h2 : ((blockStream n w u v true X)[q]'hq).val <
          ((blockStream n w u v true X)[p]'hp).val := Fin.lt_def.mp hgt
      omega
  have hdiv : p / 2 = q / 2 := congrArg Fin.val hi_eq
  have hp_eq : p = 2 * ip.val := by change p = 2 * (p / 2); omega
  have hq_eq : q = 2 * ip.val + 1 := by change q = 2 * (p / 2) + 1; omega
  have hget_p : (blockStream n w u v true X)[p]'hp =
      if X ip = true then ⟨w * ip.val + u.val, by nlinarith [ip.isLt, u.isLt]⟩
      else ⟨w * ip.val + v.val, by nlinarith [ip.isLt, v.isLt]⟩ := by
    have h0 := blockStream_getElem_even n w u v true X ip
    simp only [↓reduceIte] at h0
    have hidx : (blockStream n w u v true X)[p]'hp =
        (blockStream n w u v true X)[2 * ip.val]'(by omega) := by congr 1
    exact hidx.trans h0
  have hget_q : (blockStream n w u v true X)[q]'hq =
      if X ip = true then ⟨w * ip.val + v.val, by nlinarith [ip.isLt, v.isLt]⟩
      else ⟨w * ip.val + u.val, by nlinarith [ip.isLt, u.isLt]⟩ := by
    have h0 := blockStream_getElem_odd n w u v true X ip
    simp only [↓reduceIte] at h0
    have hidx : (blockStream n w u v true X)[q]'hq =
        (blockStream n w u v true X)[2 * ip.val + 1]'(by omega) := by congr 1
    exact hidx.trans h0
  have hipX : X ip = true := by
    rcases hX : X ip with _ | _
    · exfalso
      rw [hget_p, hget_q] at hgt
      simp only [hX, Bool.false_eq_true, ↓reduceIte] at hgt
      have : w * ip.val + u.val < w * ip.val + v.val := Fin.lt_def.mp hgt
      have : v.val < u.val := hvu
      omega
    · rfl
  simp only [hipX, ↓reduceIte] at hget_p hget_q
  exact ⟨ip, hipX, hp_eq, hq_eq, hget_p, hget_q⟩

/-- In a descending `blockStream`, any increasing pair `(p, q)` (`p < q`) lies in the same block
(`p / 2 = q / 2` and `q = p + 1`). -/
private theorem blockStream_desc_inc_same_block {n w : ℕ} {u v : Fin w}
    {X : BitString n} {p q : ℕ} (hp : p < (blockStream n w u v false X).length)
    (hq : q < (blockStream n w u v false X).length) (hpq : p < q)
    (hlt : (blockStream n w u v false X)[p]'hp < (blockStream n w u v false X)[q]'hq) :
    p / 2 = q / 2 ∧ q = p + 1 := by
  have hlen := blockStream_length n w u v false X
  have hp_n : p / 2 < n := by omega
  have hq_n : q / 2 < n := by omega
  let ip : Fin n := ⟨p / 2, hp_n⟩
  let iq : Fin n := ⟨q / 2, hq_n⟩
  have hbp := blockStream_val_bounds n w u v false X p hp
  have hbq := blockStream_val_bounds n w u v false X q hq
  simp only [Bool.false_eq_true, ↓reduceIte] at hbp hbq
  have hbp' : w * ip.rev.val ≤ ((blockStream n w u v false X)[p]'hp).val ∧
      ((blockStream n w u v false X)[p]'hp).val < w * (ip.rev.val + 1) := hbp
  have hbq' : w * iq.rev.val ≤ ((blockStream n w u v false X)[q]'hq).val ∧
      ((blockStream n w u v false X)[q]'hq).val < w * (iq.rev.val + 1) := hbq
  have heq : ip.val = iq.val := by
    have hle : ip.val ≤ iq.val := by simp [ip, iq]; omega
    rcases hle.eq_or_lt with h | hlt'
    · exact h
    · exfalso
      have hrev_lt : iq.rev.val < ip.rev.val := by simp [Fin.val_rev]; omega
      have h1 : w * (iq.rev.val + 1) ≤ w * ip.rev.val := Nat.mul_le_mul_left w hrev_lt
      have h2 : ((blockStream n w u v false X)[p]'hp).val <
          ((blockStream n w u v false X)[q]'hq).val := Fin.lt_def.mp hlt
      omega
  have : p / 2 = q / 2 := heq
  exact ⟨this, by omega⟩

/-- In a descending `blockStream` with `u < v`, any increasing pair `(p, q)` (`p < q`) lies in the
same block `r` with `X r = true` (`p = 2 * r.rev, q = 2 * r.rev + 1`, values `(w*r + u, w*r + v)`).
-/
private theorem blockStream_desc_inc_pair {n w : ℕ} {u v : Fin w} (huv : u < v)
    {X : BitString n} {p q : ℕ} (hp : p < (blockStream n w u v false X).length)
    (hq : q < (blockStream n w u v false X).length) (hpq : p < q)
    (hlt : (blockStream n w u v false X)[p]'hp < (blockStream n w u v false X)[q]'hq) :
    ∃ r : Fin n, X r = true ∧ p = 2 * r.rev.val ∧ q = 2 * r.rev.val + 1 ∧
      (blockStream n w u v false X)[p]'hp = ⟨w * r.val + u.val, by nlinarith [r.isLt, u.isLt]⟩ ∧
      (blockStream n w u v false X)[q]'hq = ⟨w * r.val + v.val, by nlinarith [r.isLt, v.isLt]⟩ := by
  have hlen := blockStream_length n w u v false X
  obtain ⟨hdiv, hq_succ⟩ := blockStream_desc_inc_same_block hp hq hpq hlt
  have hp_n : p / 2 < n := by omega
  let ip : Fin n := ⟨p / 2, hp_n⟩
  have hp_eq : p = 2 * ip.val := by change p = 2 * (p / 2); omega
  have hq_eq : q = 2 * ip.val + 1 := by omega
  have hget_p : (blockStream n w u v false X)[p]'hp =
      if X ip.rev = true then ⟨w * ip.rev.val + u.val, by nlinarith [ip.rev.isLt, u.isLt]⟩
      else ⟨w * ip.rev.val + v.val, by nlinarith [ip.rev.isLt, v.isLt]⟩ := by
    have h0 := blockStream_getElem_even n w u v false X ip
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    have hidx : (blockStream n w u v false X)[p]'hp =
        (blockStream n w u v false X)[2 * ip.val]'(by omega) := by congr 1
    exact hidx.trans h0
  have hget_q : (blockStream n w u v false X)[q]'hq =
      if X ip.rev = true then ⟨w * ip.rev.val + v.val, by nlinarith [ip.rev.isLt, v.isLt]⟩
      else ⟨w * ip.rev.val + u.val, by nlinarith [ip.rev.isLt, u.isLt]⟩ := by
    have h0 := blockStream_getElem_odd n w u v false X ip
    simp only [Bool.false_eq_true, ↓reduceIte] at h0
    have hidx : (blockStream n w u v false X)[q]'hq =
        (blockStream n w u v false X)[2 * ip.val + 1]'(by omega) := by congr 1
    exact hidx.trans h0
  have hrX : X ip.rev = true := by
    rcases hX : X ip.rev with _ | _
    · exfalso
      rw [hget_p, hget_q] at hlt
      simp only [hX, Bool.false_eq_true, ↓reduceIte] at hlt
      have : w * ip.rev.val + v.val < w * ip.rev.val + u.val := Fin.lt_def.mp hlt
      have : u.val < v.val := huv
      omega
    · rfl
  have hp_eq' : p = 2 * ip.rev.rev.val := by rw [Fin.rev_rev]; exact hp_eq
  have hq_eq' : q = 2 * ip.rev.rev.val + 1 := by rw [Fin.rev_rev]; exact hq_eq
  simp only [hrX, ↓reduceIte] at hget_p hget_q
  exact ⟨ip.rev, hrX, hp_eq', hq_eq', hget_p, hget_q⟩

/-- Lemma `prop:OLPPM_lower_bound_4abc` (`main.tex:541`): for
$\pi \in \{4231, 4213, 4132, 4123\}$, $\pi\text{-}\mathrm{PPM}_{4n}$ is
$1$-$\mathrm{Intersects}_n$-hard for every $n$. -/
theorem isKHard_intersects_ppm_4abc {π : Equiv.Perm (Fin 4)}
    (hπ : π = pat4231 ∨ π = pat4213 ∨ π = pat4132 ∨ π = pat4123) (n : ℕ) :
    IsKHard 1 (ppmProblem π (4 * n)) (intersectsFun n) := by
  let ascB : Bool := decide (π = pat4231)
  let f : Fin 1 → BitString n → List (Fin (4 * n)) :=
    fun _ S ↦ blockStream n 4 (π 0) (π 1) true S
  let g : Fin 1 → BitString n → List (Fin (4 * n)) :=
    fun _ T ↦ blockStream n 4 (π 2) (π 3) ascB T
  have hpi1_lt : π 1 < π 0 := by rcases hπ with rfl | rfl | rfl | rfl <;> decide
  have hpi2_lt : π 2 < π 0 := by rcases hπ with rfl | rfl | rfl | rfl <;> decide
  have hne01 : π 0 ≠ π 1 := ne_of_gt hpi1_lt
  have hne23 : π 2 ≠ π 3 := fun h ↦ absurd (π.injective h) (by decide)
  refine isKHard_iff.mpr ⟨f, g, fun S T ↦ ?_⟩
  rw [interleaveStreams_one]
  set τ := f 0 S ++ g 0 T
  have hlen_f : (f 0 S).length = 2 * n := blockStream_length n 4 (π 0) (π 1) true S
  have hlen_g : (g 0 T).length = 2 * n := blockStream_length n 4 (π 2) (π 3) ascB T
  have hperm : IsPermStream (4 * n) τ := by
    rw [isPermStream_iff_nodup_length]
    refine ⟨List.nodup_append.mpr ⟨blockStream_nodup hne01 true S,
      blockStream_nodup hne23 ascB T, fun x hx y hy hxy ↦ ?_⟩,
      by simp [τ, hlen_f, hlen_g]; omega⟩
    subst hxy
    have h1 := (blockStream_mem_iff true S x).mp hx
    have h2 := (blockStream_mem_iff ascB T x).mp hy
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      have := h1.symm.trans h2
    · exact absurd (π.injective (Fin.ext this)) (by decide)
    · exact absurd (π.injective (Fin.ext this)) (by decide)
    · exact absurd (π.injective (Fin.ext this)) (by decide)
    · exact absurd (π.injective (Fin.ext this)) (by decide)
  refine ⟨mem_ppmProblem_domain.mpr hperm, ?_⟩
  rw [mem_ppmProblem_yes]
  simp only [hperm, true_and, intersectsFun_eq_true_iff]
  constructor
  · intro hpat
    rw [containsPattern_iff] at hpat
    rcases hpat with ⟨e, he⟩
    have he01 : (e 0).val < (e 1).val := e.strictMono (by decide)
    have he12 : (e 1).val < (e 2).val := e.strictMono (by decide)
    have he23 : (e 2).val < (e 3).val := e.strictMono (by decide)
    have hlen_τ : τ.length = 4 * n := hperm.length_eq
    have he2_ge : 2 * n ≤ (e 2).val := by
      by_contra hlt
      push Not at hlt
      have he0_lt : (e 0).val < (f 0 S).length := by omega
      have he2_lt : (e 2).val < (f 0 S).length := by omega
      have hv02 : (f 0 S)[(e 2).val]'he2_lt < (f 0 S)[(e 0).val]'he0_lt := by
        have h1 := (he 2 0).mp hpi2_lt
        simpa [Fin.getElem_fin, τ, List.getElem_append_left he0_lt,
          List.getElem_append_left he2_lt] using h1
      obtain ⟨_, _, hp, hq, _, _⟩ := blockStream_asc_desc_pair hpi1_lt he0_lt he2_lt
        (lt_trans he01 he12) hv02
      omega
    have he1_lt : (e 1).val < 2 * n := by
      by_contra hge
      push Not at hge
      have he1_ge' : (f 0 S).length ≤ (e 1).val := by omega
      have he3_ge' : (f 0 S).length ≤ (e 3).val := by omega
      have he1_g : (e 1).val - 2 * n < (g 0 T).length := by have := (e 1).isLt; omega
      have he3_g : (e 3).val - 2 * n < (g 0 T).length := by have := (e 3).isLt; omega
      rcases hπ with rfl | rfl | rfl | rfl
      · have hpi31 : pat4231 3 < pat4231 1 := by decide
        have hv13 : (g 0 T)[(e 3).val - 2 * n]'he3_g < (g 0 T)[(e 1).val - 2 * n]'he1_g := by
          have h1 := (he 3 1).mp hpi31
          simp only [Fin.getElem_fin, τ] at h1
          rw [List.getElem_append_right he3_ge', List.getElem_append_right he1_ge'] at h1
          simpa [hlen_f] using h1
        have h32 : pat4231 3 < pat4231 2 := by decide
        obtain ⟨_, _, hp, hq, _, _⟩ := blockStream_asc_desc_pair (u := pat4231 2) (v := pat4231 3)
          h32 (by simpa [ascB, g] using he1_g) (by simpa [ascB, g] using he3_g) (by omega)
          (by simpa [ascB, g] using hv13)
        omega
      · have hpi13 : pat4213 1 < pat4213 3 := by decide
        have hv13 : (g 0 T)[(e 1).val - 2 * n]'he1_g < (g 0 T)[(e 3).val - 2 * n]'he3_g := by
          have h1 := (he 1 3).mp hpi13
          simp only [Fin.getElem_fin, τ] at h1
          rw [List.getElem_append_right he1_ge', List.getElem_append_right he3_ge'] at h1
          simpa [hlen_f] using h1
        have hasc : ascB = false := by decide
        obtain ⟨_, hq⟩ := blockStream_desc_inc_same_block
          (by simpa [hasc, g] using he1_g) (by simpa [hasc, g] using he3_g) (by omega)
          (by simpa [hasc, g] using hv13)
        omega
      · have hpi13 : pat4132 1 < pat4132 3 := by decide
        have hv13 : (g 0 T)[(e 1).val - 2 * n]'he1_g < (g 0 T)[(e 3).val - 2 * n]'he3_g := by
          have h1 := (he 1 3).mp hpi13
          simp only [Fin.getElem_fin, τ] at h1
          rw [List.getElem_append_right he1_ge', List.getElem_append_right he3_ge'] at h1
          simpa [hlen_f] using h1
        have hasc : ascB = false := by decide
        obtain ⟨_, hq⟩ := blockStream_desc_inc_same_block
          (by simpa [hasc, g] using he1_g) (by simpa [hasc, g] using he3_g) (by omega)
          (by simpa [hasc, g] using hv13)
        omega
      · have hpi13 : pat4123 1 < pat4123 3 := by decide
        have hv13 : (g 0 T)[(e 1).val - 2 * n]'he1_g < (g 0 T)[(e 3).val - 2 * n]'he3_g := by
          have h1 := (he 1 3).mp hpi13
          simp only [Fin.getElem_fin, τ] at h1
          rw [List.getElem_append_right he1_ge', List.getElem_append_right he3_ge'] at h1
          simpa [hlen_f] using h1
        have hasc : ascB = false := by decide
        obtain ⟨_, hq⟩ := blockStream_desc_inc_same_block
          (by simpa [hasc, g] using he1_g) (by simpa [hasc, g] using he3_g) (by omega)
          (by simpa [hasc, g] using hv13)
        omega
    have he0_lt : (e 0).val < (f 0 S).length := by omega
    have he1_lt' : (e 1).val < (f 0 S).length := by omega
    have he2_ge' : (f 0 S).length ≤ (e 2).val := by omega
    have he3_ge' : (f 0 S).length ≤ (e 3).val := by omega
    have hv01 : (f 0 S)[(e 1).val]'he1_lt' < (f 0 S)[(e 0).val]'he0_lt := by
      have h1 := (he 1 0).mp hpi1_lt
      simpa [Fin.getElem_fin, τ, List.getElem_append_left he0_lt,
        List.getElem_append_left he1_lt'] using h1
    obtain ⟨i, hiS, -, -, hv0, hv1⟩ := blockStream_asc_desc_pair hpi1_lt he0_lt he1_lt' he01 hv01
    have hv0' : ((f 0 S)[(e 0).val]'he0_lt).val = 4 * i.val + (π 0).val := congrArg Fin.val hv0
    have hv1' : ((f 0 S)[(e 1).val]'he1_lt').val = 4 * i.val + (π 1).val := congrArg Fin.val hv1
    have he2_g : (e 2).val - 2 * n < (g 0 T).length := by have := (e 2).isLt; omega
    have he3_g : (e 3).val - 2 * n < (g 0 T).length := by have := (e 3).isLt; omega
    rcases hπ with rfl | rfl | rfl | rfl
    · have hpv : (pat4231 0).val = 3 ∧ (pat4231 1).val = 1 ∧
          (pat4231 2).val = 2 ∧ (pat4231 3).val = 0 := by decide
      have hv12 := (he 1 2).mp (by decide : pat4231 1 < pat4231 2)
      have hv20 := (he 2 0).mp (by decide : pat4231 2 < pat4231 0)
      have hv32 := (he 3 2).mp (by decide : pat4231 3 < pat4231 2)
      simp only [Fin.getElem_fin, τ] at hv12 hv20 hv32
      rw [List.getElem_append_left he1_lt', List.getElem_append_right he2_ge'] at hv12
      rw [List.getElem_append_right he2_ge', List.getElem_append_left he0_lt] at hv20
      rw [List.getElem_append_right he3_ge', List.getElem_append_right he2_ge'] at hv32
      simp only [hlen_f] at hv12 hv20 hv32
      have h32 : pat4231 3 < pat4231 2 := by decide
      obtain ⟨j, hjT, -, -, hj2, -⟩ := blockStream_asc_desc_pair (u := pat4231 2) (v := pat4231 3)
        h32 (by simpa [ascB, g] using he2_g) (by simpa [ascB, g] using he3_g) (by omega)
        (by simpa [ascB, g] using hv32)
      have hval2 : ((g 0 T)[(e 2).val - 2 * n]'he2_g).val = 4 * j.val + 2 := by
        have h2 : ((blockStream n 4 (pat4231 2) (pat4231 3) true T)[(e 2).val - 2 * n]'_).val =
            4 * j.val + (pat4231 2).val := congrArg Fin.val hj2
        change ((blockStream n 4 (pat4231 2) (pat4231 3) true T)[(e 2).val - 2 * n]'_).val = _
        omega
      have h1 : 4 * i.val + 1 < 4 * j.val + 2 := by
        have := Fin.lt_def.mp hv12; omega
      have h2 : 4 * j.val + 2 < 4 * i.val + 3 := by
        have := Fin.lt_def.mp hv20; omega
      have hij : i = j := Fin.ext (by omega)
      exact ⟨i, hiS, hij ▸ hjT⟩
    · have hpv : (pat4213 0).val = 3 ∧ (pat4213 1).val = 1 ∧
          (pat4213 2).val = 0 ∧ (pat4213 3).val = 2 := by decide
      have hv13 := (he 1 3).mp (by decide : pat4213 1 < pat4213 3)
      have hv30 := (he 3 0).mp (by decide : pat4213 3 < pat4213 0)
      have hv23 := (he 2 3).mp (by decide : pat4213 2 < pat4213 3)
      simp only [Fin.getElem_fin, τ] at hv13 hv30 hv23
      rw [List.getElem_append_left he1_lt', List.getElem_append_right he3_ge'] at hv13
      rw [List.getElem_append_right he3_ge', List.getElem_append_left he0_lt] at hv30
      rw [List.getElem_append_right he2_ge', List.getElem_append_right he3_ge'] at hv23
      simp only [hlen_f] at hv13 hv30 hv23
      have hasc : ascB = false := by decide
      have h23 : pat4213 2 < pat4213 3 := by decide
      obtain ⟨j, hjT, -, -, -, hj3⟩ := blockStream_desc_inc_pair (u := pat4213 2) (v := pat4213 3)
        h23 (by simpa [hasc, g] using he2_g) (by simpa [hasc, g] using he3_g) (by omega)
        (by simpa [hasc, g] using hv23)
      have hval3 : ((g 0 T)[(e 3).val - 2 * n]'he3_g).val = 4 * j.val + 2 := by
        have h3 := congrArg Fin.val hj3
        have hg_eq : g 0 T = blockStream n 4 (pat4213 2) (pat4213 3) false T := by simp [g, hasc]
        have h3' : ((g 0 T)[(e 3).val - 2 * n]'he3_g).val = 4 * j.val + (pat4213 3).val := by
          simpa [hg_eq] using h3
        omega
      have h1 : 4 * i.val + 1 < 4 * j.val + 2 := by
        have := Fin.lt_def.mp hv13; omega
      have h2 : 4 * j.val + 2 < 4 * i.val + 3 := by
        have := Fin.lt_def.mp hv30; omega
      have hij : i = j := Fin.ext (by omega)
      exact ⟨i, hiS, hij ▸ hjT⟩
    · have hpv : (pat4132 0).val = 3 ∧ (pat4132 1).val = 0 ∧
          (pat4132 2).val = 2 ∧ (pat4132 3).val = 1 := by decide
      have hv13 := (he 1 3).mp (by decide : pat4132 1 < pat4132 3)
      have hv32 := (he 3 2).mp (by decide : pat4132 3 < pat4132 2)
      have hv20 := (he 2 0).mp (by decide : pat4132 2 < pat4132 0)
      simp only [Fin.getElem_fin, τ] at hv13 hv32 hv20
      rw [List.getElem_append_left he1_lt', List.getElem_append_right he3_ge'] at hv13
      rw [List.getElem_append_right he3_ge', List.getElem_append_right he2_ge'] at hv32
      rw [List.getElem_append_right he2_ge', List.getElem_append_left he0_lt] at hv20
      simp only [hlen_f] at hv13 hv32 hv20
      have hv2_eq : ((g 0 T)[(e 2).val - 2 * n]'he2_g).val = 4 * i.val + 2 := by
        have h1 := Fin.lt_def.mp hv13
        have h2 := Fin.lt_def.mp hv32
        have h3 := Fin.lt_def.mp hv20
        omega
      have hv3_eq : ((g 0 T)[(e 3).val - 2 * n]'he3_g).val = 4 * i.val + 1 := by
        have h1 := Fin.lt_def.mp hv13
        have h2 := Fin.lt_def.mp hv32
        omega
      have hasc : ascB = false := by decide
      have hiT : T i = true := by
        by_contra hnot
        have hge0 := blockStream_getElem_even n 4 (pat4132 2) (pat4132 3) false T i.rev
        have hge1 := blockStream_getElem_odd n 4 (pat4132 2) (pat4132 3) false T i.rev
        simp only [Bool.false_eq_true, ↓reduceIte, Fin.rev_rev, hnot] at hge0 hge1
        have hnd := blockStream_nodup hne23 false T
        have hidx2 : (e 2).val - 2 * n = 2 * i.rev.val + 1 := by
          have heq' : (g 0 T)[(e 2).val - 2 * n]'he2_g =
              (blockStream n 4 (pat4132 2) (pat4132 3) false T)[2 * i.rev.val + 1]'(by
                rw [blockStream_length]; omega) := by
            rw [hge1]; exact Fin.ext (by change _ = 4 * i.val + (pat4132 2).val; omega)
          have hfin := (List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := ⟨(e 2).val - 2 * n, by simpa [hasc, g] using he2_g⟩)
            (a₂ := ⟨2 * i.rev.val + 1, by rw [blockStream_length]; omega⟩)
            (by simpa [hasc, g] using heq')
          exact congrArg Fin.val hfin
        have hidx3 : (e 3).val - 2 * n = 2 * i.rev.val := by
          have heq' : (g 0 T)[(e 3).val - 2 * n]'he3_g =
              (blockStream n 4 (pat4132 2) (pat4132 3) false T)[2 * i.rev.val]'(by
                rw [blockStream_length]; omega) := by
            rw [hge0]; exact Fin.ext (by change _ = 4 * i.val + (pat4132 3).val; omega)
          have hfin := (List.nodup_iff_injective_getElem.mp hnd)
            (a₁ := ⟨(e 3).val - 2 * n, by simpa [hasc, g] using he3_g⟩)
            (a₂ := ⟨2 * i.rev.val, by rw [blockStream_length]; omega⟩)
            (by simpa [hasc, g] using heq')
          exact congrArg Fin.val hfin
        omega
      exact ⟨i, hiS, hiT⟩
    · have hpv : (pat4123 0).val = 3 ∧ (pat4123 1).val = 0 ∧
          (pat4123 2).val = 1 ∧ (pat4123 3).val = 2 := by decide
      have hv12 := (he 1 2).mp (by decide : pat4123 1 < pat4123 2)
      have hv23 := (he 2 3).mp (by decide : pat4123 2 < pat4123 3)
      have hv30 := (he 3 0).mp (by decide : pat4123 3 < pat4123 0)
      simp only [Fin.getElem_fin, τ] at hv12 hv23 hv30
      rw [List.getElem_append_left he1_lt', List.getElem_append_right he2_ge'] at hv12
      rw [List.getElem_append_right he2_ge', List.getElem_append_right he3_ge'] at hv23
      rw [List.getElem_append_right he3_ge', List.getElem_append_left he0_lt] at hv30
      simp only [hlen_f] at hv12 hv23 hv30
      have hasc : ascB = false := by decide
      have h23 : pat4123 2 < pat4123 3 := by decide
      obtain ⟨j, hjT, -, -, hj2, -⟩ := blockStream_desc_inc_pair (u := pat4123 2) (v := pat4123 3)
        h23 (by simpa [hasc, g] using he2_g) (by simpa [hasc, g] using he3_g) (by omega)
        (by simpa [hasc, g] using hv23)
      have hval2 : ((g 0 T)[(e 2).val - 2 * n]'he2_g).val = 4 * j.val + 1 := by
        have h2 := congrArg Fin.val hj2
        have hg_eq : g 0 T = blockStream n 4 (pat4123 2) (pat4123 3) false T := by simp [g, hasc]
        have h2' : ((g 0 T)[(e 2).val - 2 * n]'he2_g).val = 4 * j.val + (pat4123 2).val := by
          simpa [hg_eq] using h2
        omega
      have h1 : 4 * i.val < 4 * j.val + 1 := by
        have := Fin.lt_def.mp hv12; omega
      have h2 : 4 * j.val + 1 < 4 * i.val + 3 := by
        have := Fin.lt_def.mp (lt_trans hv23 hv30); omega
      have hij : i = j := Fin.ext (by omega)
      exact ⟨i, hiS, hij ▸ hjT⟩
  · rintro ⟨i, hiS, hiT⟩
    have hlen_τ : τ.length = 4 * n := hperm.length_eq
    let bIdx : Fin n := if ascB then i else i.rev
    let gFun : Fin 4 → Fin τ.length := fun t ↦
      match t with
      | ⟨0, _⟩ => ⟨2 * i.val, by omega⟩
      | ⟨1, _⟩ => ⟨2 * i.val + 1, by omega⟩
      | ⟨2, _⟩ => ⟨2 * n + 2 * bIdx.val, by omega⟩
      | ⟨3, _⟩ => ⟨2 * n + 2 * bIdx.val + 1, by omega⟩
    have hg_strict : StrictMono gFun := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide)) <;>
        simp only [gFun, Fin.lt_def] <;> omega
    let e : Fin 4 ↪o Fin τ.length := OrderEmbedding.ofStrictMono gFun hg_strict
    have he_eq : ∀ t, e t = gFun t := fun _ ↦ rfl
    have hget : ∀ t : Fin 4,
        τ[e t] = ⟨4 * i.val + (π t).val, by nlinarith [i.isLt, (π t).isLt]⟩ := by
      intro t
      have hbi : (if ascB then bIdx else bIdx.rev) = i := by
        dsimp only [bIdx]; cases ascB <;> simp
      fin_cases t
      · have hlt : 2 * i.val < (f 0 S).length := by omega
        simp only [Fin.getElem_fin, he_eq, gFun, τ]
        rw [List.getElem_append_left hlt]
        simpa [f, hiS] using blockStream_getElem_even n 4 (π 0) (π 1) true S i
      · have hlt : 2 * i.val + 1 < (f 0 S).length := by omega
        simp only [Fin.getElem_fin, he_eq, gFun, τ]
        rw [List.getElem_append_left hlt]
        simpa [f, hiS] using blockStream_getElem_odd n 4 (π 0) (π 1) true S i
      · have hge : (f 0 S).length ≤ 2 * n + 2 * bIdx.val := by omega
        simp only [Fin.getElem_fin, he_eq, gFun, τ]
        rw [List.getElem_append_right hge]
        simp only [hlen_f, Nat.add_sub_cancel_left]
        simpa [g, hbi, hiT] using blockStream_getElem_even n 4 (π 2) (π 3) ascB T bIdx
      · have hge : (f 0 S).length ≤ 2 * n + 2 * bIdx.val + 1 := by omega
        simp only [Fin.getElem_fin, he_eq, gFun, τ]
        rw [List.getElem_append_right hge]
        simp only [hlen_f, show 2 * n + 2 * bIdx.val + 1 - 2 * n = 2 * bIdx.val + 1 by omega]
        simpa [g, hbi, hiT] using blockStream_getElem_odd n 4 (π 2) (π 3) ascB T bIdx
    rw [containsPattern_iff]
    refine ⟨e, fun a b ↦ ?_⟩
    rw [hget a, hget b]
    simp only [Fin.lt_def]
    omega

/-- Explicit 4-index characterization of `ContainsPattern pat4312`. -/
private theorem containsPattern_pat4312_iff {α : Type*} [LinearOrder α] (τ : List α) :
    ContainsPattern pat4312 τ ↔
      ∃ i₀ i₁ i₂ i₃ : Fin τ.length,
        i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ τ[i₂] < τ[i₃] ∧ τ[i₃] < τ[i₁] ∧ τ[i₁] < τ[i₀] := by
  rw [containsPattern_iff]
  constructor
  · rintro ⟨e, he⟩
    exact ⟨e 0, e 1, e 2, e 3, e.strictMono (by decide), e.strictMono (by decide),
      e.strictMono (by decide), (he 2 3).mp (by decide), (he 3 1).mp (by decide),
      (he 1 0).mp (by decide)⟩
  · rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hv23, hv31, hv10⟩
    let gFun : Fin 4 → Fin τ.length := ![i₀, i₁, i₂, i₃]
    have hg : StrictMono gFun := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide)) <;>
        dsimp only [gFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val]
      · exact h01
      · exact h01.trans h12
      · exact (h01.trans h12).trans h23
      · exact h12
      · exact h12.trans h23
      · exact h23
    let e : Fin 4 ↪o Fin τ.length := OrderEmbedding.ofStrictMono gFun hg
    have heq : ∀ t, e t = gFun t := fun _ ↦ rfl
    refine ⟨e, fun a b ↦ ?_⟩
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.getElem_fin, heq, gFun] <;>
      first
      | exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_irrefl _)⟩
      | exact ⟨fun _ ↦ hv23, fun _ ↦ by decide⟩
      | exact ⟨fun _ ↦ hv31, fun _ ↦ by decide⟩
      | exact ⟨fun _ ↦ hv10, fun _ ↦ by decide⟩
      | exact ⟨fun _ ↦ hv23.trans hv31, fun _ ↦ by decide⟩
      | exact ⟨fun _ ↦ hv31.trans hv10, fun _ ↦ by decide⟩
      | exact ⟨fun _ ↦ (hv23.trans hv31).trans hv10, fun _ ↦ by decide⟩
      | exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_asymm hv23)⟩
      | exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_asymm hv31)⟩
      | exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_asymm hv10)⟩
      | exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_asymm (hv23.trans hv31))⟩
      | exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (lt_asymm (hv31.trans hv10))⟩
      | exact ⟨fun h ↦ absurd h (by decide),
          fun h ↦ absurd h (lt_asymm ((hv23.trans hv31).trans hv10))⟩

/-- Lemma `prop:OLPPM_lower_bound_4213` (`main.tex:709`): `4312-PPM_{3n+1}` is
`2-(intersectsFun n)`-hard for every `n`. -/
theorem isKHard_intersects_ppm_pat4312 (n : ℕ) :
    IsKHard 2 (ppmProblem pat4312 (3 * n + 1)) (intersectsFun n) := by
  let f₁ : BitString n → List (Fin (3 * n + 1)) := fun S ↦
    ((List.finRange n).filter (fun i ↦ !(S i))).map (fun i ↦ ⟨3 * i.val + 1, by omega⟩) ++
      [Fin.last (3 * n)]
  let g₁ : BitString n → List (Fin (3 * n + 1)) := fun T ↦
    (blockStream n 3 ⟨2, by decide⟩ ⟨0, by decide⟩ true T).map Fin.castSucc
  let f₂ : BitString n → List (Fin (3 * n + 1)) := fun S ↦
    (((List.finRange n).filter S).reverse).map (fun i ↦ ⟨3 * i.val + 1, by omega⟩)
  let f : Fin 2 → BitString n → List (Fin (3 * n + 1)) :=
    fun r S ↦ if r = 0 then f₁ S else f₂ S
  let g : Fin 2 → BitString n → List (Fin (3 * n + 1)) :=
    fun r T ↦ if r = 0 then g₁ T else []
  refine isKHard_iff.mpr ⟨f, g, fun S T ↦ ?_⟩
  have hinter : interleaveStreams f g S T = f₁ S ++ g₁ T ++ f₂ S := by
    rw [interleaveStreams_two]
    simp [f, g]
  rw [hinter]
  set τ := f₁ S ++ g₁ T ++ f₂ S
  have hf1_inc : ∀ p q : ℕ, (hp : p < (f₁ S).length) → (hq : q < (f₁ S).length) → p < q →
      (f₁ S)[p]'hp < (f₁ S)[q]'hq := by
    intro p q hp hq hpq
    let L := (List.finRange n).filter (fun i ↦ !(S i))
    have hpw : L.Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
    have hlen : (f₁ S).length = L.length + 1 := by simp [f₁, L]
    by_cases hq' : q < L.length
    · have hp' : p < L.length := lt_trans hpq hq'
      have hp_m : p <
          (L.map (fun i : Fin n ↦ (⟨3 * i.val + 1, by omega⟩ : Fin (3 * n + 1)))).length := by
        simpa using hp'
      have hq_m : q <
          (L.map (fun i : Fin n ↦ (⟨3 * i.val + 1, by omega⟩ : Fin (3 * n + 1)))).length := by
        simpa using hq'
      simp only [f₁]
      rw [List.getElem_append_left hp_m, List.getElem_append_left hq_m]
      simp only [List.getElem_map]
      have hlt := List.pairwise_iff_getElem.mp hpw p q hp' hq' hpq
      change 3 * (L[p]'hp').val + 1 < 3 * (L[q]'hq').val + 1
      have : (L[p]'hp').val < (L[q]'hq').val := hlt
      omega
    · have hq_eq : q = L.length := by omega
      have hp' : p < L.length := by omega
      have hp_m : p <
          (L.map (fun i : Fin n ↦ (⟨3 * i.val + 1, by omega⟩ : Fin (3 * n + 1)))).length := by
        simpa using hp'
      have hq_m :
          (L.map (fun i : Fin n ↦ (⟨3 * i.val + 1, by omega⟩ : Fin (3 * n + 1)))).length ≤ q := by
        simp [hq_eq]
      simp only [f₁]
      rw [List.getElem_append_left hp_m, List.getElem_append_right hq_m]
      simp only [List.getElem_map, List.length_map, hq_eq, Nat.sub_self, List.getElem_cons_zero]
      change 3 * (L[p]'hp').val + 1 < 3 * n
      have := (L[p]'hp').isLt
      omega
  have hf2_dec : ∀ p q : ℕ, (hp : p < (f₂ S).length) → (hq : q < (f₂ S).length) → p < q →
      (f₂ S)[q]'hq < (f₂ S)[p]'hp := by
    intro p q hp hq hpq
    let L := (List.finRange n).filter S
    have hpw : L.Pairwise (· < ·) := (List.pairwise_lt_finRange n).filter _
    have hlen : L.length = (f₂ S).length := by simp [f₂, L]
    simp only [f₂, List.getElem_map, List.getElem_reverse]
    have h1 : L.length - 1 - q < L.length := by omega
    have h2 : L.length - 1 - p < L.length := by omega
    have h12 : L.length - 1 - q < L.length - 1 - p := by omega
    have hlt := List.pairwise_iff_getElem.mp hpw (L.length - 1 - q) (L.length - 1 - p) h1 h2 h12
    change 3 * (L[L.length - 1 - q]'h1).val + 1 < 3 * (L[L.length - 1 - p]'h2).val + 1
    have : (L[L.length - 1 - q]'h1).val < (L[L.length - 1 - p]'h2).val := hlt
    omega
  have hg1_len : (g₁ T).length = 2 * n := by simp [g₁, blockStream_length]
  have hperm : IsPermStream (3 * n + 1) τ := by
    rw [isPermStream_iff_nodup_length]
    have hnd_f1 : (f₁ S).Nodup := by
      refine List.nodup_append.mpr ⟨List.Nodup.map
        (f := fun i : Fin n ↦ (⟨3 * i.val + 1, by omega⟩ : Fin (3 * n + 1)))
        (fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        ((List.nodup_finRange n).filter _),
        List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
      rcases List.mem_map.mp hx with ⟨a, -, rfl⟩
      rcases List.mem_singleton.mp hy with rfl
      have := congrArg Fin.val hxy; simp at this; omega
    have hnd_g1 : (g₁ T).Nodup :=
      (blockStream_nodup (by decide : (⟨2, by decide⟩ : Fin 3) ≠ ⟨0, by decide⟩) true T).map
        (Fin.castSucc_injective (3 * n))
    have hnd_f2 : (f₂ S).Nodup :=
      List.Nodup.map (f := fun i : Fin n ↦ (⟨3 * i.val + 1, by omega⟩ : Fin (3 * n + 1)))
        (fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
        (List.nodup_reverse.mpr ((List.nodup_finRange n).filter S))
    have hmem_f1 : ∀ x ∈ f₁ S, x = Fin.last (3 * n) ∨
        ∃ i : Fin n, S i = false ∧ x = ⟨3 * i.val + 1, by omega⟩ := by
      intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨i, hi, rfl⟩
        exact Or.inr ⟨i, by simpa using hi, rfl⟩
      · exact Or.inl (List.mem_singleton.mp h2)
    have hmem_g1 : ∀ x ∈ g₁ T, x.val < 3 * n ∧ (x.val % 3 = 2 ∨ x.val % 3 = 0) := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
      exact ⟨u.isLt, (blockStream_mem_iff true T u).mp hu⟩
    have hmem_f2 : ∀ x ∈ f₂ S, ∃ i : Fin n, S i = true ∧ x = ⟨3 * i.val + 1, by omega⟩ := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
      exact ⟨i, by simpa using hi, rfl⟩
    have hlen_f1_f2 : (f₁ S).length + (f₂ S).length = n + 1 := by
      have hpart : ((List.finRange n).filter (fun i ↦ !(S i))).length +
          ((List.finRange n).filter S).length = n := by
        have h1 : ∀ l : List (Fin n),
            (l.filter (fun i ↦ !(S i))).length + (l.filter S).length = l.length := by
          intro l
          induction l with
          | nil => simp
          | cons a l ih =>
            cases ha : S a <;> simp [ha] <;> omega
        simpa using h1 (List.finRange n)
      simp only [f₁, f₂, List.length_append, List.length_map, List.length_singleton,
        List.length_reverse]
      omega
    refine ⟨?_, by simp [τ, hg1_len]; omega⟩
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨hnd_f1, hnd_g1, fun x hx y hy hxy ↦ ?_⟩, hnd_f2, fun x hx y hy hxy ↦ ?_⟩
    · subst hxy
      obtain ⟨hlt, hmod⟩ := hmem_g1 x hy
      rcases hmem_f1 x hx with rfl | ⟨i, -, rfl⟩
      · simp at hlt
      · change (3 * i.val + 1) % 3 = 2 ∨ (3 * i.val + 1) % 3 = 0 at hmod; omega
    · subst hxy
      obtain ⟨j, hjS, rfl⟩ := hmem_f2 x hy
      rcases List.mem_append.mp hx with hf1 | hg1
      · rcases hmem_f1 _ hf1 with hlast | ⟨i, hiS, heq⟩
        · have := congrArg Fin.val hlast; simp at this; omega
        · have hij : i = j := Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
          rw [hij, hjS] at hiS
          exact Bool.false_ne_true hiS.symm
      · obtain ⟨-, hmod⟩ := hmem_g1 _ hg1
        change (3 * j.val + 1) % 3 = 2 ∨ (3 * j.val + 1) % 3 = 0 at hmod; omega
  refine ⟨mem_ppmProblem_domain.mpr hperm, ?_⟩
  rw [mem_ppmProblem_yes]
  simp only [hperm, true_and, intersectsFun_eq_true_iff, containsPattern_pat4312_iff]
  constructor
  · rintro ⟨i₀, i₁, i₂, i₃, h01, h12, h23, hv23, hv31, hv10⟩
    set k₁ := (f₁ S).length
    set k₂ := (g₁ T).length
    have hlen12 : (f₁ S ++ g₁ T).length = k₁ + k₂ := List.length_append
    have hi1_ge : k₁ ≤ i₁.val := by
      by_contra hlt
      push Not at hlt
      have hi0_lt : i₀.val < k₁ := lt_trans h01 hlt
      have hi0_12 : i₀.val < (f₁ S ++ g₁ T).length := by omega
      have hi1_12 : i₁.val < (f₁ S ++ g₁ T).length := by omega
      have hinc := hf1_inc i₀.val i₁.val hi0_lt hlt h01
      simp only [Fin.getElem_fin, τ] at hv10
      rw [List.getElem_append_left hi1_12, List.getElem_append_left hi0_12,
        List.getElem_append_left hlt, List.getElem_append_left hi0_lt] at hv10
      exact lt_asymm hinc hv10
    have hi2_lt : i₂.val < k₁ + k₂ := by
      by_contra hge
      push Not at hge
      have hi2_ge12 : (f₁ S ++ g₁ T).length ≤ i₂.val := by omega
      have hi3_ge12 : (f₁ S ++ g₁ T).length ≤ i₃.val := by
        have : i₂.val < i₃.val := h23; omega
      have h2f : i₂.val - (k₁ + k₂) < (f₂ S).length := by have := i₂.isLt; simp [τ] at this; omega
      have h3f : i₃.val - (k₁ + k₂) < (f₂ S).length := by have := i₃.isLt; simp [τ] at this; omega
      have hdec := hf2_dec _ _ h2f h3f (by have : i₂.val < i₃.val := h23; omega)
      simp only [Fin.getElem_fin, τ] at hv23
      rw [List.getElem_append_right hi2_ge12, List.getElem_append_right hi3_ge12] at hv23
      simp only [hlen12] at hv23
      exact lt_asymm hv23 hdec
    have hi1_12 : i₁.val < (f₁ S ++ g₁ T).length := by
      have : i₁.val < i₂.val := h12; omega
    have hi2_12 : i₂.val < (f₁ S ++ g₁ T).length := by omega
    have hi2_ge : k₁ ≤ i₂.val := le_trans hi1_ge (le_of_lt h12)
    have hi1_g : i₁.val - k₁ < (blockStream n 3 ⟨2, by decide⟩ ⟨0, by decide⟩ true T).length := by
      rw [blockStream_length]; omega
    have hi2_g : i₂.val - k₁ < (blockStream n 3 ⟨2, by decide⟩ ⟨0, by decide⟩ true T).length := by
      rw [blockStream_length]; omega
    have hv21 : (blockStream n 3 ⟨2, by decide⟩ ⟨0, by decide⟩ true T)[i₂.val - k₁]'hi2_g <
        (blockStream n 3 ⟨2, by decide⟩ ⟨0, by decide⟩ true T)[i₁.val - k₁]'hi1_g := by
      have hlt := lt_trans hv23 hv31
      simp only [Fin.getElem_fin, τ] at hlt
      rw [List.getElem_append_left hi2_12, List.getElem_append_left hi1_12,
        List.getElem_append_right hi2_ge, List.getElem_append_right hi1_ge] at hlt
      simpa [g₁, List.getElem_map, Fin.castSucc_lt_castSucc_iff] using hlt
    obtain ⟨j, hjT, -, -, hv1_eq, hv2_eq⟩ :=
      blockStream_asc_desc_pair (by decide : (⟨0, by decide⟩ : Fin 3) < ⟨2, by decide⟩)
        hi1_g hi2_g (by have : i₁.val < i₂.val := h12; omega) hv21
    have hv3_eq : τ[i₃.val] = ⟨3 * j.val + 1, by omega⟩ := by
      have h1 : (τ[i₂.val]).val = 3 * j.val := by
        simp only [τ]
        rw [List.getElem_append_left hi2_12, List.getElem_append_right hi2_ge]
        simp only [g₁, List.getElem_map, Fin.val_castSucc]
        exact congrArg Fin.val hv2_eq
      have h2 : (τ[i₁.val]).val = 3 * j.val + 2 := by
        simp only [τ]
        rw [List.getElem_append_left hi1_12, List.getElem_append_right hi1_ge]
        simp only [g₁, List.getElem_map, Fin.val_castSucc]
        exact congrArg Fin.val hv1_eq
      have hlt1 : (τ[i₂.val]).val < (τ[i₃.val]).val := Fin.lt_def.mp hv23
      have hlt2 : (τ[i₃.val]).val < (τ[i₁.val]).val := Fin.lt_def.mp hv31
      exact Fin.ext (by change (τ[i₃.val]).val = 3 * j.val + 1; omega)
    have hi3_ge : k₁ + k₂ ≤ i₃.val := by
      by_contra hlt
      push Not at hlt
      have hi3_12 : i₃.val < (f₁ S ++ g₁ T).length := by omega
      have hi3_g : k₁ ≤ i₃.val := le_trans hi1_ge (le_of_lt (lt_trans h12 h23))
      have hmem : τ[i₃.val] ∈ g₁ T := by
        simp only [τ]
        rw [List.getElem_append_left hi3_12, List.getElem_append_right hi3_g]
        exact List.getElem_mem _
      rcases List.mem_map.mp hmem with ⟨u, hu, hu_eq⟩
      have hmod := (blockStream_mem_iff true T u).mp hu
      change u.val % 3 = 2 ∨ u.val % 3 = 0 at hmod
      have huval : u.val = 3 * j.val + 1 := by
        have := congrArg Fin.val (hu_eq.trans hv3_eq); simpa using this
      omega
    have hi3_ge12 : (f₁ S ++ g₁ T).length ≤ i₃.val := by omega
    have hmem_f2 : (⟨3 * j.val + 1, by omega⟩ : Fin (3 * n + 1)) ∈ f₂ S := by
      rw [← hv3_eq]
      simp only [τ]
      rw [List.getElem_append_right hi3_ge12]
      exact List.getElem_mem _
    rcases List.mem_map.mp hmem_f2 with ⟨a, ha, ha_eq⟩
    have haj : a = j := Fin.ext (by have := congrArg Fin.val ha_eq; simp at this; omega)
    exact ⟨j, by simpa [haj] using ha, hjT⟩
  · rintro ⟨j, hjS, hjT⟩
    set k₁ := (f₁ S).length
    set k₂ := (g₁ T).length
    have hlen12 : (f₁ S ++ g₁ T).length = k₁ + k₂ := List.length_append
    have hlast_pos : 0 < k₁ := by simp [k₁, f₁]
    have hlast_val : (f₁ S)[k₁ - 1]'(by omega) = Fin.last (3 * n) := by
      simp [k₁, f₁]
    have hj_f2 : (⟨3 * j.val + 1, by omega⟩ : Fin (3 * n + 1)) ∈ f₂ S := by
      simp only [f₂, List.mem_map, List.mem_reverse, List.mem_filter, List.mem_finRange, true_and]
      exact ⟨j, hjS, rfl⟩
    obtain ⟨m₃, hm₃, hv3⟩ := List.getElem_of_mem hj_f2
    have hlen_τ : τ.length = k₁ + k₂ + (f₂ S).length := by simp [τ, k₁, k₂]; omega
    have hlt0_12 : k₁ - 1 < (f₁ S ++ g₁ T).length := by omega
    have hlt1_12 : k₁ + 2 * j.val < (f₁ S ++ g₁ T).length := by omega
    have hlt2_12 : k₁ + 2 * j.val + 1 < (f₁ S ++ g₁ T).length := by omega
    have hge3_12 : (f₁ S ++ g₁ T).length ≤ k₁ + k₂ + m₃ := by omega
    have hsub1 : k₁ + 2 * j.val - (f₁ S).length = 2 * j.val := by omega
    have hsub2 : k₁ + 2 * j.val + 1 - (f₁ S).length = 2 * j.val + 1 := by omega
    refine ⟨⟨k₁ - 1, by omega⟩, ⟨k₁ + 2 * j.val, by omega⟩, ⟨k₁ + 2 * j.val + 1, by omega⟩,
      ⟨k₁ + k₂ + m₃, by omega⟩, by change k₁ - 1 < k₁ + 2 * j.val; omega,
      by change k₁ + 2 * j.val < k₁ + 2 * j.val + 1; omega,
      by change k₁ + 2 * j.val + 1 < k₁ + k₂ + m₃; omega, ?_, ?_, ?_⟩
    · have hv2 : τ[k₁ + 2 * j.val + 1]'(by omega) = ⟨3 * j.val, by omega⟩ := by
        simp only [τ]
        rw [List.getElem_append_left hlt2_12,
          List.getElem_append_right (by omega : k₁ ≤ k₁ + 2 * j.val + 1)]
        simp only [g₁, List.getElem_map, hsub2]
        have h1 := blockStream_getElem_odd n 3 ⟨2, by decide⟩ ⟨0, by decide⟩ true T j
        simp only [↓reduceIte, hjT] at h1
        rw [h1]; rfl
      have hv3' : τ[k₁ + k₂ + m₃]'(by omega) = ⟨3 * j.val + 1, by omega⟩ := by
        simp only [τ]
        rw [List.getElem_append_right hge3_12]
        simpa [hlen12] using hv3
      simp only [Fin.getElem_fin, hv2, hv3']
      change 3 * j.val < 3 * j.val + 1; omega
    · have hv1 : τ[k₁ + 2 * j.val]'(by omega) = ⟨3 * j.val + 2, by omega⟩ := by
        simp only [τ]
        rw [List.getElem_append_left hlt1_12,
          List.getElem_append_right (by omega : k₁ ≤ k₁ + 2 * j.val)]
        simp only [g₁, List.getElem_map, hsub1]
        have h1 := blockStream_getElem_even n 3 ⟨2, by decide⟩ ⟨0, by decide⟩ true T j
        simp only [↓reduceIte, hjT] at h1
        rw [h1]; rfl
      have hv3' : τ[k₁ + k₂ + m₃]'(by omega) = ⟨3 * j.val + 1, by omega⟩ := by
        simp only [τ]
        rw [List.getElem_append_right hge3_12]
        simpa [hlen12] using hv3
      simp only [Fin.getElem_fin, hv1, hv3']
      change 3 * j.val + 1 < 3 * j.val + 2; omega
    · have hv0 : τ[k₁ - 1]'(by omega) = Fin.last (3 * n) := by
        simp only [τ]
        rw [List.getElem_append_left hlt0_12,
          List.getElem_append_left (by omega : k₁ - 1 < k₁)]
        exact hlast_val
      have hv1 : τ[k₁ + 2 * j.val]'(by omega) = ⟨3 * j.val + 2, by omega⟩ := by
        simp only [τ]
        rw [List.getElem_append_left hlt1_12,
          List.getElem_append_right (by omega : k₁ ≤ k₁ + 2 * j.val)]
        simp only [g₁, List.getElem_map, hsub1]
        have h1 := blockStream_getElem_even n 3 ⟨2, by decide⟩ ⟨0, by decide⟩ true T j
        simp only [↓reduceIte, hjT] at h1
        rw [h1]; rfl
      simp only [Fin.getElem_fin, hv0, hv1]
      change 3 * j.val + 2 < 3 * n; omega

/-- Alice's first/second round streams for `3142`/`2143` (`main.tex:731`). -/
private def stream3142F1 (π : Equiv.Perm (Fin 4)) (n : ℕ) (S : BitString n) : List (Fin (4 * n)) :=
  (List.finRange n).map fun i ↦
    if S i = true then ⟨4 * i.val + (π 0).val, by nlinarith [i.isLt, (π 0).isLt]⟩
    else ⟨4 * i.val + (π 3).val, by nlinarith [i.isLt, (π 3).isLt]⟩

private def stream3142F2 (π : Equiv.Perm (Fin 4)) (n : ℕ) (S : BitString n) : List (Fin (4 * n)) :=
  (List.finRange n).map fun i ↦
    if S i = true then ⟨4 * i.val + (π 3).val, by nlinarith [i.isLt, (π 3).isLt]⟩
    else ⟨4 * i.val + (π 0).val, by nlinarith [i.isLt, (π 0).isLt]⟩

private theorem stream3142_isPerm {π : Equiv.Perm (Fin 4)}
    (hπ : π = pat3142 ∨ π = pat2143) (n : ℕ) (S T : BitString n) :
    IsPermStream (4 * n)
      (stream3142F1 π n S ++ blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T ++
        stream3142F2 π n S) := by
  have hpi0_mid : (π 0).val = 1 ∨ (π 0).val = 2 := by rcases hπ with rfl | rfl <;> decide
  have hpi3_mid : (π 3).val = 1 ∨ (π 3).val = 2 := by rcases hπ with rfl | rfl <;> decide
  have hpi03_ne : (π 0).val ≠ (π 3).val := by rcases hπ with rfl | rfl <;> decide
  rw [isPermStream_iff_nodup_length]
  have hnd_f1 : (stream3142F1 π n S).Nodup :=
    List.Nodup.map (f := fun i : Fin n ↦
      if S i = true then (⟨4 * i.val + (π 0).val, by nlinarith [i.isLt, (π 0).isLt]⟩ : Fin (4 * n))
      else ⟨4 * i.val + (π 3).val, by nlinarith [i.isLt, (π 3).isLt]⟩)
      (fun a b h ↦ by
        dsimp only at h
        have hv := congrArg Fin.val h
        rcases ha : S a <;> rcases hb : S b <;>
          simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, Fin.val_mk] at hv <;>
          exact Fin.ext (by omega))
      (List.nodup_finRange n)
  have hnd_g1 : (blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T).Nodup :=
    blockStream_nodup (by decide : (⟨0, by decide⟩ : Fin 4) ≠ ⟨3, by decide⟩) false T
  have hnd_f2 : (stream3142F2 π n S).Nodup :=
    List.Nodup.map (f := fun i : Fin n ↦
      if S i = true then (⟨4 * i.val + (π 3).val, by nlinarith [i.isLt, (π 3).isLt]⟩ : Fin (4 * n))
      else ⟨4 * i.val + (π 0).val, by nlinarith [i.isLt, (π 0).isLt]⟩)
      (fun a b h ↦ by
        dsimp only at h
        have hv := congrArg Fin.val h
        rcases ha : S a <;> rcases hb : S b <;>
          simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, Fin.val_mk] at hv <;>
          exact Fin.ext (by omega))
      (List.nodup_finRange n)
  have hf1_len : (stream3142F1 π n S).length = n := by simp [stream3142F1]
  have hg1_len : (blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T).length = 2 * n :=
    blockStream_length n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T
  have hf2_len : (stream3142F2 π n S).length = n := by simp [stream3142F2]
  refine ⟨?_, by rw [List.length_append, List.length_append, hf1_len, hg1_len, hf2_len]; omega⟩
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨hnd_f1, hnd_g1, fun x hx y hy hxy ↦ ?_⟩, hnd_f2, fun x hx y hy hxy ↦ ?_⟩
  · subst hxy
    rcases List.mem_map.mp hx with ⟨a, -, rfl⟩
    have hmod := (blockStream_mem_iff false T _).mp hy
    rcases ha : S a <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] at hmod
    · change (4 * a.val + (π 3).val) % 4 = 0 ∨ (4 * a.val + (π 3).val) % 4 = 3 at hmod; omega
    · change (4 * a.val + (π 0).val) % 4 = 0 ∨ (4 * a.val + (π 0).val) % 4 = 3 at hmod; omega
  · subst hxy
    rcases List.mem_map.mp hy with ⟨b, -, rfl⟩
    rcases List.mem_append.mp hx with hf1 | hg1
    · rcases List.mem_map.mp hf1 with ⟨a, -, heq⟩
      have hv := congrArg Fin.val heq
      rcases ha : S a <;> rcases hb : S b <;>
        simp only [ha, hb, Bool.false_eq_true, ↓reduceIte, Fin.val_mk] at hv
      · omega
      · have hab : a = b := Fin.ext (by omega)
        rw [hab, hb] at ha
        exact Bool.false_ne_true ha.symm
      · have hab : a = b := Fin.ext (by omega)
        rw [hab, hb] at ha
        exact Bool.false_ne_true ha
      · omega
    · have hmod := (blockStream_mem_iff false T _).mp hg1
      rcases hb : S b <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hmod
      · change (4 * b.val + (π 0).val) % 4 = 0 ∨ (4 * b.val + (π 0).val) % 4 = 3 at hmod; omega
      · change (4 * b.val + (π 3).val) % 4 = 0 ∨ (4 * b.val + (π 3).val) % 4 = 3 at hmod; omega

private def stream3142 (π : Equiv.Perm (Fin 4)) (n : ℕ) (S T : BitString n) : List (Fin (4 * n)) :=
  stream3142F1 π n S ++ blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T ++ stream3142F2 π n S

private theorem stream3142_length (π : Equiv.Perm (Fin 4)) (n : ℕ) (S T : BitString n) :
    (stream3142 π n S T).length = 4 * n := by
  simp only [stream3142, stream3142F1, stream3142F2, List.length_append, List.length_map,
    List.length_finRange, blockStream_length]
  omega

private theorem stream3142_getElem_f1 (π : Equiv.Perm (Fin 4)) (n : ℕ) (S T : BitString n)
    {i : ℕ} (hi : i < n) :
    (stream3142 π n S T)[i]'(by rw [stream3142_length]; omega) =
      (stream3142F1 π n S)[i]'(by simp [stream3142F1, hi]) := by
  have h1 : (stream3142F1 π n S).length = n := by simp [stream3142F1]
  have h2 : (blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T).length = 2 * n :=
    blockStream_length n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T
  have h3 : (stream3142F2 π n S).length = n := by simp [stream3142F2]
  change ((stream3142F1 π n S ++ blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T) ++
    stream3142F2 π n S)[i]'(by rw [List.length_append, List.length_append, h1, h2, h3]; omega) = _
  rw [List.getElem_append_left (by rw [List.length_append, h1, h2]; omega),
    List.getElem_append_left (by omega)]

private theorem stream3142_getElem_g1 (π : Equiv.Perm (Fin 4)) (n : ℕ) (S T : BitString n)
    {i : ℕ} (h1 : n ≤ i) (h2 : i < 3 * n) :
    (stream3142 π n S T)[i]'(by rw [stream3142_length]; omega) =
      (blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T)[i - n]'(by
        rw [blockStream_length]; omega) := by
  have hf1 : (stream3142F1 π n S).length = n := by simp [stream3142F1]
  have hg1 : (blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T).length = 2 * n :=
    blockStream_length n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T
  have hf2 : (stream3142F2 π n S).length = n := by simp [stream3142F2]
  change ((stream3142F1 π n S ++ blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T) ++
    stream3142F2 π n S)[i]'(by rw [List.length_append, List.length_append, hf1, hg1, hf2]; omega) =
    _
  rw [List.getElem_append_left (by rw [List.length_append, hf1, hg1]; omega),
    List.getElem_append_right (by omega)]
  simp only [hf1]

private theorem stream3142_getElem_f2 (π : Equiv.Perm (Fin 4)) (n : ℕ) (S T : BitString n)
    {i : ℕ} (h1 : 3 * n ≤ i) (h2 : i < 4 * n) :
    (stream3142 π n S T)[i]'(by rw [stream3142_length]; omega) =
      (stream3142F2 π n S)[i - 3 * n]'(by simp [stream3142F2]; omega) := by
  have hf1 : (stream3142F1 π n S).length = n := by simp [stream3142F1]
  have hg1 : (blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T).length = 2 * n :=
    blockStream_length n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T
  have hf2 : (stream3142F2 π n S).length = n := by simp [stream3142F2]
  have h12 : (stream3142F1 π n S ++
      blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T).length = 3 * n := by
    rw [List.length_append, hf1, hg1]; omega
  change ((stream3142F1 π n S ++ blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T) ++
    stream3142F2 π n S)[i]'(by rw [List.length_append, h12, hf2]; omega) = _
  rw [List.getElem_append_right (by omega)]
  simp only [h12]

private theorem stream3142F1_strictMono {π : Equiv.Perm (Fin 4)} (n : ℕ) (S : BitString n)
    {p q : ℕ} (hp : p < n) (hq : q < n) (hpq : p < q) :
    (stream3142F1 π n S)[p]'(by simp [stream3142F1, hp]) <
      (stream3142F1 π n S)[q]'(by simp [stream3142F1, hq]) := by
  simp only [stream3142F1, List.getElem_map, List.getElem_finRange, Fin.lt_def]
  split_ifs <;> simp only [Fin.val_cast] <;> omega

private theorem stream3142F2_strictMono {π : Equiv.Perm (Fin 4)} (n : ℕ) (S : BitString n)
    {p q : ℕ} (hp : p < n) (hq : q < n) (hpq : p < q) :
    (stream3142F2 π n S)[p]'(by simp [stream3142F2, hp]) <
      (stream3142F2 π n S)[q]'(by simp [stream3142F2, hq]) := by
  simp only [stream3142F2, List.getElem_map, List.getElem_finRange, Fin.lt_def]
  split_ifs <;> simp only [Fin.val_cast] <;> omega

private theorem stream3142_contains_imp {π : Equiv.Perm (Fin 4)}
    (hπ : π = pat3142 ∨ π = pat2143) (n : ℕ) (S T : BitString n)
    (hpat : ContainsPattern π (stream3142 π n S T)) :
    ∃ j : Fin n, S j = true ∧ T j = true := by
  have hlen_τ := stream3142_length π n S T
  have hpi10 : π 1 < π 0 := by rcases hπ with rfl | rfl <;> decide
  have hpi32 : π 3 < π 2 := by rcases hπ with rfl | rfl <;> decide
  have hpi12 : π 1 < π 2 := by rcases hπ with rfl | rfl <;> decide
  have hpi02 : π 0 < π 2 := by rcases hπ with rfl | rfl <;> decide
  have hpi13 : π 1 < π 3 := by rcases hπ with rfl | rfl <;> decide
  rw [containsPattern_iff] at hpat
  rcases hpat with ⟨e, he⟩
  have he01 : (e 0).val < (e 1).val := e.strictMono (by decide)
  have he12 : (e 1).val < (e 2).val := e.strictMono (by decide)
  have he23 : (e 2).val < (e 3).val := e.strictMono (by decide)
  have he1_ge : n ≤ (e 1).val := by
    by_contra hlt
    push Not at hlt
    have he0_lt : (e 0).val < n := lt_trans he01 hlt
    have hinc := stream3142F1_strictMono (π := π) n S he0_lt hlt he01
    have hdec : (stream3142 π n S T)[(e 1).val]'(e 1).isLt <
        (stream3142 π n S T)[(e 0).val]'(e 0).isLt := (he 1 0).mp hpi10
    rw [stream3142_getElem_f1 π n S T hlt, stream3142_getElem_f1 π n S T he0_lt] at hdec
    exact lt_asymm hinc hdec
  have he2_lt : (e 2).val < 3 * n := by
    by_contra hge
    push Not at hge
    have he2_lt4 : (e 2).val < 4 * n := by have := (e 2).isLt; omega
    have he3_lt4 : (e 3).val < 4 * n := by have := (e 3).isLt; omega
    have hinc := stream3142F2_strictMono (π := π) n S (p := (e 2).val - 3 * n)
      (q := (e 3).val - 3 * n) (by omega) (by omega) (by omega)
    have hdec : (stream3142 π n S T)[(e 3).val]'(e 3).isLt <
        (stream3142 π n S T)[(e 2).val]'(e 2).isLt := (he 3 2).mp hpi32
    rw [stream3142_getElem_f2 π n S T (by omega) he3_lt4,
      stream3142_getElem_f2 π n S T hge he2_lt4] at hdec
    exact lt_asymm hinc hdec
  have he1_g : (e 1).val - n < (blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T).length := by
    rw [blockStream_length]; omega
  have he2_g : (e 2).val - n < (blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T).length := by
    rw [blockStream_length]; omega
  have hv12 : (blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T)[(e 1).val - n]'he1_g <
      (blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T)[(e 2).val - n]'he2_g := by
    have h1 : (stream3142 π n S T)[(e 1).val]'(e 1).isLt <
        (stream3142 π n S T)[(e 2).val]'(e 2).isLt := (he 1 2).mp hpi12
    rw [stream3142_getElem_g1 π n S T he1_ge (by omega),
      stream3142_getElem_g1 π n S T (by omega) he2_lt] at h1
    exact h1
  obtain ⟨j, hjT, -, -, hv1_eq, hv2_eq⟩ :=
    blockStream_desc_inc_pair (by decide : (⟨0, by decide⟩ : Fin 4) < ⟨3, by decide⟩)
      he1_g he2_g (by omega) hv12
  have hval1 : ((stream3142 π n S T)[(e 1).val]'(e 1).isLt).val = 4 * j.val := by
    rw [stream3142_getElem_g1 π n S T he1_ge (by omega)]
    exact (congrArg Fin.val hv1_eq).trans (by simp)
  have hval2 : ((stream3142 π n S T)[(e 2).val]'(e 2).isLt).val = 4 * j.val + 3 := by
    rw [stream3142_getElem_g1 π n S T (by omega) he2_lt]
    exact (congrArg Fin.val hv2_eq).trans (by simp)
  have h0_bounds :
      4 * j.val < ((stream3142 π n S T)[(e 0).val]'(e 0).isLt).val ∧
      ((stream3142 π n S T)[(e 0).val]'(e 0).isLt).val < 4 * j.val + 3 := by
    have h1 := Fin.lt_def.mp ((he 1 0).mp hpi10)
    have h2 := Fin.lt_def.mp ((he 0 2).mp hpi02)
    change ((stream3142 π n S T)[(e 1).val]'(e 1).isLt).val <
      ((stream3142 π n S T)[(e 0).val]'(e 0).isLt).val at h1
    change ((stream3142 π n S T)[(e 0).val]'(e 0).isLt).val <
      ((stream3142 π n S T)[(e 2).val]'(e 2).isLt).val at h2
    omega
  have h3_bounds :
      4 * j.val < ((stream3142 π n S T)[(e 3).val]'(e 3).isLt).val ∧
      ((stream3142 π n S T)[(e 3).val]'(e 3).isLt).val < 4 * j.val + 3 := by
    have h1 := Fin.lt_def.mp ((he 1 3).mp hpi13)
    have h2 := Fin.lt_def.mp ((he 3 2).mp hpi32)
    change ((stream3142 π n S T)[(e 1).val]'(e 1).isLt).val <
      ((stream3142 π n S T)[(e 3).val]'(e 3).isLt).val at h1
    change ((stream3142 π n S T)[(e 3).val]'(e 3).isLt).val <
      ((stream3142 π n S T)[(e 2).val]'(e 2).isLt).val at h2
    omega
  have he0_lt : (e 0).val < n := by
    by_contra hge
    push Not at hge
    have hmem : (stream3142 π n S T)[(e 0).val]'(e 0).isLt ∈
        blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T := by
      rw [stream3142_getElem_g1 π n S T hge (by omega)]
      exact List.getElem_mem _
    have hmod := (blockStream_mem_iff false T _).mp hmem
    change ((stream3142 π n S T)[(e 0).val]'(e 0).isLt).val % 4 = 0 ∨
      ((stream3142 π n S T)[(e 0).val]'(e 0).isLt).val % 4 = 3 at hmod
    omega
  have he3_ge : 3 * n ≤ (e 3).val := by
    by_contra hlt
    push Not at hlt
    have hmem : (stream3142 π n S T)[(e 3).val]'(e 3).isLt ∈
        blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T := by
      rw [stream3142_getElem_g1 π n S T (by omega) hlt]
      exact List.getElem_mem _
    have hmod := (blockStream_mem_iff false T _).mp hmem
    change ((stream3142 π n S T)[(e 3).val]'(e 3).isLt).val % 4 = 0 ∨
      ((stream3142 π n S T)[(e 3).val]'(e 3).isLt).val % 4 = 3 at hmod
    omega
  have he3_lt4 : (e 3).val < 4 * n := by have := (e 3).isLt; omega
  have htau0 := stream3142_getElem_f1 π n S T he0_lt
  have htau3 := stream3142_getElem_f2 π n S T he3_ge he3_lt4
  have he0_eq : (e 0).val = j.val := by
    rw [htau0] at h0_bounds
    simp only [stream3142F1, List.getElem_map, List.getElem_finRange] at h0_bounds
    split_ifs at h0_bounds <;> simp only [Fin.val_cast] at h0_bounds <;> omega
  have he3_eq : (e 3).val - 3 * n = j.val := by
    rw [htau3] at h3_bounds
    simp only [stream3142F2, List.getElem_map, List.getElem_finRange] at h3_bounds
    split_ifs at h3_bounds <;> simp only [Fin.val_cast] at h3_bounds <;> omega
  have hjS : S j = true := by
    rcases hS : S j with _ | _
    · exfalso
      have hv0 : ((stream3142 π n S T)[(e 0).val]'(e 0).isLt).val = 4 * j.val + (π 3).val := by
        rw [htau0]
        simp only [stream3142F1, List.getElem_map, List.getElem_finRange, he0_eq, Fin.cast_mk,
          Fin.eta, hS, Bool.false_eq_true, ↓reduceIte, Fin.val_mk]
      have hv3 : ((stream3142 π n S T)[(e 3).val]'(e 3).isLt).val = 4 * j.val + (π 0).val := by
        rw [htau3]
        simp only [stream3142F2, List.getElem_map, List.getElem_finRange, he3_eq, Fin.cast_mk,
          Fin.eta, hS, Bool.false_eq_true, ↓reduceIte, Fin.val_mk]
      rcases hπ with rfl | rfl
      · have h30 : ((stream3142 pat3142 n S T)[(e 3).val]'(e 3).isLt).val <
            ((stream3142 pat3142 n S T)[(e 0).val]'(e 0).isLt).val :=
          Fin.lt_def.mp ((he 3 0).mp (by decide : pat3142 3 < pat3142 0))
        rw [hv0, hv3] at h30
        have : (pat3142 0).val = 2 ∧ (pat3142 3).val = 1 := by decide
        omega
      · have h03 : ((stream3142 pat2143 n S T)[(e 0).val]'(e 0).isLt).val <
            ((stream3142 pat2143 n S T)[(e 3).val]'(e 3).isLt).val :=
          Fin.lt_def.mp ((he 0 3).mp (by decide : pat2143 0 < pat2143 3))
        rw [hv0, hv3] at h03
        have : (pat2143 0).val = 1 ∧ (pat2143 3).val = 2 := by decide
        omega
    · rfl
  exact ⟨j, hjS, hjT⟩

private theorem stream3142_contains_of_mem {π : Equiv.Perm (Fin 4)}
    (hπ : π = pat3142 ∨ π = pat2143) (n : ℕ) (S T : BitString n)
    {j : Fin n} (hjS : S j = true) (hjT : T j = true) :
    ContainsPattern π (stream3142 π n S T) := by
  have hpi1 : π 1 = 0 := by rcases hπ with rfl | rfl <;> decide
  have hpi2 : π 2 = 3 := by rcases hπ with rfl | rfl <;> decide
  have hlen_τ := stream3142_length π n S T
  let gFun : Fin 4 → Fin (stream3142 π n S T).length := fun t ↦
    match t with
    | ⟨0, _⟩ => ⟨j.val, by omega⟩
    | ⟨1, _⟩ => ⟨n + 2 * j.rev.val, by omega⟩
    | ⟨2, _⟩ => ⟨n + 2 * j.rev.val + 1, by omega⟩
    | ⟨3, _⟩ => ⟨3 * n + j.val, by omega⟩
  have hg_strict : StrictMono gFun := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> (try exact absurd hab (by decide)) <;>
      simp only [gFun, Fin.lt_def] <;> omega
  let e : Fin 4 ↪o Fin (stream3142 π n S T).length := OrderEmbedding.ofStrictMono gFun hg_strict
  have hget : ∀ t : Fin 4,
      (stream3142 π n S T)[e t] = ⟨4 * j.val + (π t).val, by nlinarith [j.isLt, (π t).isLt]⟩ := by
    intro t
    fin_cases t
    · change (stream3142 π n S T)[j.val]'(by omega) = _
      rw [stream3142_getElem_f1 π n S T j.isLt]
      simp only [stream3142F1, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta,
        hjS, ↓reduceIte]
      rfl
    · change (stream3142 π n S T)[n + 2 * j.rev.val]'(by omega) = _
      rw [stream3142_getElem_g1 π n S T (by omega) (by omega)]
      simp only [Nat.add_sub_cancel_left]
      have h1 := blockStream_getElem_even n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T j.rev
      simp only [Bool.false_eq_true, ↓reduceIte, Fin.rev_rev, hjT] at h1
      exact h1.trans (Fin.ext (by simp [hpi1]))
    · change (stream3142 π n S T)[n + 2 * j.rev.val + 1]'(by omega) = _
      rw [stream3142_getElem_g1 π n S T (by omega) (by omega)]
      simp only [show n + 2 * j.rev.val + 1 - n = 2 * j.rev.val + 1 by omega]
      have h1 := blockStream_getElem_odd n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T j.rev
      simp only [Bool.false_eq_true, ↓reduceIte, Fin.rev_rev, hjT] at h1
      exact h1.trans (Fin.ext (by simp [hpi2]))
    · change (stream3142 π n S T)[3 * n + j.val]'(by omega) = _
      rw [stream3142_getElem_f2 π n S T (by omega) (by omega)]
      simp only [Nat.add_sub_cancel_left, stream3142F2, List.getElem_map, List.getElem_finRange,
        Fin.cast_mk, Fin.eta, hjS, ↓reduceIte]
      rfl
  rw [containsPattern_iff]
  refine ⟨e, fun a b ↦ ?_⟩
  rw [hget a, hget b]
  simp only [Fin.lt_def]
  omega

/-- Lemma `prop:OLPPM_lower_bound_2143_2413` (`main.tex:731`): both `3142-PPM_{4n}` and
`2143-PPM_{4n}` are `2-(intersectsFun n)`-hard for every `n`. -/
theorem isKHard_intersects_ppm_3142_or_2143 {π : Equiv.Perm (Fin 4)}
    (hπ : π = pat3142 ∨ π = pat2143) (n : ℕ) :
    IsKHard 2 (ppmProblem π (4 * n)) (intersectsFun n) := by
  let f : Fin 2 → BitString n → List (Fin (4 * n)) :=
    fun r S ↦ if r = 0 then stream3142F1 π n S else stream3142F2 π n S
  let g : Fin 2 → BitString n → List (Fin (4 * n)) :=
    fun r T ↦ if r = 0 then blockStream n 4 ⟨0, by decide⟩ ⟨3, by decide⟩ false T else []
  refine isKHard_iff.mpr ⟨f, g, fun S T ↦ ?_⟩
  have hinter : interleaveStreams f g S T = stream3142 π n S T := by
    rw [interleaveStreams_two]; simp [f, g, stream3142]
  rw [hinter]
  have hperm : IsPermStream (4 * n) (stream3142 π n S T) := stream3142_isPerm hπ n S T
  refine ⟨mem_ppmProblem_domain.mpr hperm, ?_⟩
  rw [mem_ppmProblem_yes]
  simp only [hperm, true_and, intersectsFun_eq_true_iff]
  exact ⟨stream3142_contains_imp hπ n S T,
    fun ⟨j, hjS, hjT⟩ ↦ stream3142_contains_of_mem hπ n S T hjS hjT⟩

/-- Any `1-Q`-hard problem is also `2-Q`-hard by padding the second round with empty chunks. -/
private theorem isKHard_one_to_two {α A B : Type*} {P : StreamingProblem α} {Q : A → B → Bool}
    (h : IsKHard 1 P Q) : IsKHard 2 P Q := by
  rcases isKHard_iff.mp h with ⟨f, g, hfg⟩
  refine isKHard_iff.mpr ⟨fun r a ↦ if r = 0 then f 0 a else [],
    fun r b ↦ if r = 0 then g 0 b else [], fun a b ↦ ?_⟩
  have h1 := hfg a b
  rw [interleaveStreams_one] at h1
  simpa [interleaveStreams_two] using h1

/-- Every non-monotone length-4 permutation lies in the `⟨permComplement, permReverse⟩`-orbit of
the 7 concrete patterns `{4231, 4213, 4132, 4123, 4312, 3142, 2143}` (`main.tex:538`). -/
private theorem nonMonotone_fin4_orbit (π : Equiv.Perm (Fin 4)) (hnm : ¬ IsMonotone π) :
    ∃ σ : Equiv.Perm (Fin 4),
      (σ = pat4231 ∨ σ = pat4213 ∨ σ = pat4132 ∨ σ = pat4123 ∨
        σ = pat4312 ∨ σ = pat3142 ∨ σ = pat2143) ∧
      (π = σ ∨ π = permComplement σ ∨ π = permReverse σ ∨
        π = permComplement (permReverse σ)) := by
  have hdec : ∀ τ : Equiv.Perm (Fin 4),
      τ = 1 ∨ τ = Fin.revPerm ∨
      ∃ σ ∈ ([pat4231, pat4213, pat4132, pat4123, pat4312, pat3142, pat2143] :
          List (Equiv.Perm (Fin 4))),
        τ = σ ∨ τ = permComplement σ ∨ τ = permReverse σ ∨
          τ = permComplement (permReverse σ) := by
    decide
  rcases hdec π with rfl | rfl | ⟨σ, hσ, horb⟩
  · exact absurd ((isMonotone_eq_iff _).mpr (Or.inl rfl)) hnm
  · exact absurd ((isMonotone_eq_iff _).mpr (Or.inr rfl)) hnm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    exact ⟨σ, hσ, horb⟩

/-- Every non-monotone length-4 pattern `π` makes `π-PPM_{4n}` `2-(intersectsFun n)`-hard for
every `n ≥ 1`. -/
theorem isKHard_intersects_ppm_of_nonMonotone_four {π : Equiv.Perm (Fin 4)}
    (hnm : ¬ IsMonotone π) {n : ℕ} (hn : 1 ≤ n) :
    IsKHard 2 (ppmProblem π (4 * n)) (intersectsFun n) := by
  have hbase : ∀ σ : Equiv.Perm (Fin 4),
      (σ = pat4231 ∨ σ = pat4213 ∨ σ = pat4132 ∨ σ = pat4123 ∨
        σ = pat4312 ∨ σ = pat3142 ∨ σ = pat2143) →
      IsKHard 2 (ppmProblem σ (4 * n)) (intersectsFun n) := by
    intro σ hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isKHard_one_to_two (isKHard_intersects_ppm_4abc (Or.inl rfl) n)
    · exact isKHard_one_to_two (isKHard_intersects_ppm_4abc (Or.inr (Or.inl rfl)) n)
    · exact isKHard_one_to_two (isKHard_intersects_ppm_4abc (Or.inr (Or.inr (Or.inl rfl))) n)
    · exact isKHard_one_to_two (isKHard_intersects_ppm_4abc (Or.inr (Or.inr (Or.inr rfl))) n)
    · exact isKHard_mono_ppm (by decide) (by decide) (by omega : 3 * n + 1 ≤ 4 * n)
        (isKHard_intersects_ppm_pat4312 n)
    · exact isKHard_intersects_ppm_3142_or_2143 (Or.inl rfl) n
    · exact isKHard_intersects_ppm_3142_or_2143 (Or.inr rfl) n
  obtain ⟨σ, hσ, horb⟩ := nonMonotone_fin4_orbit π hnm
  have h := hbase σ hσ
  rcases horb with rfl | rfl | rfl | rfl
  · exact h
  · exact isKHard_complement_ppm h
  · exact isKHard_reverse_ppm_of_symm intersectsFun_symm h
  · exact isKHard_complement_ppm (isKHard_reverse_ppm_of_symm intersectsFun_symm h)

/-- Multi-pass Theorem (`main.tex:534`): for every non-monotone pattern $\pi$ of length $k \ge 4$,
any $p$-pass $b$-bit streaming algorithm solving $\pi\text{-}\mathrm{PPM}_n$ satisfies
$n / (4 \cdot 2^{k - 4}) + 1 \le 4 p b$ whenever $4 \cdot 2^{k - 4} \le n$ (establishing
$\Omega_\pi(n / p)$ bits of space). -/
theorem theorem_lb_non_mon_passes {k n p b : ℕ} {π : Equiv.Perm (Fin k)} (hk : 4 ≤ k)
    (hnm : ¬ IsMonotone π) (hn : 4 * 2 ^ (k - 4) ≤ n) (hp : 0 < p)
    (hsol : SolvableInSpace (ppmProblem π n) p b) :
    n / (4 * 2 ^ (k - 4)) + 1 ≤ 4 * p * b := by
  have hlifting : ∀ d : ℕ, ∀ (σ : Equiv.Perm (Fin (d + 4))), ¬ IsMonotone σ →
      ∀ m : ℕ, 1 ≤ m → IsKHard 2 (ppmProblem σ (4 * 2 ^ d * m)) (intersectsFun m) := by
    intro d
    induction d with
    | zero =>
      intro σ hσ m hm
      simpa using isKHard_intersects_ppm_of_nonMonotone_four hσ hm
    | succ d ih =>
      intro σ hσ m hm
      obtain ⟨σ₀, hσ₀, hext⟩ := exists_nonMonotone_isOneStepExt (by omega) hσ
      have hprev := ih σ₀ hσ₀ m hm
      have hstep := isKHard_of_isOneStepExt_ppm (by omega) (by decide) hext hprev
      have hmul : 2 * (4 * 2 ^ d * m) = 4 * 2 ^ (d + 1) * m := by ring
      rwa [hmul] at hstep
  obtain ⟨d, hd⟩ : ∃ d, k = d + 4 := ⟨k - 4, by omega⟩
  subst hd
  have hsub : d + 4 - 4 = d := by omega
  rw [hsub] at hn ⊢
  set m := n / (4 * 2 ^ d)
  have hm : 1 ≤ m := Nat.div_pos hn (by positivity)
  have hle : 4 * 2 ^ d * m ≤ n := Nat.mul_div_le n (4 * 2 ^ d)
  have hhard := isKHard_mono_ppm (by omega) (by decide) hle (hlifting d π hnm m hm)
  have hlb := le_two_mul_mul_mul_of_isKHard_intersects (by decide : 0 < 2) hp hm hhard hsol
  simpa [mul_assoc] using hlb

/-- Theorem `p:lb-non-mon` (`main.tex:218`): 1-pass $\Omega_\pi(n)$ space lower bound for every
non-monotone pattern $\pi$ of length $k \ge 4$ in `PPM`. -/
theorem theorem_lb_non_mon {k n b : ℕ} {π : Equiv.Perm (Fin k)} (hk : 4 ≤ k)
    (hnm : ¬ IsMonotone π) (hn : 4 * 2 ^ (k - 4) ≤ n)
    (hsol : SolvableInSpace (ppmProblem π n) 1 b) :
    n / (4 * 2 ^ (k - 4)) + 1 ≤ 4 * b := by
  simpa using theorem_lb_non_mon_passes hk hnm hn (by decide) hsol

end Papers.arxiv_2507_11291
