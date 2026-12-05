module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Heus, "Powers of commutators in infinite
   groups", arXiv:2505.06130 (v1), https://arxiv.org/abs/2505.06130. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_06130.FreeProductWords

/-!
# Word Joining, Inversion, and Cancellation in Free Products $G * \mathbb{Z}$

This module develops word concatenation, word length, formal word inversion, and middle-letter
cancellation for alternating reduced words in $G * \langle b \rangle$ (modeled as
`G ∗ Multiplicative ℤ`), following Section 5 of Daan Heus, *Powers of commutators in infinite
groups* (`arXiv:2505.06130v1`).

## Main declarations

- `Papers.«arxiv-2505.06130».AltWord.joinTail`, `Papers.«arxiv-2505.06130».joinWords`,
  `Papers.«arxiv-2505.06130».joinWords_isReduced_iff`,
  `Papers.«arxiv-2505.06130».joinWords_not_isReduced`: joining two reduced words by multiplying
  boundary $G$-letters and characterizing non-reduced joins.
- `Papers.«arxiv-2505.06130».wordLength`, `Papers.«arxiv-2505.06130».AltWord.invAux`,
  `Papers.«arxiv-2505.06130».ReducedWord.inv`, `Papers.«arxiv-2505.06130».toReducedWord_inv`,
  `Papers.«arxiv-2505.06130».wordLength_inv`: word length, explicit reversed-inverted reduced word
  of $u^{-1}$, and length preservation under inversion.
- `Papers.«arxiv-2505.06130».ReducedWord.prefixTrunc`,
  `Papers.«arxiv-2505.06130».truncJoin`,
  `Papers.«arxiv-2505.06130».truncJoin_eq_toReducedWord_mul_inv_of_minimal`,
  `Papers.«arxiv-2505.06130».middle_letters`: cancellation index $n$ and explicit reduced word of
  $u v^{-1}$ of length $s + s' - 2 n$.

## Source correspondence

Corresponds to `main.tex` (`lines 644–676`):
- `\ref{Lemma: middle letter}` (`lines 644–651`): `joinWords`, `joinWords_isReduced_iff`,
  `joinWords_not_isReduced`
- Length definition (`lines 653–655`): `wordLength`
- `\ref{Proposition: inverse is lengthpreserving}` (`lines 657–660`): `ReducedWord.inv`,
  `toReducedWord_inv`, `wordLength_inv`
- `\ref{Lemma: middle letters}` (`lines 662–676`): `ReducedWord.prefixTrunc`, `truncJoin`,
  `exists_truncJoin_isReduced`, `truncJoin_eq_toReducedWord_mul_inv_of_minimal`, `middle_letters`
-/

@[expose] public section

namespace Papers.arxiv_2505_06130

open Monoid.Coprod

/-! ### Joining reduced words (Lemma `middle letter`) -/

section JoinWords

/-- Helper concatenating `vtail` onto a nonempty tail while multiplying the last $G$-letter by
`vhead`. -/
def AltWord.joinTail {G : Type*} [Mul G] (vhead : G) (vtail : List (Bool × G)) :
    List (Bool × G) → List (Bool × G)
  | [] => vtail
  | [(ε, g)] => (ε, g * vhead) :: vtail
  | p :: q :: l => p :: AltWord.joinTail vhead vtail (q :: l)

private lemma joinTail_append_singleton {G : Type*} [Mul G] (vhead : G)
    (vtail l₁ : List (Bool × G)) (last : Bool × G) :
    AltWord.joinTail vhead vtail (l₁ ++ [last]) = l₁ ++ (last.1, last.2 * vhead) :: vtail := by
  induction l₁ with
  | nil => cases last; rfl
  | cons p rest ih =>
    cases rest with | nil => cases last; rfl | cons q _ => simpa [AltWord.joinTail] using ih

private lemma joinTail_eq_append {G : Type*} [Mul G] (vhead : G) (vtail l : List (Bool × G))
    (h : l ≠ []) :
    AltWord.joinTail vhead vtail l =
      l.dropLast ++ ((l.getLast h).1, (l.getLast h).2 * vhead) :: vtail := by
  conv_lhs => rw [← List.dropLast_append_getLast h]
  exact joinTail_append_singleton vhead vtail _ _

private lemma joinTail_length {G : Type*} [Mul G] (vhead : G) (vtail : List (Bool × G))
    {l : List (Bool × G)} (hl : l ≠ []) :
    (AltWord.joinTail vhead vtail l).length = l.length + vtail.length := by
  rw [joinTail_eq_append vhead vtail l hl]
  simp only [List.length_append, List.length_cons, List.length_dropLast]
  have := List.length_pos_of_ne_nil hl; omega

private lemma evalTail_joinTail {G : Type*} [Group G] (vhead : G) (vtail : List (Bool × G))
    {l : List (Bool × G)} (hl : l ≠ []) :
    AltWord.evalTail (AltWord.joinTail vhead vtail l) =
      AltWord.evalTail l * inl vhead * AltWord.evalTail vtail := by
  induction l with
  | nil => contradiction
  | cons p rest ih =>
    cases rest with
    | nil => rcases p with ⟨ε, g⟩; simp [AltWord.joinTail, map_mul, mul_assoc]
    | cons q rest' =>
      simp only [AltWord.joinTail, AltWord.evalTail_cons, ih (List.cons_ne_nil q rest'), mul_assoc]

/-- Concatenation of two reduced words `u, v : ReducedWord G` obtained by multiplying the last
$G$-letter of `u` with `v.head`:
`(u₀, ..., u_{2s-1}, u_{2s} v₀, v₁, ..., v_{2s'})`. -/
def joinWords {G : Type*} [One G] [Mul G] (u v : ReducedWord G) : AltWord G :=
  match u.tail with
  | [] => ⟨u.head * v.head, v.tail⟩
  | p :: l => ⟨u.head, AltWord.joinTail v.head v.tail (p :: l)⟩

/-- Definitional unfolding of `joinWords`. -/
lemma joinWords_def {G : Type*} [One G] [Mul G] (u v : ReducedWord G) :
    joinWords u v = match u.tail with
      | [] => ⟨u.head * v.head, v.tail⟩
      | p :: l => ⟨u.head, AltWord.joinTail v.head v.tail (p :: l)⟩ := rfl

@[simp] lemma eval_joinWords {G : Type*} [Group G] (u v : ReducedWord G) :
    (joinWords u v).eval = u.eval * v.eval := by
  rw [joinWords_def]
  cases htail : u.tail with
  | nil => simp [ReducedWord.eval_def, AltWord.eval_def, htail, map_mul, mul_assoc]
  | cons p rest =>
    simp only [AltWord.eval_mk, evalTail_joinTail _ _ (List.cons_ne_nil p rest)]
    simp [ReducedWord.eval_def, AltWord.eval_def, htail, mul_assoc]

@[simp] lemma len_joinWords {G : Type*} [One G] [Mul G] (u v : ReducedWord G) :
    (joinWords u v).tail.length = u.len + v.len := by
  rw [joinWords_def, ReducedWord.len_def, ReducedWord.len_def]
  cases htail : u.tail with
  | nil => simp
  | cons p rest => simpa [htail] using joinTail_length v.head v.tail (List.cons_ne_nil p rest)

lemma joinWords_tail_eq_append {G : Type*} [One G] [Mul G] {u v : ReducedWord G}
    (h : u.tail ≠ []) :
    (joinWords u v).tail =
      u.tail.dropLast ++ ((u.tail.getLast h).1, (u.tail.getLast h).2 * v.head) :: v.tail := by
  rcases u with ⟨⟨uh, ut⟩, hred⟩
  cases ut with
  | nil => exact absurd rfl h
  | cons p rest => exact joinTail_eq_append v.head v.tail (p :: rest) h

private lemma last_pair_eq {G : Type*} [One G] {u : ReducedWord G} (h : u.tail ≠ []) :
    u.tail.getLast h = (u.oddSign (u.len - 1), u.evenLetter u.len) := by
  have hpos : 0 < u.tail.length := List.length_pos_of_ne_nil h
  have hk : u.len - 1 < u.tail.length := by rw [ReducedWord.len_def]; omega
  have hget : u.tail[u.len - 1] = u.tail.getLast h := by
    simp [List.getLast_eq_getElem, ReducedWord.len_def]
  apply Prod.ext
  · rw [← hget]; simp [ReducedWord.oddSign_def, AltWord.oddSign_def, List.getElem?_eq_getElem hk]
  · rw [← hget]
    conv_rhs => rw [show u.len = (u.len - 1) + 1 by rw [ReducedWord.len_def]; omega]
    simp [ReducedWord.evenLetter_def, List.getElem?_eq_getElem hk]

@[simp] lemma evenLetter_joinWords_junction {G : Type*} [One G] [Mul G] (u v : ReducedWord G) :
    (joinWords u v).evenLetter u.len = u.evenLetter u.len * v.head := by
  cases htail : u.tail with
  | nil => simp [joinWords_def, ReducedWord.len_def, htail]
  | cons p rest =>
    have hne : u.tail ≠ [] := by simp [htail]
    have hlen : u.len = u.tail.dropLast.length + 1 := by
      rw [ReducedWord.len_def, List.length_dropLast]; have := List.length_pos_of_ne_nil hne; omega
    conv_lhs => rw [hlen]
    simp only [AltWord.evenLetter_succ, joinWords_tail_eq_append hne]
    rw [List.getElem?_append_right (by omega), Nat.sub_self, List.getElem?_cons_zero]
    simp [last_pair_eq hne]

/-- Necessary and sufficient condition for `joinWords u v` to be reduced. -/
theorem joinWords_isReduced_iff {G : Type*} [One G] [Mul G] (u v : ReducedWord G) :
    (joinWords u v).IsReduced ↔
      u.len = 0 ∨ v.len = 0 ∨
        ¬ (u.evenLetter u.len * v.head = 1 ∧ u.oddSign (u.len - 1) = !(v.oddSign 0)) := by
  cases htail_u : u.tail with
  | nil =>
    have hlen0 : u.len = 0 := by simp [ReducedWord.len_def, htail_u]
    have hred_j : (joinWords u v).IsReduced := by
      rw [AltWord.isReduced_def, joinWords_def, htail_u]; exact v.reduced
    simp [hlen0, hred_j]
  | cons pu restu =>
    have hne_u : u.tail ≠ [] := by simp [htail_u]
    have hu_len_pos : u.len ≠ 0 := by simp [ReducedWord.len_def, htail_u]
    have hjoin := joinWords_tail_eq_append (v := v) hne_u
    set last := u.tail.getLast hne_u
    have hdl_chain : (u.tail.dropLast ++ [(last.1, last.2 * v.head)]).IsChain
        (fun a c ↦ ¬ (a.2 = 1 ∧ a.1 = !c.1)) := by
      have hred_u := u.reduced
      rw [AltWord.isReduced_def, ← List.dropLast_append_getLast hne_u, List.isChain_append]
        at hred_u
      rw [List.isChain_append]
      refine ⟨hred_u.1, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
      rw [List.head?_cons, Option.mem_some_iff] at hy; subst hy
      exact hred_u.2.2 x hx last (Option.mem_some_iff.mpr rfl)
    have hred_iff : (joinWords u v).IsReduced ↔
        ∀ y ∈ v.tail.head?, ¬ ((last.2 * v.head = 1) ∧ last.1 = !y.1) := by
      rw [AltWord.isReduced_def, hjoin, ← List.singleton_append, ← List.append_assoc,
        List.isChain_append]
      constructor
      · intro h y hy; exact h.2.2 (last.1, last.2 * v.head) (by simp) y hy
      · intro h
        refine ⟨hdl_chain, v.reduced, fun x hx y hy ↦ ?_⟩
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
          Option.mem_some_iff] at hx
        subst hx; exact h y hy
    rw [hred_iff]
    cases htail_v : v.tail with
    | nil => simp [ReducedWord.len_def, htail_v]
    | cons pv restv =>
      have hv_len_pos : v.len ≠ 0 := by simp [ReducedWord.len_def, htail_v]
      have hlast_eq : last = (u.oddSign (u.len - 1), u.evenLetter u.len) := last_pair_eq hne_u
      have hpv_eq : pv.1 = v.oddSign 0 := by
        simp [ReducedWord.oddSign_def, AltWord.oddSign_def, htail_v]
      simp [hu_len_pos, hv_len_pos, hlast_eq, hpv_eq]

/-- Lemma `middle letter`: if joining `u` and `v` is not reduced, then `1 ≤ u.len ∧ 1 ≤ v.len`,
their adjacent $b^{\pm 1}$ signs are opposite, and $u_{2s} v_0 = 1$. -/
theorem joinWords_not_isReduced {G : Type*} [One G] [Mul G] {u v : ReducedWord G}
    (h : ¬ (joinWords u v).IsReduced) :
    1 ≤ u.len ∧ 1 ≤ v.len ∧ u.oddSign (u.len - 1) = !(v.oddSign 0) ∧
      u.evenLetter u.len * v.head = 1 := by
  rw [joinWords_isReduced_iff] at h; push Not at h
  rcases h with ⟨hu, hv, hev, hsign⟩
  exact ⟨Nat.pos_of_ne_zero hu, Nat.pos_of_ne_zero hv, hsign, hev⟩

end JoinWords

/-! ### Word length and inversion (Proposition `inverse is lengthpreserving`) -/

section WordLengthInv

variable {G : Type*} [Group G]

/-- The word length $\mathrm{len}(g)$ of `g : G ∗ Multiplicative ℤ`. -/
noncomputable def wordLength (g : G ∗ Multiplicative ℤ) : ℕ := (toReducedWord g).len

/-- Definitional unfolding of `wordLength`. -/
lemma wordLength_def (g : G ∗ Multiplicative ℤ) : wordLength g = (toReducedWord g).len := rfl

@[simp] lemma wordLength_one : wordLength (1 : G ∗ Multiplicative ℤ) = 0 := by simp [wordLength_def]
@[simp] lemma wordLength_inl (x : G) : wordLength (inl x : G ∗ Multiplicative ℤ) = 0 := by
  simp [wordLength_def, ReducedWord.len_def]
@[simp] lemma wordLength_bElem : wordLength (bElem : G ∗ Multiplicative ℤ) = 1 := by
  simp [wordLength_def, ReducedWord.len_def]

/-- Recursive helper reversing and inverting an alternating word `(g, l)`. -/
def AltWord.invAux (g : G) : List (Bool × G) → AltWord G
  | [] => ⟨g⁻¹, []⟩
  | (ε, g') :: l => let r := AltWord.invAux g' l; ⟨r.head, r.tail ++ [(!ε, g⁻¹)]⟩

private lemma invAux_tail_length (g : G) (l : List (Bool × G)) :
    (AltWord.invAux g l).tail.length = l.length := by
  induction l generalizing g with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨ε, g'⟩; simp [AltWord.invAux, ih g']

/-- Proof that `AltWord.invAux g l` is reduced whenever `(⟨g, l⟩ : AltWord G).IsReduced`. -/
theorem AltWord.invAux_isReduced (g : G) (l : List (Bool × G))
    (hl : (⟨g, l⟩ : AltWord G).IsReduced) : (AltWord.invAux g l).IsReduced := by
  induction l generalizing g with
  | nil => simp [AltWord.invAux]
  | cons p rest ih =>
    rcases p with ⟨ε, g'⟩
    have ihr := ih g' hl.tail
    simp only [AltWord.isReduced_def, AltWord.invAux] at ihr ⊢
    rw [List.isChain_append]
    refine ⟨ihr, List.isChain_singleton _, fun x hx y hy ↦ ?_⟩
    rw [List.head?_cons, Option.mem_some_iff] at hy; subst hy
    cases rest with
    | nil => simp [AltWord.invAux] at hx
    | cons q rest' =>
      rcases q with ⟨δ, g''⟩
      have hlast : (AltWord.invAux g' ((δ, g'') :: rest')).tail.getLast? = some (!δ, g'⁻¹) := by
        simp [AltWord.invAux]
      rw [hlast, Option.mem_some_iff] at hx; subst hx
      rw [AltWord.isReduced_cons_cons] at hl
      rintro ⟨h1, h2⟩; apply hl.1; refine ⟨inv_eq_one.mp h1, ?_⟩
      cases ε <;> cases δ <;> simp_all

private lemma invAux_eval (g : G) (l : List (Bool × G)) :
    (AltWord.invAux g l).eval = (⟨g, l⟩ : AltWord G).eval⁻¹ := by
  induction l generalizing g with
  | nil => simp [AltWord.invAux]
  | cons p rest ih =>
    rcases p with ⟨ε, g'⟩
    have ihr := ih g'; simp only [AltWord.eval_def] at ihr
    simp only [AltWord.invAux, AltWord.eval_mk, AltWord.evalTail_append, AltWord.evalTail_cons,
      AltWord.evalTail_nil, mul_one]
    rw [← mul_assoc, ihr, ← bSign_inv, map_inv]; simp only [mul_inv_rev, mul_assoc]

private lemma invAux_evenLetter (g : G) (l : List (Bool × G)) :
    ∀ {i : ℕ}, i ≤ l.length →
      (AltWord.invAux g l).evenLetter i = ((⟨g, l⟩ : AltWord G).evenLetter (l.length - i))⁻¹ := by
  induction l generalizing g with
  | nil => intro i hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simp [AltWord.invAux]
  | cons p rest ih =>
    rcases p with ⟨ε, g'⟩; intro i hi; simp only [List.length_cons] at hi
    by_cases hle : i ≤ rest.length
    · have ih_i := ih g' hle
      have hsub : ((ε, g') :: rest).length - i = (rest.length - i) + 1 := by simp; omega
      cases i with
      | zero =>
        simp only [AltWord.invAux, AltWord.evenLetter_zero, Nat.sub_zero] at ih_i ⊢
        have hlen : ((ε, g') :: rest).length = rest.length + 1 := rfl
        rw [ih_i, hlen]; cases rest <;> simp
      | succ k =>
        have hk_len : k < (AltWord.invAux g' rest).tail.length := by
          rw [invAux_tail_length]; omega
        simp only [AltWord.invAux, AltWord.evenLetter_succ] at ih_i ⊢
        rw [List.getElem?_append_left hk_len, ih_i, hsub]
        cases hdiff : rest.length - (k + 1) with
        | zero => simp [show rest.length = k + 1 by omega]
        | succ m => simp
    · obtain rfl : i = rest.length + 1 := by omega
      have hlen_tail := invAux_tail_length g' rest
      simp only [AltWord.invAux, List.length_cons, Nat.sub_self, AltWord.evenLetter_succ,
        AltWord.evenLetter_zero]
      rw [List.getElem?_append_right (by omega), hlen_tail, Nat.sub_self,
        List.getElem?_cons_zero]; simp

private lemma invAux_oddSign (g : G) (l : List (Bool × G)) :
    ∀ {i : ℕ}, i < l.length →
      (AltWord.invAux g l).oddSign i = !((⟨g, l⟩ : AltWord G).oddSign (l.length - 1 - i)) := by
  induction l generalizing g with
  | nil => intro i hi; simp at hi
  | cons p rest ih =>
    rcases p with ⟨ε, g'⟩; intro i hi; simp only [List.length_cons] at hi
    by_cases hlt : i < rest.length
    · have ih_i := ih g' hlt
      have hi_len : i < (AltWord.invAux g' rest).tail.length := by
        rw [invAux_tail_length]; exact hlt
      have hsub : ((ε, g') :: rest).length - 1 - i = (rest.length - 1 - i) + 1 := by simp; omega
      simp only [AltWord.invAux, AltWord.oddSign_def] at ih_i ⊢
      rw [List.getElem?_append_left hi_len, ih_i, hsub]; simp
    · obtain rfl : i = rest.length := by omega
      have hlen_tail := invAux_tail_length g' rest
      simp only [AltWord.invAux, AltWord.oddSign_def, List.length_cons]
      rw [List.getElem?_append_right (by omega), hlen_tail, Nat.sub_self,
        List.getElem?_cons_zero]; simp

/-- The formal inverse $(u_{2s}^{-1}, u_{2s-1}^{-1}, \dots, u_1^{-1}, u_0^{-1})$ of
`w : ReducedWord G`. -/
def ReducedWord.inv (w : ReducedWord G) : ReducedWord G :=
  ⟨AltWord.invAux w.head w.tail, AltWord.invAux_isReduced w.head w.tail w.reduced⟩

/-- Definitional unfolding of `ReducedWord.inv`. -/
lemma ReducedWord.inv_def (w : ReducedWord G) :
    w.inv = ⟨AltWord.invAux w.head w.tail, AltWord.invAux_isReduced w.head w.tail w.reduced⟩ :=
  rfl

@[simp] lemma ReducedWord.len_inv (w : ReducedWord G) : w.inv.len = w.len := by
  rcases w with ⟨⟨wh, wt⟩, _⟩; exact invAux_tail_length wh wt

@[simp] lemma ReducedWord.eval_inv (w : ReducedWord G) : w.inv.eval = w.eval⁻¹ := by
  rcases w with ⟨⟨wh, wt⟩, _⟩; exact invAux_eval wh wt

lemma ReducedWord.evenLetter_inv (w : ReducedWord G) {i : ℕ} (hi : i ≤ w.len) :
    w.inv.evenLetter i = (w.evenLetter (w.len - i))⁻¹ := by
  rcases w with ⟨⟨wh, wt⟩, _⟩; exact invAux_evenLetter wh wt hi

lemma ReducedWord.oddSign_inv (w : ReducedWord G) {i : ℕ} (hi : i < w.len) :
    w.inv.oddSign i = !(w.oddSign (w.len - 1 - i)) := by
  rcases w with ⟨⟨wh, wt⟩, _⟩; exact invAux_oddSign wh wt hi

/-- The reduced word of `u⁻¹` is `(toReducedWord u).inv`. -/
@[simp] theorem toReducedWord_inv (u : G ∗ Multiplicative ℤ) :
    toReducedWord u⁻¹ = (toReducedWord u).inv := by apply ReducedWord.eval_injective; simp

/-- Proposition `inverse is lengthpreserving`: $\mathrm{len}(u^{-1}) = \mathrm{len}(u)$. -/
@[simp] theorem wordLength_inv (u : G ∗ Multiplicative ℤ) : wordLength u⁻¹ = wordLength u := by
  simp [wordLength_def]

end WordLengthInv

/-! ### Cancellation in $u v^{-1}$ (Lemma `middle letters`) -/

section MiddleLetters

variable {G : Type*} [Group G]

/-- Truncation of a reduced word $(u_0, u_1, \dots, u_{2s})$ by dropping its last `n` pairs. -/
def ReducedWord.prefixTrunc (u : ReducedWord G) (n : ℕ) : ReducedWord G :=
  ⟨⟨u.head, u.tail.take (u.len - n)⟩, u.reduced.take (u.len - n)⟩

/-- Definitional unfolding of `ReducedWord.prefixTrunc`. -/
lemma ReducedWord.prefixTrunc_def (u : ReducedWord G) (n : ℕ) :
    u.prefixTrunc n = ⟨⟨u.head, u.tail.take (u.len - n)⟩, u.reduced.take (u.len - n)⟩ := rfl

@[simp] lemma ReducedWord.prefixTrunc_zero (u : ReducedWord G) : u.prefixTrunc 0 = u := by
  ext <;> simp [ReducedWord.prefixTrunc_def, ReducedWord.len_def]

@[simp] lemma ReducedWord.len_prefixTrunc (u : ReducedWord G) (n : ℕ) :
    (u.prefixTrunc n).len = u.len - n := by
  simp [ReducedWord.prefixTrunc_def, ReducedWord.len_def]

lemma ReducedWord.evenLetter_prefixTrunc (u : ReducedWord G) (n : ℕ) {i : ℕ}
    (hi : i ≤ u.len - n) : (u.prefixTrunc n).evenLetter i = u.evenLetter i := by
  cases i with
  | zero => rfl
  | succ k =>
    have hk : k < u.len - n := hi
    simp only [ReducedWord.prefixTrunc_def, ReducedWord.evenLetter_def, AltWord.evenLetter_succ]
    rw [List.getElem?_take]; simp [hk]

lemma ReducedWord.oddSign_prefixTrunc (u : ReducedWord G) (n : ℕ) {i : ℕ}
    (hi : i < u.len - n) : (u.prefixTrunc n).oddSign i = u.oddSign i := by
  simp only [ReducedWord.prefixTrunc_def, ReducedWord.oddSign_def, AltWord.oddSign_def]
  rw [List.getElem?_take]; simp [hi]

private lemma eval_prefixTrunc_eq (u : ReducedWord G) {n : ℕ} (hn : n < u.len) :
    (u.prefixTrunc n).eval =
      (u.prefixTrunc (n + 1)).eval * bSign (u.oddSign (u.len - n - 1)) *
        inl (u.evenLetter (u.len - n)) := by
  have hk_lt : u.len - (n + 1) < u.tail.length := by rw [← ReducedWord.len_def]; omega
  have hk1 : u.len - n = (u.len - (n + 1)) + 1 := by omega
  have htake : u.tail.take (u.len - n) =
      u.tail.take (u.len - (n + 1)) ++ [u.tail[u.len - (n + 1)]] := by
    rw [hk1, List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some]
  have hpair : u.tail[u.len - (n + 1)] =
      (u.oddSign (u.len - n - 1), u.evenLetter (u.len - n)) := by
    apply Prod.ext
    · have hk_eq : u.len - (n + 1) = u.len - n - 1 := by omega
      simp [ReducedWord.oddSign_def, AltWord.oddSign_def, ← hk_eq, List.getElem?_eq_getElem hk_lt]
    · conv_rhs => rw [hk1]
      simp [ReducedWord.evenLetter_def, List.getElem?_eq_getElem hk_lt]
  simp only [ReducedWord.prefixTrunc_def, ReducedWord.eval_def, AltWord.eval_def, htake,
    AltWord.evalTail_append, AltWord.evalTail_cons, AltWord.evalTail_nil, mul_one, hpair, mul_assoc]

/-- The $n$-truncated join $w_n = (u_0, \dots, u_{2s-2n-1}, u_{2s-2n} v_{2s'-2n}^{-1},
v_{2s'-2n-1}^{-1}, \dots, v_0^{-1})$ of `u, v : ReducedWord G`. -/
def truncJoin (u v : ReducedWord G) (n : ℕ) : AltWord G :=
  joinWords (u.prefixTrunc n) (v.prefixTrunc n).inv

/-- Definitional unfolding of `truncJoin`. -/
lemma truncJoin_def (u v : ReducedWord G) (n : ℕ) :
    truncJoin u v n = joinWords (u.prefixTrunc n) (v.prefixTrunc n).inv := rfl

@[simp] lemma len_truncJoin (u v : ReducedWord G) (n : ℕ) :
    (truncJoin u v n).tail.length = (u.len - n) + (v.len - n) := by simp [truncJoin_def]

lemma truncJoin_zero (u v : ReducedWord G) : truncJoin u v 0 = joinWords u v.inv := by
  simp [truncJoin_def]

lemma evenLetter_truncJoin_middle (u v : ReducedWord G) (n : ℕ) :
    (truncJoin u v n).evenLetter (u.len - n) =
      u.evenLetter (u.len - n) * (v.evenLetter (v.len - n))⁻¹ := by
  rw [truncJoin_def, ← ReducedWord.len_prefixTrunc u n, evenLetter_joinWords_junction,
    ReducedWord.len_prefixTrunc, ReducedWord.evenLetter_prefixTrunc u n (le_refl _),
    ← ReducedWord.evenLetter_zero (v.prefixTrunc n).inv,
    ReducedWord.evenLetter_inv _ (Nat.zero_le _), ReducedWord.len_prefixTrunc, Nat.sub_zero,
    ReducedWord.evenLetter_prefixTrunc v n (le_refl _)]

/-- For $n = \min(u.\mathrm{len}, v.\mathrm{len})$, `truncJoin u v n` is always reduced. -/
theorem truncJoin_min_isReduced (u v : ReducedWord G) :
    (truncJoin u v (min u.len v.len)).IsReduced := by
  rw [truncJoin_def, joinWords_isReduced_iff, ReducedWord.len_prefixTrunc,
    ReducedWord.len_inv, ReducedWord.len_prefixTrunc]
  rcases le_total u.len v.len with h | h
  · left; simp [min_eq_left h]
  · right; left; simp [min_eq_right h]

/-- Existence part of Lemma `middle letters`. -/
theorem exists_truncJoin_isReduced (u v : ReducedWord G) :
    ∃ n ≤ min u.len v.len, (truncJoin u v n).IsReduced :=
  ⟨min u.len v.len, le_rfl, truncJoin_min_isReduced u v⟩

private lemma eval_truncJoin_succ_of_not_isReduced {u v : ReducedWord G} {i : ℕ}
    (hi : i < min u.len v.len) (hnot : ¬ (truncJoin u v i).IsReduced) :
    (truncJoin u v i).eval = (truncJoin u v (i + 1)).eval := by
  have hiu : i < u.len := lt_of_lt_of_le hi (min_le_left _ _)
  have hiv : i < v.len := lt_of_lt_of_le hi (min_le_right _ _)
  rw [truncJoin_def] at hnot
  rcases joinWords_not_isReduced hnot with ⟨_, _, hsign, hev⟩
  rw [ReducedWord.len_prefixTrunc] at hsign hev
  rw [ReducedWord.evenLetter_prefixTrunc u i (le_refl _),
    ← ReducedWord.evenLetter_zero (v.prefixTrunc i).inv,
    ReducedWord.evenLetter_inv _ (Nat.zero_le _), ReducedWord.len_prefixTrunc, Nat.sub_zero,
    ReducedWord.evenLetter_prefixTrunc v i (le_refl _)] at hev
  have hvpos : 0 < (v.prefixTrunc i).len := by rw [ReducedWord.len_prefixTrunc]; omega
  rw [ReducedWord.oddSign_prefixTrunc u i (by omega), ReducedWord.oddSign_inv _ hvpos,
    ReducedWord.len_prefixTrunc, Nat.sub_zero, Bool.not_not,
    ReducedWord.oddSign_prefixTrunc v i (by omega)] at hsign
  rw [truncJoin_def, eval_joinWords, ReducedWord.eval_inv,
    eval_prefixTrunc_eq u hiu, eval_prefixTrunc_eq v hiv, hsign,
    truncJoin_def, eval_joinWords, ReducedWord.eval_inv]
  have hmid : inl (u.evenLetter (u.len - i)) * (inl (v.evenLetter (v.len - i)))⁻¹ =
      (1 : G ∗ Multiplicative ℤ) := by rw [← map_inv, ← map_mul, hev, map_one]
  simp only [mul_inv_rev, mul_assoc]
  rw [← mul_assoc (inl (u.evenLetter (u.len - i))), hmid, one_mul,
    ← mul_assoc (bSign (v.oddSign (v.len - i - 1))), mul_inv_cancel, one_mul]

/-- Minimality part of Lemma `middle letters`: for the smallest $n \le \min(s, s')$ such that
`truncJoin (toReducedWord u) (toReducedWord v) n` is reduced, it is the reduced word of
`u * v⁻¹`, and `wordLength (u * v⁻¹) = s + s' - 2 * n`. -/
theorem truncJoin_eq_toReducedWord_mul_inv_of_minimal {u v : G ∗ Multiplicative ℤ} {n : ℕ}
    (hn_le : n ≤ min (wordLength u) (wordLength v))
    (hn_red : (truncJoin (toReducedWord u) (toReducedWord v) n).IsReduced)
    (hn_min : ∀ i < n, ¬ (truncJoin (toReducedWord u) (toReducedWord v) i).IsReduced) :
    toReducedWord (u * v⁻¹) = ⟨truncJoin (toReducedWord u) (toReducedWord v) n, hn_red⟩ ∧
      wordLength (u * v⁻¹) = wordLength u + wordLength v - 2 * n := by
  set uR := toReducedWord u; set vR := toReducedWord v
  have heval_step : ∀ k ≤ n, (truncJoin uR vR k).eval = u * v⁻¹ := by
    intro k hk; induction k with
    | zero =>
      rw [truncJoin_zero, eval_joinWords, ReducedWord.eval_inv, eval_toReducedWord,
        eval_toReducedWord]
    | succ k ih =>
      rw [← eval_truncJoin_succ_of_not_isReduced (lt_of_lt_of_le hk hn_le) (hn_min k hk),
        ih (Nat.le_of_lt hk)]
  have heq : toReducedWord (u * v⁻¹) = ⟨truncJoin uR vR n, hn_red⟩ := by
    apply ReducedWord.eval_injective; rw [eval_toReducedWord]; exact (heval_step n le_rfl).symm
  refine ⟨heq, ?_⟩
  rw [wordLength_def, heq, ReducedWord.len_def, len_truncJoin]
  have hnu : n ≤ uR.len := le_trans hn_le (min_le_left _ _)
  have hnv : n ≤ vR.len := le_trans hn_le (min_le_right _ _)
  rw [← wordLength_def u, ← wordLength_def v]; omega

/-- Combined statement of Lemma `middle letters`. -/
theorem middle_letters (u v : G ∗ Multiplicative ℤ) :
    ∃ n ≤ min (wordLength u) (wordLength v),
      ∃ hn : (truncJoin (toReducedWord u) (toReducedWord v) n).IsReduced,
        (∀ i < n, ¬ (truncJoin (toReducedWord u) (toReducedWord v) i).IsReduced) ∧
          toReducedWord (u * v⁻¹) = ⟨truncJoin (toReducedWord u) (toReducedWord v) n, hn⟩ ∧
          wordLength (u * v⁻¹) = wordLength u + wordLength v - 2 * n := by
  classical
  have hex : ∃ n, (truncJoin (toReducedWord u) (toReducedWord v) n).IsReduced :=
    let ⟨n, _, hn⟩ := exists_truncJoin_isReduced (toReducedWord u) (toReducedWord v); ⟨n, hn⟩
  let n := Nat.find hex
  have hn_red := Nat.find_spec hex
  have hn_min : ∀ i < n, ¬ (truncJoin (toReducedWord u) (toReducedWord v) i).IsReduced :=
    fun i hi ↦ Nat.find_min hex hi
  have hn_le : n ≤ min (wordLength u) (wordLength v) :=
    Nat.find_min' hex (truncJoin_min_isReduced (toReducedWord u) (toReducedWord v))
  rcases truncJoin_eq_toReducedWord_mul_inv_of_minimal hn_le hn_red hn_min with ⟨hw, hlen⟩
  exact ⟨n, hn_le, hn_red, hn_min, hw, hlen⟩

end MiddleLetters

end Papers.arxiv_2505_06130
end
