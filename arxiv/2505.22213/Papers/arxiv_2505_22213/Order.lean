module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márton Hajdu, Laura Kovács, Andrei
   Voronkov, "Partial Redundancy in Saturation", arXiv:2505.22213,
   https://arxiv.org/abs/2505.22213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.DershowitzManna
public import Papers.arxiv_2505_22213.Clauses

import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count

/-!
# Simplification Orders and Bag Extensions on Literals and Clauses

This module formalizes Section 2 of *Partial Redundancy in Saturation* (`arXiv:2505.22213`):

- Simplification orders (`SimplificationOrder`) on ground terms (`GroundTerm L`),
- Dershowitz–Manna bag extensions on ground literals (`litLt`, `litGt`) and ground clauses
  (`clauseLt`, `clauseGt`) built on `Mathlib.Data.Multiset.DershowitzManna`,
- Literal and clause comparison lemmas used in superposition, equality factoring, demodulation,
  and model construction.

## Main definitions

- `SimplificationOrder`: well-founded, strict total, context-monotone subterm order on ground terms.
- `SimplificationOrder.litGt`, `SimplificationOrder.clauseGt`: bag-extension strict orders on
  ground literals and ground clauses.
- `SimplificationOrder.IsMaximalLit`, `SimplificationOrder.IsStrictlyMaximalIn`: literal maximality.

## Main results

- `SimplificationOrder.litLt_wf`, `SimplificationOrder.litLt_trichotomous`: well-foundedness and
  totality of the literal bag extension.
- `SimplificationOrder.clauseLt_wf`, `SimplificationOrder.clauseLt_trichotomous`: well-foundedness
  and totality of the clause bag extension.
- `SimplificationOrder.clauseGt_subst_of_var_lt`: replacing a variable's image by a strictly
  smaller ground term lowers a clause strictly.
-/

public section

namespace Papers.arxiv_2505_22213

open FirstOrder FirstOrder.Language

universe u v w

/-! ### General Dershowitz–Manna multiset ordering helpers -/

/-- Over a well-founded linear order, `Multiset.IsDershowitzMannaLT` is irreflexive. -/
theorem isDershowitzMannaLT_irrefl {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (M : Multiset α) : ¬ Multiset.IsDershowitzMannaLT M M :=
  (Multiset.wellFounded_isDershowitzMannaLT (α := α)).irrefl.irrefl M

/-- Over a linear order, `Multiset.IsDershowitzMannaLT` is total on distinct multisets. -/
theorem isDershowitzMannaLT_trichotomous {α : Type*} [LinearOrder α] (M N : Multiset α) :
    M = N ∨ Multiset.IsDershowitzMannaLT M N ∨ Multiset.IsDershowitzMannaLT N M := by
  classical
  by_cases hMN : M = N
  · exact Or.inl hMN
  · right
    let D := (M - N) + (N - M)
    have hDne : D ≠ 0 := by
      intro h0
      have h1 : M - N = 0 := (add_eq_zero.mp h0).1
      have h2 : N - M = 0 := (add_eq_zero.mp h0).2
      exact hMN (le_antisymm (tsub_eq_zero_iff_le.mp h1) (tsub_eq_zero_iff_le.mp h2))
    have hDfin : D.toFinset.Nonempty := by
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hDne
      exact ⟨a, Multiset.mem_toFinset.mpr ha⟩
    let m := D.toFinset.max' hDfin
    have hm_mem : m ∈ D := Multiset.mem_toFinset.mp (Finset.max'_mem D.toFinset hDfin)
    have hm_ge : ∀ x ∈ D, x ≤ m := fun x hx ↦
      Finset.le_max' D.toFinset x (Multiset.mem_toFinset.mpr hx)
    have hdisj : ∀ x, ¬ (x ∈ M - N ∧ x ∈ N - M) := by
      intro x ⟨h1, h2⟩
      rw [Multiset.mem_sub] at h1 h2
      omega
    have hM_eq : M = (M ∩ N) + (M - N) := by
      ext x
      rw [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
      omega
    have hN_eq : N = (M ∩ N) + (N - M) := by
      ext x
      rw [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
      omega
    rw [Multiset.mem_add] at hm_mem
    rcases hm_mem with hmM | hmN
    · right
      refine ⟨M ∩ N, N - M, M - N, fun h0 ↦ by simp [h0] at hmM,
        hN_eq, hM_eq, ?_⟩
      intro y hy
      refine ⟨m, hmM, lt_of_le_of_ne (hm_ge y (Multiset.mem_add.mpr (Or.inr hy))) ?_⟩
      rintro rfl
      exact hdisj m ⟨hmM, hy⟩
    · left
      refine ⟨M ∩ N, M - N, N - M, fun h0 ↦ by simp [h0] at hmN,
        hM_eq, hN_eq, ?_⟩
      intro y hy
      refine ⟨m, hmN, lt_of_le_of_ne (hm_ge y (Multiset.mem_add.mpr (Or.inl hy))) ?_⟩
      rintro rfl
      exact hdisj m ⟨hy, hmN⟩

/-- Replacing a single element `a` of `M` by any multiset `Y` of strictly smaller elements yields a
Dershowitz–Manna strictly smaller multiset. -/
theorem isDershowitzMannaLT_replace_one {α : Type*} [Preorder α] (X Y : Multiset α) (a : α)
    (hY : ∀ y ∈ Y, y < a) : Multiset.IsDershowitzMannaLT (X + Y) (X + {a}) :=
  ⟨X, Y, {a}, by simp, rfl, rfl, fun y hy ↦ ⟨a, Multiset.mem_singleton_self a, hY y hy⟩⟩

/-- Strict monotonicity of Dershowitz–Manna ordering under multiset addition on the left. -/
theorem isDershowitzMannaLT_add_left {α : Type*} [Preorder α] {M N : Multiset α} (K : Multiset α)
    (h : Multiset.IsDershowitzMannaLT M N) :
    Multiset.IsDershowitzMannaLT (K + M) (K + N) := by
  obtain ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩ := h
  exact ⟨K + X, Y, Z, hZ, by rw [add_assoc], by rw [add_assoc], hYZ⟩

/-- Strict monotonicity of Dershowitz–Manna ordering under multiset addition on the right. -/
theorem isDershowitzMannaLT_add_right {α : Type*} [Preorder α] {M N : Multiset α} (K : Multiset α)
    (h : Multiset.IsDershowitzMannaLT M N) :
    Multiset.IsDershowitzMannaLT (M + K) (N + K) := by
  rw [add_comm M K, add_comm N K]
  exact isDershowitzMannaLT_add_left K h

/-- Proper submultiset monotonicity: if `M ≤ N` and `M ≠ N`, then `IsDershowitzMannaLT M N`. -/
theorem isDershowitzMannaLT_of_le_ne {α : Type*} [Preorder α] {M N : Multiset α}
    (hle : M ≤ N) (hne : M ≠ N) : Multiset.IsDershowitzMannaLT M N := by
  classical
  refine ⟨M, 0, N - M, ?_, by simp, (add_tsub_cancel_of_le hle).symm, by simp⟩
  intro h0
  rw [Multiset.empty_eq_zero] at h0
  exact hne (le_antisymm hle (tsub_eq_zero_iff_le.mp h0))

/-! ### Simplification orders on ground terms -/

/-- A simplification order `≻` on ground terms over `L` (Section 2 of `arXiv:2505.22213`):
a well-founded, strict total, context-monotone ordering with the subterm property. -/
structure SimplificationOrder (L : Language.{u, v}) where
  /-- Strict greater-than relation `s ≻ t` on ground terms. -/
  gt : GroundTerm L → GroundTerm L → Prop
  /-- Irreflexivity of `≻`. -/
  irrefl : ∀ t, ¬ gt t t
  /-- Transitivity of `≻`. -/
  trans : ∀ {r s t}, gt r s → gt s t → gt r t
  /-- Totality on ground terms. -/
  total : ∀ s t, s = t ∨ gt s t ∨ gt t s
  /-- Well-foundedness of `≺` (no infinite descending chain in `≻`). -/
  wf : WellFounded (fun a b ↦ gt b a)
  /-- Compatibility with term contexts (`l ≻ r → s[l] ≻ s[r]`). -/
  context_mono : ∀ (ctx : TermContext L Empty) {l r : GroundTerm L},
    gt l r → gt (ctx.fill l) (ctx.fill r)
  /-- Subterm property (`s ▷ t → s ≻ t`). -/
  subterm : ∀ (ctx : TermContext L Empty) (t : GroundTerm L),
    ctx ≠ .hole → gt (ctx.fill t) t

namespace SimplificationOrder

variable {L : Language.{u, v}}

/-- Non-strict `s ⪰ t` (`s ≻ t ∨ s = t`). -/
@[expose] def ge (O : SimplificationOrder L) (s t : GroundTerm L) : Prop :=
  O.gt s t ∨ s = t

/-- Strict less-than `s ≺ t` (`t ≻ s`). -/
@[expose] def lt (O : SimplificationOrder L) (s t : GroundTerm L) : Prop :=
  O.gt t s

/-- Non-strict `s ⪯ t` (`t ⪰ s`). -/
@[expose] def le (O : SimplificationOrder L) (s t : GroundTerm L) : Prop :=
  O.ge t s

theorem asymm (O : SimplificationOrder L) {s t : GroundTerm L} (h : O.gt s t) : ¬ O.gt t s :=
  fun h' ↦ O.irrefl s (O.trans h h')

theorem ne_of_gt (O : SimplificationOrder L) {s t : GroundTerm L} (h : O.gt s t) : s ≠ t :=
  fun h' ↦ O.irrefl s (h' ▸ h)

theorem ge_refl (O : SimplificationOrder L) (t : GroundTerm L) : O.ge t t := Or.inr rfl

theorem ge_of_gt (O : SimplificationOrder L) {s t : GroundTerm L} (h : O.gt s t) : O.ge s t :=
  Or.inl h

theorem ge_trans (O : SimplificationOrder L) {r s t : GroundTerm L}
    (h₁ : O.ge r s) (h₂ : O.ge s t) : O.ge r t := by
  rcases h₁ with h₁ | rfl
  · rcases h₂ with h₂ | rfl
    · exact Or.inl (O.trans h₁ h₂)
    · exact Or.inl h₁
  · exact h₂

theorem gt_of_gt_of_ge (O : SimplificationOrder L) {r s t : GroundTerm L}
    (h₁ : O.gt r s) (h₂ : O.ge s t) : O.gt r t := by
  rcases h₂ with h₂ | rfl
  · exact O.trans h₁ h₂
  · exact h₁

theorem gt_of_ge_of_gt (O : SimplificationOrder L) {r s t : GroundTerm L}
    (h₁ : O.ge r s) (h₂ : O.gt s t) : O.gt r t := by
  rcases h₁ with h₁ | rfl
  · exact O.trans h₁ h₂
  · exact h₂

theorem not_ge_iff_gt (O : SimplificationOrder L) {s t : GroundTerm L} :
    ¬ O.ge s t ↔ O.gt t s := by
  constructor
  · intro h
    rcases O.total s t with rfl | hgt | hlt
    · exact absurd (O.ge_refl s) h
    · exact absurd (Or.inl hgt) h
    · exact hlt
  · intro h hge
    rcases hge with hgt | rfl
    · exact O.asymm h hgt
    · exact O.irrefl _ h

theorem not_gt_iff_ge (O : SimplificationOrder L) {s t : GroundTerm L} :
    ¬ O.gt s t ↔ O.ge t s := by
  constructor
  · intro h
    rcases O.total s t with rfl | hgt | hlt
    · exact Or.inr rfl
    · exact absurd hgt h
    · exact Or.inl hlt
  · intro hge hgt
    rcases hge with hlt | rfl
    · exact O.asymm hgt hlt
    · exact O.irrefl _ hgt

theorem ge_of_isSubterm (O : SimplificationOrder L) {t s : GroundTerm L} (h : IsSubterm t s) :
    O.ge s t := by
  obtain ⟨ctx, rfl⟩ := h
  by_cases hc : ctx = .hole
  · subst hc; exact O.ge_refl t
  · exact Or.inl (O.subterm ctx t hc)

theorem gt_of_isStrictSubterm (O : SimplificationOrder L) {t s : GroundTerm L}
    (h : IsStrictSubterm t s) : O.gt s t := by
  obtain ⟨ctx, hc, rfl⟩ := h
  exact O.subterm ctx t hc

theorem context_mono_ge (O : SimplificationOrder L) (ctx : TermContext L Empty)
    {l r : GroundTerm L} (h : O.ge l r) : O.ge (ctx.fill l) (ctx.fill r) := by
  rcases h with h | rfl
  · exact Or.inl (O.context_mono ctx h)
  · exact Or.inr rfl

private lemma func_ge_of_pointwise_ge (O : SimplificationOrder L) {n : ℕ}
    (f : L.Functions n) (a b : Fin n → GroundTerm L) (hab : ∀ i, O.ge (a i) (b i)) :
    O.ge (Term.func f a) (Term.func f b) := by
  have hprefix : ∀ (k : ℕ) (hk : k ≤ n),
      O.ge (Term.func f a) (Term.func f (fun i : Fin n ↦ if i.val < k then b i else a i)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : (fun i : Fin n ↦ if i.val < 0 then b i else a i) = a := by funext i; simp
      rw [heq]
      exact O.ge_refl _
    | succ k ihk =>
      intro hk
      apply O.ge_trans (ihk (Nat.le_of_succ_le hk))
      let idx : Fin n := ⟨k, hk⟩
      let args : Fin n → GroundTerm L := fun i ↦ if i.val < k then b i else a i
      let ctx : TermContext L Empty := .func f idx args .hole
      have h1 : ctx.fill (a idx) = Term.func f args := by
        simp only [ctx, TermContext.fill_func, TermContext.fill_hole]
        congr 1
        funext i
        by_cases hi : i = idx
        · subst hi
          have hlt : ¬ idx.val < k := Nat.lt_irrefl k
          simp [args, hlt]
        · simp [hi]
      have h2 : ctx.fill (b idx) =
          Term.func f (fun i : Fin n ↦ if i.val < k + 1 then b i else a i) := by
        simp only [ctx, TermContext.fill_func, TermContext.fill_hole]
        congr 1
        funext i
        by_cases hi : i = idx
        · subst hi; simp [idx]
        · have hne : i.val ≠ k := fun hv ↦ hi (Fin.ext hv)
          have hiff : i.val < k + 1 ↔ i.val < k := by omega
          simp [hi, args, hiff]
      rw [← h1, ← h2]
      exact O.context_mono_ge ctx (hab idx)
  have hfull := hprefix n le_rfl
  have heq : (fun i : Fin n ↦ if i.val < n then b i else a i) = b := by
    funext i; simp [i.isLt]
  rwa [heq] at hfull

theorem subst_ge_of_pointwise_ge (O : SimplificationOrder L) {α : Type w} (t : L.Term α)
    {θ₁ θ₂ : α → GroundTerm L} (h : ∀ x, O.ge (θ₁ x) (θ₂ x)) :
    O.ge (t.subst θ₁) (t.subst θ₂) := by
  induction t with
  | var x => exact h x
  | func f ts ih => exact O.func_ge_of_pointwise_ge f _ _ ih

theorem subst_gt_of_var_gt (O : SimplificationOrder L) {α : Type w} [DecidableEq α]
    (t : L.Term α) {θ₁ θ₂ : α → GroundTerm L} (hge : ∀ x, O.ge (θ₁ x) (θ₂ x))
    {x₀ : α} (hx₀ : x₀ ∈ t.varFinset) (hgt : O.gt (θ₁ x₀) (θ₂ x₀)) :
    O.gt (t.subst θ₁) (t.subst θ₂) := by
  induction t with
  | var x =>
    simp only [Term.varFinset, Finset.mem_singleton] at hx₀
    subst hx₀
    exact hgt
  | func f ts ih =>
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx₀
    obtain ⟨i₀, hi₀⟩ := hx₀
    have hgt_i₀ : O.gt ((ts i₀).subst θ₁) ((ts i₀).subst θ₂) := ih i₀ hi₀
    let mid : Fin _ → GroundTerm L :=
      fun i ↦ if i = i₀ then (ts i₀).subst θ₂ else (ts i).subst θ₁
    let ctx : TermContext L Empty := .func f i₀ (fun i ↦ (ts i).subst θ₁) .hole
    have h1 : ctx.fill ((ts i₀).subst θ₁) = (Term.func f ts).subst θ₁ := by
      simp only [ctx, TermContext.fill_func, TermContext.fill_hole, Term.subst]
      congr 1; funext i; split_ifs with hi
      · subst hi; rfl
      · rfl
    have h2 : ctx.fill ((ts i₀).subst θ₂) = Term.func f mid := rfl
    have hstep1 : O.gt ((Term.func f ts).subst θ₁) (Term.func f mid) := by
      rw [← h1, ← h2]
      exact O.context_mono ctx hgt_i₀
    have hstep2 : O.ge (Term.func f mid) ((Term.func f ts).subst θ₂) :=
      O.func_ge_of_pointwise_ge f mid (fun i ↦ (ts i).subst θ₂) fun i ↦ by
        dsimp only [mid]
        split_ifs with hi
        · subst hi; exact O.ge_refl _
        · exact O.subst_ge_of_pointwise_ge (ts i) hge
    exact O.gt_of_gt_of_ge hstep1 hstep2

/-! ### Wrapper type equipping `GroundTerm L` with `LinearOrder` and `WellFoundedLT` -/

/-- Wrapper type carrying the linear order induced by a `SimplificationOrder O`. -/
@[ext] structure TermBy (O : SimplificationOrder L) where
  /-- The underlying ground term. -/
  val : GroundTerm L

noncomputable instance instLinearOrderTermBy (O : SimplificationOrder L) :
    LinearOrder (TermBy O) := by
  classical
  exact
    { le := fun a b ↦ O.le a.val b.val
      lt := fun a b ↦ O.lt a.val b.val
      le_refl := fun a ↦ O.ge_refl a.val
      le_trans := fun _ _ _ h₁ h₂ ↦ O.ge_trans h₂ h₁
      lt_iff_le_not_ge := fun a b ↦ by
        constructor
        · intro h
          refine ⟨Or.inl h, fun hba ↦ ?_⟩
          rcases hba with hgt | heq
          · exact O.asymm h hgt
          · exact O.irrefl _ (heq ▸ h)
        · rintro ⟨h | heq, hnot⟩
          · exact h
          · exact absurd (heq ▸ O.ge_refl _) hnot
      le_antisymm := fun a b h₁ h₂ ↦ by
        rcases h₁ with hlt | heq
        · rcases h₂ with hgt | heq'
          · exact absurd hgt (O.asymm hlt)
          · exact TermBy.ext heq'
        · exact TermBy.ext heq.symm
      le_total := fun a b ↦ by
        rcases O.total a.val b.val with heq | hgt | hlt
        · exact Or.inl (Or.inr heq.symm)
        · exact Or.inr (Or.inl hgt)
        · exact Or.inl (Or.inl hlt)
      toDecidableLE := fun _ _ ↦ Classical.dec _ }

instance instWellFoundedLTTermBy (O : SimplificationOrder L) : WellFoundedLT (TermBy O) := by
  exact ⟨(Subrelation.wf (q := (· < ·)) (r := InvImage (fun a b ↦ O.gt b a) TermBy.val)
    (fun {a b} hab ↦ hab) (InvImage.wf TermBy.val O.wf)).apply⟩

/-! ### Bag extension on ground literals -/

/-- Multiset representation of a ground literal: `{s, t}` for `s ≈ t` and `{s, s, t, t}` for
`s ≉ t` (Section 2 of `arXiv:2505.22213`). -/
def litBag (O : SimplificationOrder L) (lit : GroundLiteral L) : Multiset (TermBy O) :=
  let pair := lit.terms.toMultiset.map TermBy.mk
  if lit.polarity then pair else pair + pair

private lemma sym2_toMultiset_mk {α : Type*} (s t : α) :
    s(s, t).toMultiset = s ::ₘ ({t} : Multiset α) := rfl

theorem litBag_pos (O : SimplificationOrder L) (s t : GroundTerm L) :
    O.litBag (Literal.pos s t) = ⟨s⟩ ::ₘ ({⟨t⟩} : Multiset (TermBy O)) := by
  simp only [litBag, Literal.pos_terms, Literal.pos_polarity, ↓reduceIte, sym2_toMultiset_mk,
    Multiset.map_cons, Multiset.map_singleton]

theorem litBag_neg (O : SimplificationOrder L) (s t : GroundTerm L) :
    O.litBag (Literal.neg s t) =
      ⟨s⟩ ::ₘ ⟨t⟩ ::ₘ ⟨s⟩ ::ₘ ({⟨t⟩} : Multiset (TermBy O)) := by
  simp only [litBag, Literal.neg_terms, Literal.neg_polarity, Bool.false_eq_true, ↓reduceIte,
    sym2_toMultiset_mk, Multiset.map_cons, Multiset.map_singleton]
  rfl

private lemma pair_multiset_eq_iff {α : Type*} {s₁ t₁ s₂ t₂ : α} :
    (s₁ ::ₘ ({t₁} : Multiset α)) = s₂ ::ₘ {t₂} → s(s₁, t₁) = s(s₂, t₂) := by
  intro h
  rw [Sym2.eq_iff]
  have hs₁ : s₁ ∈ (s₂ ::ₘ ({t₂} : Multiset α)) := by
    rw [← h]; exact Multiset.mem_cons_self s₁ {t₁}
  simp only [Multiset.mem_cons, Multiset.mem_singleton] at hs₁
  rcases hs₁ with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    have h2 : ({t₁} : Multiset α) = {t₂} := Multiset.cons_inj_right s₁ |>.mp h
    exact Multiset.singleton_inj.mp h2
  · right
    refine ⟨rfl, ?_⟩
    rw [← Multiset.singleton_add, ← Multiset.singleton_add,
      add_comm ({s₂} : Multiset α) ({s₁} : Multiset α)] at h
    exact Multiset.singleton_inj.mp (add_left_cancel h)

theorem litBag_injective (O : SimplificationOrder L) : Function.Injective O.litBag := by
  classical
  rintro ⟨p₁, pol₁⟩ ⟨p₂, pol₂⟩ h
  induction p₁ using Sym2.ind with | _ s₁ t₁ =>
  induction p₂ using Sym2.ind with | _ s₂ t₂ =>
  have hcard := congrArg Multiset.card h
  cases pol₁ <;> cases pol₂
  · have hcount : ∀ x : TermBy O,
        Multiset.count x (⟨s₁⟩ ::ₘ ({⟨t₁⟩} : Multiset (TermBy O))) =
        Multiset.count x (⟨s₂⟩ ::ₘ ({⟨t₂⟩} : Multiset (TermBy O))) := by
      intro x
      have hx := congrArg (Multiset.count x) h
      simp only [litBag, Bool.false_eq_true, ↓reduceIte, sym2_toMultiset_mk,
        Multiset.map_cons, Multiset.map_singleton, Multiset.count_add] at hx
      omega
    have hms : (⟨s₁⟩ ::ₘ ({⟨t₁⟩} : Multiset (TermBy O))) = ⟨s₂⟩ ::ₘ {⟨t₂⟩} :=
      Multiset.ext.mpr hcount
    have hms' : (s₁ ::ₘ ({t₁} : Multiset (GroundTerm L))) = s₂ ::ₘ {t₂} := by
      have := congrArg (Multiset.map TermBy.val) hms
      simpa using this
    exact congrArg (fun p ↦ Literal.mk p false) (pair_multiset_eq_iff hms')
  · simp only [litBag, Bool.false_eq_true, ↓reduceIte, Multiset.card_add,
      Multiset.card_map, Sym2.card_toMultiset] at hcard
    omega
  · simp only [litBag, Bool.false_eq_true, ↓reduceIte, Multiset.card_add,
      Multiset.card_map, Sym2.card_toMultiset] at hcard
    omega
  · have hms' : (s₁ ::ₘ ({t₁} : Multiset (GroundTerm L))) = s₂ ::ₘ {t₂} := by
      have := congrArg (Multiset.map TermBy.val) h
      simpa only [litBag, ↓reduceIte, sym2_toMultiset_mk, Multiset.map_cons,
        Multiset.map_singleton] using this
    exact congrArg (fun p ↦ Literal.mk p true) (pair_multiset_eq_iff hms')

/-- Strict literal ordering `L₁ ≺ L₂` induced by the bag extension of `O`. -/
def litLt (O : SimplificationOrder L) (L₁ L₂ : GroundLiteral L) : Prop :=
  Multiset.IsDershowitzMannaLT (O.litBag L₁) (O.litBag L₂)

/-- Strict literal greater-than `L₁ ≻ L₂`. -/
@[expose] def litGt (O : SimplificationOrder L) (L₁ L₂ : GroundLiteral L) : Prop :=
  O.litLt L₂ L₁

/-- Non-strict literal ordering `L₁ ⪯ L₂`. -/
@[expose] def litLe (O : SimplificationOrder L) (L₁ L₂ : GroundLiteral L) : Prop :=
  O.litLt L₁ L₂ ∨ L₁ = L₂

/-- Non-strict literal greater-or-equal `L₁ ⪰ L₂`. -/
@[expose] def litGe (O : SimplificationOrder L) (L₁ L₂ : GroundLiteral L) : Prop :=
  O.litLe L₂ L₁

theorem litLt_irrefl (O : SimplificationOrder L) (lit : GroundLiteral L) : ¬ O.litLt lit lit :=
  isDershowitzMannaLT_irrefl (O.litBag lit)

theorem litLt_trans (O : SimplificationOrder L) {L₁ L₂ L₃ : GroundLiteral L}
    (h₁ : O.litLt L₁ L₂) (h₂ : O.litLt L₂ L₃) : O.litLt L₁ L₃ :=
  h₁.trans h₂

theorem litLt_wf (O : SimplificationOrder L) : WellFounded O.litLt :=
  InvImage.wf O.litBag Multiset.wellFounded_isDershowitzMannaLT

theorem litLt_trichotomous (O : SimplificationOrder L) (L₁ L₂ : GroundLiteral L) :
    L₁ = L₂ ∨ O.litLt L₁ L₂ ∨ O.litLt L₂ L₁ := by
  rcases isDershowitzMannaLT_trichotomous (O.litBag L₁) (O.litBag L₂) with heq | hlt | hgt
  · exact Or.inl (O.litBag_injective heq)
  · exact Or.inr (Or.inl hlt)
  · exact Or.inr (Or.inr hgt)

theorem litLt_asymm (O : SimplificationOrder L) {L₁ L₂ : GroundLiteral L}
    (h : O.litLt L₁ L₂) : ¬ O.litLt L₂ L₁ :=
  fun h' ↦ O.litLt_irrefl L₁ (O.litLt_trans h h')

theorem litGt_pos_of_gt_left (O : SimplificationOrder L) {s₁ s₂ t : GroundTerm L}
    (h : O.gt s₁ s₂) : O.litGt (Literal.pos s₁ t) (Literal.pos s₂ t) := by
  change Multiset.IsDershowitzMannaLT (O.litBag (Literal.pos s₂ t)) (O.litBag (Literal.pos s₁ t))
  rw [litBag_pos, litBag_pos]
  have h1 : (⟨s₂⟩ ::ₘ ({⟨t⟩} : Multiset (TermBy O))) = {⟨t⟩} + {⟨s₂⟩} := by
    rw [← Multiset.singleton_add, add_comm]
  have h2 : (⟨s₁⟩ ::ₘ ({⟨t⟩} : Multiset (TermBy O))) = {⟨t⟩} + {⟨s₁⟩} := by
    rw [← Multiset.singleton_add, add_comm]
  rw [h1, h2]
  exact isDershowitzMannaLT_replace_one _ _ _ fun y hy ↦ by
    simp only [Multiset.mem_singleton] at hy; subst hy; exact h

theorem litGt_neg_of_gt_left (O : SimplificationOrder L) {s₁ s₂ t : GroundTerm L}
    (h : O.gt s₁ s₂) : O.litGt (Literal.neg s₁ t) (Literal.neg s₂ t) := by
  classical
  change Multiset.IsDershowitzMannaLT (O.litBag (Literal.neg s₂ t)) (O.litBag (Literal.neg s₁ t))
  rw [litBag_neg, litBag_neg]
  refine ⟨⟨t⟩ ::ₘ {⟨t⟩}, ⟨s₂⟩ ::ₘ {⟨s₂⟩}, ⟨s₁⟩ ::ₘ {⟨s₁⟩}, by simp, ?_, ?_, ?_⟩
  · ext x; simp [Multiset.count_cons, Multiset.count_singleton]; omega
  · ext x; simp [Multiset.count_cons, Multiset.count_singleton]; omega
  · intro y hy
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> exact ⟨⟨s₁⟩, Multiset.mem_cons_self _ _, h⟩

theorem litGt_mkPol_of_gt_left (O : SimplificationOrder L) (pol : Bool) {s₁ s₂ t : GroundTerm L}
    (h : O.gt s₁ s₂) : O.litGt (Literal.mkPol pol s₁ t) (Literal.mkPol pol s₂ t) := by
  cases pol
  · exact O.litGt_neg_of_gt_left h
  · exact O.litGt_pos_of_gt_left h

theorem litGt_of_mem_gt_all (O : SimplificationOrder L) {L₁ L₂ : GroundLiteral L}
    {u : GroundTerm L} (hu : u ∈ L₁.terms) (hgt : ∀ v ∈ L₂.terms, O.gt u v) :
    O.litGt L₁ L₂ := by
  rcases L₁ with ⟨p₁, pol₁⟩
  rcases L₂ with ⟨p₂, pol₂⟩
  induction p₁ using Sym2.ind with | _ s₁ t₁ =>
  induction p₂ using Sym2.ind with | _ s₂ t₂ =>
  have h1 : (⟨u⟩ : TermBy O) ∈ O.litBag ⟨s(s₁, t₁), pol₁⟩ := by
    simp only [Sym2.mem_iff] at hu
    cases pol₁ <;> rcases hu with rfl | rfl <;> simp [litBag]
  have h2 : ∀ y ∈ O.litBag ⟨s(s₂, t₂), pol₂⟩, y < (⟨u⟩ : TermBy O) := by
    intro y hy
    cases pol₂
    · simp only [litBag, Bool.false_eq_true, ↓reduceIte, Multiset.mem_add, Multiset.mem_map,
        Sym2.mem_toMultiset] at hy
      rcases hy with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩ <;> exact hgt v hv
    · simp only [litBag, ↓reduceIte, Multiset.mem_map, Sym2.mem_toMultiset] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      exact hgt v hv
  change Multiset.IsDershowitzMannaLT (O.litBag ⟨s(s₂, t₂), pol₂⟩) (O.litBag ⟨s(s₁, t₁), pol₁⟩)
  exact ⟨0, O.litBag ⟨s(s₂, t₂), pol₂⟩, O.litBag ⟨s(s₁, t₁), pol₁⟩,
    fun h0 ↦ by simp [h0] at h1, by simp, by simp,
    fun y hy ↦ ⟨⟨u⟩, h1, h2 y hy⟩⟩

theorem litGt_neg_pos_of_ge (O : SimplificationOrder L) {s t l r : GroundTerm L}
    (hsl : O.ge s l) (hlr : O.gt l r) :
    O.litGt (Literal.neg s t) (Literal.pos l r) := by
  classical
  change Multiset.IsDershowitzMannaLT (O.litBag (Literal.pos l r)) (O.litBag (Literal.neg s t))
  rw [litBag_pos, litBag_neg]
  rcases hsl with hgt | rfl
  · refine ⟨0, ⟨l⟩ ::ₘ {⟨r⟩}, ⟨s⟩ ::ₘ ⟨t⟩ ::ₘ ⟨s⟩ ::ₘ {⟨t⟩}, by simp, by simp, by simp, ?_⟩
    intro y hy
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ⟨⟨s⟩, Multiset.mem_cons_self _ _, hgt⟩
    · exact ⟨⟨s⟩, Multiset.mem_cons_self _ _, O.trans hgt hlr⟩
  · refine ⟨{⟨s⟩}, {⟨r⟩}, ⟨s⟩ ::ₘ ⟨t⟩ ::ₘ {⟨t⟩}, by simp, ?_, ?_, ?_⟩
    · ext x; simp [Multiset.count_cons, Multiset.count_singleton]
    · ext x; simp [Multiset.count_cons, Multiset.count_singleton]
    · intro y hy
      simp only [Multiset.mem_singleton] at hy; subst hy
      exact ⟨⟨s⟩, Multiset.mem_cons_self _ _, hlr⟩

theorem litGt_pos_neg_eqfac (O : SimplificationOrder L) {s t r : GroundTerm L}
    (hst : O.gt s t) (htr : O.ge t r) :
    O.litGt (Literal.pos s r) (Literal.neg t r) := by
  have hsr : O.gt s r := O.gt_of_gt_of_ge hst htr
  exact O.litGt_of_mem_gt_all (u := s) (by simp) fun v hv ↦ by
    simp only [Literal.neg_terms, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact hst
    · exact hsr

theorem term_le_of_litLe_pos (O : SimplificationOrder L) {L₁ : GroundLiteral L}
    {s t u : GroundTerm L} (hst : O.gt s t) (hle : O.litLe L₁ (Literal.pos s t))
    (hu : u ∈ L₁.terms) : O.ge s u := by
  by_contra hnot
  have hus : O.gt u s := O.not_ge_iff_gt.mp hnot
  have hgt : O.litGt L₁ (Literal.pos s t) :=
    O.litGt_of_mem_gt_all hu fun v hv ↦ by
      simp only [Literal.pos_terms, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · exact hus
      · exact O.trans hus hst
  rcases hle with hlt | rfl
  · exact O.litLt_asymm hlt hgt
  · exact O.litLt_irrefl _ hgt

theorem term_lt_of_neg_litLe_pos (O : SimplificationOrder L) {u v s t : GroundTerm L}
    (hst : O.gt s t) (hle : O.litLe (Literal.neg u v) (Literal.pos s t)) :
    O.gt s u ∧ O.gt s v := by
  have hge_u : O.ge s u := O.term_le_of_litLe_pos hst hle (by simp)
  have hge_v : O.ge s v := O.term_le_of_litLe_pos hst hle (by simp)
  constructor
  · rcases hge_u with h | rfl
    · exact h
    · have hgt := O.litGt_neg_pos_of_ge (t := v) (O.ge_refl s) hst
      rcases hle with hlt | heq
      · exact absurd hgt (O.litLt_asymm hlt)
      · exact absurd heq (Literal.neg_ne_pos _ _ _ _)
  · rcases hge_v with h | rfl
    · exact h
    · rw [Literal.neg_comm] at hle
      have hgt := O.litGt_neg_pos_of_ge (t := u) (O.ge_refl s) hst
      rcases hle with hlt | heq
      · exact absurd hgt (O.litLt_asymm hlt)
      · exact absurd heq (Literal.neg_ne_pos _ _ _ _)

theorem pos_right_le_of_litLe_pos (O : SimplificationOrder L) {s t r : GroundTerm L}
    (hle : O.litLe (Literal.pos s r) (Literal.pos s t)) : O.ge t r := by
  by_contra hnot
  have hrt : O.gt r t := O.not_ge_iff_gt.mp hnot
  rw [Literal.pos_comm s r, Literal.pos_comm s t] at hle
  have hgt := O.litGt_pos_of_gt_left (t := s) hrt
  rcases hle with hlt | heq
  · exact O.litLt_asymm hlt hgt
  · exact O.litLt_irrefl _ (heq ▸ hgt)

theorem pos_right_lt_of_litLt_pos (O : SimplificationOrder L) {s t r : GroundTerm L}
    (hlt : O.litLt (Literal.pos s r) (Literal.pos s t)) : O.gt t r := by
  have hge := O.pos_right_le_of_litLe_pos (Or.inl hlt)
  rcases hge with h | rfl
  · exact h
  · exact absurd hlt (O.litLt_irrefl _)

/-! ### Wrapper type equipping `GroundLiteral L` with `LinearOrder` and `WellFoundedLT` -/

/-- Wrapper type carrying the linear order induced by `O.litLt`. -/
@[ext] structure LitBy (O : SimplificationOrder L) where
  /-- The underlying ground literal. -/
  val : GroundLiteral L

noncomputable instance instLinearOrderLitBy (O : SimplificationOrder L) :
    LinearOrder (LitBy O) := by
  classical
  exact
    { le := fun a b ↦ O.litLe a.val b.val
      lt := fun a b ↦ O.litLt a.val b.val
      le_refl := fun _ ↦ Or.inr rfl
      le_trans := fun _ _ _ h₁ h₂ ↦ by
        rcases h₁ with h₁ | h₁
        · rcases h₂ with h₂ | h₂
          · exact Or.inl (O.litLt_trans h₁ h₂)
          · exact Or.inl (h₂ ▸ h₁)
        · exact h₁ ▸ h₂
      lt_iff_le_not_ge := fun a b ↦ by
        constructor
        · intro h
          refine ⟨Or.inl h, fun hba ↦ ?_⟩
          rcases hba with hgt | heq
          · exact O.litLt_asymm h hgt
          · exact O.litLt_irrefl _ (heq ▸ h)
        · rintro ⟨h | heq, hnot⟩
          · exact h
          · exact absurd (heq ▸ Or.inr rfl) hnot
      le_antisymm := fun a b h₁ h₂ ↦ by
        rcases h₁ with hlt | heq
        · rcases h₂ with hgt | heq'
          · exact absurd hgt (O.litLt_asymm hlt)
          · exact LitBy.ext heq'.symm
        · exact LitBy.ext heq
      le_total := fun a b ↦ by
        rcases O.litLt_trichotomous a.val b.val with heq | hlt | hgt
        · exact Or.inl (Or.inr heq)
        · exact Or.inl (Or.inl hlt)
        · exact Or.inr (Or.inl hgt)
      toDecidableLE := fun _ _ ↦ Classical.dec _ }

instance instWellFoundedLTLitBy (O : SimplificationOrder L) : WellFoundedLT (LitBy O) := by
  exact ⟨(Subrelation.wf (q := (· < ·)) (r := InvImage O.litLt LitBy.val)
    (fun {a b} hab ↦ hab) (InvImage.wf LitBy.val O.litLt_wf)).apply⟩

/-! ### Bag extension on ground clauses -/

/-- Multiset view of a ground clause over `LitBy O`. -/
def clauseBag (O : SimplificationOrder L) (C : GroundClause L) : Multiset (LitBy O) :=
  C.map LitBy.mk

theorem clauseBag_injective (O : SimplificationOrder L) : Function.Injective O.clauseBag := by
  intro C₁ C₂ h
  have := congrArg (Multiset.map LitBy.val) h
  simpa [clauseBag] using this

/-- Strict clause ordering `C ≺ D` induced by the bag extension of `O.litLt`. -/
def clauseLt (O : SimplificationOrder L) (C D : GroundClause L) : Prop :=
  Multiset.IsDershowitzMannaLT (O.clauseBag C) (O.clauseBag D)

/-- Strict clause greater-than `C ≻ D`. -/
@[expose] def clauseGt (O : SimplificationOrder L) (C D : GroundClause L) : Prop :=
  O.clauseLt D C

/-- Non-strict clause ordering `C ⪯ D`. -/
@[expose] def clauseLe (O : SimplificationOrder L) (C D : GroundClause L) : Prop :=
  O.clauseLt C D ∨ C = D

/-- Non-strict clause greater-or-equal `C ⪰ D`. -/
@[expose] def clauseGe (O : SimplificationOrder L) (C D : GroundClause L) : Prop :=
  O.clauseLe D C

theorem clauseLt_irrefl (O : SimplificationOrder L) (C : GroundClause L) : ¬ O.clauseLt C C :=
  isDershowitzMannaLT_irrefl (O.clauseBag C)

theorem clauseLt_trans (O : SimplificationOrder L) {C₁ C₂ C₃ : GroundClause L}
    (h₁ : O.clauseLt C₁ C₂) (h₂ : O.clauseLt C₂ C₃) : O.clauseLt C₁ C₃ :=
  h₁.trans h₂

theorem clauseLt_wf (O : SimplificationOrder L) : WellFounded O.clauseLt :=
  InvImage.wf O.clauseBag Multiset.wellFounded_isDershowitzMannaLT

theorem clauseLt_trichotomous (O : SimplificationOrder L) (C D : GroundClause L) :
    C = D ∨ O.clauseLt C D ∨ O.clauseLt D C := by
  rcases isDershowitzMannaLT_trichotomous (O.clauseBag C) (O.clauseBag D) with heq | hlt | hgt
  · exact Or.inl (O.clauseBag_injective heq)
  · exact Or.inr (Or.inl hlt)
  · exact Or.inr (Or.inr hgt)

theorem clauseLt_asymm (O : SimplificationOrder L) {C D : GroundClause L}
    (h : O.clauseLt C D) : ¬ O.clauseLt D C :=
  fun h' ↦ O.clauseLt_irrefl C (O.clauseLt_trans h h')

theorem clauseGe_refl (O : SimplificationOrder L) (C : GroundClause L) : O.clauseGe C C :=
  Or.inr rfl

theorem clauseGe_trans (O : SimplificationOrder L) {C₁ C₂ C₃ : GroundClause L}
    (h₁ : O.clauseGe C₁ C₂) (h₂ : O.clauseGe C₂ C₃) : O.clauseGe C₁ C₃ := by
  rcases h₁ with h₁ | rfl
  · rcases h₂ with h₂ | rfl
    · exact Or.inl (O.clauseLt_trans h₂ h₁)
    · exact Or.inl h₁
  · exact h₂

theorem clauseGt_of_gt_of_ge (O : SimplificationOrder L) {C₁ C₂ C₃ : GroundClause L}
    (h₁ : O.clauseGt C₁ C₂) (h₂ : O.clauseGe C₂ C₃) : O.clauseGt C₁ C₃ := by
  rcases h₂ with h₂ | rfl
  · exact O.clauseLt_trans h₂ h₁
  · exact h₁

theorem clauseGt_of_ge_of_gt (O : SimplificationOrder L) {C₁ C₂ C₃ : GroundClause L}
    (h₁ : O.clauseGe C₁ C₂) (h₂ : O.clauseGt C₂ C₃) : O.clauseGt C₁ C₃ := by
  rcases h₁ with h₁ | rfl
  · exact O.clauseLt_trans h₂ h₁
  · exact h₂

theorem clauseGt_replace_lit (O : SimplificationOrder L) (L₁ : GroundLiteral L)
    (M C : GroundClause L) (hM : ∀ L' ∈ M, O.litGt L₁ L') :
    O.clauseGt (L₁ ::ₘ C) (M + C) := by
  change Multiset.IsDershowitzMannaLT (O.clauseBag (M + C)) (O.clauseBag (L₁ ::ₘ C))
  have h1 : O.clauseBag (M + C) = O.clauseBag C + O.clauseBag M := by
    simp [clauseBag, add_comm]
  have h2 : O.clauseBag (L₁ ::ₘ C) = O.clauseBag C + {⟨L₁⟩} := by
    rw [clauseBag, Multiset.map_cons, ← Multiset.singleton_add, add_comm]
    rfl
  rw [h1, h2]
  apply isDershowitzMannaLT_replace_one
  intro y hy
  simp only [clauseBag, Multiset.mem_map] at hy
  obtain ⟨L', hL', rfl⟩ := hy
  exact hM L' hL'

theorem clauseGt_cons_self (O : SimplificationOrder L) (L₁ : GroundLiteral L)
    (C : GroundClause L) : O.clauseGt (L₁ ::ₘ C) C := by
  simpa using O.clauseGt_replace_lit L₁ 0 C (by simp)

theorem clauseGt_cons_of_litGt (O : SimplificationOrder L) {L₁ L₂ : GroundLiteral L}
    (C : GroundClause L) (h : O.litGt L₁ L₂) :
    O.clauseGt (L₁ ::ₘ C) (L₂ ::ₘ C) := by
  simpa using O.clauseGt_replace_lit L₁ {L₂} C (by simpa)

theorem clauseGt_of_mem_litGt (O : SimplificationOrder L) {C D : GroundClause L}
    {L₁ : GroundLiteral L} (hL₁ : L₁ ∈ C) (hD : ∀ L' ∈ D, O.litGt L₁ L') :
    O.clauseGt C D := by
  change Multiset.IsDershowitzMannaLT (O.clauseBag D) (O.clauseBag C)
  have hmem : (⟨L₁⟩ : LitBy O) ∈ O.clauseBag C :=
    Multiset.mem_map_of_mem LitBy.mk hL₁
  refine ⟨0, O.clauseBag D, O.clauseBag C,
    fun h0 ↦ by simp [h0] at hmem,
    by simp, by simp, fun y hy ↦ ?_⟩
  simp only [clauseBag, Multiset.mem_map] at hy
  obtain ⟨L', hL', rfl⟩ := hy
  exact ⟨⟨L₁⟩, hmem, hD L' hL'⟩

theorem clauseGe_add_left (O : SimplificationOrder L) {C₁ C₂ : GroundClause L}
    (K : GroundClause L) (h : O.clauseGe C₁ C₂) :
    O.clauseGe (K + C₁) (K + C₂) := by
  rcases h with hlt | rfl
  · left
    change Multiset.IsDershowitzMannaLT (O.clauseBag (K + C₂)) (O.clauseBag (K + C₁))
    simp only [clauseBag, Multiset.map_add]
    exact isDershowitzMannaLT_add_left _ hlt
  · exact Or.inr rfl

theorem clauseGt_add_left (O : SimplificationOrder L) {C₁ C₂ : GroundClause L}
    (K : GroundClause L) (h : O.clauseGt C₁ C₂) :
    O.clauseGt (K + C₁) (K + C₂) := by
  change Multiset.IsDershowitzMannaLT (O.clauseBag (K + C₂)) (O.clauseBag (K + C₁))
  simp only [clauseBag, Multiset.map_add]
  exact isDershowitzMannaLT_add_left _ h

/-- Replacing a variable's ground image with a strictly smaller term lowers the clause strictly. -/
theorem clauseGt_subst_of_var_lt (O : SimplificationOrder L) {α : Type w} [DecidableEq α]
    (C : Clause L α) {θ₁ θ₂ : α → GroundTerm L}
    (hge : ∀ x, O.ge (θ₁ x) (θ₂ x)) {x₀ : α} (hx₀ : x₀ ∈ Clause.varFinset C)
    (hgt : O.gt (θ₁ x₀) (θ₂ x₀)) :
    O.clauseGt (Clause.subst θ₁ C) (Clause.subst θ₂ C) := by
  have hlit_ge : ∀ lit : Literal L α, O.litGe (lit.subst θ₁) (lit.subst θ₂) := by
    rintro ⟨p, pol⟩
    induction p using Sym2.ind with | _ s t =>
    have hs := O.subst_ge_of_pointwise_ge s hge
    have ht := O.subst_ge_of_pointwise_ge t hge
    change O.litGe (Literal.mkPol pol (s.subst θ₁) (t.subst θ₁))
      (Literal.mkPol pol (s.subst θ₂) (t.subst θ₂))
    rcases hs with hsgt | hseq
    · rcases ht with htgt | hteq
      · have h1 := O.litGt_mkPol_of_gt_left pol (t := t.subst θ₁) hsgt
        have h2 : O.litGt (Literal.mkPol pol (s.subst θ₂) (t.subst θ₁))
            (Literal.mkPol pol (s.subst θ₂) (t.subst θ₂)) := by
          rw [Literal.mkPol_comm pol (s.subst θ₂), Literal.mkPol_comm pol (s.subst θ₂)]
          exact O.litGt_mkPol_of_gt_left pol htgt
        exact Or.inl (O.litLt_trans h2 h1)
      · rw [hteq]; exact Or.inl (O.litGt_mkPol_of_gt_left pol hsgt)
    · rw [hseq]
      rcases ht with htgt | hteq
      · left
        rw [Literal.mkPol_comm pol (s.subst θ₂), Literal.mkPol_comm pol (s.subst θ₂)]
        exact O.litGt_mkPol_of_gt_left pol htgt
      · rw [hteq]; exact Or.inr rfl
  have hlit_gt : ∀ lit : Literal L α, x₀ ∈ lit.varFinset →
      O.litGt (lit.subst θ₁) (lit.subst θ₂) := by
    rintro ⟨p, pol⟩ hx
    induction p using Sym2.ind with | _ s t =>
    change x₀ ∈ (Literal.mkPol pol s t).varFinset at hx
    rw [Literal.varFinset_mkPol, Finset.mem_union] at hx
    change O.litGt (Literal.mkPol pol (s.subst θ₁) (t.subst θ₁))
      (Literal.mkPol pol (s.subst θ₂) (t.subst θ₂))
    rcases hx with hxs | hxt
    · have hsgt := O.subst_gt_of_var_gt s hge hxs hgt
      have ht := O.subst_ge_of_pointwise_ge t hge
      rcases ht with htgt | hteq
      · have h1 := O.litGt_mkPol_of_gt_left pol (t := t.subst θ₁) hsgt
        have h2 : O.litGt (Literal.mkPol pol (s.subst θ₂) (t.subst θ₁))
            (Literal.mkPol pol (s.subst θ₂) (t.subst θ₂)) := by
          rw [Literal.mkPol_comm pol (s.subst θ₂), Literal.mkPol_comm pol (s.subst θ₂)]
          exact O.litGt_mkPol_of_gt_left pol htgt
        exact O.litLt_trans h2 h1
      · rw [hteq]; exact O.litGt_mkPol_of_gt_left pol hsgt
    · have htgt := O.subst_gt_of_var_gt t hge hxt hgt
      have hs := O.subst_ge_of_pointwise_ge s hge
      rcases hs with hsgt | hseq
      · have h1 := O.litGt_mkPol_of_gt_left pol (t := t.subst θ₁) hsgt
        have h2 : O.litGt (Literal.mkPol pol (s.subst θ₂) (t.subst θ₁))
            (Literal.mkPol pol (s.subst θ₂) (t.subst θ₂)) := by
          rw [Literal.mkPol_comm pol (s.subst θ₂), Literal.mkPol_comm pol (s.subst θ₂)]
          exact O.litGt_mkPol_of_gt_left pol htgt
        exact O.litLt_trans h2 h1
      · rw [hseq, Literal.mkPol_comm pol (s.subst θ₂), Literal.mkPol_comm pol (s.subst θ₂)]
        exact O.litGt_mkPol_of_gt_left pol htgt
  have hge_clause : ∀ D : Clause L α, O.clauseGe (Clause.subst θ₁ D) (Clause.subst θ₂ D) := by
    intro D
    induction D using Multiset.induction_on with
    | empty => exact O.clauseGe_refl 0
    | cons lit D ih =>
      simp only [Clause.subst_cons]
      have h1 : O.clauseGe (lit.subst θ₁ ::ₘ Clause.subst θ₁ D)
          (lit.subst θ₁ ::ₘ Clause.subst θ₂ D) := by
        simpa [Multiset.singleton_add] using O.clauseGe_add_left {lit.subst θ₁} ih
      have h2 : O.clauseGe (lit.subst θ₁ ::ₘ Clause.subst θ₂ D)
          (lit.subst θ₂ ::ₘ Clause.subst θ₂ D) := by
        rcases hlit_ge lit with hlt | heq
        · exact Or.inl (O.clauseGt_cons_of_litGt _ hlt)
        · rw [heq]; exact O.clauseGe_refl _
      exact O.clauseGe_trans h1 h2
  obtain ⟨lit, hlit, hxlit⟩ := Clause.mem_varFinset_iff.mp hx₀
  obtain ⟨C', rfl⟩ := Multiset.exists_cons_of_mem hlit
  simp only [Clause.subst_cons]
  have h1 : O.clauseGe (lit.subst θ₁ ::ₘ Clause.subst θ₁ C')
      (lit.subst θ₁ ::ₘ Clause.subst θ₂ C') := by
    simpa [Multiset.singleton_add] using O.clauseGe_add_left {lit.subst θ₁} (hge_clause C')
  have h2 : O.clauseGt (lit.subst θ₁ ::ₘ Clause.subst θ₂ C')
      (lit.subst θ₂ ::ₘ Clause.subst θ₂ C') :=
    O.clauseGt_cons_of_litGt _ (hlit_gt lit hxlit)
  exact O.clauseGt_of_ge_of_gt h1 h2

/-- A literal `L` is maximal in a ground clause `C` if `L ∈ C` and no literal of `C` is strictly
greater than `L`. -/
@[expose] def IsMaximalLit (O : SimplificationOrder L) (lit : GroundLiteral L)
    (C : GroundClause L) : Prop :=
  lit ∈ C ∧ ∀ L' ∈ C, ¬ O.litGt L' lit

/-- A literal `L` is strictly maximal in `L ::ₘ C` if every literal in `C` is strictly smaller. -/
@[expose] def IsStrictlyMaximalIn (O : SimplificationOrder L) (lit : GroundLiteral L)
    (C : GroundClause L) : Prop :=
  ∀ L' ∈ C, O.litGt lit L'

theorem exists_maximalLit_of_ne_zero (O : SimplificationOrder L) {C : GroundClause L}
    (hC : C ≠ 0) : ∃ lit, O.IsMaximalLit lit C := by
  classical
  have hne : (O.clauseBag C).toFinset.Nonempty := by
    obtain ⟨lit, hlit⟩ := Multiset.exists_mem_of_ne_zero hC
    exact ⟨⟨lit⟩, Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem LitBy.mk hlit)⟩
  let m := (O.clauseBag C).toFinset.max' hne
  have hm_mem : m ∈ O.clauseBag C :=
    Multiset.mem_toFinset.mp (Finset.max'_mem (O.clauseBag C).toFinset hne)
  simp only [clauseBag, Multiset.mem_map] at hm_mem
  obtain ⟨lit, hlit, hml⟩ := hm_mem
  refine ⟨lit, hlit, fun L' hL' hgt ↦ ?_⟩
  have hle : (⟨L'⟩ : LitBy O) ≤ m :=
    Finset.le_max' (O.clauseBag C).toFinset ⟨L'⟩
      (Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem LitBy.mk hL'))
  rw [← hml] at hle
  rcases hle with hlt | heq
  · exact O.litLt_asymm hgt hlt
  · have heq' : L' = lit := heq
    exact O.litLt_irrefl _ (heq' ▸ hgt)

end SimplificationOrder

end Papers.arxiv_2505_22213

end
