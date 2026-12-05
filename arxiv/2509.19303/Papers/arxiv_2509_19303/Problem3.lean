module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Bajnok, "Report on the 63rd Annual
   International Mathematical Olympiad", arXiv:2509.19303 (v1),
   https://arxiv.org/abs/2509.19303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# IMO 2022 Problem 3

Formalization of IMO 2022 Problem 3 (proposed by the United States of America) and its solution
from Béla Bajnok's report on the 63rd International Mathematical Olympiad (`arXiv:2509.19303v1`).

Given a positive integer `k` and a finite set `S` of odd primes, there is at most one way (up to
rotation and reflection) to arrange the elements of `S` around a circle such that the product of
any two adjacent elements has the form `x ^ 2 + x + k` for some positive integer `x`.

Following Bajnok's proof, we introduce the strengthened `k`-friend relation allowing `x = 0`
(`IsKFriend`), prove that any prime `p` has at most two `k`-friends smaller than `p` and that any
two distinct `k`-friends of `p` smaller than `p` are `k`-friends with each other, deduce the
uniqueness theorem for `k`-friend arrangements (`imo2022_p3_general`) by induction on `S.card`,
and conclude `imo2022_p3`.

## Main declarations

- `Papers.arxiv_2509_19303.IsPosKFriend`: positive `k`-friend relation (`0 < x`).
- `Papers.arxiv_2509_19303.IsKFriend`: Bajnok's strengthened `k`-friend relation (`x : ℕ`).
- `Papers.arxiv_2509_19303.not_three_kFriends_lt`: a prime `p` has at most two `k`-friends `< p`.
- `Papers.arxiv_2509_19303.kFriend_of_kFriend_lt`: two distinct `k`-friends `< p` of a prime `p`
  are `k`-friends with each other.
- `Papers.arxiv_2509_19303.CircularArrangement`: circular placements `Fin S.card ≃ S` modulo
  dihedral symmetry.
- `Papers.arxiv_2509_19303.IsValidArrangement`: neighbor validity for `IsPosKFriend k`.
- `Papers.arxiv_2509_19303.imo2022_p3_general`: uniqueness for `IsKFriend k` arrangements.
- `Papers.arxiv_2509_19303.imo2022_p3`: uniqueness for `IsPosKFriend k` arrangements.
-/

public section

namespace Papers.arxiv_2509_19303

/-! ### `k`-Friend Relations -/

/-- Two natural numbers `p` and `q` are positive `k`-friends if `p * q = x ^ 2 + x + k` for some
positive integer `x`. -/
def IsPosKFriend (k p q : ℕ) : Prop :=
  ∃ x : ℕ, 0 < x ∧ p * q = x ^ 2 + x + k

/-- Unfolding lemma for `IsPosKFriend`. -/
theorem isPosKFriend_def (k p q : ℕ) :
    IsPosKFriend k p q ↔ ∃ x : ℕ, 0 < x ∧ p * q = x ^ 2 + x + k :=
  Iff.rfl

/-- Two natural numbers `p` and `q` are `k`-friends (in Bajnok's strengthened sense) if
`p * q = x ^ 2 + x + k` for some nonnegative integer `x`. -/
def IsKFriend (k p q : ℕ) : Prop :=
  ∃ x : ℕ, p * q = x ^ 2 + x + k

/-- Unfolding lemma for `IsKFriend`. -/
theorem isKFriend_def (k p q : ℕ) :
    IsKFriend k p q ↔ ∃ x : ℕ, p * q = x ^ 2 + x + k :=
  Iff.rfl

/-- Every positive `k`-friend pair is a `k`-friend pair. -/
theorem IsPosKFriend.isKFriend {k p q : ℕ} (h : IsPosKFriend k p q) : IsKFriend k p q :=
  ⟨h.choose, h.choose_spec.2⟩

/-- `IsPosKFriend k` is symmetric. -/
theorem isPosKFriend_comm (k p q : ℕ) : IsPosKFriend k p q ↔ IsPosKFriend k q p := by
  simp only [IsPosKFriend, mul_comm p q]

/-- `IsKFriend k` is symmetric. -/
theorem isKFriend_comm (k p q : ℕ) : IsKFriend k p q ↔ IsKFriend k q p := by
  simp only [IsKFriend, mul_comm p q]

/-- Symmetry of `IsPosKFriend k`. -/
theorem isPosKFriend_symm (k : ℕ) {p q : ℕ} (h : IsPosKFriend k p q) :
    IsPosKFriend k q p :=
  (isPosKFriend_comm k p q).mp h

/-- Symmetry of `IsKFriend k`. -/
theorem isKFriend_symm (k : ℕ) {p q : ℕ} (h : IsKFriend k p q) :
    IsKFriend k q p :=
  (isKFriend_comm k p q).mp h

/-! ### Arithmetic Lemmas on `k`-Friends -/

private lemma lt_of_mul_eq_sq_add_add {k p q x : ℕ} (hq : q < p)
    (h : p * q = x ^ 2 + x + k) : x < p := by
  by_contra! hpx
  have h1 : p * p ≤ x ^ 2 + x + k := by nlinarith
  have h2 : p * q < p * p := Nat.mul_lt_mul_of_pos_left hq (by omega)
  omega

private lemma add_add_one_eq_of_kFriend {k p q r x y : ℕ} (hp : p.Prime)
    (hq : q < p) (hr : r < q)
    (hx : p * q = x ^ 2 + x + k) (hy : p * r = y ^ 2 + y + k) :
    x + y + 1 = p := by
  have hx_lt : x < p := lt_of_mul_eq_sq_add_add hq hx
  have hy_lt : y < p := lt_of_mul_eq_sq_add_add (hr.trans hq) hy
  have hyx : y < x := by
    by_contra! hxy
    have h1 : x ^ 2 + x + k ≤ y ^ 2 + y + k := by nlinarith
    have h2 : p * r < p * q := Nat.mul_lt_mul_of_pos_left hr hp.pos
    omega
  have hmul : (x - y) * (x + y + 1) = p * (q - r) := by
    zify [hr.le, hyx.le]
    have hx' : (p : ℤ) * q = x ^ 2 + x + k := by exact_mod_cast hx
    have hy' : (p : ℤ) * r = y ^ 2 + y + k := by exact_mod_cast hy
    calc ((x : ℤ) - y) * (x + y + 1)
        = (x ^ 2 + x + k) - (y ^ 2 + y + k) := by ring
      _ = p * q - p * r := by rw [← hx', ← hy']
      _ = p * (q - r) := by ring
  have hdvd : p ∣ (x - y) * (x + y + 1) := ⟨q - r, hmul⟩
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · have hpos : 0 < x - y := Nat.sub_pos_of_lt hyx
    have hle : p ≤ x - y := Nat.le_of_dvd hpos h1
    omega
  · rcases h2 with ⟨t, ht⟩
    have ht0 : 0 < t := by
      by_contra! ht0
      have : t = 0 := by omega
      simp [this] at ht
    have hlt2 : t < 2 := by
      have hsum : x + y + 1 < p * 2 := by omega
      rw [ht] at hsum
      exact Nat.lt_of_mul_lt_mul_left hsum
    have ht1 : t = 1 := by omega
    rw [ht1, mul_one] at ht
    exact ht

private lemma not_three_kFriends_lt_ordered {k p q r s : ℕ} (hp : p.Prime)
    (hq : q < p) (hr : r < q) (hs : s < r)
    (hpq : IsKFriend k p q) (hpr : IsKFriend k p r) (hps : IsKFriend k p s) : False := by
  rcases hpq with ⟨x, hx⟩
  rcases hpr with ⟨y, hy⟩
  rcases hps with ⟨z, hz⟩
  have hxy : x + y + 1 = p := add_add_one_eq_of_kFriend hp hq hr hx hy
  have hxz : x + z + 1 = p := add_add_one_eq_of_kFriend hp hq (hs.trans hr) hx hz
  have hyz : y = z := by omega
  have hpr_eq : p * r = p * s := by rw [hy, hz, hyz]
  have hrs : r = s := Nat.eq_of_mul_eq_mul_left hp.pos hpr_eq
  omega

/-- A prime `p` cannot have three pairwise distinct `k`-friends smaller than `p`. -/
theorem not_three_kFriends_lt (k p q r s : ℕ) (hp : p.Prime)
    (hq : q < p) (hr : r < p) (hs : s < p)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hpq : IsKFriend k p q) (hpr : IsKFriend k p r) (hps : IsKFriend k p s) : False := by
  wlog hqr' : r < q generalizing q r
  · exact this r q hr hq hqr.symm hrs hqs hpr hpq (lt_of_le_of_ne (le_of_not_gt hqr') hqr)
  rcases lt_trichotomy s r with hsr | rfl | hrs'
  · exact not_three_kFriends_lt_ordered hp hq hqr' hsr hpq hpr hps
  · exact hrs rfl
  · rcases lt_trichotomy s q with hsq | rfl | hqs'
    · exact not_three_kFriends_lt_ordered hp hq hsq hrs' hpq hps hpr
    · exact hqs rfl
    · exact not_three_kFriends_lt_ordered hp hs hqs' hqr' hps hpq hpr

/-- Any finite set of `k`-friends of a prime `p` that are smaller than `p` has cardinality at most
two. -/
theorem card_le_two_of_forall_kFriend_lt (k p : ℕ) (hp : p.Prime) (T : Finset ℕ)
    (hT : ∀ q ∈ T, q < p ∧ IsKFriend k p q) : T.card ≤ 2 := by
  by_contra! h
  obtain ⟨q, hq, r, hr, s, hs, hqr, hqs, hrs⟩ := Finset.two_lt_card.mp h
  exact not_three_kFriends_lt k p q r s hp (hT q hq).1 (hT r hr).1 (hT s hs).1
    hqr hqs hrs (hT q hq).2 (hT r hr).2 (hT s hs).2

/-- If `a` and `b` are two distinct `k`-friends of a prime `p` smaller than `p`, then any
`k`-friend `x < p` of `p` equals `a` or `b`. -/
theorem eq_or_eq_of_kFriend_lt {k p a b x : ℕ} (hp : p.Prime)
    (ha : a < p) (hb : b < p) (hx : x < p) (hab : a ≠ b)
    (hpa : IsKFriend k p a) (hpb : IsKFriend k p b) (hpx : IsKFriend k p x) :
    x = a ∨ x = b := by
  by_contra! h
  exact not_three_kFriends_lt k p a b x hp ha hb hx hab h.1.symm h.2.symm hpa hpb hpx

private lemma kFriend_of_kFriend_lt_ordered {k p q r : ℕ} (hp : p.Prime)
    (hq : q < p) (hr : r < q)
    (hpq : IsKFriend k p q) (hpr : IsKFriend k p r) : IsKFriend k q r := by
  rcases hpq with ⟨x, hx⟩
  rcases hpr with ⟨y, hy⟩
  have hxy : x + y + 1 = p := add_add_one_eq_of_kFriend hp hq hr hx hy
  have hyx : y < x := by
    by_contra! h
    have h1 : x ^ 2 + x + k ≤ y ^ 2 + y + k := by nlinarith
    have h2 : p * r < p * q := Nat.mul_lt_mul_of_pos_left hr hp.pos
    omega
  have hqr_eq : q - r = x - y := by
    have hmul : p * (q - r) = p * (x - y) := by
      zify [hr.le, hyx.le]
      have hx' : (p : ℤ) * q = x ^ 2 + x + k := by exact_mod_cast hx
      have hy' : (p : ℤ) * r = y ^ 2 + y + k := by exact_mod_cast hy
      have hxy' : (x : ℤ) + y + 1 = p := by exact_mod_cast hxy
      calc (p : ℤ) * (q - r)
          = p * q - p * r := by ring
        _ = (x ^ 2 + x + k) - (y ^ 2 + y + k) := by rw [hx', hy']
        _ = (x - y) * (x + y + 1) := by ring
        _ = (x - y) * p := by rw [hxy']
        _ = p * (x - y) := by ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos hmul
  have hquad : (q : ℤ) * r = (x - q : ℤ) ^ 2 + (x - q) + k := by
    zify [hr.le, hyx.le] at hqr_eq
    have hx' : (p : ℤ) * q = x ^ 2 + x + k := by exact_mod_cast hx
    have hxy' : (x : ℤ) + y + 1 = p := by exact_mod_cast hxy
    have hy_eq : (y : ℤ) = x - (q - r) := by linarith
    have hp_eq : (p : ℤ) = 2 * x - q + r + 1 := by linarith
    calc (q : ℤ) * r
        = q * (2 * x - q + r + 1) - 2 * q * x + q ^ 2 - q := by ring
      _ = q * p - 2 * q * x + q ^ 2 - q := by rw [← hp_eq]
      _ = p * q - 2 * q * x + q ^ 2 - q := by ring
      _ = (x ^ 2 + x + k) - 2 * q * x + q ^ 2 - q := by rw [hx']
      _ = (x - q : ℤ) ^ 2 + (x - q) + k := by ring
  by_cases hqx : q ≤ x
  · refine ⟨x - q, ?_⟩
    zify [hqx]
    exact hquad
  · have hxq : x < q := Nat.lt_of_not_ge hqx
    refine ⟨q - x - 1, ?_⟩
    have h1 : 1 ≤ q - x := Nat.sub_pos_of_lt hxq
    zify [h1, hxq.le]
    calc (q : ℤ) * r
        = (x - q : ℤ) ^ 2 + (x - q) + k := hquad
      _ = ((q : ℤ) - x - 1) ^ 2 + ((q : ℤ) - x - 1) + k := by ring

/-- If a prime `p` has two distinct `k`-friends `q < p` and `r < p`, then `q` and `r` are
`k`-friends with each other. -/
theorem kFriend_of_kFriend_lt (k p q r : ℕ) (hp : p.Prime)
    (hq : q < p) (hr : r < p) (hqr : q ≠ r)
    (hpq : IsKFriend k p q) (hpr : IsKFriend k p r) : IsKFriend k q r := by
  rcases lt_or_gt_of_ne hqr with hrq | hqr'
  · exact (isKFriend_comm k q r).mpr (kFriend_of_kFriend_lt_ordered hp hr hrq hpr hpq)
  · exact kFriend_of_kFriend_lt_ordered hp hq hqr' hpq hpr

/-! ### Circular Arrangements and Dihedral Symmetry -/

/-- Two bijections `Fin S.card ≃ S` are dihedral-equivalent if one is obtained from the other by a
cyclic rotation or reflection (including equality in the degenerate empty case). -/
def DihedralEquiv {S : Finset ℕ} (e₁ e₂ : Fin S.card ≃ S) : Prop :=
  e₁ = e₂ ∨
    (∃ r : Fin S.card, ∀ i, e₂ i = e₁ (i + r)) ∨
    (∃ r : Fin S.card, ∀ i, e₂ i = e₁ (r - i))

/-- Unfolding lemma for `DihedralEquiv`. -/
theorem dihedralEquiv_def {S : Finset ℕ} (e₁ e₂ : Fin S.card ≃ S) :
    DihedralEquiv e₁ e₂ ↔
      e₁ = e₂ ∨
        (∃ r : Fin S.card, ∀ i, e₂ i = e₁ (i + r)) ∨
        (∃ r : Fin S.card, ∀ i, e₂ i = e₁ (r - i)) :=
  Iff.rfl

/-- When `0 < S.card`, `DihedralEquiv` coincides with the rotation-or-reflection disjunction. -/
theorem dihedralEquiv_iff_of_pos {S : Finset ℕ} (hS : 0 < S.card)
    (e₁ e₂ : Fin S.card ≃ S) :
    DihedralEquiv e₁ e₂ ↔
      (∃ r : Fin S.card, ∀ i, e₂ i = e₁ (i + r)) ∨
      (∃ r : Fin S.card, ∀ i, e₂ i = e₁ (r - i)) := by
  constructor
  · rintro (rfl | h)
    · refine Or.inl ⟨⟨0, hS⟩, fun i => congrArg e₁ ?_⟩
      ext
      change i.1 = (i.1 + 0) % S.card
      rw [add_zero, Nat.mod_eq_of_lt i.isLt]
    · exact h
  · exact Or.inr

private lemma dihedralEquiv_refl {S : Finset ℕ} (e : Fin S.card ≃ S) :
    DihedralEquiv e e :=
  Or.inl rfl

private lemma dihedralEquiv_symm {S : Finset ℕ} {e₁ e₂ : Fin S.card ≃ S}
    (h : DihedralEquiv e₁ e₂) : DihedralEquiv e₂ e₁ := by
  rcases h with rfl | ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl rfl
  · let _ : NeZero S.card := ⟨r.pos.ne'⟩
    refine Or.inr (Or.inl ⟨-r, fun i => ?_⟩)
    rw [hr (i + -r), add_assoc, neg_add_cancel, add_zero]
  · let _ : NeZero S.card := ⟨r.pos.ne'⟩
    refine Or.inr (Or.inr ⟨r, fun i => ?_⟩)
    rw [hr (r - i), sub_sub_cancel]

private lemma dihedralEquiv_trans {S : Finset ℕ} {e₁ e₂ e₃ : Fin S.card ≃ S}
    (h₁₂ : DihedralEquiv e₁ e₂) (h₂₃ : DihedralEquiv e₂ e₃) :
    DihedralEquiv e₁ e₃ := by
  rcases h₁₂ with rfl | h₁₂
  · exact h₂₃
  rcases h₂₃ with rfl | h₂₃
  · exact Or.inr h₁₂
  rcases h₁₂ with ⟨r₁, hr₁⟩ | ⟨r₁, hr₁⟩ <;> rcases h₂₃ with ⟨r₂, hr₂⟩ | ⟨r₂, hr₂⟩
  · let _ : NeZero S.card := ⟨r₁.pos.ne'⟩
    refine Or.inr (Or.inl ⟨r₂ + r₁, fun i => ?_⟩)
    rw [hr₂ i, hr₁ (i + r₂), add_assoc]
  · let _ : NeZero S.card := ⟨r₁.pos.ne'⟩
    refine Or.inr (Or.inr ⟨r₂ + r₁, fun i => ?_⟩)
    rw [hr₂ i, hr₁ (r₂ - i)]
    congr 1
    abel
  · let _ : NeZero S.card := ⟨r₁.pos.ne'⟩
    refine Or.inr (Or.inr ⟨r₁ - r₂, fun i => ?_⟩)
    rw [hr₂ i, hr₁ (i + r₂)]
    congr 1
    abel
  · let _ : NeZero S.card := ⟨r₁.pos.ne'⟩
    refine Or.inr (Or.inl ⟨r₁ - r₂, fun i => ?_⟩)
    rw [hr₂ i, hr₁ (r₂ - i)]
    congr 1
    abel

/-- `DihedralEquiv` is an equivalence relation on `Fin S.card ≃ S`. -/
theorem dihedralEquiv_equivalence (S : Finset ℕ) :
    Equivalence (@DihedralEquiv S) where
  refl := dihedralEquiv_refl
  symm := dihedralEquiv_symm
  trans := dihedralEquiv_trans

/-- The `Setoid` on `Fin S.card ≃ S` given by dihedral equivalence. -/
def circularSetoid (S : Finset ℕ) : Setoid (Fin S.card ≃ S) where
  r := DihedralEquiv
  iseqv := dihedralEquiv_equivalence S

/-- Circular arrangements of a finite set `S : Finset ℕ`, modeled as bijections `Fin S.card ≃ S`
up to rotation and reflection. -/
abbrev CircularArrangement (S : Finset ℕ) : Type :=
  Quotient (circularSetoid S)

/-- Neighbor condition on `Fin S.card ≃ S` for a relation `R : ℕ → ℕ → Prop`. -/
def IsValidRelEquiv (R : ℕ → ℕ → Prop) (S : Finset ℕ) (e : Fin S.card ≃ S) : Prop :=
  ∀ (i : Fin S.card) [NeZero S.card], i ≠ i + 1 → R (e i).1 (e (i + 1)).1

private lemma isValidRelEquiv_of_dihedralEquiv {R : ℕ → ℕ → Prop}
    (hR : ∀ {a b}, R a b → R b a)
    {S : Finset ℕ} {e₁ e₂ : Fin S.card ≃ S} (h : DihedralEquiv e₁ e₂)
    (he₁ : IsValidRelEquiv R S e₁) : IsValidRelEquiv R S e₂ := by
  rcases h with rfl | ⟨r, hr⟩ | ⟨r, hr⟩
  · exact he₁
  · intro i _ hi
    rw [hr i, hr (i + 1)]
    have hne : i + r ≠ (i + r) + 1 := by
      intro heq
      apply hi
      calc i = (i + r) - r := by abel
        _ = ((i + r) + 1) - r := by conv_lhs => rw [heq]
        _ = i + 1 := by abel
    have hadd : (i + 1) + r = (i + r) + 1 := by abel
    rw [hadd]
    exact he₁ (i + r) hne
  · intro i _ hi
    rw [hr i, hr (i + 1)]
    have hsub : (r - (i + 1)) + 1 = r - i := by abel
    have hne : r - (i + 1) ≠ (r - (i + 1)) + 1 := by
      rw [hsub]
      intro heq
      apply hi
      calc i = r - (r - i) := by abel
        _ = r - (r - (i + 1)) := by conv_lhs => rw [← heq]
        _ = i + 1 := by abel
    have hrel := he₁ (r - (i + 1)) hne
    rw [hsub] at hrel
    exact hR hrel

/-- Well-defined neighbor condition on `CircularArrangement S` for any symmetric relation `R`. -/
def IsValidRelArrangement (R : ℕ → ℕ → Prop) (hR : ∀ {a b}, R a b → R b a)
    (S : Finset ℕ) : CircularArrangement S → Prop :=
  Quotient.lift (IsValidRelEquiv R S) fun _ _ h =>
    propext ⟨fun h1 => isValidRelEquiv_of_dihedralEquiv hR h h1,
            fun h2 => isValidRelEquiv_of_dihedralEquiv hR (dihedralEquiv_symm h) h2⟩

/-- A circular arrangement of `S` is valid for IMO 2022 Problem 3 if every pair of distinct
neighbors is a positive `k`-friend pair. -/
def IsValidArrangement (k : ℕ) (S : Finset ℕ) (c : CircularArrangement S) : Prop :=
  IsValidRelArrangement (IsPosKFriend k) (isPosKFriend_symm k) S c

/-- A circular arrangement of `S` is `k`-friend valid if every pair of distinct neighbors is a
`k`-friend pair (allowing `x = 0`). -/
def IsValidKFriendArrangement (k : ℕ) (S : Finset ℕ) (c : CircularArrangement S) : Prop :=
  IsValidRelArrangement (IsKFriend k) (isKFriend_symm k) S c

@[simp]
theorem isValidArrangement_mk (k : ℕ) (S : Finset ℕ) (e : Fin S.card ≃ S) :
    IsValidArrangement k S (Quotient.mk (circularSetoid S) e) ↔
      IsValidRelEquiv (IsPosKFriend k) S e :=
  Iff.rfl

@[simp]
theorem isValidKFriendArrangement_mk (k : ℕ) (S : Finset ℕ) (e : Fin S.card ≃ S) :
    IsValidKFriendArrangement k S (Quotient.mk (circularSetoid S) e) ↔
      IsValidRelEquiv (IsKFriend k) S e :=
  Iff.rfl

/-- Any arrangement valid for `IsPosKFriend k` is also valid for `IsKFriend k`. -/
theorem IsValidArrangement.isValidKFriendArrangement {k : ℕ} {S : Finset ℕ}
    {c : CircularArrangement S} (h : IsValidArrangement k S c) :
    IsValidKFriendArrangement k S c := by
  rcases Quotient.exists_rep c with ⟨e, rfl⟩
  intro i _ hi
  exact (h i hi).isKFriend

/-! ### Uniqueness of Valid Circular Arrangements -/

private def DihedralEquivOn {n : ℕ} {α : Type*} (e₁ e₂ : Fin n ≃ α) : Prop :=
  e₁ = e₂ ∨
    (∃ r : Fin n, ∀ i, e₂ i = e₁ (i + r)) ∨
    (∃ r : Fin n, ∀ i, e₂ i = e₁ (r - i))

private lemma dihedralEquivOn_congr {n m : ℕ} {α : Type*} (h : n = m)
    {e₁ e₂ : Fin n ≃ α}
    (he : DihedralEquivOn ((finCongr h).symm.trans e₁) ((finCongr h).symm.trans e₂)) :
    DihedralEquivOn e₁ e₂ := by
  subst h
  simpa using he

private lemma dihedralEquivOn_two {α : Type*} (e₁ e₂ : Fin 2 ≃ α) :
    DihedralEquivOn e₁ e₂ := by
  obtain ⟨⟨r, hr_lt⟩, hr⟩ : ∃ r : Fin 2, e₁ r = e₂ 0 :=
    ⟨e₁.symm (e₂ 0), e₁.apply_symm_apply _⟩
  refine Or.inr (Or.inl ⟨⟨r, hr_lt⟩, fun ⟨i, hi⟩ => ?_⟩)
  interval_cases i <;> interval_cases r
  · have : (⟨0, hi⟩ : Fin 2) + ⟨0, hr_lt⟩ = ⟨0, hr_lt⟩ := by ext; rfl
    rw [this, hr]; rfl
  · have : (⟨0, hi⟩ : Fin 2) + ⟨1, hr_lt⟩ = ⟨1, hr_lt⟩ := by ext; rfl
    rw [this, hr]; rfl
  · have hne : e₂ ⟨1, hi⟩ ≠ e₂ 0 := fun h => by
      have h1 := e₂.injective h
      rw [Fin.ext_iff] at h1
      change 1 = 0 at h1
      exact Nat.one_ne_zero h1
    obtain ⟨⟨j, hj_lt⟩, hj⟩ : ∃ j : Fin 2, e₁ j = e₂ ⟨1, hi⟩ :=
      ⟨e₁.symm _, e₁.apply_symm_apply _⟩
    interval_cases j
    · exact absurd (hj.symm.trans hr) hne
    · have : (⟨1, hi⟩ : Fin 2) + ⟨0, hr_lt⟩ = ⟨1, hj_lt⟩ := by ext; rfl
      rw [this, hj]
  · have hne : e₂ ⟨1, hi⟩ ≠ e₂ 0 := fun h => by
      have h1 := e₂.injective h
      rw [Fin.ext_iff] at h1
      change 1 = 0 at h1
      exact Nat.one_ne_zero h1
    obtain ⟨⟨j, hj_lt⟩, hj⟩ : ∃ j : Fin 2, e₁ j = e₂ ⟨1, hi⟩ :=
      ⟨e₁.symm _, e₁.apply_symm_apply _⟩
    interval_cases j
    · have : (⟨1, hi⟩ : Fin 2) + ⟨1, hr_lt⟩ = ⟨0, hj_lt⟩ := by ext; rfl
      rw [this, hj]
    · exact absurd (hj.symm.trans hr) hne

private lemma dihedralEquivOn_three {α : Type*} (e₁ e₂ : Fin 3 ≃ α) :
    DihedralEquivOn e₁ e₂ := by
  obtain ⟨⟨a, ha⟩, h0⟩ : ∃ r : Fin 3, e₁ r = e₂ 0 :=
    ⟨e₁.symm (e₂ 0), e₁.apply_symm_apply _⟩
  obtain ⟨⟨b, hb⟩, h1⟩ : ∃ r : Fin 3, e₁ r = e₂ 1 :=
    ⟨e₁.symm (e₂ 1), e₁.apply_symm_apply _⟩
  obtain ⟨⟨c, hc⟩, h2⟩ : ∃ r : Fin 3, e₁ r = e₂ 2 :=
    ⟨e₁.symm (e₂ 2), e₁.apply_symm_apply _⟩
  have hab : a ≠ b := fun h => by
    subst h
    exact absurd (e₂.injective (h0.symm.trans h1)) (by decide)
  have hac : a ≠ c := fun h => by
    subst h
    exact absurd (e₂.injective (h0.symm.trans h2)) (by decide)
  have hbc : b ≠ c := fun h => by
    subst h
    exact absurd (e₂.injective (h1.symm.trans h2)) (by decide)
  have hcases : (b = (a + 1) % 3 ∧ c = (a + 2) % 3) ∨
      (b = (a + 2) % 3 ∧ c = (a + 1) % 3) := by
    omega
  rcases hcases with ⟨hb_eq, hc_eq⟩ | ⟨hb_eq, hc_eq⟩
  · refine Or.inr (Or.inl ⟨⟨a, ha⟩, fun ⟨i, hi⟩ => ?_⟩)
    interval_cases i
    · have : (⟨0, hi⟩ : Fin 3) + ⟨a, ha⟩ = ⟨a, ha⟩ := by ext; simp
      rw [this, h0]; rfl
    · have : (⟨1, hi⟩ : Fin 3) + ⟨a, ha⟩ = ⟨b, hb⟩ := by
        ext
        simp [Fin.add_def, hb_eq]
        omega
      rw [this, h1]; rfl
    · have : (⟨2, hi⟩ : Fin 3) + ⟨a, ha⟩ = ⟨c, hc⟩ := by
        ext
        simp [Fin.add_def, hc_eq]
        omega
      rw [this, h2]; rfl
  · refine Or.inr (Or.inr ⟨⟨a, ha⟩, fun ⟨i, hi⟩ => ?_⟩)
    interval_cases i
    · have : (⟨a, ha⟩ : Fin 3) - ⟨0, hi⟩ = ⟨a, ha⟩ := by ext; simp
      rw [this, h0]; rfl
    · have : (⟨a, ha⟩ : Fin 3) - ⟨1, hi⟩ = ⟨b, hb⟩ := by
        ext
        simp [Fin.sub_def, hb_eq]
        omega
      rw [this, h1]; rfl
    · have : (⟨a, ha⟩ : Fin 3) - ⟨2, hi⟩ = ⟨c, hc⟩ := by
        ext
        simp [Fin.sub_def, hc_eq]
        omega
      rw [this, h2]; rfl

private lemma subsingleton_circularArrangement_of_card_le_three {S : Finset ℕ}
    (hcard : S.card ≤ 3) : Subsingleton (CircularArrangement S) := by
  refine ⟨fun c₁ c₂ => ?_⟩
  rcases Quotient.exists_rep c₁ with ⟨e₁, rfl⟩
  rcases Quotient.exists_rep c₂ with ⟨e₂, rfl⟩
  apply Quotient.sound
  by_cases h1 : S.card ≤ 1
  · left
    ext i
    exact Finset.card_le_one.mp h1 _ (e₁ i).2 _ (e₂ i).2
  · have h23 : S.card = 2 ∨ S.card = 3 := by omega
    rcases h23 with hn | hn
    · exact dihedralEquivOn_congr hn (dihedralEquivOn_two _ _)
    · exact dihedralEquivOn_congr hn (dihedralEquivOn_three _ _)

private lemma fin_ne_add_one {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    let _ : NeZero n := ⟨by omega⟩
    i ≠ i + 1 := by
  intro _ h
  rw [Fin.ext_iff] at h
  change i.1 = (i.1 + 1 % n) % n at h
  have h1 : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1] at h
  by_cases hi : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at h
    omega
  · have hi2 : i.1 + 1 = n := by omega
    rw [hi2, Nat.mod_self] at h
    omega

private lemma fin_last_add_one (m : ℕ) :
    Fin.last m + (1 : Fin (m + 1)) = 0 := by
  ext
  rcases m with _ | m
  · rfl
  · change (m + 1 + 1 % (m + 2)) % (m + 2) = 0
    have h1 : 1 % (m + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.mod_self]

private lemma fin_castSucc_pred_add_one (m : ℕ) (hm : 0 < m) :
    Fin.castSucc ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ + (1 : Fin (m + 1)) = Fin.last m := by
  ext
  change ((m - 1) + 1 % (m + 1)) % (m + 1) = m
  have h1 : 1 % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  have h2 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  rw [h1, h2, Nat.mod_eq_of_lt (by omega)]

private lemma fin_castSucc_add_one {m : ℕ} (j : Fin m) (hj : j.1 + 1 < m) :
    Fin.castSucc (j + ⟨1 % m, Nat.mod_lt 1 j.pos⟩) = Fin.castSucc j + (1 : Fin (m + 1)) := by
  ext
  change (j.1 + 1 % m) % m = (j.1 + 1 % (m + 1)) % (m + 1)
  have h1m : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  have h1m1 : 1 % (m + 1) = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1m, h1m1, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (by omega)]

private lemma fin_pred_add_one (m : ℕ) (hm : 0 < m) :
    let _ : NeZero m := ⟨hm.ne'⟩
    (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m) + 1 = 0 := by
  intro _
  ext
  rcases m with _ | m
  · omega
  · rcases m with _ | m
    · rfl
    · change (m + 1 + 1 % (m + 2)) % (m + 2) = 0
      have h1 : 1 % (m + 2) = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.mod_self]

private lemma fin_sub_castSucc {m : ℕ} (hm : 0 < m) (j : Fin m) :
    let _ : NeZero m := ⟨hm.ne'⟩
    (⟨m - 1, by omega⟩ : Fin (m + 1)) - Fin.castSucc j =
      Fin.castSucc (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ - j) := by
  intro _
  ext
  simp only [Fin.sub_def, Fin.val_castSucc]
  have h1 : m + 1 - j.1 + (m - 1) = (m - 1 - j.1) + (m + 1) := by omega
  have h2 : m - j.1 + (m - 1) = (m - 1 - j.1) + m := by omega
  rw [h1, h2, Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma fin_sub_last (m : ℕ) (hm : 0 < m) :
    (⟨m - 1, by omega⟩ : Fin (m + 1)) - Fin.last m = Fin.last m := by
  ext
  simp only [Fin.sub_def, Fin.val_last]
  have h1 : m + 1 - m + (m - 1) = m := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]

private lemma fin_pair_eq_cases {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    let _ : NeZero m := ⟨by omega⟩
    let lastM : Fin m := ⟨m - 1, by omega⟩
    (r = lastM ∨ r = 0) → (lastM + r = lastM ∨ lastM + r = 0) → r = 0 := by
  intro _ lastM hr hsum
  rcases hr with rfl | rfl
  · exfalso
    have hval : (lastM + lastM).1 = m - 2 := by
      change ((m - 1) + (m - 1)) % m = m - 2
      have h1 : m - 1 + (m - 1) = (m - 2) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rcases hsum with h | h <;> rw [Fin.ext_iff] at h <;> rw [hval] at h
    · change m - 2 = m - 1 at h
      omega
    · change m - 2 = 0 at h
      omega
  · rfl

private lemma fin_refl_eq_cases {m : ℕ} (hm : 3 ≤ m) (r : Fin m) :
    let _ : NeZero m := ⟨by omega⟩
    let lastM : Fin m := ⟨m - 1, by omega⟩
    (r = lastM ∨ r = 0) → (r - lastM = lastM ∨ r - lastM = 0) → r = lastM := by
  intro _ lastM hr hsub
  rcases hr with rfl | rfl
  · rfl
  · exfalso
    have hval : ((0 : Fin m) - lastM).1 = 1 := by
      change (m - (m - 1) + 0) % m = 1
      have h1 : m - (m - 1) + 0 = 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    rcases hsub with h | h <;> rw [Fin.ext_iff] at h <;> rw [hval] at h
    · change 1 = m - 1 at h
      omega
    · change 1 = 0 at h
      omega

private def rotateToLast {S : Finset ℕ} {m : ℕ} (e : Fin (m + 1) ≃ S) (p : S) :
    Fin (m + 1) ≃ S where
  toFun i := e (i + (e.symm p + 1))
  invFun x := e.symm x - (e.symm p + 1)
  left_inv i := by simp
  right_inv x := by simp

private lemma rotateToLast_last {S : Finset ℕ} {m : ℕ} (e : Fin (m + 1) ≃ S) (p : S) :
    rotateToLast e p (Fin.last m) = p := by
  change e (Fin.last m + (e.symm p + 1)) = p
  have h1 : Fin.last m + (e.symm p + 1) = (Fin.last m + 1) + e.symm p := by abel
  rw [h1, fin_last_add_one, zero_add, e.apply_symm_apply]

private lemma rotateToLast_dihedralEquiv {S : Finset ℕ} {m : ℕ} (hcard : S.card = m + 1)
    (e : Fin (m + 1) ≃ S) (p : S) :
    DihedralEquiv ((finCongr hcard).trans e)
      ((finCongr hcard).trans (rotateToLast e p)) := by
  refine Or.inr (Or.inl ⟨(finCongr hcard).symm (e.symm p + 1), fun i => ?_⟩)
  change e (finCongr hcard i + (e.symm p + 1)) =
    e (finCongr hcard (i + (finCongr hcard).symm (e.symm p + 1)))
  congr 1
  rw [Fin.ext_iff]
  set iv : ℕ := i.1
  have lhs_v : ((finCongr hcard) i + (e.symm p + 1)).1 =
      (iv + (e.symm p + 1).1) % (m + 1) := rfl
  have rhs_v : ((finCongr hcard) (i + (finCongr hcard).symm (e.symm p + 1))).1 =
      (iv + (e.symm p + 1).1) % S.card := rfl
  rw [lhs_v, rhs_v, hcard]

private def dropLastEquiv {S : Finset ℕ} {m : ℕ} (hcard : S.card = m + 1)
    (e : Fin (m + 1) ≃ S) {p : ℕ} (hp : (e (Fin.last m)).1 = p) :
    Fin (S.erase p).card ≃ S.erase p :=
  have hp_mem : p ∈ S := hp ▸ (e (Fin.last m)).2
  have hcard' : (S.erase p).card = m := by
    rw [Finset.card_erase_of_mem hp_mem, hcard, Nat.add_sub_cancel]
  { toFun := fun i =>
      let j : Fin m := finCongr hcard' i
      ⟨(e (Fin.castSucc j)).1, Finset.mem_erase.mpr
        ⟨fun h => Fin.castSucc_ne_last j (e.injective (Subtype.ext (h.trans hp.symm))),
         (e (Fin.castSucc j)).2⟩⟩
    invFun := fun x =>
      have hx_ne : e.symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩ ≠ Fin.last m := by
        intro h
        have h1 : (e (e.symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩)).1 = p := by rw [h, hp]
        rw [e.apply_symm_apply] at h1
        exact Finset.ne_of_mem_erase x.2 h1
      have hlt : (e.symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩).1 < m :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (e.symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩).2)
          (Fin.val_ne_of_ne hx_ne)
      (finCongr hcard').symm ⟨(e.symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩).1, hlt⟩
    left_inv := fun i => by
      ext
      simp
    right_inv := fun x => by
      ext
      simp }

private lemma dropLastEquiv_apply {S : Finset ℕ} {m : ℕ} (hcard : S.card = m + 1)
    (e : Fin (m + 1) ≃ S) {p : ℕ} (hp : (e (Fin.last m)).1 = p)
    (i : Fin (S.erase p).card) :
    (dropLastEquiv hcard e hp i).1 =
      (e (Fin.castSucc ⟨i.1, by
        have hp_mem : p ∈ S := hp ▸ (e (Fin.last m)).2
        have hcard' : (S.erase p).card = m := by
          rw [Finset.card_erase_of_mem hp_mem, hcard, Nat.add_sub_cancel]
        omega⟩)).1 :=
  rfl

private lemma isValidRelEquiv_dropLast {k : ℕ} {S : Finset ℕ} {m : ℕ} (hm : 3 ≤ m)
    (hcard : S.card = m + 1) {p : ℕ} (hp_prime : p.Prime)
    (hp_max : ∀ q ∈ S, q ≤ p) (e : Fin (m + 1) ≃ S) (hp : (e (Fin.last m)).1 = p)
    (he : IsValidRelEquiv (IsKFriend k) S ((finCongr hcard).trans e)) :
    IsValidRelEquiv (IsKFriend k) (S.erase p) (dropLastEquiv hcard e hp) := by
  have hp_mem : p ∈ S := hp ▸ (e (Fin.last m)).2
  have hcard' : (S.erase p).card = m := by
    rw [Finset.card_erase_of_mem hp_mem, hcard, Nat.add_sub_cancel]
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero S.card := ⟨by omega⟩
  let _ : NeZero (S.erase p).card := ⟨by omega⟩
  intro i _ _
  rw [dropLastEquiv_apply hcard e hp i, dropLastEquiv_apply hcard e hp (i + 1)]
  let j : Fin m := finCongr hcard' i
  have hj_eq : (⟨i.1, by omega⟩ : Fin m) = j := rfl
  have hi1_lt : (i + 1).1 < m := hcard' ▸ (i + 1).2
  have hj1 : (⟨(i + 1).1, hi1_lt⟩ : Fin m) = j + 1 := by
    rw [Fin.ext_iff]
    set iv : ℕ := i.1
    have lhs_v : (⟨(i + 1).1, hi1_lt⟩ : Fin m).1 =
        (iv + 1 % (S.erase p).card) % (S.erase p).card := rfl
    have rhs_v : (j + 1).1 = (iv + 1 % m) % m := rfl
    rw [lhs_v, rhs_v, hcard']
  rw [hj_eq, hj1]
  by_cases hlt : j.1 + 1 < m
  · have hcs : Fin.castSucc (j + 1) = Fin.castSucc j + (1 : Fin (m + 1)) := by
      have h1 : (1 : Fin m) = ⟨1 % m, Nat.mod_lt 1 j.pos⟩ := rfl
      rw [h1]
      exact fin_castSucc_add_one j hlt
    rw [hcs]
    let idx : Fin S.card := (finCongr hcard).symm (Fin.castSucc j)
    have hidx : ((finCongr hcard).trans e) idx = e (Fin.castSucc j) := by simp [idx]
    have hidx1 : ((finCongr hcard).trans e) (idx + 1) = e (Fin.castSucc j + 1) := by
      simp only [Equiv.trans_apply, idx]
      congr 1
      ext
      simp [Fin.add_def, hcard]
    have hrel := he idx (fin_ne_add_one (by omega) idx)
    rwa [hidx, hidx1] at hrel
  · have hj_val : j.1 = m - 1 :=
      Nat.eq_sub_of_add_eq (le_antisymm j.2 (Nat.not_lt.mp hlt))
    have hjm : j = ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩ :=
      Fin.ext hj_val
    have hj_add : j + 1 = 0 := by
      rw [hjm]
      exact fin_pred_add_one m (by omega)
    rw [hj_add]
    have hcs0 : Fin.castSucc (0 : Fin m) = (0 : Fin (m + 1)) := rfl
    rw [hcs0]
    set qIdx : Fin (m + 1) := Fin.castSucc ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩
    have hq_eq : (e (Fin.castSucc j)).1 = (e qIdx).1 := by rw [hjm]
    rw [hq_eq]
    set q : ℕ := (e qIdx).1
    set r : ℕ := (e 0).1
    have hq_lt : q < p := by
      have hne : qIdx ≠ Fin.last m := Fin.castSucc_ne_last _
      have hne_val : q ≠ p := fun h => hne (e.injective (Subtype.ext (h.trans hp.symm)))
      exact lt_of_le_of_ne (hp_max q (e qIdx).2) hne_val
    have hr_lt : r < p := by
      have hne : (0 : Fin (m + 1)) ≠ Fin.last m := by
        intro h
        rw [Fin.ext_iff] at h
        change 0 = m at h
        omega
      have hne_val : r ≠ p := fun h => hne (e.injective (Subtype.ext (h.trans hp.symm)))
      exact lt_of_le_of_ne (hp_max r (e 0).2) hne_val
    have hqr : q ≠ r := by
      intro h
      have heq : qIdx = 0 := e.injective (Subtype.ext h)
      rw [Fin.ext_iff] at heq
      change m - 1 = 0 at heq
      omega
    have hpq : IsKFriend k p q := by
      rw [isKFriend_comm, ← hp]
      have hq1 : qIdx + 1 = Fin.last m := fin_castSucc_pred_add_one m (by omega)
      let idx : Fin S.card := (finCongr hcard).symm qIdx
      have hidx : ((finCongr hcard).trans e) idx = e qIdx := by simp [idx]
      have hidx1 : ((finCongr hcard).trans e) (idx + 1) = e (Fin.last m) := by
        simp only [Equiv.trans_apply, idx]
        rw [← hq1]
        congr 1
        ext
        simp [Fin.add_def, hcard]
      have hrel := he idx (fin_ne_add_one (by omega) idx)
      rwa [hidx, hidx1] at hrel
    have hpr : IsKFriend k p r := by
      rw [← hp]
      have hl1 : Fin.last m + (1 : Fin (m + 1)) = 0 := fin_last_add_one m
      let idx : Fin S.card := (finCongr hcard).symm (Fin.last m)
      have hidx : ((finCongr hcard).trans e) idx = e (Fin.last m) := by simp [idx]
      have hidx1 : ((finCongr hcard).trans e) (idx + 1) = e 0 := by
        simp only [Equiv.trans_apply, idx]
        rw [← hl1]
        congr 1
        ext
        simp [Fin.add_def, hcard]
      have hrel := he idx (fin_ne_add_one (by omega) idx)
      rwa [hidx, hidx1] at hrel
    exact kFriend_of_kFriend_lt k p q r hp_prime hq_lt hr_lt hqr hpq hpr

private lemma aligned_dihedralEquiv {k : ℕ} {S : Finset ℕ} {m : ℕ} (hm : 3 ≤ m)
    (hcard : S.card = m + 1) {p : ℕ} (hp_prime : p.Prime)
    (hp_max : ∀ q ∈ S, q ≤ p)
    (e₁ e₂ : Fin (m + 1) ≃ S)
    (hp₁ : (e₁ (Fin.last m)).1 = p) (hp₂ : (e₂ (Fin.last m)).1 = p)
    (he₁ : IsValidRelEquiv (IsKFriend k) S ((finCongr hcard).trans e₁))
    (he₂ : IsValidRelEquiv (IsKFriend k) S ((finCongr hcard).trans e₂))
    (h_ih : Subsingleton { c : CircularArrangement (S.erase p) //
      IsValidKFriendArrangement k (S.erase p) c }) :
    DihedralEquiv ((finCongr hcard).trans e₁) ((finCongr hcard).trans e₂) := by
  have hp_mem : p ∈ S := hp₁ ▸ (e₁ (Fin.last m)).2
  have hcard' : (S.erase p).card = m := by
    rw [Finset.card_erase_of_mem hp_mem, hcard, Nat.add_sub_cancel]
  let f₁ := dropLastEquiv hcard e₁ hp₁
  let f₂ := dropLastEquiv hcard e₂ hp₂
  have hf₁ : IsValidRelEquiv (IsKFriend k) (S.erase p) f₁ :=
    isValidRelEquiv_dropLast hm hcard hp_prime hp_max e₁ hp₁ he₁
  have hf₂ : IsValidRelEquiv (IsKFriend k) (S.erase p) f₂ :=
    isValidRelEquiv_dropLast hm hcard hp_prime hp_max e₂ hp₂ he₂
  have hsub_eq : (⟨Quotient.mk (circularSetoid (S.erase p)) f₁, hf₁⟩ :
      { c : CircularArrangement (S.erase p) // IsValidKFriendArrangement k (S.erase p) c }) =
      ⟨Quotient.mk (circularSetoid (S.erase p)) f₂, hf₂⟩ :=
    @Subsingleton.elim _ h_ih _ _
  have hf_equiv : DihedralEquiv f₁ f₂ :=
    Quotient.exact (congrArg Subtype.val hsub_eq)
  rw [dihedralEquiv_iff_of_pos (by omega)] at hf_equiv
  let _ : NeZero m := ⟨by omega⟩
  let _ : NeZero S.card := ⟨by omega⟩
  let lastM : Fin m := ⟨m - 1, Nat.sub_lt (by omega) zero_lt_one⟩
  set qIdx : Fin (m + 1) := Fin.castSucc lastM
  have hqIdx_ne_last : qIdx ≠ Fin.last m := Fin.castSucc_ne_last _
  have h0_ne_last : (0 : Fin (m + 1)) ≠ Fin.last m := by
    intro h
    rw [Fin.ext_iff] at h
    change 0 = m at h
    omega
  have hqIdx_ne_0 : qIdx ≠ 0 := by
    intro h
    rw [Fin.ext_iff] at h
    change m - 1 = 0 at h
    omega
  have neighbor_props : ∀ (e : Fin (m + 1) ≃ S),
      (e (Fin.last m)).1 = p →
      IsValidRelEquiv (IsKFriend k) S ((finCongr hcard).trans e) →
      (e qIdx).1 < p ∧ (e 0).1 < p ∧ (e qIdx).1 ≠ (e 0).1 ∧
        IsKFriend k p (e qIdx).1 ∧ IsKFriend k p (e 0).1 := by
    intro e hpe hev
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact lt_of_le_of_ne (hp_max _ (e qIdx).2)
        fun h => hqIdx_ne_last (e.injective (Subtype.ext (h.trans hpe.symm)))
    · exact lt_of_le_of_ne (hp_max _ (e 0).2)
        fun h => h0_ne_last (e.injective (Subtype.ext (h.trans hpe.symm)))
    · exact fun h => hqIdx_ne_0 (e.injective (Subtype.ext h))
    · rw [isKFriend_comm, ← hpe]
      have hq1 : qIdx + 1 = Fin.last m := fin_castSucc_pred_add_one m (by omega)
      let idx : Fin S.card := (finCongr hcard).symm qIdx
      have hidx : ((finCongr hcard).trans e) idx = e qIdx := by simp [idx]
      have hidx1 : ((finCongr hcard).trans e) (idx + 1) = e (Fin.last m) := by
        simp only [Equiv.trans_apply, idx]
        rw [← hq1]
        congr 1
        ext
        simp [Fin.add_def, hcard]
      have hrel := hev idx (fin_ne_add_one (by omega) idx)
      rwa [hidx, hidx1] at hrel
    · rw [← hpe]
      have hl1 : Fin.last m + (1 : Fin (m + 1)) = 0 := fin_last_add_one m
      let idx : Fin S.card := (finCongr hcard).symm (Fin.last m)
      have hidx : ((finCongr hcard).trans e) idx = e (Fin.last m) := by simp [idx]
      have hidx1 : ((finCongr hcard).trans e) (idx + 1) = e 0 := by
        simp only [Equiv.trans_apply, idx]
        rw [← hl1]
        congr 1
        ext
        simp [Fin.add_def, hcard]
      have hrel := hev idx (fin_ne_add_one (by omega) idx)
      rwa [hidx, hidx1] at hrel
  obtain ⟨ha₁, hb₁, hab₁, hpa₁, hpb₁⟩ := neighbor_props e₁ hp₁ he₁
  obtain ⟨ha₂, hb₂, _, hpa₂, hpb₂⟩ := neighbor_props e₂ hp₂ he₂
  have ha_mem : (e₂ qIdx).1 = (e₁ qIdx).1 ∨ (e₂ qIdx).1 = (e₁ 0).1 :=
    eq_or_eq_of_kFriend_lt hp_prime ha₁ hb₁ ha₂ hab₁ hpa₁ hpb₁ hpa₂
  have hb_mem : (e₂ 0).1 = (e₁ qIdx).1 ∨ (e₂ 0).1 = (e₁ 0).1 :=
    eq_or_eq_of_kFriend_lt hp_prime ha₁ hb₁ hb₂ hab₁ hpa₁ hpb₁ hpb₂
  rcases hf_equiv with ⟨r, hr⟩ | ⟨r, hr⟩
  · let r' : Fin m := finCongr hcard' r
    have hrot : ∀ j : Fin m, e₂ (Fin.castSucc j) = e₁ (Fin.castSucc (j + r')) := by
      intro j
      have hj := congrArg Subtype.val (hr ((finCongr hcard').symm j))
      rw [dropLastEquiv_apply, dropLastEquiv_apply] at hj
      apply Subtype.ext
      convert hj using 2
      · ext
        simp
      · ext
        simp [r', Fin.add_def, hcard']
    have hr_last : lastM + r' = lastM ∨ lastM + r' = 0 := by
      rcases ha_mem with h | h
      · left
        apply Fin.castSucc_injective
        apply e₁.injective
        rw [← hrot lastM]
        exact Subtype.ext h
      · right
        apply Fin.castSucc_injective
        apply e₁.injective
        rw [← hrot lastM]
        exact Subtype.ext h
    have hr_zero : r' = lastM ∨ r' = 0 := by
      rcases hb_mem with h | h
      · left
        apply Fin.castSucc_injective
        apply e₁.injective
        have h0 := hrot 0
        rw [zero_add] at h0
        rw [← h0]
        exact Subtype.ext h
      · right
        apply Fin.castSucc_injective
        apply e₁.injective
        have h0 := hrot 0
        rw [zero_add] at h0
        rw [← h0]
        exact Subtype.ext h
    have hr0 : r' = 0 := fin_pair_eq_cases hm r' hr_zero hr_last
    left
    ext i
    simp only [Equiv.trans_apply]
    induction (finCongr hcard i) using Fin.lastCases with
    | last => exact hp₁.trans hp₂.symm
    | cast j =>
      have hj := hrot j
      rw [hr0, add_zero] at hj
      exact congrArg Subtype.val hj.symm
  · let r' : Fin m := finCongr hcard' r
    have hrefl : ∀ j : Fin m, e₂ (Fin.castSucc j) = e₁ (Fin.castSucc (r' - j)) := by
      intro j
      have hj := congrArg Subtype.val (hr ((finCongr hcard').symm j))
      rw [dropLastEquiv_apply, dropLastEquiv_apply] at hj
      apply Subtype.ext
      convert hj using 2
      · ext
        simp
      · ext
        simp [r', Fin.sub_def, hcard']
    have hr_last : r' - lastM = lastM ∨ r' - lastM = 0 := by
      rcases ha_mem with h | h
      · left
        apply Fin.castSucc_injective
        apply e₁.injective
        rw [← hrefl lastM]
        exact Subtype.ext h
      · right
        apply Fin.castSucc_injective
        apply e₁.injective
        rw [← hrefl lastM]
        exact Subtype.ext h
    have hr_zero : r' = lastM ∨ r' = 0 := by
      rcases hb_mem with h | h
      · left
        apply Fin.castSucc_injective
        apply e₁.injective
        have h0 := hrefl 0
        rw [sub_zero] at h0
        rw [← h0]
        exact Subtype.ext h
      · right
        apply Fin.castSucc_injective
        apply e₁.injective
        have h0 := hrefl 0
        rw [sub_zero] at h0
        rw [← h0]
        exact Subtype.ext h
    have hrl : r' = lastM := fin_refl_eq_cases hm r' hr_zero hr_last
    let r'' : Fin S.card := (finCongr hcard).symm ⟨m - 1, by omega⟩
    refine Or.inr (Or.inr ⟨r'', fun i => ?_⟩)
    simp only [Equiv.trans_apply]
    have hsub_eq : finCongr hcard (r'' - i) =
        (⟨m - 1, by omega⟩ : Fin (m + 1)) - finCongr hcard i := by
      ext
      simp [r'', Fin.sub_def, hcard]
    rw [hsub_eq]
    induction (finCongr hcard i) using Fin.lastCases with
    | last =>
      rw [fin_sub_last m (by omega)]
      exact Subtype.ext (hp₂.trans hp₁.symm)
    | cast j =>
      rw [fin_sub_castSucc (by omega) j]
      have hj := hrefl j
      rw [hrl] at hj
      exact hj

private lemma imo2022_p3_general_aux (k : ℕ) :
    ∀ (n : ℕ) (S : Finset ℕ), S.card = n → (∀ p ∈ S, p.Prime ∧ Odd p) →
      Subsingleton { c : CircularArrangement S // IsValidKFriendArrangement k S c } := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hS
    by_cases hn : n ≤ 3
    · have hsub := subsingleton_circularArrangement_of_card_le_three (hcard ▸ hn)
      exact ⟨fun ⟨c₁, _⟩ ⟨c₂, _⟩ => Subtype.ext (@Subsingleton.elim _ hsub c₁ c₂)⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : 3 ≤ m := by omega
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      set p : ℕ := S.max' hSne
      have hp_mem : p ∈ S := Finset.max'_mem S hSne
      have hp_prime : p.Prime := (hS p hp_mem).1
      have hp_max : ∀ q ∈ S, q ≤ p := fun q hq => Finset.le_max' S q hq
      have hS' : ∀ q ∈ S.erase p, q.Prime ∧ Odd q :=
        fun q hq => hS q (Finset.mem_of_mem_erase hq)
      have hcard' : (S.erase p).card = m := by
        rw [Finset.card_erase_of_mem hp_mem, hcard, Nat.add_sub_cancel]
      have h_ih := ih m (Nat.lt_succ_self m) (S.erase p) hcard' hS'
      refine ⟨fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ => ?_⟩
      rcases Quotient.exists_rep c₁ with ⟨e₁, rfl⟩
      rcases Quotient.exists_rep c₂ with ⟨e₂, rfl⟩
      apply Subtype.ext
      apply Quotient.sound
      let e₁' := (finCongr hcard).symm.trans e₁
      let e₂' := (finCongr hcard).symm.trans e₂
      let r₁ := rotateToLast e₁' ⟨p, hp_mem⟩
      let r₂ := rotateToLast e₂' ⟨p, hp_mem⟩
      have hr₁_last : (r₁ (Fin.last m)).1 = p :=
        congrArg Subtype.val (rotateToLast_last e₁' ⟨p, hp_mem⟩)
      have hr₂_last : (r₂ (Fin.last m)).1 = p :=
        congrArg Subtype.val (rotateToLast_last e₂' ⟨p, hp_mem⟩)
      have he₁_rot : DihedralEquiv e₁ ((finCongr hcard).trans r₁) := by
        have h := rotateToLast_dihedralEquiv hcard e₁' ⟨p, hp_mem⟩
        convert h using 1
        ext i
        simp [e₁']
      have he₂_rot : DihedralEquiv e₂ ((finCongr hcard).trans r₂) := by
        have h := rotateToLast_dihedralEquiv hcard e₂' ⟨p, hp_mem⟩
        convert h using 1
        ext i
        simp [e₂']
      have hr₁_valid : IsValidRelEquiv (IsKFriend k) S ((finCongr hcard).trans r₁) :=
        isValidRelEquiv_of_dihedralEquiv (isKFriend_symm k) he₁_rot hc₁
      have hr₂_valid : IsValidRelEquiv (IsKFriend k) S ((finCongr hcard).trans r₂) :=
        isValidRelEquiv_of_dihedralEquiv (isKFriend_symm k) he₂_rot hc₂
      have h_aligned := aligned_dihedralEquiv hm hcard hp_prime hp_max r₁ r₂
        hr₁_last hr₂_last hr₁_valid hr₂_valid h_ih
      exact dihedralEquiv_trans he₁_rot
        (dihedralEquiv_trans h_aligned (dihedralEquiv_symm he₂_rot))

/-- Bajnok's strengthened form of IMO 2022 Problem 3: for any positive integer `k` and any finite
set `S` of odd primes, there is at most one circular arrangement of `S` (up to rotation and
reflection) in which every pair of distinct neighbors is a `k`-friend pair (allowing `x = 0`). -/
theorem imo2022_p3_general (k : ℕ) (_hk : 0 < k) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ Odd p) :
    Subsingleton { c : CircularArrangement S // IsValidKFriendArrangement k S c } :=
  imo2022_p3_general_aux k S.card S rfl hS

/-- IMO 2022 Problem 3: for any positive integer `k` and any finite set `S` of odd primes, there is
at most one way (up to rotation and reflection) to place the elements of `S` around a circle so
that the product of any two neighbors is of the form `x ^ 2 + x + k` for some positive integer
`x`. -/
theorem imo2022_p3 (k : ℕ) (hk : 0 < k) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ Odd p) :
    Subsingleton { c : CircularArrangement S // IsValidArrangement k S c } := by
  refine ⟨fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ => ?_⟩
  have hsub := imo2022_p3_general k hk S hS
  have heq : (⟨c₁, h₁.isValidKFriendArrangement⟩ :
      { c : CircularArrangement S // IsValidKFriendArrangement k S c }) =
      ⟨c₂, h₂.isValidKFriendArrangement⟩ :=
    @Subsingleton.elim _ hsub _ _
  have hc : c₁ = c₂ := congrArg Subtype.val heq
  exact Subtype.ext hc

end Papers.arxiv_2509_19303
