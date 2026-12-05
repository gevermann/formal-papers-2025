module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvaro Otero Sanchez, "A Key-Exchange
   Protocol Based on the Action of Circulant Matrices over Congruence-Simple Semirings",
   arXiv:2505.00664v4, https://arxiv.org/abs/2505.00664. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.MinMax
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Semigroup Element Order, Preperiod, Period, and Landau's Function

This module formalizes the order, preperiod, and period of deterministic sequences in finite sets
and of elements in finite monoids, conjugation invariance of element order, and Landau's function
`g(n)` (reusing `Equiv.Perm.landau`).

## Main declarations

- `Papers.«arxiv-2505.00664».IsDetSeq`: deterministic sequences
  (`a n = a m → a (n + 1) = a (m + 1)`).
- `Papers.«arxiv-2505.00664».seqOrder`, `seqPreperiod`, `seqPeriod`: sequence order, preperiod,
  and period.
- `Papers.«arxiv-2505.00664».elemOrder`, `elemPreperiod`, `elemPeriod`: monoid element invariants
  and preperiod/period lemmas (`elemPreperiod_lt_elemOrder`, `elemPeriod_pos`,
  `elemPow_preperiod_eq_order`, `elemPow_periodic_from_preperiod`,
  `pow_eq_imp_eq_of_lt_elemPreperiod`).
- `Papers.«arxiv-2505.00664».elemOrder_conj`: conjugation invariance `ord(u a u⁻¹) = ord(a)`.
- `Papers.«arxiv-2505.00664».landauFunction`: alias for `Equiv.Perm.landau`.

## Source correspondence

- Definition 16 (`Circulant_key_exchange_revised.tex`, lines 255–257): `IsDetSeq`, `seqOrder`,
  `seqPreperiod`, `seqPeriod`, `elemOrder`, `elemPreperiod`, `elemPeriod`,
  `elemPreperiod_lt_elemOrder`, `elemPeriod_pos`, `elemPow_preperiod_eq_order`,
  `elemPow_periodic_from_preperiod`, `pow_eq_imp_eq_of_lt_elemPreperiod`.
- Landau's function (`Circulant_key_exchange_revised.tex`, line 261): `landauFunction`.
- Lemma 18 (`Circulant_key_exchange_revised.tex`, line 275, `\label{lem:conj}`): `elemOrder_conj`.
-/

@[expose] public section

namespace Papers.arxiv_2505_00664

section SequenceOrder

/-- A sequence `a : ℕ → α` is **deterministic** if equal values have equal successors. -/
def IsDetSeq {α : Type*} (a : ℕ → α) : Prop :=
  ∀ n m : ℕ, a n = a m → a (n + 1) = a (m + 1)

lemma IsDetSeq.add {α : Type*} {a : ℕ → α} (ha : IsDetSeq a) {n m : ℕ}
    (h : a n = a m) (d : ℕ) :
    a (n + d) = a (m + d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    simpa [Nat.add_assoc] using ha (n + d) (m + d) ih

/-- The **order** `ord(a)` of a sequence `a : ℕ → α`: the least positive integer `m` such that
there exists `k < m` with `a k = a m`. -/
noncomputable def seqOrder {α : Type*} (a : ℕ → α) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ ∃ k < m, a k = a m }

/-- The **preperiod** `pr(a)` of a sequence `a : ℕ → α`: the least `k : ℕ` such that there exists
`m > k` with `a k = a m`. -/
noncomputable def seqPreperiod {α : Type*} (a : ℕ → α) : ℕ :=
  sInf { k : ℕ | ∃ m > k, a k = a m }

/-- The **period** `per(a)` of a sequence `a : ℕ → α`. -/
noncomputable def seqPeriod {α : Type*} (a : ℕ → α) : ℕ :=
  seqOrder a - seqPreperiod a

/-- In a finite type `α`, every sequence `a : ℕ → α` repeats within the first `Nat.card α + 1`
terms. -/
theorem exists_collision_of_finite {α : Type*} [Finite α] (a : ℕ → α) :
    ∃ m : ℕ, 0 < m ∧ ∃ k < m, a k = a m := by
  cases nonempty_fintype α
  let f : Fin (Fintype.card α + 1) → α := fun i ↦ a i.1
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    simp at hle
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, hij, hne⟩
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact ⟨j.1, Nat.zero_lt_of_lt hlt, i.1, hlt, hij⟩
  · exact absurd (Fin.ext heq) hne
  · exact ⟨i.1, Nat.zero_lt_of_lt hgt, j.1, hgt, hij.symm⟩

lemma seqOrder_mem {α : Type*} [Finite α] (a : ℕ → α) :
    seqOrder a ∈ { m : ℕ | 0 < m ∧ ∃ k < m, a k = a m } :=
  Nat.sInf_mem (exists_collision_of_finite a)

theorem seqOrder_pos {α : Type*} [Finite α] (a : ℕ → α) :
    0 < seqOrder a :=
  (seqOrder_mem a).1

theorem seqOrder_spec {α : Type*} [Finite α] (a : ℕ → α) :
    ∃ k < seqOrder a, a k = a (seqOrder a) :=
  (seqOrder_mem a).2

theorem seqOrder_le_of_collision {α : Type*} {a : ℕ → α} {k m : ℕ}
    (hm : 0 < m) (hkm : k < m) (heq : a k = a m) :
    seqOrder a ≤ m :=
  Nat.sInf_le ⟨hm, k, hkm, heq⟩

/-- All terms `a 0, a 1, ..., a (seqOrder a - 1)` are pairwise distinct. -/
theorem injOn_Iio_seqOrder {α : Type*} (a : ℕ → α) :
    Set.InjOn a (Set.Iio (seqOrder a)) := by
  intro i hi j hj hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hle := seqOrder_le_of_collision (Nat.zero_lt_of_lt hlt) hlt hij
    exact absurd hle (not_le_of_gt hj)
  · rfl
  · have hle := seqOrder_le_of_collision (Nat.zero_lt_of_lt hgt) hgt hij.symm
    exact absurd hle (not_le_of_gt hi)

lemma seqPreperiod_mem {α : Type*} [Finite α] (a : ℕ → α) :
    seqPreperiod a ∈ { k : ℕ | ∃ m > k, a k = a m } := by
  obtain ⟨k, hkm, heq⟩ := seqOrder_spec a
  exact Nat.sInf_mem ⟨k, seqOrder a, hkm, heq⟩

theorem seqPreperiod_lt_seqOrder {α : Type*} [Finite α] (a : ℕ → α) :
    seqPreperiod a < seqOrder a := by
  obtain ⟨k, hkm, heq⟩ := seqOrder_spec a
  exact lt_of_le_of_lt (Nat.sInf_le ⟨seqOrder a, hkm, heq⟩) hkm

theorem seqPreperiod_eq_seqOrder {α : Type*} [Finite α] {a : ℕ → α} (ha : IsDetSeq a) :
    a (seqPreperiod a) = a (seqOrder a) := by
  obtain ⟨k, hkm, heq⟩ := seqOrder_spec a
  have hle : seqPreperiod a ≤ k := Nat.sInf_le ⟨seqOrder a, hkm, heq⟩
  obtain ⟨m, hmgt, hpm⟩ := seqPreperiod_mem a
  have hclaim : ∀ n : ℕ, seqPreperiod a < n → a (seqPreperiod a) = a n →
      a (seqPreperiod a) = a (seqOrder a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn hpn
      have hord_le : seqOrder a ≤ n :=
        seqOrder_le_of_collision (Nat.zero_lt_of_lt hn) hn hpn
      rcases eq_or_lt_of_le hord_le with rfl | hlt_n
      · exact hpn
      · let d := seqOrder a - k
        have hd_pos : 1 ≤ d := by omega
        have hk_le : k ≤ n - d := by omega
        have hstep := ha.add heq ((n - d) - k)
        have h1 : k + ((n - d) - k) = n - d := Nat.add_sub_of_le hk_le
        have h2 : seqOrder a + ((n - d) - k) = n := by omega
        rw [h1, h2] at hstep
        have hpn' : a (seqPreperiod a) = a (n - d) := hpn.trans hstep.symm
        have hlt_pre : seqPreperiod a < n - d := by omega
        exact ih (n - d) (by omega) hlt_pre hpn'
  exact hclaim m hmgt hpm

theorem seqPeriod_pos {α : Type*} [Finite α] (a : ℕ → α) :
    0 < seqPeriod a :=
  Nat.sub_pos_of_lt (seqPreperiod_lt_seqOrder a)

/-- From index `seqPreperiod a` onwards, `a` is periodic with period `seqPeriod a`. -/
theorem seq_periodic_from_preperiod {α : Type*} [Finite α] {a : ℕ → α} (ha : IsDetSeq a)
    {k : ℕ} (hk : seqPreperiod a ≤ k) :
    a (k + seqPeriod a) = a k := by
  have heq := seqPreperiod_eq_seqOrder ha
  have hstep := ha.add heq (k - seqPreperiod a)
  have h1 : seqPreperiod a + (k - seqPreperiod a) = k := Nat.add_sub_of_le hk
  have h2 : seqOrder a + (k - seqPreperiod a) = k + seqPeriod a := by
    have hlt := seqPreperiod_lt_seqOrder a
    unfold seqPeriod
    omega
  rw [h1, h2] at hstep
  exact hstep.symm

theorem seq_periodic_mul {α : Type*} [Finite α] {a : ℕ → α} (ha : IsDetSeq a)
    {k : ℕ} (hk : seqPreperiod a ≤ k) (t : ℕ) :
    a (k + t * seqPeriod a) = a k := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, seq_periodic_from_preperiod ha (by omega), ih]

/-- When the preperiod is positive, `seqPreperiod a - 1` is the largest index `m` whose value
never reappears at any `k > m`. -/
theorem seqPreperiod_eq_sSup_add_one {α : Type*} [Finite α] {a : ℕ → α} (ha : IsDetSeq a)
    (hpos : 0 < seqPreperiod a) :
    seqPreperiod a = sSup { m : ℕ | ∀ k > m, a k ≠ a m } + 1 := by
  set S := { m : ℕ | ∀ k > m, a k ≠ a m }
  have hmem : seqPreperiod a - 1 ∈ S := by
    intro k hk heq
    have hle : seqPreperiod a ≤ seqPreperiod a - 1 := Nat.sInf_le ⟨k, hk, heq.symm⟩
    omega
  have hub : ∀ m ∈ S, m ≤ seqPreperiod a - 1 := by
    intro m hm
    by_contra hgt
    push Not at hgt
    have hm_ge : seqPreperiod a ≤ m := by omega
    have hper := seq_periodic_from_preperiod ha hm_ge
    exact hm (m + seqPeriod a) (Nat.lt_add_of_pos_right (seqPeriod_pos a)) hper
  have hsup : sSup S = seqPreperiod a - 1 :=
    le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨seqPreperiod a - 1, hub⟩ hmem)
  omega

end SequenceOrder

section ElementOrder

/-- The **order** `ord(g)` of a monoid element `g`, defined as `seqOrder (fun k ↦ g ^ k)`. -/
noncomputable def elemOrder {M : Type*} [Monoid M] (g : M) : ℕ :=
  seqOrder fun k ↦ g ^ k

theorem elemOrder_def {M : Type*} [Monoid M] (g : M) :
    elemOrder g = seqOrder fun k ↦ g ^ k :=
  rfl

theorem elemOrder_spec {M : Type*} [Monoid M] [Finite M] (g : M) :
    ∃ k < elemOrder g, g ^ k = g ^ elemOrder g :=
  seqOrder_spec fun k ↦ g ^ k

/-- The **preperiod** `pr(g)` of a monoid element `g`. -/
noncomputable def elemPreperiod {M : Type*} [Monoid M] (g : M) : ℕ :=
  seqPreperiod fun k ↦ g ^ k

/-- The **period** `per(g)` of a monoid element `g`. -/
noncomputable def elemPeriod {M : Type*} [Monoid M] (g : M) : ℕ :=
  seqPeriod fun k ↦ g ^ k

lemma isDetSeq_pow {M : Type*} [Monoid M] (g : M) : IsDetSeq fun k ↦ g ^ k := by
  intro n m h
  simp only [pow_succ, h]

theorem elemOrder_pos {M : Type*} [Monoid M] [Finite M] (g : M) : 0 < elemOrder g :=
  seqOrder_pos fun k ↦ g ^ k

theorem pow_injOn_Iio_elemOrder {M : Type*} [Monoid M] (g : M)
    {i j : ℕ} (hi : i < elemOrder g) (hj : j < elemOrder g) (heq : g ^ i = g ^ j) :
    i = j :=
  injOn_Iio_seqOrder (fun k ↦ g ^ k) hi hj heq

theorem elemOrder_le_of_pow_eq {M : Type*} [Monoid M] {g : M} {k m : ℕ}
    (hm : 0 < m) (hkm : k < m) (heq : g ^ k = g ^ m) :
    elemOrder g ≤ m :=
  seqOrder_le_of_collision hm hkm heq

theorem elemOrder_le_card {M : Type*} [Monoid M] [Finite M] (g : M) :
    elemOrder g ≤ Nat.card M := by
  classical
  cases nonempty_fintype M
  rw [Nat.card_eq_fintype_card]
  have hinj : Set.InjOn (fun k : ℕ ↦ g ^ k) (Finset.range (elemOrder g)) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact pow_injOn_Iio_elemOrder g hi hj hij
  have hcard := Finset.card_image_of_injOn hinj
  rw [Finset.card_range] at hcard
  rw [← hcard]
  exact Finset.card_le_univ _

/-- The preperiod of an element in a finite monoid is strictly less than its order. -/
theorem elemPreperiod_lt_elemOrder {M : Type*} [Monoid M] [Finite M] (g : M) :
    elemPreperiod g < elemOrder g :=
  seqPreperiod_lt_seqOrder fun k ↦ g ^ k

/-- The period of an element in a finite monoid is strictly positive. -/
theorem elemPeriod_pos {M : Type*} [Monoid M] [Finite M] (g : M) :
    0 < elemPeriod g :=
  seqPeriod_pos fun k ↦ g ^ k

/-- In a finite monoid, `g ^ elemPreperiod g = g ^ elemOrder g`. -/
theorem elemPow_preperiod_eq_order {M : Type*} [Monoid M] [Finite M] (g : M) :
    g ^ elemPreperiod g = g ^ elemOrder g :=
  seqPreperiod_eq_seqOrder (isDetSeq_pow g)

/-- From the preperiod onwards, powers of `g` are periodic with period `elemPeriod g`. -/
theorem elemPow_periodic_from_preperiod {M : Type*} [Monoid M] [Finite M] (g : M)
    {s : ℕ} (hs : elemPreperiod g ≤ s) :
    g ^ (s + elemPeriod g) = g ^ s :=
  seq_periodic_from_preperiod (isDetSeq_pow g) hs

/-- Exponents strictly below `elemPreperiod g` are uniquely determined by their power `g ^ k`. -/
theorem pow_eq_imp_eq_of_lt_elemPreperiod {M : Type*} [Monoid M] (g : M)
    {k x : ℕ} (hk : k < elemPreperiod g) (heq : g ^ x = g ^ k) :
    x = k := by
  rcases lt_trichotomy x k with hlt | rfl | hgt
  · have hle : elemPreperiod g ≤ x := Nat.sInf_le ⟨k, hlt, heq⟩
    omega
  · rfl
  · have hle : elemPreperiod g ≤ k := Nat.sInf_le ⟨x, hgt, heq.symm⟩
    omega

/-- **Conjugation invariance of order**: for any unit `u : Mˣ` and `a : M`,
`ord(u * a * u⁻¹) = ord(a)`. -/
theorem elemOrder_conj {M : Type*} [Monoid M] (u : Mˣ) (a : M) :
    elemOrder ((u : M) * a * (u⁻¹ : Mˣ)) = elemOrder a := by
  have hpow : ∀ k : ℕ, ((u : M) * a * (u⁻¹ : Mˣ)) ^ k = (u : M) * a ^ k * (u⁻¹ : Mˣ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp [mul_assoc]
  have heq_iff : ∀ k m : ℕ,
      ((u : M) * a * (u⁻¹ : Mˣ)) ^ k = ((u : M) * a * (u⁻¹ : Mˣ)) ^ m ↔ a ^ k = a ^ m := by
    intro k m
    rw [hpow k, hpow m]
    constructor
    · intro h
      have h1 := congrArg (fun x ↦ (u⁻¹ : Mˣ) * x * (u : M)) h
      simpa [mul_assoc] using h1
    · intro h
      rw [h]
  simp only [elemOrder, seqOrder, heq_iff]

end ElementOrder

section LandauFunction

/-- **Landau's function** `g(n)`: alias for `Equiv.Perm.landau n`, the maximum order of a
permutation in `Equiv.Perm (Fin n)`. -/
noncomputable abbrev landauFunction (n : ℕ) : ℕ :=
  Equiv.Perm.landau n

theorem landauFunction_def (n : ℕ) :
    landauFunction n = sSup (Set.range fun σ : Equiv.Perm (Fin n) ↦ orderOf σ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_orderOf_eq_landau n
    dsimp only [landauFunction]
    rw [← hσ]
    exact le_csSup (Set.finite_range _).bddAbove ⟨σ, rfl⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨σ, rfl⟩
    exact Equiv.Perm.orderOf_le_landau σ

theorem orderOf_le_landauFunction {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    orderOf σ ≤ landauFunction n :=
  Equiv.Perm.orderOf_le_landau σ

theorem landauFunction_pos (n : ℕ) : 0 < landauFunction n :=
  Equiv.Perm.one_le_landau n

theorem exists_perm_orderOf_eq_landauFunction (n : ℕ) :
    ∃ σ : Equiv.Perm (Fin n), orderOf σ = landauFunction n :=
  Equiv.Perm.exists_orderOf_eq_landau n

end LandauFunction

end Papers.arxiv_2505_00664
