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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Atoms
public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.RingTheory.LittleWedderburn

/-!
# Monico's Classification of Finite Congruence-Simple Semirings

This module proves Monico's classification theorem (Theorem 9, Monico 2004 Theorem 4.1) for
finite, additively commutative, congruence-simple semirings (Definition 7).

## Main declarations

- `Papers.«arxiv-2505.00664».monico_classification`: every finite additively commutative
  congruence-simple semiring has order `≤ 2`, admits a bijective non-unital ring homomorphism onto
  `Matrix (Fin n) (Fin n) F` over a finite field `F`, is a zero-multiplication ring of prime
  order, is additively idempotent, or contains an absorbing element `inf` with `R + R = {inf}`.

## Source correspondence

- Definition 7 (`Circulant_key_exchange_revised.tex`, line 170): additively commutative semiring
  structure (`AddCommSemigroup`, `Semigroup`, `LeftDistribClass`, `RightDistribClass`).
- Theorem 9 (`Circulant_key_exchange_revised.tex`, line 186, Monico 2004 Theorem 4.1):
  `monico_classification`.
-/

@[expose] public section

namespace Papers.arxiv_2505_00664

open scoped BigOperators

section MonicoClassification

private def greenHCongr (R : Type*) [AddCommSemigroup R] [Semigroup R]
    [LeftDistribClass R] [RightDistribClass R] : RingCon R where
  r x y := x = y ∨ ∃ u v : R, x + u = y ∧ y + v = x
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨u, v, h1, h2⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨v, u, h2, h1⟩
      trans := by
        rintro x y z (rfl | ⟨u₁, v₁, h1, h2⟩) hyz
        · exact hyz
        · rcases hyz with rfl | ⟨u₂, v₂, h3, h4⟩
          · exact Or.inr ⟨u₁, v₁, h1, h2⟩
          · exact Or.inr ⟨u₁ + u₂, v₂ + v₁,
              by rw [← add_assoc, h1, h3], by rw [← add_assoc, h4, h2]⟩ }
  add' := by
    rintro w x y z (rfl | ⟨u₁, v₁, h1, h2⟩) (rfl | ⟨u₂, v₂, h3, h4⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨u₂, v₂,
        by calc
          (w + y) + u₂ = w + (y + u₂) := add_assoc w y u₂
          _ = w + z := by rw [h3],
        by calc
          (w + z) + v₂ = w + (z + v₂) := add_assoc w z v₂
          _ = w + y := by rw [h4]⟩
    · exact Or.inr ⟨u₁, v₁,
        by rw [add_right_comm, h1], by rw [add_right_comm, h2]⟩
    · exact Or.inr ⟨u₁ + u₂, v₁ + v₂,
        by calc
          (w + y) + (u₁ + u₂) = (w + u₁) + (y + u₂) := add_add_add_comm w y u₁ u₂
          _ = x + z := by rw [h1, h3],
        by calc
          (x + z) + (v₁ + v₂) = (x + v₁) + (z + v₂) := add_add_add_comm x z v₁ v₂
          _ = w + y := by rw [h2, h4]⟩
  mul' := by
    rintro w x y z (rfl | ⟨u₁, v₁, h1, h2⟩) (rfl | ⟨u₂, v₂, h3, h4⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨w * u₂, w * v₂,
        by rw [← left_distrib, h3], by rw [← left_distrib, h4]⟩
    · exact Or.inr ⟨u₁ * y, v₁ * y,
        by rw [← right_distrib, h1], by rw [← right_distrib, h2]⟩
    · exact Or.inr ⟨u₁ * y + x * u₂, v₁ * z + w * v₂,
        by calc
          w * y + (u₁ * y + x * u₂) = (w * y + u₁ * y) + x * u₂ := (add_assoc _ _ _).symm
          _ = (w + u₁) * y + x * u₂ := by rw [right_distrib]
          _ = x * y + x * u₂ := by rw [h1]
          _ = x * (y + u₂) := (left_distrib _ _ _).symm
          _ = x * z := by rw [h3],
        by calc
          x * z + (v₁ * z + w * v₂) = (x * z + v₁ * z) + w * v₂ := (add_assoc _ _ _).symm
          _ = (x + v₁) * z + w * v₂ := by rw [right_distrib]
          _ = w * z + w * v₂ := by rw [h2]
          _ = w * (z + v₂) := (left_distrib _ _ _).symm
          _ = w * y := by rw [h4]⟩

private def sumSquareCongr (R : Type*) [AddCommSemigroup R] [Semigroup R]
    [LeftDistribClass R] [RightDistribClass R] : RingCon R where
  r x y := x = y ∨ ((∃ a b : R, a + b = x) ∧ (∃ c d : R, c + d = y))
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | ⟨h1, h2⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h2, h1⟩
      trans := by
        rintro x y z hx hyz
        rcases hx with rfl | ⟨h1, _⟩
        · exact hyz
        · rcases hyz with rfl | ⟨_, h4⟩
          · exact Or.inr ⟨h1, ‹_›⟩
          · exact Or.inr ⟨h1, h4⟩ }
  add' := by
    intro w x y z _ _
    exact Or.inr ⟨⟨w, y, rfl⟩, ⟨x, z, rfl⟩⟩
  mul' := by
    rintro w x y z (rfl | ⟨⟨a, b, rfl⟩, ⟨c, d, rfl⟩⟩) hyz
    · rcases hyz with rfl | ⟨⟨e, f, rfl⟩, ⟨g, h, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨w * e, w * f, (left_distrib w e f).symm⟩,
          ⟨w * g, w * h, (left_distrib w g h).symm⟩⟩
    · exact Or.inr ⟨⟨a * y, b * y, (right_distrib a b y).symm⟩,
        ⟨c * z, d * z, (right_distrib c d z).symm⟩⟩

private def doubleCongr (R : Type*) [AddCommSemigroup R] [Semigroup R]
    [LeftDistribClass R] [RightDistribClass R] : RingCon R where
  r x y := x + x = y + y
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun h1 h2 ↦ h1.trans h2 }
  add' := by
    intro w x y z h1 h2
    calc
      (w + y) + (w + y) = (w + w) + (y + y) := add_add_add_comm w y w y
      _ = (x + x) + (z + z) := by rw [h1, h2]
      _ = (x + z) + (x + z) := add_add_add_comm x x z z
  mul' := by
    intro w x y z h1 h2
    calc
      w * y + w * y = w * (y + y) := (left_distrib w y y).symm
      _ = w * (z + z) := by rw [h2]
      _ = w * z + w * z := left_distrib w z z
      _ = (w + w) * z := (right_distrib w w z).symm
      _ = (x + x) * z := by rw [h1]
      _ = x * z + x * z := right_distrib x x z

private def pnatMul {R : Type*} [Add R] (n : ℕ) (x : R) : R :=
  Nat.rec x (fun _ acc ↦ acc + x) n

private lemma pnatMul_zero {R : Type*} [Add R] (x : R) : pnatMul 0 x = x := rfl

private lemma pnatMul_succ {R : Type*} [Add R] (n : ℕ) (x : R) :
    pnatMul (n + 1) x = pnatMul n x + x := rfl

private lemma pnatMul_add {R : Type*} [AddSemigroup R] (m n : ℕ) (x : R) :
    pnatMul (m + n + 1) x = pnatMul m x + pnatMul n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show m + (n + 1) + 1 = (m + n + 1) + 1 by omega, pnatMul_succ, ih, pnatMul_succ,
      add_assoc]

private lemma pnatMul_two_mul_add_one {R : Type*} [AddCommSemigroup R] (m : ℕ) (x : R) :
    pnatMul (2 * m + 1) x = pnatMul m x + pnatMul m x := by
  rw [show 2 * m + 1 = m + m + 1 by omega, pnatMul_add]

private def finSum {R : Type*} [Add R] : ∀ {k : ℕ}, (Fin (k + 1) → R) → R
  | 0, f => f 0
  | _ + 1, f => finSum (fun i ↦ f i.castSucc) + f (Fin.last _)

private lemma monico_branch_bot {R : Type*} [AddCommSemigroup R] [Semigroup R]
    [LeftDistribClass R] [RightDistribClass R]
    [Finite R] [Nonempty R] [IsSimpleOrder (RingCon R)] (hgreen : greenHCongr R = ⊥) :
    Nat.card R ≤ 2 ∨
    (∀ x : R, x + x = x) ∨
    (∃ inf : R, (∀ x : R, x * inf = inf ∧ inf * x = inf) ∧ ∀ x y : R, x + y = inf) := by
  cases nonempty_fintype R
  obtain ⟨x₀⟩ : Nonempty R := inferInstance
  rcases eq_bot_or_eq_top (sumSquareCongr R) with hss_bot | hss_top
  · right; right
    let inf := x₀ + x₀
    have hall_sum : ∀ x y : R, x + y = inf := by
      intro x y
      have hrel : sumSquareCongr R (x + y) inf :=
        Or.inr ⟨⟨x, y, rfl⟩, ⟨x₀, x₀, rfl⟩⟩
      rw [hss_bot] at hrel
      exact hrel
    refine ⟨inf, fun x ↦ ⟨?_, ?_⟩, hall_sum⟩
    · calc
        x * inf = x * (inf + inf) := by rw [hall_sum inf inf]
        _ = x * inf + x * inf := left_distrib x inf inf
        _ = inf := hall_sum (x * inf) (x * inf)
    · calc
        inf * x = (inf + inf) * x := by rw [hall_sum inf inf]
        _ = inf * x + inf * x := right_distrib inf inf x
        _ = inf := hall_sum (inf * x) (inf * x)
  · rcases eq_bot_or_eq_top (doubleCongr R) with hd_bot | hd_top
    · right; left
      intro x
      have hinj : Function.Injective fun u : R ↦ u + u := by
        intro u v huv
        have hrel : doubleCongr R u v := huv
        rw [hd_bot] at hrel
        exact hrel
      have hex : ∃ a : ℕ, ∃ d : ℕ, 0 < d ∧ pnatMul a x = pnatMul (a + d) x := by
        let f : Fin (Fintype.card R + 1) → R := fun i ↦ pnatMul i.1 x
        have hnotinj : ¬ Function.Injective f := by
          intro h
          have := Fintype.card_le_of_injective f h
          simp at this
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        rcases hnotinj with ⟨i, j, hij, hne⟩
        rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
        · exact ⟨i.1, j.1 - i.1, Nat.sub_pos_of_lt hlt,
            by rw [Nat.add_sub_of_le (le_of_lt hlt)]; exact hij⟩
        · exact absurd (Fin.ext heq) hne
        · exact ⟨j.1, i.1 - j.1, Nat.sub_pos_of_lt hgt,
            by rw [Nat.add_sub_of_le (le_of_lt hgt)]; exact hij.symm⟩
      classical
      let a₀ := Nat.find hex
      obtain ⟨d, hd_pos, ha_eq⟩ := Nat.find_spec hex
      have ha0 : a₀ = 0 := by
        by_contra hne0
        have ha_pos : 1 ≤ a₀ := Nat.one_le_iff_ne_zero.mpr hne0
        have h2a : 2 * (a₀ - 1) + 1 ≥ a₀ := by omega
        have hperiod_ge : ∀ m : ℕ, a₀ ≤ m → pnatMul m x = pnatMul (m + d) x := by
          intro m hm
          rcases eq_or_lt_of_le hm with rfl | hlt
          · exact ha_eq
          · have hdiff1 : m = a₀ + (m - a₀ - 1) + 1 := by omega
            have hdiff2 : m + d = (a₀ + d) + (m - a₀ - 1) + 1 := by omega
            have hs1 : pnatMul (a₀ + (m - a₀ - 1) + 1) x =
                pnatMul a₀ x + pnatMul (m - a₀ - 1) x := pnatMul_add a₀ (m - a₀ - 1) x
            have hs2 : pnatMul ((a₀ + d) + (m - a₀ - 1) + 1) x =
                pnatMul (a₀ + d) x + pnatMul (m - a₀ - 1) x :=
              pnatMul_add (a₀ + d) (m - a₀ - 1) x
            calc
              pnatMul m x = pnatMul (a₀ + (m - a₀ - 1) + 1) x :=
                congrArg (fun k ↦ pnatMul k x) hdiff1
              _ = pnatMul a₀ x + pnatMul (m - a₀ - 1) x := hs1
              _ = pnatMul (a₀ + d) x + pnatMul (m - a₀ - 1) x := by rw [ha_eq]
              _ = pnatMul ((a₀ + d) + (m - a₀ - 1) + 1) x := hs2.symm
              _ = pnatMul (m + d) x := congrArg (fun k ↦ pnatMul k x) hdiff2.symm
        have h2d : pnatMul (2 * (a₀ - 1) + 1) x = pnatMul (2 * (a₀ - 1 + d) + 1) x := by
          have hstep1 := hperiod_ge (2 * (a₀ - 1) + 1) h2a
          have hstep2 := hperiod_ge (2 * (a₀ - 1) + 1 + d) (by omega)
          have hidx : 2 * (a₀ - 1 + d) + 1 = 2 * (a₀ - 1) + 1 + d + d := by omega
          rw [hidx]
          exact hstep1.trans hstep2
        rw [pnatMul_two_mul_add_one, pnatMul_two_mul_add_one] at h2d
        exact Nat.find_min hex (by omega : a₀ - 1 < a₀) ⟨d, hd_pos, hinj h2d⟩
      change pnatMul a₀ x = pnatMul (a₀ + d) x at ha_eq
      rw [ha0, zero_add, pnatMul_zero] at ha_eq
      have hrel : greenHCongr R x (x + x) := by
        rcases eq_or_ne d 1 with rfl | hd_ne1
        · exact Or.inl ha_eq
        · rcases eq_or_ne d 2 with rfl | hd_ne2
          · exact Or.inr ⟨x, x, rfl, ha_eq.symm⟩
          · have hd3 : 3 ≤ d := by omega
            refine Or.inr ⟨pnatMul d x, pnatMul (d - 2) x, ?_, ?_⟩
            · rw [← ha_eq]
            · calc
                (x + x) + pnatMul (d - 2) x = pnatMul 1 x + pnatMul (d - 2) x := rfl
                _ = pnatMul (1 + (d - 2) + 1) x := (pnatMul_add 1 (d - 2) x).symm
                _ = pnatMul d x := congrArg (fun k ↦ pnatMul k x) (by omega)
                _ = x := ha_eq.symm
      rw [hgreen] at hrel
      exact hrel.symm
    · left
      let inf := x₀ + x₀
      have hconst : ∀ u : R, u + u = inf := by
        intro u
        have hrel : doubleCongr R u x₀ := by rw [hd_top]; trivial
        exact hrel
      have hall_sum_univ : ∀ z : R, ∃ a b : R, a + b = z := by
        intro z
        have hrel : sumSquareCongr R z (x₀ + x₀) := by rw [hss_top]; trivial
        change z = x₀ + x₀ ∨ _ at hrel
        rcases hrel with rfl | ⟨hab, _⟩
        · exact ⟨x₀, x₀, rfl⟩
        · exact hab
      have hinf_abs : ∀ z : R, inf + z = inf := by
        intro z
        have hrel : greenHCongr R (z + inf) inf := by
          refine Or.inr ⟨z, z, ?_, add_comm inf z⟩
          calc
            (z + inf) + z = (z + z) + inf := by ac_rfl
            _ = inf + inf := by rw [hconst z]
            _ = inf := hconst inf
        rw [hgreen] at hrel
        rw [add_comm]
        exact hrel
      have hsum_k : ∀ k : ℕ, ∀ z : R, ∃ f : Fin (k + 1) → R, finSum f = z := by
        intro k
        induction k with
        | zero =>
          intro z
          exact ⟨fun _ ↦ z, rfl⟩
        | succ k ih =>
          intro z
          obtain ⟨a, b, rfl⟩ := hall_sum_univ z
          obtain ⟨f, hf⟩ := ih a
          refine ⟨Fin.snoc f b, ?_⟩
          simp [finSum, Fin.snoc_castSucc, Fin.snoc_last, hf]
      have hall_eq_inf : ∀ z : R, z = inf := by
        intro z
        obtain ⟨f, hf⟩ := hsum_k (Fintype.card R) z
        have hnotinj : ¬ Function.Injective f := by
          intro h
          have := Fintype.card_le_of_injective f h
          simp at this
        rw [← hf]
        have hrec : ∀ (m : ℕ) (g : Fin (m + 1) → R),
            (∃ i j : Fin (m + 1), i < j ∧ g i = g j) → finSum g = inf := by
          intro m
          induction m with
          | zero =>
            intro g ⟨i, j, hij, _⟩
            omega
          | succ m ihm =>
            intro g ⟨i, j, hij, hgeq⟩
            by_cases hj_last : j = Fin.last (m + 1)
            · subst hj_last
              have hi_lt : i.1 ≤ m := by omega
              let i' : Fin (m + 1) := ⟨i.1, by omega⟩
              have hi_eq : i = i'.castSucc := Fin.ext rfl
              rw [hi_eq] at hgeq
              have h_extract : ∀ (r : ℕ) (h : Fin (r + 1) → R) (idx : Fin (r + 1)),
                  finSum h = h idx ∨ ∃ w : R, finSum h = h idx + w := by
                intro r
                induction r with
                | zero =>
                  intro h idx
                  have h0 : idx = 0 := Fin.ext (by omega)
                  subst h0
                  exact Or.inl rfl
                | succ r ihr =>
                  intro h idx
                  refine Fin.lastCases ?_ ?_ idx
                  · exact Or.inr ⟨finSum fun q ↦ h q.castSucc, by simp [finSum, add_comm]⟩
                  · intro q
                    rcases ihr (fun s ↦ h s.castSucc) q with h1 | ⟨w, h2⟩
                    · exact Or.inr ⟨h (Fin.last (r + 1)), by simp [finSum, h1]⟩
                    · exact Or.inr ⟨w + h (Fin.last (r + 1)), by simp [finSum, h2, add_assoc]⟩
              simp only [finSum]
              rcases h_extract m (fun q ↦ g q.castSucc) i' with h1 | ⟨w, h2⟩
              · calc
                  finSum (fun q ↦ g q.castSucc) + g (Fin.last (m + 1))
                      = g i'.castSucc + g i'.castSucc := by rw [h1, ← hgeq]
                  _ = inf := hconst _
              · calc
                  finSum (fun q ↦ g q.castSucc) + g (Fin.last (m + 1))
                      = (g i'.castSucc + w) + g i'.castSucc := by rw [h2, ← hgeq]
                  _ = (g i'.castSucc + g i'.castSucc) + w := add_right_comm _ _ _
                  _ = inf + w := by rw [hconst]
                  _ = inf := hinf_abs w
            · have hj_le : j.1 ≤ m := by
                have : j.1 ≠ m + 1 := fun h ↦ hj_last (Fin.ext h)
                omega
              let i' : Fin (m + 1) := ⟨i.1, by omega⟩
              let j' : Fin (m + 1) := ⟨j.1, by omega⟩
              have hprev := ihm (fun q ↦ g q.castSucc) ⟨i', j', hij, hgeq⟩
              simp only [finSum, hprev]
              exact hinf_abs _
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        rcases hnotinj with ⟨i, j, hij, hne⟩
        rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
        · exact hrec (Fintype.card R) f ⟨i, j, hlt, hij⟩
        · exact absurd (Fin.ext heq) hne
        · exact hrec (Fintype.card R) f ⟨j, i, hgt, hij.symm⟩
      have hcard1 : Fintype.card R ≤ 1 :=
        Fintype.card_le_one_iff_subsingleton.mpr
          ⟨fun a b ↦ (hall_eq_inf a).trans (hall_eq_inf b).symm⟩
      rw [Nat.card_eq_fintype_card]
      omega

private def submoduleCongr {R : Type*} [NonUnitalRing R] (I : AddSubgroup R)
    (hL : ∀ r x : R, x ∈ I → r * x ∈ I) (hR : ∀ r x : R, x ∈ I → x * r ∈ I) : RingCon R where
  r x y := x - y ∈ I
  iseqv :=
    { refl := fun x ↦ by simp
      symm := fun h ↦ by simpa using I.neg_mem h
      trans := fun h1 h2 ↦ by simpa using I.add_mem h1 h2 }
  add' := by
    intro w x y z h1 h2
    have heq : (w + y) - (x + z) = (w - x) + (y - z) := by abel
    rw [heq]
    exact I.add_mem h1 h2
  mul' := by
    intro w x y z h1 h2
    have heq : w * y - x * z = (w - x) * y + x * (y - z) := by
      calc
        w * y - x * z = (w * y - x * y) + (x * y - x * z) := (sub_add_sub_cancel _ _ _).symm
        _ = (w - x) * y + x * (y - z) := by rw [sub_mul, mul_sub]
    rw [heq]
    exact I.add_mem (hR y _ h1) (hL x _ h2)

private structure SimpleEnd {R : Type*} [NonUnitalRing R] (M : AddSubgroup R)
    (hM : ∀ r x : R, x ∈ M → r * x ∈ M) where
  toFun : M →+ M
  map_smul' : ∀ (r : R) (m : M),
    toFun ⟨r * m.1, hM r m.1 m.2⟩ = ⟨r * (toFun m).1, hM r _ (toFun m).2⟩

private lemma SimpleEnd.ext {R : Type*} [NonUnitalRing R] {M : AddSubgroup R}
    {hM : ∀ r x : R, x ∈ M → r * x ∈ M} {f g : SimpleEnd M hM}
    (h : ∀ m : M, f.toFun m = g.toFun m) : f = g := by
  cases f
  cases g
  congr 1
  exact DFunLike.ext _ _ h

private instance {R : Type*} [NonUnitalRing R] (M : AddSubgroup R)
    (hM : ∀ r x : R, x ∈ M → r * x ∈ M) : Zero (SimpleEnd M hM) where
  zero := ⟨0, fun _ _ ↦ by ext; simp⟩

private instance {R : Type*} [NonUnitalRing R] (M : AddSubgroup R)
    (hM : ∀ r x : R, x ∈ M → r * x ∈ M) : One (SimpleEnd M hM) where
  one := ⟨AddMonoidHom.id M, fun _ _ ↦ rfl⟩

private instance {R : Type*} [NonUnitalRing R] (M : AddSubgroup R)
    (hM : ∀ r x : R, x ∈ M → r * x ∈ M) : Add (SimpleEnd M hM) where
  add f g := ⟨f.toFun + g.toFun, fun r m ↦ by
    ext
    have hf := congrArg Subtype.val (f.map_smul' r m)
    have hg := congrArg Subtype.val (g.map_smul' r m)
    simp [mul_add, hf, hg]⟩

private instance {R : Type*} [NonUnitalRing R] (M : AddSubgroup R)
    (hM : ∀ r x : R, x ∈ M → r * x ∈ M) : Neg (SimpleEnd M hM) where
  neg f := ⟨-f.toFun, fun r m ↦ by
    ext
    have hf := congrArg Subtype.val (f.map_smul' r m)
    simp [hf]⟩

private instance {R : Type*} [NonUnitalRing R] (M : AddSubgroup R)
    (hM : ∀ r x : R, x ∈ M → r * x ∈ M) : Mul (SimpleEnd M hM) where
  mul f g := ⟨f.toFun.comp g.toFun, fun r m ↦ by
    simp only [AddMonoidHom.comp_apply, g.map_smul', f.map_smul']⟩

private instance {R : Type*} [NonUnitalRing R] (M : AddSubgroup R)
    (hM : ∀ r x : R, x ∈ M → r * x ∈ M) : Ring (SimpleEnd M hM) where
  add_assoc f g h := SimpleEnd.ext fun m ↦ add_assoc (f.toFun m) (g.toFun m) (h.toFun m)
  zero_add f := SimpleEnd.ext fun m ↦ zero_add (f.toFun m)
  add_zero f := SimpleEnd.ext fun m ↦ add_zero (f.toFun m)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel f := SimpleEnd.ext fun m ↦ neg_add_cancel (f.toFun m)
  add_comm f g := SimpleEnd.ext fun m ↦ add_comm (f.toFun m) (g.toFun m)
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  left_distrib f g h := SimpleEnd.ext fun m ↦ map_add f.toFun (g.toFun m) (h.toFun m)
  right_distrib _ _ _ := rfl
  zero_mul _ := rfl
  mul_zero f := SimpleEnd.ext fun _ ↦ map_zero f.toFun

private lemma monico_branch_matrix.{u} {R : Type u} [NonUnitalRing R] [Finite R]
    [IsSimpleOrder (RingCon R)] (hmul : ∃ a b : R, a * b ≠ 0) :
    ∃ (n : ℕ) (F : Type u) (_ : Field F) (_ : Fintype F),
      1 ≤ n ∧ ∃ f : R ≃ Matrix (Fin n) (Fin n) F,
        (∀ x y : R, f (x + y) = f x + f y) ∧ ∀ x y : R, f (x * y) = f x * f y := by
  classical
  cases nonempty_fintype R
  have : Finite (AddSubgroup R) :=
    Finite.of_injective (fun I : AddSubgroup R ↦ (I : Set R)) SetLike.coe_injective
  have : Fintype (AddSubgroup R) := Fintype.ofFinite (AddSubgroup R)
  have hideal_dichot : ∀ (I : AddSubgroup R),
      (∀ r x : R, x ∈ I → r * x ∈ I) → (∀ r x : R, x ∈ I → x * r ∈ I) → I = ⊥ ∨ I = ⊤ := by
    intro I hL hR
    rcases eq_bot_or_eq_top (submoduleCongr I hL hR) with hbot | htop
    · left
      ext x
      simp only [AddSubgroup.mem_bot]
      constructor
      · intro hx
        have hrel : submoduleCongr I hL hR x 0 := by simpa [submoduleCongr] using hx
        rw [hbot] at hrel
        exact hrel
      · rintro rfl; exact I.zero_mem
    · right
      ext x
      simp only [AddSubgroup.mem_top, iff_true]
      have hrel : submoduleCongr I hL hR x 0 := by rw [htop]; trivial
      simpa [submoduleCongr] using hrel
  let I₀ : AddSubgroup R :=
    { carrier := { x : R | ∀ r : R, r * x = 0 }
      zero_mem' := fun r ↦ mul_zero r
      add_mem' := fun hx hy r ↦ by rw [mul_add, hx r, hy r, add_zero]
      neg_mem' := fun hx r ↦ by rw [mul_neg, hx r, neg_zero] }
  have hI₀_bot : I₀ = ⊥ := by
    rcases hideal_dichot I₀
      (fun r x hx s ↦ by rw [← mul_assoc, hx (s * r)])
      (fun r x hx s ↦ by rw [← mul_assoc, hx s, zero_mul]) with hbot | htop
    · exact hbot
    · obtain ⟨a, b, hab⟩ := hmul
      have hb : b ∈ I₀ := by rw [htop]; trivial
      exact absurd (hb a) hab
  let S : Finset (AddSubgroup R) :=
    Finset.univ.filter fun I : AddSubgroup R ↦ (∀ r x : R, x ∈ I → r * x ∈ I) ∧ I ≠ ⊥
  have hS_ne : S.Nonempty := by
    refine ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ _ ↦ trivial, fun hbot ↦ ?_⟩⟩
    obtain ⟨a, b, hab⟩ := hmul
    have ha : a ∈ (⊥ : AddSubgroup R) := by rw [← hbot]; trivial
    rw [AddSubgroup.mem_bot] at ha
    exact hab (by rw [ha, zero_mul])
  obtain ⟨M, hM_mem, hM_min⟩ := Finset.exists_min_image S (fun I ↦ Fintype.card I) hS_ne
  obtain ⟨hM_left, hM_ne⟩ := (Finset.mem_filter.mp hM_mem).2
  have hM_simple : ∀ m ∈ M, m ≠ 0 → ∀ y ∈ M, ∃ r : R, r * m = y := by
    intro m hm hm0 y hy
    have hm_not_I₀ : m ∉ I₀ := by
      rw [hI₀_bot, AddSubgroup.mem_bot]
      exact hm0
    have hm_not_all : ¬ ∀ r : R, r * m = 0 := fun hall ↦ hm_not_I₀ hall
    push Not at hm_not_all
    obtain ⟨r₀, hr₀⟩ := hm_not_all
    let Rm : AddSubgroup R :=
      { carrier := { x : R | ∃ r : R, r * m = x }
        zero_mem' := ⟨0, zero_mul m⟩
        add_mem' := by rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩; exact ⟨r₁ + r₂, add_mul r₁ r₂ m⟩
        neg_mem' := by rintro _ ⟨r₁, rfl⟩; exact ⟨-r₁, neg_mul r₁ m⟩ }
    have hRm_le : Rm ≤ M := by
      rintro _ ⟨r, rfl⟩
      exact hM_left r m hm
    have hRm_in_S : Rm ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rintro s _ ⟨r, rfl⟩
        exact ⟨s * r, mul_assoc s r m⟩
      · intro hbot
        have hmem : r₀ * m ∈ (⊥ : AddSubgroup R) := by rw [← hbot]; exact ⟨r₀, rfl⟩
        rw [AddSubgroup.mem_bot] at hmem
        exact hr₀ hmem
    have hcard_le : Fintype.card M ≤ Fintype.card Rm := hM_min Rm hRm_in_S
    have hRm_eq : Rm = M := by
      apply SetLike.ext
      intro x
      constructor
      · exact fun hx ↦ hRm_le hx
      · intro hx
        have hbij : Function.Bijective (Set.inclusion hRm_le) := by
          rw [Fintype.bijective_iff_injective_and_card]
          exact ⟨Set.inclusion_injective hRm_le,
            le_antisymm (Fintype.card_le_of_injective _ (Set.inclusion_injective hRm_le)) hcard_le⟩
        obtain ⟨⟨z, hz⟩, hzx⟩ := hbij.2 ⟨x, hx⟩
        cases hzx
        exact hz
    have hyRm : y ∈ Rm := by rw [hRm_eq]; exact hy
    exact hyRm
  let J : AddSubgroup R :=
    { carrier := { x : R | ∀ m ∈ M, x * m = 0 }
      zero_mem' := fun m _ ↦ zero_mul m
      add_mem' := fun hx hy m hm ↦ by rw [add_mul, hx m hm, hy m hm, add_zero]
      neg_mem' := fun hx m hm ↦ by rw [neg_mul, hx m hm, neg_zero] }
  have hJ_bot : J = ⊥ := by
    rcases hideal_dichot J
      (fun r x hx m hm ↦ by rw [mul_assoc, hx m hm, mul_zero])
      (fun r x hx m hm ↦ by rw [mul_assoc]; exact hx (r * m) (hM_left r m hm)) with hbot | htop
    · exact hbot
    · have hex_m : ∃ m ∈ M, m ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hM_ne
        ext x
        simp only [AddSubgroup.mem_bot]
        exact ⟨hall x, fun h ↦ h ▸ M.zero_mem⟩
      obtain ⟨m₀, hm₀, hm₀_ne⟩ := hex_m
      obtain ⟨r₀, hr₀⟩ := hM_simple m₀ hm₀ hm₀_ne m₀ hm₀
      have hr₀J : r₀ ∈ J := by rw [htop]; trivial
      exact absurd (hr₀J m₀ hm₀) (by rw [hr₀]; exact hm₀_ne)
  let D := SimpleEnd M hM_left
  have : Nontrivial M := by
    refine ⟨⟨0, ?_⟩⟩
    by_contra hsub
    apply hM_ne
    ext x
    simp only [AddSubgroup.mem_bot]
    refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ M.zero_mem⟩
    have : (⟨x, hx⟩ : M) = 0 := by
      by_contra hne
      exact hsub ⟨⟨x, hx⟩, Ne.symm hne⟩
    exact congrArg Subtype.val this
  have : Nontrivial D := by
    refine ⟨⟨1, 0, fun h ↦ ?_⟩⟩
    obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
    have h1 := congrArg (fun f : D ↦ f.toFun m₀) h
    exact hm₀ h1
  have : Finite D := by
    refine Finite.of_injective (fun f : D ↦ (f.toFun : M → M)) fun f g h ↦ ?_
    exact SimpleEnd.ext fun m ↦ Subtype.ext (congrArg Subtype.val (congrFun h m))
  have : Fintype D := Fintype.ofFinite D
  have hD_inv : ∀ f : D, f ≠ 0 → ∃ g : D, f * g = 1 ∧ g * f = 1 := by
    intro f hf0
    have hinj : Function.Injective f.toFun := by
      rw [injective_iff_map_eq_zero]
      intro m hm
      by_contra hm0
      have hm_val : m.1 ≠ 0 := fun h ↦ hm0 (Subtype.ext h)
      obtain ⟨m₁, hm₁⟩ := exists_ne (0 : M)
      obtain ⟨r, hr⟩ := hM_simple m.1 m.2 hm_val m₁.1 m₁.2
      have hrm : (⟨r * m.1, hM_left r m.1 m.2⟩ : M) = m₁ := Subtype.ext hr
      have hfm₁ : f.toFun m₁ = 0 := by
        rw [← hrm, f.map_smul', hm]
        ext; simp
      apply hf0
      refine SimpleEnd.ext fun x ↦ ?_
      have hx_eq : f.toFun x = 0 := by
        by_cases hx0 : x = 0
        · simp [hx0]
        · obtain ⟨s, hs⟩ := hM_simple m₁.1 m₁.2 (fun h ↦ hm₁ (Subtype.ext h)) x.1 x.2
          have hsx : (⟨s * m₁.1, hM_left s m₁.1 m₁.2⟩ : M) = x := Subtype.ext hs
          rw [← hsx, f.map_smul', hfm₁]
          ext; simp
      exact hx_eq
    have hbij : Function.Bijective f.toFun := (Finite.injective_iff_bijective).mp hinj
    let e := Equiv.ofBijective f.toFun hbij
    let g : D :=
      { toFun :=
          { toFun := e.symm
            map_zero' := e.injective (by
              change e (e.symm 0) = e 0
              rw [e.apply_symm_apply]
              exact (map_zero f.toFun).symm)
            map_add' := fun x y ↦ e.injective (by
              calc
                e (e.symm (x + y)) = x + y := e.apply_symm_apply (x + y)
                _ = e (e.symm x) + e (e.symm y) := by
                  rw [e.apply_symm_apply, e.apply_symm_apply]
                _ = f.toFun (e.symm x + e.symm y) := (map_add f.toFun _ _).symm
                _ = e (e.symm x + e.symm y) := rfl) }
        map_smul' := fun r m ↦ e.bijective.1 (by
          have h1 : e (e.symm ⟨r * m.1, hM_left r m.1 m.2⟩) = ⟨r * m.1, hM_left r m.1 m.2⟩ :=
            e.apply_symm_apply _
          have h2 : f.toFun ⟨r * (e.symm m).1, hM_left r (e.symm m).1 (e.symm m).2⟩ =
              ⟨r * (f.toFun (e.symm m)).1,
                hM_left r (f.toFun (e.symm m)).1 (f.toFun (e.symm m)).2⟩ :=
            f.map_smul' r (e.symm m)
          have h3 : (f.toFun (e.symm m)).1 = m.1 := congrArg Subtype.val (e.apply_symm_apply m)
          calc
            e (e.symm ⟨r * m.1, hM_left r m.1 m.2⟩)
                = ⟨r * m.1, hM_left r m.1 m.2⟩ := h1
            _ = ⟨r * (f.toFun (e.symm m)).1,
                  hM_left r (f.toFun (e.symm m)).1 (f.toFun (e.symm m)).2⟩ :=
                Subtype.ext (congrArg (fun x : R ↦ r * x) h3.symm)
            _ = e ⟨r * (e.symm m).1, hM_left r (e.symm m).1 (e.symm m).2⟩ := h2.symm) }
    refine ⟨g, ?_, ?_⟩
    · exact SimpleEnd.ext fun m ↦ e.apply_symm_apply m
    · exact SimpleEnd.ext fun m ↦ e.symm_apply_apply m
  let Ddiv : DivisionRing D :=
    { inv := fun f ↦ if h : f = 0 then 0 else Classical.choose (hD_inv f h)
      mul_inv_cancel := fun f hf ↦ by
        change f * (if h : f = 0 then 0 else Classical.choose (hD_inv f h)) = 1
        split_ifs with h
        · exact absurd h hf
        · exact (Classical.choose_spec (hD_inv f h)).1
      inv_zero := by simp
      nnqsmul := _
      nnqsmul_def := fun _ _ ↦ rfl
      qsmul := _
      qsmul_def := fun _ _ ↦ rfl }
  let _ := Ddiv
  let Dfield : Field D := inferInstance
  let _ := Dfield
  let Mmod : Module D M :=
    { smul := fun f m ↦ f.toFun m
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl
      smul_zero := fun f ↦ map_zero f.toFun
      smul_add := fun f x y ↦ map_add f.toFun x y
      add_smul := fun _ _ _ ↦ rfl
      zero_smul := fun _ ↦ rfl }
  let _ := Mmod
  let n := Module.finrank D M
  have hn_pos : 0 < n := Module.finrank_pos
  let b : Module.Basis (Fin n) D M := (Module.finBasis D M).reindex (finCongr rfl)
  let φ : R →ₙ+* (M →ₗ[D] M) :=
    { toFun := fun r ↦
        { toFun := fun m ↦ ⟨r * m.1, hM_left r m.1 m.2⟩
          map_add' := fun x y ↦ by ext; simp [mul_add]
          map_smul' := fun f m ↦ (f.map_smul' r m).symm }
      map_zero' := by ext m; simp
      map_add' := fun r s ↦ by ext m; simp [add_mul]
      map_mul' := fun r s ↦ by ext m; simp [mul_assoc] }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hrJ : r ∈ J := by
      intro m hm
      exact congrArg Subtype.val (LinearMap.congr_fun hr ⟨m, hm⟩)
    rw [hJ_bot, AddSubgroup.mem_bot] at hrJ
    exact hrJ
  have hdense : ∀ (k : ℕ) (hk : k ≤ n) (w : Fin k → M),
      ∃ r : R, ∀ i : Fin k, φ r (b ⟨i.1, by omega⟩) = w i := by
    intro k
    induction k with
    | zero =>
      intro _ _
      exact ⟨0, fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro hk w
      let L : AddSubgroup R :=
        { carrier := { r : R | ∀ i : Fin k, φ r (b ⟨i.1, by omega⟩) = 0 }
          zero_mem' := fun i ↦ by simp
          add_mem' := fun h1 h2 i ↦ by simp [h1 i, h2 i]
          neg_mem' := fun h1 i ↦ by simp [h1 i] }
      let vk : M := b ⟨k, hk⟩
      let Lvk : AddSubgroup R :=
        { carrier := { x : R | ∃ r ∈ L, (φ r vk).1 = x }
          zero_mem' := ⟨0, L.zero_mem, by simp⟩
          add_mem' := by
            rintro _ _ ⟨r₁, hr₁, rfl⟩ ⟨r₂, hr₂, rfl⟩
            exact ⟨r₁ + r₂, L.add_mem hr₁ hr₂, by simp⟩
          neg_mem' := by
            rintro _ ⟨r₁, hr₁, rfl⟩
            exact ⟨-r₁, L.neg_mem hr₁, by simp⟩ }
      have hLvk_le : Lvk ≤ M := by
        rintro _ ⟨r, _, rfl⟩
        exact (φ r vk).2
      have hLvk_left : ∀ s x : R, x ∈ Lvk → s * x ∈ Lvk := by
        rintro s _ ⟨r, hr, rfl⟩
        refine ⟨s * r, fun i ↦ ?_, mul_assoc s r vk.1⟩
        have hi : r * (b ⟨i.1, by omega⟩).1 = 0 := congrArg Subtype.val (hr i)
        ext
        exact (mul_assoc s r (b ⟨i.1, by omega⟩).1).trans (by rw [hi, mul_zero]; rfl)
      have hLvk_top : Lvk = M := by
        by_cases hbot : Lvk = ⊥
        · exfalso
          have hwell : ∀ r₁ r₂ : R,
              (∀ i : Fin k, φ r₁ (b ⟨i.1, by omega⟩) = φ r₂ (b ⟨i.1, by omega⟩)) →
              φ r₁ vk = φ r₂ vk := by
            intro r₁ r₂ heq
            have hdiffL : r₁ - r₂ ∈ L := by
              intro i
              simp [heq i]
            have hmem : (φ (r₁ - r₂) vk).1 ∈ (⊥ : AddSubgroup R) := by
              rw [← hbot]; exact ⟨r₁ - r₂, hdiffL, rfl⟩
            rw [AddSubgroup.mem_bot] at hmem
            ext
            simpa [sub_mul, sub_eq_zero] using hmem
          have hex_basis : ∀ (j : Fin k) (m : M),
              ∃ r : R, (∀ i : Fin k, φ r (b ⟨i.1, by omega⟩) = if i = j then m else 0) := by
            intro j m
            exact ih (by omega) fun i ↦ if i = j then m else 0
          let d : Fin k → D := fun j ↦
            { toFun :=
                { toFun := fun m ↦ φ (Classical.choose (hex_basis j m)) vk
                  map_zero' := by
                    have h0 := hwell (Classical.choose (hex_basis j 0)) 0 fun i ↦ by
                      rw [Classical.choose_spec (hex_basis j 0) i]; simp
                    simpa using h0
                  map_add' := fun m₁ m₂ ↦ by
                    have hadd := hwell
                      (Classical.choose (hex_basis j (m₁ + m₂)))
                      (Classical.choose (hex_basis j m₁) + Classical.choose (hex_basis j m₂))
                      fun i ↦ by
                        rw [Classical.choose_spec (hex_basis j (m₁ + m₂)) i, map_add,
                          LinearMap.add_apply, Classical.choose_spec (hex_basis j m₁) i,
                          Classical.choose_spec (hex_basis j m₂) i]
                        split_ifs <;> simp
                    simpa using hadd }
              map_smul' := fun s m ↦ by
                have hsmul := hwell
                  (Classical.choose (hex_basis j ⟨s * m.1, hM_left s m.1 m.2⟩))
                  (s * Classical.choose (hex_basis j m))
                  fun i ↦ by
                    rw [Classical.choose_spec (hex_basis j ⟨s * m.1, hM_left s m.1 m.2⟩) i,
                      map_mul]
                    change (if i = j then ⟨s * m.1, hM_left s m.1 m.2⟩ else 0) =
                      (φ s) ((φ (Classical.choose (hex_basis j m))) (b ⟨i.1, by omega⟩))
                    rw [Classical.choose_spec (hex_basis j m) i]
                    split_ifs
                    · rfl
                    · exact (map_zero (φ s)).symm
                ext
                exact (congrArg Subtype.val hsmul).trans (mul_assoc s _ vk.1) }
          have hlin_dep : vk = ∑ j : Fin k, d j • b ⟨j.1, by omega⟩ := by
            have hdiff_I₀ : (vk - ∑ j : Fin k, d j • b ⟨j.1, by omega⟩).1 ∈ I₀ := by
              intro r
              let r' := ∑ j : Fin k, Classical.choose (hex_basis j (φ r (b ⟨j.1, by omega⟩)))
              have hr_eq : φ r vk = φ r' vk := by
                refine hwell r r' fun i ↦ ?_
                simp only [r', map_sum, LinearMap.sum_apply]
                rw [Finset.sum_eq_single i]
                · rw [Classical.choose_spec (hex_basis i _) i]; simp
                · intro j _ hj
                  rw [Classical.choose_spec (hex_basis j _) i]; simp [Ne.symm hj]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              have hr'_val : φ r' vk = ∑ j : Fin k, d j • φ r (b ⟨j.1, by omega⟩) := by
                simp only [r', map_sum, LinearMap.sum_apply]
                rfl
              have hcomm : ∀ j : Fin k, d j • φ r (b ⟨j.1, by omega⟩) =
                  φ r (d j • b ⟨j.1, by omega⟩) := by
                intro j
                exact (d j).map_smul' r (b ⟨j.1, by omega⟩)
              have htot : φ r vk = φ r (∑ j : Fin k, d j • b ⟨j.1, by omega⟩) := by
                rw [hr_eq, hr'_val, map_sum]
                exact Finset.sum_congr rfl fun j _ ↦ hcomm j
              have hsub0 := congrArg Subtype.val htot
              change r * vk.1 = r * (∑ j : Fin k, d j • b ⟨j.1, by omega⟩).1 at hsub0
              change r * (vk - ∑ j : Fin k, d j • b ⟨j.1, by omega⟩).1 = 0
              rw [AddSubgroup.coe_sub, mul_sub, sub_eq_zero]
              exact hsub0
            rw [hI₀_bot, AddSubgroup.mem_bot] at hdiff_I₀
            exact sub_eq_zero.mp (Subtype.ext hdiff_I₀)
          have hli := b.linearIndependent
          have hcoeff := Fintype.linearIndependent_iff.mp hli
            (fun idx : Fin n ↦ if h : idx.1 < k then d ⟨idx.1, h⟩ else if idx.1 = k then -1 else 0)
            (by
              rw [← Finset.sum_subset (Finset.subset_univ (Finset.image
                (fun idx : Fin (k + 1) ↦ (⟨idx.1, by omega⟩ : Fin n)) Finset.univ))]
              · rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab)),
                  Fin.sum_univ_castSucc]
                have h1 : ∑ i : Fin k,
                    (if h : (⟨(i.castSucc).1, by omega⟩ : Fin n).1 < k
                      then d ⟨(⟨(i.castSucc).1, by omega⟩ : Fin n).1, h⟩
                      else if (⟨(i.castSucc).1, by omega⟩ : Fin n).1 = k then -1 else 0) •
                      b ⟨(i.castSucc).1, by omega⟩ =
                    ∑ j : Fin k, d j • b ⟨j.1, by omega⟩ := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  simp [j.2]
                have h2 : (if h : (⟨(Fin.last k).1, by omega⟩ : Fin n).1 < k
                      then d ⟨(⟨(Fin.last k).1, by omega⟩ : Fin n).1, h⟩
                      else if (⟨(Fin.last k).1, by omega⟩ : Fin n).1 = k then -1 else 0) •
                      b ⟨(Fin.last k).1, by omega⟩ = -vk := by
                  simp [vk]
                rw [h1, h2, ← hlin_dep, add_neg_cancel]
              · intro idx _ hnot
                simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hnot
                have hne_lt : ¬ idx.1 < k := fun hlt ↦ hnot ⟨idx.1, by omega⟩ (Fin.ext rfl)
                have hne_eq : idx.1 ≠ k := fun heq ↦ hnot ⟨k, Nat.lt_succ_self k⟩ (Fin.ext heq.symm)
                simp [hne_lt, hne_eq])
          have hk_zero := hcoeff ⟨k, hk⟩
          simp at hk_zero
        · have hLvk_in_S : Lvk ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLvk_left, hbot⟩
          have hcard := hM_min Lvk hLvk_in_S
          apply SetLike.ext
          intro x
          refine ⟨fun hx ↦ hLvk_le hx, fun hx ↦ ?_⟩
          have hbij : Function.Bijective (Set.inclusion hLvk_le) := by
            rw [Fintype.bijective_iff_injective_and_card]
            exact ⟨Set.inclusion_injective hLvk_le,
              le_antisymm (Fintype.card_le_of_injective _ (Set.inclusion_injective hLvk_le)) hcard⟩
          obtain ⟨⟨z, hz⟩, hzx⟩ := hbij.2 ⟨x, hx⟩
          cases hzx
          exact hz
      obtain ⟨r₀, hr₀⟩ := ih (by omega) fun i ↦ w i.castSucc
      have htarget_mem : (w (Fin.last k) - φ r₀ vk).1 ∈ Lvk := by
        rw [hLvk_top]
        exact (w (Fin.last k) - φ r₀ vk).2
      obtain ⟨r₁, hr₁_L, hr₁_val⟩ := htarget_mem
      refine ⟨r₀ + r₁, fun i ↦ ?_⟩
      refine Fin.lastCases ?_ ?_ i
      · simp only [map_add, LinearMap.add_apply]
        have hr₁_vk : φ r₁ vk = w (Fin.last k) - φ r₀ vk := Subtype.ext hr₁_val
        change (φ r₀) vk + (φ r₁) vk = w (Fin.last k)
        rw [hr₁_vk, add_sub_cancel]
      · intro j
        simp only [Fin.val_castSucc, map_add, LinearMap.add_apply, hr₀ j, hr₁_L j, add_zero]
  have hφ_surj : Function.Surjective φ := by
    intro f
    obtain ⟨r, hr⟩ := hdense n (le_refl n) fun i ↦ f (b i)
    refine ⟨r, b.ext fun i ↦ ?_⟩
    exact hr i
  let emat : (M →ₗ[D] M) →ₙ+* Matrix (Fin n) (Fin n) D :=
    (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toNonUnitalRingHom
  let f : R →ₙ+* Matrix (Fin n) (Fin n) D := emat.comp φ
  have hfbij : Function.Bijective f :=
    (LinearMap.toMatrixAlgEquiv b).bijective.comp ⟨hφ_inj, hφ_surj⟩
  exact ⟨n, D, Dfield, inferInstance, hn_pos, Equiv.ofBijective f hfbij,
    fun x y ↦ map_add f x y, fun x y ↦ map_mul f x y⟩

/-- **Monico's Classification Theorem**:
let `R` be a finite, additively commutative, congruence-simple semiring. Then one of the following
five cases holds:
1. `Nat.card R ≤ 2`;
2. `R` is isomorphic as a semiring to `Matrix (Fin n) (Fin n) F` for some `1 ≤ n` and finite
   field `F`;
3. `R` is a zero-multiplication ring of prime order;
4. `R` is additively idempotent (`∀ x : R, x + x = x`);
5. `R` contains an absorbing element `inf` with `R + R = {inf}`. -/
theorem monico_classification.{u} {R : Type u} [AddCommSemigroup R] [Semigroup R]
    [LeftDistribClass R] [RightDistribClass R]
    [Finite R] [IsSimpleOrder (RingCon R)] :
    Nat.card R ≤ 2 ∨
    (∃ (n : ℕ) (F : Type u) (_ : Field F) (_ : Fintype F),
      1 ≤ n ∧ ∃ f : R ≃ Matrix (Fin n) (Fin n) F,
        (∀ x y : R, f (x + y) = f x + f y) ∧ ∀ x y : R, f (x * y) = f x * f y) ∨
    (∃ (p : ℕ), p.Prime ∧ Nat.card R = p ∧
      ∃ z : R, (∀ x : R, z + x = x ∧ x + z = x) ∧
        (∀ x : R, ∃ y : R, x + y = z) ∧ ∀ a b : R, a * b = z) ∨
    (∀ x : R, x + x = x) ∨
    (∃ inf : R, (∀ x : R, x * inf = inf ∧ inf * x = inf) ∧ ∀ x y : R, x + y = inf) := by
  classical
  by_cases hemp : IsEmpty R
  · left
    rw [Nat.card_of_isEmpty]
    omega
  have : Nonempty R := not_isEmpty_iff.mp hemp
  cases nonempty_fintype R
  rcases eq_bot_or_eq_top (greenHCongr R) with hgreen_bot | hgreen_top
  · rcases monico_branch_bot hgreen_bot with h1 | h4 | h5
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  · by_cases hle2 : Nat.card R ≤ 2
    · exact Or.inl hle2
    · have hcard3 : 3 ≤ Fintype.card R := by
        rw [Nat.card_eq_fintype_card] at hle2
        omega
      have hdiff : ∀ x y : R, ∃ u : R, x + u = y := by
        intro x y
        by_cases hxy : x = y
        · subst hxy
          have hrel : greenHCongr R x (x + x) := by rw [hgreen_top]; trivial
          change x = x + x ∨ _ at hrel
          rcases hrel with hx_eq | ⟨_, v, _, hv⟩
          · exact ⟨x, hx_eq.symm⟩
          · exact ⟨x + v, by rw [← add_assoc]; exact hv⟩
        · have hrel : greenHCongr R x y := by rw [hgreen_top]; trivial
          change x = y ∨ _ at hrel
          rcases hrel with rfl | ⟨u, _, hu, _⟩
          · exact absurd rfl hxy
          · exact ⟨u, hu⟩
      obtain ⟨x₀⟩ : Nonempty R := inferInstance
      obtain ⟨z, hz0⟩ := hdiff x₀ x₀
      have hz_id : ∀ y : R, z + y = y ∧ y + z = y := by
        intro y
        obtain ⟨u, rfl⟩ := hdiff x₀ y
        have hyz : (x₀ + u) + z = x₀ + u := by
          rw [add_right_comm, hz0]
        exact ⟨(add_comm z (x₀ + u)).trans hyz, hyz⟩
      let _ : Zero R := ⟨z⟩
      let _ : Neg R := ⟨fun y ↦ Classical.choose (hdiff y z)⟩
      let Radd : AddCommGroup R :=
        { zero := z
          zero_add := fun y ↦ (hz_id y).1
          add_zero := fun y ↦ (hz_id y).2
          nsmul := nsmulRec
          nsmul_zero := fun _ ↦ rfl
          nsmul_succ := fun _ _ ↦ rfl
          neg := fun y ↦ Classical.choose (hdiff y z)
          zsmul := zsmulRec
          zsmul_zero' := fun _ ↦ rfl
          zsmul_succ' := fun _ _ ↦ rfl
          zsmul_neg' := fun _ _ ↦ rfl
          neg_add_cancel := fun y ↦ by
            rw [add_comm]
            exact Classical.choose_spec (hdiff y z)
          add_comm := add_comm }
      let Rring : NonUnitalRing R :=
        { Radd with
          left_distrib := left_distrib
          right_distrib := right_distrib
          zero_mul := fun x ↦ by
            have h1 : z * x + z * x = z * x := by
              calc
                z * x + z * x = (z + z) * x := (right_distrib z z x).symm
                _ = z * x := by rw [(hz_id z).1]
            obtain ⟨w, hw⟩ := hdiff (z * x) z
            calc
              z * x = z * x + z := (hz_id _).2.symm
              _ = z * x + (z * x + w) := congrArg (z * x + ·) hw.symm
              _ = (z * x + z * x) + w := (add_assoc _ _ _).symm
              _ = z * x + w := by rw [h1]
              _ = z := hw
          mul_zero := fun x ↦ by
            have h1 : x * z + x * z = x * z := by
              calc
                x * z + x * z = x * (z + z) := (left_distrib x z z).symm
                _ = x * z := by rw [(hz_id z).1]
            obtain ⟨w, hw⟩ := hdiff (x * z) z
            calc
              x * z = x * z + z := (hz_id _).2.symm
              _ = x * z + (x * z + w) := congrArg (x * z + ·) hw.symm
              _ = (x * z + x * z) + w := (add_assoc _ _ _).symm
              _ = x * z + w := by rw [h1]
              _ = z := hw }
      by_cases hmul_zero : ∀ a b : R, a * b = z
      · right; right; left
        let _ := Radd
        let subCongr : AddSubgroup R → RingCon R := fun H ↦
          { r := fun x y ↦ x - y ∈ H
            iseqv :=
              { refl := fun x ↦ by simp
                symm := fun h ↦ by simpa using H.neg_mem h
                trans := fun h1 h2 ↦ by simpa using H.add_mem h1 h2 }
            add' := fun {w x y z'} h1 h2 ↦ by
              have heq : (w + y) - (x + z') = (w - x) + (y - z') := by abel
              rw [heq]
              exact H.add_mem h1 h2
            mul' := fun {w x y z'} _ _ ↦ by
              rw [hmul_zero w y, hmul_zero x z']
              simp }
        have hsub_top : ∀ H : AddSubgroup R, H ≠ ⊥ → H = ⊤ := by
          intro H hH_ne
          rcases eq_bot_or_eq_top (subCongr H) with hbot | htop
          · exfalso
            apply hH_ne
            ext x
            simp only [AddSubgroup.mem_bot]
            refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ H.zero_mem⟩
            have hrel : subCongr H x 0 := by
              dsimp only [subCongr]
              simpa using hx
            rw [hbot] at hrel
            exact hrel
          · ext x
            simp only [AddSubgroup.mem_top, iff_true]
            have hrel : subCongr H x 0 := by rw [htop]; trivial
            dsimp only [subCongr] at hrel
            simpa using hrel
        have : Nontrivial R := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨g, hg_ne⟩ := exists_ne (0 : R)
        have hHg_ne : AddSubgroup.zmultiples g ≠ ⊥ := by
          intro hbot
          have hmem : g ∈ (⊥ : AddSubgroup R) := by rw [← hbot]; exact AddSubgroup.mem_zmultiples g
          rw [AddSubgroup.mem_bot] at hmem
          exact hg_ne hmem
        have hHg_top : AddSubgroup.zmultiples g = ⊤ := hsub_top _ hHg_ne
        have hg_equiv : AddSubgroup.zmultiples g ≃ R :=
          { toFun := Subtype.val
            invFun := fun x ↦ ⟨x, by rw [hHg_top]; trivial⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hg_ord : addOrderOf g = Fintype.card R := by
          rw [← Fintype.card_zmultiples]
          exact Fintype.card_congr hg_equiv
        obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Fintype.card R ≠ 1)
        have hcard_eq_p : Fintype.card R = p := by
          by_contra hne_p
          have hp_lt : p < Fintype.card R :=
            lt_of_le_of_ne (Nat.le_of_dvd (by omega) hp_dvd) (Ne.symm hne_p)
          have hpg_ne : p • g ≠ 0 := by
            intro h0
            have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
            rw [hg_ord] at hdvd
            exact absurd (Nat.le_of_dvd hp_prime.pos hdvd) (by omega)
          have hHpg_ne : AddSubgroup.zmultiples (p • g) ≠ ⊥ := by
            intro hbot
            have hmem : p • g ∈ (⊥ : AddSubgroup R) := by
              rw [← hbot]; exact AddSubgroup.mem_zmultiples (p • g)
            rw [AddSubgroup.mem_bot] at hmem
            exact hpg_ne hmem
          have hHpg_top : AddSubgroup.zmultiples (p • g) = ⊤ := hsub_top _ hHpg_ne
          have hpg_equiv : AddSubgroup.zmultiples (p • g) ≃ R :=
            { toFun := Subtype.val
              invFun := fun x ↦ ⟨x, by rw [hHpg_top]; trivial⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          have hpg_ord : addOrderOf (p • g) = Fintype.card R := by
            rw [← Fintype.card_zmultiples]
            exact Fintype.card_congr hpg_equiv
          have hdiv_zero : (Fintype.card R / p) • (p • g) = 0 := by
            rw [← mul_nsmul', Nat.div_mul_cancel hp_dvd, ← hg_ord]
            exact addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
          have hdvd2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hdiv_zero
          rw [hpg_ord] at hdvd2
          have hdiv_pos : 0 < Fintype.card R / p :=
            Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_prime.pos
          have hdiv_lt : Fintype.card R / p < Fintype.card R :=
            Nat.div_lt_self (by omega) hp_prime.one_lt
          exact absurd (Nat.le_of_dvd hdiv_pos hdvd2) (by omega)
        refine ⟨p, hp_prime, ?_, z, hz_id, fun x ↦ hdiff x z, hmul_zero⟩
        rw [Nat.card_eq_fintype_card, hcard_eq_p]
      · right; left
        let _ := Rring
        push Not at hmul_zero
        exact monico_branch_matrix hmul_zero

end MonicoClassification

end Papers.arxiv_2505_00664
