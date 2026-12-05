module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Auvray, Julien David, Richard
   Groult, Thierry Lecroq, "Cartesian Forest Matching", arXiv:2506.02704,
   https://arxiv.org/abs/2506.02704. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Schroder
public import Mathlib.RingTheory.PowerSeries.Schroder
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2506_02704.Bijections

import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Combinatorics and Enumeration of Cartesian Forests (`arXiv:2506.02704`, §5.1–5.2)

This module formalizes Sections 5.1 and 5.2 of Bastien Auvray, Julien David, Richard Groult,
and Thierry Lecroq, *Cartesian Forest Matching* (`arXiv:2506.02704`, `main.tex:486-528`, `535`).

## Main definitions

* `cfCount n` and `siblingCount n`: exact counts of `n`-node Cartesian Forests and
  `n`-node sibling sequences (`main.tex:504-505`).
* `cfGenFun` and `siblingGenFun`: formal ordinary generating functions `F(z)` and `S(z)` in
  `PowerSeries ℕ` (with `cfGenFunQ`, `siblingGenFunQ` over `ℚ`).

## Main results

* `cfGenFun_eq` and `siblingGenFun_eq` (`main.tex:508-511`):
  `F(z) = z * F(z)^2 * S(z) + 1` and `S(z) = z * F(z) * S(z) + 1`.
* `siblingGenFunQ_eq_inv` and `cfGenFunQ_eq_rational` (`main.tex:514`):
  `S(z) = (1 - z * F(z))⁻¹` and `F(z) = 1 + z * F(z)^2 * (1 - z * F(z))⁻¹`.
* `two_mul_cfGenFun_eq` and `cfCount_eq_smallSchroder` (`main.tex:518`):
  `2 * F(z) = 1 + PowerSeries.largeSchroderSeries` and `f_n = Nat.smallSchroder (n + 1)`
  (OEIS A001003, Schröder–Hipparchus / super-Catalan numbers).
* `card_schroderTree_arity` (`main.tex:535`): Schröder Trees with `n + 1` leaves are counted
  by `f_n`.
* `cfCount_three_term_rec`: D-finite 3-term recurrence
  `(n + 3) * f_{n + 2} + n * f_n = (6 * n + 9) * f_{n + 1}`.
* `mul_cfCount_eq_narayana_sum` and `cfCount_eq_narayana_sum_rat` (`main.tex:519`):
  `f_n = ∑_{i=1}^n (1 / n) * C(n, i) * C(n, i - 1) * 2^{i - 1}` for all `n ≥ 1`, and the
  polynomial coefficient identity `2 * n * f_n = [u^{n-1}] (2 + 3u + u^2)^n`.
-/

public section

namespace Papers.arxiv_2506_02704

open Finset PowerSeries

/-! ### Section 5.1: Cardinalities and Recursive Decomposition (`main.tex:487-500`) -/

/-- Number `f_n` of Cartesian Forests with `n` nodes (`main.tex:504`). -/
noncomputable def cfCount (n : ℕ) : ℕ :=
  Fintype.card {F : CartesianForest // F.numNodes = n}

/-- Number `s_n` of sibling sequences with `n` nodes (`main.tex:505`). -/
noncomputable def siblingCount (n : ℕ) : ℕ :=
  Fintype.card {S : CartesianSibling // S.numNodes = n}

/-- There is a unique Cartesian Forest with `0` nodes (the empty forest). -/
@[simp] theorem cfCount_zero : cfCount 0 = 1 := by
  unfold cfCount
  let _ : Unique {F : CartesianForest // F.numNodes = 0} :=
    { default := ⟨.empty, by simp⟩
      uniq := fun ⟨F, hF⟩ => Subtype.ext ((CartesianForest.numNodes_eq_zero_iff F).mp hF) }
  exact Fintype.card_unique

/-- There is a unique sibling sequence with `0` nodes (the empty sibling sequence). -/
@[simp] theorem siblingCount_zero : siblingCount 0 = 1 := by
  unfold siblingCount
  let _ : Unique {S : CartesianSibling // S.numNodes = 0} :=
    { default := ⟨.nil, by simp⟩
      uniq := fun ⟨S, hS⟩ => by
        cases S with
        | nil => rfl
        | cons r s => simp at hS }
  exact Fintype.card_unique

/-- Decomposition equivalence for `(n + 1)`-node sibling sequences (§5.1, `main.tex:492-499`). -/
def siblingNodesSuccEquiv (n : ℕ) :
    {S : CartesianSibling // S.numNodes = n + 1} ≃
      Σ p : Finset.antidiagonal n,
        {F : CartesianForest // F.numNodes = p.val.1} ×
        {S : CartesianSibling // S.numNodes = p.val.2} where
  toFun S :=
    match hS : S.val with
    | .nil => absurd (hS ▸ S.property) (by simp)
    | .cons r s =>
      ⟨⟨(r.numNodes, s.numNodes),
        Finset.mem_antidiagonal.mpr (by have h := hS ▸ S.property; simp at h; omega)⟩,
        ⟨r, rfl⟩, ⟨s, rfl⟩⟩
  invFun x :=
    ⟨.cons x.2.1.val x.2.2.val, by
      have h := Finset.mem_antidiagonal.mp x.1.property
      simp only [CartesianSibling.numNodes_cons, x.2.1.property, x.2.2.property]
      omega⟩
  left_inv S := by
    rcases S with ⟨S, hS⟩
    cases S with
    | nil => simp at hS
    | cons r s => rfl
  right_inv x := by
    rcases x with ⟨⟨⟨a, b⟩, hab⟩, ⟨r, hr⟩, ⟨s, hs⟩⟩
    have ha : r.numNodes = a := hr
    have hb : s.numNodes = b := hs
    subst ha; subst hb
    rfl

/-- Decomposition equivalence for `(n + 1)`-node Cartesian Forests (§5.1, `main.tex:489-499`). -/
def cfNodesSuccEquiv (n : ℕ) :
    {F : CartesianForest // F.numNodes = n + 1} ≃
      Σ p : Finset.antidiagonal n,
        (Σ q : Finset.antidiagonal p.val.1,
          {L : CartesianForest // L.numNodes = q.val.1} ×
          {R : CartesianForest // R.numNodes = q.val.2}) ×
        {S : CartesianSibling // S.numNodes = p.val.2} where
  toFun F :=
    match hF : F.val with
    | .empty => absurd (hF ▸ F.property) (by simp)
    | .node l r s =>
      ⟨⟨(l.numNodes + r.numNodes, s.numNodes),
        Finset.mem_antidiagonal.mpr (by have h := hF ▸ F.property; simp at h; omega)⟩,
        ⟨⟨(l.numNodes, r.numNodes), Finset.mem_antidiagonal.mpr rfl⟩, ⟨l, rfl⟩, ⟨r, rfl⟩⟩,
        ⟨s, rfl⟩⟩
  invFun x :=
    ⟨.node x.2.1.2.1.val x.2.1.2.2.val x.2.2.val, by
      have hp := Finset.mem_antidiagonal.mp x.1.property
      have hq := Finset.mem_antidiagonal.mp x.2.1.1.property
      simp only [CartesianForest.numNodes_node, x.2.1.2.1.property, x.2.1.2.2.property,
        x.2.2.property]
      omega⟩
  left_inv F := by
    rcases F with ⟨F, hF⟩
    cases F with
    | empty => simp at hF
    | node l r s => rfl
  right_inv x := by
    rcases x with ⟨⟨⟨a, b⟩, hab⟩, ⟨⟨⟨c, d⟩, hcd⟩, ⟨l, hl⟩, ⟨r, hr⟩⟩, ⟨s, hs⟩⟩
    have hc : l.numNodes = c := hl
    have hd : r.numNodes = d := hr
    have hb : s.numNodes = b := hs
    subst hc; subst hd; subst hb
    have ha : l.numNodes + r.numNodes = a := Finset.mem_antidiagonal.mp hcd
    subst ha
    rfl

/-- Recurrence for `siblingCount (n + 1)` from the §5.1 decomposition. -/
theorem siblingCount_succ (n : ℕ) :
    siblingCount (n + 1) = ∑ p ∈ Finset.antidiagonal n, cfCount p.1 * siblingCount p.2 := by
  unfold siblingCount cfCount
  rw [Fintype.card_congr (siblingNodesSuccEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_prod]
  exact Finset.sum_coe_sort (Finset.antidiagonal n)
    (fun p => Fintype.card {F : CartesianForest // F.numNodes = p.1} *
      Fintype.card {S : CartesianSibling // S.numNodes = p.2})

/-- Recurrence for `cfCount (n + 1)` from the §5.1 decomposition. -/
theorem cfCount_succ (n : ℕ) :
    cfCount (n + 1) =
      ∑ p ∈ Finset.antidiagonal n,
        (∑ q ∈ Finset.antidiagonal p.1, cfCount q.1 * cfCount q.2) * siblingCount p.2 := by
  unfold cfCount siblingCount
  rw [Fintype.card_congr (cfNodesSuccEquiv n), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_sigma]
  rw [Finset.sum_coe_sort (Finset.antidiagonal n)
    (fun p => (∑ q : Finset.antidiagonal p.1,
        Fintype.card {L : CartesianForest // L.numNodes = q.val.1} *
          Fintype.card {R : CartesianForest // R.numNodes = q.val.2}) *
      Fintype.card {S : CartesianSibling // S.numNodes = p.2})]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  exact Finset.sum_coe_sort (Finset.antidiagonal p.1)
    (fun q => Fintype.card {L : CartesianForest // L.numNodes = q.1} *
      Fintype.card {R : CartesianForest // R.numNodes = q.2})

/-! ### Section 5.2: Generating Functions and Schröder Enumeration (`main.tex:502-518`) -/

/-- Ordinary generating function `F(z) = ∑ f_n z^n` of Cartesian Forests (`main.tex:504`). -/
noncomputable def cfGenFun : PowerSeries ℕ :=
  PowerSeries.mk cfCount

/-- Ordinary generating function `S(z) = ∑ s_n z^n` of sibling sequences (`main.tex:505`). -/
noncomputable def siblingGenFun : PowerSeries ℕ :=
  PowerSeries.mk siblingCount

@[simp] theorem coeff_cfGenFun (n : ℕ) : PowerSeries.coeff n cfGenFun = cfCount n := by
  simp [cfGenFun]

@[simp] theorem coeff_siblingGenFun (n : ℕ) :
    PowerSeries.coeff n siblingGenFun = siblingCount n := by
  simp [siblingGenFun]

private theorem coeff_X_mul_series {R : Type*} [Semiring R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i (PowerSeries.X : PowerSeries R) * PowerSeries.coeff j f) (n + 1)]
  simp only [PowerSeries.coeff_X, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_range, Nat.lt_add_one_iff]
  split_ifs with h
  · simp
  · omega

/-- Second generating-function equation (`main.tex:510`): `S(z) = z * F(z) * S(z) + 1`. -/
theorem siblingGenFun_eq :
    siblingGenFun = PowerSeries.X * cfGenFun * siblingGenFun + 1 := by
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [mul_assoc, map_add, coeff_X_mul_series, PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, PowerSeries.coeff_mul, coeff_siblingGenFun,
      siblingCount_succ]
    refine Finset.sum_congr rfl fun p _ => by simp

/-- First generating-function equation (`main.tex:509`): `F(z) = z * F(z)^2 * S(z) + 1`. -/
theorem cfGenFun_eq :
    cfGenFun = PowerSeries.X * cfGenFun ^ 2 * siblingGenFun + 1 := by
  ext n
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [mul_assoc, map_add, coeff_X_mul_series, PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, PowerSeries.coeff_mul, coeff_cfGenFun,
      cfCount_succ]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pow_two, PowerSeries.coeff_mul]
    simp

/-- Rational-coefficient Cartesian Forest generating function `F(z) ∈ ℚ⟦X⟧`. -/
noncomputable def cfGenFunQ : PowerSeries ℚ :=
  PowerSeries.map (Nat.castRingHom ℚ) cfGenFun

/-- Rational-coefficient sibling generating function `S(z) ∈ ℚ⟦X⟧`. -/
noncomputable def siblingGenFunQ : PowerSeries ℚ :=
  PowerSeries.map (Nat.castRingHom ℚ) siblingGenFun

/-- Integer-coefficient Cartesian Forest generating function `F(z) ∈ ℤ⟦X⟧`. -/
noncomputable def cfGenFunZ : PowerSeries ℤ :=
  PowerSeries.map (Nat.castRingHom ℤ) cfGenFun

/-- Integer-coefficient sibling generating function `S(z) ∈ ℤ⟦X⟧`. -/
noncomputable def siblingGenFunZ : PowerSeries ℤ :=
  PowerSeries.map (Nat.castRingHom ℤ) siblingGenFun

@[simp] theorem coeff_cfGenFunZ (n : ℕ) : PowerSeries.coeff n cfGenFunZ = (cfCount n : ℤ) := by
  simp [cfGenFunZ]

@[simp] theorem coeff_cfGenFunQ (n : ℕ) : PowerSeries.coeff n cfGenFunQ = (cfCount n : ℚ) := by
  simp [cfGenFunQ]

/-- System of equations over `ℤ⟦X⟧` and elimination `(1 - z * F(z)) * S(z) = 1`. -/
theorem cfGenFunZ_system :
    cfGenFunZ = PowerSeries.X * cfGenFunZ ^ 2 * siblingGenFunZ + 1 ∧
    siblingGenFunZ = PowerSeries.X * cfGenFunZ * siblingGenFunZ + 1 ∧
    (1 - PowerSeries.X * cfGenFunZ) * siblingGenFunZ = 1 ∧
    2 * PowerSeries.X * cfGenFunZ ^ 2 - (1 + PowerSeries.X) * cfGenFunZ + 1 = 0 := by
  have hF : cfGenFunZ = PowerSeries.X * cfGenFunZ ^ 2 * siblingGenFunZ + 1 := by
    have := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) cfGenFun_eq
    simpa [cfGenFunZ, siblingGenFunZ] using this
  have hS : siblingGenFunZ = PowerSeries.X * cfGenFunZ * siblingGenFunZ + 1 := by
    have := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) siblingGenFun_eq
    simpa [cfGenFunZ, siblingGenFunZ] using this
  have hinv : (1 - PowerSeries.X * cfGenFunZ) * siblingGenFunZ = 1 := by
    linear_combination hS
  have hquad : 2 * PowerSeries.X * cfGenFunZ ^ 2 - (1 + PowerSeries.X) * cfGenFunZ + 1 = 0 := by
    have hmul : (1 - PowerSeries.X * cfGenFunZ) * cfGenFunZ =
        (1 - PowerSeries.X * cfGenFunZ) + PowerSeries.X * cfGenFunZ ^ 2 := by
      calc (1 - PowerSeries.X * cfGenFunZ) * cfGenFunZ
          = (1 - PowerSeries.X * cfGenFunZ) *
              (PowerSeries.X * cfGenFunZ ^ 2 * siblingGenFunZ + 1) := by
            rw [← hF]
        _ = PowerSeries.X * cfGenFunZ ^ 2 * ((1 - PowerSeries.X * cfGenFunZ) * siblingGenFunZ) +
            (1 - PowerSeries.X * cfGenFunZ) := by ring
        _ = (1 - PowerSeries.X * cfGenFunZ) + PowerSeries.X * cfGenFunZ ^ 2 := by
            rw [hinv]; ring
    linear_combination -hmul
  exact ⟨hF, hS, hinv, hquad⟩

/-- Rational elimination (`main.tex:514`): `S(z) = (1 - z * F(z))⁻¹` and
`F(z) = 1 + z * F(z)^2 * (1 - z * F(z))⁻¹` in `ℚ⟦X⟧`. -/
theorem cfGenFunQ_elimination :
    siblingGenFunQ = (1 - PowerSeries.X * cfGenFunQ)⁻¹ ∧
    cfGenFunQ = 1 + PowerSeries.X * cfGenFunQ ^ 2 * (1 - PowerSeries.X * cfGenFunQ)⁻¹ := by
  have hF : cfGenFunQ = PowerSeries.X * cfGenFunQ ^ 2 * siblingGenFunQ + 1 := by
    have := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) cfGenFun_eq
    simpa [cfGenFunQ, siblingGenFunQ] using this
  have hS : siblingGenFunQ = PowerSeries.X * cfGenFunQ * siblingGenFunQ + 1 := by
    have := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) siblingGenFun_eq
    simpa [cfGenFunQ, siblingGenFunQ] using this
  have hinv_mul : (1 - PowerSeries.X * cfGenFunQ) * siblingGenFunQ = 1 := by
    linear_combination hS
  have hc0 : PowerSeries.constantCoeff (1 - PowerSeries.X * cfGenFunQ) = 1 := by
    simp [map_sub, map_mul]
  have hS_inv : siblingGenFunQ = (1 - PowerSeries.X * cfGenFunQ)⁻¹ := by
    have hmul_inv : (1 - PowerSeries.X * cfGenFunQ)⁻¹ * (1 - PowerSeries.X * cfGenFunQ) = 1 :=
      PowerSeries.inv_mul_cancel _ (by rw [hc0]; exact one_ne_zero)
    calc siblingGenFunQ
        = 1 * siblingGenFunQ := (one_mul _).symm
      _ = ((1 - PowerSeries.X * cfGenFunQ)⁻¹ * (1 - PowerSeries.X * cfGenFunQ)) *
            siblingGenFunQ := by
          rw [hmul_inv]
      _ = (1 - PowerSeries.X * cfGenFunQ)⁻¹ *
            ((1 - PowerSeries.X * cfGenFunQ) * siblingGenFunQ) := by
          rw [mul_assoc]
      _ = (1 - PowerSeries.X * cfGenFunQ)⁻¹ := by rw [hinv_mul, mul_one]
  refine ⟨hS_inv, ?_⟩
  rw [← hS_inv]
  linear_combination hF

/-- Quadratic identity in `PowerSeries ℕ`: `(1 + X) * F = 1 + 2 * X * F^2`. -/
theorem cfGenFun_quadratic_nat :
    (1 + PowerSeries.X) * cfGenFun = 1 + 2 * PowerSeries.X * cfGenFun ^ 2 := by
  ext n
  have hZ' : PowerSeries.coeff n ((1 + PowerSeries.X) * cfGenFunZ) =
      PowerSeries.coeff n (1 + 2 * PowerSeries.X * cfGenFunZ ^ 2) := by
    have heq : (1 + PowerSeries.X) * cfGenFunZ = 1 + 2 * PowerSeries.X * cfGenFunZ ^ 2 := by
      linear_combination -cfGenFunZ_system.2.2.2
    rw [heq]
  have h1 : PowerSeries.coeff n ((1 + PowerSeries.X) * cfGenFunZ) =
      ((PowerSeries.coeff n ((1 + PowerSeries.X) * cfGenFun) : ℕ) : ℤ) := by
    change PowerSeries.coeff n ((1 + PowerSeries.X) * cfGenFunZ) =
      (Nat.castRingHom ℤ) (PowerSeries.coeff n ((1 + PowerSeries.X) * cfGenFun))
    rw [← PowerSeries.coeff_map]
    congr 1; simp [cfGenFunZ]
  have h2 : PowerSeries.coeff n (1 + 2 * PowerSeries.X * cfGenFunZ ^ 2) =
      ((PowerSeries.coeff n (1 + 2 * PowerSeries.X * cfGenFun ^ 2) : ℕ) : ℤ) := by
    change PowerSeries.coeff n (1 + 2 * PowerSeries.X * cfGenFunZ ^ 2) =
      (Nat.castRingHom ℤ) (PowerSeries.coeff n (1 + 2 * PowerSeries.X * cfGenFun ^ 2))
    rw [← PowerSeries.coeff_map]
    congr 1; simp [cfGenFunZ, map_ofNat]
  rw [h1, h2] at hZ'
  exact Int.ofNat.inj hZ'

/-- Coefficient recurrence from the quadratic equation: for all `n`,
`f_{n+1} + f_n = 2 * ∑_{a+b=n} f_a * f_b`. -/
theorem cfCount_quadratic_rec (n : ℕ) :
    cfCount (n + 1) + cfCount n =
      2 * ∑ p ∈ Finset.antidiagonal n, cfCount p.1 * cfCount p.2 := by
  have h := congrArg (PowerSeries.coeff (n + 1)) cfGenFun_quadratic_nat
  have hlhs : PowerSeries.coeff (n + 1) ((1 + PowerSeries.X) * cfGenFun) =
      cfCount (n + 1) + cfCount n := by
    rw [add_mul, one_mul, map_add, coeff_cfGenFun, coeff_X_mul_series, coeff_cfGenFun]
  have hrhs : PowerSeries.coeff (n + 1) (1 + 2 * PowerSeries.X * cfGenFun ^ 2) =
      2 * ∑ p ∈ Finset.antidiagonal n, cfCount p.1 * cfCount p.2 := by
    rw [map_add, PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    rw [show 2 * PowerSeries.X * cfGenFun ^ 2 = PowerSeries.X * (2 * cfGenFun ^ 2) by ring,
      coeff_X_mul_series, show (2 : PowerSeries ℕ) = PowerSeries.C 2 from rfl,
      PowerSeries.coeff_C_mul, pow_two, PowerSeries.coeff_mul]
    simp
  rw [hlhs, hrhs] at h
  exact h

/-- **Generating Function Identification (`main.tex:518`)**:
`2 * F(z) = 1 + PowerSeries.largeSchroderSeries`, directly linking Cartesian Forests to
Mathlib's `PowerSeries.largeSchroderSeries`. -/
theorem two_mul_cfGenFun_eq :
    2 * cfGenFun = 1 + PowerSeries.largeSchroderSeries := by
  have hsmall_rec : ∀ n, Nat.smallSchroder (n + 2) + Nat.smallSchroder (n + 1) =
      2 * ∑ p ∈ Finset.antidiagonal n,
        Nat.smallSchroder (p.1 + 1) * Nat.smallSchroder (p.2 + 1) := by
    intro n
    set L := PowerSeries.map (Nat.castRingHom ℤ) PowerSeries.largeSchroderSeries
    set G : PowerSeries ℤ := PowerSeries.mk (fun k => (Nat.smallSchroder (k + 1) : ℤ))
    have h2G : 2 * G = 1 + L := by
      ext k
      cases k with
      | zero =>
        rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
          map_add, PowerSeries.coeff_one]
        simp only [↓reduceIte, G, L, PowerSeries.coeff_mk, PowerSeries.coeff_map,
          PowerSeries.coeff_largeSchroderSeries]
        norm_num
      | succ k =>
        rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
          map_add, PowerSeries.coeff_one]
        simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, G, L, PowerSeries.coeff_mk,
          PowerSeries.coeff_map, PowerSeries.coeff_largeSchroderSeries]
        have h := congrArg (Nat.cast (R := ℤ)) (Nat.two_mul_smallSchroder_succ (Nat.succ_ne_zero k))
        simpa using h
    have hL : L = 1 + PowerSeries.X * L + PowerSeries.X * L ^ 2 := by
      have := congrArg (PowerSeries.map (Nat.castRingHom ℤ))
        largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
      simpa [L] using this
    have hG_quad : (1 + PowerSeries.X) * G = 1 + 2 * PowerSeries.X * G ^ 2 := by
      have h2 : 2 * ((1 + PowerSeries.X) * G - (1 + 2 * PowerSeries.X * G ^ 2)) = 0 := by
        have hL_eq : L = 2 * G - 1 := by linear_combination -h2G
        have hsub : 2 * G - 1 =
            1 + PowerSeries.X * (2 * G - 1) + PowerSeries.X * (2 * G - 1) ^ 2 := by
          rw [← hL_eq]; exact hL
        linear_combination hsub
      have hcoeff : ∀ k,
          PowerSeries.coeff k ((1 + PowerSeries.X) * G - (1 + 2 * PowerSeries.X * G ^ 2)) = 0 := by
        intro k
        have hck := congrArg (PowerSeries.coeff k) h2
        rw [show 2 * ((1 + PowerSeries.X) * G - (1 + 2 * PowerSeries.X * G ^ 2)) =
            PowerSeries.C 2 * ((1 + PowerSeries.X) * G - (1 + 2 * PowerSeries.X * G ^ 2)) from rfl,
          PowerSeries.coeff_C_mul, map_zero] at hck
        linarith
      ext k
      have hck := hcoeff k
      rw [map_sub] at hck
      linarith
    have hcoeff := congrArg (PowerSeries.coeff (n + 1)) hG_quad
    have hlhs : PowerSeries.coeff (n + 1) ((1 + PowerSeries.X) * G) =
        (Nat.smallSchroder (n + 2) : ℤ) + (Nat.smallSchroder (n + 1) : ℤ) := by
      rw [add_mul, one_mul, map_add, coeff_X_mul_series]
      simp [G]
    have hrhs : PowerSeries.coeff (n + 1) (1 + 2 * PowerSeries.X * G ^ 2) =
        2 * ∑ p ∈ Finset.antidiagonal n,
          (Nat.smallSchroder (p.1 + 1) : ℤ) * (Nat.smallSchroder (p.2 + 1) : ℤ) := by
      rw [map_add, PowerSeries.coeff_one]
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
      rw [show 2 * PowerSeries.X * G ^ 2 = PowerSeries.X * (2 * G ^ 2) by ring,
        coeff_X_mul_series, show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl,
        PowerSeries.coeff_C_mul, pow_two, PowerSeries.coeff_mul]
      simp [G]
    rw [hlhs, hrhs] at hcoeff
    exact_mod_cast hcoeff
  have hpoint : ∀ n, cfCount n = Nat.smallSchroder (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simp
      | succ k =>
        have h1 := cfCount_quadratic_rec k
        have h2 := hsmall_rec k
        have hsum : (∑ p ∈ Finset.antidiagonal k, cfCount p.1 * cfCount p.2) =
            ∑ p ∈ Finset.antidiagonal k,
              Nat.smallSchroder (p.1 + 1) * Nat.smallSchroder (p.2 + 1) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hp_eq := Finset.mem_antidiagonal.mp hp
          rw [ih p.1 (by omega), ih p.2 (by omega)]
        have hk := ih k (by omega)
        rw [hsum, hk] at h1
        change cfCount (k + 1) = Nat.smallSchroder (k + 2)
        omega
  ext n
  cases n with
  | zero =>
    rw [show (2 : PowerSeries ℕ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
      coeff_cfGenFun, map_add, PowerSeries.coeff_one, PowerSeries.coeff_largeSchroderSeries]
    simp [cfCount_zero]
  | succ k =>
    rw [show (2 : PowerSeries ℕ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
      coeff_cfGenFun, map_add, PowerSeries.coeff_one]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, PowerSeries.coeff_largeSchroderSeries,
      hpoint]
    exact Nat.two_mul_smallSchroder_succ (Nat.succ_ne_zero k)

/-- **Enumeration Theorem (`main.tex:518`)**: the number `f_n` of Cartesian Forests with `n`
nodes equals the shifted small Schröder–Hipparchus number `Nat.smallSchroder (n + 1)`
(OEIS A001003). -/
theorem cfCount_eq_smallSchroder (n : ℕ) : cfCount n = Nat.smallSchroder (n + 1) := by
  cases n with
  | zero => simp
  | succ k =>
    have h := congrArg (PowerSeries.coeff (k + 1)) two_mul_cfGenFun_eq
    rw [show (2 : PowerSeries ℕ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul,
      coeff_cfGenFun, map_add, PowerSeries.coeff_one] at h
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, PowerSeries.coeff_largeSchroderSeries] at h
    have h2 : 2 * Nat.smallSchroder (k + 2) = Nat.largeSchroder (k + 1) :=
      Nat.two_mul_smallSchroder_succ (Nat.succ_ne_zero k)
    change cfCount (k + 1) = Nat.smallSchroder (k + 2)
    omega

/-- Schröder Trees with `n + 1` leaves are counted by `f_n` (`main.tex:535`). -/
theorem card_schroderTree_arity (n : ℕ) :
    Fintype.card (TauCeti.ReducedPlanarTree.Arity (n + 1)) = cfCount n := by
  unfold cfCount
  exact Fintype.card_congr (cfEquivSTNodes n).symm

/-! ### D-Finite 3-Term Recurrence and Narayana Closed-Form Formula (`main.tex:519`) -/

/-- D-finite 3-term recurrence for the Schröder–Hipparchus sequence `f_n`:
`(n + 3) * f_{n + 2} + n * f_n = (6 * n + 9) * f_{n + 1}`. -/
theorem cfCount_three_term_rec (n : ℕ) :
    (n + 3) * cfCount (n + 2) + n * cfCount n = (6 * n + 9) * cfCount (n + 1) := by
  set F : PowerSeries ℤ := cfGenFunZ
  set X : PowerSeries ℤ := PowerSeries.X
  set D : PowerSeries ℤ := 4 * X * F - (1 + X)
  have hquad : 2 * X * F ^ 2 - (1 + X) * F + 1 = 0 := cfGenFunZ_system.2.2.2
  have hDsq : D ^ 2 = 1 - 6 * X + X ^ 2 := by
    calc D ^ 2 = 8 * X * (2 * X * F ^ 2 - (1 + X) * F + 1) + (1 - 6 * X + X ^ 2) := by
          dsimp only [D]; ring
      _ = 1 - 6 * X + X ^ 2 := by rw [hquad]; ring
  have hderiv_sq : PowerSeries.derivative (D ^ 2) = PowerSeries.derivative (1 - 6 * X + X ^ 2) :=
    congrArg (PowerSeries.derivative (R := ℤ)) hDsq
  have hderiv_lhs : PowerSeries.derivative (D ^ 2) = 2 * D * PowerSeries.derivative D := by
    rw [pow_two, Derivation.leibniz, smul_eq_mul]; ring
  have hderiv_rhs : PowerSeries.derivative (1 - 6 * X + X ^ 2) = -6 + 2 * X := by
    have h6 : (6 : PowerSeries ℤ) = PowerSeries.C 6 := rfl
    rw [map_add, map_sub, PowerSeries.derivative_one, h6, Derivation.leibniz,
      PowerSeries.derivative_C, PowerSeries.derivative_X, pow_two, Derivation.leibniz,
      PowerSeries.derivative_X]
    simp only [smul_eq_mul, mul_zero, mul_one]
    rw [← h6]; ring
  rw [hderiv_lhs, hderiv_rhs] at hderiv_sq
  have hD_deriv : PowerSeries.derivative D = 4 * (F + X * PowerSeries.derivative F) - 1 := by
    have h4 : (4 : PowerSeries ℤ) = PowerSeries.C 4 := rfl
    dsimp only [D]
    rw [map_sub, map_add, PowerSeries.derivative_one, PowerSeries.derivative_X,
      mul_assoc, h4, Derivation.leibniz, PowerSeries.derivative_C, Derivation.leibniz,
      PowerSeries.derivative_X]
    simp only [smul_eq_mul, mul_zero, add_zero, mul_one]
    rw [← h4]; ring
  -- Multiply `2 * D * D' = -6 + 2 * X` by `D` and use `D^2 = 1 - 6 * X + X^2`.
  have hmul : 2 * (1 - 6 * X + X ^ 2) * PowerSeries.derivative D = (-6 + 2 * X) * D := by
    calc 2 * (1 - 6 * X + X ^ 2) * PowerSeries.derivative D
        = D * (2 * D * PowerSeries.derivative D) := by rw [← hDsq]; ring
      _ = D * (-6 + 2 * X) := by rw [hderiv_sq]
      _ = (-6 + 2 * X) * D := by ring
  rw [hD_deriv] at hmul
  have hdiff_eq :
      8 * ((1 - 6 * X + X ^ 2) * (F + X * PowerSeries.derivative F) -
        (X * (-3 + X) * F + (1 - X))) = 0 := by
    dsimp only [D] at hmul
    linear_combination hmul
  have hcoeff := congrArg (PowerSeries.coeff (n + 2)) hdiff_eq
  rw [show (8 : PowerSeries ℤ) = PowerSeries.C 8 from rfl, PowerSeries.coeff_C_mul,
    map_zero] at hcoeff
  have hzero : PowerSeries.coeff (n + 2)
      ((1 - 6 * X + X ^ 2) * (F + X * PowerSeries.derivative F) -
        (X * (-3 + X) * F + (1 - X))) = 0 := by linarith
  have hFX : ∀ m : ℕ, PowerSeries.coeff m (F + X * PowerSeries.derivative F) =
      ((m + 1 : ℕ) : ℤ) * (cfCount m : ℤ) := by
    intro m
    cases m with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_mul, PowerSeries.constantCoeff_X,
        zero_mul, add_zero, ← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [F, cfCount_zero]
    | succ k =>
      rw [map_add, coeff_cfGenFunZ, coeff_X_mul_series, PowerSeries.coeff_derivative,
        coeff_cfGenFunZ]
      push_cast; ring
  have hX2 : ∀ (g : PowerSeries ℤ) (m : ℕ),
      PowerSeries.coeff (m + 2) (X ^ 2 * g) = PowerSeries.coeff m g := by
    intro g m
    rw [pow_two, mul_assoc, coeff_X_mul_series, coeff_X_mul_series]
  have hlhs_c : PowerSeries.coeff (n + 2)
      ((1 - 6 * X + X ^ 2) * (F + X * PowerSeries.derivative F)) =
      ((n + 3 : ℕ) : ℤ) * (cfCount (n + 2) : ℤ) -
        6 * ((n + 2 : ℕ) : ℤ) * (cfCount (n + 1) : ℤ) +
        ((n + 1 : ℕ) : ℤ) * (cfCount n : ℤ) := by
    have hsplit : (1 - 6 * X + X ^ 2) * (F + X * PowerSeries.derivative F) =
        (F + X * PowerSeries.derivative F) -
          PowerSeries.C 6 * (X * (F + X * PowerSeries.derivative F)) +
          X ^ 2 * (F + X * PowerSeries.derivative F) := by
      have h6 : (6 : PowerSeries ℤ) = PowerSeries.C 6 := rfl
      rw [h6]; ring
    rw [hsplit, map_add, map_sub, PowerSeries.coeff_C_mul, coeff_X_mul_series, hX2, hFX, hFX, hFX]
    ring
  have hrhs_c : PowerSeries.coeff (n + 2) (X * (-3 + X) * F + (1 - X)) =
      -3 * (cfCount (n + 1) : ℤ) + (cfCount n : ℤ) := by
    have hsplit : X * (-3 + X) * F + (1 - X) =
        PowerSeries.C (-3) * (X * F) + X ^ 2 * F + (1 - X) := by
      have h3 : (-3 : PowerSeries ℤ) = PowerSeries.C (-3) := by simp
      rw [h3]; ring
    rw [hsplit, map_add, map_add, map_sub, PowerSeries.coeff_C_mul, coeff_X_mul_series, hX2,
      coeff_cfGenFunZ, coeff_cfGenFunZ, PowerSeries.coeff_one, PowerSeries.coeff_X]
    simp [show n + 2 ≠ 1 by omega]
  rw [map_sub, hlhs_c, hrhs_c] at hzero
  have hint : (((n + 3) * cfCount (n + 2) + n * cfCount n : ℕ) : ℤ) =
      (((6 * n + 9) * cfCount (n + 1) : ℕ) : ℤ) := by
    push_cast at hzero ⊢
    linear_combination hzero
  exact_mod_cast hint

/-- The polynomial `P(u) = 2 + 3u + u^2 = (1 + u)(2 + u)` over `ℤ`. -/
noncomputable def schroderPoly : Polynomial ℤ :=
  Polynomial.C 2 + Polynomial.C 3 * Polynomial.X + Polynomial.X ^ 2

/-- Unfolding equation for `schroderPoly`. -/
theorem schroderPoly_eq :
    schroderPoly = Polynomial.C 2 + Polynomial.C 3 * Polynomial.X + Polynomial.X ^ 2 := by
  rfl

/-- The Narayana sum `∑_{i=1}^n C(n, i) * C(n, i - 1) * 2^{i - 1}` (`main.tex:519`). -/
def narayanaSum (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 n, n.choose i * n.choose (i - 1) * 2 ^ (i - 1)

/-- Coefficient identity: `[u^{n-1}] (2 + 3u + u^2)^n = 2 * narayanaSum n` for `n ≥ 1`. -/
theorem coeff_schroderPoly_pow (n : ℕ) (hn : 1 ≤ n) :
    (schroderPoly ^ n).coeff (n - 1) = (2 * narayanaSum n : ℤ) := by
  have hfac : schroderPoly = (1 + Polynomial.X) * (Polynomial.C 2 + Polynomial.X) := by
    unfold schroderPoly
    have h2 : (Polynomial.C 2 : Polynomial ℤ) = 2 := rfl
    have h3 : (Polynomial.C 3 : Polynomial ℤ) = 3 := rfl
    rw [h2, h3]; ring
  rw [hfac, mul_pow, Polynomial.coeff_mul]
  have h1 : ∀ k, ((1 + Polynomial.X : Polynomial ℤ) ^ n).coeff k = (n.choose k : ℤ) := by
    intro k
    rw [add_comm, Polynomial.coeff_X_add_one_pow]
  have h2 : ∀ k, ((Polynomial.C 2 + Polynomial.X : Polynomial ℤ) ^ n).coeff k =
      (n.choose k : ℤ) * 2 ^ (n - k) := by
    intro k
    rw [add_comm, add_pow]
    change Polynomial.lcoeff ℤ k (∑ m ∈ Finset.range (n + 1), _) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hterm : ∀ m ∈ Finset.range (n + 1),
        (Polynomial.X ^ m * Polynomial.C (2 : ℤ) ^ (n - m) *
          ((n.choose m : ℕ) : Polynomial ℤ)).coeff k =
        if m = k then (n.choose k : ℤ) * 2 ^ (n - k) else 0 := by
      intro m _
      have hrew : Polynomial.X ^ m * Polynomial.C (2 : ℤ) ^ (n - m) *
            ((n.choose m : ℕ) : Polynomial ℤ) =
          Polynomial.C ((n.choose m : ℤ) * 2 ^ (n - m)) * Polynomial.X ^ m := by
        rw [← map_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul,
          mul_comm ((2 : ℤ) ^ (n - m)), mul_comm]
      rw [hrew, Polynomial.coeff_C_mul_X_pow]
      by_cases hmk : m = k
      · subst hmk; simp
      · have hkm : k ≠ m := fun h => hmk h.symm
        simp [hmk, hkm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hkn
    · rfl
    · rw [Finset.mem_range] at hkn
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hsum_eq :
      (∑ p ∈ Finset.antidiagonal (n - 1),
        ((1 + Polynomial.X : Polynomial ℤ) ^ n).coeff p.1 *
          ((Polynomial.C 2 + Polynomial.X : Polynomial ℤ) ^ n).coeff p.2) =
      ∑ k ∈ Finset.range n, (n.choose (n - 1 - k) : ℤ) * ((n.choose k : ℤ) * 2 ^ (n - k)) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
      ((1 + Polynomial.X : Polynomial ℤ) ^ n).coeff a *
        ((Polynomial.C 2 + Polynomial.X : Polynomial ℤ) ^ n).coeff b) (n - 1)]
    have hlen : (n - 1).succ = n := by omega
    rw [hlen]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k < n := Finset.mem_range.mp hk
    rw [h1, h2]
    have hidx : n - 1 - (n - 1 - k) = k := by omega
    rw [hidx]
  rw [hsum_eq]
  unfold narayanaSum
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk
    have hkn := Finset.mem_range.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have h1' := Finset.mem_range.mp hk₁
    have h2' := Finset.mem_range.mp hk₂
    omega
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    exact ⟨n - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    have hkn := Finset.mem_range.mp hk
    have hch : n.choose k = n.choose (n - k) := (Nat.choose_symm (by omega)).symm
    have hsub : n - 1 - k = n - k - 1 := by omega
    have hpow : (2 : ℤ) ^ (n - k) = 2 * 2 ^ (n - k - 1) := by
      have : n - k = (n - k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    rw [hch, hsub, hpow]
    ring

/-- Polynomial derivative telescoping recurrence for `d_k = (schroderPoly ^ k).coeff (k - 1)`:
`(k + 1) * (k - 1) * d_k - (6 * k - 3) * k * d_{k - 1} + k * (k - 1) * d_{k - 2} = 0` (`k ≥ 3`). -/
private theorem schroderPoly_coeff_rec (k : ℕ) (hk : 3 ≤ k) :
    ((k + 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) * (schroderPoly ^ k).coeff (k - 1) -
      ((6 * k - 3 : ℕ) : ℤ) * (k : ℤ) * (schroderPoly ^ (k - 1)).coeff (k - 2) +
      (k : ℤ) * ((k - 1 : ℕ) : ℤ) * (schroderPoly ^ (k - 2)).coeff (k - 3) = 0 := by
  set P := schroderPoly
  set X : Polynomial ℤ := Polynomial.X
  set Q : Polynomial ℤ :=
    Polynomial.C ((k - 1 : ℕ) : ℤ) * X ^ 2 - Polynomial.C 3 * X -
      Polynomial.C (2 * ((k + 1 : ℕ) : ℤ))
  set S : Polynomial ℤ := Q * P ^ (k - 1)
  have hP_deriv : Polynomial.derivative P = Polynomial.C 3 + Polynomial.C 2 * X := by
    unfold P schroderPoly
    simp [Polynomial.derivative_pow]
    ring
  have hQ_deriv : Polynomial.derivative Q =
      Polynomial.C (2 * ((k - 1 : ℕ) : ℤ)) * X - Polynomial.C 3 := by
    dsimp only [Q, X]
    simp [Polynomial.derivative_pow]
    ring
  have hS_deriv : X * Polynomial.derivative S - Polynomial.C ((k - 1 : ℕ) : ℤ) * S =
      (Polynomial.C (((k + 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ)) * P ^ 2 -
        Polynomial.C (((6 * k - 3 : ℕ) : ℤ) * (k : ℤ)) * X * P +
        Polynomial.C ((k : ℤ) * ((k - 1 : ℕ) : ℤ)) * X ^ 2) * P ^ (k - 2) := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    have hderiv_pow : Polynomial.derivative (P ^ (k - 1)) =
        Polynomial.C ((k - 1 : ℕ) : ℤ) * P ^ (k - 2) * Polynomial.derivative P := by
      rw [Polynomial.derivative_pow, show k - 1 - 1 = k - 2 by omega]
    have hP_pow : P ^ (k - 1) = P ^ (k - 2) * P := by
      rw [← pow_succ, ← hk1]
    have hLHS : X * Polynomial.derivative S - Polynomial.C ((k - 1 : ℕ) : ℤ) * S =
        (X * Polynomial.derivative Q * P +
          Polynomial.C ((k - 1 : ℕ) : ℤ) * Q * (X * Polynomial.derivative P - P)) *
          P ^ (k - 2) := by
      dsimp only [S]
      rw [Polynomial.derivative_mul, hderiv_pow, hP_pow]
      ring
    rw [hLHS]
    congr 1
    rw [hQ_deriv, hP_deriv]
    dsimp only [Q, P, schroderPoly]
    have hcast1 : ((6 * k - 3 : ℕ) : ℤ) = 6 * (k : ℤ) - 3 := by omega
    have hcast2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    have hcast3 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
    simp only [hcast1, hcast2, hcast3, map_mul, map_sub, map_add, map_ofNat, map_one,
      Polynomial.C_eq_natCast]
    ring
  -- For ANY polynomial `S`, `[X^m](X * S' - m * S) = 0`!
  have hzero :
      (X * Polynomial.derivative S - Polynomial.C ((k - 1 : ℕ) : ℤ) * S).coeff (k - 1) = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hkm : k - 1 = (k - 2) + 1 := by omega
    conv_lhs => rw [hkm, Polynomial.coeff_X_mul, Polynomial.coeff_derivative, ← hkm]
    have : ((k - 2 : ℕ) : ℤ) + 1 = ((k - 1 : ℕ) : ℤ) := by omega
    rw [this]; ring
  rw [hS_deriv] at hzero
  have hrhs :
      ((Polynomial.C (((k + 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ)) * P ^ 2 -
        Polynomial.C (((6 * k - 3 : ℕ) : ℤ) * (k : ℤ)) * X * P +
        Polynomial.C ((k : ℤ) * ((k - 1 : ℕ) : ℤ)) * X ^ 2) * P ^ (k - 2)).coeff (k - 1) =
      ((k + 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ) * (P ^ k).coeff (k - 1) -
        ((6 * k - 3 : ℕ) : ℤ) * (k : ℤ) * (P ^ (k - 1)).coeff (k - 2) +
        (k : ℤ) * ((k - 1 : ℕ) : ℤ) * (P ^ (k - 2)).coeff (k - 3) := by
    have h1 : P ^ 2 * P ^ (k - 2) = P ^ k := by rw [← pow_add]; congr 1; omega
    have h2 : P * P ^ (k - 2) = P ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hdist :
        (Polynomial.C (((k + 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ)) * P ^ 2 -
          Polynomial.C (((6 * k - 3 : ℕ) : ℤ) * (k : ℤ)) * X * P +
          Polynomial.C ((k : ℤ) * ((k - 1 : ℕ) : ℤ)) * X ^ 2) * P ^ (k - 2) =
        Polynomial.C (((k + 1 : ℕ) : ℤ) * ((k - 1 : ℕ) : ℤ)) * P ^ k -
          Polynomial.C (((6 * k - 3 : ℕ) : ℤ) * (k : ℤ)) * (X * P ^ (k - 1)) +
          Polynomial.C ((k : ℤ) * ((k - 1 : ℕ) : ℤ)) * (X ^ 2 * P ^ (k - 2)) := by
      rw [← h1, ← h2]; ring
    rw [hdist, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    have hX1 : (X * P ^ (k - 1)).coeff (k - 1) = (P ^ (k - 1)).coeff (k - 2) := by
      have : k - 1 = (k - 2) + 1 := by omega
      rw [this, Polynomial.coeff_X_mul]
    have hX2 : (X ^ 2 * P ^ (k - 2)).coeff (k - 1) = (P ^ (k - 2)).coeff (k - 3) := by
      have : k - 1 = (k - 3) + 2 := by omega
      rw [this, Polynomial.coeff_X_pow_mul]
    rw [hX1, hX2]
  rw [hrhs] at hzero
  exact hzero

/-- Exact natural-number Narayana formula (`main.tex:519`):
`n * f_n = ∑_{i=1}^n C(n, i) * C(n, i - 1) * 2^{i - 1}` for all `n ≥ 1`. -/
theorem mul_cfCount_eq_narayana_sum (n : ℕ) (hn : 1 ≤ n) :
    n * cfCount n = narayanaSum n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · omega
    · have hf1 : cfCount 1 = 1 := by
        have h := cfCount_quadratic_rec 0
        simp [cfCount_zero] at h
        omega
      have h2 : narayanaSum 1 = 1 := by decide
      change 1 * cfCount 1 = narayanaSum 1
      omega
    · have hf1 : cfCount 1 = 1 := by
        have h := cfCount_quadratic_rec 0
        simp [cfCount_zero] at h
        omega
      have hf2 : cfCount 2 = 3 := by
        have h := cfCount_quadratic_rec 1
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => cfCount a * cfCount b) 1] at h
        simp [Finset.sum_range_succ, cfCount_zero, hf1] at h
        omega
      have h2 : narayanaSum 2 = 6 := by decide
      change 2 * cfCount 2 = narayanaSum 2
      omega
    · set k := m + 3
      have hk3 : 3 ≤ k := by omega
      have hrec_f := cfCount_three_term_rec (m + 1)
      have hrec_p := schroderPoly_coeff_rec k hk3
      have hk1 : k - 1 = m + 2 := by omega
      have hk2 : k - 2 = m + 1 := by omega
      have hk3' : k - 3 = m := by omega
      have hc1 := coeff_schroderPoly_pow k (by omega)
      have hc2 := coeff_schroderPoly_pow (m + 2) (by omega)
      have hc3 := coeff_schroderPoly_pow (m + 1) (by omega)
      rw [hk1] at hc1
      rw [hk1, hk2, hk3'] at hrec_p
      have hsub1 : (m + 2) - 1 = m + 1 := by omega
      have hsub2 : (m + 1) - 1 = m := by omega
      rw [hsub1] at hc2
      rw [hsub2] at hc3
      rw [hc1, hc2, hc3] at hrec_p
      have ih1 := ih (m + 2) (by omega) (by omega)
      have ih2 := ih (m + 1) (by omega) (by omega)
      rw [← ih1, ← ih2] at hrec_p
      have hrec_fZ : ((m + 4 : ℤ) * (cfCount (m + 3) : ℤ) +
          (m + 1 : ℤ) * (cfCount (m + 1) : ℤ)) = (6 * (m : ℤ) + 15) * (cfCount (m + 2) : ℤ) := by
        have := congrArg (Nat.cast (R := ℤ)) hrec_f
        push_cast at this
        linarith
      have hmul_eq : (2 * ((m + 4 : ℕ) : ℤ) * ((m + 2 : ℕ) : ℤ)) *
          ((narayanaSum (m + 3) : ℤ) - ((m + 3 : ℕ) : ℤ) * (cfCount (m + 3) : ℤ)) = 0 := by
        have h6k : ((6 * k - 3 : ℕ) : ℤ) = 6 * (m : ℤ) + 15 := by omega
        have hk_eq : (k : ℤ) = (m : ℤ) + 3 := by omega
        have hk1_eq : ((k + 1 : ℕ) : ℤ) = (m : ℤ) + 4 := by omega
        rw [h6k, hk_eq, hk1_eq] at hrec_p
        push_cast at hrec_p ⊢
        linear_combination hrec_p - (2 * ((m : ℤ) + 3) * ((m : ℤ) + 2)) * hrec_fZ
      have hpos : (2 * ((m + 4 : ℕ) : ℤ) * ((m + 2 : ℕ) : ℤ)) ≠ 0 := by positivity
      have hdiff0 : (narayanaSum (m + 3) : ℤ) - ((m + 3 : ℕ) : ℤ) * (cfCount (m + 3) : ℤ) = 0 :=
        (mul_eq_zero.mp hmul_eq).resolve_left hpos
      have heqZ : (((m + 3) * cfCount (m + 3) : ℕ) : ℤ) = (narayanaSum (m + 3) : ℤ) := by
        push_cast at hdiff0 ⊢; linarith
      exact_mod_cast heqZ

/-- Polynomial coefficient identity `2 * n * f_n = [u^{n-1}] (2 + 3u + u^2)^n` for `n ≥ 1`
(used in `Asymptotics.lean` for the exact trigonometric integral representation). -/
theorem coeff_schroderPoly_pow_eq (n : ℕ) (hn : 1 ≤ n) :
    (schroderPoly ^ n).coeff (n - 1) = (2 * n * cfCount n : ℤ) := by
  rw [coeff_schroderPoly_pow n hn, ← mul_cfCount_eq_narayana_sum n hn]
  push_cast; ring

/-- **Narayana Closed-Form Formula (`main.tex:519`)**:
`f_n = ∑_{i=1}^n (1 / n) * C(n, i) * C(n, i - 1) * 2^{i - 1}` for all `n ≥ 1`. -/
theorem cfCount_eq_narayana_sum_rat (n : ℕ) (hn : 1 ≤ n) :
    (cfCount n : ℚ) =
      ∑ i ∈ Finset.Icc 1 n,
        (1 / (n : ℚ)) * (n.choose i : ℚ) * (n.choose (i - 1) : ℚ) * (2 : ℚ) ^ (i - 1) := by
  have hmul := congrArg (Nat.cast (R := ℚ)) (mul_cfCount_eq_narayana_sum n hn)
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold narayanaSum at hmul
  push_cast at hmul
  have hsum : (∑ i ∈ Finset.Icc 1 n,
      (1 / (n : ℚ)) * (n.choose i : ℚ) * (n.choose (i - 1) : ℚ) * (2 : ℚ) ^ (i - 1)) =
      (1 / (n : ℚ)) * ∑ i ∈ Finset.Icc 1 n,
        ((n.choose i : ℚ) * (n.choose (i - 1) : ℚ) * (2 : ℚ) ^ (i - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, ← hmul]
  field_simp

end Papers.arxiv_2506_02704
