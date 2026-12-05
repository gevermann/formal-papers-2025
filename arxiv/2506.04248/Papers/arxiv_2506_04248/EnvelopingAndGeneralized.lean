module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Cesar Jaramillo Quiceno, "A New
   $q$-Heisenberg Algebra", arXiv:2506.04248 (v1), https://arxiv.org/abs/2506.04248. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.RingQuot
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import TauCeti.Algebra.Lie.Heisenberg.Basic
public import TauCeti.QuantumGroups.QuantumPlane.Basic

/-!
# Enveloping, Generalized, and $q$-$\hbar$ Heisenberg Algebras

This module formalizes Subsections 1.4–1.6 of Julio Cesar Jaramillo Quiceno, *A New
$q$-Heisenberg Algebra* (`arXiv:2506.04248v1`), covering Lie enveloping pairs, Gaddis's
$(p,q)$-quantum Heisenberg enveloping algebra $\mathcal{H}_{p,q}$, the generalized and
$q$-generalized Heisenberg algebras $\mathcal{H}(f)$ and $\mathcal{H}_q(f,g)$, quantum phase
space $\mathbb{R}^2_q$, and Aref'eva–Volovich's $q$-$\hbar$ Heisenberg algebras, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_04248.universalEnveloping_map_lie`: commutator-bracket homomorphism
  identity for `UniversalEnvelopingAlgebra.ι` (Definitions 1.11–1.15).
* `Papers.arxiv_2506_04248.pqInt` and `Papers.arxiv_2506_04248.GaddisPQAlgebra`: Gaddis's
  two-parameter quantum Heisenberg enveloping algebra $\mathcal{H}_{p,q}$, closed-form
  $(p,q)$-integer identities `pqInt_mul_sub` and `pqInt_eq_div`, inductive commutation identities
  `GaddisPQAlgebra.y_mul_x_pow_succ` and `GaddisPQAlgebra.y_pow_succ_mul_x`, the Lie enveloping
  isomorphism `GaddisPQAlgebra.equivUniversalEnvelopingHeisenberg` with
  `UniversalEnvelopingAlgebra ℂ (TauCeti.heisenberg ℂ)`, and `GaddisPQAlgebra.counterexample_eq29c`.
* `Papers.arxiv_2506_04248.QGeneralizedHeisenbergAlgebra` and
  `Papers.arxiv_2506_04248.GeneralizedHeisenbergAlgebra`: Razavinia–Lopes and
  Ouyang–Liu–Xiang generalized Heisenberg algebras, with `QGeneralizedHeisenbergAlgebra.nontrivial`.
* `Papers.arxiv_2506_04248.QuantumPhaseSpace`: multi-mode quantum phase space $\mathbb{R}^2_q$
  (Definition 1.22), with `QuantumPhaseSpace.equivQuantumPlane` to `TauCeti.QuantumPlane`.
* `Papers.arxiv_2506_04248.ArefevaVolovichAlgebra`,
  `Papers.arxiv_2506_04248.ArefevaVolovichQuantAlgebra`, and
  `Papers.arxiv_2506_04248.ArefevaVolovichCombinedAlgebra`: index-polymorphic Aref'eva–Volovich
  $q$-$\hbar$ Heisenberg algebras with nontriviality proofs and `counterexample_table1_row14`.

## Source correspondence

* Subsection 1.4 (`\label{env}`, Definitions 1.11–1.17 `Jasson-Gaddis2016`, eqs. `\ref{29a}`–
  `\ref{29d}`), Subsection 1.5 (Definition 1.19 `OuyangLiuXiang2015` eq. `\ref{30}`, Definition
  1.20 `Razavinia-Lopes2020` eqs. `\ref{31lr}`–`\ref{33lr}`, Example 1.21), Subsection 1.6
  (Definition 1.22, Definition 1.23 `\label{Arefeva-Volovich1991definition2}`, Definition 1.24
  `\label{Arefeva-Volovich1991definition}`, Example 1.25).

## Formalization Notes

* In Subsection 1.4, eq. (`\ref{29c}`) (line 451) writes $[k]_{p,q}$ for the coefficient in
  $\hat{y}\hat{x}^k = q^k\hat{x}^k\hat{y} + \hbar[k]_{p,q}\hat{x}^{k-1}\hat{z}$, whereas under the
  defining relation (`\ref{29a}`) $\hat{z}\hat{x} = q^{-1}\hat{x}\hat{z}$ (line 440) the
  coefficient is $[k]_{q,q}$ (coinciding with $[k]_{p,q}$ when $p = q$);
  `GaddisPQAlgebra.y_mul_x_pow_succ` proves the exact identity with $[k]_{q,q}$, and
  `GaddisPQAlgebra.counterexample_eq29c` shows at $p = 2, q = 3, \hbar = 1, k = 2$ that
  eq. (`\ref{29c}`) with $[2]_{p,q}$ fails in `GaddisPQAlgebra`.
-/

public section

namespace Papers.arxiv_2506_04248

open Complex

section GaddisPQAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- Canonical enveloping algebra commutator identity (Definitions 1.11–1.15, Kac 2010): for any
commutative ring `k` and `k`-Lie algebra `g`, the universal enveloping map
`UniversalEnvelopingAlgebra.ι k` sends the Lie bracket `⁅x, y⁆` to the associative commutator
`ι x * ι y - ι y * ι x`. -/
theorem universalEnveloping_map_lie {k : Type*} [CommRing k] {g : Type*} [LieRing g]
    [LieAlgebra k g] (x y : g) :
    UniversalEnvelopingAlgebra.ι k ⁅x, y⁆ =
      UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y -
        UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k x := by
  simpa only [LieRing.of_associative_ring_bracket] using
    (UniversalEnvelopingAlgebra.ι k (L := g)).map_lie (x := x) (y := y)

/-- The two-parameter $(p, q)$-integer $[k]_{p,q} = \sum_{i=0}^{k-1} q^i p^{-(k-1-i)}$
(eq. `\ref{29b}` of the source). -/
noncomputable def pqInt (p q : ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range k, q ^ i * (p⁻¹) ^ (k - 1 - i)

/-- Unfolding lemma for `pqInt`. -/
theorem pqInt_def (p q : ℂ) (k : ℕ) :
    pqInt p q k = ∑ i ∈ Finset.range k, q ^ i * (p⁻¹) ^ (k - 1 - i) := by rfl

@[simp]
theorem pqInt_zero (p q : ℂ) : pqInt p q 0 = 0 := by
  simp [pqInt]

@[simp]
theorem pqInt_one (p q : ℂ) : pqInt p q 1 = 1 := by
  simp [pqInt]

/-- Recurrence $[k + 1]_{p,q} = q^k + p^{-1} [k]_{p,q}$ for the $(p,q)$-integer. -/
theorem pqInt_succ (p q : ℂ) (k : ℕ) :
    pqInt p q (k + 1) = q ^ k + p⁻¹ * pqInt p q k := by
  unfold pqInt
  rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
    Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < k := Finset.mem_range.mp hi
  have hexp : k - i = (k - 1 - i) + 1 := by omega
  rw [hexp, pow_succ]
  ring

/-- Left-shift recurrence $[k + 1]_{q,q} = q^{-k} + q [k]_{q,q}$ for the diagonal
$(q,q)$-integer. -/
theorem pqInt_diag_succ (q : ℂ) (k : ℕ) :
    pqInt q q (k + 1) = (q⁻¹) ^ k + q * pqInt q q k := by
  unfold pqInt
  rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, one_mul, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < k := Finset.mem_range.mp hi
  have hexp : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
  rw [hexp, pow_succ']
  ring

/-- Additive identity $[n + m]_{q,q} = q^n [m]_{q,q} + q^{-m} [n]_{q,q}$. -/
theorem pqInt_diag_add (q : ℂ) (n m : ℕ) :
    pqInt q q (n + m) = q ^ n * pqInt q q m + (q⁻¹) ^ m * pqInt q q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, pqInt_diag_succ, ih, pqInt_diag_succ, pow_succ']
    ring

/-- Closed-form identity $(q - p^{-1}) [k]_{p,q} = q^k - p^{-k}$ for $k \in \mathbb{N}$
(eq. `\ref{29b}` of the source). -/
theorem pqInt_mul_sub (p q : ℂ) (k : ℕ) :
    (q - p⁻¹) * pqInt p q k = q ^ k - (p⁻¹) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pqInt_succ, mul_add, ← mul_assoc, mul_comm (q - p⁻¹) p⁻¹, mul_assoc, ih]
    rw [pow_succ', pow_succ']
    ring

/-- Closed-form quotient $[k]_{p,q} = \frac{q^k - p^{-k}}{q - p^{-1}}$ when $q \neq p^{-1}$
(eq. `\ref{29b}` of the source). -/
theorem pqInt_eq_div {p q : ℂ} (h : q ≠ p⁻¹) (k : ℕ) :
    pqInt p q k = (q ^ k - (p⁻¹) ^ k) / (q - p⁻¹) := by
  rw [eq_div_iff (sub_ne_zero.mpr h), mul_comm]
  exact pqInt_mul_sub p q k

/-- Generators of Gaddis's two-parameter quantum Heisenberg enveloping algebra
$\mathcal{H}_{p,q}$: $\hat{x}, \hat{y}, \hat{z}$. -/
inductive GaddisGen : Type
  | x | y | z
  deriving DecidableEq

/-- Defining relations of Gaddis's two-parameter quantum Heisenberg enveloping algebra
$\mathcal{H}_{p,q}$: $\hat{z}\hat{x} = q^{-1}\hat{x}\hat{z}$,
$\hat{z}\hat{y} = p\hat{y}\hat{z}$, and $\hat{y}\hat{x} - q\hat{x}\hat{y} = \hbar\hat{z}$. -/
inductive GaddisRel (p q ℏ : ℂ) :
    FreeAlgebra ℂ GaddisGen → FreeAlgebra ℂ GaddisGen → Prop
  | zx :
      GaddisRel p q ℏ
        (FreeAlgebra.ι ℂ .z * FreeAlgebra.ι ℂ .x)
        (q⁻¹ • (FreeAlgebra.ι ℂ .x * FreeAlgebra.ι ℂ .z))
  | zy :
      GaddisRel p q ℏ
        (FreeAlgebra.ι ℂ .z * FreeAlgebra.ι ℂ .y)
        (p • (FreeAlgebra.ι ℂ .y * FreeAlgebra.ι ℂ .z))
  | yx :
      GaddisRel p q ℏ
        (FreeAlgebra.ι ℂ .y * FreeAlgebra.ι ℂ .x - q • (FreeAlgebra.ι ℂ .x * FreeAlgebra.ι ℂ .y))
        (ℏ • FreeAlgebra.ι ℂ .z)

/-- Gaddis's two-parameter quantum Heisenberg enveloping algebra $\mathcal{H}_{p,q}$. -/
abbrev GaddisPQAlgebra (p q ℏ : ℂ) : Type :=
  RingQuot (GaddisRel p q ℏ)

namespace GaddisPQAlgebra

variable {p q ℏ : ℂ}

/-- Generator $\hat{x}$ in `GaddisPQAlgebra p q ℏ`. -/
noncomputable def x : GaddisPQAlgebra p q ℏ :=
  RingQuot.mkAlgHom ℂ (GaddisRel p q ℏ) (FreeAlgebra.ι ℂ .x)

/-- Generator $\hat{y}$ in `GaddisPQAlgebra p q ℏ`. -/
noncomputable def y : GaddisPQAlgebra p q ℏ :=
  RingQuot.mkAlgHom ℂ (GaddisRel p q ℏ) (FreeAlgebra.ι ℂ .y)

/-- Central-deformed generator $\hat{z}$ in `GaddisPQAlgebra p q ℏ`. -/
noncomputable def z : GaddisPQAlgebra p q ℏ :=
  RingQuot.mkAlgHom ℂ (GaddisRel p q ℏ) (FreeAlgebra.ι ℂ .z)

/-- Defining relation $\hat{z}\hat{x} = q^{-1}\hat{x}\hat{z}$. -/
theorem z_mul_x : z (p := p) (q := q) (ℏ := ℏ) * x = q⁻¹ • (x * z) := by
  simpa only [z, x, map_mul, map_smul] using
    RingQuot.mkAlgHom_rel ℂ (GaddisRel.zx (p := p) (q := q) (ℏ := ℏ))

/-- Defining relation $\hat{z}\hat{y} = p\hat{y}\hat{z}$. -/
theorem z_mul_y : z (p := p) (q := q) (ℏ := ℏ) * y = p • (y * z) := by
  simpa only [z, y, map_mul, map_smul] using
    RingQuot.mkAlgHom_rel ℂ (GaddisRel.zy (p := p) (q := q) (ℏ := ℏ))

/-- Defining relation $\hat{y}\hat{x} - q\hat{x}\hat{y} = \hbar\hat{z}$. -/
theorem y_mul_x_sub :
    y (p := p) (q := q) (ℏ := ℏ) * x - q • (x * y) = ℏ • z := by
  simpa only [y, x, z, map_sub, map_smul, map_mul] using
    RingQuot.mkAlgHom_rel ℂ (GaddisRel.yx (p := p) (q := q) (ℏ := ℏ))

/-- Rearranged relation $\hat{y}\hat{x} = q\hat{x}\hat{y} + \hbar\hat{z}$. -/
theorem y_mul_x :
    y (p := p) (q := q) (ℏ := ℏ) * x = q • (x * y) + ℏ • z :=
  (sub_eq_iff_eq_add.mp (y_mul_x_sub (p := p) (q := q) (ℏ := ℏ))).trans (add_comm _ _)

/-- Moving $\hat{z}$ past $\hat{x}^k$: $\hat{z}\hat{x}^k = q^{-k}\hat{x}^k\hat{z}$. -/
theorem z_mul_x_pow (k : ℕ) :
    z (p := p) (q := q) (ℏ := ℏ) * x ^ k = (q⁻¹) ^ k • (x ^ k * z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ (x (p := p) (q := q) (ℏ := ℏ)), ← mul_assoc, ih, smul_mul_assoc,
      mul_assoc (x ^ k), z_mul_x, mul_smul_comm, ← mul_assoc (x ^ k) x z, ← pow_succ,
      smul_smul, ← pow_succ]

/-- Moving $\hat{y}$ past $\hat{z}$ when $p \neq 0$: $\hat{y}\hat{z} = p^{-1}\hat{z}\hat{y}$. -/
theorem y_mul_z (hp : p ≠ 0) :
    y (p := p) (q := q) (ℏ := ℏ) * z = p⁻¹ • (z * y) := by
  have h := congrArg (fun w => p⁻¹ • w) (z_mul_y (p := p) (q := q) (ℏ := ℏ))
  rw [smul_smul, inv_mul_cancel₀ hp, one_smul] at h
  exact h.symm

/-- Consistency identity in $\mathcal{H}_{p,q}$: $(p^{-1} - q^{-1})\hbar \hat{z}^2 = 0$. -/
theorem z_sq_consistency (hp : p ≠ 0) :
    ((p⁻¹ - q⁻¹) * ℏ) • (z (p := p) (q := q) (ℏ := ℏ) ^ 2) = 0 := by
  by_cases hq : q = 0
  · subst hq
    have hzx0 : z (p := p) (q := 0) (ℏ := ℏ) * x = 0 := by simp [z_mul_x]
    have h1 : y (p := p) (q := 0) (ℏ := ℏ) * (z * x) = 0 := by rw [hzx0, mul_zero]
    have h2 : y (p := p) (q := 0) (ℏ := ℏ) * (z * x) =
        (p⁻¹ * ℏ) • (z (p := p) (q := 0) (ℏ := ℏ) ^ 2) := by
      calc
        y (p := p) (q := 0) (ℏ := ℏ) * (z * x) = (y * z) * x := by rw [mul_assoc]
        _ = p⁻¹ • (z * (y * x)) := by rw [y_mul_z hp, smul_mul_assoc, mul_assoc]
        _ = p⁻¹ • (z * ((0 : ℂ) • (x * y) + ℏ • z)) := by rw [y_mul_x]
        _ = (p⁻¹ * ℏ) • (z ^ 2) := by
              rw [zero_smul, zero_add, mul_smul_comm, smul_smul, sq]
    rw [h1] at h2
    simpa using h2.symm
  · have lhs :
        y (p := p) (q := q) (ℏ := ℏ) * (z * x) =
          p⁻¹ • (x * z * y) + (p⁻¹ * ℏ) • (z ^ 2) := by
      calc
        y (p := p) (q := q) (ℏ := ℏ) * (z * x) = (y * z) * x := by rw [mul_assoc]
        _ = p⁻¹ • (z * (y * x)) := by rw [y_mul_z hp, smul_mul_assoc, mul_assoc]
        _ = p⁻¹ • (z * (q • (x * y) + ℏ • z)) := by rw [y_mul_x]
        _ = (p⁻¹ * q) • ((z * x) * y) + (p⁻¹ * ℏ) • (z ^ 2) := by
              rw [mul_add, mul_smul_comm, mul_smul_comm, smul_add, smul_smul, smul_smul,
                mul_assoc, sq]
        _ = p⁻¹ • (x * z * y) + (p⁻¹ * ℏ) • (z ^ 2) := by
              rw [z_mul_x, smul_mul_assoc, smul_smul]
              congr 2
              field_simp
    have rhs :
        y (p := p) (q := q) (ℏ := ℏ) * (q⁻¹ • (x * z)) =
          p⁻¹ • (x * z * y) + (q⁻¹ * ℏ) • (z ^ 2) := by
      calc
        y (p := p) (q := q) (ℏ := ℏ) * (q⁻¹ • (x * z)) = q⁻¹ • ((y * x) * z) := by
              rw [mul_smul_comm, mul_assoc]
        _ = q⁻¹ • ((q • (x * y) + ℏ • z) * z) := by rw [y_mul_x]
        _ = (q⁻¹ * q) • (x * (y * z)) + (q⁻¹ * ℏ) • (z ^ 2) := by
              rw [add_mul, smul_mul_assoc, smul_mul_assoc, smul_add, smul_smul, smul_smul,
                mul_assoc, sq]
        _ = p⁻¹ • (x * z * y) + (q⁻¹ * ℏ) • (z ^ 2) := by
              rw [y_mul_z hp, mul_smul_comm, smul_smul, ← mul_assoc]
              congr 2
              field_simp
    have eq1 : y (p := p) (q := q) (ℏ := ℏ) * (z * x) = y * (q⁻¹ • (x * z)) := by
      rw [z_mul_x]
    rw [lhs, rhs] at eq1
    have eq2 := add_left_cancel eq1
    have eq3 := sub_eq_zero.mpr eq2
    rwa [← sub_smul, ← sub_mul] at eq3

/-- Consequence of `z_sq_consistency`: whenever $p \neq q$, $p \neq 0$, $q \neq 0$, and
$\hbar \neq 0$, the element $\hat{z}$ is nilpotent ($\hat{z}^2 = 0$) in `GaddisPQAlgebra p q ℏ`. -/
theorem z_sq_eq_zero_of_ne (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p ≠ q) (hℏ : ℏ ≠ 0) :
    z (p := p) (q := q) (ℏ := ℏ) ^ 2 = 0 := by
  have hcoeff : (p⁻¹ - q⁻¹) * ℏ ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr fun hinv => hpq ?_) hℏ
    have hmul : q = p := by
      calc q = p * (p⁻¹ * q) := by rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
        _ = p * (q⁻¹ * q) := by rw [hinv]
        _ = p := by rw [inv_mul_cancel₀ hq, mul_one]
    exact hmul.symm
  have h := congrArg (fun w => ((p⁻¹ - q⁻¹) * ℏ)⁻¹ • w) (z_sq_consistency (p := p) (q := q)
    (ℏ := ℏ) hp)
  rw [smul_smul, inv_mul_cancel₀ hcoeff, one_smul, smul_zero] at h
  exact h

/-- Inductive identity (eq. `\ref{29c}` corrected):
$\hat{y}\hat{x}^{k+1} = q^{k+1}\hat{x}^{k+1}\hat{y} + \hbar [k+1]_{q,q} \hat{x}^k \hat{z}$
for every $k \in \mathbb{N}$ (and with $[k+1]_{p,q}$ when $p = q$). -/
theorem y_mul_x_pow_succ (k : ℕ) :
    y (p := p) (q := q) (ℏ := ℏ) * x ^ (k + 1) =
      q ^ (k + 1) • (x ^ (k + 1) * y) + (ℏ * pqInt q q (k + 1)) • (x ^ k * z) := by
  induction k with
  | zero =>
    simp [y_mul_x]
  | succ k ih =>
    have hxpow : x (p := p) (q := q) (ℏ := ℏ) ^ (k + 1 + 1) = x ^ (k + 1) * x :=
      pow_succ _ (k + 1)
    rw [hxpow, ← mul_assoc (y (p := p) (q := q) (ℏ := ℏ)), ih, add_mul, smul_mul_assoc,
      mul_assoc (x ^ (k + 1)), y_mul_x, mul_add, mul_smul_comm,
      ← mul_assoc (x ^ (k + 1)) x y, ← hxpow, smul_add, smul_smul, ← pow_succ,
      mul_smul_comm, smul_mul_assoc, mul_assoc (x ^ k), z_mul_x, mul_smul_comm,
      ← mul_assoc (x ^ k) x z, ← pow_succ, smul_smul, smul_smul, add_assoc, ← add_smul]
    congr 2
    rw [pqInt_succ (p := q) (q := q) (k + 1)]
    ring

/-- Inductive identity (eq. `\ref{29d}`):
$\hat{y}^{k+1}\hat{x} = q^{k+1}\hat{x}\hat{y}^{k+1} + \hbar [k+1]_{p,q} \hat{z}\hat{y}^k$
for every $k \in \mathbb{N}$ and $p \neq 0$. -/
theorem y_pow_succ_mul_x (hp : p ≠ 0) (k : ℕ) :
    y (p := p) (q := q) (ℏ := ℏ) ^ (k + 1) * x =
      q ^ (k + 1) • (x * y ^ (k + 1)) + (ℏ * pqInt p q (k + 1)) • (z * y ^ k) := by
  induction k with
  | zero =>
    simp [y_mul_x]
  | succ k ih =>
    have hypow : y (p := p) (q := q) (ℏ := ℏ) ^ (k + 1 + 1) = y * y ^ (k + 1) :=
      pow_succ' _ (k + 1)
    rw [hypow, mul_assoc y (y ^ (k + 1)), ih, mul_add, mul_smul_comm,
      ← mul_assoc y x (y ^ (k + 1)), y_mul_x, add_mul, smul_mul_assoc,
      mul_assoc x y (y ^ (k + 1)), ← hypow, smul_add, smul_smul, ← pow_succ,
      mul_smul_comm, ← mul_assoc y z (y ^ k), y_mul_z hp, smul_mul_assoc,
      smul_mul_assoc, mul_assoc z y (y ^ k), ← pow_succ', smul_smul, smul_smul,
      add_assoc, ← add_smul]
    congr 2
    rw [pqInt_succ (p := p) (q := q) (k + 1)]
    ring

/-- Universal property of `GaddisPQAlgebra p q ℏ`. -/
noncomputable def lift {A : Type*} [Ring A] [Algebra ℂ A] (X Y Z : A)
    (hzx : Z * X = q⁻¹ • (X * Z))
    (hzy : Z * Y = p • (Y * Z))
    (hyx : Y * X - q • (X * Y) = ℏ • Z) :
    GaddisPQAlgebra p q ℏ →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ (fun g => match g with
        | .x => X | .y => Y | .z => Z), by
      intro a b hab
      cases hab <;> simp [hzx, hzy, hyx]⟩

@[simp]
theorem lift_x {A : Type*} [Ring A] [Algebra ℂ A] (X Y Z : A)
    (hzx : Z * X = q⁻¹ • (X * Z)) (hzy : Z * Y = p • (Y * Z))
    (hyx : Y * X - q • (X * Y) = ℏ • Z) :
    lift X Y Z hzx hzy hyx x = X := by
  simp [lift, x]

@[simp]
theorem lift_y {A : Type*} [Ring A] [Algebra ℂ A] (X Y Z : A)
    (hzx : Z * X = q⁻¹ • (X * Z)) (hzy : Z * Y = p • (Y * Z))
    (hyx : Y * X - q • (X * Y) = ℏ • Z) :
    lift X Y Z hzx hzy hyx y = Y := by
  simp [lift, y]

@[simp]
theorem lift_z {A : Type*} [Ring A] [Algebra ℂ A] (X Y Z : A)
    (hzx : Z * X = q⁻¹ • (X * Z)) (hzy : Z * Y = p • (Y * Z))
    (hyx : Y * X - q • (X * Y) = ℏ • Z) :
    lift X Y Z hzx hzy hyx z = Z := by
  simp [lift, z]

/-- Two `ℂ`-algebra homomorphisms out of `GaddisPQAlgebra p q ℏ` coincide if they agree on
`x`, `y`, and `z`. -/
@[ext]
theorem algHom_ext {A : Type*} [Ring A] [Algebra ℂ A]
    {f g : GaddisPQAlgebra p q ℏ →ₐ[ℂ] A}
    (hx : f x = g x) (hy : f y = g y) (hz : f z = g z) :
    f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext gen
  cases gen
  · exact hx
  · exact hy
  · exact hz

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Specialization of `GaddisPQAlgebra 1 1 (-1)` to the universal enveloping algebra of the
classical Heisenberg Lie algebra `TauCeti.heisenberg ℂ` (Definition 1.16). -/
noncomputable def toUniversalEnvelopingHeisenberg :
    GaddisPQAlgebra 1 1 (-1) →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ (TauCeti.heisenberg ℂ) :=
  lift
    (UniversalEnvelopingAlgebra.ι ℂ (TauCeti.heisenbergX ℂ))
    (UniversalEnvelopingAlgebra.ι ℂ (TauCeti.heisenbergY ℂ))
    (UniversalEnvelopingAlgebra.ι ℂ (TauCeti.heisenbergZ ℂ))
    (by
      have hrel :=
        (UniversalEnvelopingAlgebra.ι ℂ (L := TauCeti.heisenberg ℂ)).map_lie
          (x := TauCeti.heisenbergZ ℂ) (y := TauCeti.heisenbergX ℂ)
      rw [TauCeti.heisenbergZ_lie, map_zero, LieRing.of_associative_ring_bracket,
        eq_comm, sub_eq_zero] at hrel
      simpa using hrel)
    (by
      have hrel :=
        (UniversalEnvelopingAlgebra.ι ℂ (L := TauCeti.heisenberg ℂ)).map_lie
          (x := TauCeti.heisenbergZ ℂ) (y := TauCeti.heisenbergY ℂ)
      rw [TauCeti.heisenbergZ_lie, map_zero, LieRing.of_associative_ring_bracket,
        eq_comm, sub_eq_zero] at hrel
      simpa using hrel)
    (by
      have hrel :=
        (UniversalEnvelopingAlgebra.ι ℂ (L := TauCeti.heisenberg ℂ)).map_lie
          (x := TauCeti.heisenbergX ℂ) (y := TauCeti.heisenbergY ℂ)
      rw [TauCeti.lie_heisenbergX_heisenbergY, LieRing.of_associative_ring_bracket] at hrel
      rw [one_smul, neg_one_smul, ← neg_sub, hrel])

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- Inverse specialization morphism from `UniversalEnvelopingAlgebra ℂ (TauCeti.heisenberg ℂ)`
to `GaddisPQAlgebra 1 1 (-1)` (Definition 1.16). -/
noncomputable def ofUniversalEnvelopingHeisenberg :
    UniversalEnvelopingAlgebra ℂ (TauCeti.heisenberg ℂ) →ₐ[ℂ] GaddisPQAlgebra 1 1 (-1) :=
  let L : TauCeti.heisenberg ℂ →ₗ[ℂ] GaddisPQAlgebra 1 1 (-1) :=
    ((LinearMap.proj (R := ℂ) (0 : Fin 3)).smulRight (x (p := 1) (q := 1) (ℏ := -1)) +
     (LinearMap.proj (R := ℂ) (1 : Fin 3)).smulRight (y (p := 1) (q := 1) (ℏ := -1)) +
     (LinearMap.proj (R := ℂ) (2 : Fin 3)).smulRight (z (p := 1) (q := 1) (ℏ := -1))) ∘ₗ
      (TauCeti.heisenbergEquivFun ℂ).toLinearMap
  have hL : ∀ u : TauCeti.heisenberg ℂ,
      L u = (u : Matrix (Fin 3) (Fin 3) ℂ) 0 1 • x (p := 1) (q := 1) (ℏ := -1) +
        (u : Matrix (Fin 3) (Fin 3) ℂ) 1 2 • y +
        (u : Matrix (Fin 3) (Fin 3) ℂ) 0 2 • z := fun u => by
    simp [L, TauCeti.heisenbergEquivFun_apply]
  UniversalEnvelopingAlgebra.lift ℂ
    { toLinearMap := L
      map_lie' := fun {a b} => by
        have hzx : z (p := 1) (q := 1) (ℏ := -1) * x = x * z := by
          simpa using z_mul_x (p := 1) (q := 1) (ℏ := -1)
        have hzy : z (p := 1) (q := 1) (ℏ := -1) * y = y * z := by
          simpa using z_mul_y (p := 1) (q := 1) (ℏ := -1)
        have hyx : y (p := 1) (q := 1) (ℏ := -1) * x = x * y - z := by
          have h := y_mul_x (p := 1) (q := 1) (ℏ := -1)
          simpa [sub_eq_add_neg] using h
        have hLZ : L (TauCeti.heisenbergZ ℂ) = z := by
          rw [hL]
          simp [TauCeti.coe_heisenbergZ]
        change L ⁅a, b⁆ = L a * L b - L b * L a
        rw [TauCeti.lie_eq_smul_heisenbergZ, map_smul, hLZ, hL a, hL b]
        set a₀ := (a : Matrix (Fin 3) (Fin 3) ℂ) 0 1
        set a₁ := (a : Matrix (Fin 3) (Fin 3) ℂ) 1 2
        set a₂ := (a : Matrix (Fin 3) (Fin 3) ℂ) 0 2
        set b₀ := (b : Matrix (Fin 3) (Fin 3) ℂ) 0 1
        set b₁ := (b : Matrix (Fin 3) (Fin 3) ℂ) 1 2
        set b₂ := (b : Matrix (Fin 3) (Fin 3) ℂ) 0 2
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, hzx, hzy,
          hyx, smul_sub, sub_smul]
        rw [mul_comm b₀ a₀, mul_comm b₁ a₁, mul_comm b₂ a₂, mul_comm b₂ a₀, mul_comm b₀ a₂,
          mul_comm b₂ a₁, mul_comm b₁ a₂, mul_comm b₁ a₀, mul_comm b₀ a₁]
        abel }

private theorem ofUniversalEnvelopingHeisenberg_ι (A : TauCeti.heisenberg ℂ) :
    ofUniversalEnvelopingHeisenberg (UniversalEnvelopingAlgebra.ι ℂ A) =
      (A : Matrix (Fin 3) (Fin 3) ℂ) 0 1 • x (p := 1) (q := 1) (ℏ := -1) +
        (A : Matrix (Fin 3) (Fin 3) ℂ) 1 2 • y +
        (A : Matrix (Fin 3) (Fin 3) ℂ) 0 2 • z := by
  rw [ofUniversalEnvelopingHeisenberg, UniversalEnvelopingAlgebra.lift_ι_apply]
  change (((LinearMap.proj (R := ℂ) (0 : Fin 3)).smulRight (x (p := 1) (q := 1) (ℏ := -1)) +
    (LinearMap.proj (R := ℂ) (1 : Fin 3)).smulRight (y (p := 1) (q := 1) (ℏ := -1)) +
    (LinearMap.proj (R := ℂ) (2 : Fin 3)).smulRight (z (p := 1) (q := 1) (ℏ := -1))) ∘ₗ
    (TauCeti.heisenbergEquivFun ℂ).toLinearMap) A = _
  simp [TauCeti.heisenbergEquivFun_apply]

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
/-- Canonical `ℂ`-algebra isomorphism
`GaddisPQAlgebra 1 1 (-1) ≃ₐ[ℂ] UniversalEnvelopingAlgebra ℂ (TauCeti.heisenberg ℂ)`
showing that `GaddisPQAlgebra` specializes to the universal enveloping algebra of the
3-dimensional Heisenberg Lie algebra (Definition 1.16). -/
noncomputable def equivUniversalEnvelopingHeisenberg :
    GaddisPQAlgebra 1 1 (-1) ≃ₐ[ℂ] UniversalEnvelopingAlgebra ℂ (TauCeti.heisenberg ℂ) := by
  have hx : toUniversalEnvelopingHeisenberg (x (p := 1) (q := 1) (ℏ := -1)) =
      UniversalEnvelopingAlgebra.ι ℂ (TauCeti.heisenbergX ℂ) := by
    rw [toUniversalEnvelopingHeisenberg, lift_x]
  have hy : toUniversalEnvelopingHeisenberg (y (p := 1) (q := 1) (ℏ := -1)) =
      UniversalEnvelopingAlgebra.ι ℂ (TauCeti.heisenbergY ℂ) := by
    rw [toUniversalEnvelopingHeisenberg, lift_y]
  have hz : toUniversalEnvelopingHeisenberg (z (p := 1) (q := 1) (ℏ := -1)) =
      UniversalEnvelopingAlgebra.ι ℂ (TauCeti.heisenbergZ ℂ) := by
    rw [toUniversalEnvelopingHeisenberg, lift_z]
  refine AlgEquiv.ofAlgHom toUniversalEnvelopingHeisenberg ofUniversalEnvelopingHeisenberg ?_ ?_
  · apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro A
    change toUniversalEnvelopingHeisenberg
        (ofUniversalEnvelopingHeisenberg (UniversalEnvelopingAlgebra.ι ℂ A)) =
      UniversalEnvelopingAlgebra.ι ℂ A
    rw [ofUniversalEnvelopingHeisenberg_ι, map_add, map_add, map_smul, map_smul, map_smul,
      hx, hy, hz, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add,
      ← TauCeti.eq_smul_heisenbergX_add_smul_heisenbergY_add_smul_heisenbergZ A]
  · apply algHom_ext
    · change ofUniversalEnvelopingHeisenberg (toUniversalEnvelopingHeisenberg x) = x
      rw [hx, ofUniversalEnvelopingHeisenberg_ι]
      simp [TauCeti.coe_heisenbergX]
    · change ofUniversalEnvelopingHeisenberg (toUniversalEnvelopingHeisenberg y) = y
      rw [hy, ofUniversalEnvelopingHeisenberg_ι]
      simp [TauCeti.coe_heisenbergY]
    · change ofUniversalEnvelopingHeisenberg (toUniversalEnvelopingHeisenberg z) = z
      rw [hz, ofUniversalEnvelopingHeisenberg_ι]
      simp [TauCeti.coe_heisenbergZ]

/-- Counterexample for Subsection 1.4, eq. `\ref{29c}` (line 451): in `GaddisPQAlgebra 2 3 1`
(defined by $\hat{z}\hat{x} = 3^{-1}\hat{x}\hat{z}$, $\hat{z}\hat{y} = 2\hat{y}\hat{z}$,
$\hat{y}\hat{x} - 3\hat{x}\hat{y} = \hat{z}$ with $p = 2, q = 3 \in \mathbb{R}^+$), the identity
$\hat{y}\hat{x}^2 = q^2\hat{x}^2\hat{y} + \hbar[2]_{p,q}\hat{x}\hat{z}$ fails because the actual
coefficient is $[2]_{q,q} = 10/3 \neq 7/2 = [2]_{p,q}$ and $\hat{x}\hat{z} \neq 0$ in a
2-dimensional representation on `ℂ × ℂ`. -/
theorem counterexample_eq29c :
    y (p := 2) (q := 3) (ℏ := 1) * x ^ 2 ≠
      (3 : ℂ) ^ 2 • (x ^ 2 * y) + (1 * pqInt 2 3 2) • (x * z) := by
  let X : Module.End ℂ (ℂ × ℂ) :=
    { toFun := fun v => (3 * v.1, v.2)
      map_add' := fun u v => by ext <;> simp; ring
      map_smul' := fun c v => by ext <;> simp; ring }
  let Y : Module.End ℂ (ℂ × ℂ) :=
    { toFun := fun v => (-(8 : ℂ)⁻¹ * v.2, 0)
      map_add' := fun u v => by ext <;> simp; ring
      map_smul' := fun c v => by ext <;> simp; ring }
  let Z : Module.End ℂ (ℂ × ℂ) :=
    { toFun := fun v => (v.2, 0)
      map_add' := fun u v => by ext <;> simp
      map_smul' := fun c v => by ext <;> simp }
  let φ : GaddisPQAlgebra 2 3 1 →ₐ[ℂ] Module.End ℂ (ℂ × ℂ) :=
    lift X Y Z
      (by ext <;> simp [X, Z])
      (by ext <;> simp [Y, Z])
      (by ext <;> simp [X, Y, Z]; ring)
  intro heq
  have happ := congrArg (fun a => (φ a (0, 1)).1) heq
  have hφx : φ x = X := lift_x X Y Z _ _ _
  have hφy : φ y = Y := lift_y X Y Z _ _ _
  have hφz : φ z = Z := lift_z X Y Z _ _ _
  simp only [map_mul, map_pow, map_add, map_smul, hφx, hφy, hφz] at happ
  have hpq : pqInt 2 3 2 = (2 : ℂ)⁻¹ + 3 := by
    rw [pqInt_def, Finset.sum_range_succ, Finset.sum_range_succ]
    simp
  rw [hpq] at happ
  simp only [sq, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply,
    Prod.fst_add, Prod.smul_fst, smul_eq_mul, X, Y, Z, LinearMap.coe_mk, AddHom.coe_mk] at happ
  norm_num at happ

end GaddisPQAlgebra

end GaddisPQAlgebra

section GeneralizedAndArefevaVolovich

/-- Generators of the $q$-generalized Heisenberg algebra $\mathcal{H}_q(f, g)$:
$\hat{x}, \hat{y}, \hat{h}$. -/
inductive GenHeisenbergGen : Type
  | x | y | h
  deriving DecidableEq

/-- Defining relations of the $q$-generalized Heisenberg algebra $\mathcal{H}_q(f, g)$
for polynomials `f, g : Polynomial ℂ` (Definition 1.20). -/
inductive QGenHeisenbergRel (q : ℂ) (f g : Polynomial ℂ) (ℏ : ℂ) :
    FreeAlgebra ℂ GenHeisenbergGen → FreeAlgebra ℂ GenHeisenbergGen → Prop
  | hx :
      QGenHeisenbergRel q f g ℏ
        (FreeAlgebra.ι ℂ .h * FreeAlgebra.ι ℂ .x)
        (FreeAlgebra.ι ℂ .x * Polynomial.aeval (FreeAlgebra.ι ℂ .h) f)
  | yh :
      QGenHeisenbergRel q f g ℏ
        (FreeAlgebra.ι ℂ .y * FreeAlgebra.ι ℂ .h)
        (Polynomial.aeval (FreeAlgebra.ι ℂ .h) f * FreeAlgebra.ι ℂ .y)
  | yx :
      QGenHeisenbergRel q f g ℏ
        (FreeAlgebra.ι ℂ .y * FreeAlgebra.ι ℂ .x -
          q • (FreeAlgebra.ι ℂ .x * FreeAlgebra.ι ℂ .y))
        (ℏ • Polynomial.aeval (FreeAlgebra.ι ℂ .h) g)

/-- The $q$-generalized Heisenberg algebra $\mathcal{H}_q(f, g)$ (Razavinia–Lopes 2020). -/
abbrev QGeneralizedHeisenbergAlgebra (q : ℂ) (f g : Polynomial ℂ) (ℏ : ℂ) : Type :=
  RingQuot (QGenHeisenbergRel q f g ℏ)

namespace QGeneralizedHeisenbergAlgebra

variable {q ℏ : ℂ} {f g : Polynomial ℂ}

/-- Generator $\hat{x}$ in `QGeneralizedHeisenbergAlgebra q f g ℏ`. -/
noncomputable def x : QGeneralizedHeisenbergAlgebra q f g ℏ :=
  RingQuot.mkAlgHom ℂ (QGenHeisenbergRel q f g ℏ) (FreeAlgebra.ι ℂ .x)

/-- Generator $\hat{y}$ in `QGeneralizedHeisenbergAlgebra q f g ℏ`. -/
noncomputable def y : QGeneralizedHeisenbergAlgebra q f g ℏ :=
  RingQuot.mkAlgHom ℂ (QGenHeisenbergRel q f g ℏ) (FreeAlgebra.ι ℂ .y)

/-- Generator $\hat{h}$ in `QGeneralizedHeisenbergAlgebra q f g ℏ`. -/
noncomputable def h : QGeneralizedHeisenbergAlgebra q f g ℏ :=
  RingQuot.mkAlgHom ℂ (QGenHeisenbergRel q f g ℏ) (FreeAlgebra.ι ℂ .h)

/-- Defining relation $\hat{h}\hat{x} = \hat{x} f(\hat{h})$ (eq. `\ref{31lr}`). -/
theorem h_mul_x :
    h (q := q) (f := f) (g := g) (ℏ := ℏ) * x = x * Polynomial.aeval h f := by
  simpa only [h, x, map_mul, Polynomial.aeval_algHom_apply] using
    RingQuot.mkAlgHom_rel ℂ (QGenHeisenbergRel.hx (q := q) (f := f) (g := g) (ℏ := ℏ))

/-- Defining relation $\hat{y}\hat{h} = f(\hat{h})\hat{y}$ (eq. `\ref{32lr}`). -/
theorem y_mul_h :
    y (q := q) (f := f) (g := g) (ℏ := ℏ) * h = Polynomial.aeval h f * y := by
  simpa only [y, h, map_mul, Polynomial.aeval_algHom_apply] using
    RingQuot.mkAlgHom_rel ℂ (QGenHeisenbergRel.yh (q := q) (f := f) (g := g) (ℏ := ℏ))

/-- Defining relation $\hat{y}\hat{x} - q\hat{x}\hat{y} = \hbar g(\hat{h})$ (eq. `\ref{33lr}`). -/
theorem y_mul_x_sub :
    y (q := q) (f := f) (g := g) (ℏ := ℏ) * x - q • (x * y) = ℏ • Polynomial.aeval h g := by
  simpa only [y, x, h, map_sub, map_smul, map_mul, Polynomial.aeval_algHom_apply] using
    RingQuot.mkAlgHom_rel ℂ (QGenHeisenbergRel.yx (q := q) (f := f) (g := g) (ℏ := ℏ))

/-- Universal property of `QGeneralizedHeisenbergAlgebra q f g ℏ`. -/
noncomputable def lift {A : Type*} [Ring A] [Algebra ℂ A] (X Y H : A)
    (hhx : H * X = X * Polynomial.aeval H f)
    (hyh : Y * H = Polynomial.aeval H f * Y)
    (hyx : Y * X - q • (X * Y) = ℏ • Polynomial.aeval H g) :
    QGeneralizedHeisenbergAlgebra q f g ℏ →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ (fun gen => match gen with
        | .x => X | .y => Y | .h => H), by
      intro a b hab
      cases hab <;>
        simp [map_sub, map_smul, map_mul, ← Polynomial.aeval_algHom_apply, hhx, hyh, hyx]⟩

@[simp]
theorem lift_x {A : Type*} [Ring A] [Algebra ℂ A] (X Y H : A)
    (hhx : H * X = X * Polynomial.aeval H f) (hyh : Y * H = Polynomial.aeval H f * Y)
    (hyx : Y * X - q • (X * Y) = ℏ • Polynomial.aeval H g) :
    lift X Y H hhx hyh hyx x = X := by
  simp [lift, x]

@[simp]
theorem lift_y {A : Type*} [Ring A] [Algebra ℂ A] (X Y H : A)
    (hhx : H * X = X * Polynomial.aeval H f) (hyh : Y * H = Polynomial.aeval H f * Y)
    (hyx : Y * X - q • (X * Y) = ℏ • Polynomial.aeval H g) :
    lift X Y H hhx hyh hyx y = Y := by
  simp [lift, y]

@[simp]
theorem lift_h {A : Type*} [Ring A] [Algebra ℂ A] (X Y H : A)
    (hhx : H * X = X * Polynomial.aeval H f) (hyh : Y * H = Polynomial.aeval H f * Y)
    (hyx : Y * X - q • (X * Y) = ℏ • Polynomial.aeval H g) :
    lift X Y H hhx hyh hyx h = H := by
  simp [lift, h]

/-- Extensionality for `ℂ`-algebra homomorphisms out of `QGeneralizedHeisenbergAlgebra`. -/
@[ext]
theorem algHom_ext {A : Type*} [Ring A] [Algebra ℂ A]
    {φ ψ : QGeneralizedHeisenbergAlgebra q f g ℏ →ₐ[ℂ] A}
    (hx : φ x = ψ x) (hy : φ y = ψ y) (hh : φ h = ψ h) :
    φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext gen
  cases gen
  · exact hx
  · exact hy
  · exact hh

/-- Nontriviality ($1 \neq 0$) of `QGeneralizedHeisenbergAlgebra q f g ℏ` for every
$q, \hbar \in \mathbb{C}$ and polynomials $f, g \in \mathbb{C}[X]$, constructed via a Fock-space
shift representation on `ℕ → ℂ`. -/
theorem nontrivial (q ℏ : ℂ) (f g : Polynomial ℂ) :
    Nontrivial (QGeneralizedHeisenbergAlgebra q f g ℏ) := by
  let lam : ℕ → ℂ := Nat.rec 0 (fun _ a => f.eval a)
  let c : ℕ → ℂ := Nat.rec (ℏ * g.eval (lam 0)) (fun n a => q * a + ℏ * g.eval (lam (n + 1)))
  let H : Module.End ℂ (ℕ → ℂ) :=
    { toFun := fun v n => lam n * v n
      map_add' := fun u v => by ext n; simp [mul_add]
      map_smul' := fun a v => by ext n; simp; ring }
  let X : Module.End ℂ (ℕ → ℂ) :=
    { toFun := fun v n => match n with | 0 => 0 | k + 1 => v k
      map_add' := fun u v => by ext n; cases n <;> simp
      map_smul' := fun a v => by ext n; cases n <;> simp }
  let Y : Module.End ℂ (ℕ → ℂ) :=
    { toFun := fun v n => c n * v (n + 1)
      map_add' := fun u v => by ext n; simp [mul_add]
      map_smul' := fun a v => by ext n; simp; ring }
  have haeval : ∀ (p : Polynomial ℂ) (v : ℕ → ℂ) (n : ℕ),
      Polynomial.aeval H p v n = p.eval (lam n) * v n := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      intro v n
      simp [map_add, hp₁, hp₂, add_mul]
    | monomial k a =>
      intro v n
      have hpow : ∀ (m : ℕ) (w : ℕ → ℂ), (H ^ m) w n = lam n ^ m * w n := by
        intro m
        induction m with
        | zero => intro w; simp
        | succ m ihm =>
          intro w
          rw [pow_succ', mul_apply_eq_comp]
          change lam n * (H ^ m) w n = _
          rw [ihm w, pow_succ']
          ring
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
      simp only [Algebra.smul_def, mul_apply_eq_comp, Module.algebraMap_end_apply,
        Pi.smul_apply, hpow, Algebra.algebraMap_self, RingHom.id_apply]
      ring
  let φ : QGeneralizedHeisenbergAlgebra q f g ℏ →ₐ[ℂ] Module.End ℂ (ℕ → ℂ) :=
    lift X Y H
      (by
        ext v n
        cases n with
        | zero =>
          simp only [mul_apply_eq_comp]
          change lam 0 * 0 = 0
          simp
        | succ k =>
          simp only [mul_apply_eq_comp]
          change lam (k + 1) * v k = Polynomial.aeval H f v k
          rw [haeval])
      (by
        ext v n
        simp only [mul_apply_eq_comp, haeval]
        change c n * (lam (n + 1) * v (n + 1)) = f.eval (lam n) * (c n * v (n + 1))
        change c n * (f.eval (lam n) * v (n + 1)) = f.eval (lam n) * (c n * v (n + 1))
        ring)
      (by
        ext v n
        cases n with
        | zero =>
          simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, haeval]
          change c 0 * v 0 - q * 0 = ℏ * (g.eval (lam 0) * v 0)
          change (ℏ * g.eval (lam 0)) * v 0 - q * 0 = ℏ * (g.eval (lam 0) * v 0)
          ring
        | succ k =>
          simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
            Pi.sub_apply, Pi.smul_apply, smul_eq_mul, haeval]
          change c (k + 1) * v (k + 1) - q * (c k * v (k + 1)) =
            ℏ * (g.eval (lam (k + 1)) * v (k + 1))
          change (q * c k + ℏ * g.eval (lam (k + 1))) * v (k + 1) - q * (c k * v (k + 1)) =
            ℏ * (g.eval (lam (k + 1)) * v (k + 1))
          ring)
  exact RingHom.domain_nontrivial φ.toRingHom

end QGeneralizedHeisenbergAlgebra

/-- The generalized Heisenberg algebra $\mathcal{H}(f) = \mathcal{H}_1(f, f - X)$
(Ouyang–Liu–Xiang 2015, eq. `\ref{30}`). -/
abbrev GeneralizedHeisenbergAlgebra (f : Polynomial ℂ) (ℏ : ℂ) : Type :=
  QGeneralizedHeisenbergAlgebra 1 f (f - Polynomial.X) ℏ

/-- Example 1.21: the non-deformed generalized Heisenberg algebra $\mathcal{H}(f)$ satisfies
$\hat{y}\hat{x} - \hat{x}\hat{y} = \hbar f(\hat{h}) - \hbar \hat{h}$. -/
theorem generalizedHeisenberg_y_mul_x_sub (f : Polynomial ℂ) (ℏ : ℂ) :
    QGeneralizedHeisenbergAlgebra.y (q := 1) (f := f) (g := f - Polynomial.X) (ℏ := ℏ) *
        QGeneralizedHeisenbergAlgebra.x -
      QGeneralizedHeisenbergAlgebra.x * QGeneralizedHeisenbergAlgebra.y =
      ℏ • Polynomial.aeval QGeneralizedHeisenbergAlgebra.h f -
        ℏ • QGeneralizedHeisenbergAlgebra.h := by
  have hrel := QGeneralizedHeisenbergAlgebra.y_mul_x_sub (q := 1) (f := f)
    (g := f - Polynomial.X) (ℏ := ℏ)
  simpa [map_sub, Polynomial.aeval_X, smul_sub] using hrel

private noncomputable def consOp {ι : Type*} (i : ι) : Module.End ℂ (List ι →₀ ℂ) :=
  Finsupp.lsum ℂ fun w : List ι =>
    LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (Finsupp.single (i :: w) (1 : ℂ))

private theorem consOp_single {ι : Type*} (i : ι) (w : List ι) :
    consOp i (Finsupp.single w 1) = Finsupp.single (i :: w) 1 := by
  simp [consOp]

private noncomputable def skewDerivWord {ι : Type*} (q : ℂ) (c : ι → ι → ℂ) (j : ι) :
    List ι → (List ι →₀ ℂ)
  | [] => 0
  | k :: ws => q • consOp k (skewDerivWord q c j ws) + c j k • Finsupp.single ws 1

private noncomputable def skewDerivOp {ι : Type*} (q : ℂ) (c : ι → ι → ℂ) (j : ι) :
    Module.End ℂ (List ι →₀ ℂ) :=
  Finsupp.lsum ℂ fun w : List ι =>
    LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (skewDerivWord q c j w)

private theorem skewDerivOp_comm {ι : Type*} (q : ℂ) (c : ι → ι → ℂ) (j k : ι) :
    skewDerivOp q c j * consOp k - q • (consOp k * skewDerivOp q c j) =
      algebraMap ℂ _ (c j k) := by
  apply Finsupp.lhom_ext'
  intro w
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, consOp_single]
  simp only [skewDerivOp, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    one_smul, skewDerivWord]
  abel

/-- Defining relation $\hat{p}_k \hat{x}_j = q \hat{x}_j \hat{p}_k$ of the quantum phase space
$\mathbb{R}^2_q$ indexed by `ι` (Definition 1.22, referencing `\ref{quantum-plane}`). -/
inductive QuantumPhaseSpaceRel (ι : Type*) (q : ℂ) :
    FreeAlgebra ℂ (ι ⊕ ι) → FreeAlgebra ℂ (ι ⊕ ι) → Prop
  | px (j k : ι) :
      QuantumPhaseSpaceRel ι q
        (FreeAlgebra.ι ℂ (Sum.inr k) * FreeAlgebra.ι ℂ (Sum.inl j))
        (q • (FreeAlgebra.ι ℂ (Sum.inl j) * FreeAlgebra.ι ℂ (Sum.inr k)))

/-- Multi-mode quantum phase space $\mathbb{R}^2_q$ generated by $\hat{x}_j, \hat{p}_k$ subject to
$\hat{p}_k \hat{x}_j = q \hat{x}_j \hat{p}_k$ (Definition 1.22). -/
abbrev QuantumPhaseSpace (ι : Type*) (q : ℂ) : Type _ :=
  RingQuot (QuantumPhaseSpaceRel ι q)

namespace QuantumPhaseSpace

variable {ι : Type*} {q : ℂ}

/-- Coordinate generator $\hat{x}_j$ in `QuantumPhaseSpace ι q`. -/
noncomputable def x (j : ι) : QuantumPhaseSpace ι q :=
  RingQuot.mkAlgHom ℂ (QuantumPhaseSpaceRel ι q) (FreeAlgebra.ι ℂ (Sum.inl j))

/-- Momentum generator $\hat{p}_k$ in `QuantumPhaseSpace ι q`. -/
noncomputable def p (k : ι) : QuantumPhaseSpace ι q :=
  RingQuot.mkAlgHom ℂ (QuantumPhaseSpaceRel ι q) (FreeAlgebra.ι ℂ (Sum.inr k))

/-- Quantum phase space relation $\hat{p}_k \hat{x}_j = q \hat{x}_j \hat{p}_k$. -/
theorem p_mul_x (j k : ι) :
    p (ι := ι) (q := q) k * x j = q • (x j * p k) := by
  simpa only [p, x, map_mul, map_smul] using
    RingQuot.mkAlgHom_rel ℂ (QuantumPhaseSpaceRel.px (ι := ι) (q := q) j k)

/-- Universal property of `QuantumPhaseSpace ι q`. -/
noncomputable def lift {A : Type*} [Ring A] [Algebra ℂ A] (X P : ι → A)
    (hpx : ∀ j k, P k * X j = q • (X j * P k)) :
    QuantumPhaseSpace ι q →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ (Sum.elim X P), by
      intro a b hab
      cases hab with
      | px j k => simp [hpx j k]⟩

@[simp]
theorem lift_x {A : Type*} [Ring A] [Algebra ℂ A] (X P : ι → A)
    (hpx : ∀ j k, P k * X j = q • (X j * P k)) (j : ι) :
    lift X P hpx (x j) = X j := by
  simp [lift, x]

@[simp]
theorem lift_p {A : Type*} [Ring A] [Algebra ℂ A] (X P : ι → A)
    (hpx : ∀ j k, P k * X j = q • (X j * P k)) (k : ι) :
    lift X P hpx (p k) = P k := by
  simp [lift, p]

/-- Extensionality for `ℂ`-algebra homomorphisms out of `QuantumPhaseSpace ι q`. -/
@[ext]
theorem algHom_ext {A : Type*} [Ring A] [Algebra ℂ A]
    {φ ψ : QuantumPhaseSpace ι q →ₐ[ℂ] A}
    (hx : ∀ j, φ (x j) = ψ (x j)) (hp : ∀ k, φ (p k) = ψ (p k)) :
    φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext (j | k)
  · exact hx j
  · exact hp k

/-- In one degree of freedom (`ι = Unit`), `QuantumPhaseSpace Unit q` is canonically isomorphic as
a `ℂ`-algebra to `TauCeti.QuantumPlane q` (matching Definition 1.22's identification of
$\mathbb{R}^2_q$ with the quantum plane). -/
noncomputable def equivQuantumPlane (q : ℂ) :
    QuantumPhaseSpace Unit q ≃ₐ[ℂ] TauCeti.QuantumPlane q :=
  AlgEquiv.ofAlgHom
    (lift (fun _ => TauCeti.QuantumPlane.y q) (fun _ => TauCeti.QuantumPlane.x q)
      (fun _ _ => TauCeti.QuantumPlane.x_mul_y q))
    (TauCeti.QuantumPlane.lift (p ()) (x ()) (p_mul_x () ()))
    (by
      apply TauCeti.QuantumPlane.algHom_ext <;> simp)
    (by
      apply algHom_ext <;> intro ⟨⟩ <;> simp)

end QuantumPhaseSpace

/-- Defining relations of the Aref'eva–Volovich $q$-$\hbar$ Heisenberg algebra
$\hat{p}_k \hat{x}_j - q \hat{x}_j \hat{p}_k = -i\hbar q^{1/2}$ indexed by `ι`
(Definition 1.23). -/
inductive ArefevaVolovichRel (ι : Type*) (q qHalf ℏ : ℂ) :
    FreeAlgebra ℂ (ι ⊕ ι) → FreeAlgebra ℂ (ι ⊕ ι) → Prop
  | px (j k : ι) :
      ArefevaVolovichRel ι q qHalf ℏ
        (FreeAlgebra.ι ℂ (Sum.inr k) * FreeAlgebra.ι ℂ (Sum.inl j) -
          q • (FreeAlgebra.ι ℂ (Sum.inl j) * FreeAlgebra.ι ℂ (Sum.inr k)))
        (algebraMap ℂ _ (-I * ℏ * qHalf))

/-- The Aref'eva–Volovich $q$-$\hbar$ Heisenberg algebra indexed by `ι` (Definition 1.23). -/
abbrev ArefevaVolovichAlgebra (ι : Type*) (q qHalf ℏ : ℂ) : Type _ :=
  RingQuot (ArefevaVolovichRel ι q qHalf ℏ)

namespace ArefevaVolovichAlgebra

variable {ι : Type*} {q qHalf ℏ : ℂ}

/-- Position generator $\hat{x}_j$ in `ArefevaVolovichAlgebra ι q qHalf ℏ`. -/
noncomputable def x (j : ι) : ArefevaVolovichAlgebra ι q qHalf ℏ :=
  RingQuot.mkAlgHom ℂ (ArefevaVolovichRel ι q qHalf ℏ) (FreeAlgebra.ι ℂ (Sum.inl j))

/-- Momentum generator $\hat{p}_k$ in `ArefevaVolovichAlgebra ι q qHalf ℏ`. -/
noncomputable def p (k : ι) : ArefevaVolovichAlgebra ι q qHalf ℏ :=
  RingQuot.mkAlgHom ℂ (ArefevaVolovichRel ι q qHalf ℏ) (FreeAlgebra.ι ℂ (Sum.inr k))

/-- Defining relation $\hat{p}_k \hat{x}_j - q \hat{x}_j \hat{p}_k = -i\hbar q^{1/2}$. -/
theorem p_mul_x_sub (j k : ι) :
    p (ι := ι) (q := q) (qHalf := qHalf) (ℏ := ℏ) k * x j - q • (x j * p k) =
      algebraMap ℂ _ (-I * ℏ * qHalf) := by
  have h := RingQuot.mkAlgHom_rel ℂ
    (ArefevaVolovichRel.px (ι := ι) (q := q) (qHalf := qHalf) (ℏ := ℏ) j k)
  simpa only [p, x, map_sub, map_smul, map_mul, AlgHom.commutes] using h

/-- Universal property of `ArefevaVolovichAlgebra ι q qHalf ℏ`. -/
noncomputable def lift {A : Type*} [Ring A] [Algebra ℂ A] (X P : ι → A)
    (hpx : ∀ j k, P k * X j - q • (X j * P k) = algebraMap ℂ A (-I * ℏ * qHalf)) :
    ArefevaVolovichAlgebra ι q qHalf ℏ →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ (Sum.elim X P), by
      intro a b hab
      cases hab with
      | px j k => simp [hpx j k]⟩

@[simp]
theorem lift_x {A : Type*} [Ring A] [Algebra ℂ A] (X P : ι → A)
    (hpx : ∀ j k, P k * X j - q • (X j * P k) = algebraMap ℂ A (-I * ℏ * qHalf)) (j : ι) :
    lift X P hpx (x j) = X j := by
  simp [lift, x]

@[simp]
theorem lift_p {A : Type*} [Ring A] [Algebra ℂ A] (X P : ι → A)
    (hpx : ∀ j k, P k * X j - q • (X j * P k) = algebraMap ℂ A (-I * ℏ * qHalf)) (k : ι) :
    lift X P hpx (p k) = P k := by
  simp [lift, p]

/-- Extensionality for `ℂ`-algebra homomorphisms out of `ArefevaVolovichAlgebra`. -/
@[ext]
theorem algHom_ext {A : Type*} [Ring A] [Algebra ℂ A]
    {φ ψ : ArefevaVolovichAlgebra ι q qHalf ℏ →ₐ[ℂ] A}
    (hx : ∀ j, φ (x j) = ψ (x j)) (hp : ∀ k, φ (p k) = ψ (p k)) :
    φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext (j | k)
  · exact hx j
  · exact hp k

/-- Nontriviality ($1 \neq 0$) of `ArefevaVolovichAlgebra ι q qHalf ℏ` for every index type `ι`
and parameters $q, q^{1/2}, \hbar \in \mathbb{C}$. -/
theorem nontrivial (ι : Type*) (q qHalf ℏ : ℂ) :
    Nontrivial (ArefevaVolovichAlgebra ι q qHalf ℏ) := by
  let φ : ArefevaVolovichAlgebra ι q qHalf ℏ →ₐ[ℂ] Module.End ℂ (List ι →₀ ℂ) :=
    lift consOp (skewDerivOp q (fun _ _ => -I * ℏ * qHalf))
      (fun j k => skewDerivOp_comm q (fun _ _ => -I * ℏ * qHalf) k j)
  exact RingHom.domain_nontrivial φ.toRingHom

end ArefevaVolovichAlgebra

/-- Defining relations of the Aref'eva–Volovich $q$-$\hbar$ Heisenberg quantization
$\hat{x}_j \hat{p}_k - q \hat{p}_k \hat{x}_j = i\hbar D_{jk}(q)$ indexed by `ι`
(Definition 1.24). -/
inductive ArefevaVolovichQuantRel (ι : Type*) (q ℏ : ℂ) (D : ι → ι → ℂ) :
    FreeAlgebra ℂ (ι ⊕ ι) → FreeAlgebra ℂ (ι ⊕ ι) → Prop
  | xp (j k : ι) :
      ArefevaVolovichQuantRel ι q ℏ D
        (FreeAlgebra.ι ℂ (Sum.inl j) * FreeAlgebra.ι ℂ (Sum.inr k) -
          q • (FreeAlgebra.ι ℂ (Sum.inr k) * FreeAlgebra.ι ℂ (Sum.inl j)))
        (algebraMap ℂ _ (I * ℏ * D j k))

/-- The Aref'eva–Volovich $q$-$\hbar$ Heisenberg quantization algebra indexed by `ι`
(Definition 1.24). -/
abbrev ArefevaVolovichQuantAlgebra (ι : Type*) (q ℏ : ℂ) (D : ι → ι → ℂ) : Type _ :=
  RingQuot (ArefevaVolovichQuantRel ι q ℏ D)

namespace ArefevaVolovichQuantAlgebra

variable {ι : Type*} {q ℏ : ℂ} {D : ι → ι → ℂ}

/-- Position generator $\hat{x}_j$ in `ArefevaVolovichQuantAlgebra ι q ℏ D`. -/
noncomputable def x (j : ι) : ArefevaVolovichQuantAlgebra ι q ℏ D :=
  RingQuot.mkAlgHom ℂ (ArefevaVolovichQuantRel ι q ℏ D) (FreeAlgebra.ι ℂ (Sum.inl j))

/-- Momentum generator $\hat{p}_k$ in `ArefevaVolovichQuantAlgebra ι q ℏ D`. -/
noncomputable def p (k : ι) : ArefevaVolovichQuantAlgebra ι q ℏ D :=
  RingQuot.mkAlgHom ℂ (ArefevaVolovichQuantRel ι q ℏ D) (FreeAlgebra.ι ℂ (Sum.inr k))

/-- Defining relation $\hat{x}_j \hat{p}_k - q \hat{p}_k \hat{x}_j = i\hbar D_{jk}(q)$. -/
theorem x_mul_p_sub (j k : ι) :
    x (ι := ι) (q := q) (ℏ := ℏ) (D := D) j * p k - q • (p k * x j) =
      algebraMap ℂ _ (I * ℏ * D j k) := by
  have h := RingQuot.mkAlgHom_rel ℂ
    (ArefevaVolovichQuantRel.xp (ι := ι) (q := q) (ℏ := ℏ) (D := D) j k)
  simpa only [x, p, map_sub, map_smul, map_mul, AlgHom.commutes] using h

/-- Universal property of `ArefevaVolovichQuantAlgebra ι q ℏ D`. -/
noncomputable def lift {A : Type*} [Ring A] [Algebra ℂ A] (X P : ι → A)
    (hxp : ∀ j k, X j * P k - q • (P k * X j) = algebraMap ℂ A (I * ℏ * D j k)) :
    ArefevaVolovichQuantAlgebra ι q ℏ D →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ (Sum.elim X P), by
      intro a b hab
      cases hab with
      | xp j k => simp [hxp j k]⟩

@[simp]
theorem lift_x {A : Type*} [Ring A] [Algebra ℂ A] (X P : ι → A)
    (hxp : ∀ j k, X j * P k - q • (P k * X j) = algebraMap ℂ A (I * ℏ * D j k)) (j : ι) :
    lift X P hxp (x j) = X j := by
  simp [lift, x]

@[simp]
theorem lift_p {A : Type*} [Ring A] [Algebra ℂ A] (X P : ι → A)
    (hxp : ∀ j k, X j * P k - q • (P k * X j) = algebraMap ℂ A (I * ℏ * D j k)) (k : ι) :
    lift X P hxp (p k) = P k := by
  simp [lift, p]

/-- Extensionality for `ℂ`-algebra homomorphisms out of `ArefevaVolovichQuantAlgebra`. -/
@[ext]
theorem algHom_ext {A : Type*} [Ring A] [Algebra ℂ A]
    {φ ψ : ArefevaVolovichQuantAlgebra ι q ℏ D →ₐ[ℂ] A}
    (hx : ∀ j, φ (x j) = ψ (x j)) (hp : ∀ k, φ (p k) = ψ (p k)) :
    φ = ψ := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext (j | k)
  · exact hx j
  · exact hp k

/-- Nontriviality ($1 \neq 0$) of `ArefevaVolovichQuantAlgebra ι q ℏ D` for every index type `ι`,
parameters $q, \hbar \in \mathbb{C}$, and deformation matrix $D$. -/
theorem nontrivial (ι : Type*) (q ℏ : ℂ) (D : ι → ι → ℂ) :
    Nontrivial (ArefevaVolovichQuantAlgebra ι q ℏ D) := by
  let φ : ArefevaVolovichQuantAlgebra ι q ℏ D →ₐ[ℂ] Module.End ℂ (List ι →₀ ℂ) :=
    lift (skewDerivOp q (fun j k => I * ℏ * D j k)) consOp
      (fun j k => skewDerivOp_comm q (fun j k => I * ℏ * D j k) j k)
  exact RingHom.domain_nontrivial φ.toRingHom

/-- Counterexample for Table 1 Row 14 (line 865): in `ArefevaVolovichQuantAlgebra (Fin 3) 2 1 1`
($q = 2 \in \mathbb{C} \setminus \{0, 1\}, \hbar = 1, D_{jk} = 1$), substituting $n = -1$ and
$\Psi = D_{jk}$ into eq. (39) yields
$\hat{x}_0\hat{p}_0 - 2^{-1}\hat{p}_0\hat{x}_0 = i \cdot 2^{-2}$,
which fails in `ArefevaVolovichQuantAlgebra (Fin 3) 2 1 (fun _ _ => 1)`. -/
theorem counterexample_table1_row14 :
    let D : Fin 3 → Fin 3 → ℂ := fun _ _ => 1
    x (ι := Fin 3) (q := 2) (ℏ := 1) (D := D) 0 * p 0 - (2 : ℂ)⁻¹ • (p 0 * x 0) ≠
      algebraMap ℂ _ (I * (2 : ℂ) ^ (-2 : ℤ) * (1 : ℂ)⁻¹ * D 0 0) := by
  intro D heq
  let φ : ArefevaVolovichQuantAlgebra (Fin 3) 2 1 D →ₐ[ℂ] Module.End ℂ (List (Fin 3) →₀ ℂ) :=
    lift (skewDerivOp 2 (fun j k => I * 1 * D j k)) consOp
      (fun j k => skewDerivOp_comm 2 (fun j k => I * 1 * D j k) j k)
  have hact := congrArg (fun a => (φ a (Finsupp.single [] 1)) []) heq
  have hφx : φ (x 0) = skewDerivOp 2 (fun j k => I * 1 * D j k) 0 := by simp [φ]
  have hφp : φ (p 0) = consOp 0 := by simp [φ]
  simp only [map_sub, map_mul, map_smul, AlgHom.commutes, hφx, hφp, LinearMap.sub_apply,
    LinearMap.smul_apply, mul_apply_eq_comp, Module.algebraMap_end_apply, consOp_single,
    skewDerivOp, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
    skewDerivWord, map_zero, smul_zero, zero_add, Finsupp.coe_sub, Finsupp.coe_smul,
    Finsupp.coe_zero, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    Finsupp.single_apply, ↓reduceIte, D] at hact
  have hzero : ((3 : ℂ) / 4) * I = 0 := by
    linear_combination hact
  have h34 : ((3 : ℂ) / 4) = 0 := (mul_eq_zero.mp hzero).resolve_right I_ne_zero
  norm_num at h34

end ArefevaVolovichQuantAlgebra

/-- Combined defining relations for Example 1.25 ($\mathcal{Q}_q(\hat{x}_j, \hat{p}_k)$),
imposing both Aref'eva–Volovich relations simultaneously. -/
inductive ArefevaVolovichCombinedRel (ι : Type*) (q qHalf ℏ : ℂ) (D : ι → ι → ℂ) :
    FreeAlgebra ℂ (ι ⊕ ι) → FreeAlgebra ℂ (ι ⊕ ι) → Prop
  | px (j k : ι) :
      ArefevaVolovichCombinedRel ι q qHalf ℏ D
        (FreeAlgebra.ι ℂ (Sum.inr k) * FreeAlgebra.ι ℂ (Sum.inl j) -
          q • (FreeAlgebra.ι ℂ (Sum.inl j) * FreeAlgebra.ι ℂ (Sum.inr k)))
        (algebraMap ℂ _ (-I * ℏ * qHalf))
  | xp (j k : ι) :
      ArefevaVolovichCombinedRel ι q qHalf ℏ D
        (FreeAlgebra.ι ℂ (Sum.inl j) * FreeAlgebra.ι ℂ (Sum.inr k) -
          q • (FreeAlgebra.ι ℂ (Sum.inr k) * FreeAlgebra.ι ℂ (Sum.inl j)))
        (algebraMap ℂ _ (I * ℏ * D j k))

/-- The combined Aref'eva–Volovich $q$-$\hbar$ generalized Heisenberg algebra
$\mathcal{Q}_q(\hat{x}_j, \hat{p}_k)$ indexed by `ι` (Example 1.25). -/
abbrev ArefevaVolovichCombinedAlgebra (ι : Type*) (q qHalf ℏ : ℂ) (D : ι → ι → ℂ) : Type _ :=
  RingQuot (ArefevaVolovichCombinedRel ι q qHalf ℏ D)

namespace ArefevaVolovichCombinedAlgebra

variable {ι : Type*} {q qHalf ℏ : ℂ} {D : ι → ι → ℂ}

/-- Position generator $\hat{x}_j$ in `ArefevaVolovichCombinedAlgebra`. -/
noncomputable def x (j : ι) : ArefevaVolovichCombinedAlgebra ι q qHalf ℏ D :=
  RingQuot.mkAlgHom ℂ (ArefevaVolovichCombinedRel ι q qHalf ℏ D) (FreeAlgebra.ι ℂ (Sum.inl j))

/-- Momentum generator $\hat{p}_k$ in `ArefevaVolovichCombinedAlgebra`. -/
noncomputable def p (k : ι) : ArefevaVolovichCombinedAlgebra ι q qHalf ℏ D :=
  RingQuot.mkAlgHom ℂ (ArefevaVolovichCombinedRel ι q qHalf ℏ D) (FreeAlgebra.ι ℂ (Sum.inr k))

/-- First defining relation $\hat{p}_k \hat{x}_j - q \hat{x}_j \hat{p}_k = -i\hbar q^{1/2}$. -/
theorem p_mul_x_sub (j k : ι) :
    p (ι := ι) (q := q) (qHalf := qHalf) (ℏ := ℏ) (D := D) k * x j - q • (x j * p k) =
      algebraMap ℂ _ (-I * ℏ * qHalf) := by
  have h := RingQuot.mkAlgHom_rel ℂ
    (ArefevaVolovichCombinedRel.px (ι := ι) (q := q) (qHalf := qHalf) (ℏ := ℏ) (D := D) j k)
  simpa only [p, x, map_sub, map_smul, map_mul, AlgHom.commutes] using h

/-- Second defining relation $\hat{x}_j \hat{p}_k - q \hat{p}_k \hat{x}_j = i\hbar D_{jk}(q)$. -/
theorem x_mul_p_sub (j k : ι) :
    x (ι := ι) (q := q) (qHalf := qHalf) (ℏ := ℏ) (D := D) j * p k - q • (p k * x j) =
      algebraMap ℂ _ (I * ℏ * D j k) := by
  have h := RingQuot.mkAlgHom_rel ℂ
    (ArefevaVolovichCombinedRel.xp (ι := ι) (q := q) (qHalf := qHalf) (ℏ := ℏ) (D := D) j k)
  simpa only [x, p, map_sub, map_smul, map_mul, AlgHom.commutes] using h

/-- Universal property of `ArefevaVolovichCombinedAlgebra ι q qHalf ℏ D`. -/
noncomputable def lift {A : Type*} [Ring A] [Algebra ℂ A] (X P : ι → A)
    (hpx : ∀ j k, P k * X j - q • (X j * P k) = algebraMap ℂ A (-I * ℏ * qHalf))
    (hxp : ∀ j k, X j * P k - q • (P k * X j) = algebraMap ℂ A (I * ℏ * D j k)) :
    ArefevaVolovichCombinedAlgebra ι q qHalf ℏ D →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ (Sum.elim X P), by
      intro a b hab
      cases hab with
      | px j k => simp [hpx j k]
      | xp j k => simp [hxp j k]⟩

/-- Nontriviality ($1 \neq 0$) of `ArefevaVolovichCombinedAlgebra ι q qHalf ℏ (fun _ _ => -qHalf)`
whenever $q \neq 1$. -/
theorem nontrivial_of_eq_neg_qHalf (ι : Type*) {q qHalf ℏ : ℂ} (hq1 : q ≠ 1) :
    Nontrivial (ArefevaVolovichCombinedAlgebra ι q qHalf ℏ (fun _ _ => -qHalf)) := by
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  let φ : ArefevaVolovichCombinedAlgebra ι q qHalf ℏ (fun _ _ => -qHalf) →ₐ[ℂ] ℂ :=
    lift (fun _ => 1) (fun _ => (-I * ℏ * qHalf) / (1 - q))
      (fun _ _ => by
        simp only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, mul_one, one_mul]
        calc
          -I * ℏ * qHalf / (1 - q) - q * (-I * ℏ * qHalf / (1 - q))
            = (1 - q) * (-I * ℏ * qHalf / (1 - q)) := by ring
          _ = -I * ℏ * qHalf := mul_div_cancel₀ _ h1q)
      (fun _ _ => by
        simp only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply, mul_one, one_mul]
        calc
          -I * ℏ * qHalf / (1 - q) - q * (-I * ℏ * qHalf / (1 - q))
            = (1 - q) * (-I * ℏ * qHalf / (1 - q)) := by ring
          _ = -I * ℏ * qHalf := mul_div_cancel₀ _ h1q
          _ = I * ℏ * -qHalf := by ring)
  exact RingHom.domain_nontrivial φ.toRingHom

end ArefevaVolovichCombinedAlgebra

end GeneralizedAndArefevaVolovich

end Papers.arxiv_2506_04248
