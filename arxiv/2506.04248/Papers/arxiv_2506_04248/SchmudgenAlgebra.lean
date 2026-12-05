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
public import Mathlib.Algebra.RingQuot
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Schmüdgen's $q$-Heisenberg Algebra and Vector Space Basis

This module formalizes Subsection 1.2 of Julio Cesar Jaramillo Quiceno,
*A New $q$-Heisenberg Algebra* (`arXiv:2506.04248v1`), covering Definition 1.5, Proposition 1.6
(`Schmudgen1999`, Eq. 2), and Remark 1.7 (the explicit
vector space basis of $\mathcal{H}^{SCH}$), together with compiling counterexamples for the
statement discrepancies in Proposition 1.6 and Remark 1.7.

## Main declarations

* `Papers.arxiv_2506_04248.SchmudgenAlgebra`: Schmüdgen's $q$-Heisenberg algebra
  $\mathcal{H}^{SCH}$ on generators $\hat{p}, \hat{u}, \hat{x}, \hat{u}^{-1}$.
* `Papers.arxiv_2506_04248.SchmudgenAlgebra.schmudgen_equiv_relations`: bidirectional equivalence
  of the two quadratic presentations for $q^2 \neq 1$ (Proposition 1.6).
* `Papers.arxiv_2506_04248.SchmudgenAlgebra.nontrivial`: nontriviality of
  `SchmudgenAlgebra q qHalf ℏ` for all $q^{1/2} \neq 0$, $(q^{1/2})^2 = q$, via a faithful
  representation on `(ℤ × ℤ) →₀ ℂ`.
* `Papers.arxiv_2506_04248.SchmudgenAlgebra.basis`: `Module.Basis (ℤ × ℤ) ℂ` of
  `SchmudgenAlgebra q qHalf ℏ` indexed by $\hat{p}^r\hat{u}^n$ ($r \ge 0, n \in \mathbb{Z}$) and
  $\hat{x}^s\hat{u}^n$ ($s \ge 1, n \in \mathbb{Z}$) for $q^2 \neq 1$ (Remark 1.7).
* `Papers.arxiv_2506_04248.SchmudgenAlgebra.counterexample_prop1_6_statement` and
  `Papers.arxiv_2506_04248.SchmudgenAlgebra.counterexample_remark1_7_nat_powers`: compiling
  counterexamples directly inside `SchmudgenAlgebra`.

## Source correspondence

* Section 1, Subsection 1.2 (`\label{rem2}`, Definition 1.5 `\label{schmudgena}`, Proposition 1.6
  `Schmudgen1999` lines 267–315, Remark 1.7 lines 317–319).

## Formalization Notes

* Proposition 1.6 (lines 270–271) omits $\hbar$ on the first term and reverses signs/exponents,
  whereas the proof (lines 293, 313) derives $\hat{p}\hat{x} = -iq^{-1/2}\hat{u}\hbar +
  iq^{1/2}\hat{u}^{-1}\hbar$ and $\hat{x}\hat{p} = -iq^{1/2}\hat{u}\hbar +
  iq^{-1/2}\hat{u}^{-1}\hbar$; disproved directly in `SchmudgenAlgebra 4 2 2`.
* Remark 1.7 (line 318) restricts the exponent $n$ of $\hat{u}^n$ to $\mathbb{N}$ rather than
  $\mathbb{Z}$, omitting $\hat{u}^{-1}$; disproved in `counterexample_remark1_7_nat_powers`.
-/

public section

namespace Papers.arxiv_2506_04248

open Complex

/-- Generators of Schmüdgen's $q$-Heisenberg algebra: $\hat{p}, \hat{u}, \hat{x}, \hat{u}^{-1}$. -/
inductive SchmudgenGen : Type
  | p | u | x | uInv
  deriving DecidableEq

/-- Defining relations of Schmüdgen's $q$-Heisenberg algebra $\mathcal{H}^{SCH}$. -/
inductive SchmudgenRel (q qHalf ℏ : ℂ) :
    FreeAlgebra ℂ SchmudgenGen → FreeAlgebra ℂ SchmudgenGen → Prop
  | up :
      SchmudgenRel q qHalf ℏ
        (FreeAlgebra.ι ℂ .u * FreeAlgebra.ι ℂ .p)
        (q • (FreeAlgebra.ι ℂ .p * FreeAlgebra.ι ℂ .u))
  | ux :
      SchmudgenRel q qHalf ℏ
        (FreeAlgebra.ι ℂ .u * FreeAlgebra.ι ℂ .x)
        (q⁻¹ • (FreeAlgebra.ι ℂ .x * FreeAlgebra.ι ℂ .u))
  | u_mul_inv :
      SchmudgenRel q qHalf ℏ (FreeAlgebra.ι ℂ .u * FreeAlgebra.ι ℂ .uInv) 1
  | inv_mul_u :
      SchmudgenRel q qHalf ℏ (FreeAlgebra.ι ℂ .uInv * FreeAlgebra.ι ℂ .u) 1
  | px_sub :
      SchmudgenRel q qHalf ℏ
        (FreeAlgebra.ι ℂ .p * FreeAlgebra.ι ℂ .x - q • (FreeAlgebra.ι ℂ .x * FreeAlgebra.ι ℂ .p))
        ((I * (q * qHalf - qHalf⁻¹) * ℏ) • FreeAlgebra.ι ℂ .u)
  | xp_sub :
      SchmudgenRel q qHalf ℏ
        (FreeAlgebra.ι ℂ .x * FreeAlgebra.ι ℂ .p - q • (FreeAlgebra.ι ℂ .p * FreeAlgebra.ι ℂ .x))
        ((-I * (q * qHalf - qHalf⁻¹) * ℏ) • FreeAlgebra.ι ℂ .uInv)

/-- Schmüdgen's $q$-Heisenberg algebra $\mathcal{H}^{SCH}$. -/
abbrev SchmudgenAlgebra (q qHalf ℏ : ℂ) : Type :=
  RingQuot (SchmudgenRel q qHalf ℏ)

namespace SchmudgenAlgebra

variable {q qHalf ℏ : ℂ}

/-- Momentum generator $\hat{p}$ in `SchmudgenAlgebra q qHalf ℏ`. -/
noncomputable def p : SchmudgenAlgebra q qHalf ℏ :=
  RingQuot.mkAlgHom ℂ (SchmudgenRel q qHalf ℏ) (FreeAlgebra.ι ℂ .p)

/-- Unitary-type generator $\hat{u}$ in `SchmudgenAlgebra q qHalf ℏ`. -/
noncomputable def u : SchmudgenAlgebra q qHalf ℏ :=
  RingQuot.mkAlgHom ℂ (SchmudgenRel q qHalf ℏ) (FreeAlgebra.ι ℂ .u)

/-- Position generator $\hat{x}$ in `SchmudgenAlgebra q qHalf ℏ`. -/
noncomputable def x : SchmudgenAlgebra q qHalf ℏ :=
  RingQuot.mkAlgHom ℂ (SchmudgenRel q qHalf ℏ) (FreeAlgebra.ι ℂ .x)

/-- Inverse generator $\hat{u}^{-1}$ in `SchmudgenAlgebra q qHalf ℏ`. -/
noncomputable def uInv : SchmudgenAlgebra q qHalf ℏ :=
  RingQuot.mkAlgHom ℂ (SchmudgenRel q qHalf ℏ) (FreeAlgebra.ι ℂ .uInv)

/-- Commutation relation $\hat{u}\hat{p} = q\hat{p}\hat{u}$. -/
theorem u_mul_p : u (q := q) (qHalf := qHalf) (ℏ := ℏ) * p = q • (p * u) := by
  simpa only [u, p, map_mul, map_smul] using
    RingQuot.mkAlgHom_rel ℂ (SchmudgenRel.up (q := q) (qHalf := qHalf) (ℏ := ℏ))

/-- Commutation relation $\hat{u}\hat{x} = q^{-1}\hat{x}\hat{u}$. -/
theorem u_mul_x : u (q := q) (qHalf := qHalf) (ℏ := ℏ) * x = q⁻¹ • (x * u) := by
  simpa only [u, x, map_mul, map_smul] using
    RingQuot.mkAlgHom_rel ℂ (SchmudgenRel.ux (q := q) (qHalf := qHalf) (ℏ := ℏ))

/-- Right inverse identity $\hat{u}\hat{u}^{-1} = 1$. -/
@[simp]
theorem u_mul_uInv : u (q := q) (qHalf := qHalf) (ℏ := ℏ) * uInv = 1 := by
  simpa only [u, uInv, map_mul, map_one] using
    RingQuot.mkAlgHom_rel ℂ (SchmudgenRel.u_mul_inv (q := q) (qHalf := qHalf) (ℏ := ℏ))

/-- Left inverse identity $\hat{u}^{-1}\hat{u} = 1$. -/
@[simp]
theorem uInv_mul_u : uInv (q := q) (qHalf := qHalf) (ℏ := ℏ) * u = 1 := by
  simpa only [u, uInv, map_mul, map_one] using
    RingQuot.mkAlgHom_rel ℂ (SchmudgenRel.inv_mul_u (q := q) (qHalf := qHalf) (ℏ := ℏ))

/-- Defining relation $\hat{p}\hat{x} - q\hat{x}\hat{p} = i(q^{3/2} - q^{-1/2})\hat{u}\hbar$. -/
theorem p_mul_x_sub :
    p (q := q) (qHalf := qHalf) (ℏ := ℏ) * x - q • (x * p) =
      (I * (q * qHalf - qHalf⁻¹) * ℏ) • u := by
  simpa only [p, x, u, map_sub, map_smul, map_mul] using
    RingQuot.mkAlgHom_rel ℂ (SchmudgenRel.px_sub (q := q) (qHalf := qHalf) (ℏ := ℏ))

/-- Defining relation
$\hat{x}\hat{p} - q\hat{p}\hat{x} = -i(q^{3/2} - q^{-1/2})\hat{u}^{-1}\hbar$. -/
theorem x_mul_p_sub :
    x (q := q) (qHalf := qHalf) (ℏ := ℏ) * p - q • (p * x) =
      (-I * (q * qHalf - qHalf⁻¹) * ℏ) • uInv := by
  simpa only [p, x, uInv, map_sub, map_smul, map_mul] using
    RingQuot.mkAlgHom_rel ℂ (SchmudgenRel.xp_sub (q := q) (qHalf := qHalf) (ℏ := ℏ))

/-- Commutation relation $\hat{u}^{-1}\hat{p} = q^{-1}\hat{p}\hat{u}^{-1}$ for $q \neq 0$. -/
theorem uInv_mul_p (hq : q ≠ 0) :
    uInv (q := q) (qHalf := qHalf) (ℏ := ℏ) * p = q⁻¹ • (p * uInv) := by
  have h1 : uInv (q := q) (qHalf := qHalf) (ℏ := ℏ) * (u * p) * uInv =
      uInv * (q • (p * u)) * uInv := by
    rw [u_mul_p]
  rw [← mul_assoc, uInv_mul_u, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
    u_mul_uInv, mul_one] at h1
  have h2 := congrArg (fun z => q⁻¹ • z) h1
  simpa [smul_smul, inv_mul_cancel₀ hq] using h2.symm

/-- Commutation relation $\hat{u}^{-1}\hat{x} = q\hat{x}\hat{u}^{-1}$ for $q \neq 0$. -/
theorem uInv_mul_x (hq : q ≠ 0) :
    uInv (q := q) (qHalf := qHalf) (ℏ := ℏ) * x = q • (x * uInv) := by
  have h1 : uInv (q := q) (qHalf := qHalf) (ℏ := ℏ) * (u * x) * uInv =
      uInv * (q⁻¹ • (x * u)) * uInv := by
    rw [u_mul_x]
  rw [← mul_assoc, uInv_mul_u, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc,
    u_mul_uInv, mul_one] at h1
  have h2 := congrArg (fun z => q • z) h1
  simpa [smul_smul, mul_inv_cancel₀ hq] using h2.symm

/-- Proposition 1.6 (Schmüdgen 1999, Eq. 2): in any `ℂ`-algebra `A`, for `qHalf ^ 2 = q`,
`qHalf ≠ 0`, and `q ^ 2 ≠ 1`, the quadratic commutation relations
$\hat{p}\hat{x} - q\hat{x}\hat{p} = i(q^{3/2} - q^{-1/2})\hat{u}\hbar$ and
$\hat{x}\hat{p} - q\hat{p}\hat{x} = -i(q^{3/2} - q^{-1/2})\hat{u}^{-1}\hbar$
are equivalent to the solved product identities
$\hat{p}\hat{x} = -iq^{-1/2}\hat{u}\hbar + iq^{1/2}\hat{u}^{-1}\hbar$ and
$\hat{x}\hat{p} = -iq^{1/2}\hat{u}\hbar + iq^{-1/2}\hat{u}^{-1}\hbar$. -/
theorem schmudgen_equiv_relations {A : Type*} [Ring A] [Algebra ℂ A]
    {q qHalf ℏ : ℂ} (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) (hq1 : q ^ 2 ≠ 1)
    (X P U Uinv : A) :
    (P * X - q • (X * P) = (I * (q * qHalf - qHalf⁻¹) * ℏ) • U ∧
     X * P - q • (P * X) = (-I * (q * qHalf - qHalf⁻¹) * ℏ) • Uinv) ↔
    (P * X = (-I * qHalf⁻¹ * ℏ) • U + (I * qHalf * ℏ) • Uinv ∧
     X * P = (-I * qHalf * ℏ) • U + (I * qHalf⁻¹ * ℏ) • Uinv) := by
  have hq_ne : q ≠ 0 := by
    intro h0
    apply hq0
    rw [sq] at hq
    exact (mul_eq_zero.mp (hq.trans h0)).elim id id
  have hq_diff : q⁻¹ - q ≠ 0 := by
    intro h0
    apply hq1
    have hinv : q⁻¹ = q := sub_eq_zero.mp h0
    calc
      q ^ 2 = q * q := sq q
      _ = q * q⁻¹ := by rw [hinv]
      _ = 1 := mul_inv_cancel₀ hq_ne
  constructor
  · rintro ⟨hpx, hxp⟩
    have hpx1 : (q⁻¹ - q) • (P * X) =
        ((q⁻¹ - q) * (-I * qHalf⁻¹ * ℏ)) • U + ((q⁻¹ - q) * (I * qHalf * ℏ)) • Uinv := by
      have step := congrArg (fun z => q⁻¹ • z) hpx
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hq_ne, one_smul, smul_smul] at step
      have sum_eq := congrArg₂ (· + ·) step hxp
      have lhs_eq :
          (q⁻¹ • (P * X) - X * P) + (X * P - q • (P * X)) = (q⁻¹ - q) • (P * X) := by
        rw [sub_smul]
        abel
      rw [lhs_eq] at sum_eq
      refine sum_eq.trans ?_
      congr 1
      · congr 1
        rw [← hq]
        field_simp
        ring
      · congr 1
        rw [← hq]
        field_simp
        ring
    have hxp1 : (q⁻¹ - q) • (X * P) =
        ((q⁻¹ - q) * (-I * qHalf * ℏ)) • U + ((q⁻¹ - q) * (I * qHalf⁻¹ * ℏ)) • Uinv := by
      have step := congrArg (fun z => q⁻¹ • z) hxp
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hq_ne, one_smul, smul_smul] at step
      have sum_eq := congrArg₂ (· + ·) step hpx
      have lhs_eq :
          (q⁻¹ • (X * P) - P * X) + (P * X - q • (X * P)) = (q⁻¹ - q) • (X * P) := by
        rw [sub_smul]
        abel
      rw [lhs_eq, add_comm ((q⁻¹ * (-I * (q * qHalf - qHalf⁻¹) * ℏ)) • Uinv)] at sum_eq
      refine sum_eq.trans ?_
      congr 1
      · congr 1
        rw [← hq]
        field_simp
        ring
      · congr 1
        rw [← hq]
        field_simp
        ring
    constructor
    · have hsc := congrArg (fun z => (q⁻¹ - q)⁻¹ • z) hpx1
      rw [smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hq_diff, one_smul,
        ← mul_assoc, inv_mul_cancel₀ hq_diff, one_mul,
        ← mul_assoc, inv_mul_cancel₀ hq_diff, one_mul] at hsc
      exact hsc
    · have hsc := congrArg (fun z => (q⁻¹ - q)⁻¹ • z) hxp1
      rw [smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hq_diff, one_smul,
        ← mul_assoc, inv_mul_cancel₀ hq_diff, one_mul,
        ← mul_assoc, inv_mul_cancel₀ hq_diff, one_mul] at hsc
      exact hsc
  · rintro ⟨hpx, hxp⟩
    constructor
    · rw [hpx, hxp, smul_add, smul_smul, smul_smul, add_sub_add_comm, ← sub_smul, ← sub_smul]
      have c1 : -I * qHalf⁻¹ * ℏ - q * (-I * qHalf * ℏ) = I * (q * qHalf - qHalf⁻¹) * ℏ := by
        ring
      have c2 : I * qHalf * ℏ - q * (I * qHalf⁻¹ * ℏ) = 0 := by
        rw [← hq]
        field_simp
        ring
      rw [c1, c2, zero_smul, add_zero]
    · rw [hpx, hxp, smul_add, smul_smul, smul_smul, add_sub_add_comm, ← sub_smul, ← sub_smul]
      have c1 : -I * qHalf * ℏ - q * (-I * qHalf⁻¹ * ℏ) = 0 := by
        rw [← hq]
        field_simp
        ring
      have c2 : I * qHalf⁻¹ * ℏ - q * (I * qHalf * ℏ) = -I * (q * qHalf - qHalf⁻¹) * ℏ := by
        ring
      rw [c1, zero_smul, zero_add, c2]

/-- Solved product formula $\hat{p}\hat{x} = -iq^{-1/2}\hat{u}\hbar + iq^{1/2}\hat{u}^{-1}\hbar$
in `SchmudgenAlgebra q qHalf ℏ`. -/
theorem p_mul_x_eq (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) (hq1 : q ^ 2 ≠ 1) :
    p (q := q) (qHalf := qHalf) (ℏ := ℏ) * x =
      (-I * qHalf⁻¹ * ℏ) • u + (I * qHalf * ℏ) • uInv :=
  ((schmudgen_equiv_relations hq hq0 hq1 x p u uInv).mp ⟨p_mul_x_sub, x_mul_p_sub⟩).1

/-- Solved product formula $\hat{x}\hat{p} = -iq^{1/2}\hat{u}\hbar + iq^{-1/2}\hat{u}^{-1}\hbar$
in `SchmudgenAlgebra q qHalf ℏ`. -/
theorem x_mul_p_eq (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) (hq1 : q ^ 2 ≠ 1) :
    x (q := q) (qHalf := qHalf) (ℏ := ℏ) * p =
      (-I * qHalf * ℏ) • u + (I * qHalf⁻¹ * ℏ) • uInv :=
  ((schmudgen_equiv_relations hq hq0 hq1 x p u uInv).mp ⟨p_mul_x_sub, x_mul_p_sub⟩).2

/-- Universal property of `SchmudgenAlgebra q qHalf ℏ`. -/
noncomputable def lift {A : Type*} [Ring A] [Algebra ℂ A] (P U X Uinv : A)
    (hup : U * P = q • (P * U))
    (hux : U * X = q⁻¹ • (X * U))
    (hu1 : U * Uinv = 1)
    (hu2 : Uinv * U = 1)
    (hpx : P * X - q • (X * P) = (I * (q * qHalf - qHalf⁻¹) * ℏ) • U)
    (hxp : X * P - q • (P * X) = (-I * (q * qHalf - qHalf⁻¹) * ℏ) • Uinv) :
    SchmudgenAlgebra q qHalf ℏ →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ
    ⟨FreeAlgebra.lift ℂ (fun g => match g with
        | .p => P | .u => U | .x => X | .uInv => Uinv), by
      intro a b hab
      cases hab <;> simp [hup, hux, hu1, hu2, hpx, hxp]⟩

@[simp]
theorem lift_p {A : Type*} [Ring A] [Algebra ℂ A] (P U X Uinv : A)
    (hup : U * P = q • (P * U)) (hux : U * X = q⁻¹ • (X * U))
    (hu1 : U * Uinv = 1) (hu2 : Uinv * U = 1)
    (hpx : P * X - q • (X * P) = (I * (q * qHalf - qHalf⁻¹) * ℏ) • U)
    (hxp : X * P - q • (P * X) = (-I * (q * qHalf - qHalf⁻¹) * ℏ) • Uinv) :
    lift P U X Uinv hup hux hu1 hu2 hpx hxp p = P := by
  simp [lift, p]

@[simp]
theorem lift_u {A : Type*} [Ring A] [Algebra ℂ A] (P U X Uinv : A)
    (hup : U * P = q • (P * U)) (hux : U * X = q⁻¹ • (X * U))
    (hu1 : U * Uinv = 1) (hu2 : Uinv * U = 1)
    (hpx : P * X - q • (X * P) = (I * (q * qHalf - qHalf⁻¹) * ℏ) • U)
    (hxp : X * P - q • (P * X) = (-I * (q * qHalf - qHalf⁻¹) * ℏ) • Uinv) :
    lift P U X Uinv hup hux hu1 hu2 hpx hxp u = U := by
  simp [lift, u]

@[simp]
theorem lift_x {A : Type*} [Ring A] [Algebra ℂ A] (P U X Uinv : A)
    (hup : U * P = q • (P * U)) (hux : U * X = q⁻¹ • (X * U))
    (hu1 : U * Uinv = 1) (hu2 : Uinv * U = 1)
    (hpx : P * X - q • (X * P) = (I * (q * qHalf - qHalf⁻¹) * ℏ) • U)
    (hxp : X * P - q • (P * X) = (-I * (q * qHalf - qHalf⁻¹) * ℏ) • Uinv) :
    lift P U X Uinv hup hux hu1 hu2 hpx hxp x = X := by
  simp [lift, x]

@[simp]
theorem lift_uInv {A : Type*} [Ring A] [Algebra ℂ A] (P U X Uinv : A)
    (hup : U * P = q • (P * U)) (hux : U * X = q⁻¹ • (X * U))
    (hu1 : U * Uinv = 1) (hu2 : Uinv * U = 1)
    (hpx : P * X - q • (X * P) = (I * (q * qHalf - qHalf⁻¹) * ℏ) • U)
    (hxp : X * P - q • (P * X) = (-I * (q * qHalf - qHalf⁻¹) * ℏ) • Uinv) :
    lift P U X Uinv hup hux hu1 hu2 hpx hxp uInv = Uinv := by
  simp [lift, uInv]

/-- Two `ℂ`-algebra homomorphisms out of `SchmudgenAlgebra q qHalf ℏ` coincide if they agree on
all four generators `p`, `u`, `x`, and `uInv`. -/
@[ext]
theorem algHom_ext {A : Type*} [Ring A] [Algebra ℂ A]
    {f g : SchmudgenAlgebra q qHalf ℏ →ₐ[ℂ] A}
    (hp : f p = g p) (hu : f u = g u) (hx : f x = g x) (huInv : f uInv = g uInv) :
    f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  ext gen
  cases gen
  · exact hp
  · exact hu
  · exact hx
  · exact huInv

/-- Integer power $\hat{u}^n$ in `SchmudgenAlgebra q qHalf ℏ` ($n \in \mathbb{Z}$). -/
noncomputable def uPow (n : ℤ) : SchmudgenAlgebra q qHalf ℏ :=
  if 0 ≤ n then u ^ n.toNat else uInv ^ (-n).toNat

/-- Basis monomial in `SchmudgenAlgebra q qHalf ℏ` indexed by `(k, n) : ℤ × ℤ`:
$\hat{p}^k \hat{u}^n$ for $k \ge 0$ and $\hat{x}^{-k} \hat{u}^n$ for $k < 0$ (Remark 1.7). -/
noncomputable def basisElem (kn : ℤ × ℤ) : SchmudgenAlgebra q qHalf ℏ :=
  (if 0 ≤ kn.1 then p ^ kn.1.toNat else x ^ (-kn.1).toNat) * uPow kn.2

private theorem u_mul_uPow (n : ℤ) :
    u (q := q) (qHalf := qHalf) (ℏ := ℏ) * uPow n = uPow (n + 1) := by
  by_cases hn : 0 ≤ n
  · have hn1 : 0 ≤ n + 1 := by omega
    have hto : (n + 1).toNat = n.toNat + 1 := by omega
    simp only [uPow, hn, hn1, ↓reduceIte, hto, pow_succ']
  · by_cases hm : n = -1
    · subst hm
      simp [uPow]
    · have hn1 : ¬ (0 ≤ n + 1) := by omega
      have hto : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
      simp only [uPow, hn, hn1, ↓reduceIte, hto, pow_succ', ← mul_assoc, u_mul_uInv, one_mul]

private theorem uInv_mul_uPow (n : ℤ) :
    uInv (q := q) (qHalf := qHalf) (ℏ := ℏ) * uPow n = uPow (n - 1) := by
  by_cases hn : 0 < n
  · have hn0 : 0 ≤ n := by omega
    have hn1 : 0 ≤ n - 1 := by omega
    have hto : n.toNat = (n - 1).toNat + 1 := by omega
    simp only [uPow, hn0, hn1, ↓reduceIte, hto, pow_succ', ← mul_assoc, uInv_mul_u, one_mul]
  · by_cases h0 : n = 0
    · subst h0
      simp [uPow]
    · have hn0 : ¬ (0 ≤ n) := by omega
      have hn1 : ¬ (0 ≤ n - 1) := by omega
      have hto : (-(n - 1)).toNat = (-n).toNat + 1 := by omega
      simp only [uPow, hn0, hn1, ↓reduceIte, hto, pow_succ']

private noncomputable def regU (q : ℂ) : Module.End ℂ ((ℤ × ℤ) →₀ ℂ) :=
  Finsupp.lsum ℂ fun kn : ℤ × ℤ =>
    LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      ((q ^ kn.1) • Finsupp.single (kn.1, kn.2 + 1) (1 : ℂ))

private noncomputable def regUInv (q : ℂ) : Module.End ℂ ((ℤ × ℤ) →₀ ℂ) :=
  Finsupp.lsum ℂ fun kn : ℤ × ℤ =>
    LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      ((q ^ (-kn.1)) • Finsupp.single (kn.1, kn.2 - 1) (1 : ℂ))

private noncomputable def regP (q qHalf ℏ : ℂ) : Module.End ℂ ((ℤ × ℤ) →₀ ℂ) :=
  Finsupp.lsum ℂ fun kn : ℤ × ℤ =>
    LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      (if 0 ≤ kn.1 then
        Finsupp.single (kn.1 + 1, kn.2) (1 : ℂ)
      else
        (-I * qHalf⁻¹ * ℏ * q ^ (kn.1 + 1)) • Finsupp.single (kn.1 + 1, kn.2 + 1) (1 : ℂ) +
        (I * qHalf * ℏ * q ^ (-(kn.1 + 1))) • Finsupp.single (kn.1 + 1, kn.2 - 1) (1 : ℂ))

private noncomputable def regX (q qHalf ℏ : ℂ) : Module.End ℂ ((ℤ × ℤ) →₀ ℂ) :=
  Finsupp.lsum ℂ fun kn : ℤ × ℤ =>
    LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      (if kn.1 ≤ 0 then
        Finsupp.single (kn.1 - 1, kn.2) (1 : ℂ)
      else
        (-I * qHalf * ℏ * q ^ (kn.1 - 1)) • Finsupp.single (kn.1 - 1, kn.2 + 1) (1 : ℂ) +
        (I * qHalf⁻¹ * ℏ * q ^ (-(kn.1 - 1))) • Finsupp.single (kn.1 - 1, kn.2 - 1) (1 : ℂ))

private theorem regU_single (q : ℂ) (k n : ℤ) :
    regU q (Finsupp.single (k, n) 1) = (q ^ k) • Finsupp.single (k, n + 1) 1 := by
  simp [regU]

private theorem regUInv_single (q : ℂ) (k n : ℤ) :
    regUInv q (Finsupp.single (k, n) 1) = (q ^ (-k)) • Finsupp.single (k, n - 1) 1 := by
  simp [regUInv]

private theorem regP_single (q qHalf ℏ : ℂ) (k n : ℤ) :
    regP q qHalf ℏ (Finsupp.single (k, n) 1) =
      if 0 ≤ k then
        Finsupp.single (k + 1, n) 1
      else
        (-I * qHalf⁻¹ * ℏ * q ^ (k + 1)) • Finsupp.single (k + 1, n + 1) 1 +
        (I * qHalf * ℏ * q ^ (-(k + 1))) • Finsupp.single (k + 1, n - 1) 1 := by
  simp [regP]

private theorem regX_single (q qHalf ℏ : ℂ) (k n : ℤ) :
    regX q qHalf ℏ (Finsupp.single (k, n) 1) =
      if k ≤ 0 then
        Finsupp.single (k - 1, n) 1
      else
        (-I * qHalf * ℏ * q ^ (k - 1)) • Finsupp.single (k - 1, n + 1) 1 +
        (I * qHalf⁻¹ * ℏ * q ^ (-(k - 1))) • Finsupp.single (k - 1, n - 1) 1 := by
  simp [regX]

private theorem regP_mul_regX (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) :
    regP q qHalf ℏ * regX q qHalf ℏ =
      (-I * qHalf⁻¹ * ℏ) • regU q + (I * qHalf * ℏ) • regUInv q := by
  have hq_ne : q ≠ 0 := by
    intro h0; apply hq0; rw [sq] at hq
    exact (mul_eq_zero.mp (hq.trans h0)).elim id id
  apply Finsupp.lhom_ext'
  intro ⟨k, n⟩
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.smul_apply, regX_single, regU_single, regUInv_single]
  by_cases hk : k ≤ 0
  · have hk1 : ¬ (0 ≤ k - 1) := by omega
    simp only [hk, ↓reduceIte, regP_single, hk1, sub_add_cancel, smul_smul]
  · have hk1 : 0 ≤ k - 1 := by omega
    simp only [hk, ↓reduceIte, map_add, map_smul, regP_single, hk1, sub_add_cancel, smul_smul]
    congr 2
    · rw [zpow_sub_one₀ hq_ne, ← hq, sq]
      field_simp
    · rw [show -(k - 1) = -k + 1 by ring, zpow_add_one₀ hq_ne, ← hq, sq]
      field_simp

private theorem regX_mul_regP (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) :
    regX q qHalf ℏ * regP q qHalf ℏ =
      (-I * qHalf * ℏ) • regU q + (I * qHalf⁻¹ * ℏ) • regUInv q := by
  have hq_ne : q ≠ 0 := by
    intro h0; apply hq0; rw [sq] at hq
    exact (mul_eq_zero.mp (hq.trans h0)).elim id id
  apply Finsupp.lhom_ext'
  intro ⟨k, n⟩
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
    LinearMap.add_apply, LinearMap.smul_apply, regP_single, regU_single, regUInv_single]
  by_cases hk : 0 ≤ k
  · have hk1 : ¬ (k + 1 ≤ 0) := by omega
    simp only [hk, ↓reduceIte, regX_single, hk1, add_sub_cancel_right, smul_smul]
  · have hk1 : k + 1 ≤ 0 := by omega
    simp only [hk, ↓reduceIte, map_add, map_smul, regX_single, hk1, add_sub_cancel_right, smul_smul]
    congr 2
    · rw [zpow_add_one₀ hq_ne, ← hq, sq]
      field_simp
    · rw [show -(k + 1) = -k - 1 by ring, zpow_sub_one₀ hq_ne, ← hq, sq]
      field_simp

private noncomputable def regularRep (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) :
    SchmudgenAlgebra q qHalf ℏ →ₐ[ℂ] Module.End ℂ ((ℤ × ℤ) →₀ ℂ) := by
  have hq_ne : q ≠ 0 := by
    intro h0; apply hq0; rw [sq] at hq
    exact (mul_eq_zero.mp (hq.trans h0)).elim id id
  refine lift (regP q qHalf ℏ) (regU q) (regX q qHalf ℏ) (regUInv q) ?_ ?_ ?_ ?_ ?_ ?_
  · apply Finsupp.lhom_ext'
    intro ⟨k, n⟩
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
      LinearMap.smul_apply, regP_single, regU_single]
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte, regU_single, map_smul, regP_single, smul_smul,
        zpow_add_one₀ hq_ne, mul_comm]
    · simp only [hk, ↓reduceIte, map_add, map_smul, regU_single, regP_single,
        smul_add, smul_smul, zpow_add_one₀ hq_ne]
      have hn : n + 1 - 1 = n - 1 + 1 := by omega
      rw [hn]
      congr 2 <;> ring
  · apply Finsupp.lhom_ext'
    intro ⟨k, n⟩
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
      LinearMap.smul_apply, regX_single, regU_single]
    by_cases hk : k ≤ 0
    · simp only [hk, ↓reduceIte, regU_single, map_smul, regX_single, smul_smul,
        zpow_sub_one₀ hq_ne, mul_comm]
    · simp only [hk, ↓reduceIte, map_add, map_smul, regU_single, regX_single,
        smul_add, smul_smul, zpow_sub_one₀ hq_ne]
      have hn : n + 1 - 1 = n - 1 + 1 := by omega
      rw [hn]
      congr 2 <;> ring
  · apply Finsupp.lhom_ext'
    intro ⟨k, n⟩
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
      one_apply_eq_self, regUInv_single, map_smul, regU_single, smul_smul, sub_add_cancel,
      ← zpow_add₀ hq_ne, neg_add_cancel, zpow_zero, one_smul]
  · apply Finsupp.lhom_ext'
    intro ⟨k, n⟩
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
      one_apply_eq_self, regU_single, map_smul, regUInv_single, smul_smul, add_sub_cancel_right,
      ← zpow_add₀ hq_ne, add_neg_cancel, zpow_zero, one_smul]
  · rw [regP_mul_regX hq hq0, regX_mul_regP hq hq0, smul_add, smul_smul, smul_smul,
      add_sub_add_comm, ← sub_smul, ← sub_smul]
    have c1 : -I * qHalf⁻¹ * ℏ - q * (-I * qHalf * ℏ) = I * (q * qHalf - qHalf⁻¹) * ℏ := by ring
    have c2 : I * qHalf * ℏ - q * (I * qHalf⁻¹ * ℏ) = 0 := by rw [← hq]; field_simp; ring
    rw [c1, c2, zero_smul, add_zero]
  · rw [regX_mul_regP hq hq0, regP_mul_regX hq hq0, smul_add, smul_smul, smul_smul,
      add_sub_add_comm, ← sub_smul, ← sub_smul]
    have c1 : -I * qHalf * ℏ - q * (-I * qHalf⁻¹ * ℏ) = 0 := by rw [← hq]; field_simp; ring
    have c2 : I * qHalf⁻¹ * ℏ - q * (I * qHalf * ℏ) = -I * (q * qHalf - qHalf⁻¹) * ℏ := by ring
    rw [c1, zero_smul, zero_add, c2]

/-- Nontriviality ($1 \neq 0$) of `SchmudgenAlgebra q qHalf ℏ` for every `qHalf ^ 2 = q`,
`qHalf ≠ 0`, and `ℏ : ℂ`. -/
theorem nontrivial (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) :
    Nontrivial (SchmudgenAlgebra q qHalf ℏ) :=
  RingHom.domain_nontrivial (regularRep (q := q) (qHalf := qHalf) (ℏ := ℏ) hq hq0).toRingHom

private theorem regularRep_basisElem (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) (kn : ℤ × ℤ) :
    regularRep (q := q) (qHalf := qHalf) (ℏ := ℏ) hq hq0 (basisElem kn)
      (Finsupp.single (0, 0) 1) = Finsupp.single kn 1 := by
  have hrep_p : regularRep (q := q) (qHalf := qHalf) (ℏ := ℏ) hq hq0 p = regP q qHalf ℏ := by
    simp [regularRep]
  have hrep_u : regularRep (q := q) (qHalf := qHalf) (ℏ := ℏ) hq hq0 u = regU q := by
    simp [regularRep]
  have hrep_x : regularRep (q := q) (qHalf := qHalf) (ℏ := ℏ) hq hq0 x = regX q qHalf ℏ := by
    simp [regularRep]
  have hrep_uInv : regularRep (q := q) (qHalf := qHalf) (ℏ := ℏ) hq hq0 uInv = regUInv q := by
    simp [regularRep]
  have hu_pow : ∀ r : ℕ,
      (regU q ^ r) (Finsupp.single (0, 0) 1) = Finsupp.single (0, (r : ℤ)) 1 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, regU_single, zpow_zero, one_smul]
      push_cast
      rfl
  have huInv_pow : ∀ r : ℕ,
      (regUInv q ^ r) (Finsupp.single (0, 0) 1) = Finsupp.single (0, -(r : ℤ)) 1 := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, regUInv_single, neg_zero, zpow_zero, one_smul]
      congr 2
      omega
  have huPow_act : ∀ n : ℤ,
      regularRep (q := q) (qHalf := qHalf) (ℏ := ℏ) hq hq0 (uPow n)
        (Finsupp.single (0, 0) 1) = Finsupp.single (0, n) 1 := by
    intro n
    by_cases hn : 0 ≤ n
    · simp only [uPow, hn, ↓reduceIte, map_pow, hrep_u, hu_pow, Int.toNat_of_nonneg hn]
    · simp only [uPow, hn, ↓reduceIte, map_pow, hrep_uInv, huInv_pow]
      congr 2
      omega
  have hp_pow : ∀ (r : ℕ) (n : ℤ),
      (regP q qHalf ℏ ^ r) (Finsupp.single (0, n) 1) = Finsupp.single ((r : ℤ), n) 1 := by
    intro r n
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, regP_single]
      simp only [Int.natCast_nonneg, ↓reduceIte]
      push_cast
      rfl
  have hx_pow : ∀ (r : ℕ) (n : ℤ),
      (regX q qHalf ℏ ^ r) (Finsupp.single (0, n) 1) = Finsupp.single (-(r : ℤ), n) 1 := by
    intro r n
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, regX_single]
      simp only [Int.neg_nonpos_of_nonneg (Int.natCast_nonneg r), ↓reduceIte]
      congr 2
      omega
  rcases kn with ⟨k, n⟩
  rw [basisElem, map_mul, mul_apply_eq_comp, huPow_act n]
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte, map_pow, hrep_p, hp_pow, Int.toNat_of_nonneg hk]
  · simp only [hk, ↓reduceIte, map_pow, hrep_x, hx_pow]
    congr 2
    omega

/-- Linear independence of the basis family `basisElem` ($\hat{p}^r\hat{u}^n$ for $r \ge 0$ and
$\hat{x}^s\hat{u}^n$ for $s \ge 1$, $n \in \mathbb{Z}$) in `SchmudgenAlgebra q qHalf ℏ`
(Remark 1.7). -/
theorem linearIndependent_basisElem (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) :
    LinearIndependent ℂ (basisElem (q := q) (qHalf := qHalf) (ℏ := ℏ)) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hact := congrArg
    (fun a => Finsupp.lapply (R := ℂ) i
      (regularRep (q := q) (qHalf := qHalf) (ℏ := ℏ) hq hq0 a (Finsupp.single (0, 0) 1))) hc
  simp only [map_sum, map_smul, map_zero, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, Finsupp.lapply_apply, smul_eq_mul, regularRep_basisElem hq hq0,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hi, ↓reduceIte] at hact
  exact hact

/-- Spanning property of `basisElem` in `SchmudgenAlgebra q qHalf ℏ` for $q^2 \neq 1$
(Remark 1.7). -/
theorem span_basisElem (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) (hq1 : q ^ 2 ≠ 1) :
    Submodule.span ℂ (Set.range (basisElem (q := q) (qHalf := qHalf) (ℏ := ℏ))) = ⊤ := by
  have hq_ne : q ≠ 0 := by
    intro h0; apply hq0; rw [sq] at hq
    exact (mul_eq_zero.mp (hq.trans h0)).elim id id
  set S : Submodule ℂ (SchmudgenAlgebra q qHalf ℏ) :=
    Submodule.span ℂ (Set.range (basisElem (q := q) (qHalf := qHalf) (ℏ := ℏ)))
  have hmem : ∀ k n : ℤ, basisElem (q := q) (qHalf := qHalf) (ℏ := ℏ) (k, n) ∈ S :=
    fun k n => Submodule.subset_span ⟨(k, n), rfl⟩
  have hu_mul_p_pow : ∀ r : ℕ,
      u (q := q) (qHalf := qHalf) (ℏ := ℏ) * p ^ r = q ^ r • (p ^ r * u) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ← mul_assoc, u_mul_p, smul_mul_assoc, mul_assoc, ih, mul_smul_comm,
        ← mul_assoc, smul_smul, ← pow_succ']
  have hu_mul_x_pow : ∀ r : ℕ,
      u (q := q) (qHalf := qHalf) (ℏ := ℏ) * x ^ r = (q⁻¹) ^ r • (x ^ r * u) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ← mul_assoc, u_mul_x, smul_mul_assoc, mul_assoc, ih, mul_smul_comm,
        ← mul_assoc, smul_smul, ← pow_succ']
  have huInv_mul_p_pow : ∀ r : ℕ,
      uInv (q := q) (qHalf := qHalf) (ℏ := ℏ) * p ^ r = (q⁻¹) ^ r • (p ^ r * uInv) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ← mul_assoc, uInv_mul_p hq_ne, smul_mul_assoc, mul_assoc, ih, mul_smul_comm,
        ← mul_assoc, smul_smul, ← pow_succ']
  have huInv_mul_x_pow : ∀ r : ℕ,
      uInv (q := q) (qHalf := qHalf) (ℏ := ℏ) * x ^ r = q ^ r • (x ^ r * uInv) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ← mul_assoc, uInv_mul_x hq_ne, smul_mul_assoc, mul_assoc, ih, mul_smul_comm,
        ← mul_assoc, smul_smul, ← pow_succ']
  have hmul_u : ∀ a ∈ S, u (q := q) (qHalf := qHalf) (ℏ := ℏ) * a ∈ S := by
    intro a ha
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [mul_add]; exact S.add_mem hx hy)
      (fun c _ _ hx => by rw [mul_smul_comm]; exact S.smul_mem c hx) ha
    rintro _ ⟨⟨k, n⟩, rfl⟩
    dsimp only [basisElem]
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte]
      rw [← mul_assoc, hu_mul_p_pow, smul_mul_assoc, mul_assoc, u_mul_uPow]
      exact S.smul_mem _ (by simpa only [basisElem, hk, ↓reduceIte] using hmem k (n + 1))
    · simp only [hk, ↓reduceIte]
      rw [← mul_assoc, hu_mul_x_pow, smul_mul_assoc, mul_assoc, u_mul_uPow]
      exact S.smul_mem _ (by simpa only [basisElem, hk, ↓reduceIte] using hmem k (n + 1))
  have hmul_uInv : ∀ a ∈ S, uInv (q := q) (qHalf := qHalf) (ℏ := ℏ) * a ∈ S := by
    intro a ha
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [mul_add]; exact S.add_mem hx hy)
      (fun c _ _ hx => by rw [mul_smul_comm]; exact S.smul_mem c hx) ha
    rintro _ ⟨⟨k, n⟩, rfl⟩
    dsimp only [basisElem]
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte]
      rw [← mul_assoc, huInv_mul_p_pow, smul_mul_assoc, mul_assoc, uInv_mul_uPow]
      exact S.smul_mem _ (by simpa only [basisElem, hk, ↓reduceIte] using hmem k (n - 1))
    · simp only [hk, ↓reduceIte]
      rw [← mul_assoc, huInv_mul_x_pow, smul_mul_assoc, mul_assoc, uInv_mul_uPow]
      exact S.smul_mem _ (by simpa only [basisElem, hk, ↓reduceIte] using hmem k (n - 1))
  have hmul_p : ∀ a ∈ S, p (q := q) (qHalf := qHalf) (ℏ := ℏ) * a ∈ S := by
    intro a ha
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [mul_add]; exact S.add_mem hx hy)
      (fun c _ _ hx => by rw [mul_smul_comm]; exact S.smul_mem c hx) ha
    rintro _ ⟨⟨k, n⟩, rfl⟩
    dsimp only [basisElem]
    by_cases hk : 0 ≤ k
    · have hk1 : 0 ≤ k + 1 := by omega
      have hto : (k + 1).toNat = k.toNat + 1 := by omega
      simp only [hk, ↓reduceIte]
      rw [← mul_assoc, ← pow_succ']
      simpa only [basisElem, hk1, ↓reduceIte, hto] using hmem (k + 1) n
    · have hto : (-k).toNat = (-(k + 1)).toNat + 1 := by omega
      simp only [hk, ↓reduceIte]
      rw [hto, pow_succ', ← mul_assoc, ← mul_assoc, p_mul_x_eq hq hq0 hq1,
        add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        mul_assoc u, mul_assoc uInv]
      have hb : x (q := q) (qHalf := qHalf) (ℏ := ℏ) ^ (-(k + 1)).toNat * uPow n ∈ S := by
        by_cases hk1 : k + 1 = 0
        · rw [hk1]
          simpa [basisElem] using hmem 0 n
        · have hklt : ¬ (0 ≤ k + 1) := by omega
          simpa only [basisElem, hklt, ↓reduceIte] using hmem (k + 1) n
      exact S.add_mem (S.smul_mem _ (hmul_u _ hb)) (S.smul_mem _ (hmul_uInv _ hb))
  have hmul_x : ∀ a ∈ S, x (q := q) (qHalf := qHalf) (ℏ := ℏ) * a ∈ S := by
    intro a ha
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by rw [mul_add]; exact S.add_mem hx hy)
      (fun c _ _ hx => by rw [mul_smul_comm]; exact S.smul_mem c hx) ha
    rintro _ ⟨⟨k, n⟩, rfl⟩
    dsimp only [basisElem]
    by_cases hk : k ≤ 0
    · by_cases hk0 : k = 0
      · subst hk0
        have hb1 : basisElem (q := q) (qHalf := qHalf) (ℏ := ℏ) (-1, n) = x * uPow n := by
          simp [basisElem]
        have hgoal : x (q := q) (qHalf := qHalf) (ℏ := ℏ) *
            ((if (0 : ℤ) ≤ 0 then p ^ (0 : ℤ).toNat else x ^ (-(0 : ℤ)).toNat) * uPow n) =
            x * uPow n := by
          simp
        rw [hgoal, ← hb1]
        exact hmem (-1) n
      · have hneg : ¬ (0 ≤ k) := by omega
        have hneg1 : ¬ (0 ≤ k - 1) := by omega
        have hto : (-(k - 1)).toNat = (-k).toNat + 1 := by omega
        simp only [hneg, ↓reduceIte]
        rw [← mul_assoc, ← pow_succ']
        simpa only [basisElem, hneg1, ↓reduceIte, hto] using hmem (k - 1) n
    · have hkpos : 0 ≤ k := by omega
      have hto : k.toNat = (k - 1).toNat + 1 := by omega
      have hk1 : 0 ≤ k - 1 := by omega
      simp only [hkpos, ↓reduceIte]
      rw [hto, pow_succ', ← mul_assoc, ← mul_assoc, x_mul_p_eq hq hq0 hq1,
        add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        mul_assoc u, mul_assoc uInv]
      have hb : p (q := q) (qHalf := qHalf) (ℏ := ℏ) ^ (k - 1).toNat * uPow n ∈ S := by
        simpa only [basisElem, hk1, ↓reduceIte] using hmem (k - 1) n
      exact S.add_mem (S.smul_mem _ (hmul_u _ hb)) (S.smul_mem _ (hmul_uInv _ hb))
  have h1 : (1 : SchmudgenAlgebra q qHalf ℏ) ∈ S := by
    simpa [basisElem, uPow] using hmem 0 0
  have hall : ∀ y : FreeAlgebra ℂ SchmudgenGen, ∀ a ∈ S,
      RingQuot.mkAlgHom ℂ (SchmudgenRel q qHalf ℏ) y * a ∈ S := by
    intro y
    induction y using FreeAlgebra.induction with
    | grade0 c =>
      intro a ha
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact S.smul_mem c ha
    | grade1 g =>
      intro a ha
      cases g with
      | p => exact hmul_p a ha
      | u => exact hmul_u a ha
      | x => exact hmul_x a ha
      | uInv => exact hmul_uInv a ha
    | add y₁ y₂ hy₁ hy₂ =>
      intro a ha
      rw [map_add, add_mul]
      exact S.add_mem (hy₁ a ha) (hy₂ a ha)
    | mul y₁ y₂ hy₁ hy₂ =>
      intro a ha
      rw [map_mul, mul_assoc]
      exact hy₁ _ (hy₂ a ha)
  rw [eq_top_iff]
  intro a _
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (SchmudgenRel q qHalf ℏ) a
  simpa only [mul_one] using hall y 1 h1

/-- Explicit `ℂ`-vector space basis of `SchmudgenAlgebra q qHalf ℏ` indexed by `ℤ × ℤ`
($\hat{p}^r \hat{u}^n$ for $r \ge 0, n \in \mathbb{Z}$ and $\hat{x}^s \hat{u}^n$ for
$s \ge 1, n \in \mathbb{Z}$) when `qHalf ^ 2 = q`, `qHalf ≠ 0`, and `q ^ 2 ≠ 1`
(Remark 1.7, corrected from $n \in \mathbb{N}$ to $n \in \mathbb{Z}$). -/
noncomputable def basis (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) (hq1 : q ^ 2 ≠ 1) :
    Module.Basis (ℤ × ℤ) ℂ (SchmudgenAlgebra q qHalf ℏ) :=
  Module.Basis.mk (linearIndependent_basisElem hq hq0) (span_basisElem hq hq0 hq1).ge

@[simp]
theorem basis_apply (hq : qHalf ^ 2 = q) (hq0 : qHalf ≠ 0) (hq1 : q ^ 2 ≠ 1) (kn : ℤ × ℤ) :
    basis (q := q) (qHalf := qHalf) (ℏ := ℏ) hq hq0 hq1 kn = basisElem kn := by
  simp [basis]

/-- As a subset of `SchmudgenAlgebra q qHalf ℏ`, the range of `basisElem` equals the union of
monomials $\{\hat{p}^r \hat{u}^n \mid r \in \mathbb{N}, n \in \mathbb{Z}\} \cup
\{\hat{x}^s \hat{u}^n \mid s \in \mathbb{N}, n \in \mathbb{Z}\}$ (Remark 1.7). -/
theorem range_basisElem_eq :
    Set.range (basisElem (q := q) (qHalf := qHalf) (ℏ := ℏ)) =
      (Set.range fun rn : ℕ × ℤ => p ^ rn.1 * uPow rn.2) ∪
      (Set.range fun sn : ℕ × ℤ => x ^ sn.1 * uPow sn.2) := by
  ext a
  constructor
  · rintro ⟨⟨k, n⟩, rfl⟩
    by_cases hk : 0 ≤ k
    · left
      refine ⟨(k.toNat, n), ?_⟩
      simp [basisElem, hk]
    · right
      refine ⟨((-k).toNat, n), ?_⟩
      simp [basisElem, hk]
  · rintro (⟨⟨r, n⟩, rfl⟩ | ⟨⟨s, n⟩, rfl⟩)
    · refine ⟨((r : ℤ), n), ?_⟩
      simp [basisElem]
    · by_cases hs : s = 0
      · subst hs
        refine ⟨(0, n), ?_⟩
        simp [basisElem]
      · refine ⟨(-(s : ℤ), n), ?_⟩
        have hneg : ¬ (0 ≤ -(s : ℤ)) := by omega
        simp only [basisElem, hneg, ↓reduceIte, neg_neg, Int.toNat_natCast]

/-- Counterexample for Proposition 1.6 (lines 270–271) directly in `SchmudgenAlgebra 4 2 2`
(satisfying all defining relations `\ref{22}`–`\ref{26}` with $q = 4 > 0, q \neq 1, q^{1/2} = 2,
\hbar = 2$): both stated formulas (13)–(14) fail in `SchmudgenAlgebra 4 2 2`. -/
theorem counterexample_prop1_6_statement :
    p (q := 4) (qHalf := 2) (ℏ := 2) * x ≠
      (I * (2 : ℂ)) • u - (I * (2 : ℂ)⁻¹ * 2) • uInv ∧
    x (q := 4) (qHalf := 2) (ℏ := 2) * p ≠
      (I * (2 : ℂ)⁻¹) • uInv - (I * (2 : ℂ) * 2) • u := by
  have hq : ((2 : ℂ)) ^ 2 = 4 := by norm_num
  have hq0 : (2 : ℂ) ≠ 0 := by norm_num
  have hq1 : (4 : ℂ) ^ 2 ≠ 1 := by norm_num
  have hpx := p_mul_x_eq (q := 4) (qHalf := 2) (ℏ := 2) hq hq0 hq1
  have hxp := x_mul_p_eq (q := 4) (qHalf := 2) (ℏ := 2) hq hq0 hq1
  constructor
  · intro heq
    have hdiff := hpx.symm.trans heq
    have hact := congrArg
      (fun a => (regularRep (q := 4) (qHalf := 2) (ℏ := 2) hq hq0 a
        (Finsupp.single (0, 0) 1)) (0, 1)) hdiff
    have hbu : u (q := 4) (qHalf := 2) (ℏ := 2) = basisElem (0, 1) := by
      simp [basisElem, uPow]
    have hbuInv : uInv (q := 4) (qHalf := 2) (ℏ := 2) = basisElem (0, -1) := by
      simp [basisElem, uPow]
    rw [hbu, hbuInv] at hact
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, regularRep_basisElem hq hq0,
      Finsupp.single_apply] at hact
    have h3 : (3 : ℂ) * I = 0 := by
      calc
        (3 : ℂ) * I = I * 2 - (-(I * (2 : ℂ)⁻¹ * 2)) := by ring
        _ = (-(I * (2 : ℂ)⁻¹ * 2)) - (-(I * (2 : ℂ)⁻¹ * 2)) := by
              have hact' : -I * (2 : ℂ)⁻¹ * 2 + 0 = I * 2 - 0 := by
                simpa [neg_mul] using hact
              have hact'' : -(I * (2 : ℂ)⁻¹ * 2) = I * 2 := by
                linear_combination hact'
              rw [← hact'']
        _ = 0 := sub_self _
    have h3' : (3 : ℂ) = 0 := (mul_eq_zero.mp h3).resolve_right I_ne_zero
    norm_num at h3'
  · intro heq
    have hdiff := hxp.symm.trans heq
    have hact := congrArg
      (fun a => (regularRep (q := 4) (qHalf := 2) (ℏ := 2) hq hq0 a
        (Finsupp.single (0, 0) 1)) (0, -1)) hdiff
    have hbu : u (q := 4) (qHalf := 2) (ℏ := 2) = basisElem (0, 1) := by
      simp [basisElem, uPow]
    have hbuInv : uInv (q := 4) (qHalf := 2) (ℏ := 2) = basisElem (0, -1) := by
      simp [basisElem, uPow]
    rw [hbu, hbuInv] at hact
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, regularRep_basisElem hq hq0,
      Finsupp.single_apply] at hact
    norm_num [I_ne_zero] at hact

/-- Counterexample for Remark 1.7 (line 318): in `SchmudgenAlgebra 4 2 1`, $\hat{u}^{-1}$ does not
lie in the $\mathbb{C}$-linear span of $\{\hat{p}^r \hat{u}^n, \hat{x}^s \hat{u}^n \mid
r, s, n \in \mathbb{N}\}$ when $n$ is restricted to $\mathbb{N}$ instead of $\mathbb{Z}$. -/
theorem counterexample_remark1_7_nat_powers :
    uInv (q := 4) (qHalf := 2) (ℏ := 1) ∉
      Submodule.span ℂ
        ((Set.range fun rn : ℕ × ℕ =>
            p (q := 4) (qHalf := 2) (ℏ := 1) ^ rn.1 * u ^ rn.2) ∪
         (Set.range fun sn : ℕ × ℕ =>
            x (q := 4) (qHalf := 2) (ℏ := 1) ^ sn.1 * u ^ sn.2)) := by
  have hq : ((2 : ℂ)) ^ 2 = 4 := by norm_num
  have hq0 : (2 : ℂ) ≠ 0 := by norm_num
  intro hmem
  have hzero : ∀ a ∈ Submodule.span ℂ
      ((Set.range fun rn : ℕ × ℕ =>
          p (q := 4) (qHalf := 2) (ℏ := 1) ^ rn.1 * u ^ rn.2) ∪
       (Set.range fun sn : ℕ × ℕ =>
          x (q := 4) (qHalf := 2) (ℏ := 1) ^ sn.1 * u ^ sn.2)),
      (regularRep (q := 4) (qHalf := 2) (ℏ := 1) hq hq0 a (Finsupp.single (0, 0) 1)) (0, -1) =
        0 := by
    intro a ha
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hx hy => by simp [hx, hy])
      (fun c _ _ hx => by simp [hx]) ha
    rintro _ (⟨⟨r, n⟩, rfl⟩ | ⟨⟨s, n⟩, rfl⟩)
    · dsimp only
      have hbe : p (q := 4) (qHalf := 2) (ℏ := 1) ^ r * u ^ n = basisElem ((r : ℤ), (n : ℤ)) := by
        simp [basisElem, uPow]
      rw [hbe, regularRep_basisElem hq hq0, Finsupp.single_apply]
      have hne : ((r : ℤ), (n : ℤ)) ≠ (0, -1) := by
        intro h
        have h2 := congrArg Prod.snd h
        omega
      simp [hne]
    · dsimp only
      by_cases hs : s = 0
      · subst hs
        have hbe : x (q := 4) (qHalf := 2) (ℏ := 1) ^ 0 * u ^ n = basisElem (0, (n : ℤ)) := by
          simp [basisElem, uPow]
        rw [hbe, regularRep_basisElem hq hq0, Finsupp.single_apply]
        have hne : ((0 : ℤ), (n : ℤ)) ≠ (0, -1) := by
          intro h
          have h2 := congrArg Prod.snd h
          omega
        simp [hne]
      · have hbe : x (q := 4) (qHalf := 2) (ℏ := 1) ^ s * u ^ n =
            basisElem (-(s : ℤ), (n : ℤ)) := by
          have hneg : ¬ (0 ≤ -(s : ℤ)) := by omega
          simp only [basisElem, uPow, hneg, ↓reduceIte, neg_neg, Int.toNat_natCast,
            Int.natCast_nonneg]
        rw [hbe, regularRep_basisElem hq hq0, Finsupp.single_apply]
        have hne : (-(s : ℤ), (n : ℤ)) ≠ (0, -1) := by
          intro h
          have h2 := congrArg Prod.snd h
          omega
        simp [hne]
  have hcontr := hzero _ hmem
  have hbuInv : uInv (q := 4) (qHalf := 2) (ℏ := 1) = basisElem (0, -1) := by
    simp [basisElem, uPow]
  rw [hbuInv, regularRep_basisElem hq hq0, Finsupp.single_apply] at hcontr
  simp at hcontr

/-- Counterexample for Example 2.5 summary line 713 (`m = 1, Π = 0`): in `SchmudgenAlgebra 4 2 1`
($q = 4 \in \mathbb{R} \setminus \{0, 1\}, q^{1/2} = 2, \hbar = 1$), eq. (40) with $m = 1, \Pi = 0$
would impose $q \hat{x}\hat{u} - \hat{u}\hat{x} = 0$, which fails since
$\hat{u}\hat{x} = 4^{-1}\hat{x}\hat{u}$ and $\hat{x}\hat{u} \neq 0$. -/
theorem counterexample_example2_5_m_eq_one :
    (4 : ℂ) • (x (q := 4) (qHalf := 2) (ℏ := 1) * u) - u * x ≠ 0 := by
  have hq : ((2 : ℂ)) ^ 2 = 4 := by norm_num
  have hq0 : (2 : ℂ) ≠ 0 := by norm_num
  rw [u_mul_x, ← sub_smul]
  intro heq
  have hact := congrArg
    (fun a => (regularRep (q := 4) (qHalf := 2) (ℏ := 1) hq hq0 a
      (Finsupp.single (0, 0) 1)) (-1, 1)) heq
  have hbe : x (q := 4) (qHalf := 2) (ℏ := 1) * u = basisElem (-1, 1) := by
    simp [basisElem, uPow]
  rw [hbe] at hact
  simp only [map_smul, map_zero, LinearMap.smul_apply, LinearMap.zero_apply,
    regularRep_basisElem hq hq0, Finsupp.coe_smul, Finsupp.coe_zero, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, Finsupp.single_apply, ↓reduceIte, mul_one] at hact
  norm_num at hact

/-- Counterexample for Table 1 Row 9 (line 860): in `SchmudgenAlgebra 4 2 1`
($q = 4 \neq -1, q^{1/2} = 2, \hbar = 1$), substituting $n = 1$ and Table 1's
$\Psi = (q^{3/2} - q^{-1/2})\hat{u}^{-1}$ into eq. (39) gives
$\hat{x}\hat{p} - q\hat{p}\hat{x} = i\hbar(q^{3/2} - q^{-1/2})\hat{u}^{-1}$, which fails in
`SchmudgenAlgebra 4 2 1` because eq. (12) has the opposite sign. -/
theorem counterexample_table1_row9 :
    x (q := 4) (qHalf := 2) (ℏ := 1) * p - (4 : ℂ) • (p * x) ≠
      (I * 1 * (4 * 2 - (2 : ℂ)⁻¹)) • uInv := by
  have hq : ((2 : ℂ)) ^ 2 = 4 := by norm_num
  have hq0 : (2 : ℂ) ≠ 0 := by norm_num
  rw [x_mul_p_sub]
  intro heq
  have hact := congrArg
    (fun a => (regularRep (q := 4) (qHalf := 2) (ℏ := 1) hq hq0 a
      (Finsupp.single (0, 0) 1)) (0, -1)) heq
  have hbuInv : uInv (q := 4) (qHalf := 2) (ℏ := 1) = basisElem (0, -1) := by
    simp [basisElem, uPow]
  rw [hbuInv] at hact
  simp only [map_smul, LinearMap.smul_apply, regularRep_basisElem hq hq0, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, ↓reduceIte, mul_one] at hact
  have hzero : (15 : ℂ) * I = 0 := by
    linear_combination -hact
  have h15 : (15 : ℂ) = 0 := (mul_eq_zero.mp hzero).resolve_right I_ne_zero
  norm_num at h15

end SchmudgenAlgebra

end Papers.arxiv_2506_04248
