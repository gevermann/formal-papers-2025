module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Sergeev, "On algebraic structures
   underlying the rational Kashiwara-Miwa-type models", arXiv:2508.12537 (v1),
   https://arxiv.org/abs/2508.12537v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.RingTheory.HabiroRing.QAnalogue

/-!
# Core Definitions for the Generalised $q$-Oscillator and Rational Kashiwara–Miwa Models

Shared definitions for Sergey Sergeev, *On algebraic structures underlying the rational
Kashiwara-Miwa-type models* (`arXiv:2508.12537v1`):

- The generalised $q$-oscillator algebra $\mathcal{O}_q[\mathcal{K}, \mathcal{K}']$ (Def. 2.1,
  eq. `alg-o`), its universal property, its standard $q$-oscillator subalgebra $\mathcal{O}_q$,
  the $L$-matrix (eq. `L`, `Lop`), and the six-vertex $R$-matrix (Section 2.3).
- Common notation and special functions from Appendices A–C on canonical `TauCeti.qPochhammer`,
  `TauCeti.qPochhammerInf`, and `QAnalogue.qBinom` carriers: the bracket $[z] = z - z^{-1}$,
  theta functions $\theta_4, \theta_3, \Theta_4, \Theta_3, \mathsf{H}$, the polynomials
  $\mathsf{P}_n(\xi)$, and the entire function $\chi(u, z; q)$.
-/

public section

namespace Papers.arxiv_2508_12537

open TauCeti QAnalogue

/-! ### Bracket notation (Appendix A, eq. A.3) -/

/-- The bracket $[z] = z - z^{-1}$ (Appendix A, eq. A.3). -/
def qBracket {K : Type*} [Field K] (z : K) : K :=
  z - z⁻¹

theorem qBracket_def {K : Type*} [Field K] (z : K) :
    qBracket z = z - z⁻¹ := by rfl

@[simp]
theorem qBracket_inv {K : Type*} [Field K] (z : K) :
    qBracket z⁻¹ = -qBracket z := by
  simp [qBracket]

@[simp]
theorem qBracket_neg {K : Type*} [Field K] (z : K) :
    qBracket (-z) = -qBracket z := by
  simp [qBracket, sub_eq_add_neg, add_comm]

theorem qBracket_one {K : Type*} [Field K] :
    qBracket (1 : K) = 0 := by
  simp [qBracket]

theorem qBracket_ne_zero {K : Type*} [Field K] {z : K} (hz0 : z ≠ 0) (hz1 : z ^ 2 ≠ 1) :
    qBracket z ≠ 0 := by
  rw [qBracket_def, sub_ne_zero]
  intro h
  apply hz1
  calc z ^ 2 = z * z := sq z
    _ = z * z⁻¹ := by rw [← h]
    _ = 1 := mul_inv_cancel₀ hz0

/-! ### Generalised $q$-oscillator algebra (Section 2.1, Definition 2.1) -/

/-- The four abstract generators $\mathcal{E}^+, \mathcal{E}^-, \mathcal{K}, \mathcal{K}'$ of
the generalised $q$-oscillator algebra $\mathcal{O}_q[\mathcal{K}, \mathcal{K}']$. -/
inductive QOscGen : Type
  | ePlus
  | eMinus
  | kGen
  | kPrime
  deriving DecidableEq

/-- Defining relations (eq. `alg-o`, Definition 2.1) of $\mathcal{O}_q[\mathcal{K}, \mathcal{K}']$
in `FreeAlgebra R QOscGen`. -/
inductive QOscRel {R : Type*} [CommRing R] (q : Rˣ) :
    FreeAlgebra R QOscGen → FreeAlgebra R QOscGen → Prop
  | k_ePlus :
      QOscRel q
        (FreeAlgebra.ι R .kGen * FreeAlgebra.ι R .ePlus)
        ((q : R) • (FreeAlgebra.ι R .ePlus * FreeAlgebra.ι R .kGen))
  | k_eMinus :
      QOscRel q
        (FreeAlgebra.ι R .kGen * FreeAlgebra.ι R .eMinus)
        (((q⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R .eMinus * FreeAlgebra.ι R .kGen))
  | kPrime_ePlus :
      QOscRel q
        (FreeAlgebra.ι R .kPrime * FreeAlgebra.ι R .ePlus)
        ((q : R) • (FreeAlgebra.ι R .ePlus * FreeAlgebra.ι R .kPrime))
  | kPrime_eMinus :
      QOscRel q
        (FreeAlgebra.ι R .kPrime * FreeAlgebra.ι R .eMinus)
        (((q⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R .eMinus * FreeAlgebra.ι R .kPrime))
  | k_kPrime :
      QOscRel q
        (FreeAlgebra.ι R .kGen * FreeAlgebra.ι R .kPrime)
        (FreeAlgebra.ι R .kPrime * FreeAlgebra.ι R .kGen)
  | ePlus_eMinus :
      QOscRel q
        (FreeAlgebra.ι R .ePlus * FreeAlgebra.ι R .eMinus)
        (1 - ((q⁻¹ : Rˣ) : R) • (FreeAlgebra.ι R .kGen * FreeAlgebra.ι R .kPrime))
  | eMinus_ePlus :
      QOscRel q
        (FreeAlgebra.ι R .eMinus * FreeAlgebra.ι R .ePlus)
        (1 - (q : R) • (FreeAlgebra.ι R .kGen * FreeAlgebra.ι R .kPrime))

/-- The generalised $q$-oscillator algebra $\mathcal{O}_q[\mathcal{K}, \mathcal{K}']$
(Section 2.1, Definition 2.1, eq. `alg-o`), presented as a `RingQuot` of
`FreeAlgebra R QOscGen`. -/
abbrev GenQOscillator (R : Type*) [CommRing R] (q : Rˣ) : Type _ :=
  RingQuot (QOscRel (R := R) q)

namespace GenQOscillator

/-- Canonical quotient algebra homomorphism from `FreeAlgebra R QOscGen`. -/
def mkAlgHom (R : Type*) [CommRing R] (q : Rˣ) :
    FreeAlgebra R QOscGen →ₐ[R] GenQOscillator R q :=
  RingQuot.mkAlgHom R (QOscRel (R := R) q)

/-- Generator $\mathcal{E}^+ \in \mathcal{O}_q[\mathcal{K}, \mathcal{K}']$. -/
def ePlus (R : Type*) [CommRing R] (q : Rˣ) : GenQOscillator R q :=
  mkAlgHom R q (FreeAlgebra.ι R .ePlus)

/-- Generator $\mathcal{E}^- \in \mathcal{O}_q[\mathcal{K}, \mathcal{K}']$. -/
def eMinus (R : Type*) [CommRing R] (q : Rˣ) : GenQOscillator R q :=
  mkAlgHom R q (FreeAlgebra.ι R .eMinus)

/-- Generator $\mathcal{K} \in \mathcal{O}_q[\mathcal{K}, \mathcal{K}']$. -/
def kGen (R : Type*) [CommRing R] (q : Rˣ) : GenQOscillator R q :=
  mkAlgHom R q (FreeAlgebra.ι R .kGen)

/-- Generator $\mathcal{K}' \in \mathcal{O}_q[\mathcal{K}, \mathcal{K}']$. -/
def kPrime (R : Type*) [CommRing R] (q : Rˣ) : GenQOscillator R q :=
  mkAlgHom R q (FreeAlgebra.ι R .kPrime)

/-- A quadruple `(E+, E-, K, K')` in an `R`-algebra satisfying the defining relations (eq. `alg-o`)
of $\mathcal{O}_q[\mathcal{K}, \mathcal{K}']$. -/
structure RepTuple {R : Type*} [CommRing R] (q : Rˣ)
    (A : Type*) [Ring A] [Algebra R A] where
  /-- Image of $\mathcal{E}^+$. -/
  ep : A
  /-- Image of $\mathcal{E}^-$. -/
  em : A
  /-- Image of $\mathcal{K}$. -/
  k : A
  /-- Image of $\mathcal{K}'$. -/
  kp : A
  /-- Relation $\mathcal{K}\mathcal{E}^+ = q\mathcal{E}^+\mathcal{K}$. -/
  k_ep : k * ep = (q : R) • (ep * k)
  /-- Relation $\mathcal{K}\mathcal{E}^- = q^{-1}\mathcal{E}^-\mathcal{K}$. -/
  k_em : k * em = ((q⁻¹ : Rˣ) : R) • (em * k)
  /-- Relation $\mathcal{K}'\mathcal{E}^+ = q\mathcal{E}^+\mathcal{K}'$. -/
  kp_ep : kp * ep = (q : R) • (ep * kp)
  /-- Relation $\mathcal{K}'\mathcal{E}^- = q^{-1}\mathcal{E}^-\mathcal{K}'$. -/
  kp_em : kp * em = ((q⁻¹ : Rˣ) : R) • (em * kp)
  /-- Relation $[\mathcal{K}, \mathcal{K}'] = 0$. -/
  k_kp : k * kp = kp * k
  /-- Relation $\mathcal{E}^+\mathcal{E}^- = 1 - q^{-1}\mathcal{K}\mathcal{K}'$. -/
  ep_em : ep * em = 1 - ((q⁻¹ : Rˣ) : R) • (k * kp)
  /-- Relation $\mathcal{E}^-\mathcal{E}^+ = 1 - q\mathcal{K}\mathcal{K}'$. -/
  em_ep : em * ep = 1 - (q : R) • (k * kp)

section

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- Universal property of $\mathcal{O}_q[\mathcal{K}, \mathcal{K}']$: any `RepTuple` lifts
uniquely to an `R`-algebra homomorphism $\mathcal{O}_q[\mathcal{K}, \mathcal{K}'] \to A$. -/
def lift {A : Type*} [Ring A] [Algebra R A] (t : RepTuple q A) :
    GenQOscillator R q →ₐ[R] A :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (fun g => match g with
        | .ePlus => t.ep
        | .eMinus => t.em
        | .kGen => t.k
        | .kPrime => t.kp),
     by
       intro x y h
       cases h with
       | k_ePlus => simpa using t.k_ep
       | k_eMinus => simpa using t.k_em
       | kPrime_ePlus => simpa using t.kp_ep
       | kPrime_eMinus => simpa using t.kp_em
       | k_kPrime => simpa using t.k_kp
       | ePlus_eMinus => simpa using t.ep_em
       | eMinus_ePlus => simpa using t.em_ep⟩

@[simp]
theorem lift_ePlus {A : Type*} [Ring A] [Algebra R A] (t : RepTuple q A) :
    lift t (ePlus R q) = t.ep := by
  dsimp [lift, ePlus, mkAlgHom]
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

@[simp]
theorem lift_eMinus {A : Type*} [Ring A] [Algebra R A] (t : RepTuple q A) :
    lift t (eMinus R q) = t.em := by
  dsimp [lift, eMinus, mkAlgHom]
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

@[simp]
theorem lift_kGen {A : Type*} [Ring A] [Algebra R A] (t : RepTuple q A) :
    lift t (kGen R q) = t.k := by
  dsimp [lift, kGen, mkAlgHom]
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

@[simp]
theorem lift_kPrime {A : Type*} [Ring A] [Algebra R A] (t : RepTuple q A) :
    lift t (kPrime R q) = t.kp := by
  dsimp [lift, kPrime, mkAlgHom]
  rw [RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

/-- Extensionality for algebra homomorphisms out of $\mathcal{O}_q[\mathcal{K}, \mathcal{K}']$:
two homomorphisms agree iff they agree on the four generators. -/
theorem algHom_ext {A : Type*} [Ring A] [Algebra R A]
    {f g : GenQOscillator R q →ₐ[R] A}
    (hep : f (ePlus R q) = g (ePlus R q))
    (hem : f (eMinus R q) = g (eMinus R q))
    (hk : f (kGen R q) = g (kGen R q))
    (hkp : f (kPrime R q) = g (kPrime R q)) :
    f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext x
  cases x with
  | ePlus => exact hep
  | eMinus => exact hem
  | kGen => exact hk
  | kPrime => exact hkp

theorem kGen_mul_ePlus :
    kGen R q * ePlus R q = (q : R) • (ePlus R q * kGen R q) := by
  simpa [kGen, ePlus, mkAlgHom, map_mul, map_smul] using
    RingQuot.mkAlgHom_rel R (QOscRel.k_ePlus (R := R) (q := q))

theorem kGen_mul_eMinus :
    kGen R q * eMinus R q = ((q⁻¹ : Rˣ) : R) • (eMinus R q * kGen R q) := by
  simpa [kGen, eMinus, mkAlgHom, map_mul, map_smul] using
    RingQuot.mkAlgHom_rel R (QOscRel.k_eMinus (R := R) (q := q))

theorem kPrime_mul_ePlus :
    kPrime R q * ePlus R q = (q : R) • (ePlus R q * kPrime R q) := by
  simpa [kPrime, ePlus, mkAlgHom, map_mul, map_smul] using
    RingQuot.mkAlgHom_rel R (QOscRel.kPrime_ePlus (R := R) (q := q))

theorem kPrime_mul_eMinus :
    kPrime R q * eMinus R q = ((q⁻¹ : Rˣ) : R) • (eMinus R q * kPrime R q) := by
  simpa [kPrime, eMinus, mkAlgHom, map_mul, map_smul] using
    RingQuot.mkAlgHom_rel R (QOscRel.kPrime_eMinus (R := R) (q := q))

theorem kGen_mul_kPrime :
    kGen R q * kPrime R q = kPrime R q * kGen R q := by
  simpa [kGen, kPrime, mkAlgHom, map_mul] using
    RingQuot.mkAlgHom_rel R (QOscRel.k_kPrime (R := R) (q := q))

theorem ePlus_mul_eMinus :
    ePlus R q * eMinus R q = 1 - ((q⁻¹ : Rˣ) : R) • (kGen R q * kPrime R q) := by
  simpa [ePlus, eMinus, kGen, kPrime, mkAlgHom, map_mul, map_sub, map_one, map_smul] using
    RingQuot.mkAlgHom_rel R (QOscRel.ePlus_eMinus (R := R) (q := q))

theorem eMinus_mul_ePlus :
    eMinus R q * ePlus R q = 1 - (q : R) • (kGen R q * kPrime R q) := by
  simpa [ePlus, eMinus, kGen, kPrime, mkAlgHom, map_mul, map_sub, map_one, map_smul] using
    RingQuot.mkAlgHom_rel R (QOscRel.eMinus_ePlus (R := R) (q := q))

/-- The standard $q$-oscillator relation $q \mathcal{E}^+\mathcal{E}^- - q^{-1}\mathcal{E}^-
\mathcal{E}^+ = q - q^{-1}$ (Section 2.1, eq. 2.2). -/
theorem std_qOsc_rel :
    (q : R) • (ePlus R q * eMinus R q) - ((q⁻¹ : Rˣ) : R) • (eMinus R q * ePlus R q) =
      ((q : R) - ((q⁻¹ : Rˣ) : R)) • (1 : GenQOscillator R q) := by
  rw [ePlus_mul_eMinus, eMinus_mul_ePlus, smul_sub, smul_sub, smul_smul, smul_smul]
  have h1 : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast q.mul_inv
  have h2 : ((q⁻¹ : Rˣ) : R) * (q : R) = 1 := by exact_mod_cast q.inv_mul
  rw [h1, h2, one_smul, sub_smul]
  abel

/-- The product $\mathcal{K}\mathcal{K}' = q(1 - \mathcal{E}^+\mathcal{E}^-)$
(Section 2.1, eq. 2.3). -/
theorem kGen_mul_kPrime_eq :
    kGen R q * kPrime R q = (q : R) • (1 - ePlus R q * eMinus R q) := by
  rw [ePlus_mul_eMinus, sub_sub_cancel, smul_smul]
  have h1 : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := by exact_mod_cast q.mul_inv
  rw [h1, one_smul]

end

/-- The standard $q$-oscillator subalgebra $\mathcal{O}_q \subset \mathcal{O}_q[\mathcal{K},
\mathcal{K}']$ generated by $\mathcal{E}^+$ and $\mathcal{E}^-$ (Section 2.1, eq. 2.2). -/
def stdSubalgebra (R : Type*) [CommRing R] (q : Rˣ) : Subalgebra R (GenQOscillator R q) :=
  Algebra.adjoin R {ePlus R q, eMinus R q}

theorem kGen_mul_kPrime_mem_stdSubalgebra {R : Type*} [CommRing R] {q : Rˣ} :
    kGen R q * kPrime R q ∈ stdSubalgebra R q := by
  rw [kGen_mul_kPrime_eq]
  apply Subalgebra.smul_mem
  apply Subalgebra.sub_mem _ (Subalgebra.one_mem _)
  exact Subalgebra.mul_mem _
    (Algebra.subset_adjoin (by simp))
    (Algebra.subset_adjoin (by simp))

/-- The $2 \times 2$ $L$-matrix (Section 2.1, eq. `L`):
$$L = \begin{pmatrix} \mathcal{E}^- & -\mathcal{K} \\ \mathcal{K}' & \mathcal{E}^+ \end{pmatrix}.$$
-/
def lMatrix (R : Type*) [CommRing R] (q : Rˣ) :
    Matrix (Fin 2) (Fin 2) (GenQOscillator R q) :=
  !![eMinus R q, -kGen R q; kPrime R q, ePlus R q]

theorem lMatrix_def (R : Type*) [CommRing R] (q : Rˣ) :
    lMatrix R q = !![eMinus R q, -kGen R q; kPrime R q, ePlus R q] := by rfl

/-- The spectral-parameter $L$-operator $L(\lambda)$ (Section 2.3, eq. `Lop`). -/
def lMatrixParam {R : Type*} [CommRing R] (q : Rˣ) (lam : Rˣ) :
    Matrix (Fin 2) (Fin 2) (GenQOscillator R q) :=
  !![eMinus R q, -(((lam⁻¹ : Rˣ) : R) • kGen R q);
    (lam : R) • kPrime R q, ePlus R q]

theorem lMatrixParam_def {R : Type*} [CommRing R] (q : Rˣ) (lam : Rˣ) :
    lMatrixParam q lam =
      !![eMinus R q, -(((lam⁻¹ : Rˣ) : R) • kGen R q);
        (lam : R) • kPrime R q, ePlus R q] := by rfl

/-- The six-vertex $R$-matrix $R(\lambda, \mu)$ indexed by `Fin 2 × Fin 2`
(Section 2.3, eq. 2.13). -/
def sixVertexR {K : Type*} [Field K] (q lam mu : K) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  fun i j =>
    match i, j with
    | (0, 0), (0, 0) => qBracket (q * mu / lam)
    | (1, 1), (1, 1) => qBracket (q * mu / lam)
    | (0, 1), (0, 1) => qBracket (mu / lam)
    | (1, 0), (1, 0) => qBracket (mu / lam)
    | (0, 1), (1, 0) => qBracket q
    | (1, 0), (0, 1) => qBracket q
    | _, _ => 0

theorem sixVertexR_apply {K : Type*} [Field K] (q lam mu : K) (i j : Fin 2 × Fin 2) :
    sixVertexR q lam mu i j =
      match i, j with
      | (0, 0), (0, 0) => qBracket (q * mu / lam)
      | (1, 1), (1, 1) => qBracket (q * mu / lam)
      | (0, 1), (0, 1) => qBracket (mu / lam)
      | (1, 0), (1, 0) => qBracket (mu / lam)
      | (0, 1), (1, 0) => qBracket q
      | (1, 0), (0, 1) => qBracket q
      | _, _ => 0 := by rfl

end GenQOscillator

/-! ### Theta functions, normalisation constants, $\mathsf{P}_n$, and $\chi$ (Appendices A–C) -/

/-- Jacobi theta function $\theta_4(u; q) = (q^{1/2} u, q^{1/2} u^{-1}, q; q)_\infty$
with explicit square root `qh` satisfying `qh^2 = q` (Appendix A, eq. `ATTH`). -/
noncomputable def theta4 (qh u : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (qh * u) (qh ^ 2) *
  TauCeti.qPochhammerInf (qh * u⁻¹) (qh ^ 2) *
  TauCeti.qPochhammerInf (qh ^ 2) (qh ^ 2)

theorem theta4_def (qh u : ℂ) :
    theta4 qh u =
      TauCeti.qPochhammerInf (qh * u) (qh ^ 2) *
      TauCeti.qPochhammerInf (qh * u⁻¹) (qh ^ 2) *
      TauCeti.qPochhammerInf (qh ^ 2) (qh ^ 2) := by rfl

/-- Jacobi theta function $\theta_3(u) = \theta_4(-u)$ (Appendix A, eq. `ATTH`). -/
noncomputable def theta3 (qh u : ℂ) : ℂ :=
  theta4 qh (-u)

theorem theta3_def (qh u : ℂ) : theta3 qh u = theta4 qh (-u) := by rfl

/-- Doubled-base theta function $\Theta_4(u; q) = (q u, q u^{-1}, q^2; q^2)_\infty$
(Appendix A, eq. `ATTH`). -/
noncomputable def bigTheta4 (q u : ℂ) : ℂ :=
  TauCeti.qPochhammerInf (q * u) (q ^ 2) *
  TauCeti.qPochhammerInf (q * u⁻¹) (q ^ 2) *
  TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)

theorem bigTheta4_def (q u : ℂ) :
    bigTheta4 q u =
      TauCeti.qPochhammerInf (q * u) (q ^ 2) *
      TauCeti.qPochhammerInf (q * u⁻¹) (q ^ 2) *
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by rfl

/-- Doubled-base theta function $\Theta_3(u) = \Theta_4(-u)$ (Appendix A, eq. `ATTH`). -/
noncomputable def bigTheta3 (q u : ℂ) : ℂ :=
  bigTheta4 q (-u)

theorem bigTheta3_def (q u : ℂ) : bigTheta3 q u = bigTheta4 q (-u) := by rfl

/-- Odd Jacobi theta function $\mathsf{H}(u; q) = u^{-1}(u^2, q^2 u^{-2}, q^2; q^2)_\infty$
(Appendix A, eq. `ATTH`). -/
noncomputable def thetaH (q u : ℂ) : ℂ :=
  u⁻¹ * TauCeti.qPochhammerInf (u ^ 2) (q ^ 2) *
  TauCeti.qPochhammerInf (q ^ 2 * u⁻¹ ^ 2) (q ^ 2) *
  TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)

theorem thetaH_def (q u : ℂ) :
    thetaH q u =
      u⁻¹ * TauCeti.qPochhammerInf (u ^ 2) (q ^ 2) *
      TauCeti.qPochhammerInf (q ^ 2 * u⁻¹ ^ 2) (q ^ 2) *
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by rfl

/-- The theta constant $\Theta_4 = \Theta_4(1; q) = (q, q, q^2; q^2)_\infty$
(Appendix A, eq. `AT4`). -/
noncomputable def bigTheta4Const (q : ℂ) : ℂ :=
  bigTheta4 q 1

theorem bigTheta4Const_def (q : ℂ) : bigTheta4Const q = bigTheta4 q 1 := by rfl

/-- Fock-space normalisation constant $N_F = -q^{-1/2} \Theta_4$ (Section 4.2, eq. `NT4`). -/
noncomputable def normFock (qh : ℂ) : ℂ :=
  -qh⁻¹ * bigTheta4Const (qh ^ 2)

theorem normFock_def (qh : ℂ) : normFock qh = -qh⁻¹ * bigTheta4Const (qh ^ 2) := by rfl

/-- Co-product normalisation constant $M_F = -q^{-1/2}(q; q)_\infty$ (Section 4.2.1, eq. `F-M`). -/
noncomputable def normMF (qh : ℂ) : ℂ :=
  -qh⁻¹ * TauCeti.qPochhammerInf (qh ^ 2) (qh ^ 2)

theorem normMF_def (qh : ℂ) :
    normMF qh = -qh⁻¹ * TauCeti.qPochhammerInf (qh ^ 2) (qh ^ 2) := by rfl

/-- The polynomials $\mathsf{P}_n(\xi)$ (Appendix B, eq. `A1`):
$$\mathsf{P}_n(\xi) = \sum_{k=0}^n \xi^{2k-n} q^{-2k(n-k)} \binom{n}{k}_{q^2}.$$ -/
def polyP {K : Type*} [Field K] (q : K) (n : ℕ) (xi : K) : K :=
  ∑ k ∈ Finset.range (n + 1),
    xi ^ ((2 * k : ℤ) - (n : ℤ)) * q ^ (-(2 * (k * (n - k)) : ℤ)) * QAnalogue.qBinom (q ^ 2) n k

theorem polyP_def {K : Type*} [Field K] (q : K) (n : ℕ) (xi : K) :
    polyP q n xi =
      ∑ k ∈ Finset.range (n + 1),
        xi ^ ((2 * k : ℤ) - (n : ℤ)) * q ^ (-(2 * (k * (n - k)) : ℤ)) *
          QAnalogue.qBinom (q ^ 2) n k := by rfl

/-- The $n$-th summand of the function $\chi(u, z; q)$ (Appendix C, eq. `Bchi`). -/
noncomputable def chiTerm (q u z : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n * (n + 1)) *
    (TauCeti.qPochhammer z (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) * u ^ (2 * n)

theorem chiTerm_def (q u z : ℂ) (n : ℕ) :
    chiTerm q u z n =
      (-1 : ℂ) ^ n * q ^ (n * (n + 1)) *
        (TauCeti.qPochhammer z (q ^ 2) n / TauCeti.qPochhammer (q ^ 2) (q ^ 2) n) *
        u ^ (2 * n) := by rfl

/-- The function $\chi(u, z; q)$ generalizing $\mathsf{P}_m(u)$ (Appendix C, eq. `Bchi`):
$$\chi(u, z; q) = \sum_{n=0}^\infty (-1)^n q^{n(n+1)} \frac{(z; q^2)_n}{(q^2; q^2)_n} u^{2n}.$$ -/
noncomputable def chiFn (q u z : ℂ) : ℂ :=
  ∑' n : ℕ, chiTerm q u z n

theorem chiFn_def (q u z : ℂ) : chiFn q u z = ∑' n : ℕ, chiTerm q u z n := by rfl

end Papers.arxiv_2508_12537
