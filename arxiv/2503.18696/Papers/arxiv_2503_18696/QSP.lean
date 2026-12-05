module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Quantum Advantage in
   Testing (Local) Convexity and Monotonicity of Function", arXiv:2503.18696,
   https://arxiv.org/abs/2503.18696. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2503_18696.FejerRiesz
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Signal Processing (`arXiv:2503.18696`)

Self-contained, unconditional proof under standard Lean axioms of Quantum Signal Processing
(Gilyén–Su–Low–Wiebe 2019, Theorems 3–5), serving as the algebraic engine for Lemma 1
(`lemma: theorem56`, `main.tex:143-154`) and Lemma 12 (`lemma: amp_amp`, `main.tex:324-340`):

## Main definitions

* `Papers.«arxiv-2503.18696».qspSignal`: signal unitary `W(x) = [[x, i√(1-x²)], [i√(1-x²), x]]`.
* `Papers.«arxiv-2503.18696».qspReflect`: reflection unitary
  `R(x) = [[x, √(1-x²)], [√(1-x²), -x]]`.
* `Papers.«arxiv-2503.18696».qspPhase`: Z-rotation `e^{iφZ} = diag(e^{iφ}, e^{-iφ})`.
* `Papers.«arxiv-2503.18696».qspReflectProd`, `Papers.«arxiv-2503.18696».qspReflectAlt`:
  alternating phase-reflection products matching GSLW19 Definition 15 (`main.tex:337`).

## Main results

* `exists_qspSignalProd`: inductive `SU(2)` QSP phase decomposition (GSLW19 Theorem 3).
* `exists_qspReflectProd_real` and `exists_qspReflectAlt_real`: reflection-convention QSP for
  arbitrary definite-parity real polynomials bounded by `1` on `[-1, 1]`.
-/

public section

namespace Papers.arxiv_2503_18696

open Matrix Polynomial Complex Finset
open scoped Real

/-! ### 2×2 QSP matrices and reflection-convention conversions -/

/-- The QSP signal matrix `W(x) = [[x, i√(1 - x²)], [i√(1 - x²), x]]`. -/
noncomputable def qspSignal (x : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦ match b, c with
    | false, false => (x : ℂ)
    | false, true  => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)
    | true,  false => Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)
    | true,  true  => (x : ℂ)

/-- The QSP reflection matrix `R(x) = [[x, √(1 - x²)], [√(1 - x²), -x]]`. -/
noncomputable def qspReflect (x : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦ match b, c with
    | false, false => (x : ℂ)
    | false, true  => (Real.sqrt (1 - x ^ 2) : ℂ)
    | true,  false => (Real.sqrt (1 - x ^ 2) : ℂ)
    | true,  true  => -(x : ℂ)

/-- The QSP phase rotation `e^{iφZ} = diag(e^{iφ}, e^{-iφ})`. -/
noncomputable def qspPhase (φ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦ match b, c with
    | false, false => Complex.exp (Complex.I * (φ : ℂ))
    | false, true  => 0
    | true,  false => 0
    | true,  true  => Complex.exp (-Complex.I * (φ : ℂ))

/-- Signal-convention QSP product `e^{iφ₀Z} ∏_{j=1}^d (W(x) e^{iφ_j Z})` (ordered right-to-left
in the list so peeling the rightmost phase is `cons`). -/
noncomputable def qspSignalProd (φ₀ : ℝ) : List ℝ → ℝ → Matrix Bool Bool ℂ
  | [], _ => qspPhase φ₀
  | φ :: rest, x => qspSignalProd φ₀ rest x * qspSignal x * qspPhase φ

/-- Reflection-convention QSP product `e^{iψ₀Z} ∏_{j=1}^d (R(x) e^{iψ_j Z})`. -/
noncomputable def qspReflectProd (ψ₀ : ℝ) : List ℝ → ℝ → Matrix Bool Bool ℂ
  | [], _ => qspPhase ψ₀
  | ψ :: rest, x => qspReflectProd ψ₀ rest x * qspReflect x * qspPhase ψ

/-- Alternating phase-reflection product `∏_{j=1}^d (e^{iφ_j Z} R(x))` with `d` phases and `d`
uses of `R(x)` (matching GSLW19 Definition 15, `main.tex:337`). -/
noncomputable def qspReflectAlt : List ℝ → ℝ → Matrix Bool Bool ℂ
  | [], _ => 1
  | φ :: rest, x => qspPhase φ * qspReflect x * qspReflectAlt rest x

theorem qspReflect_false_false (x : ℝ) : qspReflect x false false = (x : ℂ) := by rfl
theorem qspReflect_false_true (x : ℝ) :
    qspReflect x false true = (Real.sqrt (1 - x ^ 2) : ℂ) := by rfl
theorem qspReflect_true_false (x : ℝ) :
    qspReflect x true false = (Real.sqrt (1 - x ^ 2) : ℂ) := by rfl
theorem qspReflect_true_true (x : ℝ) : qspReflect x true true = -(x : ℂ) := by rfl

theorem qspPhase_false_false (φ : ℝ) :
    qspPhase φ false false = Complex.exp (Complex.I * (φ : ℂ)) := by rfl
theorem qspPhase_false_true (φ : ℝ) : qspPhase φ false true = 0 := by rfl
theorem qspPhase_true_false (φ : ℝ) : qspPhase φ true false = 0 := by rfl
theorem qspPhase_true_true (φ : ℝ) :
    qspPhase φ true true = Complex.exp (-Complex.I * (φ : ℂ)) := by rfl

theorem qspReflectAlt_nil (x : ℝ) : qspReflectAlt [] x = 1 := by rfl
theorem qspReflectAlt_cons (φ : ℝ) (rest : List ℝ) (x : ℝ) :
    qspReflectAlt (φ :: rest) x = qspPhase φ * qspReflect x * qspReflectAlt rest x := by rfl

theorem qspPhase_zero : qspPhase 0 = 1 := by
  ext b c; cases b <;> cases c <;> simp [qspPhase]

theorem qspPhase_add (φ ψ : ℝ) : qspPhase φ * qspPhase ψ = qspPhase (φ + ψ) := by
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, qspPhase, Matrix.of_apply, mul_zero, zero_mul,
      add_zero, zero_add, ← Complex.exp_add, Complex.ofReal_add]
  · congr 1; ring
  · congr 1; ring

theorem qspSignal_mul_phase_pi_div_two_sq {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    qspSignal x * qspPhase (π / 2) * qspSignal x * qspPhase (-(π / 2)) = 1 := by
  have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) =
      ((1 - x ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1x]
  have hexp_pos : Complex.exp (Complex.I * ((π / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp
  have hexp_neg : Complex.exp (-Complex.I * ((π / 2 : ℝ) : ℂ)) = -Complex.I := by
    have : -Complex.I * ((π / 2 : ℝ) : ℂ) = -(((π / 2 : ℝ) : ℂ) * Complex.I) := by ring
    rw [this, Complex.exp_neg, ← mul_comm Complex.I, hexp_pos]
    simp
  have hexp_n1 : Complex.exp (Complex.I * ((-(π / 2) : ℝ) : ℂ)) = -Complex.I := by
    have : Complex.I * ((-(π / 2) : ℝ) : ℂ) = -Complex.I * ((π / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, hexp_neg]
  have hexp_n2 : Complex.exp (-Complex.I * ((-(π / 2) : ℝ) : ℂ)) = Complex.I := by
    have : -Complex.I * ((-(π / 2) : ℝ) : ℂ) = Complex.I * ((π / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, hexp_pos]
  have hsq2 : (Real.sqrt (1 - x ^ 2) : ℂ) ^ 2 = ((1 - x ^ 2 : ℝ) : ℂ) := by rw [sq, hsq]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, qspSignal, qspPhase, Matrix.of_apply,
      Matrix.one_apply, hexp_pos, hexp_neg, hexp_n1, hexp_n2]
  · ring_nf; simp only [Complex.I_sq, hsq2]; push_cast; ring
  · simp; ring
  · simp; ring
  · ring_nf; simp only [Complex.I_sq, hsq2]; push_cast; ring

theorem qspSignal_eq_I_smul_reflect (x : ℝ) :
    qspSignal x = Complex.I • (qspPhase (-(π / 4)) * qspReflect x * qspPhase (-(π / 4))) := by
  have hexp1 : Complex.exp (-Complex.I * ((π / 4 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((π / 4 : ℝ) : ℂ)) = -Complex.I := by
    rw [← Complex.exp_add]
    have h1 : -Complex.I * ((π / 4 : ℝ) : ℂ) + -Complex.I * ((π / 4 : ℝ) : ℂ) =
        -(((π / 2 : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [h1, Complex.exp_neg, Complex.exp_mul_I]
    simp
  have hexp2 : Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) = Complex.I := by
    rw [← Complex.exp_add]
    have h1 : Complex.I * ((π / 4 : ℝ) : ℂ) + Complex.I * ((π / 4 : ℝ) : ℂ) =
        ((π / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_mul_I]
    simp
  have hexp12 : Complex.exp (-Complex.I * ((π / 4 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp21 : Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((π / 4 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hcast1 : Complex.I * ((-(π / 4) : ℝ) : ℂ) = -Complex.I * ((π / 4 : ℝ) : ℂ) := by
    push_cast; ring
  have hcast2 : -Complex.I * ((-(π / 4) : ℝ) : ℂ) = Complex.I * ((π / 4 : ℝ) : ℂ) := by
    push_cast; ring
  ext b c
  cases b <;> cases c <;>
    simp only [qspSignal, qspPhase, qspReflect, Matrix.smul_apply, Matrix.mul_apply,
      Fintype.sum_bool, Matrix.of_apply, smul_eq_mul, hcast1, hcast2, mul_zero, zero_mul,
      add_zero, zero_add]
  · calc
      (x : ℂ) = Complex.I * ((x : ℂ) * (-Complex.I)) := by ring_nf; simp
      _ = Complex.I * ((x : ℂ) * (Complex.exp (-Complex.I * ((π / 4 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * ((π / 4 : ℝ) : ℂ)))) := by rw [hexp1]
      _ = _ := by ring
  · calc
      Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) =
          Complex.I * ((Real.sqrt (1 - x ^ 2) : ℂ) * 1) := by ring
      _ = Complex.I * ((Real.sqrt (1 - x ^ 2) : ℂ) *
          (Complex.exp (-Complex.I * ((π / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)))) := by rw [hexp12]
      _ = _ := by ring
  · calc
      Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) =
          Complex.I * ((Real.sqrt (1 - x ^ 2) : ℂ) * 1) := by ring
      _ = Complex.I * ((Real.sqrt (1 - x ^ 2) : ℂ) *
          (Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((π / 4 : ℝ) : ℂ)))) := by rw [hexp21]
      _ = _ := by ring
  · calc
      (x : ℂ) = Complex.I * ((-(x : ℂ)) * Complex.I) := by ring_nf; simp
      _ = Complex.I * ((-(x : ℂ)) * (Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((π / 4 : ℝ) : ℂ)))) := by rw [hexp2]
      _ = _ := by ring

theorem exists_qspReflectProd_of_qspSignalProd (φ₀ : ℝ) (Φ : List ℝ) :
    ∃ (ψ₀ : ℝ) (Ψ : List ℝ), Ψ.length = Φ.length ∧
      ∀ x : ℝ, qspSignalProd φ₀ Φ x = (Complex.I ^ Φ.length) • qspReflectProd ψ₀ Ψ x := by
  induction Φ generalizing φ₀ with
  | nil =>
    exact ⟨φ₀, [], rfl, fun _ ↦ by simp [qspSignalProd, qspReflectProd]⟩
  | cons φ rest ih =>
    obtain ⟨ψ₀, Ψ, hlen, hrec⟩ := ih φ₀
    cases Ψ with
    | nil =>
      refine ⟨ψ₀ - π / 4, [φ - π / 4], by simp [hlen], fun x ↦ ?_⟩
      simp only [qspSignalProd, qspReflectProd, List.length_cons, hrec x]
      have hlen0 : rest.length = 0 := by simpa using hlen.symm
      rw [hlen0, qspSignal_eq_I_smul_reflect x]
      simp only [pow_zero, one_smul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      · simp
      · calc
          qspPhase ψ₀ * (qspPhase (-(π / 4)) * qspReflect x * qspPhase (-(π / 4))) * qspPhase φ
              = (qspPhase ψ₀ * qspPhase (-(π / 4))) * qspReflect x *
                  (qspPhase (-(π / 4)) * qspPhase φ) := by simp only [Matrix.mul_assoc]
          _ = qspPhase (ψ₀ - π / 4) * qspReflect x * qspPhase (φ - π / 4) := by
              rw [qspPhase_add, qspPhase_add]; ring_nf
    | cons ψ_prev Ψ_tail =>
      refine ⟨ψ₀, (φ - π / 4) :: (ψ_prev - π / 4) :: Ψ_tail, by simpa using hlen, fun x ↦ ?_⟩
      simp only [qspSignalProd, qspReflectProd, List.length_cons, hrec x,
        qspSignal_eq_I_smul_reflect x]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']
      congr 1
      have hassoc :
          (qspReflectProd ψ₀ Ψ_tail x * qspReflect x * qspPhase ψ_prev) *
            (qspPhase (-(π / 4)) * qspReflect x * qspPhase (-(π / 4))) * qspPhase φ =
          (qspReflectProd ψ₀ Ψ_tail x * qspReflect x * (qspPhase ψ_prev * qspPhase (-(π / 4)))) *
            qspReflect x * (qspPhase (-(π / 4)) * qspPhase φ) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, qspPhase_add, qspPhase_add]
      ring_nf

/-- Converting `qspReflectProd ψ₀ Ψ` (for nonempty `Ψ`) to an alternating sequence `qspReflectAlt`
of the exact same length `Ψ.length` without changing the `(false, false)` entry, via conjugation
by `qspPhase ψ_last`. -/
theorem exists_qspReflectAlt_of_qspReflectProd (ψ₀ : ℝ) (Ψ : List ℝ) (hΨ : Ψ ≠ []) :
    ∃ Φ : List ℝ, Φ.length = Ψ.length ∧
      ∀ x : ℝ, (qspReflectAlt Φ x) false false = (qspReflectProd ψ₀ Ψ x) false false := by
  have hconj : ∀ (α : ℝ) (M : Matrix Bool Bool ℂ),
      (qspPhase α * M * qspPhase (-α)) false false = M false false := by
    intro α M
    simp only [Matrix.mul_apply, Fintype.sum_bool, qspPhase, Matrix.of_apply, mul_zero, zero_mul,
      zero_add]
    have hmul : Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((-α : ℝ) : ℂ)) =
      1 := by
      rw [← Complex.exp_add]; push_cast; simp
    calc
      Complex.exp (Complex.I * (α : ℂ)) * M false false *
          Complex.exp (Complex.I * ((-α : ℝ) : ℂ))
          = (Complex.exp (Complex.I * (α : ℂ)) * Complex.exp (Complex.I * ((-α : ℝ) : ℂ))) *
            M false false := by ring
      _ = M false false := by rw [hmul, one_mul]
  -- Helper: `qspReflectProd a (0 :: rest) x = qspReflectAlt (a :: rest.reverse) x`
  have hrel : ∀ (a : ℝ) (L : List ℝ) (x : ℝ),
      qspReflectProd a (0 :: L) x = qspReflectAlt (a :: L.reverse) x := by
    intro a L x
    -- Prove by induction on L: `qspReflectProd a L x = qspReflectAlt (a :: L.reverse) x * ...`?
    -- Actually prove `qspReflectProd a L x * qspReflect x = qspReflectAlt (a :: L.reverse) x`!
    have hcore : ∀ (L : List ℝ),
        qspReflectProd a L x * qspReflect x = qspReflectAlt (a :: L.reverse) x := by
      intro L
      induction L with
      | nil =>
        simp [qspReflectProd, qspReflectAlt]
      | cons φ rest ih =>
        have hcons_app : a :: (φ :: rest).reverse = (a :: rest.reverse) ++ [φ] := by simp
        have halt_app : ∀ (L₁ L₂ : List ℝ),
            qspReflectAlt (L₁ ++ L₂) x = qspReflectAlt L₁ x * qspReflectAlt L₂ x := by
          intro L₁ L₂
          induction L₁ with
          | nil => simp [qspReflectAlt]
          | cons b bs ih1 =>
            simp only [List.cons_append, qspReflectAlt, ih1, Matrix.mul_assoc]
        rw [hcons_app, halt_app, ← ih]
        simp [qspReflectProd, qspReflectAlt, Matrix.mul_assoc]
    simp only [qspReflectProd, qspPhase_zero, Matrix.mul_one]
    exact hcore L
  cases Ψ with
  | nil => exact absurd rfl hΨ
  | cons ψ_last rest =>
    refine ⟨(ψ₀ + ψ_last) :: rest.reverse, by simp, fun x ↦ ?_⟩
    rw [← hrel, ← hconj ψ_last (qspReflectProd ψ₀ (ψ_last :: rest) x)]
    refine congr_arg (fun M : Matrix Bool Bool ℂ ↦ M false false) ?_
    -- Show `qspPhase ψ_last * qspReflectProd ψ₀ (ψ_last :: rest) x * qspPhase (-ψ_last) =
    -- qspReflectProd (ψ₀ + ψ_last) (0 :: rest) x`
    have hleft : ∀ (a b : ℝ) (L : List ℝ),
        qspPhase b * qspReflectProd a L x = qspReflectProd (a + b) L x := by
      intro a b L
      induction L with
      | nil =>
        simp only [qspReflectProd, qspPhase_add, add_comm]
      | cons φ rs ih =>
        simp only [qspReflectProd, ← Matrix.mul_assoc, ih]
    simp only [qspReflectProd, qspPhase_zero, Matrix.mul_one]
    symm
    calc
      qspPhase ψ_last * (qspReflectProd ψ₀ rest x * qspReflect x * qspPhase ψ_last) *
          qspPhase (-ψ_last)
          = (qspPhase ψ_last * qspReflectProd ψ₀ rest x) * qspReflect x *
              (qspPhase ψ_last * qspPhase (-ψ_last)) := by simp only [Matrix.mul_assoc]
      _ = qspReflectProd (ψ₀ + ψ_last) rest x * qspReflect x * qspPhase 0 := by
          rw [hleft, qspPhase_add, add_neg_cancel]
      _ = qspReflectProd (ψ₀ + ψ_last) rest x * qspReflect x := by
          rw [qspPhase_zero, Matrix.mul_one]

/-- Complex-conjugation symmetry of `qspReflectProd` and `qspReflectAlt`: negating all phases
conjugates every entry (since `qspReflect x` is real). -/
theorem qspReflectProd_neg_apply (ψ₀ : ℝ) (Ψ : List ℝ) (x : ℝ) (b c : Bool) :
    (qspReflectProd (-ψ₀) (Ψ.map (-·)) x) b c = star ((qspReflectProd ψ₀ Ψ x) b c) := by
  have hphase : ∀ φ b' c', (qspPhase (-φ)) b' c' = star ((qspPhase φ) b' c') := by
    intro φ b' c'
    cases b' <;> cases c' <;>
      simp only [qspPhase, Matrix.of_apply, star_zero, Complex.star_def, ← Complex.exp_conj,
        map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    · congr 1; ring
    · congr 1; ring
  have hrefl : ∀ b' c', (qspReflect x) b' c' = star ((qspReflect x) b' c') := by
    intro b' c'
    cases b' <;> cases c' <;> simp [qspReflect]
  induction Ψ generalizing b c with
  | nil => exact hphase ψ₀ b c
  | cons ψ rest ih =>
    simp only [List.map_cons, qspReflectProd, Matrix.mul_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hphase ψ k c]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih b j, ← hrefl j k]

theorem qspReflectAlt_neg_apply (Φ : List ℝ) (x : ℝ) (b c : Bool) :
    (qspReflectAlt (Φ.map (-·)) x) b c = star ((qspReflectAlt Φ x) b c) := by
  have hphase : ∀ φ b' c', (qspPhase (-φ)) b' c' = star ((qspPhase φ) b' c') := by
    intro φ b' c'
    cases b' <;> cases c' <;>
      simp only [qspPhase, Matrix.of_apply, star_zero, Complex.star_def, ← Complex.exp_conj,
        map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    · congr 1; ring
    · congr 1; ring
  have hrefl : ∀ b' c', (qspReflect x) b' c' = star ((qspReflect x) b' c') := by
    intro b' c'
    cases b' <;> cases c' <;> simp [qspReflect]
  induction Φ generalizing b c with
  | nil =>
    cases b <;> cases c <;> simp [qspReflectAlt]
  | cons φ rest ih =>
    simp only [List.map_cons, qspReflectAlt, Matrix.mul_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ih k c]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hphase φ b j, ← hrefl j k]

/-! ### Part 2: Inductive QSP Phase Decomposition (GSLW19 Theorem 3) -/

/-- The `2 × 2` QSP polynomial matrix `[[P(x), i Q(x) √(1-x²)], [i Q*(x) √(1-x²), P*(x)]]`
evaluated at `x ∈ ℝ`. -/
noncomputable def qspPolyMatrix (P Q : ℂ[X]) (x : ℝ) : Matrix Bool Bool ℂ :=
  let s : ℂ := (Real.sqrt (1 - x ^ 2) : ℂ)
  Matrix.of fun b c ↦ match b, c with
    | false, false => P.eval (x : ℂ)
    | false, true  => Complex.I * Q.eval (x : ℂ) * s
    | true,  false => Complex.I * (Q.map (starRingEnd ℂ)).eval (x : ℂ) * s
    | true,  true  => (P.map (starRingEnd ℂ)).eval (x : ℂ)

private theorem eval_map_conj_real (P : ℂ[X]) (x : ℝ) :
    (P.map (starRingEnd ℂ)).eval (x : ℂ) = star (P.eval (x : ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial n a => simp


private theorem qsp_norm_poly_identity (P Q : ℂ[X])
    (hnorm : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 →
      ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) :
    P * P.map (starRingEnd ℂ) + (1 - X ^ 2) * (Q * Q.map (starRingEnd ℂ)) = 1 := by
  rw [← sub_eq_zero]
  refine poly_eq_zero_of_eval_Icc _ fun x hx ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, eval_map_conj_real]
  have hP : P.eval (x : ℂ) * star (P.eval (x : ℂ)) = ((‖P.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']; norm_cast
  have hQ : Q.eval (x : ℂ) * star (Q.eval (x : ℂ)) = ((‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']; norm_cast
  rw [hP, hQ]
  have h1 := hnorm x hx
  have h1c : ((‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast h1
  push_cast at h1c ⊢
  rw [h1c, sub_self]

private theorem qsp_leading_norm_eq {d : ℕ} (hd : 1 ≤ d) {P Q : ℂ[X]}
    (hP : HasParityDegree d P) (hQ : HasStrictParityDegree d Q)
    (hnorm : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 →
      ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) :
    ‖P.coeff d‖ = ‖Q.coeff (d - 1)‖ := by
  have hid := qsp_norm_poly_identity P Q hnorm
  have hcoeff := congr_arg (fun F : ℂ[X] ↦ F.coeff (2 * d)) hid
  have h1_zero : (1 : ℂ[X]).coeff (2 * d) = 0 := by
    simp [Polynomial.coeff_one]; omega
  have hPP : (P * P.map (starRingEnd ℂ)).coeff (2 * d) = ((‖P.coeff d‖ ^ 2 : ℝ) : ℂ) := by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (d, d)]
    · simp only [Polynomial.coeff_map, Complex.mul_conj']; norm_cast
    · rintro ⟨a, b⟩ hab hne
      simp only [Finset.mem_antidiagonal] at hab
      have hne' : ¬ (a = d ∧ b = d) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
      by_cases ha : d < a
      · simp [hP.coeff_eq_zero_of_gt ha]
      · have hb : d < b := by omega
        simp [Polynomial.coeff_map, hP.coeff_eq_zero_of_gt hb]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  have hQQ_deg : ∀ k, (Q * Q.map (starRingEnd ℂ)).coeff k ≠ 0 → k ≤ 2 * (d - 1) := by
    intro k hk
    rw [Polynomial.coeff_mul] at hk
    obtain ⟨⟨a, b⟩, hab, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    simp only [Finset.mem_antidiagonal] at hab
    have ha : Q.coeff a ≠ 0 := left_ne_zero_of_mul hterm
    have hb : Q.coeff b ≠ 0 := by
      have := right_ne_zero_of_mul hterm
      simpa [Polynomial.coeff_map] using this
    have ha' := (hQ a ha).2
    have hb' := (hQ b hb).2
    omega
  have hQQ_top : (Q * Q.map (starRingEnd ℂ)).coeff (2 * (d - 1)) =
      ((‖Q.coeff (d - 1)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (d - 1, d - 1)]
    · simp only [Polynomial.coeff_map, Complex.mul_conj']; norm_cast
    · rintro ⟨a, b⟩ hab hne
      simp only [Finset.mem_antidiagonal] at hab
      have hne' : ¬ (a = d - 1 ∧ b = d - 1) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
      by_cases ha : d - 1 < a
      · simp [hQ.coeff_eq_zero_of_ge (by omega : d ≤ a)]
      · have hb : d - 1 < b := by omega
        simp [Polynomial.coeff_map, hQ.coeff_eq_zero_of_ge (by omega : d ≤ b)]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) h
  have hX2QQ : ((1 - X ^ 2) * (Q * Q.map (starRingEnd ℂ))).coeff (2 * d) =
      -((‖Q.coeff (d - 1)‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
    have hgt : ¬ (2 * d ≤ 2 * (d - 1)) := by omega
    have h0 : (Q * Q.map (starRingEnd ℂ)).coeff (2 * d) = 0 := by
      by_contra hne; exact hgt (hQQ_deg _ hne)
    have hge : 2 ≤ 2 * d := by omega
    have hsub : 2 * d - 2 = 2 * (d - 1) := by omega
    simp only [h0, zero_sub, hge, ↓reduceIte, hsub, hQQ_top]
  rw [Polynomial.coeff_add, hPP, hX2QQ, h1_zero] at hcoeff
  have hreal : ‖P.coeff d‖ ^ 2 - ‖Q.coeff (d - 1)‖ ^ 2 = 0 := by
    have hre := congr_arg Complex.re hcoeff
    simpa [← Complex.ofReal_pow, sub_eq_add_neg] using hre
  nlinarith [norm_nonneg (P.coeff d), norm_nonneg (Q.coeff (d - 1))]

/-- **Inductive QSP phase decomposition (GSLW19 Theorem 3)**: given `P, Q ∈ ℂ[X]` of parity-degrees
`d` and `< d` satisfying `‖P(x)‖² + (1 - x²) ‖Q(x)‖² = 1` on `[-1, 1]`, there exist `φ₀ ∈ ℝ` and
`Φ : List ℝ` of length `d` such that `qspSignalProd φ₀ Φ x = qspPolyMatrix P Q x` for all
`x ∈ [-1, 1]`. -/
theorem exists_qspSignalProd (d : ℕ) (P Q : ℂ[X])
    (hP : HasParityDegree d P) (hQ : HasStrictParityDegree d Q)
    (hnorm : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 →
      ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 = 1) :
    ∃ (φ₀ : ℝ) (Φ : List ℝ), Φ.length = d ∧
      ∀ x : ℝ, x ∈ Set.Icc (-1) 1 → qspSignalProd φ₀ Φ x = qspPolyMatrix P Q x := by
  induction d using Nat.strong_induction_on generalizing P Q with
  | ind d ih =>
    by_cases hd0 : d = 0
    · subst hd0
      have hQ0 : Q = 0 := hQ.eq_zero_of_zero
      have hPconst : P = Polynomial.C (P.coeff 0) := by
        ext k
        by_cases hk : k = 0
        · subst hk; simp
        · simp [Polynomial.coeff_C, hk, hP.coeff_eq_zero_of_gt (Nat.pos_of_ne_zero hk)]
      have hc_norm : ‖P.coeff 0‖ = 1 := by
        have h0 := hnorm 0 (by constructor <;> norm_num)
        rw [hPconst, hQ0] at h0
        simp only [Polynomial.eval_C, Polynomial.eval_zero, norm_zero, sq, mul_zero, add_zero] at h0
        nlinarith [norm_nonneg (P.coeff 0)]
      let φ₀ := Complex.arg (P.coeff 0)
      have hexp : Complex.exp (Complex.I * (φ₀ : ℂ)) = P.coeff 0 := by
        have h := Complex.norm_mul_exp_arg_mul_I (P.coeff 0)
        rw [hc_norm, Complex.ofReal_one, one_mul, mul_comm] at h
        exact h
      have hexp_neg : Complex.exp (-Complex.I * (φ₀ : ℂ)) = star (P.coeff 0) := by
        have h1 : -Complex.I * (φ₀ : ℂ) = star (Complex.I * (φ₀ : ℂ)) := by
          simp
        rw [h1, Complex.star_def, Complex.exp_conj, ← Complex.star_def, hexp]
      refine ⟨φ₀, [], rfl, fun x _ ↦ ?_⟩
      ext b c
      cases b <;> cases c <;>
        (simp only [qspSignalProd, qspPhase, qspPolyMatrix, Matrix.of_apply, hQ0, hexp, hexp_neg]
         try rw [hPconst]
         simp)
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hlead_eq := qsp_leading_norm_eq hd1 hP hQ hnorm
      by_cases hpd0 : P.coeff d = 0
      · have hqd0 : Q.coeff (d - 1) = 0 := by
          rw [← norm_eq_zero, ← hlead_eq, hpd0, norm_zero]
        -- Must have d ≥ 2 (if d = 1 then P = 0 and Q = 0, contradicting norm = 1)
        have hd2 : 2 ≤ d := by
          by_contra hlt
          have hd_eq1 : d = 1 := by omega
          subst hd_eq1
          have hP0 : P = 0 := by
            ext k
            by_cases hk1 : k = 1
            · subst hk1; exact hpd0
            · by_contra hne
              have hk := hP k hne
              omega
          have hQ0 : Q = 0 := by
            ext k
            by_cases hk0 : k = 0
            · subst hk0; exact hqd0
            · by_contra hne
              have hk := hQ k hne
              omega
          have h0 := hnorm 0 (by constructor <;> norm_num)
          simp [hP0, hQ0] at h0
        have hP' : HasParityDegree (d - 2) P := by
          intro k hk
          have h1 := hP k hk
          have hne_d : k ≠ d := fun h ↦ hk (h ▸ hpd0)
          exact ⟨by omega, by omega⟩
        have hQ' : HasStrictParityDegree (d - 2) Q := by
          intro k hk
          have h1 := hQ k hk
          have hne_dm1 : k ≠ d - 1 := fun h ↦ hk (h ▸ hqd0)
          exact ⟨by omega, by omega⟩
        obtain ⟨φ₀, Φ, hlen, hrec⟩ := ih (d - 2) (by omega) P Q hP' hQ' hnorm
        refine ⟨φ₀, (-(π / 2)) :: (π / 2) :: Φ, by simp [hlen]; omega, fun x hx ↦ ?_⟩
        simp only [qspSignalProd]
        calc
          qspSignalProd φ₀ Φ x * qspSignal x * qspPhase (π / 2) * qspSignal x *
              qspPhase (-(π / 2))
              = qspSignalProd φ₀ Φ x *
                  (qspSignal x * qspPhase (π / 2) * qspSignal x * qspPhase (-(π / 2))) := by
                simp only [Matrix.mul_assoc]
          _ = qspSignalProd φ₀ Φ x * 1 := by rw [qspSignal_mul_phase_pi_div_two_sq hx]
          _ = qspPolyMatrix P Q x := by rw [Matrix.mul_one]; exact hrec x hx
      · have hqd_ne : Q.coeff (d - 1) ≠ 0 := by
          intro h0
          apply hpd0
          rw [← norm_eq_zero, hlead_eq, h0, norm_zero]
        let z : ℂ := P.coeff d / Q.coeff (d - 1)
        have hz_norm : ‖z‖ = 1 := by
          rw [norm_div, hlead_eq, div_self (norm_ne_zero_iff.mpr hqd_ne)]
        let φ : ℝ := Complex.arg z / 2
        have hexp2φ : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) =
          z := by
          rw [← Complex.exp_add]
          have harg : Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) =
            (Complex.arg z : ℂ) * Complex.I := by
            simp only [φ, Complex.ofReal_div, Complex.ofReal_ofNat]; ring
          rw [harg]
          have h := Complex.norm_mul_exp_arg_mul_I z
          rwa [hz_norm, Complex.ofReal_one, one_mul] at h
        have hcancel : Complex.exp (-Complex.I * (φ : ℂ)) * P.coeff d =
            Complex.exp (Complex.I * (φ : ℂ)) * Q.coeff (d - 1) := by
          have hmul : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) =
            1 := by
            rw [← Complex.exp_add]; simp
          have h1 : P.coeff d = z * Q.coeff (d - 1) := (div_mul_cancel₀ _ hqd_ne).symm
          rw [h1, ← hexp2φ]
          calc
            Complex.exp (-Complex.I * (φ : ℂ)) *
                (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) *
                  Q.coeff (d - 1))
                = (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) *
                    (Complex.exp (Complex.I * (φ : ℂ)) * Q.coeff (d - 1)) := by ring
            _ = Complex.exp (Complex.I * (φ : ℂ)) * Q.coeff (d - 1) := by rw [hmul, one_mul]
        let ePos : ℂ := Complex.exp (Complex.I * (φ : ℂ))
        let eNeg : ℂ := Complex.exp (-Complex.I * (φ : ℂ))
        let P' : ℂ[X] := Polynomial.C eNeg * X * P + Polynomial.C ePos * (1 - X ^ 2) * Q
        let Q' : ℂ[X] := -(Polynomial.C eNeg * P) + Polynomial.C ePos * X * Q
        have hP'_coeff : ∀ k, P'.coeff k =
            (if k = 0 then 0 else eNeg * P.coeff (k - 1)) +
            ePos * Q.coeff k -
            (if 2 ≤ k then ePos * Q.coeff (k - 2) else 0) := by
          intro k
          simp only [P', Polynomial.coeff_add, Polynomial.coeff_C_mul,
            mul_sub, mul_one, sub_mul, Polynomial.coeff_sub, mul_assoc]
          have hX : (X * P).coeff k = if k = 0 then 0 else P.coeff (k - 1) := by
            cases k with
            | zero => simp
            | succ m => simp [Polynomial.coeff_X_mul]
          have hX2 : (X ^ 2 * Q).coeff k = if 2 ≤ k then Q.coeff (k - 2) else 0 := by
            rw [Polynomial.coeff_X_pow_mul']
          rw [hX, hX2]
          split_ifs <;> ring
        have hQ'_coeff : ∀ k, Q'.coeff k =
            -(eNeg * P.coeff k) + if k = 0 then 0 else ePos * Q.coeff (k - 1) := by
          intro k
          simp only [Q', Polynomial.coeff_add, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
            mul_assoc]
          have hX : (X * Q).coeff k = if k = 0 then 0 else Q.coeff (k - 1) := by
            cases k with
            | zero => simp
            | succ m => simp [Polynomial.coeff_X_mul]
          rw [hX]
          split_ifs <;> ring
        have hP' : HasParityDegree (d - 1) P' := by
          intro k hk
          rw [hP'_coeff] at hk
          -- First show parity: if k % 2 ≠ (d - 1) % 2 then all three terms vanish
          have hpar : k % 2 = (d - 1) % 2 := by
            by_contra hne
            apply hk
            have ht1 : (if k = 0 then (0 : ℂ) else eNeg * P.coeff (k - 1)) = 0 := by
              split_ifs with hk0
              · rfl
              · have : P.coeff (k - 1) = 0 := by
                  by_contra h0; have := (hP (k - 1) h0).1; omega
                simp [this]
            have ht2 : ePos * Q.coeff k = 0 := by
              have : Q.coeff k = 0 := by
                by_contra h0; have := (hQ k h0).1; omega
              simp [this]
            have ht3 : (if 2 ≤ k then ePos * Q.coeff (k - 2) else 0) = 0 := by
              split_ifs with hk2
              · have : Q.coeff (k - 2) = 0 := by
                  by_contra h0; have := (hQ (k - 2) h0).1; omega
                simp [this]
              · rfl
            rw [ht1, ht2, ht3]; ring
          -- Next show k ≤ d - 1
          have hdeg : k ≤ d - 1 := by
            by_contra hgt
            push Not at hgt
            -- Since k % 2 = (d - 1) % 2 and k > d - 1, either k = d + 1 or k ≥ d + 2
            by_cases hkd1 : k = d + 1
            · subst hkd1
              have hq1 : Q.coeff (d + 1) = 0 := hQ.coeff_eq_zero_of_ge (by omega)
              have hk2 : 2 ≤ d + 1 := by omega
              have hk0 : d + 1 ≠ 0 := by omega
              simp only [hk0, ↓reduceIte, hk2, hq1, mul_zero, add_zero, Nat.add_sub_cancel] at hk
              have hsub : d + 1 - 2 = d - 1 := by omega
              rw [hsub] at hk
              exact hk (sub_eq_zero.mpr hcancel)
            · have hge2 : d + 2 ≤ k := by omega
              have hp0 : P.coeff (k - 1) = 0 := hP.coeff_eq_zero_of_gt (by omega)
              have hq0 : Q.coeff k = 0 := hQ.coeff_eq_zero_of_ge (by omega)
              have hq2 : Q.coeff (k - 2) = 0 := hQ.coeff_eq_zero_of_ge (by omega)
              apply hk
              simp [hp0, hq0, hq2]
          exact ⟨hpar, hdeg⟩
        have hQ' : HasStrictParityDegree (d - 1) Q' := by
          intro k hk
          rw [hQ'_coeff] at hk
          have hpar : k % 2 = (d - 1 + 1) % 2 := by
            by_contra hne
            apply hk
            have ht1 : eNeg * P.coeff k = 0 := by
              have : P.coeff k = 0 := by
                by_contra h0; have := (hP k h0).1; omega
              simp [this]
            have ht2 : (if k = 0 then (0 : ℂ) else ePos * Q.coeff (k - 1)) = 0 := by
              split_ifs with hk0
              · rfl
              · have : Q.coeff (k - 1) = 0 := by
                  by_contra h0; have := (hQ (k - 1) h0).1; omega
                simp [this]
            rw [ht1, ht2]; ring
          have hdeg : k < d - 1 := by
            by_contra hge
            push Not at hge
            by_cases hkd : k = d
            · subst hkd
              simp only [hd0, ↓reduceIte] at hk
              apply hk
              rw [← hcancel]; ring
            · have hgt : d < k := by omega
              have hp0 : P.coeff k = 0 := hP.coeff_eq_zero_of_gt hgt
              have hq0 : Q.coeff (k - 1) = 0 := hQ.coeff_eq_zero_of_ge (by omega)
              apply hk
              simp [hp0, hq0]
          exact ⟨hpar, hdeg⟩
        -- Verify `qspPolyMatrix P' Q' x * qspSignal x * qspPhase φ = qspPolyMatrix P Q x`
        have hstep_mat : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 →
            qspPolyMatrix P' Q' x * qspSignal x * qspPhase φ = qspPolyMatrix P Q x := by
          intro x hx
          have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
          have hs2 : (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) =
              1 - (x : ℂ) ^ 2 := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt h1x]; push_cast; ring
          have hePN : ePos * eNeg = 1 := by
            simp only [ePos, eNeg, ← Complex.exp_add]; simp
          have heNP : eNeg * ePos = 1 := by rw [mul_comm, hePN]
          have hstar_ePos : star ePos = eNeg := by
            simp [ePos, eNeg, ← Complex.exp_conj]
          have hstar_eNeg : star eNeg = ePos := by
            simp [ePos, eNeg, ← Complex.exp_conj]
          have hP'_eval : P'.eval (x : ℂ) =
              eNeg * (x : ℂ) * P.eval (x : ℂ) + ePos * (1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ) := by
            simp [P', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
          have hQ'_eval : Q'.eval (x : ℂ) =
              -(eNeg * P.eval (x : ℂ)) + ePos * (x : ℂ) * Q.eval (x : ℂ) := by
            simp [Q', Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X]
          have hP'c_eval : (P'.map (starRingEnd ℂ)).eval (x : ℂ) =
              ePos * (x : ℂ) * (P.map (starRingEnd ℂ)).eval (x : ℂ) +
              eNeg * (1 - (x : ℂ) ^ 2) * (Q.map (starRingEnd ℂ)).eval (x : ℂ) := by
            rw [eval_map_conj_real, hP'_eval, eval_map_conj_real, eval_map_conj_real]
            simp only [star_add, star_mul', star_sub, star_one, star_pow, hstar_eNeg, hstar_ePos,
              Complex.star_def, Complex.conj_ofReal]
          have hQ'c_eval : (Q'.map (starRingEnd ℂ)).eval (x : ℂ) =
              -(ePos * (P.map (starRingEnd ℂ)).eval (x : ℂ)) +
              eNeg * (x : ℂ) * (Q.map (starRingEnd ℂ)).eval (x : ℂ) := by
            rw [eval_map_conj_real, hQ'_eval, eval_map_conj_real, eval_map_conj_real]
            simp only [star_add, star_neg, star_mul', hstar_eNeg, hstar_ePos, Complex.star_def,
              Complex.conj_ofReal]
          ext b c
          cases b <;> cases c <;>
            simp only [Matrix.mul_apply, Fintype.sum_bool, qspPolyMatrix, qspSignal, qspPhase,
              Matrix.of_apply, mul_zero, add_zero, zero_add]
          · change (Complex.I * Q'.eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) *
                (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) +
              P'.eval (x : ℂ) * (x : ℂ)) * ePos = P.eval (x : ℂ)
            rw [hP'_eval, hQ'_eval]
            calc
              (Complex.I * (-(eNeg * P.eval ↑x) + ePos * ↑x * Q.eval ↑x) *
                    ↑√(1 - x ^ 2) * (Complex.I * ↑√(1 - x ^ 2)) +
                  (eNeg * ↑x * P.eval ↑x + ePos * (1 - ↑x ^ 2) * Q.eval ↑x) * ↑x) * ePos
                  = (eNeg * ↑x * P.eval ↑x + ePos * (1 - ↑x ^ 2) * Q.eval ↑x) * ↑x * ePos +
                      (Complex.I * Complex.I) *
                        (↑√(1 - x ^ 2) * ↑√(1 - x ^ 2)) *
                        (-(eNeg * P.eval ↑x) + ePos * ↑x * Q.eval ↑x) * ePos := by ring
              _ = (eNeg * ePos) * P.eval ↑x := by
                  rw [Complex.I_mul_I, hs2]; ring
              _ = P.eval ↑x := by rw [heNP, one_mul]
          · change (Complex.I * Q'.eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) * (x : ℂ) +
              P'.eval (x : ℂ) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ))) * eNeg =
              Complex.I * Q.eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)
            rw [hP'_eval, hQ'_eval]
            calc
              (Complex.I * (-(eNeg * P.eval ↑x) + ePos * ↑x * Q.eval ↑x) *
                    ↑√(1 - x ^ 2) * ↑x +
                  (eNeg * ↑x * P.eval ↑x + ePos * (1 - ↑x ^ 2) * Q.eval ↑x) *
                    (Complex.I * ↑√(1 - x ^ 2))) * eNeg
                  = (ePos * eNeg) * (Complex.I * Q.eval ↑x * ↑√(1 - x ^ 2)) := by ring
              _ = Complex.I * Q.eval ↑x * ↑√(1 - x ^ 2) := by rw [hePN, one_mul]
          · change ((P'.map (starRingEnd ℂ)).eval (x : ℂ) *
                (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)) +
              Complex.I * (Q'.map (starRingEnd ℂ)).eval (x : ℂ) *
                (Real.sqrt (1 - x ^ 2) : ℂ) * (x : ℂ)) * ePos =
              Complex.I * (Q.map (starRingEnd ℂ)).eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ)
            rw [hP'c_eval, hQ'c_eval]
            calc
              ((ePos * ↑x * (P.map (starRingEnd ℂ)).eval ↑x +
                    eNeg * (1 - ↑x ^ 2) * (Q.map (starRingEnd ℂ)).eval ↑x) *
                    (Complex.I * ↑√(1 - x ^ 2)) +
                  Complex.I * (-(ePos * (P.map (starRingEnd ℂ)).eval ↑x) +
                    eNeg * ↑x * (Q.map (starRingEnd ℂ)).eval ↑x) * ↑√(1 - x ^ 2) * ↑x) * ePos
                  = (eNeg * ePos) *
                      (Complex.I * (Q.map (starRingEnd ℂ)).eval ↑x * ↑√(1 - x ^ 2)) := by ring
              _ = Complex.I * (Q.map (starRingEnd ℂ)).eval ↑x * ↑√(1 - x ^ 2) := by
                  rw [heNP, one_mul]
          · change ((P'.map (starRingEnd ℂ)).eval (x : ℂ) * (x : ℂ) +
              Complex.I * (Q'.map (starRingEnd ℂ)).eval (x : ℂ) *
                (Real.sqrt (1 - x ^ 2) : ℂ) * (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ))) * eNeg =
              (P.map (starRingEnd ℂ)).eval (x : ℂ)
            rw [hP'c_eval, hQ'c_eval]
            calc
              ((ePos * ↑x * (P.map (starRingEnd ℂ)).eval ↑x +
                    eNeg * (1 - ↑x ^ 2) * (Q.map (starRingEnd ℂ)).eval ↑x) * ↑x +
                  Complex.I * (-(ePos * (P.map (starRingEnd ℂ)).eval ↑x) +
                    eNeg * ↑x * (Q.map (starRingEnd ℂ)).eval ↑x) * ↑√(1 - x ^ 2) *
                    (Complex.I * ↑√(1 - x ^ 2))) * eNeg
                  = (Complex.I * Complex.I) * (↑√(1 - x ^ 2) * ↑√(1 - x ^ 2)) *
                      (-(ePos * (P.map (starRingEnd ℂ)).eval ↑x) +
                        eNeg * ↑x * (Q.map (starRingEnd ℂ)).eval ↑x) * eNeg +
                    (ePos * ↑x * (P.map (starRingEnd ℂ)).eval ↑x +
                      eNeg * (1 - ↑x ^ 2) * (Q.map (starRingEnd ℂ)).eval ↑x) * ↑x * eNeg := by ring
              _ = (ePos * eNeg) * (P.map (starRingEnd ℂ)).eval ↑x := by
                  rw [Complex.I_mul_I, hs2]; ring
              _ = (P.map (starRingEnd ℂ)).eval ↑x := by rw [hePN, one_mul]
        have hnorm' : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 →
            ‖P'.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q'.eval (x : ℂ)‖ ^ 2 = 1 := by
          intro x hx
          have h1x : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
          have hP'_eval : P'.eval (x : ℂ) =
              eNeg * (x : ℂ) * P.eval (x : ℂ) + ePos * (1 - (x : ℂ) ^ 2) * Q.eval (x : ℂ) := by
            simp [P', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
          have hQ'_eval : Q'.eval (x : ℂ) =
              -(eNeg * P.eval (x : ℂ)) + ePos * (x : ℂ) * Q.eval (x : ℂ) := by
            simp [Q', Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X]
          have hePN : ePos * eNeg = 1 := by
            simp only [ePos, eNeg, ← Complex.exp_add]; simp
          have hstar_ePos : star ePos = eNeg := by
            simp [ePos, eNeg, ← Complex.exp_conj]
          have hstar_eNeg : star eNeg = ePos := by
            simp [ePos, eNeg, ← Complex.exp_conj]
          have hcomplex : ((‖P'.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q'.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
              ((‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
            have hsq : ∀ w : ℂ, (‖w‖ : ℂ) ^ 2 = w * star w := fun w ↦ by
              rw [Complex.star_def, Complex.mul_conj']
            push_cast
            rw [hsq, hsq, hsq, hsq, hP'_eval, hQ'_eval]
            simp only [star_add, star_neg, star_mul', star_sub, star_one, star_pow, hstar_eNeg,
              hstar_ePos, Complex.star_def, Complex.conj_ofReal]
            calc
              _ = (ePos * eNeg) *
                    (P.eval ↑x * (starRingEnd ℂ) (P.eval ↑x) +
                      (1 - ↑x ^ 2) * (Q.eval ↑x * (starRingEnd ℂ) (Q.eval ↑x))) := by ring
              _ = P.eval ↑x * (starRingEnd ℂ) (P.eval ↑x) +
                    (1 - ↑x ^ 2) * (Q.eval ↑x * (starRingEnd ℂ) (Q.eval ↑x)) := by
                  rw [hePN, one_mul]
          have hreal : ‖P'.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q'.eval (x : ℂ)‖ ^ 2 =
              ‖P.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q.eval (x : ℂ)‖ ^ 2 := by
            exact_mod_cast hcomplex
          rw [hreal, hnorm x hx]
        obtain ⟨φ₀, Φ, hlen, hrec⟩ := ih (d - 1) (by omega) P' Q' hP' hQ' hnorm'
        refine ⟨φ₀, φ :: Φ, by simp [hlen]; omega, fun x hx ↦ ?_⟩
        simp only [qspSignalProd, hrec x hx]
        exact hstep_mat x hx


/-! ### Part 4: Reflection-Convention Real QSP (GSLW19 Theorem 4 & Corollary 5) -/

/-- **Real-part reflection-convention QSP**: for any real polynomial `P` with parity `d % 2`,
degree `≤ d`, and `|P(x)| ≤ 1` on `[-1, 1]`, there exist `ψ₀ ∈ ℝ` and `Ψ : List ℝ` of length `d`
such that `Re((qspReflectProd ψ₀ Ψ x) false false) = P.eval x` for all `x ∈ [-1, 1]`. -/
theorem exists_qspReflectProd_real (d : ℕ) (P : ℝ[X]) (hP : HasParityDegree d P)
    (hbound : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 → |P.eval x| ≤ 1) :
    ∃ (ψ₀ : ℝ) (Ψ : List ℝ), Ψ.length = d ∧
      ∀ x : ℝ, x ∈ Set.Icc (-1) 1 →
        ((qspReflectProd ψ₀ Ψ x) false false).re = P.eval x := by
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_fejerRiesz_real d P hP hbound
  -- Choose `P_c := I ^ d * P + I ^ (d + 1) * A` (so `I^(-d) * P_c = P + I * A` has real part `P`!)
  let P_c : ℂ[X] := Polynomial.C (Complex.I ^ d) * P.map (algebraMap ℝ ℂ) +
    Polynomial.C (Complex.I ^ (d + 1)) * A.map (algebraMap ℝ ℂ)
  let Q_c : ℂ[X] := B.map (algebraMap ℝ ℂ)
  have hcoe : ∀ r : ℝ, (algebraMap ℝ ℂ) r = (r : ℂ) := fun _ ↦ rfl
  have hPc_par : HasParityDegree d P_c := by
    intro k hk
    simp only [P_c, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, hcoe] at hk
    by_cases h1 : P.coeff k ≠ 0
    · exact hP k h1
    · push Not at h1
      rw [h1, Complex.ofReal_zero, mul_zero, zero_add] at hk
      exact hA k (by simpa using right_ne_zero_of_mul hk)
  have hQc_par : HasStrictParityDegree d Q_c := by
    intro k hk
    simp only [Q_c, Polynomial.coeff_map, hcoe] at hk
    exact hB k (by simpa using hk)
  have hmap_eval : ∀ (F : ℝ[X]) (x : ℝ),
      (F.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((F.eval x : ℝ) : ℂ) := by
    intro F x
    simpa [hcoe] using Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := F) (x := x)
  have hPc_eval : ∀ x : ℝ, P_c.eval (x : ℂ) =
      Complex.I ^ d * (((P.eval x : ℝ) : ℂ) + Complex.I * ((A.eval x : ℝ) : ℂ)) := by
    intro x
    simp only [P_c, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hmap_eval,
      pow_succ]
    ring
  have hnorm : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 →
      ‖P_c.eval (x : ℂ)‖ ^ 2 + (1 - x ^ 2) * ‖Q_c.eval (x : ℂ)‖ ^ 2 = 1 := by
    intro x hx
    rw [hPc_eval x, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    have hPnorm : ‖((P.eval x : ℝ) : ℂ) + Complex.I * ((A.eval x : ℝ) : ℂ)‖ ^ 2 =
        (P.eval x) ^ 2 + (A.eval x) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, sq]
    have hQnorm : ‖Q_c.eval (x : ℂ)‖ ^ 2 = (B.eval x) ^ 2 := by
      rw [show Q_c.eval (x : ℂ) = ((B.eval x : ℝ) : ℂ) from hmap_eval B x,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hPnorm, hQnorm]
    linarith [hAB x hx]
  obtain ⟨φ₀, Φ, hlen, hsig⟩ := exists_qspSignalProd d P_c Q_c hPc_par hQc_par hnorm
  obtain ⟨ψ₀, Ψ, hlen', hconv⟩ := exists_qspReflectProd_of_qspSignalProd φ₀ Φ
  refine ⟨ψ₀, Ψ, hlen'.trans hlen, fun x hx ↦ ?_⟩
  have h1 := congr_fun (congr_fun (hsig x hx) false) false
  rw [hconv x, hlen] at h1
  simp only [Matrix.smul_apply, smul_eq_mul, qspPolyMatrix, Matrix.of_apply, hPc_eval x] at h1
  have hcancel : (qspReflectProd ψ₀ Ψ x) false false =
      ((P.eval x : ℝ) : ℂ) + Complex.I * ((A.eval x : ℝ) : ℂ) :=
    mul_left_cancel₀ (pow_ne_zero d Complex.I_ne_zero) h1
  rw [hcancel]
  simp

/-- **Alternating-sequence reflection-convention QSP (`d ≥ 1`)**: for any real polynomial `P` of
parity `d % 2` with `1 ≤ d` and `|P(x)| ≤ 1` on `[-1, 1]`, there exists a phase list `Φ` of exact
length `d` such that `Re((qspReflectAlt Φ x) false false) = P.eval x` for all `x ∈ [-1, 1]`. -/
theorem exists_qspReflectAlt_real {d : ℕ} (hd : 1 ≤ d) (P : ℝ[X]) (hP : HasParityDegree d P)
    (hbound : ∀ x : ℝ, x ∈ Set.Icc (-1) 1 → |P.eval x| ≤ 1) :
    ∃ Φ : List ℝ, Φ.length = d ∧
      ∀ x : ℝ, x ∈ Set.Icc (-1) 1 →
        ((qspReflectAlt Φ x) false false).re = P.eval x := by
  obtain ⟨ψ₀, Ψ, hlen, hrec⟩ := exists_qspReflectProd_real d P hP hbound
  have hne : Ψ ≠ [] := by
    intro h0; rw [h0] at hlen; simp at hlen; omega
  obtain ⟨Φ, hlen', halt⟩ := exists_qspReflectAlt_of_qspReflectProd ψ₀ Ψ hne
  refine ⟨Φ, hlen'.trans hlen, fun x hx ↦ ?_⟩
  rw [halt x]
  exact hrec x hx

end Papers.arxiv_2503_18696
