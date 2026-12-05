module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Cesar Jaramillo Quiceno, Plamen
   Neytchev Nechev, "On the Deformed Algebras Applications to Quantum Physics", arXiv:2504.04606
   (v1), https://arxiv.org/abs/2504.04606v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Symmetric
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Deformed Algebras and Symmetric Jackson Derivative (Sections 2–3)

Formalization of Sections 2–3 (`Quantum-algebras.tex` L36–98) of `arXiv:2504.04606v1` under
standard Lean axioms:
* **Sec. 2 (L36–65)**: `IsQHeisenbergPositionMomentum`, Silvestrov–Hellström & Volovich–Aref'eva
  cases, `qHeisenberg_nonvacuous`, `HasLiteralQOscillatorRel` vacuum disproof, repaired
  `HasRepairedQOscillatorRel` polynomial realization, and `[n]_q`, `[n]_q!` properties.
* **Sec. 3 (L67–98)**: `symmQDerivComplex`, `q ↦ q⁻¹` symmetry, `q → 1⁻` limit, `(D1)`–`(D3)`,
  `(rel1)`–`(rel2)`, off-axis `[x_i, p_j] = 0` (`posOp3D_momOp3D_comm_of_ne`), Eq. `(94)`
  disproofs on `𝓢(ℝ, ℂ)` & `𝓢(Fin 3 → ℝ, ℂ)`, and exact shifted commutator + `q → 1⁻` limit.
* **Sec. 7 (L235)**: `qComm_not_comm_witness` (vanishing $q$-commutator vs. non-commutativity).
-/

public section

namespace Papers.arxiv_2504_04606

open scoped SchwartzMap Topology

/-! ### Section 2: $q$-Heisenberg and $q$-$\hbar$ Algebra Relations (L38–45) -/

/-- Canonical 3D position-momentum commutation relations (`Quantum-algebras.tex` L38–42). -/
def IsQHeisenbergPositionMomentum {A : Type*} [Ring A] [Algebra ℂ A]
    (x y z px py pz : A) (c : ℂ) : Prop :=
  ⁅x, y⁆ = 0 ∧ ⁅y, z⁆ = 0 ∧ ⁅z, x⁆ = 0 ∧ ⁅px, py⁆ = 0 ∧ ⁅py, pz⁆ = 0 ∧ ⁅pz, px⁆ = 0 ∧
  ⁅x, py⁆ = 0 ∧ ⁅x, pz⁆ = 0 ∧ ⁅y, px⁆ = 0 ∧ ⁅y, pz⁆ = 0 ∧ ⁅z, px⁆ = 0 ∧ ⁅z, py⁆ = 0 ∧
  ⁅x, px⁆ = c • (1 : A) ∧ ⁅y, py⁆ = c • (1 : A) ∧ ⁅z, pz⁆ = c • (1 : A)

/-- Defining formula for `IsQHeisenbergPositionMomentum`. -/
theorem isQHeisenbergPositionMomentum_def {A : Type*} [Ring A] [Algebra ℂ A]
    (x y z px py pz : A) (c : ℂ) : IsQHeisenbergPositionMomentum x y z px py pz c ↔
      ⁅x, y⁆ = 0 ∧ ⁅y, z⁆ = 0 ∧ ⁅z, x⁆ = 0 ∧ ⁅px, py⁆ = 0 ∧ ⁅py, pz⁆ = 0 ∧ ⁅pz, px⁆ = 0 ∧
      ⁅x, py⁆ = 0 ∧ ⁅x, pz⁆ = 0 ∧ ⁅y, px⁆ = 0 ∧ ⁅y, pz⁆ = 0 ∧ ⁅z, px⁆ = 0 ∧ ⁅z, py⁆ = 0 ∧
      ⁅x, px⁆ = c • (1 : A) ∧ ⁅y, py⁆ = c • (1 : A) ∧ ⁅z, pz⁆ = c • (1 : A) := by
  rw [IsQHeisenbergPositionMomentum]

/-- Silvestrov–Hellström specialization (L44): `q ∈ {-1, 1}` and `f r = -i ℏ⁻¹` on `{-1, 1}`. -/
theorem qHeisenberg_silvestrovHellstrom {A : Type*} [Ring A] [Algebra ℂ A]
    {x y z px py pz : A} {q : ℝ} (hq : q = -1 ∨ q = 1) {ℏ : ℂ} {f : ℝ → ℂ}
    (hf : ∀ r : ℝ, r = -1 ∨ r = 1 → f r = -Complex.I * ℏ⁻¹)
    (hrel : IsQHeisenbergPositionMomentum x y z px py pz (Complex.I * f q)) :
    IsQHeisenbergPositionMomentum x y z px py pz ℏ⁻¹ := by
  rwa [show Complex.I * f q = ℏ⁻¹ by rw [hf q hq]; ring_nf; simp [Complex.I_sq]] at hrel

/-- Volovich–Aref'eva $q$-$\hbar$ specialization (L44–45): `q ≠ 0` and `f z = i ℏ D z`. -/
theorem qHeisenberg_volovichArefeva {A : Type*} [Ring A] [Algebra ℂ A]
    {x y z px py pz : A} {q : ℂ} (hq : q ≠ 0) {ℏ : ℂ} {D f : ℂ → ℂ}
    (hf : ∀ z : ℂ, z ≠ 0 → f z = Complex.I * ℏ * D z)
    (hrel : IsQHeisenbergPositionMomentum x y z px py pz (Complex.I * f q)) :
    IsQHeisenbergPositionMomentum x y z px py pz (-(ℏ * D q)) := by
  rwa [show Complex.I * f q = -(ℏ * D q) by rw [hf q hq]; ring_nf; simp [Complex.I_sq]] at hrel

/-- Multiplication by `X i` on `MvPolynomial (Fin 3) ℂ`. -/
noncomputable def mvPosOp (i : Fin 3) : Module.End ℂ (MvPolynomial (Fin 3) ℂ) :=
  LinearMap.mulLeft ℂ (MvPolynomial.X i)

/-- Momentum operator `-c ∂_i` on `MvPolynomial (Fin 3) ℂ`. -/
noncomputable def mvMomOp (c : ℂ) (i : Fin 3) : Module.End ℂ (MvPolynomial (Fin 3) ℂ) :=
  (-c) • (MvPolynomial.pderiv i :
    Derivation ℂ (MvPolynomial (Fin 3) ℂ) (MvPolynomial (Fin 3) ℂ)).toLinearMap

/-- Non-vacuity witness for `IsQHeisenbergPositionMomentum` on `MvPolynomial (Fin 3) ℂ`. -/
theorem qHeisenberg_nonvacuous (c : ℂ) :
    (1 : Module.End ℂ (MvPolynomial (Fin 3) ℂ)) ≠ 0 ∧
      IsQHeisenbergPositionMomentum (mvPosOp 0) (mvPosOp 1) (mvPosOp 2)
        (mvMomOp c 0) (mvMomOp c 1) (mvMomOp c 2) c := by
  have hl (f g : Module.End ℂ (MvPolynomial (Fin 3) ℂ)) (p) : ⁅f, g⁆ p = f (g p) - g (f p) := rfl
  have hm (i : Fin 3) (p) : mvMomOp c i p = (-c) • MvPolynomial.pderiv i p := rfl
  have hx (i j : Fin 3) : ⁅mvPosOp i, mvPosOp j⁆ = 0 := LinearMap.ext fun p ↦ by
    simp only [hl, mvPosOp, LinearMap.mulLeft_apply, LinearMap.zero_apply]; ring
  have hp (i j : Fin 3) : ⁅mvMomOp c i, mvMomOp c j⁆ = 0 := LinearMap.ext fun p ↦ by
    simp only [hl, hm, LinearMap.zero_apply, (MvPolynomial.pderiv _).map_smul,
      MvPolynomial.pderiv_comm i j p, sub_self]
  have hne {i j : Fin 3} (hij : i ≠ j) : ⁅mvPosOp i, mvMomOp c j⁆ = 0 := LinearMap.ext fun p ↦ by
    simp only [hl, hm, mvPosOp, LinearMap.mulLeft_apply, LinearMap.zero_apply,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hij, MvPolynomial.smul_eq_C_mul]
    ring
  have hself (i : Fin 3) : ⁅mvPosOp i, mvMomOp c i⁆ =
      c • (1 : Module.End ℂ (MvPolynomial (Fin 3) ℂ)) := LinearMap.ext fun p ↦ by
    simp only [hl, hm, mvPosOp, LinearMap.mulLeft_apply, LinearMap.smul_apply, one_apply_eq_self,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, MvPolynomial.smul_eq_C_mul, map_neg]
    ring
  exact ⟨fun h ↦ by simpa using congr_arg (fun f : Module.End ℂ _ ↦ f 1) h,
    ⟨hx 0 1, hx 1 2, hx 2 0, hp 0 1, hp 1 2, hp 2 0, hne (by decide), hne (by decide),
      hne (by decide), hne (by decide), hne (by decide), hne (by decide),
      hself 0, hself 1, hself 2⟩⟩

/-! ### Section 2: $q$-Harmonic Oscillator Algebra — Disproof, Repair & Realization (L46–50) -/

/-- Literal $q$-oscillator relation in `Quantum-algebras.tex` L49 (with `⁅a, adag⁆ = 0`). -/
def HasLiteralQOscillatorRel {A : Type*} [Ring A] [Algebra ℝ A]
    (q : ℝ) (a adag qInvN N : A) : Prop :=
  a * adag - q • (adag * a) = qInvN ∧
  ⁅a, adag⁆ = 0 ∧ ⁅adag, adag⁆ = 0 ∧ ⁅N, adag⁆ = adag ∧ ⁅N, a⁆ = -a

/-- Defining formula for `HasLiteralQOscillatorRel`. -/
theorem hasLiteralQOscillatorRel_def {A : Type*} [Ring A] [Algebra ℝ A]
    (q : ℝ) (a adag qInvN N : A) : HasLiteralQOscillatorRel q a adag qInvN N ↔
      a * adag - q • (adag * a) = qInvN ∧ ⁅a, adag⁆ = 0 ∧
      ⁅adag, adag⁆ = 0 ∧ ⁅N, adag⁆ = adag ∧ ⁅N, a⁆ = -a := by rw [HasLiteralQOscillatorRel]

/-- Erratum (L49): `⁅a, adag⁆ = 0` forces any vacuum (`a • v = 0`, `qInvN • v = v`) to be `0`. -/
theorem literal_qOscillatorRel_vacuum_zero {A V : Type*} [Ring A] [Algebra ℝ A]
    [AddCommGroup V] [Module A V] {q : ℝ} {a adag qInvN N : A}
    (hrel : HasLiteralQOscillatorRel q a adag qInvN N)
    {v : V} (ha : a • v = 0) (hqN : qInvN • v = v) : v = 0 := by
  rw [hasLiteralQOscillatorRel_def] at hrel; rcases hrel with ⟨hmain, hcomm, -, -, -⟩
  have h1 : (a * adag) • v = 0 := by rw [sub_eq_zero.mp hcomm, mul_smul, ha, smul_zero]
  have h2 : (q • (adag * a)) • v = 0 := by
    rw [Algebra.smul_def, mul_smul, mul_smul, ha, smul_zero, smul_zero]
  rw [← hqN, ← hmain, sub_smul, h1, h2, sub_zero]

/-- Repaired $q$-oscillator relation (Lavagno–Gervino 2009), with `⁅a, a⁆ = 0`. -/
def HasRepairedQOscillatorRel {A : Type*} [Ring A] [Algebra ℝ A]
    (q : ℝ) (a adag qInvN N : A) : Prop :=
  a * adag - q • (adag * a) = qInvN ∧
  ⁅a, a⁆ = 0 ∧ ⁅adag, adag⁆ = 0 ∧ ⁅N, adag⁆ = adag ∧ ⁅N, a⁆ = -a

/-- Defining formula for `HasRepairedQOscillatorRel`. -/
theorem hasRepairedQOscillatorRel_def {A : Type*} [Ring A] [Algebra ℝ A]
    (q : ℝ) (a adag qInvN N : A) : HasRepairedQOscillatorRel q a adag qInvN N ↔
      a * adag - q • (adag * a) = qInvN ∧ ⁅a, a⁆ = 0 ∧
      ⁅adag, adag⁆ = 0 ∧ ⁅N, adag⁆ = adag ∧ ⁅N, a⁆ = -a := by rw [HasRepairedQOscillatorRel]

/-- Symmetric Jackson derivative `D^{(q)}` on `Polynomial K`: `X^n ↦ [n]_q^{sym} X^{n-1}`. -/
noncomputable def polySymmQDeriv {K : Type*} [Field K] (q : K) : Module.End K (Polynomial K) where
  toFun p := p.sum fun n a ↦ Polynomial.C (a * QCalculus.symmQInt q n) * Polynomial.X ^ (n - 1)
  map_add' _ _ := by rw [Polynomial.sum_add_index] <;> simp [add_mul]
  map_smul' a p := by
    dsimp; rw [Polynomial.sum_smul_index]
    · simp only [Polynomial.sum, Polynomial.smul_eq_C_mul, Finset.mul_sum, map_mul, mul_assoc]
    · simp

/-- Multiplication by `X` on `Polynomial K`. -/
noncomputable def polyMulX (K : Type*) [Field K] : Module.End K (Polynomial K) :=
  LinearMap.mulLeft K Polynomial.X

/-- Number operator `N = X ∂_X` on `Polynomial K`, sending `X ^ n ↦ n X ^ n`. -/
noncomputable def polyNumberOp (K : Type*) [Field K] : Module.End K (Polynomial K) :=
  LinearMap.mulLeft K Polynomial.X * Polynomial.derivative

/-- Scaling operator `p(X) ↦ p(r X)` on `Polynomial K`, sending `X ^ n ↦ r ^ n X ^ n`. -/
noncomputable def polyScaleOp {K : Type*} [Field K] (r : K) : Module.End K (Polynomial K) where
  toFun p := p.comp (Polynomial.C r * Polynomial.X)
  map_add' _ _ := Polynomial.add_comp
  map_smul' _ _ := by
    dsimp; rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.smul_eq_C_mul]

private lemma polySymmQDeriv_X_pow {K : Type*} [Field K] (q : K) (n : ℕ) :
    polySymmQDeriv q (Polynomial.X ^ n) =
      Polynomial.C (QCalculus.symmQInt q n) * Polynomial.X ^ (n - 1) := by
  dsimp only [polySymmQDeriv, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Polynomial.X_pow_eq_monomial, Polynomial.sum_monomial_index] <;> simp

private lemma polyNumberOp_X_pow (K : Type*) [Field K] (n : ℕ) :
    polyNumberOp K (Polynomial.X ^ n) = Polynomial.C (n : K) * Polynomial.X ^ n := by
  rw [polyNumberOp, mul_apply_eq_comp, LinearMap.mulLeft_apply, Polynomial.derivative_X_pow]
  rcases n with _ | m <;> [simp; rw [Nat.succ_sub_one, mul_left_comm, ← pow_succ']]

private lemma poly_end_eq_of_X_pow {K : Type*} [Field K] {f g : Module.End K (Polynomial K)}
    (h : ∀ n : ℕ, f (Polynomial.X ^ n) = g (Polynomial.X ^ n)) : f = g := by
  refine LinearMap.ext fun p ↦ ?_; induction p using Polynomial.induction_on' with
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  | monomial n _ =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul, map_smul, h n]

/-- Polynomial realization of `HasRepairedQOscillatorRel` on `Module.End ℂ (Polynomial ℂ)`
for every `q ∈ (0, 1)`, with nonzero vacuum `1 : Polynomial ℂ`. -/
theorem repairedQOscillator_poly_realization {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasRepairedQOscillatorRel q (polySymmQDeriv (q : ℂ)) (polyMulX ℂ)
      (polyScaleOp ((q : ℂ)⁻¹)) (polyNumberOp ℂ) ∧
      (1 : Polynomial ℂ) ≠ 0 ∧ polySymmQDeriv (q : ℂ) 1 = 0 ∧
      polyScaleOp ((q : ℂ)⁻¹) 1 = 1 ∧ polyNumberOp ℂ 1 = 0 := by
  have hl (f g : Module.End ℂ (Polynomial ℂ)) (p) : ⁅f, g⁆ p = f (g p) - g (f p) := rfl
  have hC (f : Module.End ℂ (Polynomial ℂ)) (c : ℂ) (p) :
      f (Polynomial.C c * p) = Polynomial.C c * f p := by
    simpa [Polynomial.smul_eq_C_mul] using map_smul f c p
  have hqs (c : ℂ) (p : Polynomial ℂ) :
      (q : ℝ) • (Polynomial.C c * p) = Polynomial.C ((q : ℂ) * c) * p := by
    simpa [Polynomial.smul_eq_C_mul, Complex.real_smul] using (smul_assoc (q : ℝ) c p).symm
  have hX (n : ℕ) : polyMulX ℂ (Polynomial.X ^ n) = Polynomial.X ^ (n + 1) := by
    rw [polyMulX, LinearMap.mulLeft_apply]; ring
  have hsc (n : ℕ) : polyScaleOp ((q : ℂ)⁻¹) (Polynomial.X ^ n) =
      Polynomial.C (((q : ℂ)⁻¹) ^ n) * Polynomial.X ^ n := by
    change (Polynomial.X ^ n : Polynomial ℂ).comp (Polynomial.C (q : ℂ)⁻¹ * Polynomial.X) = _
    rw [Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow]
  rw [hasRepairedQOscillatorRel_def]
  refine ⟨⟨?_, sub_self _, sub_self _, ?_, ?_⟩, one_ne_zero,
    by simpa using polySymmQDeriv_X_pow (q : ℂ) 0, by simpa using hsc 0,
    by simpa using polyNumberOp_X_pow ℂ 0⟩
  · refine poly_end_eq_of_X_pow fun n ↦ ?_
    rw [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, mul_apply_eq_comp, hX,
      polySymmQDeriv_X_pow, Nat.add_sub_cancel, polySymmQDeriv_X_pow, hsc]
    rcases n with _ | m; · simp
    rw [Nat.succ_sub_one, hC (polyMulX ℂ), hX, hqs, ← sub_mul, ← map_sub]
    have hrec := QCalculus.symmQInt_succ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hq.1.ne'))
      (Nat.succ_pos m)
    simp only [QCalculus.symmQInt_inv, inv_inv, Nat.succ_eq_add_one] at hrec
    congr 2; rw [hrec]; ring
  · refine poly_end_eq_of_X_pow fun n ↦ ?_
    rw [hl, hX, polyNumberOp_X_pow, polyNumberOp_X_pow, hC (polyMulX ℂ), hX, ← sub_mul,
      ← map_sub]; simp
  · refine poly_end_eq_of_X_pow fun n ↦ ?_
    rw [hl, LinearMap.neg_apply, polyNumberOp_X_pow, polySymmQDeriv_X_pow,
      hC (polyNumberOp ℂ), polyNumberOp_X_pow, hC (polySymmQDeriv (q : ℂ)), polySymmQDeriv_X_pow]
    rcases n with _ | m; · simp
    rw [Nat.succ_sub_one, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← sub_mul, ← map_sub,
      ← neg_mul, ← map_neg]; congr 2; push_cast; ring

/-! ### Section 2–3: Symmetric $q$-Integers, $q$-Factorials & Jackson Derivative (L54–84) -/

/-- Closed form `[n]_q = (q^n - q^{-n}) / (q - q^{-1})` (`Quantum-algebras.tex` L55). -/
theorem symmQInt_eq_div_real {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) (n : ℕ) :
    QCalculus.symmQInt q n = (q ^ n - (q⁻¹) ^ n) / (q - q⁻¹) :=
  QCalculus.symmQInt_eq_div hq0 hq1 hqm1 n

/-- Product form `[n]_q! = ∏ i ∈ range n, [i + 1]_q` (`Quantum-algebras.tex` L61). -/
theorem symmQFactorial_eq_prod_real (q : ℝ) (n : ℕ) :
    QCalculus.symmQFactorial q n = ∏ i ∈ Finset.range n, QCalculus.symmQInt q (i + 1) :=
  QCalculus.symmQFactorial_def q n

/-- Non-equality `[n]_q ≠ n` for `q ∉ {0, 1, -1}` and `n ≥ 2` (`Quantum-algebras.tex` L64). -/
theorem symmQInt_ne_nat_real {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1)
    {n : ℕ} (hn : 2 ≤ n) : QCalculus.symmQInt q n ≠ (n : ℝ) :=
  QCalculus.symmQInt_ne_nat hq0 hq1 hqm1 hn

/-- Symmetric $q$-integer and $q$-factorial properties over `q ∈ (0, 1)` (L64). -/
theorem symmQInt_Ioo_props {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 2 ≤ n) :
    QCalculus.symmQInt q 0 = 0 ∧ QCalculus.symmQInt q 1 = 1 ∧ 0 < QCalculus.symmQInt q n ∧
      0 < QCalculus.symmQFactorial q n ∧ QCalculus.symmQInt q n ≠ (n : ℝ) :=
  ⟨QCalculus.symmQInt_zero q, QCalculus.symmQInt_one_right q,
    QCalculus.symmQInt_pos hq.1 (by omega), QCalculus.symmQFactorial_pos hq.1 n,
    QCalculus.symmQInt_ne_nat hq.1.ne' hq.2.ne (by linarith [hq.1]) hn⟩

/-- Symmetric Jackson derivative $D^{(q)}$ on `ℝ → ℂ` (Eq. `(Jackson-Der)`, L71–73). -/
noncomputable def symmQDerivComplex (q : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := by
  classical exact if x = 0 then deriv f 0
    else (f (q * x) - f (q⁻¹ * x)) / (((q - q⁻¹) * x : ℝ) : ℂ)

/-- Defining formula for `symmQDerivComplex`. -/
theorem symmQDerivComplex_def (q : ℝ) (f : ℝ → ℂ) (x : ℝ) : symmQDerivComplex q f x = (by
    classical exact if x = 0 then deriv f 0
      else (f (q * x) - f (q⁻¹ * x)) / (((q - q⁻¹) * x : ℝ) : ℂ)) := by rw [symmQDerivComplex]

/-- Formula `(Jackson-Der)` away from zero for `symmQDerivComplex`. -/
theorem symmQDerivComplex_of_ne_zero (q : ℝ) (f : ℝ → ℂ) {x : ℝ} (hx : x ≠ 0) :
    symmQDerivComplex q f x = (f (q * x) - f (q⁻¹ * x)) / (((q - q⁻¹) * x : ℝ) : ℂ) := by
  classical simp [symmQDerivComplex_def, hx]

/-- Value of `symmQDerivComplex` at `x = 0`. -/
@[simp] theorem symmQDerivComplex_zero (q : ℝ) (f : ℝ → ℂ) :
    symmQDerivComplex q f 0 = deriv f 0 := by classical simp [symmQDerivComplex_def]

/-- Symmetry under `q ↦ q⁻¹` for `symmQDerivComplex` (L75). -/
@[simp] theorem symmQDerivComplex_inv_param (q : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    symmQDerivComplex q⁻¹ f x = symmQDerivComplex q f x := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [symmQDerivComplex_of_ne_zero q⁻¹ f hx, symmQDerivComplex_of_ne_zero q f hx, inv_inv,
      show (((q⁻¹ - q) * x : ℝ) : ℂ) = -(((q - q⁻¹) * x : ℝ) : ℂ) by push_cast; ring,
      div_neg, neg_div', neg_sub]

/-- Bridge between real `QCalculus.symmQDeriv` and `symmQDerivComplex` away from zero. -/
theorem symmQDerivComplex_ofReal_of_ne_zero (q : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    symmQDerivComplex q (fun t ↦ (f t : ℂ)) x = ((QCalculus.symmQDeriv q f x : ℝ) : ℂ) := by
  rw [symmQDerivComplex_of_ne_zero q _ hx, QCalculus.symmQDeriv_of_ne_zero hx]; push_cast; rfl

/-- Classical limit `lim_{q → 1⁻} D^{(q)} f(x) = f'(x)` for real functions at `x ≠ 0` (L75). -/
theorem symmQDeriv_tendsto_one_left {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hx : x ≠ 0) :
    Filter.Tendsto (fun q : ℝ ↦ QCalculus.symmQDeriv q f x) (nhdsWithin 1 (Set.Iio 1))
      (nhds f') := QCalculus.tendsto_symmQDeriv_nhdsLT_one hf hx

/-- Classical limit `lim_{q → 1⁻} D^{(q)} f(x) = f'(x)` for `f : ℝ → ℂ` at `x ≠ 0` (L75–76). -/
theorem symmQDerivComplex_tendsto_one_left {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hx : x ≠ 0) : Filter.Tendsto
      (fun q : ℝ ↦ symmQDerivComplex q f x) (nhdsWithin 1 (Set.Iio 1)) (nhds f') := by
  have hcomb := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (QCalculus.tendsto_symmQDeriv_nhdsLT_one (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf)
      hx)).add (Filter.Tendsto.mul (tendsto_const_nhds (x := Complex.I))
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (QCalculus.tendsto_symmQDeriv_nhdsLT_one
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf) hx)))
  simp only [Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply] at hcomb
  rw [mul_comm Complex.I, Complex.re_add_im] at hcomb; refine hcomb.congr fun q ↦ ?_
  rw [symmQDerivComplex_of_ne_zero q f hx]
  calc ((QCalculus.symmQDeriv q (fun t ↦ (f t).re) x : ℝ) : ℂ) +
        Complex.I * ((QCalculus.symmQDeriv q (fun t ↦ (f t).im) x : ℝ) : ℂ)
    _ = ((((f (q * x)).re : ℂ) + (f (q * x)).im * Complex.I) -
          (((f (q⁻¹ * x)).re : ℂ) + (f (q⁻¹ * x)).im * Complex.I)) /
          (((q - q⁻¹) * x : ℝ) : ℂ) := by
        simp only [QCalculus.symmQDeriv_of_ne_zero hx]; push_cast; ring
    _ = (f (q * x) - f (q⁻¹ * x)) / (((q - q⁻¹) * x : ℝ) : ℂ) := by
        rw [Complex.re_add_im, Complex.re_add_im]

/-- Property `(D1)` (L78) for `t ↦ (t : ℂ) ^ n` when `q ∈ (0, 1)`. -/
theorem symmQDerivComplex_pow {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ)
    {x : ℝ} (hx : x ≠ 0 ∨ n ≠ 0) :
    symmQDerivComplex q (fun t : ℝ ↦ (t : ℂ) ^ n) x =
      ((QCalculus.symmQInt q n : ℝ) : ℂ) * (x : ℂ) ^ (n - 1) := by
  by_cases hx0 : x = 0
  · subst hx0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hx.resolve_left (not_not.mpr rfl))
    have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (m + 1)) ((m + 1 : ℂ) * ((0 : ℝ) : ℂ) ^ m) 0 := by
      simpa using (hasDerivAt_pow (m + 1) ((0 : ℝ) : ℂ)).comp_ofReal
    rw [symmQDerivComplex_zero, hd.deriv]; cases m <;> simp
  · rw [show (fun t : ℝ ↦ (t : ℂ) ^ n) = (fun t : ℝ ↦ ((t ^ n : ℝ) : ℂ)) from
      funext fun t ↦ by push_cast; rfl,
      symmQDerivComplex_ofReal_of_ne_zero q (fun t : ℝ ↦ t ^ n) hx0,
      QCalculus.symmQDeriv_pow hq.1.ne' hq.2.ne (by linarith [hq.1]) n hx]; push_cast; rfl

/-- Property `(D2)` both product rules (L79–80) for `symmQDerivComplex` at `x ≠ 0`. -/
theorem symmQDerivComplex_mul_both (q : ℝ) (f g : ℝ → ℂ) {x : ℝ} (hx : x ≠ 0) :
    symmQDerivComplex q (fun t ↦ f t * g t) x =
      symmQDerivComplex q f x * g (q⁻¹ * x) + f (q * x) * symmQDerivComplex q g x ∧
    symmQDerivComplex q (fun t ↦ f t * g t) x =
      symmQDerivComplex q f x * g (q * x) + f (q⁻¹ * x) * symmQDerivComplex q g x := by
  by_cases hq : q - q⁻¹ = 0
  · constructor <;> simp [symmQDerivComplex_of_ne_zero q _ hx, hq]
  · have hden : (((q - q⁻¹) * x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hq hx)
    constructor <;> (simp only [symmQDerivComplex_of_ne_zero q _ hx]; field_simp [hden]; ring)

/-- Property `(D3)` linearity (L81–84) for `symmQDerivComplex` and `QCalculus.symmQDeriv`. -/
theorem symmQDeriv_linear_both (q : ℝ) (α β : ℂ) (a b : ℝ) (f g : ℝ → ℂ) (u v : ℝ → ℝ)
    {x : ℝ} (hx : x ≠ 0) :
    symmQDerivComplex q (fun t ↦ α * f t + β * g t) x =
      α * symmQDerivComplex q f x + β * symmQDerivComplex q g x ∧
    QCalculus.symmQDeriv q (fun t ↦ a * u t + b * v t) x =
      a * QCalculus.symmQDeriv q u x + b * QCalculus.symmQDeriv q v x :=
  ⟨by simp only [symmQDerivComplex_of_ne_zero q _ hx]; ring,
   by rw [QCalculus.symmQDeriv_add q _ _ hx, QCalculus.symmQDeriv_const_mul q a u hx,
     QCalculus.symmQDeriv_const_mul q b v hx]⟩

/-- Real `(D1)` and `(D2)` summary for `q ∈ (0, 1)` (L71–80). -/
theorem symmQDeriv_rules_real {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (f g : ℝ → ℝ)
    {x : ℝ} (hx : x ≠ 0) (n : ℕ) (m : ℤ) :
    QCalculus.symmQDeriv q⁻¹ f x = QCalculus.symmQDeriv q f x ∧
    QCalculus.symmQDeriv q (fun t ↦ t ^ n) x = QCalculus.symmQInt q n * x ^ (n - 1) ∧
    QCalculus.symmQDeriv q (fun t ↦ t ^ m) x = QCalculus.symmQIntZ q m * x ^ (m - 1) ∧
    QCalculus.symmQDeriv q (fun t ↦ f t * g t) x =
      QCalculus.symmQDeriv q f x * g (q⁻¹ * x) + f (q * x) * QCalculus.symmQDeriv q g x ∧
    QCalculus.symmQDeriv q (fun t ↦ f t * g t) x =
      QCalculus.symmQDeriv q f x * g (q * x) + f (q⁻¹ * x) * QCalculus.symmQDeriv q g x :=
  ⟨QCalculus.symmQDeriv_inv_param q f x,
    QCalculus.symmQDeriv_pow hq.1.ne' hq.2.ne (by linarith [hq.1]) n (Or.inl hx),
    QCalculus.symmQDeriv_zpow hq.1.ne' hq.2.ne (by linarith [hq.1]) m hx,
    QCalculus.symmQDeriv_mul q f g hx, QCalculus.symmQDeriv_mul' q f g hx⟩

/-! ### Section 3: Position-Momentum Operators, Eq. `(94)` Disproof & Repair (L86–97) -/

/-- 1D position operator `x̂ f(x) = x f(x)` on `ℝ → ℂ`. -/
def posOp (f : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) * f x

/-- Pointwise evaluation of `posOp`. -/
@[simp] theorem posOp_apply (f : ℝ → ℂ) (x : ℝ) : posOp f x = (x : ℂ) * f x := by rw [posOp]

/-- 1D symmetric Jackson momentum operator `p̂_x f(x) = -i ℏ D^{(q)}_x f(x)` on `ℝ → ℂ`. -/
noncomputable def momOp (q : ℝ) (ℏ : ℂ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (-Complex.I * ℏ) * symmQDerivComplex q f x

/-- Pointwise evaluation of `momOp`. -/
@[simp] theorem momOp_apply (q : ℝ) (ℏ : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    momOp q ℏ f x = (-Complex.I * ℏ) * symmQDerivComplex q f x := by rw [momOp]

/-- 1D position operator acting continuously on `𝓢(ℝ, ℂ)`. -/
noncomputable def posOpSchwartz : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))

/-- Pointwise agreement between `posOpSchwartz` and `posOp`. -/
@[simp] theorem posOpSchwartz_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : posOpSchwartz ψ x = posOp ψ x := by
  rw [posOpSchwartz, SchwartzMap.smulLeftCLM_apply_apply (by
    convert Complex.ofRealCLM.hasTemperateGrowth; simp), smul_eq_mul, posOp_apply]

/-- Directional symmetric Jackson derivative `D^{(q)}_i` on `(Fin 3 → ℝ) → ℂ`. -/
noncomputable def partialSymmQDeriv (q : ℝ) (i : Fin 3) (ψ : (Fin 3 → ℝ) → ℂ) (v : Fin 3 → ℝ) :
    ℂ := symmQDerivComplex q (fun t ↦ ψ (Function.update v i t)) (v i)

/-- Defining formula for `partialSymmQDeriv`. -/
theorem partialSymmQDeriv_def (q : ℝ) (i : Fin 3) (ψ : (Fin 3 → ℝ) → ℂ) (v : Fin 3 → ℝ) :
    partialSymmQDeriv q i ψ v = symmQDerivComplex q (fun t ↦ ψ (Function.update v i t)) (v i) :=
  by rw [partialSymmQDeriv]

/-- 3D position operator `x̂_i ψ(v) = v_i ψ(v)` on `(Fin 3 → ℝ) → ℂ`. -/
def posOp3D (i : Fin 3) (ψ : (Fin 3 → ℝ) → ℂ) (v : Fin 3 → ℝ) : ℂ := (v i : ℂ) * ψ v

/-- Pointwise evaluation of `posOp3D`. -/
@[simp] theorem posOp3D_apply (i : Fin 3) (ψ : (Fin 3 → ℝ) → ℂ) (v : Fin 3 → ℝ) :
    posOp3D i ψ v = (v i : ℂ) * ψ v := by rw [posOp3D]

/-- 3D symmetric Jackson momentum operator `p̂_i ψ(v) = -i ℏ D^{(q)}_i ψ(v)`. -/
noncomputable def momOp3D (i : Fin 3) (q : ℝ) (ℏ : ℂ) (ψ : (Fin 3 → ℝ) → ℂ) (v : Fin 3 → ℝ) :
    ℂ := (-Complex.I * ℏ) * partialSymmQDeriv q i ψ v

/-- Pointwise evaluation of `momOp3D`. -/
@[simp] theorem momOp3D_apply (i : Fin 3) (q : ℝ) (ℏ : ℂ) (ψ : (Fin 3 → ℝ) → ℂ) (v : Fin 3 → ℝ) :
    momOp3D i q ℏ ψ v = (-Complex.I * ℏ) * partialSymmQDeriv q i ψ v := by rw [momOp3D]

/-- 3D position operator acting continuously on `𝓢(Fin 3 → ℝ, ℂ)`. -/
noncomputable def posOp3DSchwartz (i : Fin 3) : 𝓢(Fin 3 → ℝ, ℂ) →L[ℂ] 𝓢(Fin 3 → ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun v : Fin 3 → ℝ ↦ (v i : ℂ))

/-- Pointwise agreement between `posOp3DSchwartz` and `posOp3D`. -/
@[simp] theorem posOp3DSchwartz_apply (i : Fin 3) (ψ : 𝓢(Fin 3 → ℝ, ℂ)) (v : Fin 3 → ℝ) :
    posOp3DSchwartz i ψ v = posOp3D i ψ v := by
  rw [posOp3DSchwartz, SchwartzMap.smulLeftCLM_apply_apply (by
    simpa [ContinuousLinearMap.coe_comp, Function.comp_def, Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ)
        i)).hasTemperateGrowth), smul_eq_mul, posOp3D_apply]

/-- Eq. `(rel1)` (L87): 3D position operators commute pointwise on `(Fin 3 → ℝ) → ℂ`. -/
theorem posOp3D_comm (i j : Fin 3) (ψ : (Fin 3 → ℝ) → ℂ) (v : Fin 3 → ℝ) :
    posOp3D i (posOp3D j ψ) v - posOp3D j (posOp3D i ψ) v = 0 := by
  simp only [posOp3D_apply]; ring

private lemma partialSymmQDeriv_comm_ne_zero {i j : Fin 3} (hij : i ≠ j) (q : ℝ)
    (ψ : (Fin 3 → ℝ) → ℂ) {v : Fin 3 → ℝ} (hi : v i ≠ 0) (hj : v j ≠ 0) :
    partialSymmQDeriv q i (partialSymmQDeriv q j ψ) v =
      partialSymmQDeriv q j (partialSymmQDeriv q i ψ) v := by
  simp only [partialSymmQDeriv_def, symmQDerivComplex_of_ne_zero q _ hi,
    symmQDerivComplex_of_ne_zero q _ hj, Function.update_apply, hij, hij.symm, ↓reduceIte]
  rw [Function.update_comm hij (q * v i) (q * v j) v,
    Function.update_comm hij (q * v i) (q⁻¹ * v j) v,
    Function.update_comm hij (q⁻¹ * v i) (q * v j) v,
    Function.update_comm hij (q⁻¹ * v i) (q⁻¹ * v j) v]
  by_cases hq : q - q⁻¹ = 0
  · simp [hq]
  · field_simp [Complex.ofReal_ne_zero.mpr (mul_ne_zero hq hi),
      Complex.ofReal_ne_zero.mpr (mul_ne_zero hq hj)]; ring

private lemma hasDerivAt_update (u : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Function.update u i s) (Pi.single i (1 : ℝ)) t := by
  have h : (fun s : ℝ ↦ Function.update u i s) =
      fun s ↦ Function.update u i 0 + s • Pi.single i (1 : ℝ) := by
    ext s k; by_cases hk : k = i <;> simp [hk]
  have hd : HasDerivAt (fun s : ℝ ↦ Function.update u i 0 + s • Pi.single i (1 : ℝ))
      ((1 : ℝ) • Pi.single i (1 : ℝ)) t := by
    simpa only [id_eq] using
      ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ))).const_add (Function.update u i 0)
  rw [one_smul] at hd
  rwa [h]

private lemma partialSymmQDeriv_eq_fderiv (q : ℝ) {φ : (Fin 3 → ℝ) → ℂ} {a : Fin 3}
    {u : Fin 3 → ℝ} (hφ : DifferentiableAt ℝ φ u) (ha : u a = 0) :
    partialSymmQDeriv q a φ u = fderiv ℝ φ u (Pi.single a (1 : ℝ)) := by
  have hupd0 : Function.update u a 0 = u := by ext k; by_cases hk : k = a <;> simp [hk, ha]
  rw [partialSymmQDeriv_def, ha, symmQDerivComplex_zero]; rw [← hupd0] at hφ
  have hd := (hφ.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_update u a 0)).deriv
  dsimp only [Function.comp_def] at hd; rwa [hupd0] at hd

private lemma partialSymmQDeriv_comm_zero_ne (q : ℝ) {ψ : (Fin 3 → ℝ) → ℂ}
    (hψ : Differentiable ℝ ψ) {v : Fin 3 → ℝ} {a b : Fin 3} (hab : a ≠ b)
    (ha : v a = 0) (hb : v b ≠ 0) : partialSymmQDeriv q a (partialSymmQDeriv q b ψ) v =
      partialSymmQDeriv q b (partialSymmQDeriv q a ψ) v := by
  have h1 (s : ℝ) : partialSymmQDeriv q b ψ (Function.update v a s) =
      (ψ (Function.update (Function.update v b (q * v b)) a s) -
        ψ (Function.update (Function.update v b (q⁻¹ * v b)) a s)) /
        (((q - q⁻¹) * v b : ℝ) : ℂ) := by
    have hsb : Function.update v a s b = v b := Function.update_of_ne hab.symm s v
    rw [partialSymmQDeriv_def, symmQDerivComplex_of_ne_zero q _ (by rwa [hsb]), hsb,
      Function.update_comm hab s (q * v b) v, Function.update_comm hab s (q⁻¹ * v b) v]
  have hd (c : ℝ) : DifferentiableAt ℝ
      (fun s : ℝ ↦ ψ (Function.update (Function.update v b c) a s)) 0 :=
    ((hψ _).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_update _ a 0)).differentiableAt
  have hr (c : ℝ) : partialSymmQDeriv q a ψ (Function.update v b c) =
      deriv (fun s ↦ ψ (Function.update (Function.update v b c) a s)) 0 := by
    rw [partialSymmQDeriv_def, Function.update_of_ne hab c v, ha, symmQDerivComplex_zero]
  rw [partialSymmQDeriv_def, ha, symmQDerivComplex_zero]; simp_rw [h1]
  rw [deriv_div_const, deriv_fun_sub (hd _) (hd _), partialSymmQDeriv_def,
    symmQDerivComplex_of_ne_zero q _ hb, hr, hr]

private lemma partialSymmQDeriv_comm_of_contDiff (i j : Fin 3) (q : ℝ)
    {ψ : (Fin 3 → ℝ) → ℂ} (hψ : ContDiff ℝ 2 ψ) (v : Fin 3 → ℝ) :
    partialSymmQDeriv q i (partialSymmQDeriv q j ψ) v =
      partialSymmQDeriv q j (partialSymmQDeriv q i ψ) v := by
  by_cases hij : i = j; · subst hij; rfl
  have hdiff : Differentiable ℝ ψ := hψ.differentiable (by decide)
  by_cases hi : v i = 0 <;> by_cases hj : v j = 0
  · have hfd : DifferentiableAt ℝ (fderiv ℝ ψ) v :=
      (hψ.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have heval (a b : Fin 3) (hab : a ≠ b) (ha : v a = 0) (hb : v b = 0) :
        partialSymmQDeriv q a (partialSymmQDeriv q b ψ) v =
          fderiv ℝ (fderiv ℝ ψ) v (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) := by
      have hupd0 : Function.update v a 0 = v := by ext k; by_cases hk : k = a <;> simp [hk, ha]
      have hinner (s : ℝ) : partialSymmQDeriv q b ψ (Function.update v a s) =
          fderiv ℝ ψ (Function.update v a s) (Pi.single b (1 : ℝ)) :=
        partialSymmQDeriv_eq_fderiv q (hdiff _) (by rw [Function.update_of_ne hab.symm s v, hb])
      rw [partialSymmQDeriv_def, ha, symmQDerivComplex_zero]; simp_rw [hinner]
      have hclm := hfd.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single b (1 : ℝ)) v)
      rw [← hupd0] at hclm; simpa [Function.comp_def, hupd0] using
        (hclm.comp_hasDerivAt (0 : ℝ) (hasDerivAt_update v a 0)).deriv
    rw [heval i j hij hi hj, heval j i (Ne.symm hij) hj hi]
    exact (hψ.contDiffAt.isSymmSndFDerivAt (n := 2) (by simp)).eq _ _
  · exact partialSymmQDeriv_comm_zero_ne q hdiff hij hi hj
  · exact (partialSymmQDeriv_comm_zero_ne q hdiff (Ne.symm hij) hj hi).symm
  · exact partialSymmQDeriv_comm_ne_zero hij q ψ hi hj

private lemma momOp3D_comm_of_partial_eq {i j : Fin 3} {q : ℝ} {ℏ : ℂ} {ψ : (Fin 3 → ℝ) → ℂ}
    {v : Fin 3 → ℝ} (h : partialSymmQDeriv q i (partialSymmQDeriv q j ψ) v =
      partialSymmQDeriv q j (partialSymmQDeriv q i ψ) v) :
    momOp3D i q ℏ (momOp3D j q ℏ ψ) v - momOp3D j q ℏ (momOp3D i q ℏ ψ) v = 0 := by
  have hlin (k : Fin 3) (φ : (Fin 3 → ℝ) → ℂ) (u : Fin 3 → ℝ) :
      partialSymmQDeriv q k (fun w ↦ (-Complex.I * ℏ) * φ w) u =
        (-Complex.I * ℏ) * partialSymmQDeriv q k φ u := by
    simp only [partialSymmQDeriv_def]
    by_cases hu : u k = 0 <;> [simp [hu]; (simp [symmQDerivComplex_of_ne_zero q _ hu]; ring)]
  simp only [momOp3D_apply, show ∀ k, momOp3D k q ℏ ψ = fun w ↦
    (-Complex.I * ℏ) * partialSymmQDeriv q k ψ w from fun k ↦ funext (momOp3D_apply k q ℏ ψ),
    hlin, h, sub_self]

/-- Eq. `(rel2)` (L88) away from axes: `[p_i, p_j] ψ v = 0` when `v i ≠ 0`, `v j ≠ 0`. -/
theorem momOp3D_comm_of_ne_zero (i j : Fin 3) (q : ℝ) (ℏ : ℂ) (ψ : (Fin 3 → ℝ) → ℂ)
    {v : Fin 3 → ℝ} (hi : v i ≠ 0) (hj : v j ≠ 0) :
    momOp3D i q ℏ (momOp3D j q ℏ ψ) v - momOp3D j q ℏ (momOp3D i q ℏ ψ) v = 0 := by
  by_cases hij : i = j; · subst hij; simp
  · exact momOp3D_comm_of_partial_eq (partialSymmQDeriv_comm_ne_zero hij q ψ hi hj)

/-- Eq. `(rel2)` (L88) everywhere on `Fin 3 → ℝ` for `C^2` wavefunctions. -/
theorem momOp3D_comm_of_contDiff (i j : Fin 3) (q : ℝ) (ℏ : ℂ) {ψ : (Fin 3 → ℝ) → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (v : Fin 3 → ℝ) :
    momOp3D i q ℏ (momOp3D j q ℏ ψ) v - momOp3D j q ℏ (momOp3D i q ℏ ψ) v = 0 :=
  momOp3D_comm_of_partial_eq (partialSymmQDeriv_comm_of_contDiff i j q hψ v)

/-- Eq. `(rel2)` (L88) everywhere on `Fin 3 → ℝ` for Schwartz functions `𝓢(Fin 3 → ℝ, ℂ)`. -/
theorem momOp3D_comm_of_schwartz (i j : Fin 3) (q : ℝ) (ℏ : ℂ) (ψ : 𝓢(Fin 3 → ℝ, ℂ))
    (v : Fin 3 → ℝ) :
    momOp3D i q ℏ (momOp3D j q ℏ ψ) v - momOp3D j q ℏ (momOp3D i q ℏ ψ) v = 0 :=
  momOp3D_comm_of_contDiff i j q ℏ (ψ.smooth 2) v

/-- Off-axis `[x_i, p_j] = 0` (`i ≠ j`) on `(Fin 3 → ℝ) → ℂ` (`Quantum-algebras.tex` L38–42,
L86–97), assuming `v j ≠ 0` or differentiability along coordinate `j` at `0`. -/
theorem posOp3D_momOp3D_comm_of_ne {i j : Fin 3} (hij : i ≠ j) (q : ℝ) (ℏ : ℂ)
    (ψ : (Fin 3 → ℝ) → ℂ) {v : Fin 3 → ℝ}
    (hv : v j ≠ 0 ∨ DifferentiableAt ℝ (fun t ↦ ψ (Function.update v j t)) 0) :
    (posOp3D i (momOp3D j q ℏ ψ) - momOp3D j q ℏ (posOp3D i ψ)) v = 0 := by
  have hupd (t : ℝ) : Function.update v j t i = v i := Function.update_of_ne hij t v
  simp only [Pi.sub_apply, posOp3D_apply, momOp3D_apply, partialSymmQDeriv_def, hupd]
  rcases hv with hj | hd
  · simp only [symmQDerivComplex_of_ne_zero q _ hj]; ring
  · by_cases hj : v j = 0
    · rw [hj, symmQDerivComplex_zero, symmQDerivComplex_zero, deriv_const_mul _ hd]; ring
    · simp only [symmQDerivComplex_of_ne_zero q _ hj]; ring

/-- Off-axis `[x_i, p_j] = 0` (`i ≠ j`) everywhere on `Fin 3 → ℝ` for Schwartz functions
`𝓢(Fin 3 → ℝ, ℂ)`. -/
theorem posOp3D_momOp3D_comm_schwartz_of_ne {i j : Fin 3} (hij : i ≠ j) (q : ℝ) (ℏ : ℂ)
    (ψ : 𝓢(Fin 3 → ℝ, ℂ)) (v : Fin 3 → ℝ) :
    (posOp3D i (momOp3D j q ℏ ψ) - momOp3D j q ℏ (posOp3D i ψ)) v = 0 := by
  refine posOp3D_momOp3D_comm_of_ne hij q ℏ ψ (Or.inr ?_)
  have hdiff : DifferentiableAt ℝ ψ (Function.update v j 0) :=
    (ψ.smooth 1).differentiable one_ne_zero (Function.update v j 0)
  exact (hdiff.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_update v j 0)).differentiableAt

private lemma one_sub_ofReal_ne_zero {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (1 : ℂ) - (q : ℂ) ≠ 0 ∧ (1 : ℂ) - (q : ℂ)⁻¹ ≠ 0 :=
  ⟨fun h ↦ hq.2.ne (Complex.ofReal_inj.mp (sub_eq_zero.mp h).symm), fun h ↦ by
    rw [← Complex.ofReal_inv] at h
    exact hq.2.ne (inv_eq_one.mp (Complex.ofReal_inj.mp (sub_eq_zero.mp h).symm))⟩

private noncomputable def qZeroFactor (q : ℝ) : ℝ → ℂ := fun t ↦
  (Complex.ofRealCLM t - (q : ℂ)) * (Complex.ofRealCLM t - ((q⁻¹ : ℝ) : ℂ))

private lemma qZeroFactor_hasTemperateGrowth (q : ℝ) : (qZeroFactor q).HasTemperateGrowth :=
  (Complex.ofRealCLM.hasTemperateGrowth.sub (.const _)).mul
    (Complex.ofRealCLM.hasTemperateGrowth.sub (.const _))

/-- Erratum 2 Disproof (Eq. `(94)`, L94) in 1D: for every `q ∈ (0, 1)` and `ℏ ≠ 0`, there
exists `ψ : 𝓢(ℝ, ℂ)` violating `[x̂, p̂_x] ψ 1 = i ℏ ψ 1`. -/
theorem not_posOp_momOp_canonical_1d {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {ℏ : ℂ} (hℏ : ℏ ≠ 0) : ∃ ψ : 𝓢(ℝ, ℂ),
      (posOp (momOp q ℏ ψ) - momOp q ℏ (posOp ψ)) 1 ≠ (Complex.I * ℏ) * ψ 1 := by
  let g1 : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  let ψ := SchwartzMap.smulLeftCLM ℂ (qZeroFactor q) g1
  have hψ (t : ℝ) : ψ t = qZeroFactor q t * g1 t := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (qZeroFactor_hasTemperateGrowth q), smul_eq_mul]
  have h0 {r : ℝ} (hr : r = q ∨ r = q⁻¹) : ψ r = 0 := by
    rw [hψ]; rcases hr with rfl | rfl <;> simp [qZeroFactor, Complex.ofRealCLM_apply]
  obtain ⟨hq1, hqi1⟩ := one_sub_ofReal_ne_zero hq; refine ⟨ψ, ?_⟩
  rw [show (posOp (momOp q ℏ ψ) - momOp q ℏ (posOp ψ)) 1 = 0 by
    simp only [Pi.sub_apply, posOp_apply, momOp_apply,
      symmQDerivComplex_of_ne_zero q _ one_ne_zero, mul_one, h0 (.inl rfl), h0 (.inr rfl)]
    ring, hψ]
  simp [qZeroFactor, Complex.ofRealCLM_apply, g1, hq1, hqi1, hℏ]

/-- Erratum 2 Disproof (Eq. `(94)`, L94) in 3D: a single `ψ : 𝓢(Fin 3 → ℝ, ℂ)` simultaneously
violates `[x̂_i, p̂_i] = i ℏ` for all `i : Fin 3`, for every `q ∈ (0, 1)` and `ℏ ≠ 0`. -/
theorem not_posOp_momOp_canonical_3d {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {ℏ : ℂ} (hℏ : ℏ ≠ 0) : ∃ ψ : 𝓢(Fin 3 → ℝ, ℂ), ∀ i : Fin 3,
      (posOp3D i (momOp3D i q ℏ ψ) - momOp3D i q ℏ (posOp3D i ψ)) (fun _ ↦ 1) ≠
        (Complex.I * ℏ) * ψ (fun _ ↦ 1) := by
  let p := fun i : Fin 3 ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  let g (v : Fin 3 → ℝ) := qZeroFactor q (p 0 v) * qZeroFactor q (p 1 v) * qZeroFactor q (p 2 v)
  have hg : g.HasTemperateGrowth :=
    (((qZeroFactor_hasTemperateGrowth q).comp (p 0).hasTemperateGrowth).mul
      ((qZeroFactor_hasTemperateGrowth q).comp (p 1).hasTemperateGrowth)).mul
      ((qZeroFactor_hasTemperateGrowth q).comp (p 2).hasTemperateGrowth)
  let g3D := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re))
  let ψ := SchwartzMap.smulLeftCLM ℂ g g3D
  have hψ (v : Fin 3 → ℝ) : ψ v = g v * g3D v := by
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul]
  have h0 (i : Fin 3) {r : ℝ} (hr : r = q ∨ r = q⁻¹) :
      ψ (Function.update (fun _ ↦ (1 : ℝ)) i r) = 0 := by
    rw [hψ]; rcases hr with rfl | rfl <;> fin_cases i <;> simp [g, qZeroFactor, p]
  obtain ⟨hq1, hqi1⟩ := one_sub_ofReal_ne_zero hq; refine ⟨ψ, fun i ↦ ?_⟩
  rw [show (posOp3D i (momOp3D i q ℏ ψ) - momOp3D i q ℏ (posOp3D i ψ)) (fun _ ↦ 1) = 0 by
    simp only [Pi.sub_apply, posOp3D_apply, momOp3D_apply, partialSymmQDeriv_def,
      symmQDerivComplex_of_ne_zero q _ one_ne_zero, mul_one, Function.update_self,
      h0 i (.inl rfl), h0 i (.inr rfl)]; ring, hψ]
  simp [g, qZeroFactor, p, g3D, hq1, hqi1, hℏ]

/-- Exact repaired 1D commutator identity (first form) for `x ≠ 0` and `q ∉ {0, 1, -1}`:
`[x̂, p̂_x] f(x) = i ℏ f(q⁻¹ x) - (q - 1) x (p̂_x f)(x)`. -/
theorem posOp_momOp_comm_exact {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1)
    (ℏ : ℂ) (f : ℝ → ℂ) {x : ℝ} (hx : x ≠ 0) :
    (posOp (momOp q ℏ f) - momOp q ℏ (posOp f)) x =
      (Complex.I * ℏ) * f (q⁻¹ * x) - (((q - 1) * x : ℝ) : ℂ) * momOp q ℏ f x := by
  have hq2 : (q : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [show (q : ℂ) ^ 2 - 1 = ((q - 1 : ℝ) : ℂ) * ((q - -1 : ℝ) : ℂ) by push_cast; ring]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hq1))
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hqm1))
  simp only [Pi.sub_apply, posOp_apply, momOp_apply, symmQDerivComplex_of_ne_zero q _ hx]
  push_cast; field_simp [Complex.ofReal_ne_zero.mpr hq0, Complex.ofReal_ne_zero.mpr hx, hq2]; ring

/-- Exact repaired 1D commutator identity (second form) for `x ≠ 0` and `q ∉ {0, 1, -1}`:
`[x̂, p̂_x] f(x) = i ℏ f(q x) - (q⁻¹ - 1) x (p̂_x f)(x)`. -/
theorem posOp_momOp_comm_exact' {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1)
    (ℏ : ℂ) (f : ℝ → ℂ) {x : ℝ} (hx : x ≠ 0) :
    (posOp (momOp q ℏ f) - momOp q ℏ (posOp f)) x =
      (Complex.I * ℏ) * f (q * x) - (((q⁻¹ - 1) * x : ℝ) : ℂ) * momOp q ℏ f x := by
  have hm (g : ℝ → ℂ) : momOp q ℏ g = momOp q⁻¹ ℏ g :=
    funext fun t ↦ by simp only [momOp_apply, symmQDerivComplex_inv_param]
  simpa [hm, inv_inv] using posOp_momOp_comm_exact (inv_ne_zero hq0) (mt inv_eq_one.mp hq1)
    (fun h ↦ hqm1 (by simpa using congr_arg Inv.inv h)) ℏ f hx

/-- Exact repaired 3D commutator identity for `v i ≠ 0` and `q ∉ {0, 1, -1}`. -/
theorem posOp3D_momOp3D_comm_exact (i : Fin 3) {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqm1 : q ≠ -1) (ℏ : ℂ) (ψ : (Fin 3 → ℝ) → ℂ) {v : Fin 3 → ℝ} (hi : v i ≠ 0) :
    (posOp3D i (momOp3D i q ℏ ψ) - momOp3D i q ℏ (posOp3D i ψ)) v =
      (Complex.I * ℏ) * ψ (Function.update v i (q⁻¹ * v i)) -
        (((q - 1) * v i : ℝ) : ℂ) * momOp3D i q ℏ ψ v := by
  have h := posOp_momOp_comm_exact hq0 hq1 hqm1 ℏ (fun t ↦ ψ (Function.update v i t)) hi
  rw [show posOp (fun t ↦ ψ (Function.update v i t)) = fun t ↦ (Function.update v i t i : ℂ) *
    ψ (Function.update v i t) from funext fun t ↦ by simp [Function.update_self]] at h
  simpa only [Pi.sub_apply, posOp_apply, momOp_apply, posOp3D_apply, momOp3D_apply,
    partialSymmQDeriv_def, Function.update_self] using h

/-- Classical limit `[x̂, p̂_x] f(x) → i ℏ f(x)` as `q → 1⁻` (`HasDerivAt f f' x`, `x ≠ 0`). -/
theorem posOp_momOp_comm_tendsto_one {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hx : x ≠ 0) (ℏ : ℂ) :
    Filter.Tendsto (fun q : ℝ ↦ (posOp (momOp q ℏ f) - momOp q ℏ (posOp f)) x)
      (nhdsWithin 1 (Set.Iio 1)) (nhds ((Complex.I * ℏ) * f x)) := by
  have harg : Filter.Tendsto (fun q : ℝ ↦ q⁻¹ * x) (nhdsWithin 1 (Set.Iio 1)) (nhds x) := by
    simpa using (((continuousAt_inv₀ one_ne_zero).mul_const x).tendsto).mono_left nhdsWithin_le_nhds
  have hrem : Filter.Tendsto (fun q : ℝ ↦ (((q - 1) * x : ℝ) : ℂ))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (0 : ℂ)) := by
    simpa using ((show Continuous (fun q : ℝ ↦ (((q - 1) * x : ℝ) : ℂ)) by fun_prop).tendsto
      1).mono_left nhdsWithin_le_nhds
  have hmom := (Filter.Tendsto.mul (tendsto_const_nhds (x := -Complex.I * ℏ))
    (symmQDerivComplex_tendsto_one_left hf hx)).congr fun q ↦ (momOp_apply q ℏ f x).symm
  have hsub := (Filter.Tendsto.mul (tendsto_const_nhds (x := Complex.I * ℏ))
    (hf.continuousAt.tendsto.comp harg)).sub (hrem.mul hmom)
  rw [zero_mul, sub_zero] at hsub; refine hsub.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds one_pos),
    self_mem_nhdsWithin] with q hq0 hq1
  exact (posOp_momOp_comm_exact hq0.ne' hq1.ne (by linarith [hq0.out]) ℏ f hx).symm

/-- Non-vacuity witness for the position-momentum operator system on Schwartz space `𝓢(ℝ, ℂ)`. -/
theorem posOp_momOp_nonvacuous {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {ℏ : ℂ} (hℏ : ℏ ≠ 0) :
    ∃ ψ : 𝓢(ℝ, ℂ), ψ 1 ≠ 0 ∧ (Complex.I * ℏ) * ψ q⁻¹ ≠ 0 ∧
      (posOp (momOp q ℏ ψ) - momOp q ℏ (posOp ψ)) 1 =
        (Complex.I * ℏ) * ψ q⁻¹ - (((q - 1) * (1 : ℝ) : ℝ) : ℂ) * momOp q ℏ ψ 1 := by
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (by norm_num : (0 : ℝ) < (1 : ℂ).re)
  refine ⟨ψ, by rw [SchwartzMap.gaussian_apply]; exact Complex.exp_ne_zero _,
    by rw [SchwartzMap.gaussian_apply]; simp [Complex.I_ne_zero, hℏ],
    by simpa using posOp_momOp_comm_exact hq.1.ne' hq.2.ne (by linarith [hq.1]) ℏ ψ one_ne_zero⟩

/-! ### Section 7: Vanishing $q$-Commutator vs. Ordinary Commutativity (L235) -/

/-- Sec. 7 remark (`Quantum-algebras.tex` L235): a vanishing $q$-deformed commutator
`A * B - q • (B * A) = 0` does not imply ordinary commutativity `⁅A, B⁆ = 0` for `q ∉ {0, 1}`. -/
theorem qComm_not_comm_witness {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    polyScaleOp (q : ℂ) * polyMulX ℂ - q • (polyMulX ℂ * polyScaleOp (q : ℂ)) = 0 ∧
      ⁅polyScaleOp (q : ℂ), polyMulX ℂ⁆ ≠ 0 := by
  refine ⟨LinearMap.ext fun p ↦ ?_, fun hcomm ↦ ?_⟩
  · have h1 : polyScaleOp (q : ℂ) (Polynomial.X * p) =
        Polynomial.C (q : ℂ) * (Polynomial.X * polyScaleOp (q : ℂ) p) := by
      change (Polynomial.X * p).comp (Polynomial.C (q : ℂ) * Polynomial.X) = _
      rw [Polynomial.mul_comp, Polynomial.X_comp, mul_assoc]; rfl
    have h2 : (q : ℝ) • (Polynomial.X * polyScaleOp (q : ℂ) p) =
        Polynomial.C (q : ℂ) * (Polynomial.X * polyScaleOp (q : ℂ) p) := by
      calc (q : ℝ) • (Polynomial.X * polyScaleOp (q : ℂ) p)
        _ = (q : ℝ) • ((1 : ℂ) • (Polynomial.X * polyScaleOp (q : ℂ) p)) := by rw [one_smul]
        _ = ((q : ℝ) • (1 : ℂ)) • (Polynomial.X * polyScaleOp (q : ℂ) p) :=
            (smul_assoc _ _ _).symm
        _ = Polynomial.C (q : ℂ) * (Polynomial.X * polyScaleOp (q : ℂ) p) := by
            rw [Complex.real_smul, mul_one, Polynomial.smul_eq_C_mul]
    change polyScaleOp (q : ℂ) (Polynomial.X * p) -
        (q : ℝ) • (Polynomial.X * polyScaleOp (q : ℂ) p) = 0
    rw [h1, h2, sub_self]
  · have hX2 : ⁅polyScaleOp (q : ℂ), polyMulX ℂ⁆ Polynomial.X =
        Polynomial.C ((q : ℂ) * ((q : ℂ) - 1)) * Polynomial.X ^ 2 := by
      change polyScaleOp (q : ℂ) (Polynomial.X * Polynomial.X) -
          Polynomial.X * polyScaleOp (q : ℂ) Polynomial.X = _
      have ha : polyScaleOp (q : ℂ) (Polynomial.X * Polynomial.X) =
          Polynomial.C ((q : ℂ) ^ 2) * Polynomial.X ^ 2 := by
        change (Polynomial.X * Polynomial.X : Polynomial ℂ).comp
          (Polynomial.C (q : ℂ) * Polynomial.X) = _
        rw [Polynomial.mul_comp, Polynomial.X_comp, map_pow]; ring
      have hb : Polynomial.X * polyScaleOp (q : ℂ) Polynomial.X =
          Polynomial.C (q : ℂ) * Polynomial.X ^ 2 := by
        change Polynomial.X * Polynomial.X.comp (Polynomial.C (q : ℂ) * Polynomial.X) = _
        rw [Polynomial.X_comp]; ring
      rw [ha, hb, ← sub_mul, ← map_sub]
      congr 1; ring_nf
    have hcoeff : (⁅polyScaleOp (q : ℂ), polyMulX ℂ⁆ Polynomial.X).coeff 2 =
        (q : ℂ) * ((q : ℂ) - 1) := by
      rw [hX2, Polynomial.coeff_C_mul_X_pow]; simp
    rw [hcomm, LinearMap.zero_apply, Polynomial.coeff_zero] at hcoeff
    rcases mul_eq_zero.mp hcoeff.symm with h0 | h1
    · exact hq0 (Complex.ofReal_eq_zero.mp h0)
    · exact hq1 (Complex.ofReal_inj.mp (sub_eq_zero.mp h1))

end Papers.arxiv_2504_04606
