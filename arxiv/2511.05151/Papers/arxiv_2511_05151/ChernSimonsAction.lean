module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Ornigotti, "The Geometry of Paraxial
   Vector Beams", arXiv:2511.05151 (v1), https://arxiv.org/abs/2511.05151v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2511_05151.ParaxialBundle
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Non-Abelian Chern--Simons Action and Topological Degree Classification of Vector Beams

Formalizes Sections 2--3 of Marco Ornigotti, *"The Geometry of Paraxial Vector Beams"*
(`arXiv:2511.05151v1`), including the anti-Hermitian $\mathfrak{su}(2)$ Lie algebra generators
$T^a = -i\sigma^a / 2$, the Maurer--Cartan connection components $M_\mu = U^\dagger \partial_\mu U
= M_\mu^a T^a$, the Chern--Simons action $\mathcal{S}_V[M] = \frac{k}{4\pi}\int_{\mathcal{M}}
\mathrm{Tr}(M \wedge dM + \frac{2}{3} M \wedge M \wedge M) = 2\pi k \deg(U)$, the explicit
OAM topological degree formula $\deg(U) = [m(|\ell|+1) - \ell(|m|+1)] / 2$, and the parity-based
3D topological classification of paraxial vector beams.

## Main declarations

- `Papers.arxiv_2511_05151.su2Gen`: anti-Hermitian $\mathfrak{su}(2)$ generators
  $T^a = -\frac{i}{2}\sigma^a$ with skew-Hermitian, trace-pairing, and commutator identities.
- `Papers.arxiv_2511_05151.mcComp1`, `mcComp2`, `mcComp3`: exact $\mathfrak{su}(2)$ Maurer--Cartan
  connection components $M_\mu^a$ of $U(\theta, \phi_\ell, \phi_m)^\dagger \partial_\mu U$.
- `Papers.arxiv_2511_05151.chernSimonsFormCoeff`: Chern--Simons 3-form density
  $\mathrm{Tr}(M \wedge dM + \frac{2}{3} M \wedge M \wedge M)$ in local coordinates.
- `Papers.arxiv_2511_05151.chernSimonsAction_eq_two_pi_mul_k_mul_deg`: evaluation
  $\mathcal{S}_V[M] = 2\pi k d$ of the Chern--Simons action over $[0, \pi/2] \times [0, 2\pi]^2$.
- `Papers.arxiv_2511_05151.beamDegreeNum`, `paraxialBeamDegree`: OAM topological degree formula
  and classification of uniform ($\ell = m$), radial/azimuthal ($\ell = -m$), odd-parity, and
  nontrivial 3D ($\ell \equiv m \pmod 2$, $|\ell| \neq |m|$) vector beams.

## Source correspondence

- `main.tex` lines 150--158: anti-Hermitian
  generators $T^a = -i\sigma^a/2$ and components $M_\mu^1, M_\mu^2, M_\mu^3$.
- `main.tex` lines 165--184:
  Chern--Simons action $\mathcal{S}_V[M] = 2\pi k \deg(U)$, degree formula
  $\deg(U) = [m(|\ell|+1) - \ell(|m|+1)]/2$, and parity/special-case classification.

## Formalization Notes

See `README.md#formalization-notes` (and `errata_eqs5_discrepancy` below) for the exact
coefficient comparison in Eq. and the degenerate $\ell = -m \neq 0$ evaluation
of Eq..
-/

public section

namespace Papers.arxiv_2511_05151

open Complex Matrix
open scoped Matrix

/-! ### Anti-Hermitian $\mathfrak{su}(2)$ Generators $T^a = -\frac{i}{2}\sigma^a$ -/

/-- Anti-Hermitian $\mathfrak{su}(2)$ Lie algebra generator $T^a = -\frac{i}{2}\sigma^a$
for $a \in \{0, 1, 2\}$ (corresponding to $a \in \{1, 2, 3\}$ in the paper). -/
@[expose] noncomputable def su2Gen (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(I / 2)) • TauCeti.pauli (Pi.single a 1)

theorem su2Gen_def (a : Fin 3) :
    su2Gen a = (-(I / 2)) • TauCeti.pauli (Pi.single a 1) := rfl

/-- Explicit matrix forms of $T^0, T^1, T^2$. -/
theorem su2Gen_zero : su2Gen 0 = !![0, -(I / 2); -(I / 2), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Gen, TauCeti.pauli_apply]

theorem su2Gen_one : su2Gen 1 = !![0, -(1 / 2 : ℂ); (1 / 2 : ℂ), 0] := by
  have h00 : su2Gen 1 0 0 = 0 := by simp [su2Gen, TauCeti.pauli_apply]
  have h01 : su2Gen 1 0 1 = -(1 / 2 : ℂ) := by
    calc
      su2Gen 1 0 1 = (-(I / 2)) * (-I) := by simp [su2Gen, TauCeti.pauli_apply]
      _ = -(1 / 2 : ℂ) := by
        linear_combination (1 / 2 : ℂ) * (by simp [I_sq] : I ^ 2 + 1 = 0)
  have h10 : su2Gen 1 1 0 = (1 / 2 : ℂ) := by
    calc
      su2Gen 1 1 0 = (-(I / 2)) * I := by simp [su2Gen, TauCeti.pauli_apply]
      _ = (1 / 2 : ℂ) := by
        linear_combination -(1 / 2 : ℂ) * (by simp [I_sq] : I ^ 2 + 1 = 0)
  have h11 : su2Gen 1 1 1 = 0 := by simp [su2Gen, TauCeti.pauli_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

theorem su2Gen_two : su2Gen 2 = !![-(I / 2), 0; 0, I / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2Gen, TauCeti.pauli_apply]

/-- Each generator $T^a$ is anti-Hermitian: $(T^a)^\dagger = -T^a$. -/
theorem su2Gen_skewHermitian (a : Fin 3) : star (su2Gen a) = -su2Gen a := by
  have h0 : star (su2Gen 0) = -su2Gen 0 := by
    rw [su2Gen_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp [neg_div]
  have h1 : star (su2Gen 1) = -su2Gen 1 := by
    rw [su2Gen_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h2 : star (su2Gen 2) = -su2Gen 2 := by
    rw [su2Gen_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [neg_div]
  fin_cases a <;> simp [h0, h1, h2]

/-- Each generator $T^a$ is traceless: $\mathrm{Tr}(T^a) = 0$. -/
theorem trace_su2Gen (a : Fin 3) : (su2Gen a).trace = 0 := by
  simp [su2Gen, Matrix.trace_smul, TauCeti.trace_pauli]

/-- Killing-form trace orthogonality $\mathrm{Tr}(T^a T^b) = -\frac{1}{2}\delta_{ab}$. -/
theorem trace_su2Gen_mul (a b : Fin 3) :
    (su2Gen a * su2Gen b).trace = if a = b then -(1 / 2 : ℂ) else 0 := by
  simp only [su2Gen, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    TauCeti.trace_pauli_mul_pauli, smul_eq_mul]
  fin_cases a <;> fin_cases b <;>
    simp <;>
    ring_nf <;> simp [I_sq] <;> ring

/-- Lie bracket structure constants $[T^a, T^b] = \sum_c \varepsilon_{abc} T^c$ of
$\mathfrak{su}(2)$. -/
theorem su2Gen_commutators :
    (su2Gen 0 * su2Gen 1 - su2Gen 1 * su2Gen 0 = su2Gen 2) ∧
    (su2Gen 1 * su2Gen 2 - su2Gen 2 * su2Gen 1 = su2Gen 0) ∧
    (su2Gen 2 * su2Gen 0 - su2Gen 0 * su2Gen 2 = su2Gen 1) := by
  simp only [su2Gen_zero, su2Gen_one, su2Gen_two]
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp <;> ring_nf <;> simp [I_sq] <;> ring)

/-- Triple trace identity $\mathrm{Tr}(T^0 T^1 T^2) = -\frac{1}{4}$ and
$\mathrm{Tr}(T^0 T^2 T^1) = \frac{1}{4}$. -/
theorem trace_su2Gen_triple :
    (su2Gen 0 * su2Gen 1 * su2Gen 2).trace = -(1 / 4 : ℂ) ∧
    (su2Gen 0 * su2Gen 2 * su2Gen 1).trace = (1 / 4 : ℂ) := by
  simp only [su2Gen_zero, su2Gen_one, su2Gen_two]
  constructor <;>
    (simp [Matrix.trace, Fin.sum_univ_two]; ring_nf; simp [I_sq]; ring)

/-- Linear combination $v_0 T^0 + v_1 T^1 + v_2 T^2 \in \mathfrak{su}(2)$ for
$v \in \mathbb{R}^3$. -/
@[expose] noncomputable def su2LinComb (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (v 0 : ℂ) • su2Gen 0 + (v 1 : ℂ) • su2Gen 1 + (v 2 : ℂ) • su2Gen 2

/-- Trace of the commutator wedge $\mathrm{Tr}(M_0 M_1 M_2 - M_0 M_2 M_1) =
-\frac{1}{2} \det(v_{\mu,a})$ for three $\mathfrak{su}(2)$ elements $M_\mu = v_\mu \cdot T$. -/
theorem trace_su2LinComb_antisym (v0 v1 v2 : Fin 3 → ℝ) :
    (su2LinComb v0 * su2LinComb v1 * su2LinComb v2 -
      su2LinComb v0 * su2LinComb v2 * su2LinComb v1).trace =
      -((1 / 2 : ℂ) * ((Matrix.of ![v0, v1, v2]).det : ℂ)) := by
  unfold su2LinComb
  simp only [su2Gen_zero, su2Gen_one, su2Gen_two, Matrix.trace, Matrix.diag, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.det_fin_three,
    Fin.sum_univ_two, smul_eq_mul, ofReal_sub, ofReal_add, ofReal_mul]
  ring_nf
  simp [I_sq]
  ring

/-! ### Exact Maurer--Cartan Connection Components $M_\mu = U^\dagger \partial_\mu U$ (Eq. 3) -/

/-- Directional derivative $\partial_\mu U(\theta, \phi_\ell, \phi_m)$ of the paraxial $SU(2)$
matrix section along coordinate $x^\mu$. -/
@[expose] noncomputable def paraxialMatrixDeriv (θ φℓ φm dθ dφℓ dφm : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![(-(Real.sin θ * dθ : ℝ) + I * ((Real.cos θ * dφℓ : ℝ) : ℂ)) *
        Complex.exp (I * (φℓ : ℂ)),
     (-(Real.cos θ * dθ : ℝ) + I * ((Real.sin θ * dφm : ℝ) : ℂ)) *
        Complex.exp (-I * (φm : ℂ));
     ((Real.cos θ * dθ : ℝ) + I * ((Real.sin θ * dφm : ℝ) : ℂ)) *
        Complex.exp (I * (φm : ℂ)),
     (-(Real.sin θ * dθ : ℝ) - I * ((Real.cos θ * dφℓ : ℝ) : ℂ)) *
        Complex.exp (-I * (φℓ : ℂ))]

/-- Phase sum $\Delta\phi^+ = \phi_\ell + \phi_m$. -/
def deltaPhiPlus (φℓ φm : ℝ) : ℝ := φℓ + φm

/-- Phase difference $\Delta\phi^- = \phi_\ell - \phi_m$. -/
def deltaPhiMinus (φℓ φm : ℝ) : ℝ := φℓ - φm

/-- First $\mathfrak{su}(2)$ component $M_\mu^1$ of $U^\dagger \partial_\mu U$:
$M_\mu^1 = -2\partial_\mu\theta \sin\Delta\phi^+ + \sin(2\theta)\partial_\mu\Delta\phi^-
\cos\Delta\phi^+$. -/
noncomputable def mcComp1 (θ φℓ φm dθ dφℓ dφm : ℝ) : ℝ :=
  -2 * dθ * Real.sin (deltaPhiPlus φℓ φm) +
    Real.sin (2 * θ) * deltaPhiMinus dφℓ dφm * Real.cos (deltaPhiPlus φℓ φm)

/-- Second $\mathfrak{su}(2)$ component $M_\mu^2$ of $U^\dagger \partial_\mu U$:
$M_\mu^2 = 2\partial_\mu\theta \cos\Delta\phi^+ + \sin(2\theta)\partial_\mu\Delta\phi^-
\sin\Delta\phi^+$. -/
noncomputable def mcComp2 (θ φℓ φm dθ dφℓ dφm : ℝ) : ℝ :=
  2 * dθ * Real.cos (deltaPhiPlus φℓ φm) +
    Real.sin (2 * θ) * deltaPhiMinus dφℓ dφm * Real.sin (deltaPhiPlus φℓ φm)

/-- Third $\mathfrak{su}(2)$ component $M_\mu^3$ of $U^\dagger \partial_\mu U$:
$M_\mu^3 = -(\partial_\mu\Delta\phi^+ + \cos(2\theta)\partial_\mu\Delta\phi^-)$. -/
noncomputable def mcComp3 (θ _φℓ _φm _dθ dφℓ dφm : ℝ) : ℝ :=
  -(deltaPhiPlus dφℓ dφm + Real.cos (2 * θ) * deltaPhiMinus dφℓ dφm)

/-- Combined component vector $(M_\mu^1, M_\mu^2, M_\mu^3) \in \mathbb{R}^3$. -/
noncomputable def mcCompVec (θ φℓ φm dθ dφℓ dφm : ℝ) : Fin 3 → ℝ :=
  ![mcComp1 θ φℓ φm dθ dφℓ dφm, mcComp2 θ φℓ φm dθ dφℓ dφm, mcComp3 θ φℓ φm dθ dφℓ dφm]

/-- Exact Maurer--Cartan decomposition $U(\theta,\phi_\ell,\phi_m)^\dagger \partial_\mu U =
M_\mu^1 T^1 + M_\mu^2 T^2 + M_\mu^3 T^3$. -/
theorem star_paraxialMatrix_mul_deriv_eq_su2Gen (θ φℓ φm dθ dφℓ dφm : ℝ) :
    star (paraxialMatrix θ φℓ φm) * paraxialMatrixDeriv θ φℓ φm dθ dφℓ dφm =
      su2LinComb (mcCompVec θ φℓ φm dθ dφℓ dφm) := by
  have he00 : Complex.exp (-(I * (φℓ : ℂ))) * Complex.exp (I * (φℓ : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have he11 : Complex.exp (-(I * (φm : ℂ))) * Complex.exp (I * (φm : ℂ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have he00' : Complex.exp (I * (φℓ : ℂ)) * Complex.exp (-(I * (φℓ : ℂ))) = 1 := by
    rw [mul_comm, he00]
  have he11' : Complex.exp (I * (φm : ℂ)) * Complex.exp (-(I * (φm : ℂ))) = 1 := by
    rw [mul_comm, he11]
  have he01 : Complex.exp (-(I * (φℓ : ℂ))) * Complex.exp (-(I * (φm : ℂ))) =
      (Real.cos (φℓ + φm) : ℂ) - (Real.sin (φℓ + φm) : ℂ) * I := by
    rw [← Complex.exp_add]
    have : -(I * (φℓ : ℂ)) + -(I * (φm : ℂ)) = ((-(φℓ + φm) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have he10 : Complex.exp (I * (φm : ℂ)) * Complex.exp (I * (φℓ : ℂ)) =
      (Real.cos (φℓ + φm) : ℂ) + (Real.sin (φℓ + φm) : ℂ) * I := by
    rw [← Complex.exp_add]
    have : I * (φm : ℂ) + I * (φℓ : ℂ) = (((φℓ + φm) : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hcsC : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
  rw [paraxialMatrix_def]
  unfold su2LinComb mcCompVec mcComp1 mcComp2 mcComp3 deltaPhiPlus deltaPhiMinus
  simp only [su2Gen_zero, su2Gen_one, su2Gen_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [paraxialMatrixDeriv, Matrix.mul_apply, Matrix.star_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      star_def, conj_ofReal, map_mul, map_neg, ← Complex.exp_conj, Complex.conj_I,
      smul_eq_mul, ofReal_add, ofReal_sub, ofReal_mul, ofReal_neg, ofReal_ofNat]
  · have lhs00 :
        (-(Real.cos θ : ℂ) * (Real.sin θ : ℂ) * (dθ : ℂ) +
          I * ((Real.cos θ : ℂ) ^ 2 * (dφℓ : ℂ))) *
            (Complex.exp (-(I * (φℓ : ℂ))) * Complex.exp (I * (φℓ : ℂ))) +
        ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) * (dθ : ℂ) +
          I * ((Real.sin θ : ℂ) ^ 2 * (dφm : ℂ))) *
            (Complex.exp (-(I * (φm : ℂ))) * Complex.exp (I * (φm : ℂ))) =
        I * ((dφℓ : ℂ) + (dφm : ℂ) + (Real.cos (2 * θ) : ℂ) * ((dφℓ : ℂ) - (dφm : ℂ))) / 2 := by
      rw [he00, he11, hcos2]
      simp only [Complex.ofReal_sub, Complex.ofReal_pow]
      linear_combination (I * ((dφℓ : ℂ) + (dφm : ℂ)) / 2) * hcsC
    calc
      _ = (-(Real.cos θ : ℂ) * (Real.sin θ : ℂ) * (dθ : ℂ) +
            I * ((Real.cos θ : ℂ) ^ 2 * (dφℓ : ℂ))) *
              (Complex.exp (-(I * (φℓ : ℂ))) * Complex.exp (I * (φℓ : ℂ))) +
          ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) * (dθ : ℂ) +
            I * ((Real.sin θ : ℂ) ^ 2 * (dφm : ℂ))) *
              (Complex.exp (-(I * (φm : ℂ))) * Complex.exp (I * (φm : ℂ))) := by ring
      _ = I * ((dφℓ : ℂ) + (dφm : ℂ) + (Real.cos (2 * θ) : ℂ) * ((dφℓ : ℂ) - (dφm : ℂ))) / 2 :=
          lhs00
      _ = _ := by ring
  · have lhs01 :
        (-(Real.cos θ : ℂ) ^ 2 * (dθ : ℂ) - (Real.sin θ : ℂ) ^ 2 * (dθ : ℂ) +
          I * ((Real.cos θ : ℂ) * (Real.sin θ : ℂ) * ((dφm : ℂ) - (dφℓ : ℂ)))) *
            (Complex.exp (-(I * (φℓ : ℂ))) * Complex.exp (-(I * (φm : ℂ)))) =
        (-2 * (dθ : ℂ) * (Real.sin (φℓ + φm) : ℂ) +
            (Real.sin (2 * θ) : ℂ) * ((dφℓ : ℂ) - (dφm : ℂ)) * (Real.cos (φℓ + φm) : ℂ)) *
            -(I / 2) +
          (2 * (dθ : ℂ) * (Real.cos (φℓ + φm) : ℂ) +
            (Real.sin (2 * θ) : ℂ) * ((dφℓ : ℂ) - (dφm : ℂ)) * (Real.sin (φℓ + φm) : ℂ)) *
            -(1 / 2 : ℂ) := by
      rw [he01, hsin2]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination
        -(dθ : ℂ) * ((Real.cos (φℓ + φm) : ℂ) - (Real.sin (φℓ + φm) : ℂ) * I) * hcsC +
        ((Real.cos θ : ℂ) * (Real.sin θ : ℂ) * ((dφℓ : ℂ) - (dφm : ℂ)) *
          (Real.sin (φℓ + φm) : ℂ)) * (by simp [I_sq] : I ^ 2 + 1 = 0)
    calc
      _ = (-(Real.cos θ : ℂ) ^ 2 * (dθ : ℂ) - (Real.sin θ : ℂ) ^ 2 * (dθ : ℂ) +
            I * ((Real.cos θ : ℂ) * (Real.sin θ : ℂ) * ((dφm : ℂ) - (dφℓ : ℂ)))) *
              (Complex.exp (-(I * (φℓ : ℂ))) * Complex.exp (-(I * (φm : ℂ)))) := by
            ring
      _ = _ := by
          rw [lhs01]
          ring
  · have lhs10 :
        ((Real.sin θ : ℂ) ^ 2 * (dθ : ℂ) + (Real.cos θ : ℂ) ^ 2 * (dθ : ℂ) +
          I * ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) * ((dφm : ℂ) - (dφℓ : ℂ)))) *
            (Complex.exp (I * (φm : ℂ)) * Complex.exp (I * (φℓ : ℂ))) =
        (-2 * (dθ : ℂ) * (Real.sin (φℓ + φm) : ℂ) +
            (Real.sin (2 * θ) : ℂ) * ((dφℓ : ℂ) - (dφm : ℂ)) * (Real.cos (φℓ + φm) : ℂ)) *
            -(I / 2) +
          (2 * (dθ : ℂ) * (Real.cos (φℓ + φm) : ℂ) +
            (Real.sin (2 * θ) : ℂ) * ((dφℓ : ℂ) - (dφm : ℂ)) * (Real.sin (φℓ + φm) : ℂ)) *
            (1 / 2 : ℂ) := by
      rw [he10, hsin2]
      simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
      linear_combination
        (dθ : ℂ) * ((Real.cos (φℓ + φm) : ℂ) + (Real.sin (φℓ + φm) : ℂ) * I) * hcsC +
        ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) * ((dφm : ℂ) - (dφℓ : ℂ)) *
          (Real.sin (φℓ + φm) : ℂ)) * (by simp [I_sq] : I ^ 2 + 1 = 0)
    calc
      _ = ((Real.sin θ : ℂ) ^ 2 * (dθ : ℂ) + (Real.cos θ : ℂ) ^ 2 * (dθ : ℂ) +
            I * ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) * ((dφm : ℂ) - (dφℓ : ℂ)))) *
              (Complex.exp (I * (φm : ℂ)) * Complex.exp (I * (φℓ : ℂ))) := by ring
      _ = _ := by
          rw [lhs10]
          ring
  · have lhs11 :
        ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) * (dθ : ℂ) -
          I * ((Real.sin θ : ℂ) ^ 2 * (dφm : ℂ))) *
            (Complex.exp (I * (φm : ℂ)) * Complex.exp (-(I * (φm : ℂ)))) +
        (-(Real.cos θ : ℂ) * (Real.sin θ : ℂ) * (dθ : ℂ) -
          I * ((Real.cos θ : ℂ) ^ 2 * (dφℓ : ℂ))) *
            (Complex.exp (I * (φℓ : ℂ)) * Complex.exp (-(I * (φℓ : ℂ)))) =
        -(I * ((dφℓ : ℂ) + (dφm : ℂ) + (Real.cos (2 * θ) : ℂ) * ((dφℓ : ℂ) - (dφm : ℂ))) / 2) := by
      rw [he11', he00', hcos2]
      simp only [Complex.ofReal_sub, Complex.ofReal_pow]
      linear_combination -(I * ((dφℓ : ℂ) + (dφm : ℂ)) / 2) * hcsC
    calc
      _ = ((Real.sin θ : ℂ) * (Real.cos θ : ℂ) * (dθ : ℂ) -
            I * ((Real.sin θ : ℂ) ^ 2 * (dφm : ℂ))) *
              (Complex.exp (I * (φm : ℂ)) * Complex.exp (-(I * (φm : ℂ)))) +
          (-(Real.cos θ : ℂ) * (Real.sin θ : ℂ) * (dθ : ℂ) -
            I * ((Real.cos θ : ℂ) ^ 2 * (dφℓ : ℂ))) *
              (Complex.exp (I * (φℓ : ℂ)) * Complex.exp (-(I * (φℓ : ℂ)))) := by
            ring
      _ = _ := by
          rw [lhs11]
          ring

/-- Explicit verification of the sign and factor-of-2 discrepancy in Eq.:
for $\theta = 0$, $\phi_\ell = \phi_m = \pi/4$ ($\Delta\phi^+ = \pi/2$), and
$(\partial_\mu\theta, \partial_\mu\phi_\ell, \partial_\mu\phi_m) = (1, 0, 0)$, the true first
$\mathfrak{su}(2)$ component is $M_\mu^1 = -2$ whereas Eq. gives $+1$. -/
theorem errata_eqs5_discrepancy :
    mcComp1 0 (Real.pi / 4) (Real.pi / 4) 1 0 0 = -2 := by
  unfold mcComp1 deltaPhiPlus deltaPhiMinus
  have hpi : Real.pi / 4 + Real.pi / 4 = Real.pi / 2 := by ring
  rw [hpi, Real.sin_pi_div_two]
  ring

/-! ### Chern--Simons 3-Form Density and Action $\mathcal{S}_V[M] = 2\pi k \deg(U)$ -/

/-- Coordinate coefficient $\sum_{\sigma \in S_3} \mathrm{sgn}(\sigma)
\mathrm{Tr}(M_{\sigma 0} \partial_{\sigma 1} M_{\sigma 2} + \frac{2}{3}
M_{\sigma 0} M_{\sigma 1} M_{\sigma 2})$ of the Chern--Simons 3-form. -/
noncomputable def chernSimonsFormCoeff (M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (dM : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  ((M 0 * dM 1 2 - M 0 * dM 2 1 + M 1 * dM 2 0 - M 1 * dM 0 2 + M 2 * dM 0 1 - M 2 * dM 1 0) +
    (2 / 3 : ℂ) • (M 0 * M 1 * M 2 - M 0 * M 2 * M 1 + M 1 * M 2 * M 0 -
      M 1 * M 0 * M 2 + M 2 * M 0 * M 1 - M 2 * M 1 * M 0)).trace

/-- Pure-gauge reduction: when $M_\mu$ satisfies the Maurer--Cartan zero-curvature equation
$\partial_\mu M_\nu - \partial_\nu M_\mu = -(M_\mu M_\nu - M_\nu M_\mu)$, the Chern--Simons
3-form coefficient simplifies to $-\mathrm{Tr}(M_0 M_1 M_2 - M_0 M_2 M_1)$. -/
theorem chernSimonsFormCoeff_pureGauge {M : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    {dM : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hmc : ∀ μ ν : Fin 3, dM μ ν - dM ν μ = -(M μ * M ν - M ν * M μ)) :
    chernSimonsFormCoeff M dM = -(M 0 * M 1 * M 2 - M 0 * M 2 * M 1).trace := by
  unfold chernSimonsFormCoeff
  have h12 : M 0 * dM 1 2 - M 0 * dM 2 1 = -(M 0 * M 1 * M 2 - M 0 * M 2 * M 1) := by
    calc
      M 0 * dM 1 2 - M 0 * dM 2 1 = M 0 * (dM 1 2 - dM 2 1) := (mul_sub _ _ _).symm
      _ = -(M 0 * (M 1 * M 2 - M 2 * M 1)) := by rw [hmc 1 2, mul_neg]
      _ = -(M 0 * M 1 * M 2 - M 0 * M 2 * M 1) := by simp only [mul_sub, mul_assoc]
  have h20 : M 1 * dM 2 0 - M 1 * dM 0 2 = -(M 1 * M 2 * M 0 - M 1 * M 0 * M 2) := by
    calc
      M 1 * dM 2 0 - M 1 * dM 0 2 = M 1 * (dM 2 0 - dM 0 2) := (mul_sub _ _ _).symm
      _ = -(M 1 * (M 2 * M 0 - M 0 * M 2)) := by rw [hmc 2 0, mul_neg]
      _ = -(M 1 * M 2 * M 0 - M 1 * M 0 * M 2) := by simp only [mul_sub, mul_assoc]
  have h01 : M 2 * dM 0 1 - M 2 * dM 1 0 = -(M 2 * M 0 * M 1 - M 2 * M 1 * M 0) := by
    calc
      M 2 * dM 0 1 - M 2 * dM 1 0 = M 2 * (dM 0 1 - dM 1 0) := (mul_sub _ _ _).symm
      _ = -(M 2 * (M 0 * M 1 - M 1 * M 0)) := by rw [hmc 0 1, mul_neg]
      _ = -(M 2 * M 0 * M 1 - M 2 * M 1 * M 0) := by simp only [mul_sub, mul_assoc]
  have hcurv : M 0 * dM 1 2 - M 0 * dM 2 1 + M 1 * dM 2 0 - M 1 * dM 0 2 +
      M 2 * dM 0 1 - M 2 * dM 1 0 =
      -(M 0 * M 1 * M 2 - M 0 * M 2 * M 1 + M 1 * M 2 * M 0 -
        M 1 * M 0 * M 2 + M 2 * M 0 * M 1 - M 2 * M 1 * M 0) := by
    calc
      M 0 * dM 1 2 - M 0 * dM 2 1 + M 1 * dM 2 0 - M 1 * dM 0 2 + M 2 * dM 0 1 - M 2 * dM 1 0
        = (M 0 * dM 1 2 - M 0 * dM 2 1) + (M 1 * dM 2 0 - M 1 * dM 0 2) +
            (M 2 * dM 0 1 - M 2 * dM 1 0) := by simp only [sub_eq_add_neg]; abel
      _ = -(M 0 * M 1 * M 2 - M 0 * M 2 * M 1) + -(M 1 * M 2 * M 0 - M 1 * M 0 * M 2) +
            -(M 2 * M 0 * M 1 - M 2 * M 1 * M 0) := by rw [h12, h20, h01]
      _ = -(M 0 * M 1 * M 2 - M 0 * M 2 * M 1 + M 1 * M 2 * M 0 -
            M 1 * M 0 * M 2 + M 2 * M 0 * M 1 - M 2 * M 1 * M 0) := by
          simp only [sub_eq_add_neg, neg_add_rev, neg_neg]; abel
  rw [hcurv]
  have htr1 : (M 1 * M 2 * M 0).trace = (M 0 * M 1 * M 2).trace := by
    simpa [mul_assoc] using Matrix.trace_mul_comm (M 1 * M 2) (M 0)
  have htr2 : (M 2 * M 0 * M 1).trace = (M 0 * M 1 * M 2).trace := by
    simpa [mul_assoc] using Matrix.trace_mul_comm (M 2) (M 0 * M 1)
  have htr3 : (M 1 * M 0 * M 2).trace = (M 0 * M 2 * M 1).trace := by
    simpa [mul_assoc] using Matrix.trace_mul_comm (M 1) (M 0 * M 2)
  have htr4 : (M 2 * M 1 * M 0).trace = (M 0 * M 2 * M 1).trace := by
    simpa [mul_assoc] using Matrix.trace_mul_comm (M 2 * M 1) (M 0)
  simp only [Matrix.trace_add, Matrix.trace_neg, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, htr1, htr2, htr3, htr4]
  ring

/-- Jacobian determinant identity: $\det(M_\mu^a) = 4\sin(2\theta)
\det(\partial(\theta,\phi_\ell,\phi_m)/\partial(x^0,x^1,x^2))$ for the Maurer--Cartan components
`mcCompVec`. -/
theorem det_mcCompVec_eq (θ φℓ φm : ℝ) (dθ dφℓ dφm : Fin 3 → ℝ) :
    (Matrix.of (fun μ : Fin 3 ↦ mcCompVec θ φℓ φm (dθ μ) (dφℓ μ) (dφm μ))).det =
      4 * Real.sin (2 * θ) *
        (Matrix.of (fun μ : Fin 3 ↦ ![dθ μ, dφℓ μ, dφm μ])).det := by
  simp only [mcCompVec, mcComp1, mcComp2, mcComp3, deltaPhiPlus, deltaPhiMinus,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.det_fin_three]
  have hcs : Real.cos (φℓ + φm) ^ 2 + Real.sin (φℓ + φm) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  linear_combination
    (4 * Real.sin (2 * θ) *
      (dθ 0 * (dφℓ 1 * dφm 2 - dφm 1 * dφℓ 2) -
       dφℓ 0 * (dθ 1 * dφm 2 - dφm 1 * dθ 2) +
       dφm 0 * (dθ 1 * dφℓ 2 - dφℓ 1 * dθ 2))) * hcs

/-- Combined pure-gauge Chern--Simons density formula:
$\mathcal{L}_{\mathrm{CS}} = 2 \sin(2\theta) \det(\partial(\theta,\phi_\ell,\phi_m)/\partial x)$
for a pure-gauge paraxial $SU(2)$ connection $M_\mu = U^\dagger \partial_\mu U$. -/
theorem chernSimonsFormCoeff_paraxial (θ φℓ φm : ℝ) (dθ dφℓ dφm : Fin 3 → ℝ)
    {dM : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hmc : ∀ μ ν : Fin 3,
      dM μ ν - dM ν μ =
        -(su2LinComb (mcCompVec θ φℓ φm (dθ μ) (dφℓ μ) (dφm μ)) *
            su2LinComb (mcCompVec θ φℓ φm (dθ ν) (dφℓ ν) (dφm ν)) -
          su2LinComb (mcCompVec θ φℓ φm (dθ ν) (dφℓ ν) (dφm ν)) *
            su2LinComb (mcCompVec θ φℓ φm (dθ μ) (dφℓ μ) (dφm μ)))) :
    chernSimonsFormCoeff
        (fun μ ↦ su2LinComb (mcCompVec θ φℓ φm (dθ μ) (dφℓ μ) (dφm μ))) dM =
      ((2 * Real.sin (2 * θ) *
        (Matrix.of (fun μ : Fin 3 ↦ ![dθ μ, dφℓ μ, dφm μ])).det : ℝ) : ℂ) := by
  have hmat : Matrix.of ![mcCompVec θ φℓ φm (dθ 0) (dφℓ 0) (dφm 0),
      mcCompVec θ φℓ φm (dθ 1) (dφℓ 1) (dφm 1),
      mcCompVec θ φℓ φm (dθ 2) (dφℓ 2) (dφm 2)] =
      Matrix.of (fun μ : Fin 3 ↦ mcCompVec θ φℓ φm (dθ μ) (dφℓ μ) (dφm μ)) := by
    ext i j
    fin_cases i <;> rfl
  rw [chernSimonsFormCoeff_pureGauge hmc, trace_su2LinComb_antisym, neg_neg, hmat,
    det_mcCompVec_eq]
  push_cast
  ring

/-- Polar-angle integral $\int_0^{\pi/2} 2\sin(2\theta)\,d\theta = 2$ underlying the $8\pi^2$
Chern--Simons normalization over $S^2 \times S^1$. -/
theorem integral_two_sin_two_mul :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * Real.sin (2 * θ) = 2 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun x ↦ -Real.cos (2 * x)) (2 * Real.sin (2 * θ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * x)) (-Real.sin (2 * θ) * 2) θ :=
      (Real.hasDerivAt_cos (2 * θ)).comp θ h1
    convert h2.neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hpi : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [hpi, mul_zero, Real.cos_pi, Real.cos_zero]
  norm_num

/-- **Chern--Simons Action Evaluation (Eq. 5a)**:
For a paraxial $SU(2)$ connection of winding degree $d \in \mathbb{Z}$ at integer Chern--Simons
level $k \in \mathbb{Z}$, integrating the Chern--Simons density $\mathcal{L}_{\mathrm{CS}} =
2\sin(2\theta)\,d$ over $(\theta, \varphi, z) \in [0, \pi/2] \times [0, 2\pi]^2$ yields
$\mathcal{S}_V[M] = \frac{k}{4\pi} \int \mathcal{L}_{\mathrm{CS}} = 2\pi k d$. -/
theorem chernSimonsAction_eq_two_pi_mul_k_mul_deg (k d : ℤ) :
    ((k : ℝ) / (4 * Real.pi)) *
      ((∫ θ in (0 : ℝ)..(Real.pi / 2), 2 * Real.sin (2 * θ) * (d : ℝ)) *
        (2 * Real.pi) * (2 * Real.pi)) =
      2 * Real.pi * (k : ℝ) * (d : ℝ) := by
  rw [intervalIntegral.integral_mul_const, integral_two_sin_two_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  norm_num

/-! ### Topological Degree Formula and Parity Classification (Eq. 5b) -/

/-- Integer numerator $m(|\ell|+1) - \ell(|m|+1)$ of the paraxial OAM topological degree. -/
def beamDegreeNum (ℓ m : ℤ) : ℤ :=
  m * (|ℓ| + 1) - ℓ * (|m| + 1)

/-- Topological degree $\deg(U) = \frac{m(|\ell|+1) - \ell(|m|+1)}{2} \in \mathbb{Z}$ when
$m(|\ell|+1) - \ell(|m|+1)$ is even, and $0$ when odd (single-valuedness obstruction). -/
def paraxialBeamDegree (ℓ m : ℤ) : ℤ :=
  if Even (beamDegreeNum ℓ m) then beamDegreeNum ℓ m / 2 else 0

/-- Parity theorem: $m(|\ell|+1) - \ell(|m|+1)$ is even if and only if $\ell$ and $m$ have the
same parity (`Even (m - ℓ)`). -/
theorem even_beamDegreeNum_iff (ℓ m : ℤ) :
    Even (beamDegreeNum ℓ m) ↔ Even (m - ℓ) := by
  unfold beamDegreeNum
  have h1 : m * (|ℓ| + 1) - ℓ * (|m| + 1) = (m * |ℓ| - ℓ * |m|) + (m - ℓ) := by ring
  rw [h1]
  have hev : Even (m * |ℓ| - ℓ * |m|) := by
    rcases le_total 0 ℓ with hℓ | hℓ <;> rcases le_total 0 m with hm | hm
    · rw [abs_of_nonneg hℓ, abs_of_nonneg hm]
      have : m * ℓ - ℓ * m = 0 := by ring
      rw [this]
      exact Even.zero
    · rw [abs_of_nonneg hℓ, abs_of_nonpos hm]
      refine ⟨m * ℓ, ?_⟩
      ring
    · rw [abs_of_nonpos hℓ, abs_of_nonneg hm]
      refine ⟨-(m * ℓ), ?_⟩
      ring
    · rw [abs_of_nonpos hℓ, abs_of_nonpos hm]
      have : m * -ℓ - ℓ * -m = 0 := by ring
      rw [this]
      exact Even.zero
  simp [Int.even_add, hev]

/-- **Uniformly polarized beams ($\ell = m$)**: $\deg(U) = 0$ and $\mathcal{S}_V = 0$. -/
theorem paraxialBeamDegree_uniform (ℓ : ℤ) :
    paraxialBeamDegree ℓ ℓ = 0 := by
  simp [paraxialBeamDegree, beamDegreeNum]

/-- **One-coordinate connection vanishing**: if a connection $M$ depends only on a single
coordinate (e.g. $\varphi$, so $M_0 = M_2 = 0$ and $\partial_0 M_1 = \partial_2 M_1 = 0$), both
$M \wedge dM$ and $M \wedge M \wedge M$ vanish identically, so $\mathcal{L}_{\mathrm{CS}} = 0$. -/
theorem chernSimonsFormCoeff_one_coord_eq_zero (M1 : Matrix (Fin 2) (Fin 2) ℂ) :
    chernSimonsFormCoeff ![0, M1, 0] ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]] = 0 := by
  simp [chernSimonsFormCoeff]

/-- **Radially and azimuthally polarized beams ($\ell = -m$)**: when radial envelopes satisfy
$f_{|-m|} = f_{|m|}$, the mixing angle $\theta(r,z) = \pi/4$ is constant ($\partial_\mu\theta = 0$),
so the Chern--Simons 3-form density vanishes identically ($\mathcal{L}_{\mathrm{CS}} = 0$) even
though `beamDegreeNum (-m) m = 2 * m * (|m| + 1)`. -/
theorem chernSimonsFormCoeff_radial_azimuthal_eq_zero (φℓ φm : ℝ) (dφℓ dφm : Fin 3 → ℝ)
    {dM : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℂ}
    (hmc : ∀ μ ν : Fin 3,
      dM μ ν - dM ν μ =
        -(su2LinComb (mcCompVec (Real.pi / 4) φℓ φm 0 (dφℓ μ) (dφm μ)) *
            su2LinComb (mcCompVec (Real.pi / 4) φℓ φm 0 (dφℓ ν) (dφm ν)) -
          su2LinComb (mcCompVec (Real.pi / 4) φℓ φm 0 (dφℓ ν) (dφm ν)) *
            su2LinComb (mcCompVec (Real.pi / 4) φℓ φm 0 (dφℓ μ) (dφm μ)))) :
    chernSimonsFormCoeff
        (fun μ ↦ su2LinComb (mcCompVec (Real.pi / 4) φℓ φm 0 (dφℓ μ) (dφm μ))) dM = 0 := by
  have hpi : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  have hdet : (Matrix.of (fun μ : Fin 3 ↦ ![(0 : ℝ), dφℓ μ, dφm μ])).det = 0 := by
    simp [Matrix.det_fin_three]
  simp only [chernSimonsFormCoeff_paraxial (Real.pi / 4) φℓ φm (fun _ ↦ 0) dφℓ dφm hmc,
    hpi, Real.sin_pi_div_two, hdet, mul_zero, ofReal_zero]

/-- **Odd-parity beams ($\ell \not\equiv m \pmod 2$)**: $m(|\ell|+1) - \ell(|m|+1)$ is odd, so
$\deg(U) = 0$ and the Chern--Simons topological charge is trivial. -/
theorem paraxialBeamDegree_odd_parity {ℓ m : ℤ} (hodd : ¬ Even (m - ℓ)) :
    paraxialBeamDegree ℓ m = 0 := by
  have h : ¬ Even (beamDegreeNum ℓ m) := by
    rwa [even_beamDegreeNum_iff]
  simp [paraxialBeamDegree, h]

/-- **Even-parity beams ($\ell \equiv m \pmod 2$)**: $2 \deg(U) = m(|\ell|+1) - \ell(|m|+1)$,
yielding genuine 3D topological invariants $\mathcal{S}_V = 2\pi k \deg(U) \neq 0$ whenever
$|\ell| \neq |m|$ and $k \neq 0$. -/
theorem two_mul_paraxialBeamDegree_of_even {ℓ m : ℤ} (heven : Even (m - ℓ)) :
    2 * paraxialBeamDegree ℓ m = beamDegreeNum ℓ m := by
  have h : Even (beamDegreeNum ℓ m) := (even_beamDegreeNum_iff ℓ m).mpr heven
  simp only [paraxialBeamDegree, h, ↓reduceIte]
  exact Int.mul_ediv_cancel' (even_iff_two_dvd.mp h)

/-- Concrete nontrivial 3D hopfion-type parameter choices: $(\ell, m) = (1, 3)$ and $(0, 2)$
both have $\deg(U) = 1$ and $\mathcal{S}_V = 2\pi k \neq 0$ for $k \neq 0$. -/
theorem paraxialBeamDegree_nontrivial_examples :
    paraxialBeamDegree 1 3 = 1 ∧ paraxialBeamDegree 0 2 = 1 := by
  decide

/-- Concrete Errata Item 2 witness for `\label{eq6}`: for a radial/azimuthal mode pair
$(\ell, m) = (-1, 1)$, the algebraic formula yields `paraxialBeamDegree (-1) 1 = 2 ≠ 0`,
whereas the physical Chern--Simons density vanishes identically at constant mixing angle
$\theta = \pi/4$. -/
theorem errata_eq6_radial_azimuthal_discrepancy :
    paraxialBeamDegree (-1) 1 = 2 := by
  decide

end Papers.arxiv_2511_05151
