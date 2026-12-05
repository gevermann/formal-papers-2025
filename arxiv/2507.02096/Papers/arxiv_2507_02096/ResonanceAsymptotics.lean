module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.CapacitancePotential
public import Papers.arxiv_2507_02096.CapacitanceSpectrum
public import Papers.arxiv_2507_02096.RadiationDamping
public import Papers.arxiv_2507_02096.BlockPropagation
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Dispersion Function, Smooth Branches, and Subwavelength Frequency Asymptotics

Fundamental ODE solutions (`odeCos`, `odeSin`), effective propagation matrices (`effResMat`,
`effGapMat`, `effPropPrefix`), characteristic dispersion function `dispersionFn`, smooth
implicit-function frequency branches `scaledResonanceFreq` and `resonanceFreq`, and
$\omega_k(\delta) = \sqrt{\delta\lambda_k} + O(\delta)$ (`resonanceFreq_sub_sqrt_isBigO`) for
Section 2.1 of Ammari, Barandun, Thalhammer, and Uhlmann,
*Competing edge and bulk localisation in non-reciprocal disordered systems* (`arXiv:2507.02096v2`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators Matrix ContDiff

namespace Papers.arxiv_2507_02096

/-! ### Fundamental Solutions via $2 \times 2$ Matrix Exponential -/

section MatrixExp

open scoped Matrix.Norms.Operator

private def odeStepMat (t : ℝ) (mu : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, (t : ℂ)], ![(t : ℂ) * mu, 0]]

private def odeExpMat (t : ℝ) (mu : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp (odeStepMat t mu)

/-- Fundamental cosine solution $\mathrm{odeCos}(t, \mu)$ of $y'' = \mu y$ with
$y(0) = 1$, $y'(0) = 0$. -/
def odeCos (t : ℝ) (mu : ℂ) : ℂ := odeExpMat t mu 0 0

/-- Fundamental sine solution $\mathrm{odeSin}(t, \mu)$ of $y'' = \mu y$ with
$y(0) = 0$, $y'(0) = 1$. -/
def odeSin (t : ℝ) (mu : ℂ) : ℂ := odeExpMat t mu 0 1

private def matOfCLM : (ℂ × ℂ × ℂ × ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ Matrix.of ![![q.1, q.2.1], ![q.2.2.1, q.2.2.2]]
      map_add' := fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> rfl
      map_smul' := fun _ _ ↦ by ext i j; fin_cases i <;> fin_cases j <;> rfl }

private def entryProjCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private def matConjRingHom : Matrix (Fin 2) (Fin 2) ℂ →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun A := A.map (starRingEnd ℂ)
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by ext i j; simp [Matrix.mul_apply]
  map_zero' := by ext i j; simp
  map_add' A B := by ext i j; simp

private lemma continuous_matConjRingHom : Continuous matConjRingHom := by
  have heq : (matConjRingHom : Matrix (Fin 2) (Fin 2) ℂ → _) = fun A ↦ matOfCLM
      (star (entryProjCLM 0 0 A), star (entryProjCLM 0 1 A),
        star (entryProjCLM 1 0 A), star (entryProjCLM 1 1 A)) := by
    ext A i j; fin_cases i <;> fin_cases j <;> rfl
  have hc (a b : Fin 2) : Continuous fun A ↦ star (entryProjCLM a b A) :=
    Complex.continuous_conj.comp (entryProjCLM a b).continuous
  rw [heq]
  exact matOfCLM.continuous.comp ((hc 0 0).prodMk ((hc 0 1).prodMk ((hc 1 0).prodMk (hc 1 1))))

private lemma contDiff_odeExpMat : ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦ odeExpMat p.1 p.2) := by
  have hmat : (fun p : ℝ × ℂ ↦ odeStepMat p.1 p.2) = fun p : ℝ × ℂ ↦
      matOfCLM (0, (p.1 : ℂ), (p.1 : ℂ) * p.2, 0) := by
    ext p i j; fin_cases i <;> fin_cases j <;> rfl
  have hstep : ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦ odeStepMat p.1 p.2) := by
    rw [hmat]; exact matOfCLM.contDiff.comp ((contDiff_const (c := (0 : ℂ))).prodMk
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk
        (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd).prodMk contDiff_const)))
  exact (NormedSpace.contDiff_exp (𝕂 := ℝ) (A := Matrix (Fin 2) (Fin 2) ℂ)).comp hstep

/-- Joint $C^\infty$ smoothness of `odeCos` on $\mathbb{R} \times \mathbb{C}$. -/
theorem contDiff_odeCos : ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦ odeCos p.1 p.2) :=
  (entryProjCLM 0 0).contDiff.comp contDiff_odeExpMat

/-- Joint $C^\infty$ smoothness of `odeSin` on $\mathbb{R} \times \mathbb{C}$. -/
theorem contDiff_odeSin : ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦ odeSin p.1 p.2) :=
  (entryProjCLM 0 1).contDiff.comp contDiff_odeExpMat

private lemma hasDerivAt_odeExpMat (t : ℝ) (mu : ℂ) :
    HasDerivAt (fun s : ℝ ↦ odeExpMat s mu)
      (odeExpMat t mu * Matrix.of ![![(0 : ℂ), 1], ![mu, 0]]) t := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![mu, 0]]
  have hstep (s : ℝ) : odeStepMat s mu = s • J := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [odeStepMat, J, Complex.real_smul]
  refine ((hasDerivAt_exp_smul_const (𝕂 := ℝ) J t).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by dsimp; rw [odeExpMat, hstep s]; congr 1)).congr_deriv ?_
  dsimp; rw [odeExpMat, hstep t]; congr 1

/-- Time derivative $(\partial_t \mathrm{odeCos})(t, \mu) = \mu\,\mathrm{odeSin}(t, \mu)$. -/
theorem hasDerivAt_odeCos (t : ℝ) (mu : ℂ) :
    HasDerivAt (fun s : ℝ ↦ odeCos s mu) (mu * odeSin t mu) t := by
  have h := (entryProjCLM 0 0).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_odeExpMat t mu)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  change (odeExpMat t mu * Matrix.of ![![(0 : ℂ), 1], ![mu, 0]]) 0 0 = mu * odeSin t mu
  simp [odeSin, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Time derivative $(\partial_t \mathrm{odeSin})(t, \mu) = \mathrm{odeCos}(t, \mu)$. -/
theorem hasDerivAt_odeSin (t : ℝ) (mu : ℂ) :
    HasDerivAt (fun s : ℝ ↦ odeSin s mu) (odeCos t mu) t := by
  have h := (entryProjCLM 0 1).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_odeExpMat t mu)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  change (odeExpMat t mu * Matrix.of ![![(0 : ℂ), 1], ![mu, 0]]) 0 1 = odeCos t mu
  simp [odeCos, Matrix.mul_apply, Fin.sum_univ_two]

private lemma odeExpMat_conj (t : ℝ) (mu : ℂ) :
    odeExpMat t (starRingEnd ℂ mu) = (odeExpMat t mu).map (starRingEnd ℂ) := by
  have hstep : odeStepMat t (starRingEnd ℂ mu) = matConjRingHom (odeStepMat t mu) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [odeStepMat, matConjRingHom]
  rw [odeExpMat, odeExpMat, hstep]
  exact (NormedSpace.map_exp matConjRingHom continuous_matConjRingHom (odeStepMat t mu)).symm

/-- Conjugation symmetry
$\mathrm{odeCos}(t, \overline{\mu}) = \overline{\mathrm{odeCos}(t, \mu)}$. -/
theorem odeCos_conj (t : ℝ) (mu : ℂ) :
    odeCos t (starRingEnd ℂ mu) = starRingEnd ℂ (odeCos t mu) := by
  rw [odeCos, odeCos, odeExpMat_conj]; rfl

/-- Conjugation symmetry
$\mathrm{odeSin}(t, \overline{\mu}) = \overline{\mathrm{odeSin}(t, \mu)}$. -/
theorem odeSin_conj (t : ℝ) (mu : ℂ) :
    odeSin t (starRingEnd ℂ mu) = starRingEnd ℂ (odeSin t mu) := by
  rw [odeSin, odeSin, odeExpMat_conj]; rfl

/-- Initial value $\mathrm{odeCos}(0, \mu) = 1$. -/
@[simp] lemma odeCos_zero (mu : ℂ) : odeCos 0 mu = 1 := by
  have h0 : odeStepMat 0 mu = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [odeStepMat]
  simp [odeCos, odeExpMat, h0, NormedSpace.exp_zero]

/-- Initial value $\mathrm{odeSin}(0, \mu) = 0$. -/
@[simp] lemma odeSin_zero (mu : ℂ) : odeSin 0 mu = 0 := by
  have h0 : odeStepMat 0 mu = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [odeStepMat]
  simp [odeSin, odeExpMat, h0, NormedSpace.exp_zero]

end MatrixExp

/-- Zero-parameter evaluation $\mathrm{odeCos}(t, 0) = 1$. -/
@[simp] lemma odeCos_zero_mu (t : ℝ) : odeCos t 0 = 1 := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ odeCos r 0) 0 s := by simpa using hasDerivAt_odeCos s 0
  simpa using is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Zero-parameter evaluation $\mathrm{odeSin}(t, 0) = t$. -/
@[simp] lemma odeSin_zero_mu (t : ℝ) : odeSin t 0 = (t : ℂ) := by
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ ↦ odeSin r 0 - (r : ℂ)) 0 s := by
    have h1 := hasDerivAt_odeSin s 0; rw [odeCos_zero_mu] at h1
    refine ((h1.sub (Complex.ofRealCLM.hasFDerivAt (x := s)).hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)
  simpa [sub_eq_zero] using is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0

private lemma ode_exp_comb_eq_one {c a : ℂ} (hc : c ^ 2 = a ^ 2) (t : ℝ) :
    Complex.exp (-c * (t : ℂ)) * (odeCos t (a ^ 2) + c * odeSin t (a ^ 2)) = 1 := by
  let f : ℝ → ℂ := fun s ↦ Complex.exp (-c * (s : ℂ)) * (odeCos s (a ^ 2) + c * odeSin s (a ^ 2))
  have hfd (s : ℝ) : HasDerivAt f 0 s := by
    refine (((Complex.ofRealCLM.hasFDerivAt (x := s)).hasDerivAt.const_mul (-c)).cexp.mul
      (((hasDerivAt_odeCos s (a ^ 2)).add ((hasDerivAt_odeSin s (a ^ 2)).const_mul
        c)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))).congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, Pi.add_apply]
    linear_combination -Complex.exp (-c * (s : ℂ)) * odeSin s (a ^ 2) * hc
  simpa [f] using is_const_of_deriv_eq_zero (fun s ↦ (hfd s).differentiableAt)
    (fun s ↦ (hfd s).deriv) t 0

/-- Exact exponential identities for $\mathrm{odeCos}$ and $\mathrm{odeSin}$ at
$\mu = (\gamma/2)^2$. -/
lemma ode_sq_half_identities (gamma t : ℝ) :
    Complex.exp (-(gamma : ℂ) * (t : ℂ) / 2) *
        (odeCos t (((gamma : ℂ) / 2) ^ 2) +
          ((gamma : ℂ) / 2) * odeSin t (((gamma : ℂ) / 2) ^ 2)) = 1 ∧
    Complex.exp (-(gamma : ℂ) * (t : ℂ) / 2) *
        (odeCos t (((gamma : ℂ) / 2) ^ 2) -
          ((gamma : ℂ) / 2) * odeSin t (((gamma : ℂ) / 2) ^ 2)) =
      Complex.exp (-(gamma : ℂ) * (t : ℂ)) := by
  set a : ℂ := (gamma : ℂ) / 2
  have h1 := ode_exp_comb_eq_one (c := a) (a := a) rfl t
  have h2 := ode_exp_comb_eq_one (c := -a) (a := a) (neg_sq a) t
  have harg : -(gamma : ℂ) * (t : ℂ) / 2 = -a * (t : ℂ) := by dsimp [a]; ring
  refine ⟨by rwa [harg], ?_⟩
  have he : Complex.exp (-(gamma : ℂ) * (t : ℂ) / 2) *
      (odeCos t (a ^ 2) - a * odeSin t (a ^ 2)) =
      Complex.exp (-(gamma : ℂ) * (t : ℂ)) *
        (Complex.exp (-(-a) * (t : ℂ)) * (odeCos t (a ^ 2) + (-a) * odeSin t (a ^ 2))) := by
    have hexp : Complex.exp (-(gamma : ℂ) * (t : ℂ) / 2) =
        Complex.exp (-(gamma : ℂ) * (t : ℂ)) * Complex.exp (-(-a) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp [a]; ring
    rw [hexp, mul_assoc]; ring
  rw [he, h2, mul_one]

/-- Gauge capacitance ratio identity $e^{-\gamma t/2} \mathrm{odeSin}(t, (\gamma/2)^2) =
t / \zeta(\gamma t)$ for $t > 0$. -/
lemma odeSin_sq_half_eq_div_zeta (gamma : ℝ) {t : ℝ} (ht : 0 < t) :
    Complex.exp (-(gamma : ℂ) * (t : ℂ) / 2) * odeSin t (((gamma : ℂ) / 2) ^ 2) =
      ((t / zeta (gamma * t) : ℝ) : ℂ) := by
  by_cases hg : gamma = 0
  · subst hg; simp
  · have hgt : gamma * t ≠ 0 := mul_ne_zero hg ht.ne'
    have hids := ode_sq_half_identities gamma t
    have hsub : (Complex.exp (-(gamma : ℂ) * (t : ℂ) / 2) *
        odeSin t (((gamma : ℂ) / 2) ^ 2)) * (gamma : ℂ) =
        1 - Complex.exp (-(gamma : ℂ) * (t : ℂ)) := by linear_combination hids.1 - hids.2
    have hgc : (gamma : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg
    have hexp : Complex.exp (-(gamma : ℂ) * (t : ℂ)) = (Real.exp (-(gamma * t)) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hne : 1 - Real.exp (-(gamma * t)) ≠ 0 := fun h0 ↦
      hgt (neg_eq_zero.mp ((Real.exp_eq_one_iff _).mp (by linarith)))
    rw [eq_div_of_mul_eq hgc hsub, zeta_of_ne_zero hgt, hexp]; push_cast
    field_simp [hgc, Complex.ofReal_ne_zero.mpr ht.ne', Complex.ofReal_ne_zero.mpr hne]

/-! ### Effective Propagation Matrices and Characteristic Dispersion Function -/

/-- Effective single-resonator $2 \times 2$ propagation matrix mapping
$(u(x_i^{\mathsf{L}}), u'_-(x_i^{\mathsf{L}}))^\top$ to
$(u(x_i^{\mathsf{R}}), u'_+(x_i^{\mathsf{R}}))^\top$. -/
def effResMat {N : ℕ} (c : ResonatorChain N) (i : Fin N) (eps : ℝ) (w : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let g := (c.gamma i : ℂ); let ell := c.ell i
  let mu := (g / 2) ^ 2 - ((eps : ℂ) ^ 2 * w ^ 2) / ((c.speed i : ℂ) ^ 2)
  Complex.exp (-g * (ell : ℂ) / 2) •
    Matrix.of ![![odeCos ell mu + (g / 2) * odeSin ell mu, (eps : ℂ) ^ 2 * odeSin ell mu],
                ![-(w ^ 2 / ((c.speed i : ℂ) ^ 2)) * odeSin ell mu,
                  odeCos ell mu - (g / 2) * odeSin ell mu]]

/-- Definitional formula for `effResMat`. -/
lemma effResMat_def {N : ℕ} (c : ResonatorChain N) (i : Fin N) (eps : ℝ) (w : ℂ) :
    effResMat c i eps w =
      let g := (c.gamma i : ℂ); let ell := c.ell i
      let mu := (g / 2) ^ 2 - ((eps : ℂ) ^ 2 * w ^ 2) / ((c.speed i : ℂ) ^ 2)
      Complex.exp (-g * (ell : ℂ) / 2) •
        Matrix.of ![![odeCos ell mu + (g / 2) * odeSin ell mu, (eps : ℂ) ^ 2 * odeSin ell mu],
                    ![-(w ^ 2 / ((c.speed i : ℂ) ^ 2)) * odeSin ell mu,
                      odeCos ell mu - (g / 2) * odeSin ell mu]] := by rfl

/-- Effective gap $2 \times 2$ propagation matrix across spacing $s_i$. -/
def effGapMat {N : ℕ} (c : ResonatorChain N) (v : ℝ) (i : Fin N) (eps : ℝ) (w : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  let s := c.spacing i; let q := ((eps : ℂ) ^ 2 * w ^ 2) / ((v : ℂ) ^ 2)
  Matrix.of ![![odeCos s (-q), odeSin s (-q)], ![-q * odeSin s (-q), odeCos s (-q)]]

/-- Definitional formula for `effGapMat`. -/
lemma effGapMat_def {N : ℕ} (c : ResonatorChain N) (v : ℝ) (i : Fin N) (eps : ℝ) (w : ℂ) :
    effGapMat c v i eps w =
      let s := c.spacing i; let q := ((eps : ℂ) ^ 2 * w ^ 2) / ((v : ℂ) ^ 2)
      Matrix.of ![![odeCos s (-q), odeSin s (-q)], ![-q * odeSin s (-q), odeCos s (-q)]] := by rfl

/-- Prefix product of effective resonator-plus-gap matrices across the first $m$ resonators. -/
def effPropPrefix {N : ℕ} (c : ResonatorChain N) (v : ℝ) (eps : ℝ) (w : ℂ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | m + 1 =>
      if hm : m < N then
        effGapMat c v ⟨m, hm⟩ eps w * effResMat c ⟨m, hm⟩ eps w * effPropPrefix c v eps w m
      else effPropPrefix c v eps w m

/-- Base case `effPropPrefix ... 0 = 1`. -/
@[simp] lemma effPropPrefix_zero {N : ℕ} (c : ResonatorChain N) (v : ℝ) (eps : ℝ) (w : ℂ) :
    effPropPrefix c v eps w 0 = 1 := by rfl

/-- Recursive step for `effPropPrefix`. -/
lemma effPropPrefix_succ {N : ℕ} (c : ResonatorChain N) (v : ℝ) (eps : ℝ) (w : ℂ) (m : ℕ) :
    effPropPrefix c v eps w (m + 1) =
      if hm : m < N then
        effGapMat c v ⟨m, hm⟩ eps w * effResMat c ⟨m, hm⟩ eps w * effPropPrefix c v eps w m
      else effPropPrefix c v eps w m := by rfl

/-- State vector $(u(x_i^{\mathsf{L}}), u'_-(x_i^{\mathsf{L}}))^\top$ at the left extremity of
resonator $i$ with initial amplitude $a_0$ at $x_0^{\mathsf{L}}$. -/
def effStateL {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ) (i : Fin N) :
    Fin 2 → ℂ :=
  (effPropPrefix c v eps w (i : ℕ)).mulVec (a0 • ![1, -Complex.I * ((eps : ℂ) * w / (v : ℂ))])

/-- Definitional formula for `effStateL`. -/
lemma effStateL_def {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ) (i : Fin N) :
    effStateL c v a0 eps w i =
      (effPropPrefix c v eps w (i : ℕ)).mulVec
        (a0 • ![1, -Complex.I * ((eps : ℂ) * w / (v : ℂ))]) := by rfl

/-- Homogeneity of `effStateL` in the initial amplitude $a_0$. -/
lemma effStateL_smul {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ)
    (i : Fin N) : effStateL c v a0 eps w i = a0 • effStateL c v 1 eps w i := by
  rw [effStateL_def, effStateL_def, one_smul, Matrix.mulVec_smul]

/-- State vector $(u(x_i^{\mathsf{R}}), u'_+(x_i^{\mathsf{R}}))^\top$ at the right extremity of
resonator $i$. -/
def effStateR {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ) (i : Fin N) :
    Fin 2 → ℂ :=
  (effResMat c i eps w).mulVec (effStateL c v a0 eps w i)

/-- Definitional formula for `effStateR`. -/
lemma effStateR_def {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ) (i : Fin N) :
    effStateR c v a0 eps w i = (effResMat c i eps w).mulVec (effStateL c v a0 eps w i) := by rfl

/-- Homogeneity of `effStateR` in the initial amplitude $a_0$. -/
lemma effStateR_smul {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (eps : ℝ) (w : ℂ)
    (i : Fin N) : effStateR c v a0 eps w i = a0 • effStateR c v 1 eps w i := by
  rw [effStateR_def, effStateR_def, effStateL_smul, Matrix.mulVec_smul]

/-- Characteristic dispersion function $F(\varepsilon, \tilde{w}) = u'_+(x_{N-1}^{\mathsf{R}}) -
i (\varepsilon \tilde{w} / v) u(x_{N-1}^{\mathsf{R}})$ normalized by $u(x_0^{\mathsf{L}}) = 1$. -/
def dispersionFn {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (p : ℝ × ℂ) : ℂ :=
  let st := effStateR c v 1 p.1 p.2 ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  st 1 - Complex.I * ((p.1 : ℂ) * p.2 / (v : ℂ)) * st 0

/-- Definitional formula for `dispersionFn`. -/
lemma dispersionFn_def {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (p : ℝ × ℂ) :
    dispersionFn hN c v p =
      (effStateR c v 1 p.1 p.2 ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) 1 -
        Complex.I * ((p.1 : ℂ) * p.2 / (v : ℂ)) *
          (effStateR c v 1 p.1 p.2 ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩) 0 := by rfl

section SmoothStates

open scoped Matrix.Norms.Operator

private lemma contDiff_effResMat {N : ℕ} (c : ResonatorChain N) (i : Fin N) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦ effResMat c i p.1 p.2) := by
  let mu : ℝ × ℂ → ℂ := fun p ↦
    ((c.gamma i : ℂ) / 2) ^ 2 - ((p.1 : ℂ) ^ 2 * p.2 ^ 2) / ((c.speed i : ℂ) ^ 2)
  have hmu : ContDiff ℝ ⊤ mu := (contDiff_const (c := ((c.gamma i : ℂ) / 2) ^ 2)).sub
    ((((Complex.ofRealCLM.contDiff.comp contDiff_fst).pow 2).mul (contDiff_snd.pow 2)).div_const _)
  have hcos := contDiff_odeCos.comp ((contDiff_const (c := c.ell i)).prodMk hmu)
  have hsin := contDiff_odeSin.comp ((contDiff_const (c := c.ell i)).prodMk hmu)
  let g2 : ℂ := (c.gamma i : ℂ) / 2
  let esc : ℂ := Complex.exp (-(c.gamma i : ℂ) * (c.ell i : ℂ) / 2)
  have hmat : (fun p : ℝ × ℂ ↦ effResMat c i p.1 p.2) = fun p : ℝ × ℂ ↦ esc • matOfCLM
      (odeCos (c.ell i) (mu p) + g2 * odeSin (c.ell i) (mu p),
        (p.1 : ℂ) ^ 2 * odeSin (c.ell i) (mu p),
        -(p.2 ^ 2 / ((c.speed i : ℂ) ^ 2)) * odeSin (c.ell i) (mu p),
        odeCos (c.ell i) (mu p) - g2 * odeSin (c.ell i) (mu p)) := by
    ext p a b; fin_cases a <;> fin_cases b <;> simp [effResMat_def, mu, g2, esc, matOfCLM]
  rw [hmat]; exact (contDiff_const (c := esc)).smul (matOfCLM.contDiff.comp
    ((hcos.add ((contDiff_const (c := g2)).mul hsin)).prodMk
      ((((Complex.ofRealCLM.contDiff.comp contDiff_fst).pow 2).mul hsin).prodMk
        ((((contDiff_snd.pow 2).div_const ((c.speed i : ℂ) ^ 2)).neg.mul hsin).prodMk
          (hcos.sub ((contDiff_const (c := g2)).mul hsin))))))

private lemma contDiff_effGapMat {N : ℕ} (c : ResonatorChain N) (v : ℝ) (i : Fin N) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦ effGapMat c v i p.1 p.2) := by
  let q : ℝ × ℂ → ℂ := fun p ↦ ((p.1 : ℂ) ^ 2 * p.2 ^ 2) / ((v : ℂ) ^ 2)
  have hq : ContDiff ℝ ⊤ q :=
    (((Complex.ofRealCLM.contDiff.comp contDiff_fst).pow 2).mul (contDiff_snd.pow 2)).div_const _
  have hcos := contDiff_odeCos.comp ((contDiff_const (c := c.spacing i)).prodMk hq.neg)
  have hsin := contDiff_odeSin.comp ((contDiff_const (c := c.spacing i)).prodMk hq.neg)
  have hmat : (fun p : ℝ × ℂ ↦ effGapMat c v i p.1 p.2) = fun p : ℝ × ℂ ↦ matOfCLM
      (odeCos (c.spacing i) (-q p), odeSin (c.spacing i) (-q p),
        -q p * odeSin (c.spacing i) (-q p), odeCos (c.spacing i) (-q p)) := by
    ext p a b; fin_cases a <;> fin_cases b <;> simp [effGapMat_def, q, matOfCLM]
  rw [hmat]; exact matOfCLM.contDiff.comp
    (hcos.prodMk (hsin.prodMk ((hq.neg.mul hsin).prodMk hcos)))

private lemma contDiff_effPropPrefix {N : ℕ} (c : ResonatorChain N) (v : ℝ) (m : ℕ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦ effPropPrefix c v p.1 p.2 m) := by
  induction m with
  | zero => exact contDiff_const
  | succ m ih =>
    simp only [effPropPrefix_succ]; split_ifs with hm
    · let mB := (ContinuousLinearMap.mul ℝ
        (Matrix (Fin 2) (Fin 2) ℂ)).isBoundedBilinearMap.contDiff (n := ⊤)
      exact mB.comp ((mB.comp ((contDiff_effGapMat c v ⟨m, hm⟩).prodMk
        (contDiff_effResMat c ⟨m, hm⟩))).prodMk ih)
    · exact ih

private lemma contDiff_matMulVec {f : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {g : ℝ × ℂ → Fin 2 → ℂ} (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g) :
    ContDiff ℝ ⊤ (fun p ↦ (f p).mulVec (g p)) := by
  refine contDiff_pi.mpr fun a ↦ ?_
  have heq : (fun p ↦ (f p).mulVec (g p) a) = fun p ↦
      entryProjCLM a 0 (f p) * g p 0 + entryProjCLM a 1 (f p) * g p 1 := by
    ext p; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; rfl
  rw [heq]; exact (((entryProjCLM a 0).contDiff.comp hf).mul (contDiff_pi.mp hg 0)).add
    (((entryProjCLM a 1).contDiff.comp hf).mul (contDiff_pi.mp hg 1))

/-- Joint $C^\infty$ smoothness of `effStateL` on $\mathbb{R} \times \mathbb{C}$. -/
theorem contDiff_effStateL {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (i : Fin N) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦ effStateL c v a0 p.1 p.2 i) := by
  refine contDiff_matMulVec (contDiff_effPropPrefix c v (i : ℕ)) (contDiff_pi.mpr fun a ↦ ?_)
  fin_cases a
  · simpa using contDiff_const (c := a0)
  · simpa using contDiff_const.mul (contDiff_const.neg.mul
      (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd).div_const (v : ℂ)))

/-- Joint $C^\infty$ smoothness of `effStateR` on $\mathbb{R} \times \mathbb{C}$. -/
theorem contDiff_effStateR {N : ℕ} (c : ResonatorChain N) (v : ℝ) (a0 : ℂ) (i : Fin N) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦ effStateR c v a0 p.1 p.2 i) :=
  contDiff_matMulVec (contDiff_effResMat c i) (contDiff_effStateL c v a0 i)

end SmoothStates

/-- Joint $C^\infty$ smoothness of `dispersionFn` on $\mathbb{R} \times \mathbb{C}$. -/
theorem contDiff_dispersionFn {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) :
    ContDiff ℝ ⊤ (dispersionFn hN c v) := by
  have hR := contDiff_effStateR c v 1 ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hcoef : ContDiff ℝ ⊤ (fun p : ℝ × ℂ ↦ Complex.I * ((p.1 : ℂ) * p.2 / (v : ℂ))) :=
    contDiff_const.mul
      (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd).div_const _)
  exact (contDiff_pi.mp hR 1).sub (hcoef.mul (contDiff_pi.mp hR 0))

/-! ### Conjugate Symmetry under $(-\varepsilon, \overline{\tilde{w}})$ -/

/-- Conjugation symmetry of `effResMat`. -/
lemma effResMat_neg_conj {N : ℕ} (c : ResonatorChain N) (i : Fin N) (eps : ℝ) (w : ℂ) :
    effResMat c i (-eps) (starRingEnd ℂ w) = (effResMat c i eps w).map (starRingEnd ℂ) := by
  set mu := ((c.gamma i : ℂ) / 2) ^ 2 - ((eps : ℂ) ^ 2 * w ^ 2) / ((c.speed i : ℂ) ^ 2)
  have hmu : ((c.gamma i : ℂ) / 2) ^ 2 -
      ((eps : ℂ) ^ 2 * (starRingEnd ℂ w) ^ 2) / ((c.speed i : ℂ) ^ 2) = starRingEnd ℂ mu := by
    simp [mu, Complex.conj_ofReal, map_ofNat]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [effResMat_def, Matrix.smul_apply, Matrix.of_apply, Matrix.map_apply, smul_eq_mul,
      Complex.ofReal_neg, neg_sq] <;> dsimp
  all_goals first | rw [hmu, odeCos_conj, odeSin_conj] | rw [hmu, odeSin_conj]
  all_goals simp [mu, Complex.conj_ofReal, map_ofNat, ← Complex.exp_conj]

/-- Conjugation symmetry of `effGapMat`. -/
lemma effGapMat_neg_conj {N : ℕ} (c : ResonatorChain N) (v : ℝ) (i : Fin N) (eps : ℝ) (w : ℂ) :
    effGapMat c v i (-eps) (starRingEnd ℂ w) = (effGapMat c v i eps w).map (starRingEnd ℂ) := by
  set q := ((eps : ℂ) ^ 2 * w ^ 2) / ((v : ℂ) ^ 2)
  have hq : -(((eps : ℂ) ^ 2 * (starRingEnd ℂ w) ^ 2) / ((v : ℂ) ^ 2)) = starRingEnd ℂ (-q) := by
    simp [q, Complex.conj_ofReal]
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [effGapMat_def, Matrix.of_apply, Matrix.map_apply,
      Complex.ofReal_neg, neg_sq] <;> dsimp
  · rw [hq, odeCos_conj]
  · rw [hq, odeSin_conj]
  · rw [hq, odeSin_conj]; simp [q, Complex.conj_ofReal]
  · rw [hq, odeCos_conj]

/-- Conjugation symmetry of `effPropPrefix`. -/
lemma effPropPrefix_neg_conj {N : ℕ} (c : ResonatorChain N) (v : ℝ) (eps : ℝ) (w : ℂ) (m : ℕ) :
    effPropPrefix c v (-eps) (starRingEnd ℂ w) m =
      (effPropPrefix c v eps w m).map (starRingEnd ℂ) := by
  induction m with
  | zero => ext a b; fin_cases a <;> fin_cases b <;> simp
  | succ m ih =>
    simp only [effPropPrefix_succ]; split_ifs with hm
    · rw [effGapMat_neg_conj, effResMat_neg_conj, ih]
      ext a b; simp [Matrix.mul_apply, Fin.sum_univ_two]
    · exact ih

/-- Conjugation symmetry of `effStateL` for real initial amplitude $a_0 \in \mathbb{R}$. -/
lemma effStateL_neg_conj {N : ℕ} (c : ResonatorChain N) (v a0 : ℝ) (eps : ℝ) (w : ℂ) (i : Fin N) :
    effStateL c v (a0 : ℂ) (-eps) (starRingEnd ℂ w) i =
      fun j ↦ starRingEnd ℂ (effStateL c v (a0 : ℂ) eps w i j) := by
  ext j; rw [effStateL_def, effStateL_def, effPropPrefix_neg_conj]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.conj_ofReal, neg_div, mul_neg]

/-- Conjugation symmetry of `effStateR` for real initial amplitude $a_0 \in \mathbb{R}$. -/
lemma effStateR_neg_conj {N : ℕ} (c : ResonatorChain N) (v a0 : ℝ) (eps : ℝ) (w : ℂ) (i : Fin N) :
    effStateR c v (a0 : ℂ) (-eps) (starRingEnd ℂ w) i =
      fun j ↦ starRingEnd ℂ (effStateR c v (a0 : ℂ) eps w i j) := by
  ext j; rw [effStateR_def, effStateR_def, effResMat_neg_conj, effStateL_neg_conj]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Conjugation symmetry $F(-\varepsilon, \overline{\tilde{w}}) =
\overline{F(\varepsilon, \tilde{w})}$. -/
lemma dispersionFn_neg_conj {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v eps : ℝ) (w : ℂ) :
    dispersionFn hN c v (-eps, starRingEnd ℂ w) = starRingEnd ℂ (dispersionFn hN c v (eps, w)) := by
  rw [dispersionFn_def, dispersionFn_def]; dsimp only
  rw [← Complex.ofReal_one, effStateR_neg_conj]; simp [Complex.conj_ofReal, neg_div, mul_neg]

/-! ### Polynomial Structure and Spectral Simplicity at $\varepsilon = 0$ -/

private def propMatPoly {N : ℕ} (c : ResonatorChain N) (i : Fin N) :
    Matrix (Fin 2) (Fin 2) (Polynomial ℝ) :=
  let a := c.ell i / (zeta (c.gamma i * c.ell i) * c.speed i ^ 2)
  Matrix.of ![![1 - Polynomial.C (c.spacing i * a) * Polynomial.X,
                Polynomial.C (Real.exp (-c.gamma i * c.ell i) * c.spacing i)],
              ![Polynomial.C (-a) * Polynomial.X, Polynomial.C (Real.exp (-c.gamma i * c.ell i))]]

private def propPrefixPoly {N : ℕ} (c : ResonatorChain N) :
    ℕ → Matrix (Fin 2) (Fin 2) (Polynomial ℝ)
  | 0 => 1
  | m + 1 => if hm : m < N then propMatPoly c ⟨m, hm⟩ * propPrefixPoly c m else propPrefixPoly c m

private def propPoly {N : ℕ} (c : ResonatorChain N) : Polynomial ℝ := propPrefixPoly c N 1 0

private lemma eval_propPrefixPoly {N : ℕ} (c : ResonatorChain N) (lam : ℝ) (m : ℕ) :
    (propPrefixPoly c m).map (Polynomial.eval lam) = c.propPrefix lam m := by
  induction m with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [propPrefixPoly]
  | succ m ih =>
    simp only [propPrefixPoly, ResonatorChain.propPrefix_succ]; split_ifs with hm
    · rw [← ih]; ext i j
      have hmat (a b : Fin 2) :
          Polynomial.eval lam (propMatPoly c ⟨m, hm⟩ a b) = c.propMatAt ⟨m, hm⟩ lam a b := by
        fin_cases a <;> fin_cases b <;>
          simp [propMatPoly, ResonatorChain.propMatAt_def, propMat_def]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hmat]
    · exact ih

/-- Evaluation of `effResMat` at $\varepsilon = 0$. -/
lemma effResMat_zero {N : ℕ} (c : ResonatorChain N) (i : Fin N) (w : ℂ) :
    effResMat c i 0 w =
      Matrix.of ![![(1 : ℂ), 0],
        ![-((c.ell i / (zeta (c.gamma i * c.ell i) * c.speed i ^ 2) : ℝ) : ℂ) * w ^ 2,
          (Real.exp (-c.gamma i * c.ell i) : ℂ)]] := by
  have hids := ode_sq_half_identities (c.gamma i) (c.ell i)
  have hsin := odeSin_sq_half_eq_div_zeta (c.gamma i) (c.ell_pos i)
  have hexp : -(c.gamma i : ℂ) * (c.ell i : ℂ) / 2 = -((c.gamma i : ℂ) * (c.ell i : ℂ)) / 2 := by
    ring
  ext a b; fin_cases a <;> fin_cases b <;>
    simp only [effResMat_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Complex.ofReal_zero, zero_pow two_ne_zero, zero_mul, zero_div, sub_zero, neg_mul] <;> dsimp
  · rw [← hexp]; exact hids.1
  · simp
  · rw [mul_neg, mul_comm (w ^ 2 / _), ← mul_assoc, ← hexp, hsin]; push_cast; ring
  · rw [← hexp, hids.2, Complex.ofReal_exp]; congr 1; push_cast; ring

/-- Evaluation of `effGapMat` at $\varepsilon = 0$. -/
lemma effGapMat_zero {N : ℕ} (c : ResonatorChain N) (v : ℝ) (i : Fin N) (w : ℂ) :
    effGapMat c v i 0 w = Matrix.of ![![(1 : ℂ), (c.spacing i : ℂ)], ![0, 1]] := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [effGapMat_def]

private lemma effPropPrefix_zero_eq_poly {N : ℕ} (c : ResonatorChain N) (v : ℝ) (w : ℂ) (m : ℕ) :
    effPropPrefix c v 0 w m =
      (propPrefixPoly c m).map (fun p ↦ (p.map (algebraMap ℝ ℂ)).eval (w ^ 2)) := by
  induction m with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [propPrefixPoly]
  | succ m ih =>
    simp only [effPropPrefix_succ, propPrefixPoly]; split_ifs with hm
    · rw [ih, effGapMat_zero, effResMat_zero]
      have hprod : Matrix.of ![![(1 : ℂ), (c.spacing ⟨m, hm⟩ : ℂ)], ![0, 1]] *
          Matrix.of ![![(1 : ℂ), 0],
            ![-((c.ell ⟨m, hm⟩ / (zeta (c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) *
                c.speed ⟨m, hm⟩ ^ 2) : ℝ) : ℂ) * w ^ 2,
              (Real.exp (-c.gamma ⟨m, hm⟩ * c.ell ⟨m, hm⟩) : ℂ)]] =
          (propMatPoly c ⟨m, hm⟩).map (fun p ↦ (p.map (algebraMap ℝ ℂ)).eval (w ^ 2)) := by
        ext a b; fin_cases a <;> fin_cases b <;>
          simp [propMatPoly, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
      rw [hprod]; ext a b; simp [Matrix.mul_apply, Fin.sum_univ_two]
    · exact ih

/-- At $\varepsilon = 0$ and $w^2 = \lambda$, `effPropPrefix` coincides with
`ResonatorChain.propPrefix`. -/
lemma effPropPrefix_zero_of_sq {N : ℕ} (c : ResonatorChain N) (v : ℝ) {lam : ℝ} {w : ℂ}
    (hw : w ^ 2 = (lam : ℂ)) (m : ℕ) :
    effPropPrefix c v 0 w m = (c.propPrefix lam m).map (algebraMap ℝ ℂ) := by
  rw [effPropPrefix_zero_eq_poly, ← eval_propPrefixPoly]; ext i j
  simp [hw, ← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply]

private lemma dispersionFn_zero {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (w : ℂ) :
    dispersionFn hN c v (0, w) = ((propPoly c).map (algebraMap ℝ ℂ)).eval (w ^ 2) := by
  set ilast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hN_eq : (ilast : ℕ) + 1 = N := by dsimp [ilast]; omega
  have hrow1 : (effPropPrefix c v 0 w N) 1 0 =
      (effResMat c ilast 0 w * effPropPrefix c v 0 w (ilast : ℕ)) 1 0 := by
    have h := congrFun (congrFun (congrArg (effPropPrefix c v 0 w) hN_eq.symm) 1) 0
    rw [h, effPropPrefix_succ]; split_ifs with hm
    · rw [Matrix.mul_assoc, effGapMat_zero]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    · exact absurd ilast.2 hm
  have hdisp : dispersionFn hN c v (0, w) =
      (effResMat c ilast 0 w * effPropPrefix c v 0 w (ilast : ℕ)) 1 0 := by
    simp only [dispersionFn_def, effStateR_def, effStateL_def, Complex.ofReal_zero, zero_mul,
      zero_div, mul_zero, sub_zero, one_smul, Matrix.mulVec_mulVec]
    change ((effResMat c ilast 0 w * effPropPrefix c v 0 w (ilast : ℕ)).mulVec ![1, 0]) 1 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hdisp, ← hrow1, effPropPrefix_zero_eq_poly]; rfl

private lemma deg_add_eq_left {p q : Polynomial ℝ} (m : ℕ) (hp : p.natDegree = m)
    (hq : q.natDegree < m) : (p + q).natDegree = m ∧ (p + q).leadingCoeff ≠ 0 := by
  have hd : (p + q).natDegree = m := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (hp ▸ hq), hp]
  refine ⟨hd, Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ ?_⟩
  have h0d := congrArg Polynomial.natDegree h0; rw [hd, Polynomial.natDegree_zero] at h0d; omega

private lemma propPrefixPoly_degree_and_lc {N : ℕ} (c : ResonatorChain N) :
    ∀ m : ℕ, 1 ≤ m → m ≤ N →
      (propPrefixPoly c m 0 0).natDegree = m ∧ (propPrefixPoly c m 0 0).leadingCoeff ≠ 0 ∧
      (propPrefixPoly c m 1 0).natDegree = m ∧ (propPrefixPoly c m 1 0).leadingCoeff ≠ 0 := by
  intro m hm1 hmN; induction m with
  | zero => omega
  | succ m ih =>
    have hm_lt : m < N := by omega
    set i : Fin N := ⟨m, hm_lt⟩
    set a := c.ell i / (zeta (c.gamma i * c.ell i) * c.speed i ^ 2)
    have ha : a ≠ 0 := div_ne_zero (c.ell_pos i).ne'
      (mul_ne_zero (zeta_ne_zero _) (pow_ne_zero 2 (c.speed_pos i).ne'))
    have hsa : -(c.spacing i * a) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (c.spacing_pos i).ne' ha)
    by_cases hm0 : m = 0
    · subst hm0
      have hA : propPrefixPoly c 1 0 0 = Polynomial.C (-(c.spacing i * a)) * Polynomial.X + 1 := by
        simp only [propPrefixPoly, hm_lt, ↓reduceDIte, Matrix.mul_one, propMatPoly, Matrix.of_apply,
          Matrix.cons_val_zero, map_neg, i, a]; ring
      have hB : propPrefixPoly c 1 1 0 = Polynomial.C (-a) * Polynomial.X := by
        simp [propPrefixPoly, hm_lt, propMatPoly, i, a]
      rw [hA, hB]
      have h1 := deg_add_eq_left 1 (Polynomial.natDegree_C_mul_X _ hsa)
        (by rw [Polynomial.natDegree_one]; exact zero_lt_one)
      exact ⟨h1.1, h1.2, Polynomial.natDegree_C_mul_X _ (neg_ne_zero.mpr ha),
        by simp [neg_ne_zero.mpr ha]⟩
    · obtain ⟨hdegA, hlcA, hdegB, _⟩ := ih (by omega) hm_lt.le
      set A := propPrefixPoly c m 0 0; set B := propPrefixPoly c m 1 0
      set e := Real.exp (-c.gamma i * c.ell i)
      have hA_ne : A ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp hlcA
      have hstepA : propPrefixPoly c (m + 1) 0 0 =
          (Polynomial.C (-(c.spacing i * a)) * Polynomial.X * A) +
            (A + Polynomial.C (e * c.spacing i) * B) := by
        simp only [propPrefixPoly, hm_lt, ↓reduceDIte, Matrix.mul_apply, Fin.sum_univ_two,
          propMatPoly, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg]
        change (1 - Polynomial.C (c.spacing i * a) * Polynomial.X) * A +
          Polynomial.C (e * c.spacing i) * B = _; ring
      have hstepB : propPrefixPoly c (m + 1) 1 0 =
          (Polynomial.C (-a) * Polynomial.X * A) + Polynomial.C e * B := by
        simp only [propPrefixPoly, hm_lt, ↓reduceDIte, Matrix.mul_apply, Fin.sum_univ_two,
          propMatPoly, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, map_neg]; rfl
      rw [hstepA, hstepB]
      have h1 := deg_add_eq_left (p := Polynomial.C (-(c.spacing i * a)) * Polynomial.X * A)
        (q := A + Polynomial.C (e * c.spacing i) * B) (m + 1)
        (by rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hsa)
              Polynomial.X_ne_zero) hA_ne, Polynomial.natDegree_C_mul_X _ hsa, hdegA]; omega)
        (Nat.lt_succ_of_le ((Polynomial.natDegree_add_le _ _).trans (max_le hdegA.le
          ((Polynomial.natDegree_C_mul_le _ _).trans hdegB.le))))
      have h2 := deg_add_eq_left (p := Polynomial.C (-a) * Polynomial.X * A)
        (q := Polynomial.C e * B) (m + 1)
        (by rw [Polynomial.natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr
              (neg_ne_zero.mpr ha)) Polynomial.X_ne_zero) hA_ne,
              Polynomial.natDegree_C_mul_X _ (neg_ne_zero.mpr ha), hdegA]; omega)
        (Nat.lt_succ_of_le ((Polynomial.natDegree_C_mul_le _ _).trans hdegB.le))
      exact ⟨h1.1, h1.2, h2.1, h2.2⟩

private lemma eval_propPoly_capacitanceEigenvalue {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (j : Fin N) : (propPoly c).eval (capacitanceEigenvalue c j) = 0 := by
  have hmem : capacitanceEigenvalue c j ∈ spectrum ℝ c.genGaugeCapacitanceMatrix := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    exact ⟨capacitanceEigenvector c j, capacitanceEigenvector_ne_zero c j,
      genGaugeCapacitanceMatrix_mulVec_capacitanceEigenvector c j⟩
  obtain ⟨_, hnu⟩ := (c.mem_spectrum_genGaugeCapacitance_iff_totalSymmPropMat hN _).mp hmem
  have hs10 : (c.totalSymmPropMat (capacitanceEigenvalue c j)) 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hnu 1
  have hev : (propPoly c).eval (capacitanceEigenvalue c j) =
      (c.totalPropMat (capacitanceEigenvalue c j)) 1 0 := by
    simpa [propPoly, ResonatorChain.totalPropMat_def] using
      congrFun (congrFun (eval_propPrefixPoly c (capacitanceEigenvalue c j) N) 1) 0
  rw [hev, c.totalPropMat_eq_exp_smul_totalSymmPropMat, Matrix.smul_apply, hs10, smul_zero]

private lemma deriv_propPoly_capacitanceEigenvalue_ne_zero {N : ℕ} (hN : 0 < N)
    (c : ResonatorChain N) (k : Fin N) :
    (Polynomial.derivative (propPoly c)).eval (capacitanceEigenvalue c k) ≠ 0 := by
  let q : Polynomial ℝ := ∏ j : Fin N, (Polynomial.X - Polynomial.C (capacitanceEigenvalue c j))
  have hq_m : q.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
  obtain ⟨r, hr⟩ := Fintype.prod_dvd_of_coprime
    (fun _ _ hne ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr ((capacitanceEigenvalue_strictMono c).injective.ne hne))))
    fun j ↦ Polynomial.dvd_iff_isRoot.mpr (eval_propPoly_capacitanceEigenvalue hN c j)
  have hp_info := propPrefixPoly_degree_and_lc c N hN le_rfl
  have hp_deg : (propPoly c).natDegree = N := hp_info.2.2.1
  have hp_lc : (propPoly c).leadingCoeff ≠ 0 := hp_info.2.2.2
  have hr_ne : r ≠ 0 := fun hr0 ↦
    Polynomial.leadingCoeff_ne_zero.mp hp_lc (by rw [hr, hr0, mul_zero])
  have hr_deg : r.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hq_m.ne_zero hr_ne
    have hqd : q.natDegree = N := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ ↦ Polynomial.monic_X_sub_C _)]; simp
    rw [← hr, hp_deg, hqd] at hmul; omega
  have hr_eq : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hr_deg
  have hlc : (propPoly c).leadingCoeff = r.coeff 0 := by
    conv_lhs => rw [hr, hr_eq, Polynomial.leadingCoeff_mul, hq_m.leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C]
  have hp_fac : propPoly c = Polynomial.C (propPoly c).leadingCoeff * q := by
    conv_lhs => rw [hr, hr_eq, ← hlc, mul_comm]
  rw [hp_fac, Polynomial.derivative_C_mul, Polynomial.derivative_prod_finset,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
  have hsum : ∑ a : Fin N, Polynomial.eval (capacitanceEigenvalue c k)
      ((∏ b ∈ Finset.univ.erase a, (Polynomial.X - Polynomial.C (capacitanceEigenvalue c b))) *
        Polynomial.derivative (Polynomial.X - Polynomial.C (capacitanceEigenvalue c a))) =
      ∏ b ∈ Finset.univ.erase k, (capacitanceEigenvalue c k - capacitanceEigenvalue c b) := by
    rw [Finset.sum_eq_single k]
    · simp [Polynomial.eval_prod]
    · intro a _ hak
      rw [Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨hak.symm, Finset.mem_univ k⟩) (by simp), zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum]
  exact mul_ne_zero hp_lc (Finset.prod_ne_zero_iff.mpr fun b hb ↦ sub_ne_zero.mpr
    ((capacitanceEigenvalue_strictMono c).injective.ne (Finset.mem_erase.mp hb).1.symm))

private lemma dispersionFn_at_zero_root {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    (k : Fin N) :
    dispersionFn hN c v (0, (Real.sqrt (capacitanceEigenvalue c k) : ℂ)) = 0 := by
  rw [dispersionFn_zero, ← Complex.ofReal_pow, Real.sq_sqrt (capacitanceEigenvalue_nonneg c k),
    ← Complex.coe_algebraMap, Polynomial.eval_map_apply,
    eval_propPoly_capacitanceEigenvalue hN c k, map_zero]

private lemma dispersionFn_fderiv_inr_isInvertible {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (v : ℝ) {k : Fin N} (hk : 1 ≤ (k : ℕ)) :
    (fderiv ℝ (dispersionFn hN c v) (0, (Real.sqrt (capacitanceEigenvalue c k) : ℂ)) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℂ).IsInvertible := by
  set w0 : ℂ := (Real.sqrt (capacitanceEigenvalue c k) : ℂ)
  have hlam_pos : 0 < capacitanceEigenvalue c k := capacitanceEigenvalue_pos hN c hk
  have hw0_ne : w0 ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hlam_pos).ne'
  have hw0_sq : w0 ^ 2 = (capacitanceEigenvalue c k : ℂ) := by
    dsimp [w0]; rw [← Complex.ofReal_pow, Real.sq_sqrt hlam_pos.le]
  let pC : Polynomial ℂ := (propPoly c).map (algebraMap ℝ ℂ)
  have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * w0) w0 := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 w0
  have hderiv_C : HasDerivAt (fun w : ℂ ↦ pC.eval (w ^ 2))
      ((Polynomial.derivative pC).eval (w0 ^ 2) * (2 * w0)) w0 := by
    simpa [Function.comp_def] using (pC.hasDerivAt (w0 ^ 2)).comp w0 hsq
  set d2 : ℂ := (Polynomial.derivative pC).eval (w0 ^ 2) * (2 * w0)
  have hd2_ne : d2 ≠ 0 := by
    have hdp : (Polynomial.derivative pC).eval (w0 ^ 2) =
        (((Polynomial.derivative (propPoly c)).eval (capacitanceEigenvalue c k) : ℝ) : ℂ) := by
      dsimp [pC]; rw [hw0_sq, Polynomial.derivative_map, ← Complex.coe_algebraMap,
        Polynomial.eval_map_apply, Complex.coe_algebraMap]
    rw [show d2 = (Polynomial.derivative pC).eval (w0 ^ 2) * (2 * w0) from rfl, hdp]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (deriv_propPoly_capacitanceEigenvalue_ne_zero hN c k)) (mul_ne_zero two_ne_zero hw0_ne)
  have hcomp_deriv : HasFDerivAt (fun w : ℂ ↦ dispersionFn hN c v (0, w))
      ((d2 • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) w0 := by
    rw [show (fun w : ℂ ↦ dispersionFn hN c v (0, w)) = fun w : ℂ ↦ pC.eval (w ^ 2) from
      funext (dispersionFn_zero hN c v)]
    convert hderiv_C.hasFDerivAt.restrictScalars ℝ using 1; ext z; simp [mul_comm]
  have hchain : HasFDerivAt (fun w : ℂ ↦ dispersionFn hN c v (0, w))
      (fderiv ℝ (dispersionFn hN c v) (0, w0) ∘L ContinuousLinearMap.inr ℝ ℝ ℂ) w0 :=
    ((contDiff_dispersionFn hN c v).differentiable (by simp) (0, w0)).hasFDerivAt.comp w0
      (ContinuousLinearMap.inr ℝ ℝ ℂ).hasFDerivAt
  rw [hchain.unique hcomp_deriv]
  exact ContinuousLinearMap.IsInvertible.of_inverse
    (g := (d2⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
    (by ext z; simp [mul_inv_cancel_left₀ hd2_ne]) (by ext z; simp [inv_mul_cancel_left₀ hd2_ne])

/-! ### Implicit-Function Subwavelength Frequency Branches and $O(\delta)$ Asymptotics -/

private def scaledResonanceBranch {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    {k : Fin N} (hk : 1 ≤ (k : ℕ)) : ℝ → ℂ :=
  (contDiff_dispersionFn hN c v).contDiffAt.implicitFunction (n := ⊤) (by simp)
    (dispersionFn_fderiv_inr_isInvertible hN c v hk)

/-- Rescaled subwavelength frequency branch $\tilde{w}_k(\varepsilon)$ satisfying
$F(\varepsilon, \tilde{w}_k(\varepsilon)) = 0$ near $\varepsilon = 0$ with
$\tilde{w}_k(0) = \sqrt{\lambda_k}$ (and $\tilde{w}_0 \equiv 0$ for $k = 0$). -/
def scaledResonanceFreq {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (k : Fin N)
    (eps : ℝ) : ℂ :=
  if hk : 1 ≤ (k : ℕ) then scaledResonanceBranch hN c v hk eps else 0

/-- For the fundamental mode $k = 0$, the rescaled frequency branch vanishes identically. -/
lemma scaledResonanceFreq_zero_index {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    {k : Fin N} (hk : (k : ℕ) = 0) (eps : ℝ) : scaledResonanceFreq hN c v k eps = 0 := by
  simp [scaledResonanceFreq, show ¬(1 ≤ (k : ℕ)) by omega]

/-- Limit value $\tilde{w}_k(0) = \sqrt{\lambda_k}$ of each rescaled frequency branch. -/
lemma scaledResonanceFreq_at_zero {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    (k : Fin N) :
    scaledResonanceFreq hN c v k 0 = (Real.sqrt (capacitanceEigenvalue c k) : ℂ) := by
  by_cases hk : 1 ≤ (k : ℕ)
  · simp only [scaledResonanceFreq, hk, ↓reduceDIte, scaledResonanceBranch]
    exact ((contDiff_dispersionFn hN c v).contDiffAt (x := (0,
      (Real.sqrt (capacitanceEigenvalue c k) : ℂ)))).implicitFunction_apply_self (n := ⊤) (by simp)
      (dispersionFn_fderiv_inr_isInvertible hN c v hk)
  · have hk0 : k = ⟨0, hN⟩ := Fin.ext (by dsimp; omega)
    rw [scaledResonanceFreq_zero_index hN c v (by omega), hk0, capacitanceEigenvalue_zero hN c,
      Real.sqrt_zero, Complex.ofReal_zero]

/-- Smoothness of each rescaled frequency branch $\tilde{w}_k(\varepsilon)$ at $\varepsilon = 0$. -/
lemma contDiffAt_scaledResonanceFreq {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    (k : Fin N) : ContDiffAt ℝ ⊤ (scaledResonanceFreq hN c v k) 0 := by
  by_cases hk : 1 ≤ (k : ℕ)
  · rw [show scaledResonanceFreq hN c v k = scaledResonanceBranch hN c v hk from
      funext fun eps ↦ by simp [scaledResonanceFreq, hk]]
    exact ((contDiff_dispersionFn hN c v).contDiffAt).contDiffAt_implicitFunction (n := ⊤)
      (by simp) (dispersionFn_fderiv_inr_isInvertible hN c v hk)
  · rw [show scaledResonanceFreq hN c v k = fun _ ↦ (0 : ℂ) from
      funext fun eps ↦ scaledResonanceFreq_zero_index hN c v (by omega) eps]
    exact contDiffAt_const

/-- Local dispersion equation $F(\varepsilon, \tilde{w}_k(\varepsilon)) = 0$ near $\varepsilon = 0$
for all $k \ge 1$. -/
lemma eventually_dispersionFn_scaledResonanceFreq_eq_zero {N : ℕ} (hN : 0 < N)
    (c : ResonatorChain N) (v : ℝ) {k : Fin N} (hk : 1 ≤ (k : ℕ)) :
    ∀ᶠ eps in 𝓝 (0 : ℝ), dispersionFn hN c v (eps, scaledResonanceFreq hN c v k eps) = 0 := by
  rw [show scaledResonanceFreq hN c v k = scaledResonanceBranch hN c v hk from
    funext fun eps ↦ by simp [scaledResonanceFreq, hk]]
  have hev := ((contDiff_dispersionFn hN c v).contDiffAt).eventually_apply_implicitFunction
    (n := ⊤) (by simp) (dispersionFn_fderiv_inr_isInvertible hN c v hk)
  rwa [dispersionFn_at_zero_root hN c v k] at hev

/-- Local conjugate symmetry $\tilde{w}_k(-\varepsilon) = \overline{\tilde{w}_k(\varepsilon)}$
near $\varepsilon = 0$. -/
lemma scaledResonanceFreq_neg_eq_star {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    (k : Fin N) :
    ∀ᶠ eps in 𝓝 (0 : ℝ),
      scaledResonanceFreq hN c v k (-eps) = starRingEnd ℂ (scaledResonanceFreq hN c v k eps) := by
  by_cases hk : 1 ≤ (k : ℕ)
  · have hiff :=
      ((contDiff_dispersionFn hN c v).contDiffAt).eventually_apply_eq_iff_implicitFunction
        (n := ⊤) (by simp) (dispersionFn_fderiv_inr_isInvertible hN c v hk)
    rw [dispersionFn_at_zero_root hN c v k] at hiff
    have hcont_map : Tendsto
        (fun eps : ℝ ↦ (-eps, starRingEnd ℂ (scaledResonanceFreq hN c v k eps)))
        (𝓝 0) (𝓝 (0, (Real.sqrt (capacitanceEigenvalue c k) : ℂ))) := by
      simpa [scaledResonanceFreq_at_zero] using (continuousAt_id.neg.prodMk
        (Complex.continuous_conj.continuousAt.comp
          (contDiffAt_scaledResonanceFreq hN c v k).continuousAt)).tendsto
    have hbr (x : ℝ) : scaledResonanceBranch hN c v hk x = scaledResonanceFreq hN c v k x := by
      simp [scaledResonanceFreq, hk]
    filter_upwards [hcont_map.eventually hiff,
      eventually_dispersionFn_scaledResonanceFreq_eq_zero hN c v hk] with eps heps hdisp
    exact (heps.mp (by rw [dispersionFn_neg_conj, hdisp, map_zero])).symm.trans (hbr (-eps)) |>.symm
  · exact Eventually.of_forall fun eps ↦ by
      simp [scaledResonanceFreq_zero_index hN c v (k := k) (by omega)]

/-- The $k$-th subwavelength resonant frequency
$\omega_k(\delta) = \sqrt{\delta}\,\tilde{w}_k(\sqrt{\delta})$ for $\delta > 0$. -/
def resonanceFreq {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (k : Fin N)
    (delta : ℝ) : ℂ :=
  (Real.sqrt delta : ℂ) * scaledResonanceFreq hN c v k (Real.sqrt delta)

/-- Definitional formula for `resonanceFreq`. -/
lemma resonanceFreq_def {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ) (k : Fin N)
    (delta : ℝ) :
    resonanceFreq hN c v k delta =
      (Real.sqrt delta : ℂ) * scaledResonanceFreq hN c v k (Real.sqrt delta) := by rfl

/-- The fundamental resonant frequency vanishes identically: $\omega_0(\delta) = 0$. -/
@[simp] lemma resonanceFreq_zero_index {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    {k : Fin N} (hk : (k : ℕ) = 0) (delta : ℝ) : resonanceFreq hN c v k delta = 0 := by
  simp [resonanceFreq_def, scaledResonanceFreq_zero_index hN c v hk]

/-- High-contrast frequency asymptotics $\omega_k(\delta) = \sqrt{\delta \lambda_k} + O(\delta)$
as $\delta \to 0^+$. -/
theorem resonanceFreq_sub_sqrt_isBigO {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) (v : ℝ)
    (k : Fin N) :
    (fun delta : ℝ ↦ resonanceFreq hN c v k delta -
      (Real.sqrt (delta * capacitanceEigenvalue c k) : ℂ)) =O[nhdsWithin 0 (Set.Ioi 0)] id := by
  have hdiff : DifferentiableAt ℝ (scaledResonanceFreq hN c v k) 0 :=
    (contDiffAt_scaledResonanceFreq hN c v k).differentiableAt (by simp)
  have hO : (fun eps : ℝ ↦ scaledResonanceFreq hN c v k eps -
      (Real.sqrt (capacitanceEigenvalue c k) : ℂ)) =O[𝓝 (0 : ℝ)] id :=
    hdiff.isBigO_sub.congr (fun x ↦ by simp [scaledResonanceFreq_at_zero]) (fun x ↦ by simp)
  have htend : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (0 : ℝ)) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hO_sqrt : (fun delta : ℝ ↦ (Real.sqrt delta : ℂ) *
      (scaledResonanceFreq hN c v k (Real.sqrt delta) -
        (Real.sqrt (capacitanceEigenvalue c k) : ℂ))) =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun delta : ℝ ↦ Real.sqrt delta * Real.sqrt delta) :=
    (Asymptotics.isBigO_of_le _ fun delta ↦ by simp).mul (hO.comp_tendsto htend)
  have hev_eq : (fun delta : ℝ ↦ resonanceFreq hN c v k delta -
        (Real.sqrt (delta * capacitanceEigenvalue c k) : ℂ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      fun delta : ℝ ↦ (Real.sqrt delta : ℂ) *
        (scaledResonanceFreq hN c v k (Real.sqrt delta) -
          (Real.sqrt (capacitanceEigenvalue c k) : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with delta hdelta
    rw [resonanceFreq_def, Real.sqrt_mul hdelta.le, Complex.ofReal_mul]; ring
  have hev_id : (fun delta : ℝ ↦ Real.sqrt delta * Real.sqrt delta) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      id := by
    filter_upwards [self_mem_nhdsWithin] with delta hdelta; exact Real.mul_self_sqrt hdelta.le
  exact hO_sqrt.congr' hev_eq.symm hev_id

end Papers.arxiv_2507_02096
