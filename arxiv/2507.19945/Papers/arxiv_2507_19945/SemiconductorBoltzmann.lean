module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crouseilles, Zhen Hao, Liu Liu, "A
   Bi-fidelity numerical method for velocity discretization of Boltzmann equations",
   arXiv:2507.19945, https://arxiv.org/abs/2507.19945. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19945.KineticModels
public import Papers.arxiv_2507_19945.PivotedCholesky
public import Papers.arxiv_2507_19945.EmpiricalError

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Semiconductor Boltzmann Even-Odd Reformulation, AP Schemes, and Weak AP Property

This module formalizes, under standard Lean axioms, the diffusive-scaling semiconductor linear
Boltzmann model, its asymptotic-preserving (AP) bi-fidelity scheme, the weak AP theorem, and the
Test I(a) benchmark of Crouseilles, Hao, and Liu (`arXiv:2507.19945v1`, Section 3.4.1,
Section 5.1.1, and Appendix C):

1. **1D even-odd velocity decomposition** (`3_Bifidelity.tex`, Eq. (3.3) `\label{eq:evenodd}`):
   `evenPart1D`, `oddPart1D`, `reconstructFromEvenOdd1D`, parity and reconstruction identities,
   macroscopic density preservation `macroDensity1D_evenPart1D`, and parity action of
   `linearBoltzmannOp1D`.
2. **Even-odd reformulation PDE** (`3_Bifidelity.tex`, Eq. (3.4) `\label{oddevendec}`): the Jin–
   Pareschi control parameter `semiControlPhi`, `IsEvenOddSemiconductorSol`, and the bidirectional
   equivalence `isDiffusiveSemiconductorSol_iff_isEvenOddSemiconductorSol`.
3. **Discrete 1D collision operator, AP semi-implicit schemes, and Algorithm 3.3**
   (`3_Bifidelity.tex`, Eqs. (3.5)–(3.9)): `discreteLinearBoltzmann1D`, `discreteMacroDensity1D`,
   `discreteSemiPenalization1D`, equilibrium vanishing, discrete mass conservation, closed-form
   implicit updates `semiLowFidStep`, `semiHighFidStep`, `semiFluxStep` solving Eqs. (3.7)–(3.8),
   and the full one-step bi-fidelity update `semiBifidStep`.
4. **Weak AP property** (`7_Appendix.tex`, Theorem C.1 `\label{theorem:AP_Model1}`):
   `discreteEvenOdd_of_near_maxwellian`, `semiHighFid_sub_semiLowFid_le`,
   `semiHighFid_near_maxwellian`, `semiFluxStep_bound_of_le_one`, and `semiBifid_weak_ap`.
5. **Section 5.1.1 Test I(a) benchmark**: `testIaPotential`, `testIaInitCond`, and
   `testIaCrossSection` with symmetry, parity, and uniform positivity/boundedness proofs.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Real

namespace Papers.arxiv_2507_19945

/-! ### Section 1: One-Dimensional Even-Odd Velocity Decomposition -/

section EvenOddDecomposition

/-- Even part $r(v) = \frac{1}{2}(f(v) + f(-v))$ of a 1D velocity profile $f$. -/
noncomputable def evenPart1D (f : ℝ → ℝ) (v : ℝ) : ℝ := (f v + f (-v)) / 2

@[simp, grind =] lemma evenPart1D_apply (f : ℝ → ℝ) (v : ℝ) :
    evenPart1D f v = (f v + f (-v)) / 2 := rfl

/-- Scaled odd part $j(v) = \frac{1}{2\varepsilon}(f(v) - f(-v))$ at scaling $\varepsilon$. -/
noncomputable def oddPart1D (ε : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ := (f v - f (-v)) / (2 * ε)

@[simp, grind =] lemma oddPart1D_apply (ε : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    oddPart1D ε f v = (f v - f (-v)) / (2 * ε) := rfl

/-- Reconstruction $f(v) = r(v) + \varepsilon j(v)$ from even and odd velocity components. -/
def reconstructFromEvenOdd1D (ε : ℝ) (r j : ℝ → ℝ) (v : ℝ) : ℝ := r v + ε * j v

@[simp, grind =] lemma reconstructFromEvenOdd1D_apply (ε : ℝ) (r j : ℝ → ℝ) (v : ℝ) :
    reconstructFromEvenOdd1D ε r j v = r v + ε * j v := rfl

theorem evenPart1D_neg (f : ℝ → ℝ) (v : ℝ) : evenPart1D f (-v) = evenPart1D f v := by
  simp only [evenPart1D_apply, neg_neg]; ring

theorem oddPart1D_neg (ε : ℝ) (f : ℝ → ℝ) (v : ℝ) :
    oddPart1D ε f (-v) = -oddPart1D ε f v := by simp only [oddPart1D_apply, neg_neg]; ring

theorem reconstructFromEvenOdd1D_even_odd {ε : ℝ} (hε : ε ≠ 0) (f : ℝ → ℝ) (v : ℝ) :
    reconstructFromEvenOdd1D ε (evenPart1D f) (oddPart1D ε f) v = f v := by
  simp only [reconstructFromEvenOdd1D_apply, evenPart1D_apply, oddPart1D_apply]
  field_simp [hε]; ring

theorem reconstructFromEvenOdd1D_neg_of_even_odd {ε : ℝ} (hε : ε ≠ 0) (f : ℝ → ℝ) (v : ℝ) :
    reconstructFromEvenOdd1D ε (evenPart1D f) (oddPart1D ε f) (-v) = f (-v) :=
  reconstructFromEvenOdd1D_even_odd hε f (-v)

theorem reconstructFromEvenOdd1D_neg_of_parity {ε : ℝ} {r j : ℝ → ℝ}
    (hr_even : ∀ v, r (-v) = r v) (hj_odd : ∀ v, j (-v) = -j v) (v : ℝ) :
    reconstructFromEvenOdd1D ε r j (-v) = r v - ε * j v := by
  simp only [reconstructFromEvenOdd1D_apply, hr_even v, hj_odd v]; ring

theorem evenPart1D_reconstructFromEvenOdd1D {ε : ℝ} {r j : ℝ → ℝ}
    (hr_even : ∀ v, r (-v) = r v) (hj_odd : ∀ v, j (-v) = -j v) (v : ℝ) :
    evenPart1D (reconstructFromEvenOdd1D ε r j) v = r v := by
  simp only [evenPart1D_apply, reconstructFromEvenOdd1D_apply, hr_even v, hj_odd v]; ring

theorem oddPart1D_reconstructFromEvenOdd1D {ε : ℝ} (hε : ε ≠ 0) {r j : ℝ → ℝ}
    (hr_even : ∀ v, r (-v) = r v) (hj_odd : ∀ v, j (-v) = -j v) (v : ℝ) :
    oddPart1D ε (reconstructFromEvenOdd1D ε r j) v = j v := by
  simp only [oddPart1D_apply, reconstructFromEvenOdd1D_apply, hr_even v, hj_odd v]
  field_simp [hε]; ring

/-- Macroscopic particle density preservation $\rho(r) = \rho(f)$ under `evenPart1D`. -/
theorem macroDensity1D_evenPart1D {f : ℝ → ℝ} (hf : Integrable f) :
    macroDensity1D (evenPart1D f) = macroDensity1D f := by
  rw [macroDensity1D_apply, macroDensity1D_apply]; change (∫ v, (f v + f (-v)) / 2) = ∫ v, f v
  rw [integral_div, integral_add hf hf.comp_neg, integral_neg_eq_self f volume]; ring

/-- Vanishing macroscopic density $\rho(g) = 0$ for every odd velocity function $g(-v) = -g(v)$. -/
theorem macroDensity1D_eq_zero_of_odd {g : ℝ → ℝ} (hg_odd : ∀ v, g (-v) = -g v) :
    macroDensity1D g = 0 := by
  rw [macroDensity1D_apply]; have hneg := integral_neg_eq_self g volume
  simp_rw [hg_odd, integral_neg] at hneg; linarith

theorem macroDensity1D_oddPart1D (ε : ℝ) (f : ℝ → ℝ) : macroDensity1D (oddPart1D ε f) = 0 :=
  macroDensity1D_eq_zero_of_odd (oddPart1D_neg ε f)

theorem macroDensity1D_reconstructFromEvenOdd1D {r j : ℝ → ℝ} (hr : Integrable r)
    (hj : Integrable j) (hj_odd : ∀ v, j (-v) = -j v) (ε : ℝ) :
    macroDensity1D (reconstructFromEvenOdd1D ε r j) = macroDensity1D r := by
  change (∫ v, r v + ε * j v) = macroDensity1D r
  rw [integral_add hr (hj.const_mul ε), integral_const_mul, ← macroDensity1D_apply,
    ← macroDensity1D_apply, macroDensity1D_eq_zero_of_odd hj_odd, mul_zero, add_zero]

theorem collisionFreq1D_neg_of_even {σ : ℝ → ℝ → ℝ}
    (hσ_even_v : ∀ v w, σ (-v) w = σ v w) (v : ℝ) :
    collisionFreq1D σ (-v) = collisionFreq1D σ v := by simp only [collisionFreq1D_apply, hσ_even_v]

/-- For odd $g$ and $w$-even $\sigma$, $\mathcal{Q}_{\mathrm{LB}}(g)(v) = -\mu(v) g(v)$. -/
theorem linearBoltzmannOp1D_of_odd {σ : ℝ → ℝ → ℝ}
    (hσ_even_w : ∀ v w, σ v (-w) = σ v w) {g : ℝ → ℝ} (hg_odd : ∀ v, g (-v) = -g v) {v : ℝ}
    (hint_g : Integrable (fun w ↦ σ v w * g w))
    (hint_M : Integrable (fun w ↦ σ v w * stdMaxwellian1D w)) :
    linearBoltzmannOp1D σ g v = -collisionFreq1D σ v * g v := by
  rw [linearBoltzmannOp1D_apply, collisionFreq1D_apply]
  have hsplit : (fun w ↦ σ v w * (stdMaxwellian1D v * g w - stdMaxwellian1D w * g v)) =
      fun w ↦ stdMaxwellian1D v * (σ v w * g w) - g v * (σ v w * stdMaxwellian1D w) := by
    ext w; ring
  have hgain : (∫ w, σ v w * g w) = 0 := by
    have hneg := integral_neg_eq_self (fun w ↦ σ v w * g w) volume
    simp_rw [hσ_even_w, hg_odd, mul_neg, integral_neg] at hneg; linarith
  rw [hsplit, integral_sub (hint_g.const_mul _) (hint_M.const_mul _),
    integral_const_mul, integral_const_mul, hgain, mul_zero, zero_sub]; ring

/-- Odd-parity vanishing: for odd $g$ and parity-symmetric $\sigma$, the even part of
$\mathcal{Q}_{\mathrm{LB}}(g)$ vanishes identically. -/
theorem evenPart1D_linearBoltzmannOp1D_of_odd {σ : ℝ → ℝ → ℝ}
    (hσ_even_v : ∀ v w, σ (-v) w = σ v w) (hσ_even_w : ∀ v w, σ v (-w) = σ v w)
    {g : ℝ → ℝ} (hg_odd : ∀ v, g (-v) = -g v)
    (hint_g : ∀ u, Integrable (fun w ↦ σ u w * g w))
    (hint_M : ∀ u, Integrable (fun w ↦ σ u w * stdMaxwellian1D w)) (v : ℝ) :
    evenPart1D (linearBoltzmannOp1D σ g) v = 0 := by
  rw [evenPart1D_apply, linearBoltzmannOp1D_of_odd hσ_even_w hg_odd (hint_g v) (hint_M v),
    linearBoltzmannOp1D_of_odd hσ_even_w hg_odd (hint_g (-v)) (hint_M (-v)),
    collisionFreq1D_neg_of_even hσ_even_v v, hg_odd v]; ring

theorem linearBoltzmannOp1D_neg_of_even {σ : ℝ → ℝ → ℝ}
    (hσ_even_v : ∀ v w, σ (-v) w = σ v w) {r : ℝ → ℝ} (hr_even : ∀ v, r (-v) = r v) (v : ℝ) :
    linearBoltzmannOp1D σ r (-v) = linearBoltzmannOp1D σ r v := by
  simp only [linearBoltzmannOp1D_apply, hσ_even_v, hr_even v]
  congr 1; ext w; rw [stdMaxwellian1D_neg]

private lemma linearBoltzmannOp1D_neg_eq_integral_neg {σ : ℝ → ℝ → ℝ}
    (hσ_even_v : ∀ v w, σ (-v) w = σ v w) (hσ_even_w : ∀ v w, σ v (-w) = σ v w)
    (f : ℝ → ℝ) (v : ℝ) :
    linearBoltzmannOp1D σ f (-v) =
      ∫ w, σ v w * (stdMaxwellian1D v * f (-w) - stdMaxwellian1D w * f (-v)) := by
  rw [linearBoltzmannOp1D_apply, ← integral_neg_eq_self
    (fun w ↦ σ (-v) w * (stdMaxwellian1D (-v) * f w - stdMaxwellian1D w * f (-v))) volume]
  congr 1; ext w; simp only [hσ_even_v, hσ_even_w, stdMaxwellian1D_neg v, stdMaxwellian1D_neg w]

private lemma integrable_mul_neg_of_even_w {σ : ℝ → ℝ → ℝ}
    (hσ_even_w : ∀ v w, σ v (-w) = σ v w) {f : ℝ → ℝ}
    (hint_f : ∀ u, Integrable (fun w ↦ σ u w * f w)) (u : ℝ) :
    Integrable (fun w ↦ σ u w * f (-w)) :=
  (hint_f u).comp_neg.congr (Filter.Eventually.of_forall fun w ↦ by simp [hσ_even_w u w])

private lemma integrable_lb_kernel {σ : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {v : ℝ}
    (hint_g : Integrable (fun w ↦ σ v w * g w))
    (hint_M : Integrable (fun w ↦ σ v w * stdMaxwellian1D w)) :
    Integrable (fun w ↦ σ v w * (stdMaxwellian1D v * g w - stdMaxwellian1D w * g v)) := by
  have hrew : (fun w ↦ σ v w * (stdMaxwellian1D v * g w - stdMaxwellian1D w * g v)) =
      fun w ↦ stdMaxwellian1D v * (σ v w * g w) - g v * (σ v w * stdMaxwellian1D w) := by
    ext w; ring
  rw [hrew]; exact (hint_g.const_mul _).sub (hint_M.const_mul _)

/-- Even part of $\mathcal{Q}_{\mathrm{LB}}(f)$ equals $\mathcal{Q}_{\mathrm{LB}}(r)$. -/
theorem evenPart1D_linearBoltzmannOp1D {σ : ℝ → ℝ → ℝ}
    (hσ_even_v : ∀ v w, σ (-v) w = σ v w) (hσ_even_w : ∀ v w, σ v (-w) = σ v w) {f : ℝ → ℝ}
    (hint_f : ∀ u, Integrable (fun w ↦ σ u w * f w))
    (hint_M : ∀ u, Integrable (fun w ↦ σ u w * stdMaxwellian1D w)) (v : ℝ) :
    evenPart1D (linearBoltzmannOp1D σ f) v = linearBoltzmannOp1D σ (evenPart1D f) v := by
  have hint_f_neg := integrable_mul_neg_of_even_w hσ_even_w hint_f
  rw [evenPart1D_apply, linearBoltzmannOp1D_neg_eq_integral_neg hσ_even_v hσ_even_w f v,
    linearBoltzmannOp1D_apply, linearBoltzmannOp1D_apply,
    ← integral_add (integrable_lb_kernel (hint_f v) (hint_M v))
      (integrable_lb_kernel (hint_f_neg v) (hint_M v)), ← integral_div]
  congr 1; ext w; simp only [evenPart1D_apply]; ring

/-- Scaled odd part of $\mathcal{Q}_{\mathrm{LB}}(f)$ equals $-\mu(v) j(v)$. -/
theorem oddPart1D_linearBoltzmannOp1D {σ : ℝ → ℝ → ℝ}
    (hσ_even_v : ∀ v w, σ (-v) w = σ v w) (hσ_even_w : ∀ v w, σ v (-w) = σ v w)
    (ε : ℝ) {f : ℝ → ℝ}
    (hint_f : ∀ u, Integrable (fun w ↦ σ u w * f w))
    (hint_M : ∀ u, Integrable (fun w ↦ σ u w * stdMaxwellian1D w)) (v : ℝ) :
    oddPart1D ε (linearBoltzmannOp1D σ f) v = -collisionFreq1D σ v * oddPart1D ε f v := by
  have hint_f_neg := integrable_mul_neg_of_even_w hσ_even_w hint_f
  have hint_j : Integrable (fun w ↦ σ v w * oddPart1D ε f w) :=
    (((hint_f v).sub (hint_f_neg v)).div_const (2 * ε)).congr
      (Filter.Eventually.of_forall fun w ↦ by
        simp only [oddPart1D_apply, Pi.sub_apply, div_eq_mul_inv, mul_inv]; ring)
  have hsub_eq : (linearBoltzmannOp1D σ f v - linearBoltzmannOp1D σ f (-v)) / (2 * ε) =
      linearBoltzmannOp1D σ (oddPart1D ε f) v := by
    rw [linearBoltzmannOp1D_neg_eq_integral_neg hσ_even_v hσ_even_w f v,
      linearBoltzmannOp1D_apply, linearBoltzmannOp1D_apply,
      ← integral_sub (integrable_lb_kernel (hint_f v) (hint_M v))
        (integrable_lb_kernel (hint_f_neg v) (hint_M v)), ← integral_div]
    congr 1; ext w; simp only [oddPart1D_apply]; ring
  rw [oddPart1D_apply, hsub_eq,
    linearBoltzmannOp1D_of_odd hσ_even_w (oddPart1D_neg ε f) hint_j (hint_M v)]

end EvenOddDecomposition

/-! ### Section 2: Even-Odd Semiconductor Boltzmann Reformulation -/

section EvenOddPDE

/-- Jin–Pareschi relaxation control parameter $\phi(\varepsilon) = \min(1, 1 / \varepsilon^2)$. -/
noncomputable def semiControlPhi (ε : ℝ) : ℝ := min 1 (1 / ε ^ 2)

@[simp, grind =] lemma semiControlPhi_apply (ε : ℝ) : semiControlPhi ε = min 1 (1 / ε ^ 2) := rfl
theorem semiControlPhi_nonneg (ε : ℝ) : 0 ≤ semiControlPhi ε := le_min zero_le_one (by positivity)
theorem semiControlPhi_pos {ε : ℝ} (hε : ε ≠ 0) : 0 < semiControlPhi ε :=
  lt_min zero_lt_one (by positivity)
theorem semiControlPhi_le_one (ε : ℝ) : semiControlPhi ε ≤ 1 := min_le_left _ _

theorem one_sub_sq_mul_semiControlPhi_nonneg (ε : ℝ) : 0 ≤ 1 - ε ^ 2 * semiControlPhi ε := by
  by_cases hε : ε = 0
  · subst hε; norm_num [semiControlPhi]
  · have hmul : ε ^ 2 * semiControlPhi ε ≤ ε ^ 2 * (1 / ε ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg ε)
    rw [mul_one_div_cancel (pow_ne_zero 2 hε)] at hmul; linarith

theorem semiControlPhi_eq_one_of_le_one {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    semiControlPhi ε = 1 := min_eq_left (one_le_one_div (sq_pos_of_pos hε0) (by nlinarith))

theorem semiControlPhi_eq_inv_sq_of_one_le {ε : ℝ} (hε1 : 1 ≤ ε) :
    semiControlPhi ε = 1 / ε ^ 2 := min_eq_right (div_le_one_of_le₀ (by nlinarith) (by positivity))

private lemma hasDerivAt_comp_neg {h : ℝ → ℝ} {v : ℝ} (hh_neg : DifferentiableAt ℝ h (-v)) :
    HasDerivAt (fun w : ℝ ↦ h (-w)) (-deriv h (-v)) v := by
  simpa [Function.comp_def] using (hh_neg.hasDerivAt).comp v (hasDerivAt_id v).neg

private lemma deriv_evenPart1D {h : ℝ → ℝ} {v : ℝ}
    (hh_v : DifferentiableAt ℝ h v) (hh_neg : DifferentiableAt ℝ h (-v)) :
    deriv (evenPart1D h) v = (deriv h v - deriv h (-v)) / 2 :=
  (((hh_v.hasDerivAt).add (hasDerivAt_comp_neg hh_neg)).div_const 2).deriv.trans (by ring)

private lemma deriv_oddPart1D (ε : ℝ) {h : ℝ → ℝ} {v : ℝ}
    (hh_v : DifferentiableAt ℝ h v) (hh_neg : DifferentiableAt ℝ h (-v)) :
    deriv (oddPart1D ε h) v = (deriv h v + deriv h (-v)) / (2 * ε) :=
  (((hh_v.hasDerivAt).sub (hasDerivAt_comp_neg hh_neg)).div_const (2 * ε)).deriv.trans (by ring)

/-- Classical solution predicate for the even-odd semiconductor Boltzmann system
(`\eqref{oddevendec}`). -/
def IsEvenOddSemiconductorSol (ε : ℝ) (Φ : ℝ → ℝ → ℝ) (σ : ℝ → ℝ → ℝ)
    (I Ω : Set ℝ) (r j : ℝ → ℝ → ℝ → ℝ) : Prop :=
  0 < ε ∧ ∀ t ∈ I, ∀ x ∈ Ω, ∀ v : ℝ,
    r t x (-v) = r t x v ∧ j t x (-v) = -j t x v ∧
      DifferentiableAt ℝ (fun s ↦ r s x v) t ∧ DifferentiableAt ℝ (fun y ↦ r t y v) x ∧
      DifferentiableAt ℝ (r t x) v ∧ DifferentiableAt ℝ (fun s ↦ j s x v) t ∧
      DifferentiableAt ℝ (fun y ↦ j t y v) x ∧ DifferentiableAt ℝ (j t x) v ∧
      DifferentiableAt ℝ (Φ t) x ∧
      deriv (fun s ↦ r s x v) t + v * deriv (fun y ↦ j t y v) x +
          deriv (Φ t) x * deriv (j t x) v = (1 / ε ^ 2) * linearBoltzmannOp1D σ (r t x) v ∧
      deriv (fun s ↦ j s x v) t +
          semiControlPhi ε * (v * deriv (fun y ↦ r t y v) x + deriv (Φ t) x * deriv (r t x) v) =
        -(1 / ε ^ 2) * (collisionFreq1D σ v * j t x v +
          (1 - ε ^ 2 * semiControlPhi ε) *
            (v * deriv (fun y ↦ r t y v) x + deriv (Φ t) x * deriv (r t x) v))

/-- Forward reconstruction from `IsEvenOddSemiconductorSol` to `IsDiffusiveSemiconductorSol`. -/
theorem isDiffusiveSemiconductorSol_reconstructFromEvenOdd1D {ε : ℝ} {Φ : ℝ → ℝ → ℝ}
    {σ : ℝ → ℝ → ℝ} {I Ω : Set ℝ} {r j : ℝ → ℝ → ℝ → ℝ}
    (hσ_even_w : ∀ v w, σ v (-w) = σ v w)
    (hint_M : ∀ v, Integrable (fun w ↦ σ v w * stdMaxwellian1D w))
    (hr_int : ∀ t ∈ I, ∀ x ∈ Ω, ∀ v : ℝ, Integrable (fun w ↦ σ v w * r t x w))
    (hj_int : ∀ t ∈ I, ∀ x ∈ Ω, ∀ v : ℝ, Integrable (fun w ↦ σ v w * j t x w))
    (hsol : IsEvenOddSemiconductorSol ε Φ σ I Ω r j) :
    IsDiffusiveSemiconductorSol ε Φ σ I Ω
      (fun t x ↦ reconstructFromEvenOdd1D ε (r t x) (j t x)) := by
  rcases hsol with ⟨hε, hbody⟩; refine ⟨hε, fun t ht x hx v ↦ ?_⟩
  rcases hbody t ht x hx v with ⟨_, _, hrt, hrx, hrv, hjt, hjx, hjv, hΦx, heq1, heq2⟩
  refine ⟨hrt.add (hjt.const_mul ε), hrx.add (hjx.const_mul ε), hΦx, hrv.add (hjv.const_mul ε), ?_⟩
  have hdt : deriv (fun s ↦ reconstructFromEvenOdd1D ε (r s x) (j s x) v) t =
      deriv (fun s ↦ r s x v) t + ε * deriv (fun s ↦ j s x v) t :=
    ((hrt.hasDerivAt).add ((hjt.hasDerivAt).const_mul ε)).deriv
  have hdx : deriv (fun y ↦ reconstructFromEvenOdd1D ε (r t y) (j t y) v) x =
      deriv (fun y ↦ r t y v) x + ε * deriv (fun y ↦ j t y v) x :=
    ((hrx.hasDerivAt).add ((hjx.hasDerivAt).const_mul ε)).deriv
  have hdv : deriv (reconstructFromEvenOdd1D ε (r t x) (j t x)) v =
      deriv (r t x) v + ε * deriv (j t x) v :=
    ((hrv.hasDerivAt).add ((hjv.hasDerivAt).const_mul ε)).deriv
  have hint_qj : Integrable (fun w ↦ σ v w * (stdMaxwellian1D v * (ε * j t x w) -
      stdMaxwellian1D w * (ε * j t x v))) := by
    have hrew : (fun w ↦ σ v w * (stdMaxwellian1D v * (ε * j t x w) -
        stdMaxwellian1D w * (ε * j t x v))) =
        fun w ↦ ε * (σ v w * (stdMaxwellian1D v * j t x w -
          stdMaxwellian1D w * j t x v)) := by ext w; ring
    rw [hrew]; exact (integrable_lb_kernel (hj_int t ht x hx v) (hint_M v)).const_mul ε
  have hQ : linearBoltzmannOp1D σ (reconstructFromEvenOdd1D ε (r t x) (j t x)) v =
      linearBoltzmannOp1D σ (r t x) v - ε * collisionFreq1D σ v * j t x v := by
    have hadd := linearBoltzmannOp1D_add σ
      (integrable_lb_kernel (hr_int t ht x hx v) (hint_M v)) hint_qj
    change linearBoltzmannOp1D σ (reconstructFromEvenOdd1D ε (r t x) (j t x)) v = _ at hadd
    rw [linearBoltzmannOp1D_smul, linearBoltzmannOp1D_of_odd hσ_even_w
      (fun w ↦ (hbody t ht x hx w).2.1) (hj_int t ht x hx v) (hint_M v)] at hadd
    linarith
  rw [diffusiveSemiconductorLHS_def, hdt, hdx, hdv, hQ]
  have hcomb : ε * (deriv (fun s ↦ r s x v) t + v * deriv (fun y ↦ j t y v) x +
      deriv (Φ t) x * deriv (j t x) v) +
    ε ^ 2 * (deriv (fun s ↦ j s x v) t +
      semiControlPhi ε * (v * deriv (fun y ↦ r t y v) x + deriv (Φ t) x * deriv (r t x) v)) =
    ε * ((1 / ε ^ 2) * linearBoltzmannOp1D σ (r t x) v) +
    ε ^ 2 * (-(1 / ε ^ 2) * (collisionFreq1D σ v * j t x v +
      (1 - ε ^ 2 * semiControlPhi ε) *
        (v * deriv (fun y ↦ r t y v) x + deriv (Φ t) x * deriv (r t x) v))) := by rw [heq1, heq2]
  field_simp [hε.ne'] at hcomb ⊢; linarith

/-- Bidirectional equivalence between `IsDiffusiveSemiconductorSol` and
`IsEvenOddSemiconductorSol`. -/
theorem isDiffusiveSemiconductorSol_iff_isEvenOddSemiconductorSol
    {ε : ℝ} {Φ : ℝ → ℝ → ℝ} {σ : ℝ → ℝ → ℝ} {I Ω : Set ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hσ_even_v : ∀ v w, σ (-v) w = σ v w) (hσ_even_w : ∀ v w, σ v (-w) = σ v w)
    (hint_M : ∀ v, Integrable (fun w ↦ σ v w * stdMaxwellian1D w))
    (hf_int : ∀ t ∈ I, ∀ x ∈ Ω, ∀ v : ℝ, Integrable (fun w ↦ σ v w * f t x w)) :
    IsDiffusiveSemiconductorSol ε Φ σ I Ω f ↔
      IsEvenOddSemiconductorSol ε Φ σ I Ω
        (fun t x ↦ evenPart1D (f t x)) (fun t x ↦ oddPart1D ε (f t x)) := by
  constructor
  · rintro ⟨hε, hbody⟩; have hε_ne : ε ≠ 0 := hε.ne'; refine ⟨hε, fun t ht x hx v ↦ ?_⟩
    rcases hbody t ht x hx v with ⟨hft_v, hfx_v, hΦx, hfv_v, heq_v⟩
    rcases hbody t ht x hx (-v) with ⟨hft_mv, hfx_mv, _, hfv_mv, heq_mv⟩
    rw [diffusiveSemiconductorLHS_def] at heq_v heq_mv
    have hrv :=
      ((hfv_v.hasDerivAt).add (hasDerivAt_comp_neg hfv_mv)).div_const 2 |>.differentiableAt
    have hjv :=
      ((hfv_v.hasDerivAt).sub (hasDerivAt_comp_neg hfv_mv)).div_const (2 * ε) |>.differentiableAt
    have hdt_r : deriv (fun s ↦ evenPart1D (f s x) v) t =
        (deriv (fun s ↦ f s x v) t + deriv (fun s ↦ f s x (-v)) t) / 2 :=
      ((hft_v.hasDerivAt).add hft_mv.hasDerivAt).div_const 2 |>.deriv
    have hdx_r : deriv (fun y ↦ evenPart1D (f t y) v) x =
        (deriv (fun y ↦ f t y v) x + deriv (fun y ↦ f t y (-v)) x) / 2 :=
      ((hfx_v.hasDerivAt).add hfx_mv.hasDerivAt).div_const 2 |>.deriv
    have hdt_j : deriv (fun s ↦ oddPart1D ε (f s x) v) t =
        (deriv (fun s ↦ f s x v) t - deriv (fun s ↦ f s x (-v)) t) / (2 * ε) :=
      ((hft_v.hasDerivAt).sub hft_mv.hasDerivAt).div_const (2 * ε) |>.deriv
    have hdx_j : deriv (fun y ↦ oddPart1D ε (f t y) v) x =
        (deriv (fun y ↦ f t y v) x - deriv (fun y ↦ f t y (-v)) x) / (2 * ε) :=
      ((hfx_v.hasDerivAt).sub hfx_mv.hasDerivAt).div_const (2 * ε) |>.deriv
    have hQr := evenPart1D_linearBoltzmannOp1D hσ_even_v hσ_even_w (hf_int t ht x hx) hint_M v
    have hQj := oddPart1D_linearBoltzmannOp1D hσ_even_v hσ_even_w ε (hf_int t ht x hx) hint_M v
    rw [evenPart1D_apply] at hQr; rw [oddPart1D_apply] at hQj
    refine ⟨evenPart1D_neg (f t x) v, oddPart1D_neg ε (f t x) v,
      (hft_v.add hft_mv).div_const 2, (hfx_v.add hfx_mv).div_const 2, hrv,
      (hft_v.sub hft_mv).div_const (2 * ε), (hfx_v.sub hfx_mv).div_const (2 * ε), hjv, hΦx, ?_, ?_⟩
    · rw [hdt_r, hdx_j, deriv_oddPart1D ε hfv_v hfv_mv, ← hQr]
      field_simp [hε_ne] at heq_v heq_mv ⊢; linarith
    · rw [hdt_j, hdx_r, deriv_evenPart1D hfv_v hfv_mv]; dsimp only
      generalize oddPart1D ε (f t x) v = j_val at hQj ⊢; generalize semiControlPhi ε = ϕ_val
      field_simp [hε_ne] at heq_v heq_mv hQj ⊢
      have hmain : ε * (ε * (deriv (fun s ↦ f s x v) t - deriv (fun s ↦ f s x (-v)) t) +
          v * (deriv (fun y ↦ f t y v) x + deriv (fun y ↦ f t y (-v)) x) +
          deriv (Φ t) x * (deriv (f t x) v - deriv (f t x) (-v)) +
          2 * collisionFreq1D σ v * j_val) = 0 := by linear_combination heq_v - heq_mv + hQj
      have hzero := (mul_eq_zero.mp hmain).resolve_left hε_ne; linear_combination hzero
  · intro heodd; have hε_ne : ε ≠ 0 := heodd.1.ne'
    have hrew : f = fun t x ↦
        reconstructFromEvenOdd1D ε (evenPart1D (f t x)) (oddPart1D ε (f t x)) :=
      funext fun t ↦ funext fun x ↦ funext fun w ↦
        (reconstructFromEvenOdd1D_even_odd hε_ne (f t x) w).symm
    have hf_neg : ∀ t ∈ I, ∀ x ∈ Ω, ∀ u : ℝ, Integrable (fun w ↦ σ u w * f t x (-w)) :=
      fun t ht x hx u ↦ integrable_mul_neg_of_even_w hσ_even_w (hf_int t ht x hx) u
    have hr_int : ∀ t ∈ I, ∀ x ∈ Ω, ∀ u : ℝ, Integrable (fun w ↦ σ u w * evenPart1D (f t x) w) :=
      fun t ht x hx u ↦ (((hf_int t ht x hx u).add (hf_neg t ht x hx u)).div_const 2).congr
        (Filter.Eventually.of_forall fun w ↦ by
          simp only [evenPart1D_apply, Pi.add_apply, div_eq_mul_inv]; ring)
    have hj_int : ∀ t ∈ I, ∀ x ∈ Ω, ∀ u : ℝ, Integrable (fun w ↦ σ u w * oddPart1D ε (f t x) w) :=
      fun t ht x hx u ↦ (((hf_int t ht x hx u).sub (hf_neg t ht x hx u)).div_const (2 * ε)).congr
        (Filter.Eventually.of_forall fun w ↦ by
          simp only [oddPart1D_apply, Pi.sub_apply, div_eq_mul_inv, mul_inv]; ring)
    rw [hrew]; exact isDiffusiveSemiconductorSol_reconstructFromEvenOdd1D
      hσ_even_w hint_M hr_int hj_int heodd

end EvenOddPDE

/-! ### Section 3: Discrete 1D Collision Operator, Semi-Implicit AP Schemes, and Algorithm 3.3 -/

section DiscreteSchemes

/-- Symmetric cell-centered one-dimensional velocity grid coordinate
$v_k = -L_v + (k + \tfrac{1}{2}) \Delta v$ for $k \in \mathrm{Fin}\,N_v$, satisfying
$v_{N_v - 1 - k} = -v_k$ identically. -/
noncomputable def symmVelGridCoord (L_v : ℝ) (N_v : ℕ) (k : Fin N_v) : ℝ :=
  -L_v + ((k : ℝ) + 1 / 2) * velSpacing L_v N_v

@[simp, grind =] lemma symmVelGridCoord_apply (L_v : ℝ) (N_v : ℕ) (k : Fin N_v) :
    symmVelGridCoord L_v N_v k = -L_v + ((k : ℝ) + 1 / 2) * velSpacing L_v N_v := rfl

/-- Exact reflection symmetry $v_{N_v - 1 - k} = -v_k$ of `symmVelGridCoord`. -/
theorem symmVelGridCoord_rev (L_v : ℝ) {N_v : ℕ} (k : Fin N_v) :
    symmVelGridCoord L_v N_v k.rev = -symmVelGridCoord L_v N_v k := by
  simp only [symmVelGridCoord_apply, velSpacing_apply, Fin.val_rev]
  have hk : (k : ℕ) < N_v := k.isLt
  have hN_ne : (N_v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt hk).ne'
  rw [Nat.cast_sub (Nat.succ_le_of_lt hk)]
  push_cast
  field_simp [hN_ne]
  ring

/-- Discrete one-dimensional macroscopic density $\rho_{\Delta v}(f) = \Delta v \sum_k f_k$. -/
noncomputable def discreteMacroDensity1D (L_v : ℝ) {N_v : ℕ} (f : Fin N_v → ℝ) : ℝ :=
  velSpacing L_v N_v * ∑ k : Fin N_v, f k

@[simp, grind =] lemma discreteMacroDensity1D_apply (L_v : ℝ) {N_v : ℕ} (f : Fin N_v → ℝ) :
    discreteMacroDensity1D L_v f = velSpacing L_v N_v * ∑ k : Fin N_v, f k := rfl

lemma discreteMacroDensity1D_add (L_v : ℝ) {N_v : ℕ} (f g : Fin N_v → ℝ) :
    discreteMacroDensity1D L_v (fun k ↦ f k + g k) =
      discreteMacroDensity1D L_v f + discreteMacroDensity1D L_v g := by
  simp only [discreteMacroDensity1D_apply, Finset.sum_add_distrib]; ring

lemma discreteMacroDensity1D_sub (L_v : ℝ) {N_v : ℕ} (f g : Fin N_v → ℝ) :
    discreteMacroDensity1D L_v (fun k ↦ f k - g k) =
      discreteMacroDensity1D L_v f - discreteMacroDensity1D L_v g := by
  simp only [discreteMacroDensity1D_apply, Finset.sum_sub_distrib]; ring

lemma discreteMacroDensity1D_smul (L_v : ℝ) {N_v : ℕ} (c : ℝ) (f : Fin N_v → ℝ) :
    discreteMacroDensity1D L_v (fun k ↦ c * f k) = c * discreteMacroDensity1D L_v f := by
  simp only [discreteMacroDensity1D_apply, ← Finset.mul_sum]; ring

/-- Discrete normalized Maxwellian $M^{\Delta v}_k = M(v_k) / (\Delta v \sum_\ell M(v_\ell))$ on the
symmetric cell-centered velocity mesh `symmVelGridCoord L_v N_v`. -/
noncomputable def discreteMaxwellian1D (L_v : ℝ) (N_v : ℕ) (k : Fin N_v) : ℝ :=
  stdMaxwellian1D (symmVelGridCoord L_v N_v k) /
    discreteMacroDensity1D L_v (fun ℓ ↦ stdMaxwellian1D (symmVelGridCoord L_v N_v ℓ))

@[simp, grind =] lemma discreteMaxwellian1D_apply (L_v : ℝ) (N_v : ℕ) (k : Fin N_v) :
    discreteMaxwellian1D L_v N_v k =
      stdMaxwellian1D (symmVelGridCoord L_v N_v k) /
        discreteMacroDensity1D L_v (fun ℓ ↦ stdMaxwellian1D (symmVelGridCoord L_v N_v ℓ)) := rfl

lemma discreteMacroDensity1D_stdMaxwellian1D_pos {L_v : ℝ} (hL : 0 < L_v) (N_v : ℕ) [NeZero N_v] :
    0 < discreteMacroDensity1D L_v (fun ℓ ↦ stdMaxwellian1D (symmVelGridCoord L_v N_v ℓ)) := by
  rw [discreteMacroDensity1D_apply]
  have hsp : 0 < velSpacing L_v N_v := velSpacing_pos hL (NeZero.pos N_v)
  have hsum : 0 < ∑ ℓ : Fin N_v, stdMaxwellian1D (symmVelGridCoord L_v N_v ℓ) :=
    Finset.sum_pos (fun ℓ _ ↦ stdMaxwellian1D_pos _) Finset.univ_nonempty
  exact mul_pos hsp hsum

theorem discreteMaxwellian1D_pos {L_v : ℝ} (hL : 0 < L_v) {N_v : ℕ} [NeZero N_v] (k : Fin N_v) :
    0 < discreteMaxwellian1D L_v N_v k :=
  div_pos (stdMaxwellian1D_pos _) (discreteMacroDensity1D_stdMaxwellian1D_pos hL N_v)

theorem discreteMaxwellian1D_rev (L_v : ℝ) (N_v : ℕ) (k : Fin N_v) :
    discreteMaxwellian1D L_v N_v k.rev = discreteMaxwellian1D L_v N_v k := by
  simp only [discreteMaxwellian1D_apply, symmVelGridCoord_rev, stdMaxwellian1D_neg]

theorem discreteMacroDensity1D_discreteMaxwellian1D {L_v : ℝ} (hL : 0 < L_v) (N_v : ℕ)
    [NeZero N_v] :
    discreteMacroDensity1D L_v (discreteMaxwellian1D L_v N_v) = 1 := by
  simp only [discreteMacroDensity1D_apply, discreteMaxwellian1D_apply, ← Finset.sum_div,
    mul_div_assoc']
  exact div_self (discreteMacroDensity1D_stdMaxwellian1D_pos hL N_v).ne'

/-- Discrete 1D linear Boltzmann collision operator
$\mathcal{Q}_{\mathrm{LB}}(f)(v_k) = \Delta v \sum_\ell \sigma(v_k, v_\ell) (M^{\Delta v}_k f_\ell -
M^{\Delta v}_\ell f_k)$ on the symmetric cell-centered velocity mesh. -/
noncomputable def discreteLinearBoltzmann1D (L_v : ℝ) {N_v : ℕ} (σ : ℝ → ℝ → ℝ)
    (f : Fin N_v → ℝ) (k : Fin N_v) : ℝ :=
  velSpacing L_v N_v * ∑ ℓ : Fin N_v,
    σ (symmVelGridCoord L_v N_v k) (symmVelGridCoord L_v N_v ℓ) *
      (discreteMaxwellian1D L_v N_v k * f ℓ - discreteMaxwellian1D L_v N_v ℓ * f k)

@[simp, grind =] lemma discreteLinearBoltzmann1D_apply (L_v : ℝ) {N_v : ℕ} (σ : ℝ → ℝ → ℝ)
    (f : Fin N_v → ℝ) (k : Fin N_v) :
    discreteLinearBoltzmann1D L_v σ f k =
      velSpacing L_v N_v * ∑ ℓ : Fin N_v,
        σ (symmVelGridCoord L_v N_v k) (symmVelGridCoord L_v N_v ℓ) *
          (discreteMaxwellian1D L_v N_v k * f ℓ - discreteMaxwellian1D L_v N_v ℓ * f k) := rfl

theorem discreteLinearBoltzmann1D_mul_discreteMaxwellian1D (L_v : ℝ) {N_v : ℕ}
    (σ : ℝ → ℝ → ℝ) (ρ : ℝ) (k : Fin N_v) :
    discreteLinearBoltzmann1D L_v σ (fun ℓ ↦ ρ * discreteMaxwellian1D L_v N_v ℓ) k = 0 := by
  rw [discreteLinearBoltzmann1D_apply,
    Finset.sum_eq_zero (fun ℓ _ ↦ by simp only [mul_sub]; ring), mul_zero]

theorem discreteLinearBoltzmann1D_sub (L_v : ℝ) {N_v : ℕ} (σ : ℝ → ℝ → ℝ)
    (f g : Fin N_v → ℝ) (k : Fin N_v) :
    discreteLinearBoltzmann1D L_v σ (fun ℓ ↦ f ℓ - g ℓ) k =
      discreteLinearBoltzmann1D L_v σ f k - discreteLinearBoltzmann1D L_v σ g k := by
  simp only [discreteLinearBoltzmann1D_apply, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Discrete mass conservation $\Delta v \sum_k \mathcal{Q}_{\mathrm{LB}}(f)(v_k) = 0$ for symmetric
$\sigma$. -/
theorem discreteMacroDensity1D_discreteLinearBoltzmann1D_eq_zero (L_v : ℝ) {N_v : ℕ}
    {σ : ℝ → ℝ → ℝ} (hσ_symm : ∀ v w, σ v w = σ w v) (f : Fin N_v → ℝ) :
    discreteMacroDensity1D L_v (discreteLinearBoltzmann1D L_v σ f) = 0 := by
  simp only [discreteMacroDensity1D_apply, discreteLinearBoltzmann1D_apply, ← Finset.mul_sum]
  let K : Fin N_v → Fin N_v → ℝ := fun k ℓ ↦
    σ (symmVelGridCoord L_v N_v k) (symmVelGridCoord L_v N_v ℓ) *
      (discreteMaxwellian1D L_v N_v k * f ℓ - discreteMaxwellian1D L_v N_v ℓ * f k)
  have hswap : (∑ k : Fin N_v, ∑ ℓ : Fin N_v, K k ℓ) = ∑ k : Fin N_v, ∑ ℓ : Fin N_v, K ℓ k :=
    Finset.sum_comm
  have hneg : (∑ k : Fin N_v, ∑ ℓ : Fin N_v, K ℓ k) = -(∑ k : Fin N_v, ∑ ℓ : Fin N_v, K k ℓ) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [K, hσ_symm (symmVelGridCoord L_v N_v ℓ) (symmVelGridCoord L_v N_v k)]; ring
  have hsum0 : (∑ k : Fin N_v, ∑ ℓ : Fin N_v, K k ℓ) = 0 := by linarith
  rw [hsum0, mul_zero, mul_zero]

/-- Discrete semiconductor relaxation penalization $P(g)(v_k) = \lambda (\rho_{\Delta v}(g)
M^{\Delta v}_k - g_k)$. -/
noncomputable def discreteSemiPenalization1D (L_v : ℝ) {N_v : ℕ} (lam : ℝ)
    (g : Fin N_v → ℝ) (k : Fin N_v) : ℝ :=
  lam * (discreteMacroDensity1D L_v g * discreteMaxwellian1D L_v N_v k - g k)

@[simp, grind =] lemma discreteSemiPenalization1D_apply (L_v : ℝ) {N_v : ℕ} (lam : ℝ)
    (g : Fin N_v → ℝ) (k : Fin N_v) :
    discreteSemiPenalization1D L_v lam g k =
      lam * (discreteMacroDensity1D L_v g * discreteMaxwellian1D L_v N_v k - g k) := rfl

theorem discreteMacroDensity1D_discreteSemiPenalization1D_eq_zero {L_v : ℝ} (hL : 0 < L_v)
    {N_v : ℕ} [NeZero N_v] (lam : ℝ) (g : Fin N_v → ℝ) :
    discreteMacroDensity1D L_v (discreteSemiPenalization1D L_v lam g) = 0 := by
  change discreteMacroDensity1D L_v (fun k ↦
    lam * (discreteMacroDensity1D L_v g * discreteMaxwellian1D L_v N_v k - g k)) = 0
  rw [discreteMacroDensity1D_smul, discreteMacroDensity1D_sub, discreteMacroDensity1D_smul,
    discreteMacroDensity1D_discreteMaxwellian1D hL N_v, mul_one, sub_self, mul_zero]

/-- Discrete grid even component $r_k = \frac{1}{2}(f_k + f_{N_v - 1 - k})$ on `Fin N_v`. -/
noncomputable def discreteEvenPart1D {N_v : ℕ} (f : Fin N_v → ℝ) (k : Fin N_v) : ℝ :=
  (f k + f k.rev) / 2

/-- Discrete grid scaled odd component $j_k = \frac{1}{2\varepsilon}(f_k - f_{N_v - 1 - k})$. -/
noncomputable def discreteOddPart1D (ε : ℝ) {N_v : ℕ} (f : Fin N_v → ℝ) (k : Fin N_v) : ℝ :=
  (f k - f k.rev) / (2 * ε)

/-- Discrete grid reconstruction $f_k = r_k + \varepsilon j_k$ on `Fin N_v`. -/
def discreteReconstruct1D (ε : ℝ) {N_v : ℕ} (r j : Fin N_v → ℝ) (k : Fin N_v) : ℝ :=
  r k + ε * j k

@[simp] theorem discreteEvenPart1D_rev {N_v : ℕ} (f : Fin N_v → ℝ) (k : Fin N_v) :
    discreteEvenPart1D f k.rev = discreteEvenPart1D f k := by
  simp only [discreteEvenPart1D, Fin.rev_rev k]; ring

@[simp] theorem discreteOddPart1D_rev (ε : ℝ) {N_v : ℕ} (f : Fin N_v → ℝ) (k : Fin N_v) :
    discreteOddPart1D ε f k.rev = -discreteOddPart1D ε f k := by
  simp only [discreteOddPart1D, Fin.rev_rev k]; ring

@[simp] theorem discreteReconstruct1D_even_odd {ε : ℝ} (hε : ε ≠ 0) {N_v : ℕ}
    (f : Fin N_v → ℝ) (k : Fin N_v) :
    discreteReconstruct1D ε (discreteEvenPart1D f) (discreteOddPart1D ε f) k = f k := by
  simp only [discreteReconstruct1D, discreteEvenPart1D, discreteOddPart1D]; field_simp [hε]; ring

theorem discreteMacroDensity1D_discreteEvenPart1D (L_v : ℝ) {N_v : ℕ} (f : Fin N_v → ℝ) :
    discreteMacroDensity1D L_v (discreteEvenPart1D f) = discreteMacroDensity1D L_v f := by
  simp only [discreteMacroDensity1D_apply, discreteEvenPart1D, ← Finset.sum_div,
    Finset.sum_add_distrib]
  have hrev : (∑ k : Fin N_v, f k.rev) = ∑ k : Fin N_v, f k := Equiv.sum_comp Fin.revPerm f
  rw [hrev]; ring

theorem discreteMacroDensity1D_eq_zero_of_rev_odd (L_v : ℝ) {N_v : ℕ} {g : Fin N_v → ℝ}
    (hg_odd : ∀ k : Fin N_v, g k.rev = -g k) : discreteMacroDensity1D L_v g = 0 := by
  simp only [discreteMacroDensity1D_apply]
  have hrev : (∑ k : Fin N_v, g k.rev) = ∑ k : Fin N_v, g k := Equiv.sum_comp Fin.revPerm g
  simp_rw [hg_odd, Finset.sum_neg_distrib] at hrev
  have hsum0 : (∑ k : Fin N_v, g k) = 0 := by linarith
  rw [hsum0, mul_zero]

theorem discreteMacroDensity1D_discreteOddPart1D (L_v : ℝ) (ε : ℝ) {N_v : ℕ} (f : Fin N_v → ℝ) :
    discreteMacroDensity1D L_v (discreteOddPart1D ε f) = 0 :=
  discreteMacroDensity1D_eq_zero_of_rev_odd L_v (discreteOddPart1D_rev ε f)

/-- Closed-form updated macroscopic density $\rho^{n+1}_L = \rho_{\Delta v}(r^n) -
\Delta t \, \rho_{\Delta v}(\mathrm{adv}_J)$ for the semi-implicit LF scheme. -/
noncomputable def semiLowFidDensity (L_v : ℝ) {N_v : ℕ} (Δt : ℝ)
    (rn advJ : Fin N_v → ℝ) : ℝ :=
  discreteMacroDensity1D L_v rn - Δt * discreteMacroDensity1D L_v advJ

/-- Closed-form semi-implicit low-fidelity update $r^{n+1}_{L,k}$. -/
noncomputable def semiLowFidStep (L_v : ℝ) {N_v : ℕ} (ε Δt lam : ℝ)
    (rn advJ : Fin N_v → ℝ) (k : Fin N_v) : ℝ :=
  let ρnp1 := semiLowFidDensity L_v Δt rn advJ
  (ε ^ 2 / (ε ^ 2 + lam * Δt)) * (rn k - Δt * advJ k) +
    (lam * Δt / (ε ^ 2 + lam * Δt)) * ρnp1 * discreteMaxwellian1D L_v N_v k

/-- `semiLowFidStep` satisfies the semi-implicit low-fidelity scheme. -/
theorem semiLowFidStep_solves_scheme {L_v : ℝ} (hL : 0 < L_v) {N_v : ℕ} [NeZero N_v]
    {ε Δt lam : ℝ} (hε : ε ≠ 0) (hΔt : Δt ≠ 0) (hden1 : ε ^ 2 + lam * Δt ≠ 0)
    (rn advJ : Fin N_v → ℝ) (k : Fin N_v) :
    (semiLowFidStep L_v ε Δt lam rn advJ k - rn k) / Δt + advJ k =
      (1 / ε ^ 2) * discreteSemiPenalization1D L_v lam (semiLowFidStep L_v ε Δt lam rn advJ) k := by
  have hρ : discreteMacroDensity1D L_v (semiLowFidStep L_v ε Δt lam rn advJ) =
      semiLowFidDensity L_v Δt rn advJ := by
    change discreteMacroDensity1D L_v (fun k ↦
      (ε ^ 2 / (ε ^ 2 + lam * Δt)) * (rn k - Δt * advJ k) +
        (lam * Δt / (ε ^ 2 + lam * Δt)) * semiLowFidDensity L_v Δt rn advJ *
          discreteMaxwellian1D L_v N_v k) = _
    rw [discreteMacroDensity1D_add, discreteMacroDensity1D_smul, discreteMacroDensity1D_smul,
      discreteMacroDensity1D_sub, discreteMacroDensity1D_smul,
      discreteMacroDensity1D_discreteMaxwellian1D hL N_v]
    simp only [semiLowFidDensity]; field_simp [hden1]
  rw [discreteSemiPenalization1D_apply, hρ]
  simp only [semiLowFidStep]; field_simp [hε, hΔt, hden1]; ring

/-- Closed-form updated macroscopic density $\rho^{n+1}_H$ for the semi-implicit HF scheme. -/
noncomputable def semiHighFidDensity (L_v : ℝ) {N_v : ℕ} (σ : ℝ → ℝ → ℝ) (ε Δt lam : ℝ)
    (rn advJ : Fin N_v → ℝ) : ℝ :=
  let src := fun k ↦ discreteLinearBoltzmann1D L_v σ rn k - discreteSemiPenalization1D L_v lam rn k
  (discreteMacroDensity1D L_v rn - Δt * discreteMacroDensity1D L_v advJ) +
    (Δt / ε ^ 2) * discreteMacroDensity1D L_v src

/-- Closed-form semi-implicit high-fidelity update $r^{n+1}_{H,k}$. -/
noncomputable def semiHighFidStep (L_v : ℝ) {N_v : ℕ} (σ : ℝ → ℝ → ℝ) (ε Δt lam : ℝ)
    (rn advJ : Fin N_v → ℝ) (k : Fin N_v) : ℝ :=
  let ρnp1 := semiHighFidDensity L_v σ ε Δt lam rn advJ
  let src_k := discreteLinearBoltzmann1D L_v σ rn k - discreteSemiPenalization1D L_v lam rn k
  (ε ^ 2 / (ε ^ 2 + lam * Δt)) * (rn k - Δt * advJ k) +
    (lam * Δt / (ε ^ 2 + lam * Δt)) * ρnp1 * discreteMaxwellian1D L_v N_v k +
    (Δt / (ε ^ 2 + lam * Δt)) * src_k

/-- `semiHighFidStep` satisfies the semi-implicit HF scheme. -/
theorem semiHighFidStep_solves_scheme {L_v : ℝ} (hL : 0 < L_v) {N_v : ℕ} [NeZero N_v]
    (σ : ℝ → ℝ → ℝ) {ε Δt lam : ℝ} (hε : ε ≠ 0) (hΔt : Δt ≠ 0) (hden1 : ε ^ 2 + lam * Δt ≠ 0)
    (rn advJ : Fin N_v → ℝ) (k : Fin N_v) :
    (semiHighFidStep L_v σ ε Δt lam rn advJ k - rn k) / Δt + advJ k =
      (1 / ε ^ 2) * discreteLinearBoltzmann1D L_v σ rn k -
        (1 / ε ^ 2) * discreteSemiPenalization1D L_v lam rn k +
        (1 / ε ^ 2) * discreteSemiPenalization1D L_v lam
          (semiHighFidStep L_v σ ε Δt lam rn advJ) k := by
  have hρ : discreteMacroDensity1D L_v (semiHighFidStep L_v σ ε Δt lam rn advJ) =
      semiHighFidDensity L_v σ ε Δt lam rn advJ := by
    change discreteMacroDensity1D L_v (fun k ↦
      ((ε ^ 2 / (ε ^ 2 + lam * Δt)) * (rn k - Δt * advJ k) +
        (lam * Δt / (ε ^ 2 + lam * Δt)) * semiHighFidDensity L_v σ ε Δt lam rn advJ *
          discreteMaxwellian1D L_v N_v k) +
      (Δt / (ε ^ 2 + lam * Δt)) *
        (discreteLinearBoltzmann1D L_v σ rn k - discreteSemiPenalization1D L_v lam rn k)) = _
    rw [discreteMacroDensity1D_add, discreteMacroDensity1D_add,
      discreteMacroDensity1D_smul, discreteMacroDensity1D_smul, discreteMacroDensity1D_smul,
      discreteMacroDensity1D_sub, discreteMacroDensity1D_smul,
      discreteMacroDensity1D_discreteMaxwellian1D hL N_v]
    simp only [semiHighFidDensity]; field_simp [hε, hden1]; ring
  rw [discreteSemiPenalization1D_apply L_v lam (semiHighFidStep L_v σ ε Δt lam rn advJ) k, hρ]
  simp only [semiHighFidStep]; field_simp [hε, hΔt, hden1]; ring

/-- Closed-form semi-implicit flux update $j^{n+1}_{B,k}$. -/
noncomputable def semiFluxStep (L_v : ℝ) {N_v : ℕ} (σ : ℝ → ℝ → ℝ) (ε Δt : ℝ)
    (jn advRn advRnp1 : Fin N_v → ℝ) (k : Fin N_v) : ℝ :=
  let μk := collisionFreq1D σ (symmVelGridCoord L_v N_v k)
  let ϕ := semiControlPhi ε
  (ε ^ 2 / (ε ^ 2 + Δt * μk)) * (jn k - Δt * ϕ * advRn k) -
    (Δt * (1 - ε ^ 2 * ϕ) / (ε ^ 2 + Δt * μk)) * advRnp1 k

/-- `semiFluxStep` satisfies the second equation of the semi-implicit AP scheme. -/
theorem semiFluxStep_solves_scheme (L_v : ℝ) {N_v : ℕ} (σ : ℝ → ℝ → ℝ) {ε Δt : ℝ}
    (hε : ε ≠ 0) (hΔt : Δt ≠ 0)
    (hden : ∀ k : Fin N_v, ε ^ 2 + Δt * collisionFreq1D σ (symmVelGridCoord L_v N_v k) ≠ 0)
    (jn advRn advRnp1 : Fin N_v → ℝ) (k : Fin N_v) :
    (semiFluxStep L_v σ ε Δt jn advRn advRnp1 k - jn k) / Δt +
        semiControlPhi ε * advRn k =
      -(1 / ε ^ 2) * (collisionFreq1D σ (symmVelGridCoord L_v N_v k) *
          semiFluxStep L_v σ ε Δt jn advRn advRnp1 k +
        (1 - ε ^ 2 * semiControlPhi ε) * advRnp1 k) := by
  have hk := hden k; simp only [semiFluxStep]; field_simp [hε, hΔt, hk]; ring

/-- Outputs of one time step of the bi-fidelity semiconductor Boltzmann algorithm. -/
structure SemiBifidStepOutput (N_v N_x : ℕ) where
  /-- Selected important velocity node indices $\gamma^{n+1} \subseteq \mathrm{Fin}\,N_v$. -/
  selectedNodes : Finset (Fin N_v)
  /-- Low-fidelity even-component prediction $r^{n+1}_L$. -/
  rL : Fin N_v → SpatialVec N_x
  /-- High-fidelity even-component update $r^{n+1}_H$ evaluated on selected nodes. -/
  rH : Fin N_v → SpatialVec N_x
  /-- Reconstructed bi-fidelity even component $r^{n+1}_B$. -/
  rB : Fin N_v → SpatialVec N_x
  /-- Updated bi-fidelity odd flux component $j^{n+1}_B$. -/
  jB : Fin N_v → SpatialVec N_x
  /-- Reconstructed bi-fidelity distribution $f^{n+1}_B = r^{n+1}_B + \varepsilon j^{n+1}_B$. -/
  fB : Fin N_v → SpatialVec N_x

/-- One time step of Algorithm 3.3 using pivoted Cholesky node
selection (`pivotedCholeskyNormNodes`) and Gramian reconstruction (`bfReconstruct`). -/
noncomputable def semiBifidStep (L_v : ℝ) {N_v N_x : ℕ} (σ : ℝ → ℝ → ℝ)
    (ε Δt lam : ℝ) (M : ℕ) (δ : ℝ)
    (fBn advJn advRn advRBnp1 : Fin N_v → SpatialVec N_x) :
    SemiBifidStepOutput N_v N_x :=
  let rBn : Fin N_v → SpatialVec N_x := fun ℓ ↦
    WithLp.toLp 2 fun i ↦ discreteEvenPart1D (fun k ↦ fBn k i) ℓ
  let jBn : Fin N_v → SpatialVec N_x := fun ℓ ↦
    WithLp.toLp 2 fun i ↦ discreteOddPart1D ε (fun k ↦ fBn k i) ℓ
  let rLnp1 : Fin N_v → SpatialVec N_x := fun ℓ ↦
    WithLp.toLp 2 fun i ↦ semiLowFidStep L_v ε Δt lam (fun k ↦ rBn k i) (fun k ↦ advJn k i) ℓ
  let γnp1 : Finset (Fin N_v) := pivotedCholeskyNormNodes rLnp1 M δ
  let rHnp1 : Fin N_v → SpatialVec N_x := fun ℓ ↦
    WithLp.toLp 2 fun i ↦ semiHighFidStep L_v σ ε Δt lam (fun k ↦ rBn k i) (fun k ↦ advJn k i) ℓ
  let rBnp1 : Fin N_v → SpatialVec N_x := fun ℓ ↦ bfReconstruct rLnp1 rHnp1 γnp1 ℓ
  let jBnp1 : Fin N_v → SpatialVec N_x := fun ℓ ↦
    WithLp.toLp 2 fun i ↦ semiFluxStep L_v σ ε Δt
      (fun k ↦ jBn k i) (fun k ↦ advRn k i) (fun k ↦ advRBnp1 k i) ℓ
  let fBnp1 : Fin N_v → SpatialVec N_x := fun ℓ ↦
    WithLp.toLp 2 fun i ↦ discreteReconstruct1D ε (fun k ↦ rBnp1 k i) (fun k ↦ jBnp1 k i) ℓ
  { selectedNodes := γnp1, rL := rLnp1, rH := rHnp1, rB := rBnp1, jB := jBnp1, fB := fBnp1 }

end DiscreteSchemes

/-! ### Section 4: Weak Asymptotic-Preserving Property (Appendix C) -/

section WeakAP

private lemma discreteMaxwellian1D_le_inv_velSpacing {L_v : ℝ} (hL : 0 < L_v) {N_v : ℕ}
    [NeZero N_v] (w : Fin N_v) :
    discreteMaxwellian1D L_v N_v w ≤ (velSpacing L_v N_v)⁻¹ := by
  have hsp : 0 < velSpacing L_v N_v := velSpacing_pos hL (NeZero.pos N_v)
  have hle : velSpacing L_v N_v * discreteMaxwellian1D L_v N_v w ≤ 1 := by
    calc
      velSpacing L_v N_v * discreteMaxwellian1D L_v N_v w
        ≤ velSpacing L_v N_v * ∑ ℓ : Fin N_v, discreteMaxwellian1D L_v N_v ℓ :=
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun ℓ _ ↦ (discreteMaxwellian1D_pos hL ℓ).le)
              (Finset.mem_univ w))
            hsp.le
      _ = 1 := discreteMacroDensity1D_discreteMaxwellian1D hL N_v
  rw [← one_div, le_div_iff₀' hsp]
  exact hle

private lemma two_mul_L_mul_discreteMaxwellian1D_le {L_v : ℝ} (hL : 0 < L_v) {N_v : ℕ}
    [NeZero N_v] (w : Fin N_v) :
    2 * L_v * discreteMaxwellian1D L_v N_v w ≤ (N_v : ℝ) := by
  have hle := mul_le_mul_of_nonneg_left (discreteMaxwellian1D_le_inv_velSpacing hL w)
    (by positivity : 0 ≤ 2 * L_v)
  have hid : 2 * L_v * (velSpacing L_v N_v)⁻¹ = (N_v : ℝ) := by
    rw [velSpacing_apply]; field_simp [hL.ne', (Nat.cast_ne_zero.mpr (NeZero.ne N_v))]
  exact hle.trans_eq hid

private lemma abs_discreteMacroDensity1D_le (L_v : ℝ) {N_v : ℕ} {B : ℝ}
    (hL : 0 ≤ L_v) (hB : 0 ≤ B) {g : Fin N_v → ℝ} (hg : ∀ k : Fin N_v, |g k| ≤ B) :
    |discreteMacroDensity1D L_v g| ≤ 2 * L_v * B := by
  rw [discreteMacroDensity1D_apply, abs_mul, velSpacing_apply]
  have hsp_nn : 0 ≤ 2 * L_v / (N_v : ℝ) := by positivity
  rw [abs_of_nonneg hsp_nn]
  rcases Nat.eq_zero_or_pos N_v with rfl | hNv
  · simp only [CharP.cast_eq_zero, div_zero, Finset.univ_eq_empty, Finset.sum_empty, abs_zero,
      mul_zero]; positivity
  · have hsum : |∑ k : Fin N_v, g k| ≤ (N_v : ℝ) * B :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hg k).trans_eq (by simp))
    have hNv_ne : (N_v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNv.ne'
    exact (mul_le_mul_of_nonneg_left hsum hsp_nn).trans_eq (by field_simp [hNv_ne])

/-- Near-equilibrium decomposition bounds on the symmetric cell-centered velocity grid:
$|j^n_k| \le C_0$ and $|r^n_k - \rho(r^n) M^{\Delta v}_k| \le C_0 \varepsilon$. -/
theorem discreteEvenOdd_of_near_maxwellian (L_v : ℝ) {N_v : ℕ} {ε C0 : ℝ} (hε : 0 < ε)
    {fn : Fin N_v → ℝ}
    (hnear : ∀ k : Fin N_v,
      |fn k - discreteMacroDensity1D L_v fn * discreteMaxwellian1D L_v N_v k| ≤ C0 * ε) :
    discreteMacroDensity1D L_v (discreteEvenPart1D fn) = discreteMacroDensity1D L_v fn ∧
      (∀ k : Fin N_v, |discreteOddPart1D ε fn k| ≤ C0) ∧
      (∀ k : Fin N_v,
        |discreteEvenPart1D fn k -
          discreteMacroDensity1D L_v (discreteEvenPart1D fn) *
            discreteMaxwellian1D L_v N_v k| ≤ C0 * ε) := by
  set ρ := discreteMacroDensity1D L_v fn
  refine ⟨discreteMacroDensity1D_discreteEvenPart1D L_v fn, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hid : discreteOddPart1D ε fn k =
        ((fn k - ρ * discreteMaxwellian1D L_v N_v k) -
          (fn k.rev - ρ * discreteMaxwellian1D L_v N_v k.rev)) / (2 * ε) := by
      simp only [discreteOddPart1D, discreteMaxwellian1D_rev]; ring
    rw [hid, abs_div, abs_of_pos (by positivity : 0 < 2 * ε),
      div_le_iff₀ (by positivity : 0 < 2 * ε)]
    linarith [(abs_sub _ _).trans (add_le_add (hnear k) (hnear k.rev))]
  · rw [discreteMacroDensity1D_discreteEvenPart1D L_v fn]
    have hid : discreteEvenPart1D fn k - ρ * discreteMaxwellian1D L_v N_v k =
        ((fn k - ρ * discreteMaxwellian1D L_v N_v k) +
          (fn k.rev - ρ * discreteMaxwellian1D L_v N_v k.rev)) / 2 := by
      simp only [discreteEvenPart1D, discreteMaxwellian1D_rev]; ring
    rw [hid, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    linarith [(abs_add_le _ _).trans (add_le_add (hnear k) (hnear k.rev))]

/-- High-fidelity minus low-fidelity semi-implicit step bound $|r^{n+1}_{H,k} - r^{n+1}_{L,k}| =
\mathcal{O}(\varepsilon)$. -/
theorem semiHighFid_sub_semiLowFid_le {L_v : ℝ} (hL : 0 < L_v) {N_v : ℕ} [NeZero N_v]
    {σ : ℝ → ℝ → ℝ} {ε Δt lam Cσ C0 : ℝ} (hΔt : 0 < Δt) (hlam : 0 < lam)
    (hσ_symm : ∀ v w, σ v w = σ w v) (hσ_bd : ∀ v w, |σ v w| ≤ Cσ)
    {rn advJ : Fin N_v → ℝ}
    (hr_near : ∀ k : Fin N_v,
      |rn k - discreteMacroDensity1D L_v rn * discreteMaxwellian1D L_v N_v k| ≤ C0 * ε)
    (k : Fin N_v) :
    |semiHighFidStep L_v σ ε Δt lam rn advJ k - semiLowFidStep L_v ε Δt lam rn advJ k| ≤
      ((2 * (N_v : ℝ) * Cσ + lam) * C0 / lam) * ε := by
  have hCσ : 0 ≤ Cσ := (abs_nonneg _).trans (hσ_bd 0 0)
  have hC0ε : 0 ≤ C0 * ε := (abs_nonneg _).trans (hr_near k)
  have hρ_eq : semiHighFidDensity L_v σ ε Δt lam rn advJ =
      semiLowFidDensity L_v Δt rn advJ := by
    simp only [semiHighFidDensity, semiLowFidDensity, discreteMacroDensity1D_sub,
      discreteMacroDensity1D_discreteLinearBoltzmann1D_eq_zero L_v hσ_symm rn,
      discreteMacroDensity1D_discreteSemiPenalization1D_eq_zero hL lam rn,
      sub_self, mul_zero, add_zero]
  have hdiff : semiHighFidStep L_v σ ε Δt lam rn advJ k - semiLowFidStep L_v ε Δt lam rn advJ k =
      (Δt / (ε ^ 2 + lam * Δt)) *
        (discreteLinearBoltzmann1D L_v σ rn k - discreteSemiPenalization1D L_v lam rn k) := by
    simp only [semiHighFidStep, semiLowFidStep, hρ_eq]; ring
  set ρ := discreteMacroDensity1D L_v rn
  set M_fn : Fin N_v → ℝ := fun ℓ ↦ ρ * discreteMaxwellian1D L_v N_v ℓ
  have hQ_eq : discreteLinearBoltzmann1D L_v σ rn k =
      discreteLinearBoltzmann1D L_v σ (fun ℓ ↦ rn ℓ - M_fn ℓ) k := by
    rw [discreteLinearBoltzmann1D_sub, discreteLinearBoltzmann1D_mul_discreteMaxwellian1D, sub_zero]
  have hQ_bd : |discreteLinearBoltzmann1D L_v σ rn k| ≤ 2 * (N_v : ℝ) * Cσ * C0 * ε := by
    rw [hQ_eq, discreteLinearBoltzmann1D_apply, ← discreteMacroDensity1D_apply]
    have hM_mul : ∀ m q : Fin N_v,
        |discreteMaxwellian1D L_v N_v m * (rn q - M_fn q)| ≤
          (velSpacing L_v N_v)⁻¹ * (C0 * ε) := fun m q ↦ by
      rw [abs_mul, abs_of_pos (discreteMaxwellian1D_pos hL m)]
      exact mul_le_mul (discreteMaxwellian1D_le_inv_velSpacing hL m) (hr_near q)
        (abs_nonneg _) (inv_nonneg.mpr (velSpacing_pos hL (NeZero.pos N_v)).le)
    have hterm : ∀ ℓ : Fin N_v,
        |σ (symmVelGridCoord L_v N_v k) (symmVelGridCoord L_v N_v ℓ) *
          (discreteMaxwellian1D L_v N_v k * (rn ℓ - M_fn ℓ) -
            discreteMaxwellian1D L_v N_v ℓ * (rn k - M_fn k))| ≤
        2 * Cσ * (velSpacing L_v N_v)⁻¹ * (C0 * ε) := fun ℓ ↦ by
      rw [abs_mul]
      have hsub := (abs_sub _ _).trans (add_le_add (hM_mul k ℓ) (hM_mul ℓ k))
      exact (mul_le_mul (hσ_bd _ _) hsub (abs_nonneg _) hCσ).trans_eq (by ring)
    have hsp_pos : 0 < velSpacing L_v N_v := velSpacing_pos hL (NeZero.pos N_v)
    have hbd := abs_discreteMacroDensity1D_le L_v hL.le (by positivity) hterm
    have hid : 2 * L_v * (2 * Cσ * (velSpacing L_v N_v)⁻¹ * (C0 * ε)) =
        2 * (N_v : ℝ) * Cσ * C0 * ε := by
      rw [velSpacing_apply]; field_simp [hL.ne', (Nat.cast_ne_zero.mpr (NeZero.ne N_v))]
    exact hbd.trans_eq hid
  have hP_bd : |discreteSemiPenalization1D L_v lam rn k| ≤ lam * (C0 * ε) := by
    rw [discreteSemiPenalization1D_apply, abs_mul, abs_of_pos hlam, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (hr_near k) hlam.le
  have hfac_le : Δt / (ε ^ 2 + lam * Δt) ≤ 1 / lam := by
    rw [div_le_div_iff₀ (by positivity) hlam]; nlinarith [sq_nonneg ε]
  rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < Δt / (ε ^ 2 + lam * Δt))]
  have hsrc : |discreteLinearBoltzmann1D L_v σ rn k - discreteSemiPenalization1D L_v lam rn k| ≤
      (2 * (N_v : ℝ) * Cσ + lam) * C0 * ε := by
    linarith [(abs_sub _ _).trans (add_le_add hQ_bd hP_bd)]
  exact (mul_le_mul hfac_le hsrc (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- High-fidelity near-equilibrium preservation $|r^{n+1}_{H,k} - \rho^{n+1}_H M^{\Delta v}_k| =
\mathcal{O}(\varepsilon)$ for $0 < \varepsilon \le 1$. -/
theorem semiHighFid_near_maxwellian {L_v : ℝ} (hL : 0 < L_v) {N_v : ℕ} [NeZero N_v]
    {σ : ℝ → ℝ → ℝ} {ε Δt lam Cσ C0 CT : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hΔt : 0 < Δt) (hlam : 0 < lam) (hCT : 0 ≤ CT)
    (hσ_symm : ∀ v w, σ v w = σ w v) (hσ_bd : ∀ v w, |σ v w| ≤ Cσ)
    {rn advJ : Fin N_v → ℝ} (hadv_bd : ∀ k : Fin N_v, |advJ k| ≤ CT)
    (hr_near : ∀ k : Fin N_v,
      |rn k - discreteMacroDensity1D L_v rn * discreteMaxwellian1D L_v N_v k| ≤ C0 * ε)
    (k : Fin N_v) :
    |semiHighFidStep L_v σ ε Δt lam rn advJ k -
        semiHighFidDensity L_v σ ε Δt lam rn advJ * discreteMaxwellian1D L_v N_v k| ≤
      ((C0 + Δt * CT + (N_v : ℝ) * Δt * CT) / (lam * Δt) +
        (2 * (N_v : ℝ) * Cσ + lam) * C0 / lam) * ε := by
  set ρn := discreteMacroDensity1D L_v rn
  set ρnp1 := semiHighFidDensity L_v σ ε Δt lam rn advJ
  have hρnp1_eq : ρnp1 = ρn - Δt * discreteMacroDensity1D L_v advJ := by
    simp only [ρnp1, ρn, semiHighFidDensity, discreteMacroDensity1D_sub,
      discreteMacroDensity1D_discreteLinearBoltzmann1D_eq_zero L_v hσ_symm rn,
      discreteMacroDensity1D_discreteSemiPenalization1D_eq_zero hL lam rn,
      sub_self, mul_zero, add_zero]
  have hsplit : semiHighFidStep L_v σ ε Δt lam rn advJ k -
      ρnp1 * discreteMaxwellian1D L_v N_v k =
      (ε ^ 2 / (ε ^ 2 + lam * Δt)) *
        ((rn k - ρn * discreteMaxwellian1D L_v N_v k) - Δt * advJ k +
          Δt * discreteMacroDensity1D L_v advJ * discreteMaxwellian1D L_v N_v k) +
      (semiHighFidStep L_v σ ε Δt lam rn advJ k - semiLowFidStep L_v ε Δt lam rn advJ k) := by
    have hρ_eq : semiLowFidDensity L_v Δt rn advJ = ρnp1 := hρnp1_eq.symm
    simp only [semiHighFidStep, semiLowFidStep, hρ_eq]
    rw [hρnp1_eq]; field_simp [show ε ^ 2 + lam * Δt ≠ 0 by positivity]; ring
  have hadv_dens := abs_discreteMacroDensity1D_le L_v hL.le hCT hadv_bd
  have hterm1_inner : |(rn k - ρn * discreteMaxwellian1D L_v N_v k) - Δt * advJ k +
      Δt * discreteMacroDensity1D L_v advJ * discreteMaxwellian1D L_v N_v k| ≤
      (C0 + Δt * CT + (N_v : ℝ) * Δt * CT) := by
    have hC0_nn : 0 ≤ C0 := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hr_near k)) hε0
    have hε_le1_C0 : C0 * ε ≤ C0 := by nlinarith
    have htri := (abs_add_le ((rn k - ρn * discreteMaxwellian1D L_v N_v k) - Δt * advJ k)
      (Δt * discreteMacroDensity1D L_v advJ * discreteMaxwellian1D L_v N_v k)).trans
        (add_le_add (abs_sub _ _) le_rfl)
    have h2 : |Δt * advJ k| ≤ Δt * CT := by
      rw [abs_mul, abs_of_pos hΔt]; exact mul_le_mul_of_nonneg_left (hadv_bd k) hΔt.le
    have h3 : |Δt * discreteMacroDensity1D L_v advJ * discreteMaxwellian1D L_v N_v k| ≤
        (N_v : ℝ) * Δt * CT := by
      rw [abs_mul, abs_mul, abs_of_pos hΔt, abs_of_pos (discreteMaxwellian1D_pos hL k)]
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hadv_dens hΔt.le)
        (two_mul_L_mul_discreteMaxwellian1D_le hL k)
        (mul_nonneg (by positivity) (discreteMaxwellian1D_pos hL k).le)
        (mul_nonneg hΔt.le (mul_nonneg (by positivity) hCT))
      have h2L_pos : 0 < 2 * L_v := by positivity
      nlinarith
    linarith [hr_near k]
  have hfac1 : ε ^ 2 / (ε ^ 2 + lam * Δt) ≤ ε / (lam * Δt) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hε2 : ε ^ 2 ≤ ε := by nlinarith
    nlinarith [mul_pos hlam hΔt]
  have hterm1 : |(ε ^ 2 / (ε ^ 2 + lam * Δt)) *
      ((rn k - ρn * discreteMaxwellian1D L_v N_v k) - Δt * advJ k +
        Δt * discreteMacroDensity1D L_v advJ * discreteMaxwellian1D L_v N_v k)| ≤
      ((C0 + Δt * CT + (N_v : ℝ) * Δt * CT) / (lam * Δt)) * ε := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < ε ^ 2 / (ε ^ 2 + lam * Δt))]
    exact (mul_le_mul hfac1 hterm1_inner (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hterm2 := semiHighFid_sub_semiLowFid_le hL hΔt hlam hσ_symm hσ_bd (advJ := advJ) hr_near k
  rw [hsplit]; exact ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by ring)

/-- Uniform $\mathcal{O}(1)$ bound on `semiFluxStep` in the diffusive regime $0 < \varepsilon \le
1$. -/
theorem semiFluxStep_bound_of_le_one (L_v : ℝ) {N_v : ℕ} {σ : ℝ → ℝ → ℝ}
    {ε Δt μMin Cj CRn CRnp1 : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hΔt : 0 < Δt) (hμMin : 0 < μMin)
    (hμ_lower : ∀ k : Fin N_v, μMin ≤ collisionFreq1D σ (symmVelGridCoord L_v N_v k))
    {jn advRn advRnp1 : Fin N_v → ℝ} (hj_bd : ∀ k : Fin N_v, |jn k| ≤ Cj)
    (hRn_bd : ∀ k : Fin N_v, |advRn k| ≤ CRn) (hRnp1_bd : ∀ k : Fin N_v, |advRnp1 k| ≤ CRnp1)
    (k : Fin N_v) :
    |semiFluxStep L_v σ ε Δt jn advRn advRnp1 k| ≤ Cj + Δt * CRn + CRnp1 / μMin := by
  have hϕ : semiControlPhi ε = 1 := semiControlPhi_eq_one_of_le_one hε0 hε1
  set μk := collisionFreq1D σ (symmVelGridCoord L_v N_v k)
  have hμk : 0 < μk := lt_of_lt_of_le hμMin (hμ_lower k)
  have hden : 0 < ε ^ 2 + Δt * μk := by positivity
  simp only [semiFluxStep, hϕ, mul_one]
  have h1_fac : ε ^ 2 / (ε ^ 2 + Δt * μk) ≤ 1 :=
    div_le_one_of_le₀ (by nlinarith [mul_pos hΔt hμk]) hden.le
  have hΔt_adv : |Δt * advRn k| ≤ Δt * CRn := by
    rw [abs_mul, abs_of_pos hΔt]; exact mul_le_mul_of_nonneg_left (hRn_bd k) hΔt.le
  have h1_in : |jn k - Δt * advRn k| ≤ Cj + Δt * CRn := by
    linarith [(abs_sub (jn k) (Δt * advRn k)).trans (add_le_add (hj_bd k) hΔt_adv)]
  have h1 : |(ε ^ 2 / (ε ^ 2 + Δt * μk)) * (jn k - Δt * advRn k)| ≤ Cj + Δt * CRn := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < ε ^ 2 / (ε ^ 2 + Δt * μk))]
    exact (mul_le_mul h1_fac h1_in (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h2_num_nn : 0 ≤ Δt * (1 - ε ^ 2) := mul_nonneg hΔt.le (by nlinarith)
  have h2_fac : Δt * (1 - ε ^ 2) / (ε ^ 2 + Δt * μk) ≤ 1 / μMin :=
    (div_le_div_iff₀ hden hμk |>.mpr (by nlinarith [sq_pos_of_pos hε0, mul_pos hΔt hμk])).trans
      (one_div_le_one_div_of_le hμMin (hμ_lower k))
  have h2 : |(Δt * (1 - ε ^ 2) / (ε ^ 2 + Δt * μk)) * advRnp1 k| ≤ CRnp1 / μMin := by
    rw [abs_mul, abs_of_nonneg (div_nonneg h2_num_nn hden.le)]
    exact (mul_le_mul h2_fac (hRnp1_bd k) (abs_nonneg _) (by positivity)).trans_eq
      (one_div_mul_eq_div _ _)
  linarith [(abs_sub ((ε ^ 2 / (ε ^ 2 + Δt * μk)) * (jn k - Δt * advRn k))
    ((Δt * (1 - ε ^ 2) / (ε ^ 2 + Δt * μk)) * advRnp1 k)).trans (add_le_add h1 h2)]

/-- Weak asymptotic-preserving theorem for one step of the
bi-fidelity semiconductor Boltzmann algorithm (`semiBifidStep`) on the symmetric cell-centered
velocity mesh `symmVelGridCoord L_v N_v`. -/
theorem semiBifid_weak_ap {L_v : ℝ} (hL : 0 < L_v) {N_v N_x : ℕ} [NeZero N_v]
    {σ : ℝ → ℝ → ℝ} {ε Δt lam : ℝ} {M : ℕ} {δ Cσ μMin C0 CT CRn CRnp1 Cδ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hΔt : 0 < Δt) (hlam : 0 < lam)
    (hμMin : 0 < μMin) (hCT : 0 ≤ CT) (hNM : N_v ≤ M) (hδ0 : 0 ≤ δ) (hδ_le : δ ≤ Cδ * ε)
    (hσ_symm : ∀ v w, σ v w = σ w v) (hσ_even_v : ∀ v w, σ (-v) w = σ v w)
    (hσ_bd : ∀ v w, |σ v w| ≤ Cσ)
    (hμ_lower : ∀ ℓ : Fin N_v, μMin ≤ collisionFreq1D σ (symmVelGridCoord L_v N_v ℓ))
    {fBn advJn advRn advRBnp1 : Fin N_v → SpatialVec N_x}
    (hf_near : ∀ (ℓ : Fin N_v) (i : Fin N_x),
      |fBn ℓ i - discreteMacroDensity1D L_v (fun k ↦ fBn k i) *
        discreteMaxwellian1D L_v N_v ℓ| ≤ C0 * ε)
    (hadvJ_bd : ∀ (ℓ : Fin N_v) (i : Fin N_x), |advJn ℓ i| ≤ CT)
    (hadvRn_bd : ∀ (ℓ : Fin N_v) (i : Fin N_x), |advRn ℓ i| ≤ CRn)
    (hadvRB_bd : ∀ (ℓ : Fin N_v) (i : Fin N_x), |advRBnp1 ℓ i| ≤ CRnp1)
    (hadvRn_odd : ∀ (ℓ : Fin N_v) (i : Fin N_x), advRn ℓ.rev i = -advRn ℓ i)
    (hadvRB_odd : ∀ (ℓ : Fin N_v) (i : Fin N_x), advRBnp1 ℓ.rev i = -advRBnp1 ℓ i) :
    let out := semiBifidStep L_v σ ε Δt lam M δ fBn advJn advRn advRBnp1
    let cHL := (2 * (N_v : ℝ) * Cσ + lam) * C0 / lam
    let cH := (C0 + Δt * CT + (N_v : ℝ) * Δt * CT) / (lam * Δt) + cHL
    let cR := (1 + (N_v : ℝ)) * ((2 : ℝ) ^ N_v * cHL + Cδ) + cH
    let cJ := C0 + Δt * CRn + CRnp1 / μMin
    ∀ (ℓ : Fin N_v) (i : Fin N_x),
      |out.fB ℓ i - discreteMacroDensity1D L_v (fun k ↦ out.fB k i) *
        discreteMaxwellian1D L_v N_v ℓ| ≤ (cR + cJ) * ε := by
  intro out cHL cH cR cJ ℓ i
  have heo : ∀ j : Fin N_x,
      (∀ k : Fin N_v, |discreteOddPart1D ε (fun m ↦ fBn m j) k| ≤ C0) ∧
      (∀ k : Fin N_v, |discreteEvenPart1D (fun m ↦ fBn m j) k -
        discreteMacroDensity1D L_v (discreteEvenPart1D (fun m ↦ fBn m j)) *
          discreteMaxwellian1D L_v N_v k| ≤ C0 * ε) := fun j ↦
    let h := discreteEvenOdd_of_near_maxwellian L_v hε0 (fun k ↦ hf_near k j)
    ⟨h.2.1, h.2.2⟩
  have hHL_i : ∀ m : Fin N_v, |out.rH m i - out.rL m i| ≤ cHL * ε := fun m ↦
    semiHighFid_sub_semiLowFid_le hL hΔt hlam hσ_symm hσ_bd (advJ := fun k ↦ advJn k i) (heo i).2 m
  have hBF_err_ε : ∀ m : Fin N_v, |out.rH m i - out.rB m i| ≤ ((2 : ℝ) ^ N_v * cHL + Cδ) * ε := by
    intro m; have hchol := bfPointwise_error_le_cholesky out.rL out.rH hNM hδ0 m i
    change |out.rH m i - out.rB m i| ≤
      (2 : ℝ) ^ (pivotedCholeskyNormNodes out.rL M δ).card *
        (Finset.univ.sup' Finset.univ_nonempty fun q ↦ |out.rH q i - out.rL q i|) + δ at hchol
    have hsup_le : (Finset.univ.sup' Finset.univ_nonempty fun q ↦ |out.rH q i - out.rL q i|) ≤
        cHL * ε := by rw [Finset.sup'_le_iff (H := Finset.univ_nonempty)]; intro q _; exact hHL_i q
    have hcard_le : (2 : ℝ) ^ (pivotedCholeskyNormNodes out.rL M δ).card ≤ (2 : ℝ) ^ N_v :=
      pow_le_pow_right₀ (by norm_num) (card_pivotedCholeskyNodes_le out.rL M (δ ^ 2))
    have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun q ↦ |out.rH q i - out.rL q i| :=
      (abs_nonneg _).trans (Finset.le_sup' (fun q ↦ |out.rH q i - out.rL q i|) (Finset.mem_univ m))
    have hmul := mul_le_mul hcard_le hsup_le hsup_nn (by positivity); linarith
  set ρH := semiHighFidDensity L_v σ ε Δt lam
    (fun k ↦ discreteEvenPart1D (fun q ↦ fBn q i) k) (fun k ↦ advJn k i)
  have hH_near : ∀ m : Fin N_v,
      |out.rH m i - ρH * discreteMaxwellian1D L_v N_v m| ≤ cH * ε := fun m ↦
    semiHighFid_near_maxwellian hL hε0 hε1 hΔt hlam hCT hσ_symm hσ_bd
      (fun k ↦ hadvJ_bd k i) (heo i).2 m
  have hρ_diff : |ρH - discreteMacroDensity1D L_v (fun k ↦ out.rB k i)| ≤
      2 * L_v * (((2 : ℝ) ^ N_v * cHL + Cδ) * ε) := by
    have hρH_eq : discreteMacroDensity1D L_v (fun k ↦ out.rH k i) = ρH := by
      have hQ_mass := discreteMacroDensity1D_discreteLinearBoltzmann1D_eq_zero L_v hσ_symm
        (fun k ↦ discreteEvenPart1D (fun q ↦ fBn q i) k)
      have hP_mass := discreteMacroDensity1D_discreteSemiPenalization1D_eq_zero hL lam
        (fun k ↦ discreteEvenPart1D (fun q ↦ fBn q i) k)
      change discreteMacroDensity1D L_v (fun k ↦
        ((ε ^ 2 / (ε ^ 2 + lam * Δt)) *
            (discreteEvenPart1D (fun q ↦ fBn q i) k - Δt * advJn k i) +
          (lam * Δt / (ε ^ 2 + lam * Δt)) * ρH * discreteMaxwellian1D L_v N_v k) +
        (Δt / (ε ^ 2 + lam * Δt)) *
          (discreteLinearBoltzmann1D L_v σ (fun q ↦ discreteEvenPart1D (fun r ↦ fBn r i) q) k -
            discreteSemiPenalization1D L_v lam
              (fun q ↦ discreteEvenPart1D (fun r ↦ fBn r i) q) k)) = _
      simp only [discreteMacroDensity1D_add, discreteMacroDensity1D_smul,
        discreteMacroDensity1D_sub, hQ_mass, hP_mass,
        discreteMacroDensity1D_discreteMaxwellian1D hL N_v, sub_self, mul_zero, add_zero]
      have hρH_simp : ρH =
          discreteMacroDensity1D L_v (fun k ↦ discreteEvenPart1D (fun q ↦ fBn q i) k) -
            Δt * discreteMacroDensity1D L_v (fun k ↦ advJn k i) := by
        simp only [ρH, semiHighFidDensity, discreteMacroDensity1D_sub, hQ_mass, hP_mass,
          sub_self, mul_zero, add_zero]
      rw [hρH_simp]; field_simp [show ε ^ 2 + lam * Δt ≠ 0 by positivity]
    rw [← hρH_eq, ← discreteMacroDensity1D_sub]
    exact abs_discreteMacroDensity1D_le L_v hL.le ((abs_nonneg _).trans (hBF_err_ε ℓ)) hBF_err_ε
  have hrB_near : |out.rB ℓ i - discreteMacroDensity1D L_v (fun k ↦ out.rB k i) *
      discreteMaxwellian1D L_v N_v ℓ| ≤ cR * ε := by
    have hsplit : out.rB ℓ i - discreteMacroDensity1D L_v (fun k ↦ out.rB k i) *
        discreteMaxwellian1D L_v N_v ℓ =
        -(out.rH ℓ i - out.rB ℓ i) +
          (out.rH ℓ i - ρH * discreteMaxwellian1D L_v N_v ℓ) +
          (ρH - discreteMacroDensity1D L_v (fun k ↦ out.rB k i)) *
            discreteMaxwellian1D L_v N_v ℓ := by ring
    rw [hsplit]
    have hnn : 0 ≤ 2 * L_v * (((2 : ℝ) ^ N_v * cHL + Cδ) * ε) := (abs_nonneg _).trans hρ_diff
    have h3 : |ρH - discreteMacroDensity1D L_v (fun k ↦ out.rB k i)| *
        discreteMaxwellian1D L_v N_v ℓ ≤
        (N_v : ℝ) * (((2 : ℝ) ^ N_v * cHL + Cδ) * ε) := by
      have hmul := mul_le_mul_of_nonneg_right hρ_diff (discreteMaxwellian1D_pos hL ℓ).le
      have hM_le := mul_le_mul_of_nonneg_right (two_mul_L_mul_discreteMaxwellian1D_le hL ℓ)
        ((abs_nonneg _).trans (hBF_err_ε ℓ))
      linarith
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_neg, abs_mul, abs_of_pos (discreteMaxwellian1D_pos hL ℓ)]
    linarith [hBF_err_ε ℓ, hH_near ℓ]
  have hjB_odd : ∀ k : Fin N_v, out.jB k.rev i = -out.jB k i := fun k ↦ by
    have hμ_rev : collisionFreq1D σ (symmVelGridCoord L_v N_v k.rev) =
        collisionFreq1D σ (symmVelGridCoord L_v N_v k) := by
      rw [symmVelGridCoord_rev L_v k, collisionFreq1D_neg_of_even hσ_even_v]
    simp only [out, semiBifidStep, semiFluxStep, hμ_rev, discreteOddPart1D_rev,
      hadvRn_odd k i, hadvRB_odd k i]; ring
  have hρf_eq : discreteMacroDensity1D L_v (fun k ↦ out.fB k i) =
      discreteMacroDensity1D L_v (fun k ↦ out.rB k i) := by
    have hdecomp : (fun k : Fin N_v ↦ out.fB k i) =
        fun k ↦ out.rB k i + ε * out.jB k i := funext fun _ ↦ rfl
    rw [hdecomp, discreteMacroDensity1D_add, discreteMacroDensity1D_smul,
      discreteMacroDensity1D_eq_zero_of_rev_odd L_v (g := fun k ↦ out.jB k i) hjB_odd,
      mul_zero, add_zero]
  have hjB_bd : |out.jB ℓ i| ≤ cJ :=
    semiFluxStep_bound_of_le_one L_v hε0 hε1 hΔt hμMin hμ_lower (heo i).1
      (fun k ↦ hadvRn_bd k i) (fun k ↦ hadvRB_bd k i) ℓ
  have hf_split : out.fB ℓ i - discreteMacroDensity1D L_v (fun k ↦ out.fB k i) *
      discreteMaxwellian1D L_v N_v ℓ =
      (out.rB ℓ i - discreteMacroDensity1D L_v (fun k ↦ out.rB k i) *
        discreteMaxwellian1D L_v N_v ℓ) + ε * out.jB ℓ i := by
    rw [hρf_eq]; simp only [out, semiBifidStep, discreteReconstruct1D]; ring
  rw [hf_split]
  have htri := abs_add_le (out.rB ℓ i - discreteMacroDensity1D L_v (fun k ↦ out.rB k i) *
      discreteMaxwellian1D L_v N_v ℓ) (ε * out.jB ℓ i)
  rw [abs_mul, abs_of_pos hε0] at htri
  have hεj : ε * |out.jB ℓ i| ≤ cJ * ε := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right hjB_bd hε0.le
  linarith

/-- Non-vacuity witness showing that all hypotheses of `semiBifid_weak_ap` are jointly satisfied on
a non-degenerate multi-point velocity grid (`N_v = 2`, `L_v = 1`) with uniform collision kernel
$\sigma \equiv 1$ and discrete Maxwellian equilibrium initial data. -/
theorem exists_joint_witness_semiBifid_weak_ap :
    let L_v : ℝ := 1
    let N_v : ℕ := 2
    let N_x : ℕ := 1
    let σ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let ε : ℝ := 1 / 2
    let Δt : ℝ := 1 / 10
    let lam : ℝ := 1
    let M : ℕ := 2
    let δ : ℝ := 1 / 10
    let fBn : Fin N_v → SpatialVec N_x :=
      fun ℓ ↦ WithLp.toLp 2 fun _ ↦ discreteMaxwellian1D L_v N_v ℓ
    0 < L_v ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < Δt ∧ 0 < lam ∧ N_v ≤ M ∧ 0 ≤ δ ∧ δ ≤ 1 * ε ∧
      (∀ v w, σ v w = σ w v) ∧ (∀ v w, σ (-v) w = σ v w) ∧ (∀ v w, |σ v w| ≤ 1) ∧
      (∀ ℓ : Fin N_v, 1 ≤ collisionFreq1D σ (symmVelGridCoord L_v N_v ℓ)) ∧
      (∀ (ℓ : Fin N_v) (i : Fin N_x),
        |fBn ℓ i - discreteMacroDensity1D L_v (fun k ↦ fBn k i) *
          discreteMaxwellian1D L_v N_v ℓ| ≤ 1 * ε) := by
  dsimp only
  refine ⟨zero_lt_one, by norm_num, by norm_num, by norm_num, zero_lt_one, le_rfl,
    by norm_num, by norm_num, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ by norm_num,
    fun ℓ ↦ ?_, fun ℓ i ↦ ?_⟩
  · rw [collisionFreq1D_apply]
    simp only [one_mul, integral_stdMaxwellian1D, le_rfl]
  · change |discreteMaxwellian1D 1 2 ℓ -
      discreteMacroDensity1D 1 (fun k : Fin 2 ↦ discreteMaxwellian1D 1 2 k) *
        discreteMaxwellian1D 1 2 ℓ| ≤ 1 * (1 / 2)
    rw [discreteMacroDensity1D_discreteMaxwellian1D zero_lt_one 2, one_mul, sub_self, abs_zero]
    norm_num

end WeakAP

/-! ### Section 5: Section 5.1.1 Test I(a) Benchmark Definitions and Properties -/

section TestIa

/-- External electric potential $\Phi(x) = \exp(-50 e (1/4 - x)^2)$ in Test I(a). -/
noncomputable def testIaPotential (x : ℝ) : ℝ := Real.exp (-50 * Real.exp 1 * (1 / 4 - x) ^ 2)

@[simp, grind =] lemma testIaPotential_apply (x : ℝ) :
    testIaPotential x = Real.exp (-50 * Real.exp 1 * (1 / 4 - x) ^ 2) := rfl

theorem testIaPotential_pos (x : ℝ) : 0 < testIaPotential x := Real.exp_pos _

theorem testIaPotential_le_one (x : ℝ) : testIaPotential x ≤ 1 := by
  rw [testIaPotential_apply, Real.exp_le_one_iff]
  have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1; have hsq : 0 ≤ (1 / 4 - x) ^ 2 := sq_nonneg _
  nlinarith

/-- Equilibrium initial distribution $f^{\mathrm{in}}(x, v) = (2\pi)^{-1/2} \exp(-v^2 / 2)$ in
Test I(a). -/
noncomputable def testIaInitCond (_x v : ℝ) : ℝ := stdMaxwellian1D v

@[simp, grind =] lemma testIaInitCond_apply (x v : ℝ) :
    testIaInitCond x v = stdMaxwellian1D v := rfl
theorem testIaInitCond_pos (x v : ℝ) : 0 < testIaInitCond x v := stdMaxwellian1D_pos v
theorem testIaInitCond_neg_vel (x v : ℝ) : testIaInitCond x (-v) = testIaInitCond x v :=
  stdMaxwellian1D_neg v
theorem macroDensity1D_testIaInitCond (x : ℝ) : macroDensity1D (testIaInitCond x) = 1 :=
  integral_stdMaxwellian1D

/-- Anisotropic collision cross-section
$\sigma(v, w) = 1 + M(v) \exp(-(v^2 - w^2 + 1)^2) + M(w) \exp(-(v^2 - w^2 - 1)^2)$ in Test I(a). -/
noncomputable def testIaCrossSection (v w : ℝ) : ℝ :=
  1 + stdMaxwellian1D v * Real.exp (-(v ^ 2 - w ^ 2 + 1) ^ 2) +
    stdMaxwellian1D w * Real.exp (-(v ^ 2 - w ^ 2 - 1) ^ 2)

@[simp, grind =] lemma testIaCrossSection_apply (v w : ℝ) :
    testIaCrossSection v w =
      1 + stdMaxwellian1D v * Real.exp (-(v ^ 2 - w ^ 2 + 1) ^ 2) +
        stdMaxwellian1D w * Real.exp (-(v ^ 2 - w ^ 2 - 1) ^ 2) := rfl

theorem testIaCrossSection_symm (v w : ℝ) : testIaCrossSection v w = testIaCrossSection w v := by
  simp only [testIaCrossSection_apply]
  have he1 : -(v ^ 2 - w ^ 2 + 1) ^ 2 = -(w ^ 2 - v ^ 2 - 1) ^ 2 := by ring
  have he2 : -(v ^ 2 - w ^ 2 - 1) ^ 2 = -(w ^ 2 - v ^ 2 + 1) ^ 2 := by ring
  rw [he1, he2]; ring

theorem one_le_testIaCrossSection (v w : ℝ) : 1 ≤ testIaCrossSection v w := by
  simp only [testIaCrossSection_apply]
  have h1 : 0 < stdMaxwellian1D v * Real.exp (-(v ^ 2 - w ^ 2 + 1) ^ 2) :=
    mul_pos (stdMaxwellian1D_pos v) (Real.exp_pos _)
  have h2 : 0 < stdMaxwellian1D w * Real.exp (-(v ^ 2 - w ^ 2 - 1) ^ 2) :=
    mul_pos (stdMaxwellian1D_pos w) (Real.exp_pos _)
  linarith

theorem testIaCrossSection_pos (v w : ℝ) : 0 < testIaCrossSection v w :=
  lt_of_lt_of_le zero_lt_one (one_le_testIaCrossSection v w)

theorem testIaCrossSection_even_left (v w : ℝ) :
    testIaCrossSection (-v) w = testIaCrossSection v w := by
  simp only [testIaCrossSection_apply, stdMaxwellian1D_neg, neg_sq]

theorem testIaCrossSection_even_right (v w : ℝ) :
    testIaCrossSection v (-w) = testIaCrossSection v w := by
  simp only [testIaCrossSection_apply, stdMaxwellian1D_neg, neg_sq]

end TestIa

end Papers.arxiv_2507_19945
