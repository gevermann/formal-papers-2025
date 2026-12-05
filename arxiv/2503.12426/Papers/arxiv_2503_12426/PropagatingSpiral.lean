module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Theodorou, Stavros Komineas,
   "Traveling antiferromagnetic domain walls in a magnetic field", arXiv:2503.12426 (v1),
   https://arxiv.org/abs/2503.12426v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12426.SigmaModel
public import Papers.arxiv_2503_12426.TravelingDomainWall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Propagating Spiral Solutions and Traveling Variational Functional

This module formalizes Section III of Theodorou and Komineas (`arXiv:2503.12426v1`), introducing
the traveling variational functional $F$ for $\lambda = 0$, proving its Euler--Lagrange
equivalence to the traveling-wave ordinary differential equation, deriving the in-plane
propagating spiral solution above the critical domain-wall velocity $v_c = \sqrt{1 - h^2}$, and
analyzing its energy density and spatial period.

## Main declarations

- `Papers.arxiv_2503_12426.travelingEnergyDensity`, `travelingFunctionalOn`: Traveling
  variational energy density and interval functional $F$ from Eq. (`eq:energy_traveling`).
- `Papers.arxiv_2503_12426.travelingFunctional_firstVariation_eq`,
  `eulerLagrange_travelingFunctional_iff`, `eulerLagrange_travelingFunctional_global_iff`:
  Integration-by-parts first variation on $[a, b]$ and exact equivalence between stationarity
  under $C^1$ tangent variations and the traveling-wave ODE (`SatisfiesTravelingWaveODE h 0 v`).
- `Papers.arxiv_2503_12426.inPlaneNeel`, `travelingEnergyDensity_inPlaneNeel`: In-plane
  N\'eel ansatz $\mathbf{n} = (\cos\Phi, \sin\Phi, 0)$ from Eq. (`eq:inplane_periodic`) and its
  reduced energy density.
- `Papers.arxiv_2503_12426.spiralMinEnergyDensity`, `inPlaneEnergyDensity_square_completion`,
  `spiralMinEnergyDensity_le_inPlane`: Minimizing wavenumber $\Phi' = -hv/(1-v^2)$ from
  Eq. (`eq:spiral_Phi_prime`) and minimum energy density $f = (1 - h^2 - v^2)/(2(1 - v^2))$.
- `Papers.arxiv_2503_12426.propagatingSpiralNeel`, `propagatingSpiral_satisfiesSigmaModel`:
  Propagating spiral N\'eel field solving the $(1+1)$D nonlinear $\sigma$-model PDE.
- `Papers.arxiv_2503_12426.spiralMinEnergyDensity_neg_iff`,
  `propagatingSpiral_functional_lt_polarized`: Energy comparison against the polarized ground
  states $\mathbf{n} = \pm\hat{\mathbf{e}}_3$, showing $F < 0$ for $|v| > v_c$.
- `Papers.arxiv_2503_12426.spiralPeriod`, `inPlaneNeel_spiral_periodic`,
  `tendsto_spiralPeriod_one`, `spiralPeriod_at_criticalVelocity`,
  `erratum_spiralPeriod_at_vc_counterexample`: Spatial period $2\pi(1 - v^2)/|hv|$, vanishing
  limit as $v \to 1^-$, exact value at $v = v_c$, and counterexample to the inverted expression
  at line 356.

## Source correspondence

- `main.tex` (`arXiv:2503.12426v1`), Section III:
  - Eq. (`eq:energy_traveling`), line 330;
  - Eq. (`eq:inplane_periodic`) and unnumbered reduced functional, lines 336--342;
  - Eq. (`eq:spiral_Phi_prime`) and unnumbered minimum density $f$, lines 344--350;
  - Energy comparison $F < 0$ for $v > v_c$, line 351;
  - Spiral period and limits, lines 355--356.

## Formalization Notes

- `main.tex`, Section III, line 356: at $v = v_c = \sqrt{1 - h^2}$
  ($0 < h < 1$), substituting $1 - v_c^2 = h^2$ into $2\pi(1 - v^2)/(hv)$ yields
  $2\pi h / \sqrt{1 - h^2}$ (`spiralPeriod_at_criticalVelocity`), whereas line 356 prints the
  inverted fraction $2\pi\sqrt{1 - h^2}/h$ (`erratum_spiralPeriod_at_vc_counterexample`).
-/

namespace Papers.arxiv_2503_12426

open Real Filter
open scoped Matrix Topology

public section

/-! ### Traveling variational functional and Euler--Lagrange equivalence -/

/-- Traveling variational energy density
$\frac{1 - v^2}{2}\mathbf{n}'^2 + hv\,\hat{\mathbf{e}}_3 \cdot (\mathbf{n} \times \mathbf{n}')
+ \frac{1 - h^2}{2}(1 - n_3^2)$ from Eq. (`eq:energy_traveling`). -/
noncomputable def travelingEnergyDensity (h v : ℝ) (n n' : Fin 3 → ℝ) : ℝ :=
  ((1 - v ^ 2) / 2) * (n' ⬝ᵥ n') +
    (h * v) * (e₃ ⬝ᵥ (n ⨯₃ n')) +
    ((1 - h ^ 2) / 2) * (1 - n 2 ^ 2)

lemma travelingEnergyDensity_def (h v : ℝ) (n n' : Fin 3 → ℝ) :
    travelingEnergyDensity h v n n' =
      ((1 - v ^ 2) / 2) * (n' ⬝ᵥ n') +
        (h * v) * (e₃ ⬝ᵥ (n ⨯₃ n')) +
        ((1 - h ^ 2) / 2) * (1 - n 2 ^ 2) := by
  unfold travelingEnergyDensity; rfl

/-- Traveling variational functional
$F[\mathbf{n}] = \int_a^b \left[\frac{1-v^2}{2}\mathbf{n}'^2
+ hv\,\hat{\mathbf{e}}_3 \cdot (\mathbf{n} \times \mathbf{n}')
+ \frac{1-h^2}{2}(1 - n_3^2)\right]\,dx$
on $[a, b]$ from Eq. (`eq:energy_traveling`). -/
noncomputable def travelingFunctionalOn (h v a b : ℝ) (n : ℝ → Fin 3 → ℝ) : ℝ :=
  ∫ x in a..b, travelingEnergyDensity h v (n x) (deriv n x)

lemma travelingFunctionalOn_def (h v a b : ℝ) (n : ℝ → Fin 3 → ℝ) :
    travelingFunctionalOn h v a b n =
      ∫ x in a..b, travelingEnergyDensity h v (n x) (deriv n x) := by
  unfold travelingFunctionalOn; rfl

private lemma hasDerivAt_pi3 {f : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {x : ℝ}
    (h0 : HasDerivAt (fun s ↦ f s 0) (v 0) x)
    (h1 : HasDerivAt (fun s ↦ f s 1) (v 1) x)
    (h2 : HasDerivAt (fun s ↦ f s 2) (v 2) x) :
    HasDerivAt f v x := by
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ v =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v i) := by
    ext c
    simp
  rw [hasDerivAt_iff_hasFDerivAt, hpi, hasFDerivAt_pi]
  intro i
  fin_cases i
  · simpa [hasDerivAt_iff_hasFDerivAt] using h0
  · simpa [hasDerivAt_iff_hasFDerivAt] using h1
  · simpa [hasDerivAt_iff_hasFDerivAt] using h2

private lemma hasDerivAt_coord {f : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {x : ℝ}
    (hf : HasDerivAt f v x) (i : Fin 3) :
    HasDerivAt (fun s ↦ f s i) (v i) x := by
  have hproj : HasFDerivAt (fun w : Fin 3 → ℝ ↦ w i) (ContinuousLinearMap.proj i) (f x) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  refine (hproj.comp x hf.hasFDerivAt).congr_fderiv ?_
  ext; simp

private lemma hasDerivAt_dotProduct {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ f s ⬝ᵥ g s) (f' ⬝ᵥ g x + f x ⬝ᵥ g') x := by
  have h0 := (hasDerivAt_coord hf 0).mul (hasDerivAt_coord hg 0)
  have h1 := (hasDerivAt_coord hf 1).mul (hasDerivAt_coord hg 1)
  have h2 := (hasDerivAt_coord hf 2).mul (hasDerivAt_coord hg 2)
  exact ((h0.add h1).add h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp [dotProduct, Fin.sum_univ_three, add_assoc])
    |>.congr_deriv (by simp [dotProduct, Fin.sum_univ_three]; ring)

private lemma hasDerivAt_cross3 {f g : ℝ → Fin 3 → ℝ} {f' g' : Fin 3 → ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun s ↦ f s ⨯₃ g s) (f' ⨯₃ g x + f x ⨯₃ g') x := by
  refine hasDerivAt_pi3 ?_ ?_ ?_
  · exact (((hasDerivAt_coord hf 1).mul (hasDerivAt_coord hg 2)).sub
      ((hasDerivAt_coord hf 2).mul (hasDerivAt_coord hg 1))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [cross_apply])
      |>.congr_deriv (by simp [cross_apply]; ring)
  · exact (((hasDerivAt_coord hf 2).mul (hasDerivAt_coord hg 0)).sub
      ((hasDerivAt_coord hf 0).mul (hasDerivAt_coord hg 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [cross_apply])
      |>.congr_deriv (by simp [cross_apply]; ring)
  · exact (((hasDerivAt_coord hf 0).mul (hasDerivAt_coord hg 1)).sub
      ((hasDerivAt_coord hf 1).mul (hasDerivAt_coord hg 0))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [cross_apply])
      |>.congr_deriv (by simp [cross_apply]; ring)

private lemma continuous_dotProduct {f g : ℝ → Fin 3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun s ↦ f s ⬝ᵥ g s) := by
  have hc : ∀ i : Fin 3, Continuous (fun s ↦ f s i * g s i) := fun i ↦
    (continuous_apply i |>.comp hf).mul (continuous_apply i |>.comp hg)
  simp only [dotProduct, Fin.sum_univ_three]
  exact ((hc 0).add (hc 1)).add (hc 2)

private lemma continuous_cross3 {f g : ℝ → Fin 3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun s ↦ f s ⨯₃ g s) := by
  rw [continuous_pi_iff]
  intro i; fin_cases i
  · simp only [Fin.zero_eta, cross_apply, Matrix.cons_val_zero]
    exact ((continuous_apply 1 |>.comp hf).mul (continuous_apply 2 |>.comp hg)).sub
      ((continuous_apply 2 |>.comp hf).mul (continuous_apply 1 |>.comp hg))
  · simp only [Fin.mk_one, cross_apply, Matrix.cons_val_one]
    exact ((continuous_apply 2 |>.comp hf).mul (continuous_apply 0 |>.comp hg)).sub
      ((continuous_apply 0 |>.comp hf).mul (continuous_apply 2 |>.comp hg))
  · simp only [Fin.reduceFinMk, cross_apply, Matrix.cons_val_two]
    exact ((continuous_apply 0 |>.comp hf).mul (continuous_apply 1 |>.comp hg)).sub
      ((continuous_apply 1 |>.comp hf).mul (continuous_apply 0 |>.comp hg))

private lemma continuous_travelingEulerVec (h v : ℝ) {n : ℝ → Fin 3 → ℝ}
    (hn1 : Differentiable ℝ n) (hn2 : Differentiable ℝ (deriv n))
    (hcont2 : Continuous (iteratedDeriv 2 n)) :
    Continuous (fun x ↦
      (1 - v ^ 2) • iteratedDeriv 2 n x +
        (2 * h * v) • (e₃ ⨯₃ deriv n x) +
        ((1 - h ^ 2) * n x 2) • e₃) := by
  have hn_2 : Continuous (fun x ↦ n x 2) := continuous_apply 2 |>.comp hn1.continuous
  have hcross : Continuous (fun x ↦ e₃ ⨯₃ deriv n x) :=
    continuous_cross3 continuous_const hn2.continuous
  exact ((hcont2.const_smul (1 - v ^ 2)).add (hcross.const_smul (2 * h * v))).add
    ((continuous_const.mul hn_2).smul continuous_const)

/-- Integration-by-parts first-variation identity for the traveling variational functional
(`eq:energy_traveling`): for any $C^2$ profile $\mathbf{n} : \mathbb{R} \to \mathbb{R}^3$ and any
$C^1$ variation $\boldsymbol{\eta} : \mathbb{R} \to \mathbb{R}^3$ with
$\boldsymbol{\eta}(a) = \boldsymbol{\eta}(b) = 0$, the first variation of $F$ equals minus the
$L^2([a, b])$ pairing of $\boldsymbol{\eta}$ with
$(1 - v^2)\mathbf{n}'' + 2hv\,\hat{\mathbf{e}}_3 \times \mathbf{n}'
+ (1 - h^2)n_3\hat{\mathbf{e}}_3$. -/
theorem travelingFunctional_firstVariation_eq (h v a b : ℝ)
    (n eta : ℝ → Fin 3 → ℝ)
    (hn1 : Differentiable ℝ n) (hn2 : Differentiable ℝ (deriv n))
    (hcont2 : Continuous (iteratedDeriv 2 n))
    (heta1 : Differentiable ℝ eta) (hcont_eta' : Continuous (deriv eta))
    (ha : eta a = 0) (hb : eta b = 0) :
    ∫ x in a..b,
        ((1 - v ^ 2) * (deriv n x ⬝ᵥ deriv eta x) +
          (h * v) * (e₃ ⬝ᵥ (eta x ⨯₃ deriv n x + n x ⨯₃ deriv eta x)) -
          (1 - h ^ 2) * n x 2 * eta x 2) =
      -∫ x in a..b,
        (eta x ⬝ᵥ
          ((1 - v ^ 2) • iteratedDeriv 2 n x +
            (2 * h * v) • (e₃ ⨯₃ deriv n x) +
            ((1 - h ^ 2) * n x 2) • e₃)) := by
  let lhs : ℝ → ℝ := fun x ↦
    (1 - v ^ 2) * (deriv n x ⬝ᵥ deriv eta x) +
      (h * v) * (e₃ ⬝ᵥ (eta x ⨯₃ deriv n x + n x ⨯₃ deriv eta x)) -
      (1 - h ^ 2) * n x 2 * eta x 2
  let rhs : ℝ → ℝ := fun x ↦
    eta x ⬝ᵥ
      ((1 - v ^ 2) • iteratedDeriv 2 n x +
        (2 * h * v) • (e₃ ⨯₃ deriv n x) +
        ((1 - h ^ 2) * n x 2) • e₃)
  let bnd : ℝ → ℝ := fun x ↦
    (1 - v ^ 2) * (deriv n x ⬝ᵥ eta x) + (h * v) * (e₃ ⬝ᵥ (n x ⨯₃ eta x))
  have hderiv : ∀ x : ℝ, HasDerivAt bnd (lhs x + rhs x) x := by
    intro x
    have hn2' : HasDerivAt (deriv n) (iteratedDeriv 2 n x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hn2 x).hasDerivAt
    have hd1 := hasDerivAt_dotProduct hn2' (heta1 x).hasDerivAt
    have hdCross := hasDerivAt_cross3 (hn1 x).hasDerivAt (heta1 x).hasDerivAt
    have hd2 : HasDerivAt (fun s ↦ e₃ ⬝ᵥ (n s ⨯₃ eta s))
        (e₃ ⬝ᵥ (deriv n x ⨯₃ eta x + n x ⨯₃ deriv eta x)) x :=
      (hasDerivAt_dotProduct (hasDerivAt_const x e₃) hdCross).congr_deriv
        (by simp [dotProduct, Fin.sum_univ_three])
    refine ((hd1.const_mul (1 - v ^ 2)).add (hd2.const_mul (h * v))).congr_deriv ?_
    dsimp only [lhs, rhs]
    simp only [dotProduct, cross_apply, Fin.sum_univ_three, e₃_apply_zero, e₃_apply_one,
      e₃_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcont_lhs : Continuous lhs :=
    ((continuous_const.mul (continuous_dotProduct hn2.continuous hcont_eta')).add
      (continuous_const.mul (continuous_dotProduct continuous_const
        ((continuous_cross3 heta1.continuous hn2.continuous).add
          (continuous_cross3 hn1.continuous hcont_eta'))))).sub
      ((continuous_const.mul (continuous_apply 2 |>.comp hn1.continuous)).mul
        (continuous_apply 2 |>.comp heta1.continuous))
  have hcont_rhs : Continuous rhs :=
    continuous_dotProduct heta1.continuous (continuous_travelingEulerVec h v hn1 hn2 hcont2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hderiv x) ((hcont_lhs.add hcont_rhs).intervalIntegrable a b)
  have hbnd_a : bnd a = 0 := by simp [bnd, ha, dotProduct, cross_apply, Fin.sum_univ_three]
  have hbnd_b : bnd b = 0 := by simp [bnd, hb, dotProduct, cross_apply, Fin.sum_univ_three]
  rw [hbnd_a, hbnd_b, sub_self,
    intervalIntegral.integral_add (hcont_lhs.intervalIntegrable a b)
      (hcont_rhs.intervalIntegrable a b)] at hftc
  linarith

private noncomputable def bumpFn (x₀ δ x : ℝ) : ℝ :=
  if |x - x₀| < δ then (δ ^ 2 - (x - x₀) ^ 2) ^ 2 else 0

private noncomputable def bumpDeriv (x₀ δ x : ℝ) : ℝ :=
  if |x - x₀| < δ then -4 * (x - x₀) * (δ ^ 2 - (x - x₀) ^ 2) else 0

private lemma bumpDeriv_eq_max {x₀ δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    bumpDeriv x₀ δ x = -4 * (x - x₀) * max 0 (δ ^ 2 - (x - x₀) ^ 2) := by
  dsimp only [bumpDeriv]
  split_ifs with hlt
  · rw [max_eq_right (by nlinarith [abs_nonneg (x - x₀), sq_abs (x - x₀)])]
  · rw [max_eq_left (by nlinarith [abs_nonneg (x - x₀), sq_abs (x - x₀)]), mul_zero]

private lemma hasDerivAt_bumpFn {x₀ δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (bumpFn x₀ δ) (bumpDeriv x₀ δ x) x := by
  rcases lt_trichotomy |x - x₀| δ with hlt | heq | hgt
  · have hopen : IsOpen {s : ℝ | |s - x₀| < δ} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    have hev : bumpFn x₀ δ =ᶠ[nhds x] fun s ↦ (δ ^ 2 - (s - x₀) ^ 2) ^ 2 := by
      filter_upwards [hopen.mem_nhds hlt] with s hs; simp [bumpFn, hs]
    have h1 : HasDerivAt (fun s ↦ δ ^ 2 - (s - x₀) ^ 2) (-2 * (x - x₀)) x := by
      simpa using (((hasDerivAt_id x).sub_const x₀).pow 2).const_sub (δ ^ 2)
    simpa [bumpDeriv, hlt] using ((h1.pow 2).congr_deriv (by ring)).congr_of_eventuallyEq hev
  · have h0 : bumpFn x₀ δ x = 0 := by simp [bumpFn, heq]
    have hd0 : bumpDeriv x₀ δ x = 0 := by simp [bumpDeriv, heq]
    rw [hd0, hasDerivAt_iff_tendsto_slope_zero, h0]
    have hbound : ∀ t : ℝ, ‖t⁻¹ • (bumpFn x₀ δ (x + t) - 0)‖ ≤ (4 * δ ^ 2) * |t| := by
      intro t
      simp only [sub_zero, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv]
      dsimp only [bumpFn]
      split_ifs with hlt
      · have hnonneg : 0 ≤ δ ^ 2 - (x + t - x₀) ^ 2 := by
          nlinarith [abs_nonneg (x + t - x₀), sq_abs (x + t - x₀)]
        have habs1 : δ - |x + t - x₀| ≤ |t| := by
          have htri : |x - x₀| ≤ |x + t - x₀| + |t| := by
            have : x - x₀ = (x + t - x₀) + (-t) := by ring
            rw [this]
            simpa [abs_neg] using abs_add_le (x + t - x₀) (-t)
          linarith
        have hstep : δ ^ 2 - (x + t - x₀) ^ 2 ≤ 2 * δ * |t| := by
          calc
            δ ^ 2 - (x + t - x₀) ^ 2 = δ ^ 2 - |x + t - x₀| ^ 2 := by rw [sq_abs]
            _ = (δ - |x + t - x₀|) * (δ + |x + t - x₀|) := by ring
            _ ≤ |t| * (2 * δ) := mul_le_mul habs1 (by linarith) (by positivity) (abs_nonneg t)
            _ = 2 * δ * |t| := by ring
        rw [abs_of_nonneg (sq_nonneg (δ ^ 2 - (x + t - x₀) ^ 2))]
        by_cases ht : t = 0
        · simp [ht]
        · have htpos : 0 < |t| := abs_pos.mpr ht
          calc
            |t|⁻¹ * (δ ^ 2 - (x + t - x₀) ^ 2) ^ 2 ≤ |t|⁻¹ * (2 * δ * |t|) ^ 2 := by gcongr
            _ = (4 * δ ^ 2) * |t| := by field_simp [htpos.ne']; ring
      · simp only [abs_zero, mul_zero]; positivity
    have hlim : Tendsto (fun t : ℝ ↦ (4 * δ ^ 2) * |t|) (nhds 0) (nhds ((4 * δ ^ 2) * |0|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    have hlim' : Tendsto (fun t : ℝ ↦ (4 * δ ^ 2) * |t|) (nhds 0) (nhds 0) := by simpa using hlim
    exact squeeze_zero_norm hbound (hlim'.mono_left nhdsWithin_le_nhds)
  · have hopen : IsOpen {s : ℝ | δ < |s - x₀|} :=
      isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hev : bumpFn x₀ δ =ᶠ[nhds x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hgt] with s hs
      simp [bumpFn, not_lt.mpr hs.le]
    simpa [bumpDeriv, not_lt.mpr hgt.le] using
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private lemma differentiable_bumpFn {x₀ δ : ℝ} (hδ : 0 < δ) :
    Differentiable ℝ (bumpFn x₀ δ) := fun x ↦ (hasDerivAt_bumpFn hδ x).differentiableAt

private lemma continuous_deriv_bumpFn {x₀ δ : ℝ} (hδ : 0 < δ) :
    Continuous (deriv (bumpFn x₀ δ)) := by
  have hfn : deriv (bumpFn x₀ δ) = bumpDeriv x₀ δ := funext fun x ↦ (hasDerivAt_bumpFn hδ x).deriv
  rw [hfn]
  have hfn2 : bumpDeriv x₀ δ = fun x ↦ -4 * (x - x₀) * max 0 (δ ^ 2 - (x - x₀) ^ 2) :=
    funext (bumpDeriv_eq_max hδ)
  rw [hfn2]
  exact (continuous_const.mul (continuous_id.sub continuous_const)).mul
    (continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).pow 2)))

private lemma dotProduct_vec3_pos_of_ne_zero {c : Fin 3 → ℝ} (hc : c ≠ 0) :
    0 < c ⬝ᵥ c := by
  have hnonneg : 0 ≤ c ⬝ᵥ c := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]
  refine lt_of_le_of_ne hnonneg ?_
  intro heq
  apply hc
  ext i
  have hsum : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using heq.symm
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]

private lemma unit_vec3_decomp (n W : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    W = (n ⬝ᵥ W) • n + (n ⨯₃ W) ⨯₃ n := by
  have hn' : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hn
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, dotProduct, cross_apply,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination -W 0 * hn'
  · linear_combination -W 1 * hn'
  · linear_combination -W 2 * hn'

private lemma continuous_eq_zero_on_Icc_of_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : Continuous f) (h0 : ∀ x ∈ Set.Ioo a b, f x = 0) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    f x = 0 := by
  have hdiv : Tendsto (fun k : ℕ ↦ (b - a) / (k + 2 : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hstep : ∀ k : ℕ, 0 < (b - a) / (k + 2 : ℝ) ∧ (b - a) / (k + 2 : ℝ) < b - a := by
    intro k
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  rcases eq_or_lt_of_le hx.1 with hxa_eq | hxa
  · rw [← hxa_eq]
    refine tendsto_nhds_unique
      (hf.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.add hdiv))
      (tendsto_const_nhds.congr fun k ↦ ?_)
    symm
    exact h0 _ ⟨by linarith [(hstep k).1], by linarith [(hstep k).2]⟩
  · rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
    · rw [hxb_eq]
      refine tendsto_nhds_unique
        (hf.continuousAt.tendsto.comp (by simpa using tendsto_const_nhds.sub hdiv))
        (tendsto_const_nhds.congr fun k ↦ ?_)
      symm
      exact h0 _ ⟨by linarith [(hstep k).2], by linarith [(hstep k).1]⟩
    · exact h0 x ⟨hxa, hxb⟩

/-- Euler--Lagrange equivalence on $(a, b)$: a $C^2$ unit-vector profile $\mathbf{n}$ makes the
first variation of $F$ vanish for every $C^1$ tangent variation $\boldsymbol{\eta}$ vanishing
at $a$ and $b$ if and only if $\mathbf{n}$ satisfies the traveling-wave ODE
(`SatisfiesTravelingWaveODE h 0 v`) on $(a, b)$. -/
theorem eulerLagrange_travelingFunctional_iff (h v a b : ℝ) (hab : a < b)
    (n : ℝ → Fin 3 → ℝ)
    (hn1 : Differentiable ℝ n) (hn2 : Differentiable ℝ (deriv n))
    (hcont2 : Continuous (iteratedDeriv 2 n))
    (hunit : ∀ x : ℝ, IsUnitNeelVector (n x)) :
    (∀ eta : ℝ → Fin 3 → ℝ,
      Differentiable ℝ eta → Continuous (deriv eta) →
      (∀ x : ℝ, n x ⬝ᵥ eta x = 0) → eta a = 0 → eta b = 0 →
      ∫ x in a..b,
        ((1 - v ^ 2) * (deriv n x ⬝ᵥ deriv eta x) +
          (h * v) * (e₃ ⬝ᵥ (eta x ⨯₃ deriv n x + n x ⨯₃ deriv eta x)) -
          (1 - h ^ 2) * n x 2 * eta x 2) = 0) ↔
    ∀ x ∈ Set.Ioo a b,
      let n' := deriv n x
      let n'' := iteratedDeriv 2 n x
      n x ⨯₃
        ((1 - v ^ 2) • n'' + (2 * h * v) • (e₃ ⨯₃ n') + ((1 - h ^ 2) * n x 2) • e₃) = 0 := by
  let W : ℝ → Fin 3 → ℝ := fun x ↦
    (1 - v ^ 2) • iteratedDeriv 2 n x +
      (2 * h * v) • (e₃ ⨯₃ deriv n x) +
      ((1 - h ^ 2) * n x 2) • e₃
  have hcontW : Continuous W := continuous_travelingEulerVec h v hn1 hn2 hcont2
  constructor
  · intro hstat x₀ hx₀
    dsimp only
    let c : Fin 3 → ℝ := W x₀ - (n x₀ ⬝ᵥ W x₀) • n x₀
    have hc_eq : c = 0 := by
      by_contra hc_ne
      have hcc_pos : 0 < c ⬝ᵥ c := dotProduct_vec3_pos_of_ne_zero hc_ne
      have hn0' : n x₀ 0 * n x₀ 0 + n x₀ 1 * n x₀ 1 + n x₀ 2 * n x₀ 2 = 1 := by
        simpa [dotProduct, Fin.sum_univ_three] using (isUnitNeelVector_def (n x₀)).mp (hunit x₀)
      have hnc0 : n x₀ ⬝ᵥ c = 0 := by
        simp only [c, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -(n x₀ 0 * W x₀ 0 + n x₀ 1 * W x₀ 1 + n x₀ 2 * W x₀ 2) * hn0'
      let g : ℝ → ℝ := fun x ↦ (c - (n x ⬝ᵥ c) • n x) ⬝ᵥ W x
      have hcont_g : Continuous g :=
        continuous_dotProduct
          (continuous_const.sub ((continuous_dotProduct hn1.continuous continuous_const).smul
            hn1.continuous)) hcontW
      have hg0 : g x₀ = c ⬝ᵥ c := by
        rw [show g x₀ = c ⬝ᵥ W x₀ by simp only [g, hnc0, zero_smul, sub_zero]]
        simp only [c, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -(n x₀ 0 * W x₀ 0 + n x₀ 1 * W x₀ 1 + n x₀ 2 * W x₀ 2) ^ 2 * hn0'
      have hg0_pos : 0 < g x₀ := hg0 ▸ hcc_pos
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
        Metric.continuousAt_iff.mp hcont_g.continuousAt (g x₀ / 2) (half_pos hg0_pos)
      let δ : ℝ := min (min (x₀ - a) (b - x₀)) δ₁
      have hδ_pos : 0 < δ := lt_min (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)) hδ₁_pos
      let proj : ℝ → Fin 3 → ℝ := fun x ↦ c - (n x ⬝ᵥ c) • n x
      have hproj_diff : Differentiable ℝ proj := by
        rw [differentiable_pi]; intro i
        have hdot : Differentiable ℝ (fun x ↦ n x ⬝ᵥ c) := by
          simp only [dotProduct, Fin.sum_univ_three]
          exact (((differentiable_pi.mp hn1 0).mul_const (c 0)).add
            ((differentiable_pi.mp hn1 1).mul_const (c 1))).add
            ((differentiable_pi.mp hn1 2).mul_const (c 2))
        exact (differentiable_const (c i)).sub (hdot.mul (differentiable_pi.mp hn1 i))
      have hproj_c1 : Continuous (deriv proj) := by
        have hfn : deriv proj = fun x ↦
            -((deriv n x ⬝ᵥ c) • n x + (n x ⬝ᵥ c) • deriv n x) := by
          funext x
          have hdot : HasDerivAt (fun s ↦ n s ⬝ᵥ c) (deriv n x ⬝ᵥ c) x := by
            simpa [dotProduct, Fin.sum_univ_three] using
              hasDerivAt_dotProduct (hn1 x).hasDerivAt (hasDerivAt_const x c)
          have hsmul := (hdot.smul (hn1 x).hasDerivAt).congr_deriv (add_comm _ _)
          exact ((hasDerivAt_const x c).sub hsmul).deriv.trans (by simp)
        rw [hfn]
        exact (((continuous_dotProduct hn2.continuous continuous_const).smul hn1.continuous).add
          ((continuous_dotProduct hn1.continuous continuous_const).smul hn2.continuous)).neg
      let eta : ℝ → Fin 3 → ℝ := fun x ↦ bumpFn x₀ δ x • proj x
      have heta_diff : Differentiable ℝ eta := by
        rw [differentiable_pi]; intro i
        exact (differentiable_bumpFn hδ_pos).mul (differentiable_pi.mp hproj_diff i)
      have heta_c1 : Continuous (deriv eta) := by
        have hfn : deriv eta = fun x ↦
            deriv (bumpFn x₀ δ) x • proj x + bumpFn x₀ δ x • deriv proj x := by
          funext x
          exact (((differentiable_bumpFn hδ_pos x).hasDerivAt).smul
            (hproj_diff x).hasDerivAt).deriv.trans (add_comm _ _)
        rw [hfn]
        exact ((continuous_deriv_bumpFn hδ_pos).smul hproj_diff.continuous).add
          ((differentiable_bumpFn hδ_pos).continuous.smul hproj_c1)
      have heta_tang : ∀ x : ℝ, n x ⬝ᵥ eta x = 0 := by
        intro x
        have hnx' : n x 0 * n x 0 + n x 1 * n x 1 + n x 2 * n x 2 = 1 := by
          simpa [dotProduct, Fin.sum_univ_three] using (isUnitNeelVector_def (n x)).mp (hunit x)
        simp only [eta, proj, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        linear_combination -bumpFn x₀ δ x * (n x 0 * c 0 + n x 1 * c 1 + n x 2 * c 2) * hnx'
      have heta_a : eta a = 0 := by
        have hnot : ¬(|a - x₀| < δ) := by
          rw [abs_of_neg (sub_neg.mpr hx₀.1), neg_sub]
          linarith [le_trans (min_le_left (min (x₀ - a) (b - x₀)) δ₁) (min_le_left _ _)]
        simp [eta, bumpFn, hnot]
      have heta_b : eta b = 0 := by
        have hnot : ¬(|b - x₀| < δ) := by
          rw [abs_of_pos (sub_pos.mpr hx₀.2)]
          linarith [le_trans (min_le_left (min (x₀ - a) (b - x₀)) δ₁) (min_le_right _ _)]
        simp [eta, bumpFn, hnot]
      have hvar0 := hstat eta heta_diff heta_c1 heta_tang heta_a heta_b
      rw [travelingFunctional_firstVariation_eq h v a b n eta hn1 hn2 hcont2 heta_diff heta_c1
        heta_a heta_b, neg_eq_zero] at hvar0
      have hint_eq : ∀ x : ℝ, eta x ⬝ᵥ W x = bumpFn x₀ δ x * g x := fun x ↦ by
        simp [eta, proj, g, dotProduct, Fin.sum_univ_three]; ring
      have hpos_int : 0 < ∫ x in a..b, eta x ⬝ᵥ W x := by
        refine intervalIntegral.integral_pos hab
          (continuous_dotProduct heta_diff.continuous hcontW).continuousOn ?_ ?_
        · intro x _; rw [hint_eq]
          by_cases hlt : |x - x₀| < δ
          · have hdist : dist x x₀ < δ₁ := by
              rw [Real.dist_eq]
              exact lt_of_lt_of_le hlt (min_le_right _ _)
            have hdiff := hδ₁ hdist
            rw [Real.dist_eq, abs_lt] at hdiff
            exact mul_nonneg (by simp [bumpFn, hlt, sq_nonneg]) (by linarith)
          · simp [bumpFn, hlt]
        · refine ⟨x₀, ⟨hx₀.1.le, hx₀.2.le⟩, ?_⟩
          rw [hint_eq]; exact mul_pos (by simp [bumpFn, hδ_pos]) hg0_pos
      linarith
    have hw_par : W x₀ = (n x₀ ⬝ᵥ W x₀) • n x₀ := sub_eq_zero.mp hc_eq
    change n x₀ ⨯₃ W x₀ = 0
    rw [hw_par]; ext i; fin_cases i <;> simp
  · intro hode eta heta1 hcont_eta' htang ha hb
    rw [travelingFunctional_firstVariation_eq h v a b n eta hn1 hn2 hcont2 heta1 hcont_eta' ha hb,
      neg_eq_zero]
    have hzero_oo : ∀ x ∈ Set.Ioo a b, eta x ⬝ᵥ W x = 0 := by
      intro x hx
      have hw_par : W x = (n x ⬝ᵥ W x) • n x := by
        conv_lhs =>
          rw [unit_vec3_decomp (n x) (W x) ((isUnitNeelVector_def (n x)).mp (hunit x)), hode x hx]
        ext i; fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.zero_apply,
            zero_mul, sub_self, add_zero]
      rw [hw_par]
      simp only [dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
      have hnt' : n x 0 * eta x 0 + n x 1 * eta x 1 + n x 2 * eta x 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using htang x
      linear_combination (n x 0 * W x 0 + n x 1 * W x 1 + n x 2 * W x 2) * hnt'
    have hcongr : ∫ x in a..b, eta x ⬝ᵥ W x = ∫ _ in a..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hab.le] at hx
      exact continuous_eq_zero_on_Icc_of_Ioo hab
        (continuous_dotProduct heta1.continuous hcontW) hzero_oo hx
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_zero]

/-- Global Euler--Lagrange equivalence: stationarity of $F$ on every compact interval $[a, b]$
($a < b$) under $C^1$ tangent variations vanishing at the endpoints is equivalent to the
traveling-wave ODE at $\lambda = 0$ on all of $\mathbb{R}$. -/
theorem eulerLagrange_travelingFunctional_global_iff (h v : ℝ)
    (n : ℝ → Fin 3 → ℝ)
    (hn1 : Differentiable ℝ n) (hn2 : Differentiable ℝ (deriv n))
    (hcont2 : Continuous (iteratedDeriv 2 n))
    (hunit : ∀ x : ℝ, IsUnitNeelVector (n x)) :
    (∀ a b : ℝ, a < b →
      ∀ eta : ℝ → Fin 3 → ℝ,
        Differentiable ℝ eta → Continuous (deriv eta) →
        (∀ x : ℝ, n x ⬝ᵥ eta x = 0) → eta a = 0 → eta b = 0 →
        ∫ x in a..b,
          ((1 - v ^ 2) * (deriv n x ⬝ᵥ deriv eta x) +
            (h * v) * (e₃ ⬝ᵥ (eta x ⨯₃ deriv n x + n x ⨯₃ deriv eta x)) -
            (1 - h ^ 2) * n x 2 * eta x 2) = 0) ↔
    ∀ xi : ℝ,
      let n' := deriv n xi
      let n'' := iteratedDeriv 2 n xi
      n xi ⨯₃
        ((1 - v ^ 2) • n'' + (2 * h * v) • (e₃ ⨯₃ n') + ((1 - h ^ 2) * n xi 2) • e₃) = 0 := by
  constructor
  · intro hall xi
    exact (eulerLagrange_travelingFunctional_iff h v (xi - 1) (xi + 1) (by linarith)
      n hn1 hn2 hcont2 hunit).mp (hall (xi - 1) (xi + 1) (by linarith)) xi
      ⟨by linarith, by linarith⟩
  · intro hode a b hab
    exact (eulerLagrange_travelingFunctional_iff h v a b hab n hn1 hn2 hcont2 hunit).mpr
      fun x _ ↦ hode x

/-! ### In-plane configuration, energy minimization, and propagating spiral -/

/-- In-plane N\'eel vector $\mathbf{n}(\Phi) = (\cos\Phi, \sin\Phi, 0)$ from
Eq. (`eq:inplane_periodic`). -/
noncomputable def inPlaneNeel (phi : ℝ) : Fin 3 → ℝ :=
  ![Real.cos phi, Real.sin phi, 0]

lemma inPlaneNeel_def (phi : ℝ) :
    inPlaneNeel phi = ![Real.cos phi, Real.sin phi, 0] := by unfold inPlaneNeel; rfl

@[simp] lemma inPlaneNeel_apply_zero (phi : ℝ) :
    inPlaneNeel phi 0 = Real.cos phi := by unfold inPlaneNeel; rfl

@[simp] lemma inPlaneNeel_apply_one (phi : ℝ) :
    inPlaneNeel phi 1 = Real.sin phi := by unfold inPlaneNeel; rfl

@[simp] lemma inPlaneNeel_apply_two (phi : ℝ) :
    inPlaneNeel phi 2 = 0 := by unfold inPlaneNeel; rfl

/-- The in-plane configuration coincides with the equatorial slice $\Theta = \pi / 2$ of
`sphericalNeel`. -/
theorem inPlaneNeel_eq_sphericalNeel (phi : ℝ) :
    inPlaneNeel phi = sphericalNeel (Real.pi / 2) phi := by
  rw [inPlaneNeel_def, sphericalNeel_def]
  ext i
  fin_cases i <;> simp

/-- Every in-plane N\'eel vector lies on the unit sphere $S^2$. -/
theorem isUnitNeelVector_inPlaneNeel (phi : ℝ) :
    IsUnitNeelVector (inPlaneNeel phi) := by
  rw [inPlaneNeel_eq_sphericalNeel]
  exact isUnitNeelVector_sphericalNeel (Real.pi / 2) phi

private lemma deriv_inPlaneNeel (Phi : ℝ → ℝ) (hPh : Differentiable ℝ Phi) (x : ℝ) :
    deriv (fun s ↦ inPlaneNeel (Phi s)) x =
      ![-Real.sin (Phi x) * deriv Phi x, Real.cos (Phi x) * deriv Phi x, 0] := by
  have hPhAt := (hPh x).hasDerivAt
  have h0 : HasDerivAt (fun s ↦ inPlaneNeel (Phi s) 0) (-Real.sin (Phi x) * deriv Phi x) x :=
    (((Real.hasDerivAt_cos (Phi x)).comp x hPhAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [inPlaneNeel_apply_zero])).congr_deriv
      (by simp)
  have h1 : HasDerivAt (fun s ↦ inPlaneNeel (Phi s) 1) (Real.cos (Phi x) * deriv Phi x) x :=
    (((Real.hasDerivAt_sin (Phi x)).comp x hPhAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [inPlaneNeel_apply_one])).congr_deriv
      (by simp)
  have h2 : HasDerivAt (fun s ↦ inPlaneNeel (Phi s) 2) 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [inPlaneNeel_apply_two])
  exact (hasDerivAt_pi3 h0 h1 h2).deriv

/-- Substituting the in-plane configuration $\mathbf{n} = (\cos\Phi, \sin\Phi, 0)$ into the
traveling energy density reduces it to
$\frac{1-v^2}{2}\Phi'^2 + hv\Phi' + \frac{1-h^2}{2}$ (line 341). -/
theorem travelingEnergyDensity_inPlaneNeel (h v : ℝ) (Phi : ℝ → ℝ)
    (hPh : Differentiable ℝ Phi) (x : ℝ) :
    travelingEnergyDensity h v (inPlaneNeel (Phi x)) (deriv (fun s ↦ inPlaneNeel (Phi s)) x) =
      ((1 - v ^ 2) / 2) * deriv Phi x ^ 2 + h * v * deriv Phi x + (1 - h ^ 2) / 2 := by
  rw [travelingEnergyDensity_def, deriv_inPlaneNeel Phi hPh x]
  have hsc : Real.sin (Phi x) ^ 2 + Real.cos (Phi x) ^ 2 = 1 := Real.sin_sq_add_cos_sq (Phi x)
  simp only [inPlaneNeel_apply_zero, inPlaneNeel_apply_one, inPlaneNeel_apply_two,
    e₃_apply_zero, e₃_apply_one, e₃_apply_two, dotProduct, cross_apply, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination (((1 - v ^ 2) / 2) * deriv Phi x ^ 2 + h * v * deriv Phi x) * hsc

/-- Minimum traveling energy density $f = \frac{1 - h^2 - v^2}{2(1 - v^2)}$ of the propagating
spiral state (line 349). -/
noncomputable def spiralMinEnergyDensity (h v : ℝ) : ℝ :=
  (1 - h ^ 2 - v ^ 2) / (2 * (1 - v ^ 2))

lemma spiralMinEnergyDensity_def (h v : ℝ) :
    spiralMinEnergyDensity h v = (1 - h ^ 2 - v ^ 2) / (2 * (1 - v ^ 2)) := by
  unfold spiralMinEnergyDensity; rfl

/-- Exact square completion of the reduced in-plane energy density around the optimal wavenumber
$k = -\frac{hv}{1 - v^2}$ (`wallWavenumber h v`). -/
theorem inPlaneEnergyDensity_square_completion (h v dphi : ℝ) (hv : 1 - v ^ 2 ≠ 0) :
    ((1 - v ^ 2) / 2) * dphi ^ 2 + h * v * dphi + (1 - h ^ 2) / 2 =
      ((1 - v ^ 2) / 2) * (dphi - wallWavenumber h v) ^ 2 + spiralMinEnergyDensity h v := by
  rw [wallWavenumber_def, spiralMinEnergyDensity_def]; field_simp [hv]; ring

/-- For $|v| < 1$, `spiralMinEnergyDensity h v` bounds the reduced in-plane energy density from
below for all $\Phi' \in \mathbb{R}$, with equality if and only if
$\Phi' = -\frac{hv}{1 - v^2}$ (`eq:spiral_Phi_prime`). -/
theorem spiralMinEnergyDensity_le_inPlane (h v dphi : ℝ) (hv : v ^ 2 < 1) :
    spiralMinEnergyDensity h v ≤
      ((1 - v ^ 2) / 2) * dphi ^ 2 + h * v * dphi + (1 - h ^ 2) / 2 := by
  rw [inPlaneEnergyDensity_square_completion h v dphi (by linarith)]
  have hpos : 0 < (1 - v ^ 2) / 2 := by linarith
  linarith [show 0 ≤ ((1 - v ^ 2) / 2) * (dphi - wallWavenumber h v) ^ 2 by positivity]

/-- Characterization of the minimizer: for $|v| < 1$, the reduced in-plane energy density
attains `spiralMinEnergyDensity h v` if and only if $\Phi' = -hv/(1 - v^2)$
(`eq:spiral_Phi_prime`). -/
theorem spiralMinEnergyDensity_eq_inPlane_iff (h v dphi : ℝ) (hv : v ^ 2 < 1) :
    ((1 - v ^ 2) / 2) * dphi ^ 2 + h * v * dphi + (1 - h ^ 2) / 2 =
      spiralMinEnergyDensity h v ↔ dphi = wallWavenumber h v := by
  have hpos : 0 < (1 - v ^ 2) / 2 := by linarith
  rw [inPlaneEnergyDensity_square_completion h v dphi (by linarith)]
  constructor
  · intro heq
    have hmul : ((1 - v ^ 2) / 2) * (dphi - wallWavenumber h v) ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul).resolve_left hpos.ne'))
  · intro heq; rw [heq, sub_self]; ring

/-- Propagating spiral N\'eel field
$\mathbf{n}(x, t) = (\cos(k(x - vt - x_1)), \sin(k(x - vt - x_1)), 0)$ with
$k = -\frac{hv}{1 - v^2}$. -/
noncomputable def propagatingSpiralNeel (h v x₁ : ℝ) (xt : ℝ × ℝ) : Fin 3 → ℝ :=
  travelingWave v (fun xi ↦ inPlaneNeel (wallWavenumber h v * (xi - x₁))) xt

lemma propagatingSpiralNeel_def (h v x₁ : ℝ) (xt : ℝ × ℝ) :
    propagatingSpiralNeel h v x₁ xt =
      travelingWave v (fun xi ↦ inPlaneNeel (wallWavenumber h v * (xi - x₁))) xt := by
  unfold propagatingSpiralNeel; rfl

@[simp] lemma propagatingSpiralNeel_apply (h v x₁ x t : ℝ) :
    propagatingSpiralNeel h v x₁ (x, t) =
      inPlaneNeel (wallWavenumber h v * (x - v * t - x₁)) := by
  unfold propagatingSpiralNeel; exact travelingWave_apply v _ x t

/-- For any $h, v, x_1 \in \mathbb{R}$ with $v^2 \neq 1$, `propagatingSpiralNeel h v x₁` lies on
the unit sphere everywhere, solves both the easy-axis and general $(1+1)$D nonlinear
$\sigma$-model PDEs at $\lambda = 0$, satisfies $(1 - v^2)\Phi' + hv = 0$, and achieves energy
density `spiralMinEnergyDensity h v`. -/
theorem propagatingSpiral_satisfiesSigmaModel (h v x₁ : ℝ) (hv : v ^ 2 ≠ 1) :
    (∀ x t : ℝ, IsUnitNeelVector (propagatingSpiralNeel h v x₁ (x, t))) ∧
    SatisfiesSigmaModelEasyAxis h 0 (propagatingSpiralNeel h v x₁) ∧
    SatisfiesSigmaModel1D (h • e₃) 0 (propagatingSpiralNeel h v x₁) ∧
    (∀ xi : ℝ, (1 - v ^ 2) * deriv (fun s ↦ wallWavenumber h v * (s - x₁)) xi + h * v = 0) ∧
    (∀ x : ℝ,
      travelingEnergyDensity h v (propagatingSpiralNeel h v x₁ (x, 0))
          (deriv (fun s ↦ propagatingSpiralNeel h v x₁ (s, 0)) x) =
        spiralMinEnergyDensity h v) := by
  have hv1 : 1 - v ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  let Theta : ℝ → ℝ := fun _ ↦ Real.pi / 2
  have hTh1 : Differentiable ℝ Theta := differentiable_const _
  have hTh2 : Differentiable ℝ (deriv Theta) := by
    rw [show deriv Theta = fun _ ↦ 0 from funext fun xi ↦ deriv_const xi (Real.pi / 2)]
    exact differentiable_const _
  have hPh1 := differentiable_travelingWallPhi h v x₁
  have hPh2 := differentiable_deriv_travelingWallPhi h v x₁
  have hsph : SatisfiesSphericalTravelingSystem h 0 v Theta (travelingWallPhi h v x₁) := by
    rw [satisfiesSphericalTravelingSystem_def]; intro xi
    have hTh'' : iteratedDeriv 2 Theta xi = 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv Theta = fun _ ↦ 0 from funext fun s ↦ deriv_const s (Real.pi / 2)]
      exact deriv_const xi 0
    simp [Theta, hTh'', deriv_const, iteratedDeriv2_travelingWallPhi, Real.cos_pi_div_two]
  have hode : SatisfiesTravelingWaveODE h 0 v
      (fun xi ↦ inPlaneNeel (travelingWallPhi h v x₁ xi)) := by
    rw [show (fun xi ↦ inPlaneNeel (travelingWallPhi h v x₁ xi)) =
        fun xi ↦ sphericalNeel (Theta xi) (travelingWallPhi h v x₁ xi) from
      funext fun xi ↦ inPlaneNeel_eq_sphericalNeel _]
    exact (satisfiesTravelingWaveODE_sphericalNeel_iff h 0 v Theta _ hTh1 hTh2 hPh1 hPh2).mpr hsph
  have hdiff1 : Differentiable ℝ (fun xi ↦ inPlaneNeel (travelingWallPhi h v x₁ xi)) := by
    rw [differentiable_pi]; intro i; fin_cases i
    · exact Real.differentiable_cos.comp hPh1
    · exact Real.differentiable_sin.comp hPh1
    · exact differentiable_const 0
  have hdiff2 : Differentiable ℝ (deriv (fun xi ↦ inPlaneNeel (travelingWallPhi h v x₁ xi))) := by
    rw [show deriv (fun xi ↦ inPlaneNeel (travelingWallPhi h v x₁ xi)) = fun xi ↦
        ![-Real.sin (travelingWallPhi h v x₁ xi) * deriv (travelingWallPhi h v x₁) xi,
          Real.cos (travelingWallPhi h v x₁ xi) * deriv (travelingWallPhi h v x₁) xi, 0] from
      funext (deriv_inPlaneNeel _ hPh1), differentiable_pi]
    intro i; fin_cases i
    · exact (Real.differentiable_sin.comp hPh1).neg.mul hPh2
    · exact (Real.differentiable_cos.comp hPh1).mul hPh2
    · exact differentiable_const 0
  have hpde : SatisfiesSigmaModelEasyAxis h 0 (propagatingSpiralNeel h v x₁) := by
    have hspiral : propagatingSpiralNeel h v x₁ =
        travelingWave v (fun xi ↦ inPlaneNeel (travelingWallPhi h v x₁ xi)) := by
      unfold propagatingSpiralNeel; simp_rw [← travelingWallPhi_def]
    rw [hspiral]
    exact (satisfiesSigmaModelEasyAxis_travelingWave_iff h 0 v _ hdiff1 hdiff2).mpr hode
  have hlin :
      ∀ xi : ℝ, (1 - v ^ 2) * deriv (fun s ↦ wallWavenumber h v * (s - x₁)) xi + h * v = 0 :=
    fun xi ↦ by
      have hfn : (fun s : ℝ ↦ wallWavenumber h v * (s - x₁)) = travelingWallPhi h v x₁ :=
        funext fun s ↦ (travelingWallPhi_def h v x₁ s).symm
      rw [hfn]
      exact one_sub_sq_mul_deriv_travelingWallPhi_add h v x₁ xi hv1
  have hdens : ∀ x : ℝ,
      travelingEnergyDensity h v (propagatingSpiralNeel h v x₁ (x, 0))
          (deriv (fun s ↦ propagatingSpiralNeel h v x₁ (s, 0)) x) =
        spiralMinEnergyDensity h v := fun x ↦ by
    have hslice : (fun s : ℝ ↦ propagatingSpiralNeel h v x₁ (s, 0)) =
        fun s ↦ inPlaneNeel (travelingWallPhi h v x₁ s) := by
      funext s; simp [propagatingSpiralNeel_apply, travelingWallPhi_def]
    rw [hslice, travelingSpiralSlicePt x, travelingEnergyDensity_inPlaneNeel h v _ hPh1 x,
      deriv_travelingWallPhi, inPlaneEnergyDensity_square_completion h v (wallWavenumber h v) hv1]
    ring
  exact ⟨fun x t ↦ by rw [propagatingSpiralNeel_apply]; exact isUnitNeelVector_inPlaneNeel _,
    hpde, (satisfiesSigmaModel1D_smul_e3_iff h 0 _).mpr hpde, hlin, hdens⟩
where
  travelingSpiralSlicePt (x : ℝ) :
      propagatingSpiralNeel h v x₁ (x, 0) = inPlaneNeel (travelingWallPhi h v x₁ x) := by
    simp [propagatingSpiralNeel_apply, travelingWallPhi_def]

/-! ### Energy comparison against the polarized ground states -/

/-- The uniform polarized state $\mathbf{n} = +\hat{\mathbf{e}}_3$ has zero traveling energy
density. -/
theorem travelingEnergyDensity_e3 (h v : ℝ) :
    travelingEnergyDensity h v e₃ 0 = 0 := by
  simp [travelingEnergyDensity_def, dotProduct, cross_apply, Fin.sum_univ_three]

/-- The uniform polarized state $\mathbf{n} = -\hat{\mathbf{e}}_3$ has zero traveling energy
density. -/
theorem travelingEnergyDensity_neg_e3 (h v : ℝ) :
    travelingEnergyDensity h v (-e₃) 0 = 0 := by
  simp [travelingEnergyDensity_def, dotProduct, cross_apply, Fin.sum_univ_three]

/-- The traveling functional $F$ vanishes identically on $\mathbf{n} \equiv \hat{\mathbf{e}}_3$. -/
theorem travelingFunctionalOn_e3 (h v a b : ℝ) :
    travelingFunctionalOn h v a b (fun _ ↦ e₃) = 0 := by
  have hfn :
      (fun x : ℝ ↦ travelingEnergyDensity h v e₃ (deriv (fun _ : ℝ ↦ e₃) x)) = fun _ ↦ 0 := by
    funext x; rw [deriv_const, travelingEnergyDensity_e3]
  rw [travelingFunctionalOn_def, hfn, intervalIntegral.integral_const, smul_eq_mul, mul_zero]

/-- The traveling functional $F$ vanishes identically on $\mathbf{n} \equiv -\hat{\mathbf{e}}_3$. -/
theorem travelingFunctionalOn_neg_e3 (h v a b : ℝ) :
    travelingFunctionalOn h v a b (fun _ ↦ -e₃) = 0 := by
  have hfn : (fun x : ℝ ↦ travelingEnergyDensity h v (-e₃) (deriv (fun _ : ℝ ↦ -e₃) x)) =
      fun _ ↦ 0 := by
    funext x; rw [deriv_const, travelingEnergyDensity_neg_e3]
  rw [travelingFunctionalOn_def, hfn, intervalIntegral.integral_const, smul_eq_mul, mul_zero]

/-- For $|h| \le 1$ and $|v| < 1$, the spiral minimum energy density $f$ is strictly negative if
and only if $|v| > v_c = \sqrt{1 - h^2}$ (line 351). -/
theorem spiralMinEnergyDensity_neg_iff (h v : ℝ) (hh : h ^ 2 ≤ 1) (hv : v ^ 2 < 1) :
    spiralMinEnergyDensity h v < 0 ↔ criticalVelocity h < |v| := by
  have hden : 0 < 2 * (1 - v ^ 2) := by linarith
  rw [spiralMinEnergyDensity_def, div_neg_iff, criticalVelocity_def]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hpos, _⟩)
    · linarith
    · have hvne : v ≠ 0 := by intro h0; subst h0; linarith
      rw [Real.sqrt_lt' (abs_pos.mpr hvne), sq_abs]; linarith
  · intro hlt
    have hvabs : 0 < |v| := lt_of_le_of_lt (Real.sqrt_nonneg _) hlt
    rw [Real.sqrt_lt' hvabs, sq_abs] at hlt
    exact Or.inr ⟨by linarith, hden⟩

/-- For $|h| \le 1$, $|v| > v_c$, and $|v| < 1$, the propagating spiral profile achieves strictly
lower traveling functional value ($F < 0$) than the polarized ground states $\pm\hat{\mathbf{e}}_3$
on every nonempty interval $[a, b]$ ($a < b$). -/
theorem propagatingSpiral_functional_lt_polarized (h v a b x₁ : ℝ)
    (hh : h ^ 2 ≤ 1) (hvc : criticalVelocity h < |v|) (hv : v ^ 2 < 1) (hab : a < b) :
    travelingFunctionalOn h v a b
      (fun xi ↦ inPlaneNeel (wallWavenumber h v * (xi - x₁))) < 0 := by
  have hdens : ∀ xi : ℝ,
      travelingEnergyDensity h v (inPlaneNeel (travelingWallPhi h v x₁ xi))
          (deriv (fun s ↦ inPlaneNeel (travelingWallPhi h v x₁ s)) xi) =
        spiralMinEnergyDensity h v := fun xi ↦ by
    rw [travelingEnergyDensity_inPlaneNeel h v _ (differentiable_travelingWallPhi h v x₁) xi,
      deriv_travelingWallPhi, inPlaneEnergyDensity_square_completion h v (wallWavenumber h v)
        (by linarith)]
    ring
  rw [travelingFunctionalOn_def]
  simp_rw [← travelingWallPhi_def]
  rw [intervalIntegral.integral_congr fun xi _ ↦ hdens xi,
    intervalIntegral.integral_const, smul_eq_mul]
  have hf_neg : spiralMinEnergyDensity h v < 0 :=
    (spiralMinEnergyDensity_neg_iff h v hh hv).mpr hvc
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hab) hf_neg

/-! ### Spiral period, ultra-relativistic limit, and critical-velocity erratum -/

/-- Spatial period $L = \frac{2\pi(1 - v^2)}{|hv|}$ of the propagating spiral (line 355). -/
noncomputable def spiralPeriod (h v : ℝ) : ℝ :=
  2 * Real.pi * (1 - v ^ 2) / |h * v|

lemma spiralPeriod_def (h v : ℝ) :
    spiralPeriod h v = 2 * Real.pi * (1 - v ^ 2) / |h * v| := by unfold spiralPeriod; rfl

/-- Shifting $\xi$ by `spiralPeriod h v` shifts the spiral phase by $\pm 2\pi$ and therefore
leaves the in-plane N\'eel vector unchanged. -/
theorem inPlaneNeel_spiral_periodic (h v x₁ xi : ℝ)
    (hh : h ≠ 0) (hv0 : v ≠ 0) (hv1 : v ^ 2 ≠ 1) :
    inPlaneNeel (wallWavenumber h v * ((xi + spiralPeriod h v) - x₁)) =
      inPlaneNeel (wallWavenumber h v * (xi - x₁)) := by
  have hhv : h * v ≠ 0 := mul_ne_zero hh hv0
  have h1v : 1 - v ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
  rw [show wallWavenumber h v * ((xi + spiralPeriod h v) - x₁) =
      wallWavenumber h v * (xi - x₁) + wallWavenumber h v * spiralPeriod h v by ring]
  rcases lt_or_gt_of_ne hhv with hneg | hpos
  · have hshift : wallWavenumber h v * spiralPeriod h v = 2 * Real.pi := by
      rw [wallWavenumber_def, spiralPeriod_def, abs_of_neg hneg]; field_simp [hhv, h1v]
    rw [hshift]; ext i; fin_cases i <;> simp [inPlaneNeel, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · have hshift : wallWavenumber h v * spiralPeriod h v = -(2 * Real.pi) := by
      rw [wallWavenumber_def, spiralPeriod_def, abs_of_pos hpos]; field_simp [hhv, h1v]
    rw [hshift, ← sub_eq_add_neg]; ext i
    fin_cases i <;> simp [inPlaneNeel, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

/-- As $v \to 1^-$, the spatial period of the propagating spiral vanishes (line 356). -/
theorem tendsto_spiralPeriod_one (h : ℝ) (hh : h ≠ 0) :
    Tendsto (spiralPeriod h) (𝓝[<] 1) (𝓝 0) := by
  have hnum : Tendsto (fun v : ℝ ↦ 2 * Real.pi * (1 - v ^ 2)) (𝓝 1) (𝓝 0) := by
    have h1 : Tendsto (fun v : ℝ ↦ 2 * Real.pi * (1 - v ^ 2)) (𝓝 1)
        (𝓝 (2 * Real.pi * (1 - (1 : ℝ) ^ 2))) :=
      (continuous_const.mul (continuous_const.sub (continuous_pow 2))).tendsto 1
    simpa using h1
  have hden : Tendsto (fun v : ℝ ↦ |h * v|) (𝓝 1) (𝓝 |h * 1|) :=
    (continuous_abs.comp (continuous_const.mul continuous_id)).tendsto 1
  have hlim : Tendsto (spiralPeriod h) (𝓝 1) (𝓝 (0 / |h * 1|)) :=
    (hnum.div hden (by simpa using hh)).congr fun v ↦ (spiralPeriod_def h v).symm
  rw [zero_div] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

/-- Exact evaluation of the spiral period at the critical velocity $v = v_c = \sqrt{1 - h^2}$
for $0 < h < 1$: $\frac{2\pi(1 - v_c^2)}{h v_c} = \frac{2\pi h}{\sqrt{1 - h^2}}$. -/
theorem spiralPeriod_at_criticalVelocity (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    spiralPeriod h (criticalVelocity h) = 2 * Real.pi * h / Real.sqrt (1 - h ^ 2) := by
  have hhsq : h ^ 2 < 1 := by nlinarith
  have hvc_sq : criticalVelocity h ^ 2 = 1 - h ^ 2 := sq_criticalVelocity hhsq.le
  have habs : |h * criticalVelocity h| = h * criticalVelocity h :=
    abs_of_pos (mul_pos hh0 (criticalVelocity_pos hhsq))
  rw [spiralPeriod_def, habs, hvc_sq, criticalVelocity_def]
  have hsqrt_ne : Real.sqrt (1 - h ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [hh0.ne', hsqrt_ne]; ring

/-- Counterexample for $h = 3/5$ (`arXiv:2503.12426v1`, Section III, line 356): at $v = v_c$,
the exact spiral period is $2\pi h / \sqrt{1 - h^2} = 3\pi/2$, whereas the inverted formula
$2\pi\sqrt{1 - h^2}/h$ printed at line 356 evaluates to $8\pi/3 \neq 3\pi/2$. -/
theorem erratum_spiralPeriod_at_vc_counterexample :
    let h : ℝ := 3 / 5
    0 < h ∧ h < 1 ∧
      spiralPeriod h (criticalVelocity h) = 3 * Real.pi / 2 ∧
      2 * Real.pi * Real.sqrt (1 - h ^ 2) / h = 8 * Real.pi / 3 ∧
      3 * Real.pi / 2 ≠ 8 * Real.pi / 3 := by
  dsimp only
  have hsqrt : Real.sqrt (1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
    rw [show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [spiralPeriod_at_criticalVelocity (3 / 5) (by norm_num) (by norm_num), hsqrt]; ring
  · rw [hsqrt]; ring
  · intro heq; have hpi : 0 < Real.pi := Real.pi_pos; linarith

end

end Papers.arxiv_2503_12426
