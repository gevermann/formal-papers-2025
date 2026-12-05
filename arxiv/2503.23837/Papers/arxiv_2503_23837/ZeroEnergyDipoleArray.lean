module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Golovaty, Rostyslav Hryniv, Stanislav
   Lavrynenko, "Transmission resonances in scattering by $\delta'$-like combs", arXiv:2503.23837
   (v1), https://arxiv.org/abs/2503.23837, DOI: https://doi.org/10.1088/1751-8121/ade7da.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23837.DipoleArrayGluing

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Explicit Zero-Energy-Dipole Piecewise $n$-Dipole Scattering Wavefunction

Formalization of the explicit piecewise wavefunction construction in Section 5 (`main.tex`,
lines 887–1003, eqs. `(5.12)`–`(5.13)`) of `arXiv:2503.23837` under standard Lean axioms:
- `singleDipoleBasisSolution`, `singleDipoleBasisSolution_hasDerivAt`,
  `singleDipoleBasisSolution_hasSecondDeriv`, `singleDipoleBasisSolution_deriv_continuous`:
  scaled zero-energy dipole basis combinations $c_1 u((x-x_0)/\varepsilon) +
  c_2 v((x-x_0)/\varepsilon)$ on $(x_0 - \varepsilon, x_0 + \varepsilon)$.
- `dipoleArrayScatteringWavefunction`, `dipoleArrayScatteringWavefunction_isZeroEnergySolution`,
  `dipoleArrayScatteringWavefunction_hasLeftAsymptotics`: explicit piecewise wavefunction built
  from zero-energy dipole basis solutions on $[j - \varepsilon, j + \varepsilon]$ and plane
  waves on the free gaps via $C^1$ matching (`Theorem 5`), solving
  `IsZeroEnergyDipoleArraySolution` with left-incident scattering asymptotics.
- `thm6_dipoleArrayWavefunction_transmissionProb_tendsto`: convergence of the wavefunction's
  transmission probability $|t_{n,\varepsilon}(V; k)|^2$ to $T_n(\theta, k)$ as
  $\varepsilon \to 0^+$.

## Source correspondence

- `main.tex`, Section 5 (`\label{sec:example}`,
  Theorem 5 `\label{thm:TransMatrixV}`, Theorem 6 `\label{PotentialVeps}`,
  lines 887–1003, eqs. `(5.12)`–`(5.13)`).
-/

public section

namespace Papers.arxiv_2503_23837

open Complex Filter MeasureTheory Topology
open scoped ContDiff

private lemma ite_true_eq' {α : Type*} (p : Prop) [Decidable p] (a b : α) (hp : p) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun hnp => False.elim (hnp hp)

private lemma ite_false_eq' {α : Type*} (p : Prop) [Decidable p] (a b : α) (hnp : ¬ p) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun hp => False.elim (hnp hp)

/-! ### Single-dipole zero-energy basis combination (`main.tex:892`) -/

/-- Scaled zero-energy dipole basis combination
$c_1 u((x - x_0)/\varepsilon) + c_2 v((x - x_0)/\varepsilon)$ (`main.tex:892`). -/
@[expose] noncomputable def singleDipoleBasisSolution
    (u : ℝ → ℝ) (eps x₀ : ℝ) (c₁ c₂ : ℂ) (x : ℝ) : ℂ :=
  c₁ * (u ((x - x₀) / eps) : ℂ) + c₂ * (dipoleSecondSolution u ((x - x₀) / eps) : ℂ)

theorem singleDipoleBasisSolution_def :
    singleDipoleBasisSolution = fun (u : ℝ → ℝ) (eps x₀ : ℝ) (c₁ c₂ : ℂ) (x : ℝ) =>
      c₁ * (u ((x - x₀) / eps) : ℂ) + c₂ * (dipoleSecondSolution u ((x - x₀) / eps) : ℂ) :=
  rfl

@[simp]
theorem singleDipoleBasisSolution_apply (u : ℝ → ℝ) (eps x₀ : ℝ) (c₁ c₂ : ℂ) (x : ℝ) :
    singleDipoleBasisSolution u eps x₀ c₁ c₂ x =
      c₁ * (u ((x - x₀) / eps) : ℂ) + c₂ * (dipoleSecondSolution u ((x - x₀) / eps) : ℂ) :=
  rfl

private lemma hasDerivAt_affine_div (eps x₀ x : ℝ) :
    HasDerivAt (fun s : ℝ => (s - x₀) / eps) eps⁻¹ x := by
  simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const x₀).mul_const eps⁻¹

private lemma dipoleSecondSolution_hasSecondDeriv {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u)
    {t : ℝ} (hm1 : t ≠ -1) (hp1 : t ≠ 1) :
    HasDerivAt (deriv (dipoleSecondSolution u)) (V t * dipoleSecondSolution u t) t := by
  rcases isZeroEnergyResonant_iff.mp h with ⟨_, _, huC1, _, _, _, _, _, hode⟩
  have hderiv_fn :
      deriv (dipoleSecondSolution u) =
        fun s : ℝ => deriv u s * (∫ r in (-1 : ℝ)..s, (u r)⁻¹ ^ 2) + (u s)⁻¹ :=
    funext fun s => (dipoleSecondSolution_hasDerivAt h s).deriv
  rw [hderiv_fn]
  have hu_ne : ∀ s : ℝ, u s ≠ 0 := h.ne_zero
  have hu_cont : Continuous u := huC1.continuous
  have hinv_cont : Continuous (fun s : ℝ => (u s)⁻¹ ^ 2) := (hu_cont.inv₀ hu_ne).pow 2
  have hint_deriv : HasDerivAt (fun s => ∫ r in (-1 : ℝ)..s, (u r)⁻¹ ^ 2) ((u t)⁻¹ ^ 2) t :=
    intervalIntegral.integral_hasDerivAt_right (hinv_cont.intervalIntegrable _ _)
      (hinv_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hinv_cont.continuousAt
  have hdu_deriv : HasDerivAt (deriv u) (V t * u t) t := hode t hm1 hp1
  have hu_deriv : HasDerivAt u (deriv u t) t :=
    (huC1.differentiable one_ne_zero t).hasDerivAt
  have hinv_deriv : HasDerivAt (fun s : ℝ => (u s)⁻¹) (-deriv u t / u t ^ 2) t :=
    hu_deriv.inv (hu_ne t)
  have hcomb := (hdu_deriv.mul hint_deriv).add hinv_deriv
  convert hcomb using 1
  have hut : u t ≠ 0 := hu_ne t
  rw [dipoleSecondSolution_apply]
  field_simp [hut]
  ring

theorem singleDipoleBasisSolution_hasDerivAt {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u)
    (eps x₀ : ℝ) (c₁ c₂ : ℂ) (x : ℝ) :
    HasDerivAt (singleDipoleBasisSolution u eps x₀ c₁ c₂)
      (((eps : ℂ)⁻¹) *
        (c₁ * ((deriv u ((x - x₀) / eps) : ℝ) : ℂ) +
          c₂ * ((deriv (dipoleSecondSolution u) ((x - x₀) / eps) : ℝ) : ℂ))) x := by
  rcases isZeroEnergyResonant_iff.mp h with ⟨_, _, huC1, _, _, _, _, _, _⟩
  have haff := hasDerivAt_affine_div eps x₀ x
  have hu_d : HasDerivAt u (deriv u ((x - x₀) / eps)) ((x - x₀) / eps) :=
    (huC1.differentiable one_ne_zero _).hasDerivAt
  have hv_d : HasDerivAt (dipoleSecondSolution u)
      (deriv (dipoleSecondSolution u) ((x - x₀) / eps)) ((x - x₀) / eps) :=
    (dipoleSecondSolution_hasDerivAt h _).differentiableAt.hasDerivAt
  have hu_comp := ((hu_d.comp x haff).ofReal_comp).const_mul c₁
  have hv_comp := ((hv_d.comp x haff).ofReal_comp).const_mul c₂
  have hsum := hu_comp.add hv_comp
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · dsimp [singleDipoleBasisSolution, Function.comp_def]
  · simp only [Complex.ofReal_mul, Complex.ofReal_inv]; ring

theorem singleDipoleBasisSolution_hasSecondDeriv {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u)
    {eps : ℝ} (heps : 0 < eps) {x₀ x : ℝ} (hx : x ∈ Set.Ioo (x₀ - eps) (x₀ + eps))
    (c₁ c₂ : ℂ) :
    HasDerivAt (deriv (singleDipoleBasisSolution u eps x₀ c₁ c₂))
      (((eps : ℂ)⁻¹ ^ 2 * (V ((x - x₀) / eps) : ℂ)) *
        singleDipoleBasisSolution u eps x₀ c₁ c₂ x) x := by
  rcases isZeroEnergyResonant_iff.mp h with ⟨_, _, _, _, _, _, _, _, hode⟩
  have hderiv_fn :
      deriv (singleDipoleBasisSolution u eps x₀ c₁ c₂) =
        fun s : ℝ => ((eps : ℂ)⁻¹) *
          (c₁ * ((deriv u ((s - x₀) / eps) : ℝ) : ℂ) +
            c₂ * ((deriv (dipoleSecondSolution u) ((s - x₀) / eps) : ℝ) : ℂ)) :=
    funext fun s => (singleDipoleBasisSolution_hasDerivAt h eps x₀ c₁ c₂ s).deriv
  rw [hderiv_fn]
  have ht_gt : -1 < (x - x₀) / eps := by
    rw [lt_div_iff₀ heps]; linarith [hx.1]
  have ht_lt : (x - x₀) / eps < 1 := by
    rw [div_lt_iff₀ heps]; linarith [hx.2]
  have haff := hasDerivAt_affine_div eps x₀ x
  have hdu_d := hode ((x - x₀) / eps) (ne_of_gt ht_gt) (ne_of_lt ht_lt)
  have hdv_d := dipoleSecondSolution_hasSecondDeriv h (ne_of_gt ht_gt) (ne_of_lt ht_lt)
  have h1 := ((hdu_d.comp x haff).ofReal_comp).const_mul c₁
  have h2 := ((hdv_d.comp x haff).ofReal_comp).const_mul c₂
  have htot := (h1.add h2).const_mul ((eps : ℂ)⁻¹)
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · dsimp [Function.comp_def]
  · simp only [singleDipoleBasisSolution_apply, Complex.ofReal_mul, Complex.ofReal_inv]; ring

theorem singleDipoleBasisSolution_deriv_continuous {V u : ℝ → ℝ}
    (h : IsZeroEnergyResonant V u) (eps x₀ : ℝ) (c₁ c₂ : ℂ) :
    Continuous (deriv (singleDipoleBasisSolution u eps x₀ c₁ c₂)) := by
  rcases isZeroEnergyResonant_iff.mp h with ⟨_, _, huC1, _, _, _, _, _, _⟩
  have hfn :
      deriv (singleDipoleBasisSolution u eps x₀ c₁ c₂) =
        fun s : ℝ => ((eps : ℂ)⁻¹) *
          (c₁ * ((deriv u ((s - x₀) / eps) : ℝ) : ℂ) +
            c₂ * ((deriv (dipoleSecondSolution u) ((s - x₀) / eps) : ℝ) : ℂ)) :=
    funext fun s => (singleDipoleBasisSolution_hasDerivAt h eps x₀ c₁ c₂ s).deriv
  rw [hfn]
  have haff : Continuous (fun s : ℝ => (s - x₀) / eps) := by fun_prop
  have hdu_c : Continuous (deriv u) := huC1.continuous_deriv le_rfl
  have hdv_fn :
      deriv (dipoleSecondSolution u) =
        fun r : ℝ => deriv u r * (∫ t in (-1 : ℝ)..r, (u t)⁻¹ ^ 2) + (u r)⁻¹ :=
    funext fun r => (dipoleSecondSolution_hasDerivAt h r).deriv
  have hinv_c : Continuous (fun r : ℝ => (u r)⁻¹ ^ 2) :=
    (huC1.continuous.inv₀ h.ne_zero).pow 2
  have hint_c : Continuous (fun r : ℝ => ∫ t in (-1 : ℝ)..r, (u t)⁻¹ ^ 2) :=
    intervalIntegral.continuous_primitive (fun a b => hinv_c.intervalIntegrable a b) (-1)
  have hdv_c : Continuous (deriv (dipoleSecondSolution u)) := by
    rw [hdv_fn]
    exact (hdu_c.mul hint_c).add (huC1.continuous.inv₀ h.ne_zero)
  exact continuous_const.mul
    ((continuous_const.mul (Complex.continuous_ofReal.comp (hdu_c.comp haff))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (hdv_c.comp haff))))

/-! ### Explicit piecewise dipole-array wavefunction (`main.tex:887-895`) -/

/-- Explicit $n$-dipole array scattering wavefunction constructed by $C^1$ matching of zero-energy
dipole basis solutions on $[j - \varepsilon, j + \varepsilon]$ with plane waves propagated by
$M_{j,\varepsilon}(V; k)$ on the free gaps (`main.tex:887-895`, `(5.13)`). -/
@[expose] noncomputable def dipoleArrayScatteringWavefunction
    (u : ℝ → ℝ) (eps k : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  let θ := resonanceContrast u
  let η := dipoleEta u
  let r := dipoleArrayReflectionAmp θ η eps k n
  let pw (m : ℕ) (s : ℝ) : ℂ :=
    let α₁ := arrayDipoleTransferMatrix θ η eps k m 0 0 +
      arrayDipoleTransferMatrix θ η eps k m 0 1 * r
    let α₂ := arrayDipoleTransferMatrix θ η eps k m 1 0 +
      arrayDipoleTransferMatrix θ η eps k m 1 1 * r
    α₁ * Complex.exp (Complex.I * k * s) + α₂ * Complex.exp (-Complex.I * k * s)
  let basis (j : ℕ) (s : ℝ) : ℂ :=
    let α₁ := arrayDipoleTransferMatrix θ η eps k j 0 0 +
      arrayDipoleTransferMatrix θ η eps k j 0 1 * r
    let α₂ := arrayDipoleTransferMatrix θ η eps k j 1 0 +
      arrayDipoleTransferMatrix θ η eps k j 1 1 * r
    let c₁ := ((u (-1))⁻¹ : ℂ) *
      (α₁ * Complex.exp (Complex.I * k * ((j : ℝ) - eps)) +
        α₂ * Complex.exp (-Complex.I * k * ((j : ℝ) - eps)))
    let c₂ := Complex.I * (eps : ℂ) * (k : ℂ) * (u (-1) : ℂ) *
      (α₁ * Complex.exp (Complex.I * k * ((j : ℝ) - eps)) -
        α₂ * Complex.exp (-Complex.I * k * ((j : ℝ) - eps)))
    singleDipoleBasisSolution u eps (j : ℝ) c₁ c₂ s
  dipolePiecewiseSelect pw basis eps n x

private noncomputable def arrayPW (u : ℝ → ℝ) (eps k : ℝ) (n m : ℕ) (x : ℝ) : ℂ :=
  let θ := resonanceContrast u
  let η := dipoleEta u
  let r := dipoleArrayReflectionAmp θ η eps k n
  let α₁ := arrayDipoleTransferMatrix θ η eps k m 0 0 +
    arrayDipoleTransferMatrix θ η eps k m 0 1 * r
  let α₂ := arrayDipoleTransferMatrix θ η eps k m 1 0 +
    arrayDipoleTransferMatrix θ η eps k m 1 1 * r
  α₁ * Complex.exp (Complex.I * k * x) + α₂ * Complex.exp (-Complex.I * k * x)

private noncomputable def arrayPWDeriv (u : ℝ → ℝ) (eps k : ℝ) (n m : ℕ) (x : ℝ) : ℂ :=
  let θ := resonanceContrast u
  let η := dipoleEta u
  let r := dipoleArrayReflectionAmp θ η eps k n
  let α₁ := arrayDipoleTransferMatrix θ η eps k m 0 0 +
    arrayDipoleTransferMatrix θ η eps k m 0 1 * r
  let α₂ := arrayDipoleTransferMatrix θ η eps k m 1 0 +
    arrayDipoleTransferMatrix θ η eps k m 1 1 * r
  Complex.I * (k : ℂ) *
    (α₁ * Complex.exp (Complex.I * k * x) - α₂ * Complex.exp (-Complex.I * k * x))

private noncomputable def arrayBasis (u : ℝ → ℝ) (eps k : ℝ) (n j : ℕ) (x : ℝ) : ℂ :=
  let θ := resonanceContrast u
  let η := dipoleEta u
  let r := dipoleArrayReflectionAmp θ η eps k n
  let α₁ := arrayDipoleTransferMatrix θ η eps k j 0 0 +
    arrayDipoleTransferMatrix θ η eps k j 0 1 * r
  let α₂ := arrayDipoleTransferMatrix θ η eps k j 1 0 +
    arrayDipoleTransferMatrix θ η eps k j 1 1 * r
  let c₁ := ((u (-1))⁻¹ : ℂ) *
    (α₁ * Complex.exp (Complex.I * k * ((j : ℝ) - eps)) +
      α₂ * Complex.exp (-Complex.I * k * ((j : ℝ) - eps)))
  let c₂ := Complex.I * (eps : ℂ) * (k : ℂ) * (u (-1) : ℂ) *
    (α₁ * Complex.exp (Complex.I * k * ((j : ℝ) - eps)) -
      α₂ * Complex.exp (-Complex.I * k * ((j : ℝ) - eps)))
  singleDipoleBasisSolution u eps (j : ℝ) c₁ c₂ x

private lemma arrayPW_hasDerivAt (u : ℝ → ℝ) (eps k : ℝ) (n m : ℕ) (x : ℝ) :
    HasDerivAt (arrayPW u eps k n m) (arrayPWDeriv u eps k n m x) x := by
  let θ := resonanceContrast u
  let η := dipoleEta u
  let r := dipoleArrayReflectionAmp θ η eps k n
  let α₁ := arrayDipoleTransferMatrix θ η eps k m 0 0 +
    arrayDipoleTransferMatrix θ η eps k m 0 1 * r
  let α₂ := arrayDipoleTransferMatrix θ η eps k m 1 0 +
    arrayDipoleTransferMatrix θ η eps k m 1 1 * r
  have h1 : HasDerivAt (fun s : ℝ => Complex.I * (k : ℂ) * (s : ℂ)) (Complex.I * (k : ℂ)) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (k : ℂ))
  have h2 :
      HasDerivAt (fun s : ℝ => -Complex.I * (k : ℂ) * (s : ℂ)) (-Complex.I * (k : ℂ)) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (-Complex.I * (k : ℂ))
  have hd := (((Complex.hasDerivAt_exp _).comp x h1).const_mul α₁).add
    (((Complex.hasDerivAt_exp _).comp x h2).const_mul α₂)
  exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
    dsimp [arrayPW, θ, η, r, α₁, α₂])).congr_deriv
    (by dsimp [arrayPWDeriv, θ, η, r, α₁, α₂]; ring)

private lemma arrayPWDeriv_hasDerivAt (u : ℝ → ℝ) (eps k : ℝ) (n m : ℕ) (x : ℝ) :
    HasDerivAt (arrayPWDeriv u eps k n m) (-(k : ℂ) ^ 2 * arrayPW u eps k n m x) x := by
  let θ := resonanceContrast u
  let η := dipoleEta u
  let r := dipoleArrayReflectionAmp θ η eps k n
  let α₁ := arrayDipoleTransferMatrix θ η eps k m 0 0 +
    arrayDipoleTransferMatrix θ η eps k m 0 1 * r
  let α₂ := arrayDipoleTransferMatrix θ η eps k m 1 0 +
    arrayDipoleTransferMatrix θ η eps k m 1 1 * r
  have h1 : HasDerivAt (fun s : ℝ => Complex.I * (k : ℂ) * (s : ℂ)) (Complex.I * (k : ℂ)) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (Complex.I * (k : ℂ))
  have h2 :
      HasDerivAt (fun s : ℝ => -Complex.I * (k : ℂ) * (s : ℂ)) (-Complex.I * (k : ℂ)) x := by
    simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (-Complex.I * (k : ℂ))
  have hd := ((((Complex.hasDerivAt_exp _).comp x h1).const_mul α₁).sub
    (((Complex.hasDerivAt_exp _).comp x h2).const_mul α₂)).const_mul (Complex.I * (k : ℂ))
  refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
    dsimp [arrayPWDeriv, θ, η, r, α₁, α₂])).congr_deriv ?_
  dsimp [arrayPW]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    Complex.I * (k : ℂ) *
        (α₁ * (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (Complex.I * (k : ℂ))) -
          α₂ * (Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (-Complex.I * (k : ℂ))))
      = Complex.I ^ 2 * (k : ℂ) ^ 2 *
          (α₁ * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
            α₂ * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) := by ring
    _ = -((k : ℂ) ^ 2) *
          (α₁ * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) +
            α₂ * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) := by rw [hI2]; ring

private lemma arrayBasis_endpoint_match {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u)
    {eps k : ℝ} (heps : 0 < eps) (hk : k ≠ 0) (n j : ℕ) :
    arrayPW u eps k n j ((j : ℝ) - eps) = arrayBasis u eps k n j ((j : ℝ) - eps) ∧
    arrayPWDeriv u eps k n j ((j : ℝ) - eps) =
      deriv (arrayBasis u eps k n j) ((j : ℝ) - eps) ∧
    arrayBasis u eps k n j ((j : ℝ) + eps) = arrayPW u eps k n (j + 1) ((j : ℝ) + eps) ∧
    deriv (arrayBasis u eps k n j) ((j : ℝ) + eps) =
      arrayPWDeriv u eps k n (j + 1) ((j : ℝ) + eps) := by
  let θ := resonanceContrast u
  let η := dipoleEta u
  let r := dipoleArrayReflectionAmp θ η eps k n
  let α₁ := arrayDipoleTransferMatrix θ η eps k j 0 0 +
    arrayDipoleTransferMatrix θ η eps k j 0 1 * r
  let α₂ := arrayDipoleTransferMatrix θ η eps k j 1 0 +
    arrayDipoleTransferMatrix θ η eps k j 1 1 * r
  let β₁ := arrayDipoleTransferMatrix θ η eps k (j + 1) 0 0 +
    arrayDipoleTransferMatrix θ η eps k (j + 1) 0 1 * r
  let β₂ := arrayDipoleTransferMatrix θ η eps k (j + 1) 1 0 +
    arrayDipoleTransferMatrix θ η eps k (j + 1) 1 1 * r
  let c₁ := ((u (-1))⁻¹ : ℂ) *
    (α₁ * Complex.exp (Complex.I * k * ((j : ℝ) - eps)) +
      α₂ * Complex.exp (-Complex.I * k * ((j : ℝ) - eps)))
  let c₂ := Complex.I * (eps : ℂ) * (k : ℂ) * (u (-1) : ℂ) *
    (α₁ * Complex.exp (Complex.I * k * ((j : ℝ) - eps)) -
      α₂ * Complex.exp (-Complex.I * k * ((j : ℝ) - eps)))
  have hβ1 : β₁ = singleDipoleTransferMatrix θ η eps (j : ℝ) k 0 0 * α₁ +
      singleDipoleTransferMatrix θ η eps (j : ℝ) k 0 1 * α₂ := by
    dsimp [β₁, α₁, α₂]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hβ2 : β₂ = singleDipoleTransferMatrix θ η eps (j : ℝ) k 1 0 * α₁ +
      singleDipoleTransferMatrix θ η eps (j : ℝ) k 1 1 * α₂ := by
    dsimp [β₂, α₁, α₂]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  obtain ⟨hm1, hm2, hp1, hp2⟩ :=
    (thm5_singleDipole_transferMatrix h heps hk α₁ α₂ c₁ c₂ β₁ β₂).mpr ⟨⟨hβ1, hβ2⟩, rfl, rfl⟩
  have heps_ne : eps ≠ 0 := heps.ne'
  have hsub_arg : (((j : ℝ) - eps) - (j : ℝ)) / eps = -1 := by
    field_simp [heps_ne]; ring
  have hadd_arg : (((j : ℝ) + eps) - (j : ℝ)) / eps = 1 := by
    field_simp [heps_ne]; ring
  have hd_left := (singleDipoleBasisSolution_hasDerivAt h eps (j : ℝ) c₁ c₂ ((j : ℝ) - eps)).deriv
  have hd_right := (singleDipoleBasisSolution_hasDerivAt h eps (j : ℝ) c₁ c₂ ((j : ℝ) + eps)).deriv
  have hbasis_eq : arrayBasis u eps k n j = singleDipoleBasisSolution u eps (j : ℝ) c₁ c₂ := rfl
  have hpw_j_eq :
      arrayPW u eps k n j ((j : ℝ) - eps) =
        α₁ * Complex.exp (Complex.I * (k : ℂ) * (((j : ℝ) - eps : ℝ) : ℂ)) +
          α₂ * Complex.exp (-Complex.I * (k : ℂ) * (((j : ℝ) - eps : ℝ) : ℂ)) :=
    rfl
  have hpwd_j_eq :
      arrayPWDeriv u eps k n j ((j : ℝ) - eps) =
        Complex.I * (k : ℂ) *
          (α₁ * Complex.exp (Complex.I * (k : ℂ) * (((j : ℝ) - eps : ℝ) : ℂ)) -
            α₂ * Complex.exp (-Complex.I * (k : ℂ) * (((j : ℝ) - eps : ℝ) : ℂ))) :=
    rfl
  have hpw_j1_eq :
      arrayPW u eps k n (j + 1) ((j : ℝ) + eps) =
        β₁ * Complex.exp (Complex.I * (k : ℂ) * (((j : ℝ) + eps : ℝ) : ℂ)) +
          β₂ * Complex.exp (-Complex.I * (k : ℂ) * (((j : ℝ) + eps : ℝ) : ℂ)) :=
    rfl
  have hpwd_j1_eq :
      arrayPWDeriv u eps k n (j + 1) ((j : ℝ) + eps) =
        Complex.I * (k : ℂ) *
          (β₁ * Complex.exp (Complex.I * (k : ℂ) * (((j : ℝ) + eps : ℝ) : ℂ)) -
            β₂ * Complex.exp (-Complex.I * (k : ℂ) * (((j : ℝ) + eps : ℝ) : ℂ))) :=
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hpw_j_eq, hbasis_eq, singleDipoleBasisSolution_apply, hsub_arg]
    convert hm1 using 1
    simp only [Complex.ofReal_sub]
  · rw [hpwd_j_eq, hbasis_eq, hd_left, hsub_arg]
    convert hm2 using 1
    · simp only [Complex.ofReal_sub]
    · simp only [Complex.ofReal_inv]; ring
  · rw [hbasis_eq, singleDipoleBasisSolution_apply, hadd_arg, hpw_j1_eq]
    convert hp1 using 1
    simp only [Complex.ofReal_add]
  · rw [hbasis_eq, hd_right, hadd_arg, hpwd_j1_eq]
    convert hp2 using 1
    · simp only [Complex.ofReal_inv]; ring
    · simp only [Complex.ofReal_add]

private lemma dipoleArrayScatteringWavefunction_c1 {V u : ℝ → ℝ}
    (h : IsZeroEnergyResonant V u) {eps k : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2)
    (hk : k ≠ 0) (n : ℕ) :
    ContDiff ℝ 1 (dipoleArrayScatteringWavefunction u eps k n) ∧
    deriv (dipoleArrayScatteringWavefunction u eps k n) =
      dipolePiecewiseSelect (arrayPWDeriv u eps k n)
        (fun j => deriv (arrayBasis u eps k n j)) eps n := by
  obtain ⟨hd, hc⟩ := piecewiseSelect_c1_gluing
    (arrayPW u eps k n) (arrayPWDeriv u eps k n)
    (arrayBasis u eps k n) (fun j => deriv (arrayBasis u eps k n j))
    heps0 heps1 n
    (arrayPW_hasDerivAt u eps k n)
    (fun m => by
      change Continuous (fun x => arrayPWDeriv u eps k n m x)
      dsimp only [arrayPWDeriv]
      fun_prop)
    (fun j x => by
      change HasDerivAt (fun s => arrayBasis u eps k n j s)
        (deriv (fun s => arrayBasis u eps k n j s) x) x
      dsimp only [arrayBasis]
      exact (singleDipoleBasisSolution_hasDerivAt h eps (j : ℝ) _ _ x).differentiableAt.hasDerivAt)
    (fun j => by
      change Continuous (fun s => deriv (fun t => arrayBasis u eps k n j t) s)
      dsimp only [arrayBasis]
      exact singleDipoleBasisSolution_deriv_continuous h eps (j : ℝ) _ _)
    (fun j _ => arrayBasis_endpoint_match h heps0 hk n j)
  have heq_fn :
      dipoleArrayScatteringWavefunction u eps k n =
        dipolePiecewiseSelect (arrayPW u eps k n) (arrayBasis u eps k n) eps n :=
    rfl
  rw [heq_fn]
  have hderiv :
      deriv (dipolePiecewiseSelect (arrayPW u eps k n) (arrayBasis u eps k n) eps n) =
        dipolePiecewiseSelect (arrayPWDeriv u eps k n)
          (fun j => deriv (arrayBasis u eps k n j)) eps n :=
    funext fun x => (hd x).deriv
  rw [contDiff_one_iff_deriv]
  exact ⟨⟨fun x => (hd x).differentiableAt, hderiv ▸ hc⟩, hderiv⟩

/-- The explicit piecewise wavefunction `dipoleArrayScatteringWavefunction` solves the
zero-energy-dipole / free-gap equation `IsZeroEnergyDipoleArraySolution` (`main.tex:887-895`). -/
theorem dipoleArrayScatteringWavefunction_isZeroEnergySolution
    {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u)
    {eps k : ℝ} (heps0 : 0 < eps) (heps1 : eps < 1 / 2) (hk : k ≠ 0) (n : ℕ) :
    IsZeroEnergyDipoleArraySolution V eps k n (dipoleArrayScatteringWavefunction u eps k n) := by
  obtain ⟨hC1, hderiv⟩ := dipoleArrayScatteringWavefunction_c1 h heps0 heps1 hk n
  rw [isZeroEnergyDipoleArraySolution_iff]
  refine ⟨hC1, fun x hx_nb => ?_⟩
  rw [hderiv]
  set y := dipoleArrayScatteringWavefunction u eps k n
  set y' := dipolePiecewiseSelect (arrayPWDeriv u eps k n)
    (fun j => deriv (arrayBasis u eps k n j)) eps n
  by_cases hin : ∃ j : ℕ, j < n ∧ x ∈ Set.Ioo ((j : ℝ) - eps) ((j : ℝ) + eps)
  · rw [ite_true_eq' _ _ _ hin]
    obtain ⟨j, hj, hx_ioo⟩ := hin
    have hV_sum :
        (∑ m ∈ Finset.range n, (V ((x - (m : ℝ)) / eps) : ℂ)) =
          (V ((x - (j : ℝ)) / eps) : ℂ) := by
      refine Finset.sum_eq_single j (fun m hm hmj => ?_)
        (fun hnot => absurd (Finset.mem_range.mpr hj) hnot)
      have hsupp := (isZeroEnergyResonant_iff.mp h).1
      have habs : 1 < |(x - (m : ℝ)) / eps| := by
        rw [abs_div, abs_of_pos heps0, one_lt_div heps0]
        have hjm : (1 : ℝ) ≤ |(j : ℝ) - (m : ℝ)| := by
          rcases lt_or_gt_of_ne hmj with hlt | hgt
          · have h1 : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            rw [abs_of_nonneg (by linarith)]; linarith
          · have h1 : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            rw [abs_of_nonpos (by linarith)]; linarith
        have hxj : |x - (j : ℝ)| < eps :=
          abs_lt.mpr ⟨by linarith [hx_ioo.1], by linarith [hx_ioo.2]⟩
        have htri : |(j : ℝ) - (m : ℝ)| ≤ |x - (j : ℝ)| + |x - (m : ℝ)| := by
          calc |(j : ℝ) - (m : ℝ)| = |-(x - (j : ℝ)) + (x - (m : ℝ))| := by ring_nf
            _ ≤ |-(x - (j : ℝ))| + |x - (m : ℝ)| := abs_add_le _ _
            _ = |x - (j : ℝ)| + |x - (m : ℝ)| := by rw [abs_neg]
        linarith
      have hV0 : V ((x - (m : ℝ)) / eps) = 0 := Function.notMem_support.mp fun hm_supp => by
        have hmem := hsupp hm_supp
        rw [Set.mem_Icc, ← abs_le] at hmem
        linarith
      rw [hV0, Complex.ofReal_zero]
    rw [hV_sum]
    have hy_at : y x = arrayBasis u eps k n j x :=
      dipolePiecewiseSelect_of_mem_dipole (arrayPW u eps k n) (arrayBasis u eps k n)
        heps1 hj (le_of_lt hx_ioo.1) (le_of_lt hx_ioo.2)
    have hev' : y' =ᶠ[𝓝 x] deriv (arrayBasis u eps k n j) :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx_ioo.1 hx_ioo.2) fun _ hs =>
        dipolePiecewiseSelect_of_mem_dipole (arrayPWDeriv u eps k n)
          (fun m => deriv (arrayBasis u eps k n m)) heps1 hj (le_of_lt hs.1) (le_of_lt hs.2)
    rw [hy_at]
    exact (singleDipoleBasisSolution_hasSecondDeriv h heps0 hx_ioo _ _).congr_of_eventuallyEq hev'
  · rw [ite_false_eq' _ _ _ hin]
    have hpw_case :
        ∃ m : ℕ, (y' =ᶠ[𝓝 x] arrayPWDeriv u eps k n m) ∧ y x = arrayPW u eps k n m x := by
      by_cases hlt0 : x < -eps
      · exact ⟨0,
          Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt0) fun _ hs =>
            dipolePiecewiseSelect_of_lt (arrayPWDeriv u eps k n)
              (fun j => deriv (arrayBasis u eps k n j)) heps0 n hs,
          dipolePiecewiseSelect_of_lt (arrayPW u eps k n) (arrayBasis u eps k n) heps0 n hlt0⟩
      · by_cases hgtR : (if n = 0 then eps else (n : ℝ) - 1 + eps) < x
        · exact ⟨n,
            Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgtR) fun _ hs =>
              dipolePiecewiseSelect_of_right (arrayPWDeriv u eps k n)
                (fun j => deriv (arrayBasis u eps k n j)) heps0 n hs,
            dipolePiecewiseSelect_of_right (arrayPW u eps k n) (arrayBasis u eps k n) heps0 n hgtR⟩
        · by_cases hn0 : n = 0
          · subst hn0
            refine ⟨0, Filter.Eventually.of_forall fun _ =>
              dipolePiecewiseSelect_zero (arrayPWDeriv u eps k 0)
                (fun j => deriv (arrayBasis u eps k 0 j)) eps _,
              dipolePiecewiseSelect_zero (arrayPW u eps k 0) (arrayBasis u eps k 0) eps x⟩
          · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
            have hx_lo : -eps ≤ x := not_lt.mp hlt0
            have hx_hi : x ≤ (n : ℝ) - 1 + eps := by
              rw [ite_false_eq' _ _ _ hn0] at hgtR; exact not_lt.mp hgtR
            set j := Nat.floor (x + 1 / 2)
            have hj_lt : j < n := by
              rw [Nat.floor_lt (by linarith)]
              rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos) with ⟨m, rfl⟩
              push_cast at hx_hi ⊢; linarith
            have hj_le : (j : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
            have hlt_j1 : x + 1 / 2 < (j : ℝ) + 1 := by
              have := Nat.lt_floor_add_one (x + 1 / 2); linarith
            obtain ⟨hne_l, hne_r⟩ := hx_nb j hj_lt
            have hnot_ioo : ¬ (x ∈ Set.Ioo ((j : ℝ) - eps) ((j : ℝ) + eps)) :=
              fun hmem => hin ⟨j, hj_lt, hmem⟩
            by_cases hlt_jm : x < (j : ℝ) - eps
            · cases h_j : j with
              | zero =>
                rw [h_j, Nat.cast_zero, zero_sub] at hlt_jm; linarith
              | succ m =>
                rw [h_j] at hj_lt hj_le hlt_jm
                have hm_lt : m < n := Nat.lt_of_succ_lt hj_lt
                push_cast at hj_le hlt_jm
                refine ⟨m + 1,
                  Filter.eventuallyEq_of_mem (Ioo_mem_nhds (by linarith) hlt_jm) fun _ hs =>
                    dipolePiecewiseSelect_of_gap (arrayPWDeriv u eps k n)
                      (fun j => deriv (arrayBasis u eps k n j)) heps0 hm_lt hs.1 hs.2,
                  dipolePiecewiseSelect_of_gap (arrayPW u eps k n) (arrayBasis u eps k n)
                    heps0 hm_lt (by linarith) hlt_jm⟩
            · have hgt_jp : (j : ℝ) + eps < x := by
                have hge1 : (j : ℝ) - eps < x :=
                  lt_of_le_of_ne (not_lt.mp hlt_jm) (Ne.symm hne_l)
                have hge2 : (j : ℝ) + eps ≤ x := by
                  by_contra hlt2; exact hnot_ioo ⟨hge1, not_le.mp hlt2⟩
                exact lt_of_le_of_ne hge2 (Ne.symm hne_r)
              have hlt_next : x < (j : ℝ) + 1 - eps := by linarith
              refine ⟨j + 1,
                Filter.eventuallyEq_of_mem (Ioo_mem_nhds hgt_jp hlt_next) fun _ hs =>
                  dipolePiecewiseSelect_of_gap (arrayPWDeriv u eps k n)
                    (fun j => deriv (arrayBasis u eps k n j)) heps0 hj_lt hs.1 hs.2,
                dipolePiecewiseSelect_of_gap (arrayPW u eps k n) (arrayBasis u eps k n)
                  heps0 hj_lt hgt_jp hlt_next⟩
    obtain ⟨m, hev', hy_at⟩ := hpw_case
    rw [hy_at]
    exact (arrayPWDeriv_hasDerivAt u eps k n m x).congr_of_eventuallyEq hev'

/-- Left-incident scattering asymptotics for `dipoleArrayScatteringWavefunction`
(`main.tex`, eqs. `(2.6)`, `(5.12)`–`(5.13)`). -/
theorem dipoleArrayScatteringWavefunction_hasLeftAsymptotics
    {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u)
    {eps k : ℝ} (heps0 : 0 < eps) (n : ℕ) :
    HasDipoleArrayLeftAsymptotics
      (dipoleArrayTransmissionAmp (resonanceContrast u) (dipoleEta u) eps k n)
      (dipoleArrayReflectionAmp (resonanceContrast u) (dipoleEta u) eps k n)
      eps k n (dipoleArrayScatteringWavefunction u eps k n) := by
  let θ := resonanceContrast u
  let η := dipoleEta u
  change HasDipoleArrayLeftAsymptotics
    (dipoleArrayTransmissionAmp θ η eps k n)
    (dipoleArrayReflectionAmp θ η eps k n)
    eps k n (dipoleArrayScatteringWavefunction u eps k n)
  rw [hasDipoleArrayLeftAsymptotics_iff]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · change dipolePiecewiseSelect (arrayPW u eps k n) (arrayBasis u eps k n) eps n x = _
    rw [dipolePiecewiseSelect_of_lt _ _ heps0 n hx]
    dsimp [arrayPW, θ, η]
    simp
  · change dipolePiecewiseSelect (arrayPW u eps k n) (arrayBasis u eps k n) eps n x = _
    rw [dipolePiecewiseSelect_of_right _ _ heps0 n hx]
    dsimp [arrayPW]
    rw [dipoleArrayTransmissionAmp_def, dipoleArrayReflectionAmp_def]
    have hsu : InSU11 (arrayDipoleTransferMatrix θ η eps k n) :=
      arrayDipoleTransferMatrix_inSU11 h.resonanceContrast_ne_zero η eps k n
    have hdet :
        arrayDipoleTransferMatrix θ η eps k n 0 0 * arrayDipoleTransferMatrix θ η eps k n 1 1 -
          arrayDipoleTransferMatrix θ η eps k n 0 1 *
            arrayDipoleTransferMatrix θ η eps k n 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hsu.det_eq_one
    have h11_ne : arrayDipoleTransferMatrix θ η eps k n 1 1 ≠ 0 := hsu.entry11_ne_zero
    have hα₁ :
        arrayDipoleTransferMatrix θ η eps k n 0 0 +
          arrayDipoleTransferMatrix θ η eps k n 0 1 *
            -(arrayDipoleTransferMatrix θ η eps k n 1 0 /
              arrayDipoleTransferMatrix θ η eps k n 1 1) =
        (arrayDipoleTransferMatrix θ η eps k n 1 1)⁻¹ := by
      field_simp [h11_ne]
      linear_combination hdet
    have hα₂ :
        arrayDipoleTransferMatrix θ η eps k n 1 0 +
          arrayDipoleTransferMatrix θ η eps k n 1 1 *
            -(arrayDipoleTransferMatrix θ η eps k n 1 0 /
              arrayDipoleTransferMatrix θ η eps k n 1 1) = 0 := by
      field_simp [h11_ne]
      ring
    exact (congrArg₂ (· + ·)
      (congrArg (· * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) hα₁)
      (congrArg (· * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))) hα₂)).trans
      (by simp only [zero_mul, add_zero])

/-- **Theorem 6 (explicit piecewise wavefunction form)**: for any zero-energy resonant pair
$(V, u)$, $n \ge 1$, and $k \in \mathbb{R}$, the transmission probability
$|t_{n,\varepsilon}(V; k)|^2$ of `dipoleArrayScatteringWavefunction` converges
as $\varepsilon \to 0^+$ to $T_n(\theta, k)$ (`main.tex:974-1003`, eq. `(5.13)`). -/
theorem thm6_dipoleArrayWavefunction_transmissionProb_tendsto
    {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u) {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    Tendsto
      (fun eps => Complex.normSq
        (dipoleArrayTransmissionAmp (resonanceContrast u) (dipoleEta u) eps k n))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (transmissionProb (resonanceContrast u) k n)) :=
  thm6_dipoleArray_transmissionProb_tendsto h.resonanceContrast_ne_zero (dipoleEta u) hn k

end Papers.arxiv_2503_23837
