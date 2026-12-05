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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_23837.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scattering from Locally Periodic Smooth Resonant Potentials

Formalization of Section 5 of Golovaty, Hryniv, and Lavrynenko,
establishing the existence of smooth compactly supported resonant potentials with prescribed
zero-energy contrast $\theta > 0$, deriving the transfer matrix $M_\varepsilon(V; x_0, k)$ of a
scaled localized dipole, proving convergence of the $n$-dipole transmission probability
$T_{n,\varepsilon}(V; k)$ to $T_n(\theta, k)$ as $\varepsilon \to 0^+$, and verifying the
explicit resonant potential family $V_\theta, u_\theta$. All results are proved under standard
Lean axioms.

## Main declarations

- `IsZeroEnergyResonant`, `resonanceContrast`, `dipoleEta`: zero-energy resonance with
  half-bound state $u$, contrast $\theta = u(1)/u(-1)$, and parameter
  $\eta = u(1)^2 \int_{-1}^1 u(x)^{-2}\,dx$.
- `lemma1_exists_resonant_potential`: construction of smooth compactly supported resonant
  potentials $V \in C^\infty_c(\mathbb{R})$ for every $\theta > 0$.
- `singleDipoleTransferMatrix`, `dipoleSecondSolution`, `thm5_singleDipole_transferMatrix`:
  single-dipole transfer matrix $M_\varepsilon(V; x_0, k)$ via $C^1$ matching at
  $x_0 \pm \varepsilon$.
- `arrayDipoleTransferMatrix`, `dipoleArrayTransmissionProb`,
  `thm6_dipoleArray_transmissionProb_tendsto`: $SU(1,1)$ invariance, norm approximation
  $\|M_{n,\varepsilon}(V; k) - M_n(\theta, k)\| = O(n|k|\varepsilon)$, and convergence
  $T_{n,\varepsilon}(V; k) \to T_n(\theta, k)$ as $\varepsilon \to 0^+$.
- `explicitHalfBoundState`, `explicitResonantPotential`,
  `explicitPotential_isZeroEnergyResonant`: explicit polynomial-rational resonant family
  $(V_\theta, u_\theta)$ for all $\theta > 0$.
- `nodalHalfBoundState`, `nodalPotential`, `nodalHalfBound_breaks_secondSolution_integral`:
  compactly supported $C^1$ resonant counterexample with an interior node at $x = 0$ where
  $u(t)^{-2}$ is not integrable on $[-1, 1]$.

## Source correspondence

- `main.tex`, Section 2 (`\label{Theta}`, eq. `(2.2)`) and
  Section 5 (`\label{sec:example}`, Lemma 1 `\label{UforGivenTheta}`, Theorem 5
  `\label{thm:TransMatrixV}`, Theorem 6 `\label{PotentialVeps}`, and eqs. `(5.1)`–`(5.15)`).
-/

public section

namespace Papers.arxiv_2503_23837

open Complex Filter MeasureTheory Topology
open scoped ContDiff

private lemma ite_true_eq {α : Type*} (p : Prop) [Decidable p] (a b : α) (hp : p) :
    (if p then a else b) = a :=
  ite_eq_left_iff.mpr fun hnp => False.elim (hnp hp)

private lemma ite_false_eq {α : Type*} (p : Prop) [Decidable p] (a b : α) (hnp : ¬ p) :
    (if p then a else b) = b :=
  ite_eq_right_iff.mpr fun hp => False.elim (hnp hp)

/-! ### Zero-energy resonance definitions (Sections 2 and 5) -/

/-- A compactly supported potential $V \in L^1(\mathbb{R})$ with $\mathrm{supp}\, V \subseteq
[-1, 1]$ has a zero-energy resonance with half-bound state $u \in C^1(\mathbb{R})$ if $u$ is
constant outside $[-1, 1]$, nonvanishing on $\mathbb{R}$, and satisfies $-u'' + V u = 0$
classically on $\mathbb{R} \setminus \{-1, 1\}$ (`main.tex`, lines 166–169, 815–849). -/
def IsZeroEnergyResonant (V u : ℝ → ℝ) : Prop :=
  Function.support V ⊆ Set.Icc (-1) 1 ∧
  MeasureTheory.Integrable V MeasureTheory.volume ∧
  ContDiff ℝ 1 u ∧
  (∀ x : ℝ, x < -1 → u x = u (-1)) ∧
  (∀ x : ℝ, 1 < x → u x = u 1) ∧
  u (-1) ≠ 0 ∧
  u 1 ≠ 0 ∧
  (∀ x ∈ Set.Icc (-1 : ℝ) 1, u x ≠ 0) ∧
  ∀ x : ℝ, x ≠ -1 → x ≠ 1 → HasDerivAt (deriv u) (V x * u x) x

theorem isZeroEnergyResonant_iff {V u : ℝ → ℝ} :
    IsZeroEnergyResonant V u ↔
      Function.support V ⊆ Set.Icc (-1) 1 ∧
      MeasureTheory.Integrable V MeasureTheory.volume ∧
      ContDiff ℝ 1 u ∧
      (∀ x : ℝ, x < -1 → u x = u (-1)) ∧
      (∀ x : ℝ, 1 < x → u x = u 1) ∧
      u (-1) ≠ 0 ∧
      u 1 ≠ 0 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, u x ≠ 0) ∧
      ∀ x : ℝ, x ≠ -1 → x ≠ 1 → HasDerivAt (deriv u) (V x * u x) x :=
  Iff.rfl

/-- Contrast parameter $\theta = u(+\infty)/u(-\infty) = u(1)/u(-1)$ associated to a half-bound
state $u$ (`main.tex`, eqs. `(2.2)`, `(5.4)`). -/
@[expose] noncomputable def resonanceContrast (u : ℝ → ℝ) : ℝ :=
  u 1 / u (-1)

theorem resonanceContrast_def :
    resonanceContrast = fun u : ℝ → ℝ => u 1 / u (-1) :=
  rfl

@[simp]
theorem resonanceContrast_apply (u : ℝ → ℝ) :
    resonanceContrast u = u 1 / u (-1) :=
  rfl

/-- Auxiliary dipole parameter $\eta = u(1)^2 \int_{-1}^1 u(x)^{-2}\,dx$, equal to
$\theta^2 \int_{-1}^1 u(x)^{-2}\,dx$ when $u(-1) = 1$ (`main.tex`, eq. `(5.4)`). -/
@[expose] noncomputable def dipoleEta (u : ℝ → ℝ) : ℝ :=
  u 1 ^ 2 * ∫ x in (-1 : ℝ)..1, (u x)⁻¹ ^ 2

theorem dipoleEta_def :
    dipoleEta = fun u : ℝ → ℝ => u 1 ^ 2 * ∫ x in (-1 : ℝ)..1, (u x)⁻¹ ^ 2 :=
  rfl

@[simp]
theorem dipoleEta_apply (u : ℝ → ℝ) :
    dipoleEta u = u 1 ^ 2 * ∫ x in (-1 : ℝ)..1, (u x)⁻¹ ^ 2 :=
  rfl

theorem IsZeroEnergyResonant.ne_zero {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u) (x : ℝ) :
    u x ≠ 0 := by
  rcases h with ⟨_, _, _, hleft, hright, hm1, hp1, hmid, _⟩
  by_cases hx1 : x < -1
  · rw [hleft x hx1]; exact hm1
  · by_cases hx2 : 1 < x
    · rw [hright x hx2]; exact hp1
    · exact hmid x ⟨not_lt.mp hx1, not_lt.mp hx2⟩

theorem IsZeroEnergyResonant.resonanceContrast_ne_zero {V u : ℝ → ℝ}
    (h : IsZeroEnergyResonant V u) :
    resonanceContrast u ≠ 0 := by
  rcases h with ⟨_, _, _, _, _, hm1, hp1, _, _⟩
  exact div_ne_zero hp1 hm1

/-! ### Lemma 1: Smooth compactly supported resonant potentials -/

/-- **Lemma 1** (`\label{UforGivenTheta}`, `main.tex:815-831`): for every $\theta > 0$, the smooth
function $u(x) = 1 + (\theta - 1)\,\mathrm{smoothTransition}((x+1)/2)$ and
$V(x) = u''(x)/u(x)$ satisfy $u, V \in C^\infty(\mathbb{R})$, $V$ has a zero-energy resonance
with half-bound state $u$, and $u(1)/u(-1) = \theta$. -/
theorem lemma1_exists_resonant_potential {θ : ℝ} (hθ : 0 < θ) :
    let u : ℝ → ℝ := fun x => 1 + (θ - 1) * Real.smoothTransition ((x + 1) / 2)
    let V : ℝ → ℝ := fun x => deriv (deriv u) x / u x
    ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ V ∧ IsZeroEnergyResonant V u ∧ resonanceContrast u = θ := by
  intro u V
  have hu_smooth : ContDiff ℝ ∞ u :=
    contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)))
  have hu_pos : ∀ x : ℝ, 0 < u x := by
    intro x
    set s : ℝ := Real.smoothTransition ((x + 1) / 2)
    have h0 : 0 ≤ s := Real.smoothTransition.nonneg _
    have h1 : s ≤ 1 := Real.smoothTransition.le_one _
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr h1
    have hdecomp : u x = (1 - s) + θ * s := by dsimp [u]; ring
    rw [hdecomp]
    by_cases hs : s = 0
    · rw [hs]; linarith
    · have hs_pos : 0 < s := lt_of_le_of_ne h0 (Ne.symm hs)
      have hprod : 0 < θ * s := mul_pos hθ hs_pos
      linarith
  have hu_ne : ∀ x : ℝ, u x ≠ 0 := fun x => (hu_pos x).ne'
  have hdu_smooth : ContDiff ℝ ∞ (deriv u) := (contDiff_infty_iff_deriv.mp hu_smooth).2
  have hd2u_smooth : ContDiff ℝ ∞ (deriv (deriv u)) := (contDiff_infty_iff_deriv.mp hdu_smooth).2
  have hV_smooth : ContDiff ℝ ∞ V := hd2u_smooth.div hu_smooth hu_ne
  have hu_le_m1 : ∀ x : ℝ, x ≤ -1 → u x = 1 := by
    intro x hx
    simp [u, Real.smoothTransition.zero_of_nonpos (by linarith : (x + 1) / 2 ≤ 0)]
  have hu_ge_1 : ∀ x : ℝ, 1 ≤ x → u x = θ := by
    intro x hx
    simp [u, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (x + 1) / 2)]
  have hsupp : Function.support V ⊆ Set.Icc (-1) 1 := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hx_not
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx_not
    have hd2_zero : deriv (deriv u) x = 0 := by
      rcases hx_not with hlt | hgt
      · have heq : u =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
          Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun y hy => hu_le_m1 y (le_of_lt hy)
        have hdeq : deriv u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [heq.deriv] with y hy; rw [hy, deriv_const']
        rw [hdeq.deriv_eq, deriv_const']
      · have heq : u =ᶠ[𝓝 x] fun _ => θ :=
          Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun y hy => hu_ge_1 y (le_of_lt hy)
        have hdeq : deriv u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [heq.deriv] with y hy; rw [hy, deriv_const']
        rw [hdeq.deriv_eq, deriv_const']
    exact hx (by simp [V, hd2_zero])
  have hint : Integrable V volume :=
    hV_smooth.continuous.integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsupp isClosed_Icc))
  have h1_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  refine ⟨hu_smooth, hV_smooth, ⟨hsupp, hint, ContDiff.of_le hu_smooth h1_le_infty,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx; rw [hu_le_m1 x (le_of_lt hx), hu_le_m1 (-1) le_rfl]
  · intro x hx; rw [hu_ge_1 x (le_of_lt hx), hu_ge_1 1 le_rfl]
  · rw [hu_le_m1 (-1) le_rfl]; exact one_ne_zero
  · rw [hu_ge_1 1 le_rfl]; exact hθ.ne'
  · intro x _; exact hu_ne x
  · intro x _ _
    have hdiff : DifferentiableAt ℝ (deriv u) x :=
      (ContDiff.of_le hdu_smooth h1_le_infty).differentiable one_ne_zero x
    rw [div_mul_cancel₀ _ (hu_ne x)]
    exact hdiff.hasDerivAt
  · simp [resonanceContrast, hu_le_m1 (-1) le_rfl, hu_ge_1 1 le_rfl]

/-! ### Theorem 5: Single-dipole transfer matrix -/

/-- Single-dipole transfer matrix $M_\varepsilon(V; x_0, k)$ (`main.tex`, eq. `(5.4)`):
$$M_\varepsilon(V; x_0, k) = \frac{1}{2\theta}
\begin{bmatrix}
(\theta^2 + 1 + i\varepsilon k \eta) e^{-2i\varepsilon k} &
(\theta^2 - 1 - i\varepsilon k \eta) e^{-2ikx_0} \\
(\theta^2 - 1 + i\varepsilon k \eta) e^{2ikx_0} &
(\theta^2 + 1 - i\varepsilon k \eta) e^{2i\varepsilon k}
\end{bmatrix}.$$ -/
@[expose] noncomputable def singleDipoleTransferMatrix
    (θ η eps x₀ k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    let c : ℂ := ((1 / (2 * θ) : ℝ) : ℂ)
    let s : ℂ := Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)
    match i, j with
    | 0, 0 => c * (((θ ^ 2 + 1 : ℝ) : ℂ) + s) * Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ))
    | 0, 1 => c * (((θ ^ 2 - 1 : ℝ) : ℂ) - s) * Complex.exp (-2 * Complex.I * (k : ℂ) * (x₀ : ℂ))
    | 1, 0 => c * (((θ ^ 2 - 1 : ℝ) : ℂ) + s) * Complex.exp (2 * Complex.I * (k : ℂ) * (x₀ : ℂ))
    | 1, 1 => c * (((θ ^ 2 + 1 : ℝ) : ℂ) - s) * Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ))

theorem singleDipoleTransferMatrix_def (θ η eps x₀ k : ℝ) :
    singleDipoleTransferMatrix θ η eps x₀ k =
      Matrix.of fun i j =>
        let c : ℂ := ((1 / (2 * θ) : ℝ) : ℂ)
        let s : ℂ := Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)
        match i, j with
        | 0, 0 =>
            c * (((θ ^ 2 + 1 : ℝ) : ℂ) + s) * Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ))
        | 0, 1 =>
            c * (((θ ^ 2 - 1 : ℝ) : ℂ) - s) * Complex.exp (-2 * Complex.I * (k : ℂ) * (x₀ : ℂ))
        | 1, 0 =>
            c * (((θ ^ 2 - 1 : ℝ) : ℂ) + s) * Complex.exp (2 * Complex.I * (k : ℂ) * (x₀ : ℂ))
        | 1, 1 =>
            c * (((θ ^ 2 + 1 : ℝ) : ℂ) - s) * Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ)) :=
  rfl

@[simp]
theorem singleDipoleTransferMatrix_apply_00 (θ η eps x₀ k : ℝ) :
    singleDipoleTransferMatrix θ η eps x₀ k 0 0 =
      ((1 / (2 * θ) : ℝ) : ℂ) *
        (((θ ^ 2 + 1 : ℝ) : ℂ) + Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) *
        Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ)) :=
  rfl

@[simp]
theorem singleDipoleTransferMatrix_apply_01 (θ η eps x₀ k : ℝ) :
    singleDipoleTransferMatrix θ η eps x₀ k 0 1 =
      ((1 / (2 * θ) : ℝ) : ℂ) *
        (((θ ^ 2 - 1 : ℝ) : ℂ) - Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) *
        Complex.exp (-2 * Complex.I * (k : ℂ) * (x₀ : ℂ)) :=
  rfl

@[simp]
theorem singleDipoleTransferMatrix_apply_10 (θ η eps x₀ k : ℝ) :
    singleDipoleTransferMatrix θ η eps x₀ k 1 0 =
      ((1 / (2 * θ) : ℝ) : ℂ) *
        (((θ ^ 2 - 1 : ℝ) : ℂ) + Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) *
        Complex.exp (2 * Complex.I * (k : ℂ) * (x₀ : ℂ)) :=
  rfl

@[simp]
theorem singleDipoleTransferMatrix_apply_11 (θ η eps x₀ k : ℝ) :
    singleDipoleTransferMatrix θ η eps x₀ k 1 1 =
      ((1 / (2 * θ) : ℝ) : ℂ) *
        (((θ ^ 2 + 1 : ℝ) : ℂ) - Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) *
        Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ)) :=
  rfl

@[simp]
theorem singleDipoleTransferMatrix_zero_eps (θ η x₀ k : ℝ) :
    singleDipoleTransferMatrix θ η 0 x₀ k = singleTransferMatrix θ (k * x₀) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, singleDipoleTransferMatrix_apply_00,
      singleDipoleTransferMatrix_apply_01, singleDipoleTransferMatrix_apply_10,
      singleDipoleTransferMatrix_apply_11, singleTransferMatrix_apply_00,
      singleTransferMatrix_apply_01, singleTransferMatrix_apply_10,
      singleTransferMatrix_apply_11, Complex.ofReal_zero, mul_zero, zero_mul,
      add_zero, sub_zero, Complex.exp_zero, mul_one, Complex.ofReal_mul]
  · congr 2; ring
  · congr 2; ring

/-- Linearly independent second zero-energy solution
$v(x) = u(x) \int_{-1}^x u(t)^{-2}\,dt$ (`main.tex`, eq. `(5.6)`). -/
@[expose] noncomputable def dipoleSecondSolution (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x * ∫ t in (-1 : ℝ)..x, (u t)⁻¹ ^ 2

theorem dipoleSecondSolution_def :
    dipoleSecondSolution = fun (u : ℝ → ℝ) (x : ℝ) => u x * ∫ t in (-1 : ℝ)..x, (u t)⁻¹ ^ 2 :=
  rfl

@[simp]
theorem dipoleSecondSolution_apply (u : ℝ → ℝ) (x : ℝ) :
    dipoleSecondSolution u x = u x * ∫ t in (-1 : ℝ)..x, (u t)⁻¹ ^ 2 :=
  rfl

private lemma deriv_u_at_neg_one {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u) :
    deriv u (-1 : ℝ) = 0 := by
  rcases h with ⟨_, _, huC1, hleft, _, _, _, _, _⟩
  have hcont : Continuous (deriv u) := huC1.continuous_deriv le_rfl
  have heq : deriv u =ᶠ[𝓝[<] (-1 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : x < -1)
    have hloc : u =ᶠ[𝓝 x] fun _ => u (-1) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun y hy => hleft y hy
    rw [hloc.deriv_eq, deriv_const']
  exact tendsto_nhds_unique
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' heq.symm)

private lemma deriv_u_at_one {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u) :
    deriv u (1 : ℝ) = 0 := by
  rcases h with ⟨_, _, huC1, _, hright, _, _, _, _⟩
  have hcont : Continuous (deriv u) := huC1.continuous_deriv le_rfl
  have heq : deriv u =ᶠ[𝓝[>] (1 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 1 < x)
    have hloc : u =ᶠ[𝓝 x] fun _ => u 1 :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun y hy => hright y hy
    rw [hloc.deriv_eq, deriv_const']
  exact tendsto_nhds_unique
    (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' heq.symm)

/-- Derivative and endpoint values of $v(x) = u(x)\int_{-1}^x u(t)^{-2}\,dt$ at $x = \pm 1$
(`main.tex`, eq. `(5.7)`). -/
theorem dipoleSecondSolution_hasDerivAt {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u) (x : ℝ) :
    HasDerivAt (dipoleSecondSolution u)
      (deriv u x * (∫ t in (-1 : ℝ)..x, (u t)⁻¹ ^ 2) + (u x)⁻¹) x := by
  have hu_ne : ∀ t : ℝ, u t ≠ 0 := h.ne_zero
  have hu_cont : Continuous u := h.2.2.1.continuous
  have hinv_cont : Continuous (fun t : ℝ => (u t)⁻¹ ^ 2) := (hu_cont.inv₀ hu_ne).pow 2
  have hint_deriv : HasDerivAt (fun s => ∫ t in (-1 : ℝ)..s, (u t)⁻¹ ^ 2) ((u x)⁻¹ ^ 2) x :=
    intervalIntegral.integral_hasDerivAt_right (hinv_cont.intervalIntegrable _ _)
      (hinv_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hinv_cont.continuousAt
  have hu_deriv : HasDerivAt u (deriv u x) x :=
    (h.2.2.1.differentiable one_ne_zero x).hasDerivAt
  have hmul := hu_deriv.mul hint_deriv
  have hsimpl : deriv u x * (∫ t in (-1 : ℝ)..x, (u t)⁻¹ ^ 2) + u x * (u x)⁻¹ ^ 2 =
      deriv u x * (∫ t in (-1 : ℝ)..x, (u t)⁻¹ ^ 2) + (u x)⁻¹ := by
    have hux : u x ≠ 0 := hu_ne x
    field_simp [hux]
  rw [hsimpl] at hmul
  exact hmul

theorem dipoleSecondSolution_endpoints {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u) :
    dipoleSecondSolution u (-1 : ℝ) = 0 ∧
    deriv (dipoleSecondSolution u) (-1 : ℝ) = (u (-1))⁻¹ ∧
    dipoleSecondSolution u (1 : ℝ) = u 1 * ∫ t in (-1 : ℝ)..1, (u t)⁻¹ ^ 2 ∧
    deriv (dipoleSecondSolution u) (1 : ℝ) = (u 1)⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dipoleSecondSolution]
  · rw [(dipoleSecondSolution_hasDerivAt h (-1 : ℝ)).deriv, deriv_u_at_neg_one h,
      zero_mul, zero_add]
  · rfl
  · rw [(dipoleSecondSolution_hasDerivAt h (1 : ℝ)).deriv, deriv_u_at_one h,
      zero_mul, zero_add]

/-- **Theorem 5** (`\label{thm:TransMatrixV}`, `main.tex:840-948`): for a zero-energy resonant
potential $V$ supported in $[-1, 1]$ with half-bound state $u$, $\varepsilon > 0$, $k \neq 0$,
and $x_0 \in \mathbb{R}$, the $C^1$ interface matching conditions at $x = x_0 - \varepsilon$ and
$x = x_0 + \varepsilon$ (`eqs. (5.8)–(5.11)`) hold for incoming amplitudes $(\alpha_1, \alpha_2)$,
interior coefficients $(c_1, c_2)$, and outgoing amplitudes $(\beta_1, \beta_2)$ if and only if
$\vec{\beta} = M_\varepsilon(V; x_0, k)\vec{\alpha}$ and $(c_1, c_2)$ take their uniquely
determined values. -/
theorem thm5_singleDipole_transferMatrix {V u : ℝ → ℝ} (h : IsZeroEnergyResonant V u)
    {eps x₀ k : ℝ} (heps : 0 < eps) (hk : k ≠ 0) (α₁ α₂ c₁ c₂ β₁ β₂ : ℂ) :
    let v : ℝ → ℝ := dipoleSecondSolution u
    let θ := resonanceContrast u
    let η := dipoleEta u
    (α₁ * Complex.exp (Complex.I * k * (x₀ - eps)) +
          α₂ * Complex.exp (-Complex.I * k * (x₀ - eps)) =
        c₁ * (u (-1) : ℂ) + c₂ * (v (-1 : ℝ) : ℂ) ∧
      Complex.I * k *
          (α₁ * Complex.exp (Complex.I * k * (x₀ - eps)) -
            α₂ * Complex.exp (-Complex.I * k * (x₀ - eps))) =
        ((eps⁻¹ : ℝ) : ℂ) * ((deriv u (-1 : ℝ) : ℝ) : ℂ) * c₁ +
          ((eps⁻¹ : ℝ) : ℂ) * ((deriv v (-1 : ℝ) : ℝ) : ℂ) * c₂ ∧
      c₁ * (u 1 : ℂ) + c₂ * (v (1 : ℝ) : ℂ) =
        β₁ * Complex.exp (Complex.I * k * (x₀ + eps)) +
          β₂ * Complex.exp (-Complex.I * k * (x₀ + eps)) ∧
      ((eps⁻¹ : ℝ) : ℂ) * ((deriv u (1 : ℝ) : ℝ) : ℂ) * c₁ +
          ((eps⁻¹ : ℝ) : ℂ) * ((deriv v (1 : ℝ) : ℝ) : ℂ) * c₂ =
        Complex.I * k *
          (β₁ * Complex.exp (Complex.I * k * (x₀ + eps)) -
            β₂ * Complex.exp (-Complex.I * k * (x₀ + eps)))) ↔
      ((β₁ = singleDipoleTransferMatrix θ η eps x₀ k 0 0 * α₁ +
            singleDipoleTransferMatrix θ η eps x₀ k 0 1 * α₂ ∧
        β₂ = singleDipoleTransferMatrix θ η eps x₀ k 1 0 * α₁ +
            singleDipoleTransferMatrix θ η eps x₀ k 1 1 * α₂) ∧
       c₁ = ((u (-1))⁻¹ : ℂ) *
          (α₁ * Complex.exp (Complex.I * k * (x₀ - eps)) +
            α₂ * Complex.exp (-Complex.I * k * (x₀ - eps))) ∧
       c₂ = Complex.I * (eps : ℂ) * (k : ℂ) * (u (-1) : ℂ) *
          (α₁ * Complex.exp (Complex.I * k * (x₀ - eps)) -
            α₂ * Complex.exp (-Complex.I * k * (x₀ - eps)))) := by
  intro v θ η
  obtain ⟨hv_m1, hdv_m1, hv_1, hdv_1⟩ := dipoleSecondSolution_endpoints h
  have hdu_m1 : deriv u (-1 : ℝ) = 0 := deriv_u_at_neg_one h
  have hdu_1 : deriv u (1 : ℝ) = 0 := deriv_u_at_one h
  have hum1_ne : (u (-1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.2.2.2.2.2.1
  have hu1_ne : (u 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.2.2.2.2.2.2.1
  have hepsC : (eps : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr heps.ne'
  have hik : Complex.I * (k : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)
  have hv_m1' : v (-1 : ℝ) = 0 := hv_m1
  have hdv_m1' : deriv v (-1 : ℝ) = (u (-1))⁻¹ := hdv_m1
  have hv_1' : v (1 : ℝ) = u 1 * ∫ t in (-1 : ℝ)..1, (u t)⁻¹ ^ 2 := hv_1
  have hdv_1' : deriv v (1 : ℝ) = (u 1)⁻¹ := hdv_1
  rw [hv_m1', hdv_m1', hv_1', hdv_1', hdu_m1, hdu_1]
  dsimp [θ, η]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_inv, mul_zero,
    zero_mul, add_zero, zero_add]
  set EmP : ℂ := Complex.exp (Complex.I * (k : ℂ) * ((x₀ : ℂ) - (eps : ℂ)))
  set EmM : ℂ := Complex.exp (-Complex.I * (k : ℂ) * ((x₀ : ℂ) - (eps : ℂ)))
  set EpP : ℂ := Complex.exp (Complex.I * (k : ℂ) * ((x₀ : ℂ) + (eps : ℂ)))
  set EpM : ℂ := Complex.exp (-Complex.I * (k : ℂ) * ((x₀ : ℂ) + (eps : ℂ)))
  have hEpP_ne : EpP ≠ 0 := Complex.exp_ne_zero _
  have hEpM_ne : EpM ≠ 0 := Complex.exp_ne_zero _
  have hexp_1 : Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ)) * EpP = EmP := by
    dsimp [EpP, EmP]; rw [← Complex.exp_add]; congr 1; ring
  have hexp_2 : Complex.exp (-2 * Complex.I * (k : ℂ) * (x₀ : ℂ)) * EpP = EmM := by
    dsimp [EpP, EmM]; rw [← Complex.exp_add]; congr 1; ring
  have hexp_3 : Complex.exp (2 * Complex.I * (k : ℂ) * (x₀ : ℂ)) * EpM = EmP := by
    dsimp [EpM, EmP]; rw [← Complex.exp_add]; congr 1; ring
  have hexp_4 : Complex.exp (2 * Complex.I * (eps : ℂ) * (k : ℂ)) * EpM = EmM := by
    dsimp [EpM, EmM]; rw [← Complex.exp_add]; congr 1; ring
  set Ival : ℂ := ((∫ t in (-1 : ℝ)..1, (u t)⁻¹ ^ 2 : ℝ) : ℂ)
  constructor
  · rintro ⟨hm1, hm2, hp1, hp2⟩
    have hc1 : c₁ = (u (-1) : ℂ)⁻¹ * (α₁ * EmP + α₂ * EmM) := by
      apply mul_right_cancel₀ hum1_ne
      rw [← hm1]; field_simp [hum1_ne]
    have hc2 : c₂ = Complex.I * (eps : ℂ) * (k : ℂ) * (u (-1) : ℂ) * (α₁ * EmP - α₂ * EmM) := by
      apply mul_right_cancel₀ (mul_ne_zero (inv_ne_zero hepsC) (inv_ne_zero hum1_ne))
      calc
        c₂ * ((eps : ℂ)⁻¹ * (u (-1) : ℂ)⁻¹)
            = (eps : ℂ)⁻¹ * (u (-1) : ℂ)⁻¹ * c₂ := by ring
        _ = Complex.I * (k : ℂ) * (α₁ * EmP - α₂ * EmM) := hm2.symm
        _ = _ := by field_simp [hepsC, hum1_ne]
    rw [hc1, hc2] at hp1
    rw [hc2] at hp2
    have hp1' :
        β₁ * EpP + β₂ * EpM =
          ((u 1 : ℂ) / (u (-1) : ℂ)) * (α₁ * EmP + α₂ * EmM) +
            Complex.I * (eps : ℂ) * (k : ℂ) * (u 1 : ℂ) * (u (-1) : ℂ) * Ival *
              (α₁ * EmP - α₂ * EmM) := by
      rw [← hp1]; field_simp [hum1_ne]
    have hp2' :
        β₁ * EpP - β₂ * EpM =
          ((u (-1) : ℂ) / (u 1 : ℂ)) * (α₁ * EmP - α₂ * EmM) := by
      apply mul_left_cancel₀ hik
      rw [← hp2]; field_simp [hepsC, hu1_ne]
    refine ⟨⟨?_, ?_⟩, hc1, hc2⟩
    · apply mul_right_cancel₀ (mul_ne_zero (two_ne_zero' ℂ) hEpP_ne)
      have hsum :
          2 * (β₁ * EpP) =
            (((u 1 : ℂ) / (u (-1) : ℂ)) + ((u (-1) : ℂ) / (u 1 : ℂ)) +
              Complex.I * (eps : ℂ) * (k : ℂ) * (u 1 : ℂ) * (u (-1) : ℂ) * Ival) *
              (α₁ * EmP) +
            (((u 1 : ℂ) / (u (-1) : ℂ)) - ((u (-1) : ℂ) / (u 1 : ℂ)) -
              Complex.I * (eps : ℂ) * (k : ℂ) * (u 1 : ℂ) * (u (-1) : ℂ) * Ival) *
              (α₂ * EmM) := by
        linear_combination hp1' + hp2'
      calc
        β₁ * (2 * EpP) = 2 * (β₁ * EpP) := by ring
        _ = _ := by rw [hsum, ← hexp_1, ← hexp_2]; field_simp [hum1_ne, hu1_ne]
    · apply mul_right_cancel₀ (mul_ne_zero (two_ne_zero' ℂ) hEpM_ne)
      have hdiff :
          2 * (β₂ * EpM) =
            (((u 1 : ℂ) / (u (-1) : ℂ)) - ((u (-1) : ℂ) / (u 1 : ℂ)) +
              Complex.I * (eps : ℂ) * (k : ℂ) * (u 1 : ℂ) * (u (-1) : ℂ) * Ival) *
              (α₁ * EmP) +
            (((u 1 : ℂ) / (u (-1) : ℂ)) + ((u (-1) : ℂ) / (u 1 : ℂ)) -
              Complex.I * (eps : ℂ) * (k : ℂ) * (u 1 : ℂ) * (u (-1) : ℂ) * Ival) *
              (α₂ * EmM) := by
        linear_combination hp1' - hp2'
      calc
        β₂ * (2 * EpM) = 2 * (β₂ * EpM) := by ring
        _ = _ := by rw [hdiff, ← hexp_3, ← hexp_4]; field_simp [hum1_ne, hu1_ne]
  · rintro ⟨⟨hβ1, hβ2⟩, hc1, hc2⟩
    have hβ1P :
        β₁ * EpP =
          1 / (2 * ((u 1 : ℂ) / (u (-1) : ℂ))) *
            (((u 1 : ℂ) / (u (-1) : ℂ)) ^ 2 + 1 +
              Complex.I * (eps : ℂ) * (k : ℂ) * ((u 1 : ℂ) ^ 2 * Ival)) *
            α₁ * EmP +
          1 / (2 * ((u 1 : ℂ) / (u (-1) : ℂ))) *
            (((u 1 : ℂ) / (u (-1) : ℂ)) ^ 2 - 1 -
              Complex.I * (eps : ℂ) * (k : ℂ) * ((u 1 : ℂ) ^ 2 * Ival)) *
            α₂ * EmM := by
      rw [hβ1]
      linear_combination
        1 / (2 * ((u 1 : ℂ) / (u (-1) : ℂ))) *
          (((u 1 : ℂ) / (u (-1) : ℂ)) ^ 2 + 1 +
            Complex.I * (eps : ℂ) * (k : ℂ) * ((u 1 : ℂ) ^ 2 * Ival)) * α₁ * hexp_1 +
        1 / (2 * ((u 1 : ℂ) / (u (-1) : ℂ))) *
          (((u 1 : ℂ) / (u (-1) : ℂ)) ^ 2 - 1 -
            Complex.I * (eps : ℂ) * (k : ℂ) * ((u 1 : ℂ) ^ 2 * Ival)) * α₂ * hexp_2
    have hβ2M :
        β₂ * EpM =
          1 / (2 * ((u 1 : ℂ) / (u (-1) : ℂ))) *
            (((u 1 : ℂ) / (u (-1) : ℂ)) ^ 2 - 1 +
              Complex.I * (eps : ℂ) * (k : ℂ) * ((u 1 : ℂ) ^ 2 * Ival)) *
            α₁ * EmP +
          1 / (2 * ((u 1 : ℂ) / (u (-1) : ℂ))) *
            (((u 1 : ℂ) / (u (-1) : ℂ)) ^ 2 + 1 -
              Complex.I * (eps : ℂ) * (k : ℂ) * ((u 1 : ℂ) ^ 2 * Ival)) *
            α₂ * EmM := by
      rw [hβ2]
      linear_combination
        1 / (2 * ((u 1 : ℂ) / (u (-1) : ℂ))) *
          (((u 1 : ℂ) / (u (-1) : ℂ)) ^ 2 - 1 +
            Complex.I * (eps : ℂ) * (k : ℂ) * ((u 1 : ℂ) ^ 2 * Ival)) * α₁ * hexp_3 +
        1 / (2 * ((u 1 : ℂ) / (u (-1) : ℂ))) *
          (((u 1 : ℂ) / (u (-1) : ℂ)) ^ 2 + 1 -
            Complex.I * (eps : ℂ) * (k : ℂ) * ((u 1 : ℂ) ^ 2 * Ival)) * α₂ * hexp_4
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hc1]; field_simp [hum1_ne]
    · rw [hc2]; field_simp [hepsC, hum1_ne]
    · rw [hc1, hc2, hβ1P, hβ2M]; field_simp [hum1_ne, hu1_ne]; ring
    · rw [hc2, hβ1P, hβ2M]; field_simp [hepsC, hum1_ne, hu1_ne]; ring

/-! ### Theorem 6: Convergence of the $n$-dipole transmission probability -/

/-- $n$-dipole array transfer matrix
$M_{n,\varepsilon}(V; k) = M_\varepsilon(V; n-1, k) \cdots M_\varepsilon(V; 0, k)$
(`main.tex`, eq. `(5.13)`). -/
@[expose] noncomputable def arrayDipoleTransferMatrix
    (θ η eps k : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 => singleDipoleTransferMatrix θ η eps (n : ℝ) k * arrayDipoleTransferMatrix θ η eps k n

@[simp]
theorem arrayDipoleTransferMatrix_zero (θ η eps k : ℝ) :
    arrayDipoleTransferMatrix θ η eps k 0 = 1 :=
  rfl

@[simp]
theorem arrayDipoleTransferMatrix_succ (θ η eps k : ℝ) (n : ℕ) :
    arrayDipoleTransferMatrix θ η eps k (n + 1) =
      singleDipoleTransferMatrix θ η eps (n : ℝ) k * arrayDipoleTransferMatrix θ η eps k n :=
  rfl

theorem arrayDipoleTransferMatrix_one (θ η eps k : ℝ) :
    arrayDipoleTransferMatrix θ η eps k 1 = singleDipoleTransferMatrix θ η eps 0 k := by
  simp

private lemma normSq_exp_I_mul_real (t : ℝ) :
    Complex.normSq (Complex.exp ((t : ℂ) * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem singleDipoleTransferMatrix_inSU11 {θ : ℝ} (hθ : θ ≠ 0) (η eps x₀ k : ℝ) :
    InSU11 (singleDipoleTransferMatrix θ η eps x₀ k) := by
  let z₁ : ℂ := singleDipoleTransferMatrix θ η eps x₀ k 0 0
  let z₂ : ℂ := singleDipoleTransferMatrix θ η eps x₀ k 1 0
  have hz₁ : z₁ = singleDipoleTransferMatrix θ η eps x₀ k 0 0 := rfl
  have hz₂ : z₂ = singleDipoleTransferMatrix θ η eps x₀ k 1 0 := rfl
  have hnorm : Complex.normSq z₁ - Complex.normSq z₂ = 1 := by
    rw [hz₁, hz₂]
    simp only [singleDipoleTransferMatrix_apply_00, singleDipoleTransferMatrix_apply_10,
      Complex.normSq_mul, Complex.normSq_ofReal]
    have hexp1 : Complex.normSq (Complex.exp (-2 * Complex.I * (eps : ℂ) * (k : ℂ))) = 1 := by
      rw [show -2 * Complex.I * (eps : ℂ) * (k : ℂ) = (((-2 * eps * k : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, normSq_exp_I_mul_real]
    have hexp2 : Complex.normSq (Complex.exp (2 * Complex.I * (k : ℂ) * (x₀ : ℂ))) = 1 := by
      rw [show 2 * Complex.I * (k : ℂ) * (x₀ : ℂ) = (((2 * k * x₀ : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, normSq_exp_I_mul_real]
    have hns1 :
        Complex.normSq (((θ ^ 2 + 1 : ℝ) : ℂ) + Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) =
          (θ ^ 2 + 1) ^ 2 + (eps * k * η) ^ 2 := by
      have : ((θ ^ 2 + 1 : ℝ) : ℂ) + Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ) =
          ⟨θ ^ 2 + 1, eps * k * η⟩ := by apply Complex.ext <;> simp [sq]
      rw [this, Complex.normSq_apply]; ring
    have hns2 :
        Complex.normSq (((θ ^ 2 - 1 : ℝ) : ℂ) + Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ)) =
          (θ ^ 2 - 1) ^ 2 + (eps * k * η) ^ 2 := by
      have : ((θ ^ 2 - 1 : ℝ) : ℂ) + Complex.I * (eps : ℂ) * (k : ℂ) * (η : ℂ) =
          ⟨θ ^ 2 - 1, eps * k * η⟩ := by apply Complex.ext <;> simp [sq]
      rw [this, Complex.normSq_apply]; ring
    rw [hexp1, hexp2, hns1, hns2, mul_one, mul_one]; field_simp [hθ]; ring
  have h11 : singleDipoleTransferMatrix θ η eps x₀ k 1 1 = star z₁ := by
    rw [hz₁]
    simp only [singleDipoleTransferMatrix_apply_00, singleDipoleTransferMatrix_apply_11,
      Complex.star_def, map_mul, map_add, map_neg, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_conj]
    ring_nf
  have h01 : singleDipoleTransferMatrix θ η eps x₀ k 0 1 = star z₂ := by
    rw [hz₂]
    simp only [singleDipoleTransferMatrix_apply_01, singleDipoleTransferMatrix_apply_10,
      Complex.star_def, map_mul, map_add, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_conj]
    ring_nf
  exact Iff.mpr inSU11_iff ⟨h11, h01, hnorm⟩

theorem arrayDipoleTransferMatrix_inSU11 {θ : ℝ} (hθ : θ ≠ 0) (η eps k : ℝ) (n : ℕ) :
    InSU11 (arrayDipoleTransferMatrix θ η eps k n) := by
  induction n with
  | zero => exact inSU11_one
  | succ n ih => exact (singleDipoleTransferMatrix_inSU11 hθ η eps (n : ℝ) k).mul ih

/-! ### Nodal half-bound state counterexample (`main.tex:166-169, 840-865`) -/

/-- Piecewise $C^1$ half-bound state $u(x) = \sin(\pi x / 2)$ on $[-1, 1]$, extended by $-1$
for $x < -1$ and $1$ for $x > 1$, with an interior node $u(0) = 0$. -/
@[expose] noncomputable def nodalHalfBoundState (x : ℝ) : ℝ :=
  if x < -1 then -1 else if x ≤ 1 then Real.sin (Real.pi * x / 2) else 1

theorem nodalHalfBoundState_def : nodalHalfBoundState = fun x : ℝ =>
    if x < -1 then -1 else if x ≤ 1 then Real.sin (Real.pi * x / 2) else 1 := rfl

@[simp] theorem nodalHalfBoundState_apply (x : ℝ) : nodalHalfBoundState x =
    if x < -1 then -1 else if x ≤ 1 then Real.sin (Real.pi * x / 2) else 1 := rfl

/-- Constant-well compactly supported potential $V(x) = -(\pi/2)^2 \mathbf{1}_{[-1,1]}(x)$
associated with `nodalHalfBoundState`. -/
@[expose] noncomputable def nodalPotential (x : ℝ) : ℝ :=
  if -1 ≤ x ∧ x ≤ 1 then -(Real.pi / 2) ^ 2 else 0

theorem nodalPotential_def :
    nodalPotential = fun x : ℝ => if -1 ≤ x ∧ x ≤ 1 then -(Real.pi / 2) ^ 2 else 0 := rfl

@[simp] theorem nodalPotential_apply (x : ℝ) :
    nodalPotential x = if -1 ≤ x ∧ x ≤ 1 then -(Real.pi / 2) ^ 2 else 0 := rfl

private noncomputable def nodalHalfBoundStateDeriv (x : ℝ) : ℝ :=
  if -1 ≤ x then (if x ≤ 1 then (Real.pi / 2) * Real.cos (Real.pi * x / 2) else 0) else 0

/-- Counterexample showing why `IsZeroEnergyResonant` must exclude interior nodes on $[-1, 1]$
(`main.tex:166-169, 840-865`): `(nodalPotential, nodalHalfBoundState)` satisfies all other
conditions of `IsZeroEnergyResonant`, yet `nodalHalfBoundState 0 = 0` and $u(t)^{-2}$ is not
interval-integrable on $[-1, 1]$. -/
theorem nodalHalfBound_breaks_secondSolution_integral :
    Function.support nodalPotential ⊆ Set.Icc (-1) 1 ∧
    Integrable nodalPotential volume ∧
    ContDiff ℝ 1 nodalHalfBoundState ∧
    (∀ x : ℝ, x < -1 → nodalHalfBoundState x = nodalHalfBoundState (-1)) ∧
    (∀ x : ℝ, 1 < x → nodalHalfBoundState x = nodalHalfBoundState 1) ∧
    (nodalHalfBoundState (-1) ≠ 0 ∧ nodalHalfBoundState 1 ≠ 0) ∧
    (∀ x : ℝ, x ≠ -1 → x ≠ 1 →
      HasDerivAt (deriv nodalHalfBoundState) (nodalPotential x * nodalHalfBoundState x) x) ∧
    nodalHalfBoundState 0 = 0 ∧
    ¬ IntervalIntegrable (fun t : ℝ => (nodalHalfBoundState t)⁻¹ ^ 2) volume (-1) 1 := by
  have ⟨hu_m1, hu_1, hu_0⟩ : nodalHalfBoundState (-1) = -1 ∧ nodalHalfBoundState 1 = 1 ∧
      nodalHalfBoundState 0 = 0 := ⟨by simp [neg_div], by simp, by simp⟩
  have hu_lt {x : ℝ} (hx : x < -1) : nodalHalfBoundState x = -1 := by simp [hx]
  have hu_gt {x : ℝ} (hx : 1 < x) : nodalHalfBoundState x = 1 := by
    simp [show ¬ x < -1 by linarith, not_le.mpr hx]
  have hu_mid (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
      nodalHalfBoundState x = Real.sin (Real.pi * x / 2) := by
    rw [nodalHalfBoundState_apply, ite_false_eq _ _ _ (not_lt.mpr hx.1), ite_true_eq _ _ _ hx.2]
  have hsupp : Function.support nodalPotential ⊆ Set.Icc (-1) 1 := fun _ hx => by_contra fun h =>
    hx (by rw [nodalPotential_apply, ite_false_eq _ _ _ (mt Set.mem_Icc.mpr h)])
  have hintV : Integrable nodalPotential volume := by
    rw [show nodalPotential = Set.indicator (Set.Icc (-1) 1) (fun _ => -(Real.pi / 2) ^ 2) by
      ext x; by_cases hx : -1 ≤ x ∧ x ≤ 1 <;> simp [hx]]
    exact (integrable_indicator_iff measurableSet_Icc).mpr continuousOn_const.integrableOn_Icc
  have hlin_d (x : ℝ) : HasDerivAt (fun y : ℝ => Real.pi * y / 2) (Real.pi / 2) x := by
    simpa [mul_div_assoc] using ((hasDerivAt_id x).const_mul Real.pi).div_const 2
  have huMid_d (x : ℝ) : HasDerivAt (fun y : ℝ => Real.sin (Real.pi * y / 2))
      ((Real.pi / 2) * Real.cos (Real.pi * x / 2)) x := by simpa [mul_comm] using (hlin_d x).sin
  have huMid'_d (x : ℝ) : HasDerivAt (fun y : ℝ => (Real.pi / 2) * Real.cos (Real.pi * y / 2))
      (-(Real.pi / 2) ^ 2 * Real.sin (Real.pi * x / 2)) x := by
    convert ((hlin_d x).cos.const_mul (Real.pi / 2)) using 1; ring
  have hcos_end : Real.pi / 2 * Real.cos (Real.pi * (-1 : ℝ) / 2) = 0 ∧
      Real.pi / 2 * Real.cos (Real.pi * (1 : ℝ) / 2) = 0 := ⟨by simp [neg_div], by simp⟩
  have hu'_cont : Continuous nodalHalfBoundStateDeriv :=
    Continuous.if_le (Continuous.if_le (by fun_prop) continuous_const continuous_id
      continuous_const fun x hx => by rw [hx, hcos_end.2]) continuous_const continuous_const
      continuous_id fun x hx => by rw [← hx, ite_true_eq _ _ _ (by norm_num), hcos_end.1]
  have hu_hasDeriv : ∀ x : ℝ, HasDerivAt nodalHalfBoundState (nodalHalfBoundStateDeriv x) x := by
    intro x
    by_cases hlt : x < -1
    · rw [nodalHalfBoundStateDeriv, ite_false_eq _ _ _ (not_le.mpr hlt)]
      exact (hasDerivAt_const x (-1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun _ (hy : _ < -1) => hu_lt hy)
    · by_cases hgt : 1 < x
      · rw [nodalHalfBoundStateDeriv, ite_true_eq _ _ _ (by linarith),
          ite_false_eq _ _ _ (not_le.mpr hgt)]
        exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun _ (hy : 1 < _) => hu_gt hy)
      · rcases eq_or_lt_of_le (not_lt.mp hlt) with rfl | hx1
        · rw [show nodalHalfBoundStateDeriv (-1) = 0 by simp [nodalHalfBoundStateDeriv, neg_div],
            ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
          exact ((hasDerivWithinAt_const (-1 : ℝ) (Set.Iic (-1)) (-1 : ℝ)).congr
            (fun _ (hy : _ ≤ -1) => hy.lt_or_eq.elim hu_lt fun h => h ▸ hu_m1) hu_m1).union
            ((((huMid_d (-1)).hasDerivWithinAt.congr hu_mid
              (hu_mid (-1) ⟨le_rfl, by norm_num⟩)).congr_deriv hcos_end.1).mono_of_mem_nhdsWithin
              (Icc_mem_nhdsGE (by norm_num : (-1 : ℝ) < 1)))
        · rcases eq_or_lt_of_le (not_lt.mp hgt) with rfl | hx2
          · rw [show nodalHalfBoundStateDeriv 1 = 0 by simp [nodalHalfBoundStateDeriv],
              ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
            exact ((((huMid_d 1).hasDerivWithinAt.congr hu_mid
              (hu_mid 1 ⟨by norm_num, le_rfl⟩)).congr_deriv hcos_end.2).mono_of_mem_nhdsWithin
              (Icc_mem_nhdsLE (by norm_num : (-1 : ℝ) < 1))).union
              ((hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (1 : ℝ)).congr
                (fun _ (hy : 1 ≤ _) => hy.eq_or_lt.elim (fun h => h ▸ hu_1) hu_gt) hu_1)
          · rw [nodalHalfBoundStateDeriv, ite_true_eq _ _ _ hx1.le, ite_true_eq _ _ _ hx2.le]
            exact (huMid_d x).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
              (Ioo_mem_nhds hx1 hx2) fun y hy => hu_mid y ⟨hy.1.le, hy.2.le⟩)
  have hderiv_eq : deriv nodalHalfBoundState = nodalHalfBoundStateDeriv :=
    funext fun x => (hu_hasDeriv x).deriv
  refine ⟨hsupp, hintV,
    contDiff_one_iff_deriv.mpr ⟨fun x => (hu_hasDeriv x).differentiableAt, hderiv_eq ▸ hu'_cont⟩,
    fun _ hx => by rw [hu_m1, hu_lt hx], fun _ hx => by rw [hu_1, hu_gt hx],
    ⟨by rw [hu_m1]; norm_num, by rw [hu_1]; norm_num⟩, ?_, hu_0, ?_⟩
  · intro x hm1 hp1; rw [hderiv_eq]
    rcases lt_or_gt_of_ne hm1 with hlt | hx1
    · simpa [not_le.mpr hlt] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun _ (hy : _ < -1) => by
          rw [nodalHalfBoundStateDeriv, ite_false_eq _ _ _ (not_le.mpr hy)])
    · rcases lt_or_gt_of_ne hp1 with hx2 | hgt
      · rw [nodalPotential_apply, ite_true_eq _ _ _ ⟨hx1.le, hx2.le⟩, hu_mid x ⟨hx1.le, hx2.le⟩]
        exact (huMid'_d x).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
          (Ioo_mem_nhds hx1 hx2) fun _ hy => by
            rw [nodalHalfBoundStateDeriv, ite_true_eq _ _ _ hy.1.le, ite_true_eq _ _ _ hy.2.le])
      · simpa [not_le.mpr hgt] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun _ (hy : 1 < _) => by
            rw [nodalHalfBoundStateDeriv, ite_true_eq _ _ _ (by linarith),
              ite_false_eq _ _ _ (not_le.mpr hy)])
  · intro hint
    set I : ℝ := ∫ t in (-1 : ℝ)..1, (nodalHalfBoundState t)⁻¹ ^ 2
    set M : ℝ := max I 0 + 1
    have hM0 : 0 < M := lt_of_le_of_lt (le_max_right I 0) (lt_add_one _)
    set a : ℝ := (Real.pi ^ 2 * M / 4 + 2)⁻¹
    have ha0 : 0 < a := inv_pos.mpr (by positivity)
    have ha1 : a < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [show 0 < Real.pi ^ 2 * M / 4 by positivity])
    have ha_eq : (4 / Real.pi ^ 2) * (a⁻¹ - 1) = M + 4 / Real.pi ^ 2 := by
      simp only [a, inv_inv]; field_simp [Real.pi_pos.ne']; ring
    have hg_int : IntervalIntegrable (fun t : ℝ => (4 / Real.pi ^ 2) * t⁻¹ ^ 2) volume a 1 :=
      ContinuousOn.intervalIntegrable_of_Icc ha1.le (continuousOn_const.mul
        ((continuousOn_id.inv₀ fun t (ht : t ∈ Set.Icc a 1) =>
          (lt_of_lt_of_le ha0 ht.1).ne').pow 2))
    have hanti : ∫ t in a..1, (4 / Real.pi ^ 2) * t⁻¹ ^ 2 = (4 / Real.pi ^ 2) * (a⁻¹ - 1) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
        rw [Set.uIcc_of_le ha1.le] at ht
        convert ((hasDerivAt_inv (lt_of_lt_of_le ha0 ht.1).ne').const_mul
          (-(4 / Real.pi ^ 2))) using 1; ring) hg_int, inv_one]; ring
    have hle_on : ∫ t in a..1, (4 / Real.pi ^ 2) * t⁻¹ ^ 2 ≤
        ∫ t in a..1, (nodalHalfBoundState t)⁻¹ ^ 2 :=
      intervalIntegral.integral_mono_on ha1.le hg_int (hint.mono_set (by
        rw [Set.uIcc_of_le ha1.le, Set.uIcc_of_le (by norm_num)]
        exact Set.Icc_subset_Icc (by linarith) le_rfl)) fun t ht => by
        have ht0 : 0 < t := lt_of_lt_of_le ha0 ht.1
        have hsin : 0 < Real.sin (Real.pi * t / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [ht.2, Real.pi_pos])
        rw [hu_mid t ⟨by linarith, ht.2⟩, show (4 / Real.pi ^ 2) * t⁻¹ ^ 2 =
          (Real.pi * t / 2)⁻¹ ^ 2 by field_simp [Real.pi_pos.ne', ht0.ne']; ring]
        gcongr; exact Real.sin_le (by positivity)
    linarith [le_max_left I 0, show (0 : ℝ) < 4 / Real.pi ^ 2 by positivity,
      intervalIntegral.integral_mono_interval (by linarith) ha1.le le_rfl
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) hint]

end Papers.arxiv_2503_23837
