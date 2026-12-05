module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "Critical
   lack of equilibrium in stochastic kinetic proofreading", arXiv:2508.19983,
   https://arxiv.org/abs/2508.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19983.Parameters

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Matched Asymptotic Expansions for Finite-Chain Kinetic Proofreading

This module formalizes Section 4 of E. Franco and J. J. L. Velázquez, *Critical lack of
equilibrium in stochastic kinetic proofreading* (`arXiv:2508.19983`):

1. **Quasi-steady-state free-ligand balance (`qssSignal_eq_steadySignalFrac_mul`)**: exact
   equivalence for the stationary free-ligand fraction $\tilde{n}_S = \overline{n}_S M$ as
   $N \to \infty$.
2. **Outer-region recurrences and uniqueness**: exact solutions `outerQSSSol`
   ($\Delta \ne \Delta_c$) and `outerQSSSolCrit` ($\Delta = \Delta_c$) of the half-line stationary
   recurrence with boundary at $k = 0$, uniqueness among decaying sequences
   (`eq_outerQSSSol_of_tendsto_zero`, `eq_outerQSSSolCrit_of_tendsto_zero`), and large-$k$ outer
   asymptotics across subcritical, supercritical, and critical regimes.
3. **Inner-region boundary layer and matched expansions**: exact inner solutions
   `innerMatchedSubcrit`, `innerMatchedSupercrit`, and `innerMatchedCrit` satisfying the
   absorbing boundary condition $\tilde{n}_{N+1} = 0$, overlap matching to the outer limits as
   $N - k \to \infty$, and evaluation at $k = N$.
4. **Formal discrimination constants $C_1, C_2$ and response probabilities**: positivity of
   `discrConstSubcrit` ($C_1$) and `discrConstSupercrit` ($C_2$), equivalence of $C_2$ with
   $G - A(0)$, threshold limits of formal response probabilities, and
   `HasStrongDiscrimination` for `formalRespProb` when $\max\{E - \Delta, 0\} < b < E$.

## Main declarations

- `Papers.arxiv_2508_19983.qssSignal_eq_steadySignalFrac_mul`
- `Papers.arxiv_2508_19983.IsOuterQSSBoundary`,
  `Papers.arxiv_2508_19983.IsOuterQSSRecurrence`,
  `Papers.arxiv_2508_19983.IsOuterQSSSolution`,
  `Papers.arxiv_2508_19983.outerQSSSol`,
  `Papers.arxiv_2508_19983.outerQSSSol_isOuterQSSSolution`,
  `Papers.arxiv_2508_19983.eq_outerQSSSol_of_tendsto_zero`,
  `Papers.arxiv_2508_19983.tendsto_outerQSSSol_subcrit`,
  `Papers.arxiv_2508_19983.tendsto_outerQSSSol_supercrit`,
  `Papers.arxiv_2508_19983.outerQSSSolCrit`,
  `Papers.arxiv_2508_19983.outerQSSSolCrit_isOuterQSSSolution`,
  `Papers.arxiv_2508_19983.eq_outerQSSSolCrit_of_tendsto_zero`,
  `Papers.arxiv_2508_19983.tendsto_outerQSSSolCrit`
- `Papers.arxiv_2508_19983.IsInnerQSSSolution`,
  `Papers.arxiv_2508_19983.innerMatchedSubcrit`,
  `Papers.arxiv_2508_19983.innerMatchedSubcrit_isInnerQSSSolution`,
  `Papers.arxiv_2508_19983.innerMatchedSubcrit_at_N`,
  `Papers.arxiv_2508_19983.innerMatchedSupercrit`,
  `Papers.arxiv_2508_19983.innerMatchedSupercrit_hom`,
  `Papers.arxiv_2508_19983.innerMatchedSupercrit_at_N`,
  `Papers.arxiv_2508_19983.innerMatchedCrit`,
  `Papers.arxiv_2508_19983.innerMatchedCrit_hom`,
  `Papers.arxiv_2508_19983.innerMatchedCrit_at_N`
- `Papers.arxiv_2508_19983.discrConstSubcrit`,
  `Papers.arxiv_2508_19983.discrConstSupercrit`,
  `Papers.arxiv_2508_19983.discrConstSubcrit_pos`,
  `Papers.arxiv_2508_19983.discrConstSupercrit_pos`,
  `Papers.arxiv_2508_19983.discrConstSupercrit_eq`,
  `Papers.arxiv_2508_19983.formalRespProbCrit_written_erratum`,
  `Papers.arxiv_2508_19983.formalRespProb`,
  `Papers.arxiv_2508_19983.hasStrongDiscrimination_formalRespProb`

## Source correspondence

In `main.tex` (`arXiv:2508.19983`):
- Section 4: `qssSignal_eq_steadySignalFrac_mul`.
- Section 4.1 (`\label{ODE half line stationary}`–`\label{k large N-k large delta c}`):
  `IsOuterQSSSolution`, `outerQSSSol`, `outerQSSSolCrit`, uniqueness and outer asymptotics.
- Section 4.2 (`\label{eq stationary inner}`–`\label{asymptotics of n_N crit}`):
  `IsInnerQSSSolution`, `innerMatchedSubcrit`, `innerMatchedSupercrit`, `innerMatchedCrit`.
- Section 4.3 (`\label{formal p res sub}`–`\label{formal p super}`):
  `discrConstSubcrit`, `discrConstSupercrit`, `formalRespProb`,
  `hasStrongDiscrimination_formalRespProb`.

## Formalization notes

In Section 4.3 (`main.tex:1036`), the critical formal response probability display omits the factor
$e^E$ in the odds prefactor $e^E / \overline{n}_S$ required by `\eqref{asymptotics of n_N crit}`
(`innerMatchedCrit_at_N`) and confirmed rigorously in `FiniteNetworkAsymptotics.lean`
(`formalRespProbCrit_written_erratum`).
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2508_19983

/-! ### Quasi-Steady-State Free-Ligand Balance -/

section FreeLigandBalance

/-- Equivalence between the large-$N$ quasi-steady-state free-ligand balance equation and
$\tilde{n}_S = \overline{n}_S M$ when $E > 0$. -/
theorem qssSignal_eq_steadySignalFrac_mul {E : ℝ} (hE : 0 < E) (σ nS M : ℝ) :
    -((1 - Real.exp (-E))⁻¹ + Real.exp σ) * nS + Real.exp σ * M = 0 ↔
      nS = steadySignalFrac E σ * M := by
  have hE1 : Real.exp E - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)).ne'
  have hinv : (1 - Real.exp (-E))⁻¹ = Real.exp E / (Real.exp E - 1) := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp E := Real.exp_pos E
    field_simp
  have hden_pos : 0 < Real.exp σ + Real.exp E / (Real.exp E - 1) := by
    have : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
    positivity
  rw [steadySignalFrac_def, hinv]
  constructor
  · intro h
    have h1 : (Real.exp σ + Real.exp E / (Real.exp E - 1)) * nS = Real.exp σ * M := by linarith
    have h2 : nS = (Real.exp σ * M) / (Real.exp σ + Real.exp E / (Real.exp E - 1)) :=
      eq_div_of_mul_eq hden_pos.ne' (by linarith)
    rw [h2]
    ring
  · rintro rfl
    have hne : Real.exp σ + Real.exp E / (Real.exp E - 1) ≠ 0 := hden_pos.ne'
    have hmul : (Real.exp σ + Real.exp E / (Real.exp E - 1)) *
        (Real.exp σ / (Real.exp σ + Real.exp E / (Real.exp E - 1)) * M) = Real.exp σ * M := by
      rw [← mul_assoc, mul_div_cancel₀ _ hne]
    linarith

end FreeLigandBalance

/-! ### Section 4.1: Outer-Region Stationary Recurrences and Uniqueness -/

section OuterRegion

/-- Boundary equation at $k = 0$ for the outer half-line stationary recurrence:
$n_S - (e^\sigma + \alpha e^\Delta) n_0 + \alpha e^E n_1 = 0$. -/
def IsOuterQSSBoundary (α E Δ σ nS : ℝ) (n : ℕ → ℝ) : Prop :=
  nS - (Real.exp σ + α * Real.exp Δ) * n 0 + α * Real.exp E * n 1 = 0

theorem isOuterQSSBoundary_def (α E Δ σ nS : ℝ) (n : ℕ → ℝ) :
    IsOuterQSSBoundary α E Δ σ nS n ↔
      nS - (Real.exp σ + α * Real.exp Δ) * n 0 + α * Real.exp E * n 1 = 0 :=
  Iff.rfl

/-- Interior recurrence for $k \ge 1$ in the outer half-line stationary system. -/
def IsOuterQSSRecurrence (α E Δ σ nS : ℝ) (n : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    nS * Real.exp (-(k : ℝ) * E) -
        (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * n k +
      α * Real.exp E * n (k + 1) + α * Real.exp Δ * n (k - 1) = 0

theorem isOuterQSSRecurrence_def (α E Δ σ nS : ℝ) (n : ℕ → ℝ) :
    IsOuterQSSRecurrence α E Δ σ nS n ↔
      ∀ k : ℕ, 1 ≤ k →
        nS * Real.exp (-(k : ℝ) * E) -
            (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * n k +
          α * Real.exp E * n (k + 1) + α * Real.exp Δ * n (k - 1) = 0 :=
  Iff.rfl

/-- Full outer half-line quasi-steady-state system combining $k = 0$ boundary and $k \ge 1$
recurrence. -/
def IsOuterQSSSolution (α E Δ σ nS : ℝ) (n : ℕ → ℝ) : Prop :=
  IsOuterQSSBoundary α E Δ σ nS n ∧ IsOuterQSSRecurrence α E Δ σ nS n

theorem isOuterQSSSolution_def (α E Δ σ nS : ℝ) (n : ℕ → ℝ) :
    IsOuterQSSSolution α E Δ σ nS n ↔
      IsOuterQSSBoundary α E Δ σ nS n ∧ IsOuterQSSRecurrence α E Δ σ nS n :=
  Iff.rfl

/-- Smaller spatial characteristic root $\theta_1(0) = e^{-E} \varphi(\sigma)$. -/
noncomputable def outerThetaOne (α E Δ σ : ℝ) : ℝ :=
  Real.exp (-E) * phiRate α E Δ σ

theorem outerThetaOne_def (α E Δ σ : ℝ) :
    outerThetaOne α E Δ σ = Real.exp (-E) * phiRate α E Δ σ := rfl

/-- Larger spatial characteristic root $\theta_2(0) = e^{-E} \varphi_2(\sigma)$. -/
noncomputable def outerThetaTwo (α E Δ σ : ℝ) : ℝ :=
  Real.exp (-E) * phiRateTwo α E Δ σ

theorem outerThetaTwo_def (α E Δ σ : ℝ) :
    outerThetaTwo α E Δ σ = Real.exp (-E) * phiRateTwo α E Δ σ := rfl

theorem outerThetaOne_pos {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) : 0 < outerThetaOne α E Δ σ := by
  rw [outerThetaOne_def]
  exact mul_pos (Real.exp_pos _) (phiRate_pos hα E Δ σ)

theorem outerThetaOne_lt_one {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    outerThetaOne α E Δ σ < 1 := by
  rw [outerThetaOne_def, Real.exp_neg]
  exact (inv_mul_lt_one₀ (Real.exp_pos E)).mpr (phiRate_lt_exp hα E Δ σ)

theorem one_lt_outerThetaTwo {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    1 < outerThetaTwo α E Δ σ := by
  rw [outerThetaTwo_def, Real.exp_neg]
  exact (one_lt_inv_mul₀ (Real.exp_pos E)).mpr (exp_lt_phiRateTwo hα E Δ σ)

private lemma outerTheta_add {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    outerThetaOne α E Δ σ + outerThetaTwo α E Δ σ =
      omegaZero α E Δ σ / (α * Real.exp E) := by
  rw [outerThetaOne_def, outerThetaTwo_def, ← mul_add, phiRate_add_phiRateTwo hα, Real.exp_neg]
  have hα0 : α ≠ 0 := hα.ne'
  have hE0 : Real.exp E ≠ 0 := Real.exp_ne_zero E
  field_simp

private lemma outerTheta_mul {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    outerThetaOne α E Δ σ * outerThetaTwo α E Δ σ = Real.exp (Δ - E) := by
  rw [outerThetaOne_def, outerThetaTwo_def]
  calc
    Real.exp (-E) * phiRate α E Δ σ * (Real.exp (-E) * phiRateTwo α E Δ σ)
      = Real.exp (-E) * Real.exp (-E) * (phiRate α E Δ σ * phiRateTwo α E Δ σ) := by ring
    _ = Real.exp (-E) * Real.exp (-E) * Real.exp (Δ + E) := by
        rw [phiRate_mul_phiRateTwo hα]
    _ = Real.exp (Δ - E) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring

/-- Uniqueness helper for decaying solutions of the homogeneous outer recurrence. -/
private lemma eq_zero_of_homOuterQSS {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {d : ℕ → ℝ}
    (hrec : IsOuterQSSRecurrence α E Δ σ 0 d) (hbnd : IsOuterQSSBoundary α E Δ σ 0 d)
    (htend : Tendsto d atTop (𝓝 0)) : ∀ k : ℕ, d k = 0 := by
  set r₁ : ℝ := outerThetaOne α E Δ σ
  set r₂ : ℝ := outerThetaTwo α E Δ σ
  have hr₂_gt : 1 < r₂ := one_lt_outerThetaTwo hα E Δ σ
  have hr_sum : r₁ + r₂ = omegaZero α E Δ σ / (α * Real.exp E) := outerTheta_add hα E Δ σ
  have hr_mul : r₁ * r₂ = Real.exp (Δ - E) := outerTheta_mul hα E Δ σ
  let u : ℕ → ℝ := fun k ↦ d (k + 1) - r₁ * d k
  have hu_step : ∀ k : ℕ, u (k + 1) = r₂ * u k := by
    intro k
    have hk := hrec (k + 1) (by omega)
    rw [isOuterQSSRecurrence_def] at hrec
    have hk' := hrec (k + 1) (by omega)
    simp only [zero_mul, zero_sub, Nat.add_sub_cancel] at hk'
    have hω : Real.exp σ + α * Real.exp E + α * Real.exp Δ =
        α * Real.exp E * (r₁ + r₂) := by
      rw [hr_sum, omegaZero_def]
      have hne : α * Real.exp E ≠ 0 := (mul_pos hα (Real.exp_pos E)).ne'
      field_simp
      ring
    have hΔE : α * Real.exp Δ = α * Real.exp E * (r₁ * r₂) := by
      rw [hr_mul, mul_assoc, ← Real.exp_add, add_sub_cancel]
    dsimp [u]
    have hαE : α * Real.exp E ≠ 0 := (mul_pos hα (Real.exp_pos E)).ne'
    have hmul : α * Real.exp E * (d (k + 1 + 1) - r₁ * d (k + 1)) =
        α * Real.exp E * (r₂ * (d (k + 1) - r₁ * d k)) := by
      linear_combination hk' + hω * d (k + 1) - hΔE * d k
    exact mul_left_cancel₀ hαE hmul
  have hu_pow : ∀ k : ℕ, u k = r₂ ^ k * u 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [hu_step k, ih]; ring
  have hu_tend : Tendsto u atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ d (k + 1)) atTop (𝓝 0) :=
      htend.comp (tendsto_add_atTop_nat 1)
    simpa [u] using h1.sub (htend.const_mul r₁)
  have hu0 : u 0 = 0 := by
    by_contra hu0_ne
    have hpow_top : Tendsto (fun k : ℕ ↦ r₂ ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hr₂_gt
    have habs_top : Tendsto (fun k : ℕ ↦ |u k|) atTop atTop := by
      have hcongr : (fun k : ℕ ↦ |u k|) = fun k ↦ r₂ ^ k * |u 0| := by
        ext k
        rw [hu_pow k, abs_mul, abs_of_pos (pow_pos (by linarith) k)]
      rw [hcongr]
      exact hpow_top.atTop_mul_const (abs_pos.mpr hu0_ne)
    exact not_tendsto_atTop_of_tendsto_nhds (by simpa using hu_tend.abs) habs_top
  have hd_step : ∀ k : ℕ, d (k + 1) = r₁ * d k := fun k ↦ by
    have huk : u k = 0 := by rw [hu_pow k, hu0, mul_zero]
    dsimp [u] at huk; linarith
  have hd0 : d 0 = 0 := by
    rw [isOuterQSSBoundary_def, zero_sub] at hbnd
    have hd1 : d 1 = r₁ * d 0 := hd_step 0
    have hcoeff : Real.exp σ + α * Real.exp Δ - α * Real.exp E * r₁ =
        Real.exp σ + α * Real.exp Δ - α * phiRate α E Δ σ := by
      dsimp [r₁]; rw [outerThetaOne_def]
      have hEE : Real.exp E * Real.exp (-E) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        Real.exp σ + α * Real.exp Δ - α * Real.exp E * (Real.exp (-E) * phiRate α E Δ σ)
          = Real.exp σ + α * Real.exp Δ -
              α * (Real.exp E * Real.exp (-E)) * phiRate α E Δ σ := by ring
        _ = Real.exp σ + α * Real.exp Δ - α * phiRate α E Δ σ := by rw [hEE, mul_one]
    have hprod : (Real.exp σ + α * Real.exp Δ - α * phiRate α E Δ σ) * d 0 = 0 := by
      rw [← hcoeff]; linear_combination -hbnd + α * Real.exp E * hd1
    rcases mul_eq_zero.mp hprod with hpos | h0
    · exact absurd hpos (denomBZero_pos hα E Δ σ).ne'
    · exact h0
  intro k
  induction k with
  | zero => exact hd0
  | succ k ih => rw [hd_step k, ih, mul_zero]

/-- Outer quasi-steady-state solution for $\Delta \ne \Delta_c(\sigma)$:
$\tilde{n}_k^{(\mathrm{out})} = e^{-k E} A(0) n_S (1 + B(0) \varphi(\sigma)^k)$. -/
noncomputable def outerQSSSol (α E Δ σ nS : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(k : ℝ) * E) * coeffAZero α E Δ σ * nS *
    (1 + coeffBZero α E Δ σ * phiRate α E Δ σ ^ k)

theorem outerQSSSol_def (α E Δ σ nS : ℝ) (k : ℕ) :
    outerQSSSol α E Δ σ nS k =
      Real.exp (-(k : ℝ) * E) * coeffAZero α E Δ σ * nS *
        (1 + coeffBZero α E Δ σ * phiRate α E Δ σ ^ k) := rfl

private lemma exp_neg_succ_mul (k : ℕ) (E : ℝ) :
    Real.exp (-((k + 1 : ℕ) : ℝ) * E) = Real.exp (-(k : ℝ) * E) * Real.exp (-E) := by
  rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma exp_neg_pred_mul {k : ℕ} (hk : 1 ≤ k) (E : ℝ) :
    Real.exp (-((k - 1 : ℕ) : ℝ) * E) = Real.exp (-(k : ℝ) * E) * Real.exp E := by
  rw [← Real.exp_add]; congr 1; rw [Nat.cast_sub hk]; ring

/-- `outerQSSSol` solves the full outer half-line stationary system whenever $\alpha > 0$,
$E > 0$, and $\Delta \ne \Delta_c(\sigma)$. -/
theorem outerQSSSol_isOuterQSSSolution {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : Δ ≠ critDelta α E σ) (nS : ℝ) :
    IsOuterQSSSolution α E Δ σ nS (outerQSSSol α E Δ σ nS) := by
  have hAden : Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0 :=
    (denomAZero_ne_zero_iff hα hE Δ σ).mpr hΔ
  have hBden : Real.exp σ + α * Real.exp Δ - α * phiRate α E Δ σ ≠ 0 :=
    (denomBZero_pos hα E Δ σ).ne'
  have hquad := phiRate_quadratic hα E Δ σ
  have hEE : Real.exp E * Real.exp (-E) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hΔE : Real.exp Δ * Real.exp E = Real.exp (Δ + E) := (Real.exp_add Δ E).symm
  refine ⟨?_, ?_⟩
  · rw [isOuterQSSBoundary_def, outerQSSSol_def, outerQSSSol_def]
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, one_mul, pow_zero, mul_one,
      Nat.cast_one, neg_mul, pow_one]
    rw [coeffAZero_def, coeffBZero_def]
    set A0 := (Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1))⁻¹
    set Bden := Real.exp σ + α * Real.exp Δ - α * phiRate α E Δ σ
    have hEE1 : α * Real.exp E * (Real.exp (-E) * A0 * nS *
        (1 + -(α * Real.exp E * (Real.exp Δ - 1)) / Bden * phiRate α E Δ σ)) =
        α * (A0 * nS *
          (1 + -(α * Real.exp E * (Real.exp Δ - 1)) / Bden * phiRate α E Δ σ)) := by
      calc
        α * Real.exp E * (Real.exp (-E) * A0 * nS *
            (1 + -(α * Real.exp E * (Real.exp Δ - 1)) / Bden * phiRate α E Δ σ))
          = α * (Real.exp E * Real.exp (-E)) * (A0 * nS *
              (1 + -(α * Real.exp E * (Real.exp Δ - 1)) / Bden * phiRate α E Δ σ)) := by ring
        _ = _ := by rw [hEE, mul_one]
    have hB_cancel : -(α * Real.exp E * (Real.exp Δ - 1)) / Bden * Bden =
        -(α * Real.exp E * (Real.exp Δ - 1)) := div_mul_cancel₀ _ hBden
    have hA_cancel : A0 * (Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1)) = 1 :=
      inv_mul_cancel₀ hAden
    rw [hEE1]
    calc
      nS - (Real.exp σ + α * Real.exp Δ) *
          (A0 * nS * (1 + -(α * Real.exp E * (Real.exp Δ - 1)) / Bden)) +
        α * (A0 * nS * (1 + -(α * Real.exp E * (Real.exp Δ - 1)) / Bden * phiRate α E Δ σ))
        = nS * (1 - A0 * ((Real.exp σ + α * Real.exp Δ - α) +
            (-(α * Real.exp E * (Real.exp Δ - 1)) / Bden * Bden))) := by ring
      _ = nS * (1 - A0 * (Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1))) := by
            rw [hB_cancel]; ring_nf
      _ = 0 := by rw [hA_cancel, sub_self, mul_zero]
  · intro k hk
    simp only [outerQSSSol_def, exp_neg_succ_mul k E, exp_neg_pred_mul hk E]
    have hk_sub : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hpow_succ : phiRate α E Δ σ ^ (k + 1) = phiRate α E Δ σ ^ k * phiRate α E Δ σ :=
      pow_succ _ _
    have hpow_cur : phiRate α E Δ σ ^ k = phiRate α E Δ σ ^ (k - 1) * phiRate α E Δ σ := by
      conv_lhs => rw [← hk_sub, pow_succ]
    have hpow_two : phiRate α E Δ σ ^ (k + 1) =
        phiRate α E Δ σ ^ (k - 1) * phiRate α E Δ σ ^ 2 := by rw [hpow_succ, hpow_cur]; ring
    rw [coeffAZero_def]
    set A0 : ℝ := (Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1))⁻¹
    set B0 : ℝ := coeffBZero α E Δ σ
    set φ : ℝ := phiRate α E Δ σ
    have hA_part : 1 - (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * A0 +
        α * Real.exp E * (Real.exp (-E) * A0) + α * Real.exp Δ * (Real.exp E * A0) = 0 := by
      have h1 : α * Real.exp E * (Real.exp (-E) * A0) = α * A0 := by
        calc
          α * Real.exp E * (Real.exp (-E) * A0) = α * (Real.exp E * Real.exp (-E)) * A0 := by ring
          _ = α * A0 := by rw [hEE, mul_one]
      have hA_cancel : A0 * (Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1)) = 1 :=
        inv_mul_cancel₀ hAden
      rw [h1]
      calc
        1 - (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * A0 + α * A0 +
            α * Real.exp Δ * (Real.exp E * A0)
          = 1 - A0 * (Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1)) := by ring
        _ = 0 := by rw [hA_cancel, sub_self]
    have hhom_part : -(Real.exp σ + α * Real.exp E + α * Real.exp Δ) * φ +
        α * Real.exp E * (Real.exp (-E) * φ ^ 2) + α * Real.exp Δ * Real.exp E = 0 := by
      have h1 : α * Real.exp E * (Real.exp (-E) * φ ^ 2) = α * φ ^ 2 := by
        calc
          α * Real.exp E * (Real.exp (-E) * φ ^ 2) =
              α * (Real.exp E * Real.exp (-E)) * φ ^ 2 := by ring
          _ = α * φ ^ 2 := by rw [hEE, mul_one]
      rw [h1, mul_assoc α (Real.exp Δ) (Real.exp E), hΔE]
      rw [omegaZero_def] at hquad
      linarith
    have hfull : nS * Real.exp (-(k : ℝ) * E) -
        (Real.exp σ + α * Real.exp E + α * Real.exp Δ) *
          (Real.exp (-(k : ℝ) * E) * A0 * nS * (1 + B0 * φ ^ k)) +
        α * Real.exp E *
          (Real.exp (-(k : ℝ) * E) * Real.exp (-E) * A0 * nS * (1 + B0 * φ ^ (k + 1))) +
        α * Real.exp Δ *
          (Real.exp (-(k : ℝ) * E) * Real.exp E * A0 * nS * (1 + B0 * φ ^ (k - 1))) =
        Real.exp (-(k : ℝ) * E) * nS *
          (1 - (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * A0 +
            α * Real.exp E * (Real.exp (-E) * A0) + α * Real.exp Δ * (Real.exp E * A0)) +
        Real.exp (-(k : ℝ) * E) * A0 * nS * B0 * φ ^ (k - 1) *
          (-(Real.exp σ + α * Real.exp E + α * Real.exp Δ) * φ +
            α * Real.exp E * (Real.exp (-E) * φ ^ 2) + α * Real.exp Δ * Real.exp E) := by
      rw [hpow_cur, hpow_two]; ring
    rw [hfull, hA_part, hhom_part, mul_zero, mul_zero, add_zero]

private lemma eq_of_isOuterQSSSolution_sub {α E : ℝ} (hα : 0 < α) (Δ σ nS : ℝ)
    {n m : ℕ → ℝ} (hn : IsOuterQSSSolution α E Δ σ nS n)
    (hm : IsOuterQSSSolution α E Δ σ nS m)
    (htend : Tendsto (fun k ↦ n k - m k) atTop (𝓝 0)) : ∀ k : ℕ, n k = m k := by
  have hbnd : IsOuterQSSBoundary α E Δ σ 0 (fun k ↦ n k - m k) := by
    rw [isOuterQSSBoundary_def]
    have h1 := hn.1; have h2 := hm.1
    rw [isOuterQSSBoundary_def] at h1 h2; linarith
  have hrec : IsOuterQSSRecurrence α E Δ σ 0 (fun k ↦ n k - m k) := by
    rw [isOuterQSSRecurrence_def]; intro k hk
    have h1 := hn.2 k hk; have h2 := hm.2 k hk; linarith
  intro k
  exact sub_eq_zero.mp (eq_zero_of_homOuterQSS hα E Δ σ hrec hbnd htend k)

/-- Uniqueness of decaying outer QSS solutions for $\Delta \ne \Delta_c(\sigma)$. -/
theorem eq_outerQSSSol_of_tendsto_zero {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : Δ ≠ critDelta α E σ) (nS : ℝ) {n : ℕ → ℝ}
    (hsol : IsOuterQSSSolution α E Δ σ nS n) (htend : Tendsto n atTop (𝓝 0)) :
    ∀ k : ℕ, n k = outerQSSSol α E Δ σ nS k := by
  have hout := outerQSSSol_isOuterQSSSolution hα hE hΔ nS
  have hout_tend : Tendsto (outerQSSSol α E Δ σ nS) atTop (𝓝 0) := by
    have hcongr : outerQSSSol α E Δ σ nS = fun k : ℕ ↦
        coeffAZero α E Δ σ * nS * Real.exp (-(k : ℝ) * E) +
          coeffAZero α E Δ σ * nS * coeffBZero α E Δ σ * outerThetaOne α E Δ σ ^ k := by
      ext k
      rw [outerQSSSol_def, outerThetaOne_def, mul_pow, ← Real.exp_nat_mul,
        show ((k : ℕ) : ℝ) * (-E) = -(k : ℝ) * E by ring]
      ring
    rw [hcongr]
    have h1 : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ) * E)) atTop (𝓝 0) := by
      have hbot : Tendsto (fun k : ℕ ↦ (-E) * (k : ℝ)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hE) tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, mul_comm] using Real.tendsto_exp_atBot.comp hbot
    have h2 : Tendsto (fun k : ℕ ↦ outerThetaOne α E Δ σ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (outerThetaOne_pos hα E Δ σ).le
        (outerThetaOne_lt_one hα E Δ σ)
    simpa using (h1.const_mul _).add (h2.const_mul _)
  exact eq_of_isOuterQSSSolution_sub hα Δ σ nS hsol hout (by simpa using htend.sub hout_tend)

/-- Subcritical outer large-$k$ asymptotics (`\eqref{k large N-k large delta small}`): for
$\Delta < \Delta_c(\sigma)$, $\tilde{n}_k^{(\mathrm{out})} \sim A(0) n_S e^{-k E}$ as
$k \to \infty$. -/
theorem tendsto_outerQSSSol_subcrit {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : Δ < critDelta α E σ) (nS : ℝ) :
    Tendsto (fun k : ℕ ↦ outerQSSSol α E Δ σ nS k / Real.exp (-(k : ℝ) * E))
      atTop (𝓝 (coeffAZero α E Δ σ * nS)) := by
  have hcongr : (fun k : ℕ ↦ outerQSSSol α E Δ σ nS k / Real.exp (-(k : ℝ) * E)) =
      fun k : ℕ ↦ coeffAZero α E Δ σ * nS *
        (1 + coeffBZero α E Δ σ * phiRate α E Δ σ ^ k) := by
    ext k; rw [outerQSSSol_def]
    have hexp : Real.exp (-(k : ℝ) * E) ≠ 0 := Real.exp_ne_zero _
    field_simp
  rw [hcongr]
  have hphi_lt : phiRate α E Δ σ < 1 := (phiRate_lt_one_iff hα hE Δ σ).mpr hΔ
  have hpow : Tendsto (fun k : ℕ ↦ phiRate α E Δ σ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (phiRate_pos hα E Δ σ).le hphi_lt
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add
    (hpow.const_mul (coeffBZero α E Δ σ))).const_mul (coeffAZero α E Δ σ * nS)
  simpa using hlim

/-- Supercritical outer large-$k$ asymptotics (`\eqref{k large N-k large delta large}`): for
$\Delta > \Delta_c(\sigma)$,
$\tilde{n}_k^{(\mathrm{out})} \sim A(0) B(0) n_S e^{-k \psi_\Delta(\sigma, E)}$ as
$k \to \infty$. -/
theorem tendsto_outerQSSSol_supercrit {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : critDelta α E σ < Δ) (nS : ℝ) :
    Tendsto (fun k : ℕ ↦ outerQSSSol α E Δ σ nS k / Real.exp (-(k : ℝ) * psiExponent α E Δ σ))
      atTop (𝓝 (coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS)) := by
  have hφ_pos : 0 < phiRate α E Δ σ := phiRate_pos hα E Δ σ
  have hφ_gt : 1 < phiRate α E Δ σ := (phiRate_gt_one_iff hα hE Δ σ).mpr hΔ
  have hcongr : (fun k : ℕ ↦
        outerQSSSol α E Δ σ nS k / Real.exp (-(k : ℝ) * psiExponent α E Δ σ)) =
      fun k : ℕ ↦ coeffAZero α E Δ σ * nS *
        ((phiRate α E Δ σ)⁻¹ ^ k + coeffBZero α E Δ σ) := by
    ext k; rw [outerQSSSol_def, psiExponent_def]
    have hpow_exp : phiRate α E Δ σ ^ k = Real.exp ((k : ℝ) * Real.log (phiRate α E Δ σ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hφ_pos, mul_comm]
    have hpsi : Real.exp (-(k : ℝ) * (E - Real.log (phiRate α E Δ σ))) =
        Real.exp (-(k : ℝ) * E) * phiRate α E Δ σ ^ k := by
      rw [hpow_exp, ← Real.exp_add]; congr 1; ring
    rw [hpsi]
    have hexp : Real.exp (-(k : ℝ) * E) ≠ 0 := Real.exp_ne_zero _
    have hpow : phiRate α E Δ σ ^ k ≠ 0 := pow_ne_zero k hφ_pos.ne'
    rw [inv_pow]; field_simp
  rw [hcongr]
  have hinv_lt : (phiRate α E Δ σ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hφ_gt
  have hpow : Tendsto (fun k : ℕ ↦ (phiRate α E Δ σ)⁻¹ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hφ_pos.le) hinv_lt
  simpa [zero_add, mul_assoc, mul_left_comm, mul_comm] using
    (hpow.add (tendsto_const_nhds (x := coeffBZero α E Δ σ))).const_mul
      (coeffAZero α E Δ σ * nS)

/-- Critical outer quasi-steady-state solution for $\Delta = \Delta_c(\sigma)$
(Equation `\eqref{eq:n_k inner delta_c}`):
$\tilde{n}_k^{(\mathrm{out})} = e^{-k E} \left( \frac{k\, n_S}{\alpha(e^{\Delta + E} - 1)} +
\frac{e^\Delta n_S}{\alpha(e^{\Delta + E} - 1)(e^\Delta - 1)} \right)$. -/
noncomputable def outerQSSSolCrit (α E Δ nS : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-(k : ℝ) * E) *
    ((k : ℝ) * nS / (α * (Real.exp (Δ + E) - 1)) +
      Real.exp Δ * nS / (α * (Real.exp (Δ + E) - 1) * (Real.exp Δ - 1)))

theorem outerQSSSolCrit_def (α E Δ nS : ℝ) (k : ℕ) :
    outerQSSSolCrit α E Δ nS k =
      Real.exp (-(k : ℝ) * E) *
        ((k : ℝ) * nS / (α * (Real.exp (Δ + E) - 1)) +
          Real.exp Δ * nS / (α * (Real.exp (Δ + E) - 1) * (Real.exp Δ - 1))) := rfl

/-- `outerQSSSolCrit` solves the full outer half-line stationary system at
$\Delta = \Delta_c(\sigma)$. -/
theorem outerQSSSolCrit_isOuterQSSSolution {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : Δ = critDelta α E σ) (nS : ℝ) :
    IsOuterQSSSolution α E Δ σ nS (outerQSSSolCrit α E Δ nS) := by
  subst hΔ
  set Δc : ℝ := critDelta α E σ
  have hΔpos : 0 < Δc := critDelta_pos hα hE σ
  have hΔ1 : Real.exp Δc - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hΔpos)).ne'
  have hΔE1 : Real.exp Δc * Real.exp E - 1 ≠ 0 := by
    rw [← Real.exp_add]
    exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr (add_pos hΔpos hE))).ne'
  have hσ : Real.exp σ = α * (Real.exp E - 1) * (Real.exp Δc - 1) := by
    rw [exp_critDelta hα hE σ]
    have hE1 : Real.exp E - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)).ne'
    have hden : α * (Real.exp E - 1) ≠ 0 := mul_ne_zero hα.ne' hE1
    field_simp; ring
  have hEE : Real.exp E * Real.exp (-E) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hΔE : Real.exp (Δc + E) = Real.exp Δc * Real.exp E := Real.exp_add Δc E
  have hα0 : α ≠ 0 := hα.ne'
  let c₁ : ℝ := nS / (α * (Real.exp (Δc + E) - 1))
  let c₂ : ℝ := Real.exp Δc * nS / (α * (Real.exp (Δc + E) - 1) * (Real.exp Δc - 1))
  have hc_rel : α * (1 - Real.exp (Δc + E)) * c₁ + nS = 0 := by
    dsimp [c₁]; rw [hΔE]
    have hnum : α * (1 - Real.exp Δc * Real.exp E) = -(α * (Real.exp Δc * Real.exp E - 1)) := by
      ring
    rw [hnum, neg_mul, div_eq_mul_inv, mul_comm nS, ← mul_assoc,
      mul_inv_cancel₀ (mul_ne_zero hα0 hΔE1), one_mul, neg_add_cancel]
  have hc_bnd : nS - (Real.exp σ + α * Real.exp Δc) * c₂ + α * (c₁ + c₂) = 0 := by
    dsimp [c₁, c₂]; rw [hσ, hΔE]
    have hden1 : α * (Real.exp Δc * Real.exp E - 1) ≠ 0 := mul_ne_zero hα0 hΔE1
    have hc1_eq : α * (nS / (α * (Real.exp Δc * Real.exp E - 1))) =
        nS / (Real.exp Δc * Real.exp E - 1) := by
      rw [mul_div_assoc', mul_div_mul_left _ _ hα0]
    have hc2_eq : (α * (Real.exp E - 1) * (Real.exp Δc - 1) + α * Real.exp Δc - α) *
        (Real.exp Δc * nS / (α * (Real.exp Δc * Real.exp E - 1) * (Real.exp Δc - 1))) =
        Real.exp Δc * Real.exp E * nS / (Real.exp Δc * Real.exp E - 1) := by
      rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero hden1 hΔ1) hΔE1]; ring
    calc
      nS - (α * (Real.exp E - 1) * (Real.exp Δc - 1) + α * Real.exp Δc) *
          (Real.exp Δc * nS / (α * (Real.exp Δc * Real.exp E - 1) * (Real.exp Δc - 1))) +
        α * (nS / (α * (Real.exp Δc * Real.exp E - 1)) +
          Real.exp Δc * nS / (α * (Real.exp Δc * Real.exp E - 1) * (Real.exp Δc - 1)))
        = nS + α * (nS / (α * (Real.exp Δc * Real.exp E - 1))) -
            (α * (Real.exp E - 1) * (Real.exp Δc - 1) + α * Real.exp Δc - α) *
              (Real.exp Δc * nS / (α * (Real.exp Δc * Real.exp E - 1) * (Real.exp Δc - 1))) := by
            ring
      _ = nS + nS / (Real.exp Δc * Real.exp E - 1) -
            Real.exp Δc * Real.exp E * nS / (Real.exp Δc * Real.exp E - 1) := by
            rw [hc1_eq, hc2_eq]
      _ = nS - ((Real.exp Δc * Real.exp E - 1) * nS) / (Real.exp Δc * Real.exp E - 1) := by ring
      _ = 0 := by rw [mul_div_cancel_left₀ _ hΔE1, sub_self]
  refine ⟨?_, ?_⟩
  · rw [isOuterQSSBoundary_def, outerQSSSolCrit_def, outerQSSSolCrit_def]
    simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, one_mul, Nat.cast_one, neg_mul,
      zero_div, zero_add]
    have h1 : α * Real.exp E * (Real.exp (-E) * (c₁ + c₂)) = α * (c₁ + c₂) := by
      calc
        α * Real.exp E * (Real.exp (-E) * (c₁ + c₂))
          = α * (Real.exp E * Real.exp (-E)) * (c₁ + c₂) := by ring
        _ = α * (c₁ + c₂) := by rw [hEE, mul_one]
    rw [h1]; linarith [hc_bnd]
  · intro k hk
    have hform : ∀ j : ℕ, outerQSSSolCrit α E Δc nS j =
        Real.exp (-(j : ℝ) * E) * ((j : ℝ) * c₁ + c₂) := fun j ↦ by
      rw [outerQSSSolCrit_def]; dsimp [c₁, c₂]; ring
    simp only [hform, exp_neg_succ_mul k E, exp_neg_pred_mul hk E]
    have h1 : α * Real.exp E * (Real.exp (-(k : ℝ) * E) * Real.exp (-E) *
        (((k + 1 : ℕ) : ℝ) * c₁ + c₂)) =
        Real.exp (-(k : ℝ) * E) * (α * (((k : ℝ) + 1) * c₁ + c₂)) := by
      push_cast
      calc
        α * Real.exp E * (Real.exp (-(k : ℝ) * E) * Real.exp (-E) * (((k : ℝ) + 1) * c₁ + c₂))
          = Real.exp (-(k : ℝ) * E) * (α * (Real.exp E * Real.exp (-E)) *
              (((k : ℝ) + 1) * c₁ + c₂)) := by ring
        _ = _ := by rw [hEE, mul_one]
    have h2 : α * Real.exp Δc * (Real.exp (-(k : ℝ) * E) * Real.exp E *
        (((k - 1 : ℕ) : ℝ) * c₁ + c₂)) =
        Real.exp (-(k : ℝ) * E) * (α * Real.exp (Δc + E) * (((k : ℝ) - 1) * c₁ + c₂)) := by
      rw [Nat.cast_sub hk, Nat.cast_one, hΔE]; ring
    have hω_rel : Real.exp σ + α * Real.exp E + α * Real.exp Δc =
        α * (1 + Real.exp (Δc + E)) := by rw [hσ, hΔE]; ring
    rw [h1, h2, hω_rel]
    have hsplit : nS * Real.exp (-(k : ℝ) * E) -
        α * (1 + Real.exp (Δc + E)) * (Real.exp (-(k : ℝ) * E) * ((k : ℝ) * c₁ + c₂)) +
        Real.exp (-(k : ℝ) * E) * (α * (((k : ℝ) + 1) * c₁ + c₂)) +
        Real.exp (-(k : ℝ) * E) * (α * Real.exp (Δc + E) * (((k : ℝ) - 1) * c₁ + c₂)) =
        Real.exp (-(k : ℝ) * E) * (α * (1 - Real.exp (Δc + E)) * c₁ + nS) := by ring
    rw [hsplit, hc_rel, mul_zero]

/-- Uniqueness of decaying outer QSS solutions at the critical threshold
$\Delta = \Delta_c(\sigma)$. -/
theorem eq_outerQSSSolCrit_of_tendsto_zero {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : Δ = critDelta α E σ) (nS : ℝ) {n : ℕ → ℝ}
    (hsol : IsOuterQSSSolution α E Δ σ nS n) (htend : Tendsto n atTop (𝓝 0)) :
    ∀ k : ℕ, n k = outerQSSSolCrit α E Δ nS k := by
  have hout := outerQSSSolCrit_isOuterQSSSolution hα hE hΔ nS
  have hout_tend : Tendsto (outerQSSSolCrit α E Δ nS) atTop (𝓝 0) := by
    have hbot : Tendsto (fun k : ℕ ↦ (-E) * (k : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hE) tendsto_natCast_atTop_atTop
    have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-(k : ℝ) * E)) atTop (𝓝 0) := by
      simpa [Function.comp_def, mul_comm] using Real.tendsto_exp_atBot.comp hbot
    have hkexp : Tendsto (fun k : ℕ ↦ (k : ℝ) * Real.exp (-(k : ℝ) * E)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
        simpa [Real.exp_neg] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 := h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hE)
      have hcongr : (fun k : ℕ ↦ (k : ℝ) * Real.exp (-(k : ℝ) * E)) =
          fun k : ℕ ↦ E⁻¹ * ((E * (k : ℝ)) * Real.exp (-(E * (k : ℝ)))) := by
        ext k
        field_simp [hE.ne']
      rw [hcongr]
      simpa using h2.const_mul E⁻¹
    have hcongr : outerQSSSolCrit α E Δ nS = fun k : ℕ ↦
        (nS / (α * (Real.exp (Δ + E) - 1))) * ((k : ℝ) * Real.exp (-(k : ℝ) * E)) +
          (Real.exp Δ * nS / (α * (Real.exp (Δ + E) - 1) * (Real.exp Δ - 1))) *
            Real.exp (-(k : ℝ) * E) := by
      ext k
      rw [outerQSSSolCrit_def]
      ring
    rw [hcongr]
    simpa using (hkexp.const_mul _).add (hexp.const_mul _)
  exact eq_of_isOuterQSSSolution_sub hα Δ σ nS hsol hout (by simpa using htend.sub hout_tend)

/-- Critical outer large-$k$ asymptotics (`\eqref{k large N-k large delta c}`): at
$\Delta = \Delta_c(\sigma)$,
$\tilde{n}_k^{(\mathrm{out})} \sim \frac{n_S}{\alpha(e^{\Delta + E} - 1)} k e^{-k E}$ as
$k \to \infty$. -/
theorem tendsto_outerQSSSolCrit {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : Δ = critDelta α E σ) (nS : ℝ) :
    Tendsto (fun k : ℕ ↦ outerQSSSolCrit α E Δ nS k / ((k : ℝ) * Real.exp (-(k : ℝ) * E)))
      atTop (𝓝 (nS / (α * (Real.exp (Δ + E) - 1)))) := by
  have hΔpos : 0 < Δ := hΔ ▸ critDelta_pos hα hE σ
  have hΔ1 : Real.exp Δ - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hΔpos)).ne'
  have hΔE1 : Real.exp (Δ + E) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (add_pos hΔpos hE))).ne'
  have hev : ∀ᶠ k : ℕ in atTop,
      outerQSSSolCrit α E Δ nS k / ((k : ℝ) * Real.exp (-(k : ℝ) * E)) =
        nS / (α * (Real.exp (Δ + E) - 1)) +
          (Real.exp Δ * nS / (α * (Real.exp (Δ + E) - 1) * (Real.exp Δ - 1))) *
            ((k : ℝ)⁻¹) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [outerQSSSolCrit_def]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : Real.exp (-(k : ℝ) * E) ≠ 0 := Real.exp_ne_zero _
    field_simp [hk_ne, hexp, hα.ne', hΔ1, hΔE1]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := nS / (α * (Real.exp (Δ + E) - 1)))).add (hinv.const_mul _)

end OuterRegion

/-! ### Section 4.2: Inner-Region Boundary Layer and Matched Expansions -/

section InnerRegion

/-- Inner-region stationary recurrence on $\{1, \dots, N\}$ with absorbing boundary
$n_{N+1} = 0$ (Equation `\eqref{eq stationary inner}`). -/
def IsInnerQSSSolution (α E Δ σ nS : ℝ) (N : ℕ) (n : ℕ → ℝ) : Prop :=
  n (N + 1) = 0 ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ N →
      nS * Real.exp (-(k : ℝ) * E) -
          (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * n k +
        α * Real.exp E * n (k + 1) + α * Real.exp Δ * n (k - 1) = 0

theorem isInnerQSSSolution_def (α E Δ σ nS : ℝ) (N : ℕ) (n : ℕ → ℝ) :
    IsInnerQSSSolution α E Δ σ nS N n ↔
      n (N + 1) = 0 ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ N →
          nS * Real.exp (-(k : ℝ) * E) -
              (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * n k +
            α * Real.exp E * n (k + 1) + α * Real.exp Δ * n (k - 1) = 0 :=
  Iff.rfl

/-- Subcritical matched inner solution (`\eqref{asymptotics of n_N sub}`):
$\tilde{n}_k^{(\mathrm{in})} = e^{-k E} A(0) n_S
\bigl(1 - (\varphi(\sigma) e^{-(E+\Delta)})^{N + 1 - k}\bigr)$. -/
noncomputable def innerMatchedSubcrit (α E Δ σ nS : ℝ) (N k : ℕ) : ℝ :=
  Real.exp (-(k : ℝ) * E) * coeffAZero α E Δ σ * nS *
    (1 - (phiRate α E Δ σ * Real.exp (-(E + Δ))) ^ (N + 1 - k))

theorem innerMatchedSubcrit_def (α E Δ σ nS : ℝ) (N k : ℕ) :
    innerMatchedSubcrit α E Δ σ nS N k =
      Real.exp (-(k : ℝ) * E) * coeffAZero α E Δ σ * nS *
        (1 - (phiRate α E Δ σ * Real.exp (-(E + Δ))) ^ (N + 1 - k)) := rfl

/-- `innerMatchedSubcrit` solves the exact inner stationary system `\eqref{eq stationary inner}`
with absorbing boundary $\tilde{n}_{N+1} = 0$. -/
theorem innerMatchedSubcrit_isInnerQSSSolution {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : Δ ≠ critDelta α E σ) (nS : ℝ) (N : ℕ) :
    IsInnerQSSSolution α E Δ σ nS N (innerMatchedSubcrit α E Δ σ nS N) := by
  have hAden : Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0 :=
    (denomAZero_ne_zero_iff hα hE Δ σ).mpr hΔ
  have hquad := phiRate_quadratic hα E Δ σ
  have hEE : Real.exp E * Real.exp (-E) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hΔE : Real.exp Δ * Real.exp E = Real.exp (Δ + E) := (Real.exp_add Δ E).symm
  have hED_inv : Real.exp (-(E + Δ)) * Real.exp (Δ + E) = 1 := by
    rw [← Real.exp_add, show -(E + Δ) + (Δ + E) = 0 by ring, Real.exp_zero]
  refine ⟨by rw [innerMatchedSubcrit_def]; simp, ?_⟩
  intro k hk1 hkN
  simp only [innerMatchedSubcrit_def, exp_neg_succ_mul k E, exp_neg_pred_mul hk1 E]
  set r : ℝ := phiRate α E Δ σ * Real.exp (-(E + Δ))
  have hexp1 : N + 1 - (k - 1) = (N + 1 - k) + 1 := by omega
  have hexp2 : N + 1 - k = (N + 1 - (k + 1)) + 1 := by omega
  set m : ℕ := N + 1 - (k + 1)
  have hpow1 : r ^ (N + 1 - (k - 1)) = r ^ m * r * r := by
    rw [hexp1, hexp2, pow_succ, pow_succ]
  have hpow2 : r ^ (N + 1 - k) = r ^ m * r := by rw [hexp2, pow_succ]
  rw [hpow1, hpow2, coeffAZero_def]
  set A0 : ℝ := (Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1))⁻¹
  have hA_part : 1 - (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * A0 +
      α * Real.exp E * (Real.exp (-E) * A0) + α * Real.exp Δ * (Real.exp E * A0) = 0 := by
    have h1 : α * Real.exp E * (Real.exp (-E) * A0) = α * A0 := by
      calc
        α * Real.exp E * (Real.exp (-E) * A0) = α * (Real.exp E * Real.exp (-E)) * A0 := by ring
        _ = α * A0 := by rw [hEE, mul_one]
    have hA_cancel : A0 * (Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1)) = 1 :=
      inv_mul_cancel₀ hAden
    rw [h1]
    calc
      1 - (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * A0 + α * A0 +
          α * Real.exp Δ * (Real.exp E * A0)
        = 1 - A0 * (Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1)) := by ring
      _ = 0 := by rw [hA_cancel, sub_self]
  have hr_quad : -(Real.exp σ + α * Real.exp E + α * Real.exp Δ) * r +
      α * Real.exp E * Real.exp (-E) + α * Real.exp Δ * Real.exp E * r ^ 2 = 0 := by
    have h1 : α * Real.exp E * Real.exp (-E) = α := by rw [mul_assoc, hEE, mul_one]
    have h2 : α * Real.exp Δ * Real.exp E * r ^ 2 =
        α * phiRate α E Δ σ ^ 2 * Real.exp (-(E + Δ)) := by
      dsimp [r]
      calc
        α * Real.exp Δ * Real.exp E * (phiRate α E Δ σ * Real.exp (-(E + Δ))) ^ 2
          = α * phiRate α E Δ σ ^ 2 *
              (Real.exp (-(E + Δ)) * (Real.exp Δ * Real.exp E)) * Real.exp (-(E + Δ)) := by ring
        _ = α * phiRate α E Δ σ ^ 2 * Real.exp (-(E + Δ)) := by rw [hΔE, hED_inv, mul_one]
    have h3 : (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * r =
        omegaZero α E Δ σ * phiRate α E Δ σ * Real.exp (-(E + Δ)) := by
      dsimp [r]
      rw [omegaZero_def]
      ring
    have h4 : α = α * Real.exp (Δ + E) * Real.exp (-(E + Δ)) := by
      rw [mul_assoc, mul_comm (Real.exp (Δ + E)), hED_inv, mul_one]
    have hfac : -(omegaZero α E Δ σ * phiRate α E Δ σ * Real.exp (-(E + Δ))) +
        α * Real.exp (Δ + E) * Real.exp (-(E + Δ)) +
        α * phiRate α E Δ σ ^ 2 * Real.exp (-(E + Δ)) =
        Real.exp (-(E + Δ)) * (α * phiRate α E Δ σ ^ 2 -
          omegaZero α E Δ σ * phiRate α E Δ σ + α * Real.exp (Δ + E)) := by ring
    rw [neg_mul, h1, h2, h3]
    conv_lhs => arg 1; arg 2; rw [h4]
    rw [hfac, hquad, mul_zero]
  have hsplit : nS * Real.exp (-(k : ℝ) * E) -
      (Real.exp σ + α * Real.exp E + α * Real.exp Δ) *
        (Real.exp (-(k : ℝ) * E) * A0 * nS * (1 - r ^ m * r)) +
      α * Real.exp E *
        (Real.exp (-(k : ℝ) * E) * Real.exp (-E) * A0 * nS * (1 - r ^ m)) +
      α * Real.exp Δ *
        (Real.exp (-(k : ℝ) * E) * Real.exp E * A0 * nS * (1 - r ^ m * r * r)) =
      Real.exp (-(k : ℝ) * E) * nS *
        (1 - (Real.exp σ + α * Real.exp E + α * Real.exp Δ) * A0 +
          α * Real.exp E * (Real.exp (-E) * A0) + α * Real.exp Δ * (Real.exp E * A0)) -
      Real.exp (-(k : ℝ) * E) * A0 * nS * r ^ m *
        (-(Real.exp σ + α * Real.exp E + α * Real.exp Δ) * r +
          α * Real.exp E * Real.exp (-E) + α * Real.exp Δ * Real.exp E * r ^ 2) := by ring
  rw [hsplit, hA_part, hr_quad, mul_zero, mul_zero, sub_zero]

/-- Overlap matching for `innerMatchedSubcrit`: in the boundary-layer coordinate
$m = N - k$, $e^{(N - m) E} \tilde{n}_{N - m}^{(\mathrm{in})} \to A(0) n_S$ and matches the
subcritical outer expansion `outerQSSSol` in the overlap as $m \to \infty$ (with $N = 2m$). -/
theorem tendsto_innerMatchedSubcrit_overlap {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : Δ < critDelta α E σ) (nS : ℝ) :
    Tendsto (fun m : ℕ ↦ Real.exp ((m : ℝ) * E) * innerMatchedSubcrit α E Δ σ nS (2 * m) m)
      atTop (𝓝 (coeffAZero α E Δ σ * nS)) ∧
    Tendsto (fun m : ℕ ↦
        outerQSSSol α E Δ σ nS m / Real.exp (-(m : ℝ) * E) -
          Real.exp ((m : ℝ) * E) * innerMatchedSubcrit α E Δ σ nS (2 * m) m)
      atTop (𝓝 0) := by
  have hcongr : (fun m : ℕ ↦
        Real.exp ((m : ℝ) * E) * innerMatchedSubcrit α E Δ σ nS (2 * m) m) =
      fun m : ℕ ↦ coeffAZero α E Δ σ * nS *
        (1 - (phiRate α E Δ σ * Real.exp (-(E + Δ))) ^ (m + 1)) := by
    ext m; rw [innerMatchedSubcrit_def]
    have hexp : Real.exp ((m : ℝ) * E) * Real.exp (-(m : ℝ) * E) = 1 := by
      rw [← Real.exp_add, show (m : ℝ) * E + -(m : ℝ) * E = 0 by ring, Real.exp_zero]
    rw [show 2 * m + 1 - m = m + 1 by omega]
    calc
      Real.exp ((m : ℝ) * E) * (Real.exp (-(m : ℝ) * E) * coeffAZero α E Δ σ * nS *
          (1 - (phiRate α E Δ σ * Real.exp (-(E + Δ))) ^ (m + 1)))
        = (Real.exp ((m : ℝ) * E) * Real.exp (-(m : ℝ) * E)) * coeffAZero α E Δ σ * nS *
            (1 - (phiRate α E Δ σ * Real.exp (-(E + Δ))) ^ (m + 1)) := by ring
      _ = coeffAZero α E Δ σ * nS *
            (1 - (phiRate α E Δ σ * Real.exp (-(E + Δ))) ^ (m + 1)) := by rw [hexp, one_mul]
  have hinner : Tendsto (fun m : ℕ ↦
        Real.exp ((m : ℝ) * E) * innerMatchedSubcrit α E Δ σ nS (2 * m) m)
      atTop (𝓝 (coeffAZero α E Δ σ * nS)) := by
    rw [hcongr]
    have hr_nonneg : 0 ≤ phiRate α E Δ σ * Real.exp (-(E + Δ)) :=
      mul_nonneg (phiRate_pos hα E Δ σ).le (Real.exp_pos _).le
    have hr_lt : phiRate α E Δ σ * Real.exp (-(E + Δ)) < 1 := by
      rw [← inv_phiRateTwo hα E Δ σ]
      exact inv_lt_one_of_one_lt₀ ((Real.one_lt_exp_iff.mpr hE).trans (exp_lt_phiRateTwo hα E Δ σ))
    have hpow : Tendsto (fun m : ℕ ↦ (phiRate α E Δ σ * Real.exp (-(E + Δ))) ^ (m + 1))
        atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).comp (tendsto_add_atTop_nat 1)
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul (coeffAZero α E Δ σ * nS)
    simpa using hlim
  refine ⟨hinner, ?_⟩
  simpa [sub_self] using (tendsto_outerQSSSol_subcrit hα hE hΔ nS).sub hinner

/-- Evaluation of `innerMatchedSubcrit` at $k = N$ (`\eqref{asymptotics of n_N sub}`). -/
theorem innerMatchedSubcrit_at_N (α E Δ σ M : ℝ) (N : ℕ) :
    innerMatchedSubcrit α E Δ σ (steadySignalFrac E σ * M) N N =
      Real.exp (-(N : ℝ) * E) * coeffAZero α E Δ σ *
        (1 - phiRate α E Δ σ * Real.exp (-(E + Δ))) * steadySignalFrac E σ * M := by
  rw [innerMatchedSubcrit_def, show N + 1 - N = 1 by omega, pow_one]; ring

/-- Supercritical matched inner approximation (`\eqref{asymptotics of n_N super}`):
$\tilde{n}_k^{(\mathrm{in})} = e^{-k E} \varphi(\sigma)^k A(0) B(0) n_S
\bigl(1 - (\varphi(\sigma)^2 e^{-(\Delta + E)})^{N + 1 - k}\bigr)$. -/
noncomputable def innerMatchedSupercrit (α E Δ σ nS : ℝ) (N k : ℕ) : ℝ :=
  Real.exp (-(k : ℝ) * E) * phiRate α E Δ σ ^ k * coeffAZero α E Δ σ * coeffBZero α E Δ σ *
    nS * (1 - (phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))) ^ (N + 1 - k))

theorem innerMatchedSupercrit_def (α E Δ σ nS : ℝ) (N k : ℕ) :
    innerMatchedSupercrit α E Δ σ nS N k =
      Real.exp (-(k : ℝ) * E) * phiRate α E Δ σ ^ k * coeffAZero α E Δ σ *
        coeffBZero α E Δ σ * nS *
        (1 - (phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))) ^ (N + 1 - k)) := rfl

/-- The rescaled supercritical inner profile
$h_m = A(0) B(0) n_S \bigl(1 - (\varphi(\sigma)^2 e^{-(\Delta + E)})^{m+1}\bigr)$ satisfies the
homogeneous inner difference equation with absorbing boundary $h_{-1} = 0$. -/
theorem innerMatchedSupercrit_hom {α : ℝ} (hα : 0 < α) (E Δ σ nS : ℝ) :
    let h : ℕ → ℝ := fun m ↦ coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS *
      (1 - (phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))) ^ (m + 1))
    (-omegaZero α E Δ σ * phiRate α E Δ σ * h 0 + α * Real.exp (Δ + E) * h 1 = 0) ∧
      ∀ m : ℕ, -omegaZero α E Δ σ * phiRate α E Δ σ * h (m + 1) +
        α * phiRate α E Δ σ ^ 2 * h m + α * Real.exp (Δ + E) * h (m + 2) = 0 := by
  intro h
  have hquad := phiRate_quadratic hα E Δ σ
  have hED_inv : Real.exp (-(Δ + E)) * Real.exp (Δ + E) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  set r : ℝ := phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))
  have hr_eq : α * Real.exp (Δ + E) * r = α * phiRate α E Δ σ ^ 2 := by
    dsimp [r]
    calc
      α * Real.exp (Δ + E) * (phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E)))
        = α * phiRate α E Δ σ ^ 2 * (Real.exp (-(Δ + E)) * Real.exp (Δ + E)) := by ring
      _ = α * phiRate α E Δ σ ^ 2 := by rw [hED_inv, mul_one]
  refine ⟨?_, ?_⟩
  · simp only [h]
    change -omegaZero α E Δ σ * phiRate α E Δ σ *
        (coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS * (1 - r ^ 1)) +
      α * Real.exp (Δ + E) *
        (coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS * (1 - r ^ 2)) = 0
    have hsplit : -omegaZero α E Δ σ * phiRate α E Δ σ *
        (coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS * (1 - r ^ 1)) +
      α * Real.exp (Δ + E) *
        (coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS * (1 - r ^ 2)) =
      coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS * (1 - r) *
        (-omegaZero α E Δ σ * phiRate α E Δ σ + α * Real.exp (Δ + E) +
          α * Real.exp (Δ + E) * r) := by ring
    rw [hsplit, hr_eq]
    have hq : -omegaZero α E Δ σ * phiRate α E Δ σ + α * Real.exp (Δ + E) +
        α * phiRate α E Δ σ ^ 2 = 0 := by linarith
    rw [hq, mul_zero]
  · intro m
    simp only [h]
    change -omegaZero α E Δ σ * phiRate α E Δ σ *
        (coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS * (1 - r ^ (m + 2))) +
      α * phiRate α E Δ σ ^ 2 *
        (coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS * (1 - r ^ (m + 1))) +
      α * Real.exp (Δ + E) *
        (coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS * (1 - r ^ (m + 3))) = 0
    have hconst : -omegaZero α E Δ σ * phiRate α E Δ σ +
        α * phiRate α E Δ σ ^ 2 + α * Real.exp (Δ + E) = 0 := by linarith
    have hpow_step : -omegaZero α E Δ σ * phiRate α E Δ σ * r +
        α * phiRate α E Δ σ ^ 2 + α * Real.exp (Δ + E) * r ^ 2 = 0 := by
      have hr2 : α * Real.exp (Δ + E) * r ^ 2 = α * phiRate α E Δ σ ^ 2 * r := by
        calc
          α * Real.exp (Δ + E) * r ^ 2 = (α * Real.exp (Δ + E) * r) * r := by ring
          _ = α * phiRate α E Δ σ ^ 2 * r := by rw [hr_eq]
      have hqr : -omegaZero α E Δ σ * phiRate α E Δ σ * r +
          α * phiRate α E Δ σ ^ 2 * r + α * Real.exp (Δ + E) * r = 0 := by
        linear_combination r * hconst
      rw [hr2]; linarith
    have hsplit : -omegaZero α E Δ σ * phiRate α E Δ σ *
        (coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS * (1 - r ^ (m + 2))) +
      α * phiRate α E Δ σ ^ 2 *
        (coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS * (1 - r ^ (m + 1))) +
      α * Real.exp (Δ + E) *
        (coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS * (1 - r ^ (m + 3))) =
      coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS *
        (-omegaZero α E Δ σ * phiRate α E Δ σ +
          α * phiRate α E Δ σ ^ 2 + α * Real.exp (Δ + E)) -
      coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS * r ^ (m + 1) *
        (-omegaZero α E Δ σ * phiRate α E Δ σ * r +
          α * phiRate α E Δ σ ^ 2 + α * Real.exp (Δ + E) * r ^ 2) := by ring
    rw [hsplit, hconst, hpow_step, mul_zero, mul_zero, sub_zero]

/-- Overlap matching for `innerMatchedSupercrit`: in the boundary-layer coordinate $m = N - k$,
$e^{(N - m) \psi_\Delta(\sigma, E)} \tilde{n}_{N - m}^{(\mathrm{in})} \to A(0) B(0) n_S$ and
matches the supercritical outer expansion `outerQSSSol` in the overlap as $m \to \infty$ (with
$N = 2m$). -/
theorem tendsto_innerMatchedSupercrit_overlap {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : critDelta α E σ < Δ) (nS : ℝ) :
    Tendsto (fun m : ℕ ↦
        Real.exp ((m : ℝ) * psiExponent α E Δ σ) *
          innerMatchedSupercrit α E Δ σ nS (2 * m) m)
      atTop (𝓝 (coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS)) ∧
    Tendsto (fun m : ℕ ↦
        outerQSSSol α E Δ σ nS m / Real.exp (-(m : ℝ) * psiExponent α E Δ σ) -
          Real.exp ((m : ℝ) * psiExponent α E Δ σ) *
            innerMatchedSupercrit α E Δ σ nS (2 * m) m)
      atTop (𝓝 0) := by
  have hφ_pos : 0 < phiRate α E Δ σ := phiRate_pos hα E Δ σ
  have hcongr : (fun m : ℕ ↦
        Real.exp ((m : ℝ) * psiExponent α E Δ σ) *
          innerMatchedSupercrit α E Δ σ nS (2 * m) m) =
      fun m : ℕ ↦ coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS *
        (1 - (phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))) ^ (m + 1)) := by
    ext m; rw [innerMatchedSupercrit_def, psiExponent_def]
    have hpow_exp : phiRate α E Δ σ ^ m = Real.exp ((m : ℝ) * Real.log (phiRate α E Δ σ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hφ_pos, mul_comm]
    have hpsi : Real.exp ((m : ℝ) * (E - Real.log (phiRate α E Δ σ))) *
        (Real.exp (-(m : ℝ) * E) * phiRate α E Δ σ ^ m) = 1 := by
      rw [hpow_exp, ← Real.exp_add, ← Real.exp_add,
        show (m : ℝ) * (E - Real.log (phiRate α E Δ σ)) +
          (-(m : ℝ) * E + (m : ℝ) * Real.log (phiRate α E Δ σ)) = 0 by ring, Real.exp_zero]
    rw [show 2 * m + 1 - m = m + 1 by omega]
    calc
      Real.exp ((m : ℝ) * (E - Real.log (phiRate α E Δ σ))) *
          (Real.exp (-(m : ℝ) * E) * phiRate α E Δ σ ^ m *
            coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS *
            (1 - (phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))) ^ (m + 1)))
        = (Real.exp ((m : ℝ) * (E - Real.log (phiRate α E Δ σ))) *
            (Real.exp (-(m : ℝ) * E) * phiRate α E Δ σ ^ m)) *
            coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS *
            (1 - (phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))) ^ (m + 1)) := by ring
      _ = coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS *
            (1 - (phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))) ^ (m + 1)) := by rw [hpsi, one_mul]
  have hinner : Tendsto (fun m : ℕ ↦
        Real.exp ((m : ℝ) * psiExponent α E Δ σ) *
          innerMatchedSupercrit α E Δ σ nS (2 * m) m)
      atTop (𝓝 (coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS)) := by
    rw [hcongr]
    have hr_nonneg : 0 ≤ phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E)) := by positivity
    have hr_lt : phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E)) < 1 := by
      have hprod := phiRate_mul_phiRateTwo hα E Δ σ
      have h2pos : 0 < phiRateTwo α E Δ σ :=
        (phiRate_pos hα E Δ σ).trans (phiRate_lt_phiRateTwo hα E Δ σ)
      have hrat : phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E)) =
          phiRate α E Δ σ / phiRateTwo α E Δ σ := by
        rw [Real.exp_neg, ← hprod]; field_simp [hφ_pos.ne', h2pos.ne']
      rw [hrat]; exact (div_lt_one h2pos).mpr (phiRate_lt_phiRateTwo hα E Δ σ)
    have hpow : Tendsto (fun m : ℕ ↦ (phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))) ^ (m + 1))
        atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).comp (tendsto_add_atTop_nat 1)
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul
      (coeffAZero α E Δ σ * coeffBZero α E Δ σ * nS)
    simpa using hlim
  refine ⟨hinner, ?_⟩
  simpa [sub_self] using (tendsto_outerQSSSol_supercrit hα hE hΔ nS).sub hinner

/-- Evaluation of `innerMatchedSupercrit` at $k = N$ (`\eqref{asymptotics of n_N super}`),
together with strict positivity for $M > 0$ in the supercritical regime $\Delta > \Delta_c$. -/
theorem innerMatchedSupercrit_at_N {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : critDelta α E σ < Δ) (M : ℝ) (N : ℕ) :
    innerMatchedSupercrit α E Δ σ (steadySignalFrac E σ * M) N N =
      Real.exp (-(N : ℝ) * psiExponent α E Δ σ) * coeffAZero α E Δ σ * coeffBZero α E Δ σ *
        (1 - phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))) * steadySignalFrac E σ * M ∧
      (0 < M → 0 < innerMatchedSupercrit α E Δ σ (steadySignalFrac E σ * M) N N) := by
  rw [innerMatchedSupercrit_def, psiExponent_def]
  have hφ_pos : 0 < phiRate α E Δ σ := phiRate_pos hα E Δ σ
  have hpow_exp : phiRate α E Δ σ ^ N = Real.exp ((N : ℝ) * Real.log (phiRate α E Δ σ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hφ_pos, mul_comm]
  have hpsi : Real.exp (-(N : ℝ) * (E - Real.log (phiRate α E Δ σ))) =
      Real.exp (-(N : ℝ) * E) * phiRate α E Δ σ ^ N := by
    rw [hpow_exp, ← Real.exp_add]; congr 1; ring
  have heq : Real.exp (-(N : ℝ) * E) * phiRate α E Δ σ ^ N * coeffAZero α E Δ σ *
        coeffBZero α E Δ σ * (steadySignalFrac E σ * M) *
        (1 - (phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))) ^ (N + 1 - N)) =
      Real.exp (-(N : ℝ) * (E - Real.log (phiRate α E Δ σ))) * coeffAZero α E Δ σ *
        coeffBZero α E Δ σ * (1 - phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))) *
        steadySignalFrac E σ * M := by
    rw [hpsi, show N + 1 - N = 1 by omega, pow_one]; ring
  refine ⟨heq, fun hM ↦ ?_⟩
  rw [heq]
  have hAB : 0 < coeffAZero α E Δ σ * coeffBZero α E Δ σ := by
    rw [mul_comm, ← coeffGZero_sub_coeffAZero_eq_mul hα hE hΔ.ne']
    exact coeffGZero_sub_coeffAZero_pos_of_gt hα hE hΔ
  have h1r : 0 < 1 - phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E)) := by
    have hprod := phiRate_mul_phiRateTwo hα E Δ σ
    have h2pos : 0 < phiRateTwo α E Δ σ := hφ_pos.trans (phiRate_lt_phiRateTwo hα E Δ σ)
    have hrat : phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E)) =
        phiRate α E Δ σ / phiRateTwo α E Δ σ := by
      rw [Real.exp_neg, ← hprod]
      field_simp [hφ_pos.ne', h2pos.ne']
    rw [sub_pos, hrat]
    exact (div_lt_one h2pos).mpr (phiRate_lt_phiRateTwo hα E Δ σ)
  have hnS : 0 < steadySignalFrac E σ := steadySignalFrac_pos hE σ
  have hexp : 0 < Real.exp (-(N : ℝ) * (E - Real.log (phiRate α E Δ σ))) := Real.exp_pos _
  calc
    0 < (Real.exp (-(N : ℝ) * (E - Real.log (phiRate α E Δ σ))) *
          (coeffAZero α E Δ σ * coeffBZero α E Δ σ)) *
          (1 - phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))) * steadySignalFrac E σ * M := by
      positivity
    _ = Real.exp (-(N : ℝ) * (E - Real.log (phiRate α E Δ σ))) * coeffAZero α E Δ σ *
          coeffBZero α E Δ σ * (1 - phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))) *
          steadySignalFrac E σ * M := by ring

/-- Critical matched inner approximation (`\eqref{asymptotics of n_N crit}`):
$\tilde{n}_k^{(\mathrm{in})} = k e^{-k E} \frac{n_S}{\alpha(e^{\Delta + E} - 1)}
\bigl(1 - e^{-(N + 1 - k)(\Delta + E)}\bigr)$. -/
noncomputable def innerMatchedCrit (α E Δ nS : ℝ) (N k : ℕ) : ℝ :=
  (k : ℝ) * Real.exp (-(k : ℝ) * E) * (nS / (α * (Real.exp (Δ + E) - 1))) *
    (1 - Real.exp (-(((N + 1 - k : ℕ) : ℝ) * (Δ + E))))

theorem innerMatchedCrit_def (α E Δ nS : ℝ) (N k : ℕ) :
    innerMatchedCrit α E Δ nS N k =
      (k : ℝ) * Real.exp (-(k : ℝ) * E) * (nS / (α * (Real.exp (Δ + E) - 1))) *
        (1 - Real.exp (-(((N + 1 - k : ℕ) : ℝ) * (Δ + E)))) := rfl

/-- The rescaled critical inner profile
$h_m = \frac{n_S}{\alpha(e^{\Delta + E} - 1)}\bigl(1 - e^{-(m + 1)(\Delta + E)}\bigr)$ satisfies
Equation `\eqref{eq: delta_c inner homogeneous m}` with absorbing boundary $h_{-1} = 0$. -/
theorem innerMatchedCrit_hom {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : Δ = critDelta α E σ) (nS : ℝ) :
    let h : ℕ → ℝ := fun m ↦ (nS / (α * (Real.exp (Δ + E) - 1))) *
      (1 - Real.exp (-(((m + 1 : ℕ) : ℝ) * (Δ + E))))
    (-omegaZero α E Δ σ * h 0 + α * Real.exp (Δ + E) * h 1 = 0) ∧
      ∀ m : ℕ, -omegaZero α E Δ σ * h (m + 1) +
        α * h m + α * Real.exp (Δ + E) * h (m + 2) = 0 := by
  intro h
  subst hΔ
  have hω : omegaZero α E (critDelta α E σ) σ =
      α * (1 + Real.exp (critDelta α E σ + E)) := by
    rw [omegaZero_def, Real.exp_add, exp_critDelta hα hE σ]
    have hE1 : Real.exp E - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)).ne'
    have hden : α * (Real.exp E - 1) ≠ 0 := mul_ne_zero hα.ne' hE1
    field_simp; ring
  set r : ℝ := Real.exp (-(critDelta α E σ + E))
  have hr_eq : Real.exp (critDelta α E σ + E) * r = 1 := by
    dsimp [r]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpow : ∀ n : ℕ, Real.exp (-(((n : ℕ) : ℝ) * (critDelta α E σ + E))) = r ^ n := fun n ↦ by
    dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  have hpow1 : ∀ n : ℕ,
      Real.exp (-(((n + 1 : ℕ) : ℝ) * (critDelta α E σ + E))) = r ^ n * r := fun n ↦ by
    rw [hpow (n + 1), pow_succ]
  refine ⟨?_, ?_⟩
  · simp only [h]
    rw [hpow1 0, hpow1 1, pow_zero, one_mul, pow_one, hω]
    have hsplit : -(α * (1 + Real.exp (critDelta α E σ + E))) *
        ((nS / (α * (Real.exp (critDelta α E σ + E) - 1))) * (1 - r)) +
      α * Real.exp (critDelta α E σ + E) *
        ((nS / (α * (Real.exp (critDelta α E σ + E) - 1))) * (1 - r * r)) =
      α * (nS / (α * (Real.exp (critDelta α E σ + E) - 1))) * (1 - r) *
        (-(1 + Real.exp (critDelta α E σ + E)) +
          Real.exp (critDelta α E σ + E) + Real.exp (critDelta α E σ + E) * r) := by ring
    rw [hsplit, hr_eq]
    have h0 : -(1 + Real.exp (critDelta α E σ + E)) +
        Real.exp (critDelta α E σ + E) + 1 = 0 := by ring
    rw [h0, mul_zero]
  · intro m
    simp only [h]
    rw [hpow1 (m + 1), hpow1 m, hpow1 (m + 2), pow_succ r (m + 1), pow_succ r m, hω]
    have halg : ∀ C r₀ rm : ℝ,
        -(α * (1 + Real.exp (critDelta α E σ + E))) * (C * (1 - rm * r₀ * r₀)) +
          α * (C * (1 - rm * r₀)) +
          α * Real.exp (critDelta α E σ + E) * (C * (1 - rm * r₀ * r₀ * r₀)) =
        α * C * rm * r₀ *
          (r₀ - 1 + Real.exp (critDelta α E σ + E) * r₀ -
            (Real.exp (critDelta α E σ + E) * r₀) * r₀) := fun C r₀ rm ↦ by ring
    rw [halg, hr_eq]
    ring

/-- Overlap matching for `innerMatchedCrit`: as $m \to \infty$,
$\frac{e^{m E}}{m} \tilde{n}_m^{(\mathrm{in})}(2 m) \to \frac{n_S}{\alpha(e^{\Delta + E} - 1)}$. -/
theorem tendsto_innerMatchedCrit_overlap {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : Δ = critDelta α E σ) (nS : ℝ) :
    Tendsto (fun m : ℕ ↦
        (Real.exp ((m : ℝ) * E) / (m : ℝ)) * innerMatchedCrit α E Δ nS (2 * m) m)
      atTop (𝓝 (nS / (α * (Real.exp (Δ + E) - 1)))) := by
  have hev : ∀ᶠ m : ℕ in atTop,
      (Real.exp ((m : ℝ) * E) / (m : ℝ)) * innerMatchedCrit α E Δ nS (2 * m) m =
        (nS / (α * (Real.exp (Δ + E) - 1))) *
          (1 - Real.exp (-(((m + 1 : ℕ) : ℝ) * (Δ + E)))) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [innerMatchedCrit_def]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : Real.exp ((m : ℝ) * E) * Real.exp (-(m : ℝ) * E) = 1 := by
      rw [← Real.exp_add, show (m : ℝ) * E + -(m : ℝ) * E = 0 by ring, Real.exp_zero]
    rw [show 2 * m + 1 - m = m + 1 by omega]
    calc
      (Real.exp ((m : ℝ) * E) / (m : ℝ)) *
          ((m : ℝ) * Real.exp (-(m : ℝ) * E) * (nS / (α * (Real.exp (Δ + E) - 1))) *
            (1 - Real.exp (-(((m + 1 : ℕ) : ℝ) * (Δ + E)))))
        = ((m : ℝ) / (m : ℝ)) * (Real.exp ((m : ℝ) * E) * Real.exp (-(m : ℝ) * E)) *
            (nS / (α * (Real.exp (Δ + E) - 1))) *
            (1 - Real.exp (-(((m + 1 : ℕ) : ℝ) * (Δ + E)))) := by ring
      _ = (nS / (α * (Real.exp (Δ + E) - 1))) *
            (1 - Real.exp (-(((m + 1 : ℕ) : ℝ) * (Δ + E)))) := by
          rw [div_self hm_ne, hexp, one_mul, one_mul]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hΔE_pos : 0 < Δ + E := add_pos (hΔ ▸ critDelta_pos hα hE σ) hE
  have hbot : Tendsto (fun m : ℕ ↦ -(((m + 1 : ℕ) : ℝ) * (Δ + E))) atTop atBot := by
    have h1 : Tendsto (fun m : ℕ ↦ -(Δ + E) * ((m + 1 : ℕ) : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hΔE_pos)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    refine h1.congr fun m ↦ ?_
    ring
  have hexp : Tendsto (fun m : ℕ ↦ Real.exp (-(((m + 1 : ℕ) : ℝ) * (Δ + E)))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hbot
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul
    (nS / (α * (Real.exp (Δ + E) - 1)))
  simpa using hlim

/-- Evaluation of `innerMatchedCrit` at $k = N$ (`\eqref{asymptotics of n_N crit}`). -/
theorem innerMatchedCrit_at_N {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : Δ = critDelta α E σ) (M : ℝ) (N : ℕ) :
    innerMatchedCrit α E Δ (steadySignalFrac E σ * M) N N =
      (N : ℝ) * Real.exp (-(N : ℝ) * E) *
        (steadySignalFrac E σ * M / (α * Real.exp (E + Δ))) := by
  rw [innerMatchedCrit_def]
  have hidx : N + 1 - N = 1 := by omega
  rw [hidx]
  simp only [Nat.cast_one, one_mul]
  have hΔpos : 0 < Δ := hΔ ▸ critDelta_pos hα hE σ
  have hΔE1 : Real.exp (E + Δ) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (add_pos hE hΔpos))).ne'
  have hα0 : α ≠ 0 := hα.ne'
  have hcomm : Δ + E = E + Δ := add_comm Δ E
  have hne : Real.exp (E + Δ) ≠ 0 := Real.exp_ne_zero _
  rw [hcomm, Real.exp_neg]
  field_simp [hα0, hΔE1, hne]

end InnerRegion

/-! ### Section 4.3: Formal Discrimination Constants $C_1, C_2$ and Response Probabilities -/

section DiscriminationConstants

/-- Subcritical formal discrimination constant $C_1$ (Equation `\eqref{formal p res sub}`). -/
noncomputable def discrConstSubcrit (α E Δ σ : ℝ) : ℝ :=
  (α * Real.exp Δ * coeffAZero α E Δ σ * steadySignalFrac E σ *
    (1 - phiRate α E Δ σ * Real.exp (-(E + Δ))))⁻¹

theorem discrConstSubcrit_def (α E Δ σ : ℝ) :
    discrConstSubcrit α E Δ σ =
      (α * Real.exp Δ * coeffAZero α E Δ σ * steadySignalFrac E σ *
        (1 - phiRate α E Δ σ * Real.exp (-(E + Δ))))⁻¹ := rfl

/-- Supercritical formal discrimination constant $C_2$ (Equation `\eqref{formal p super}`). -/
noncomputable def discrConstSupercrit (α E Δ σ : ℝ) : ℝ :=
  (steadySignalFrac E σ * α * Real.exp Δ * (coeffGZero α E Δ σ - coeffAZero α E Δ σ) *
    (1 - phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))))⁻¹

theorem discrConstSupercrit_def (α E Δ σ : ℝ) :
    discrConstSupercrit α E Δ σ =
      (steadySignalFrac E σ * α * Real.exp Δ * (coeffGZero α E Δ σ - coeffAZero α E Δ σ) *
        (1 - phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))))⁻¹ := rfl

private lemma one_sub_phiRate_mul_exp_pos {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    0 < 1 - phiRate α E Δ σ * Real.exp (-(E + Δ)) := by
  rw [sub_pos, ← inv_phiRateTwo hα E Δ σ]
  exact inv_lt_one_of_one_lt₀ ((Real.one_lt_exp_iff.mpr hE).trans (exp_lt_phiRateTwo hα E Δ σ))

private lemma one_sub_phiRate_sq_mul_exp_pos {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    0 < 1 - phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E)) := by
  have hφ_pos : 0 < phiRate α E Δ σ := phiRate_pos hα E Δ σ
  have hprod := phiRate_mul_phiRateTwo hα E Δ σ
  have h2pos : 0 < phiRateTwo α E Δ σ := hφ_pos.trans (phiRate_lt_phiRateTwo hα E Δ σ)
  have hrat : phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E)) =
      phiRate α E Δ σ / phiRateTwo α E Δ σ := by
    rw [Real.exp_neg, ← hprod]
    field_simp [hφ_pos.ne', h2pos.ne']
  rw [sub_pos, hrat]
  exact (div_lt_one h2pos).mpr (phiRate_lt_phiRateTwo hα E Δ σ)

/-- Positivity of $C_1$ in the subcritical regime $\Delta < \Delta_c(\sigma)$. -/
theorem discrConstSubcrit_pos {α E Δ σ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ < critDelta α E σ) : 0 < discrConstSubcrit α E Δ σ := by
  rw [discrConstSubcrit_def, inv_pos]
  have hA := coeffAZero_pos_of_lt hα hE hΔ
  have hnS := steadySignalFrac_pos hE σ
  have h1 := one_sub_phiRate_mul_exp_pos hα hE Δ σ
  positivity

/-- Positivity of $C_2$ in the supercritical regime $\Delta > \Delta_c(\sigma)$. -/
theorem discrConstSupercrit_pos {α E Δ σ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) : 0 < discrConstSupercrit α E Δ σ := by
  rw [discrConstSupercrit_def, inv_pos]
  have hnS := steadySignalFrac_pos hE σ
  have hGA := coeffGZero_sub_coeffAZero_pos_of_gt hα hE hΔ
  have h1 := one_sub_phiRate_sq_mul_exp_pos hα E Δ σ
  positivity

/-- Equivalence of $C_2$ with the matched inner-outer formula using $A(0) B(0)$. -/
theorem discrConstSupercrit_eq {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : Δ ≠ critDelta α E σ) :
    discrConstSupercrit α E Δ σ =
      (steadySignalFrac E σ * α * Real.exp Δ * coeffAZero α E Δ σ * coeffBZero α E Δ σ *
        (1 - phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E))))⁻¹ := by
  rw [discrConstSupercrit_def, coeffGZero_sub_coeffAZero_eq_mul hα hE hΔ]
  ring_nf

/-- Subcritical formal response probability (`\eqref{formal p res sub}`). -/
noncomputable def formalRespProbSubcrit (α E Δ b : ℝ) (N : ℕ) (σ : ℝ) : ℝ :=
  (1 + discrConstSubcrit α E Δ σ * Real.exp ((N : ℝ) * (E - b)))⁻¹

theorem formalRespProbSubcrit_def (α E Δ b : ℝ) (N : ℕ) (σ : ℝ) :
    formalRespProbSubcrit α E Δ b N σ =
      (1 + discrConstSubcrit α E Δ σ * Real.exp ((N : ℝ) * (E - b)))⁻¹ := rfl

/-- Critical formal response probability (`\eqref{formal p res crit}`, repaired with the exact
$e^E$ factor from `\eqref{asymptotics of n_N crit}`):
$p_{\mathrm{res}}(\sigma) \approx (1 + \frac{e^E}{\overline{n}_S} \frac{e^{N(E - b)}}{N})^{-1}$. -/
noncomputable def formalRespProbCrit (E b : ℝ) (N : ℕ) (σ : ℝ) : ℝ :=
  (1 + (Real.exp E / steadySignalFrac E σ) *
    (Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)))⁻¹

theorem formalRespProbCrit_def (E b : ℝ) (N : ℕ) (σ : ℝ) :
    formalRespProbCrit E b N σ =
      (1 + (Real.exp E / steadySignalFrac E σ) *
        (Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)))⁻¹ := rfl

/-- Supercritical formal response probability (`\eqref{formal p super}`). -/
noncomputable def formalRespProbSupercrit (α E Δ b : ℝ) (N : ℕ) (σ : ℝ) : ℝ :=
  (1 + discrConstSupercrit α E Δ σ * Real.exp ((N : ℝ) * (psiExponent α E Δ σ - b)))⁻¹

theorem formalRespProbSupercrit_def (α E Δ b : ℝ) (N : ℕ) (σ : ℝ) :
    formalRespProbSupercrit α E Δ b N σ =
      (1 + discrConstSupercrit α E Δ σ *
        Real.exp ((N : ℝ) * (psiExponent α E Δ σ - b)))⁻¹ := rfl

/-- Piecewise matched formal response probability across subcritical, critical, and supercritical
regimes. -/
noncomputable def formalRespProb (α E Δ b : ℝ) (N : ℕ) (σ : ℝ) : ℝ :=
  if Δ < critDelta α E σ then formalRespProbSubcrit α E Δ b N σ
  else if Δ = critDelta α E σ then formalRespProbCrit E b N σ
  else formalRespProbSupercrit α E Δ b N σ

theorem formalRespProb_def (α E Δ b : ℝ) (N : ℕ) (σ : ℝ) :
    formalRespProb α E Δ b N σ =
      if Δ < critDelta α E σ then formalRespProbSubcrit α E Δ b N σ
      else if Δ = critDelta α E σ then formalRespProbCrit E b N σ
      else formalRespProbSupercrit α E Δ b N σ := rfl

private lemma tendsto_inv_one_add_exp_zero {C r : ℝ} (hC : 0 < C) (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦ (1 + C * Real.exp ((N : ℝ) * r))⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ Real.exp ((N : ℝ) * r)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hr)
  exact tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop (h1.const_mul_atTop hC))

private lemma tendsto_inv_one_add_exp_one {C r : ℝ} (hr : r < 0) :
    Tendsto (fun N : ℕ ↦ (1 + C * Real.exp ((N : ℝ) * r))⁻¹) atTop (𝓝 1) := by
  have hbot : Tendsto (fun N : ℕ ↦ (N : ℝ) * r) atTop atBot :=
    tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hr
  have hexp : Tendsto (fun N : ℕ ↦ Real.exp ((N : ℝ) * r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hbot
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add (hexp.const_mul C)).inv₀ (by norm_num)
  simpa using hlim

/-- Subcritical threshold limit of `formalRespProbSubcrit`: $0$ for $b < E$ and $1$ for
$b > E$. -/
theorem tendsto_formalRespProbSubcrit {α E Δ b σ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ < critDelta α E σ) :
    (b < E → Tendsto (fun N : ℕ ↦ formalRespProbSubcrit α E Δ b N σ) atTop (𝓝 0)) ∧
      (E < b → Tendsto (fun N : ℕ ↦ formalRespProbSubcrit α E Δ b N σ) atTop (𝓝 1)) := by
  simp only [formalRespProbSubcrit_def]
  exact ⟨fun hb ↦ tendsto_inv_one_add_exp_zero (discrConstSubcrit_pos hα hE hΔ) (sub_pos.mpr hb),
    fun hb ↦ tendsto_inv_one_add_exp_one (sub_neg.mpr hb)⟩

/-- Supercritical threshold limit of `formalRespProbSupercrit`: $0$ for
$b < \psi_\Delta(\sigma, E)$ and $1$ for $b > \psi_\Delta(\sigma, E)$. -/
theorem tendsto_formalRespProbSupercrit {α E Δ b σ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) :
    (b < psiExponent α E Δ σ →
        Tendsto (fun N : ℕ ↦ formalRespProbSupercrit α E Δ b N σ) atTop (𝓝 0)) ∧
      (psiExponent α E Δ σ < b →
        Tendsto (fun N : ℕ ↦ formalRespProbSupercrit α E Δ b N σ) atTop (𝓝 1)) := by
  simp only [formalRespProbSupercrit_def]
  exact ⟨fun hb ↦ tendsto_inv_one_add_exp_zero (discrConstSupercrit_pos hα hE hΔ) (sub_pos.mpr hb),
    fun hb ↦ tendsto_inv_one_add_exp_one (sub_neg.mpr hb)⟩

/-- Critical threshold limit of `formalRespProbCrit`: $0$ for $b < E$ and $1$ for $E \le b$. -/
theorem tendsto_formalRespProbCrit {E b σ : ℝ} (hE : 0 < E) :
    (b < E → Tendsto (fun N : ℕ ↦ formalRespProbCrit E b N σ) atTop (𝓝 0)) ∧
      (E ≤ b → Tendsto (fun N : ℕ ↦ formalRespProbCrit E b N σ) atTop (𝓝 1)) := by
  set C : ℝ := Real.exp E / steadySignalFrac E σ
  have hC : 0 < C := div_pos (Real.exp_pos _) (steadySignalFrac_pos hE σ)
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · simp only [formalRespProbCrit_def]
    have hr : 0 < E - b := sub_pos.mpr hb
    have hexp_div : Tendsto (fun N : ℕ ↦ Real.exp ((N : ℝ) * (E - b)) / (N : ℝ))
        atTop atTop := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.exp x / x) atTop atTop :=
        Real.tendsto_exp_div_pow_atTop 1 |>.congr (fun x ↦ by simp)
      have h2 := h1.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hr)
      have hcongr : (fun N : ℕ ↦ Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)) =
          fun N : ℕ ↦ (E - b) * (Real.exp ((N : ℝ) * (E - b)) / ((N : ℝ) * (E - b))) := by
        ext N
        field_simp [hr.ne']
      rw [hcongr]
      exact h2.const_mul_atTop hr
    exact tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop (hexp_div.const_mul_atTop hC))
  · simp only [formalRespProbCrit_def]
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun N : ℕ ↦ Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)) atTop (𝓝 0) := by
      rcases eq_or_lt_of_le hb with hEq | hlt
      · refine hinv.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N _
        simp [hEq, div_eq_mul_inv]
      · have hexp : Tendsto (fun N : ℕ ↦ Real.exp ((N : ℝ) * (E - b))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.mpr hlt))
        simpa [div_eq_mul_inv] using hexp.mul hinv
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).add (hdiv.const_mul C)).inv₀ (by norm_num)
    simpa [C] using hlim

/-- Discrepancy at `main.tex:1036`: the critical formula in `main.tex:1036` omits the factor
$e^E$ in `(1 + (e^E / steadySignalFrac E σ) * (e^{N(E - b)} / N))⁻¹` required by
`\eqref{asymptotics of n_N crit}` (`innerMatchedCrit_at_N`) and confirmed in
`FiniteNetworkAsymptotics.lean`. For all $E > 0$ and $N \ge 1$, the two expressions differ. -/
theorem formalRespProbCrit_written_erratum {E b σ : ℝ} (hE : 0 < E) {N : ℕ} (hN : 1 ≤ N) :
    formalRespProbCrit E b N σ ≠
      (1 + (1 / steadySignalFrac E σ) * (Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)))⁻¹ := by
  rw [formalRespProbCrit_def]
  have hnS : 0 < steadySignalFrac E σ := steadySignalFrac_pos hE σ
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hfac : 0 < Real.exp ((N : ℝ) * (E - b)) / (N : ℝ) := div_pos (Real.exp_pos _) hNpos
  have he : 1 < Real.exp E := Real.one_lt_exp_iff.mpr hE
  have hpre : 1 / steadySignalFrac E σ < Real.exp E / steadySignalFrac E σ :=
    div_lt_div_of_pos_right he hnS
  have hterm :
      (1 / steadySignalFrac E σ) * (Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)) <
        (Real.exp E / steadySignalFrac E σ) * (Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)) :=
    mul_lt_mul_of_pos_right hpre hfac
  have hden1 :
      0 < 1 + (1 / steadySignalFrac E σ) * (Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)) := by
    positivity
  have hden2 :
      1 + (1 / steadySignalFrac E σ) * (Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)) <
        1 + (Real.exp E / steadySignalFrac E σ) * (Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)) := by
    linarith
  exact ((inv_lt_inv₀ (hden1.trans hden2) hden1).mpr hden2).ne

private lemma tendsto_log_rate_of_exp {C r : ℝ} (hC : 0 < C) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log (1 / (1 + C * Real.exp ((N : ℝ) * r))⁻¹ - 1))
      atTop (𝓝 r) := by
  have hev : ∀ᶠ N : ℕ in atTop,
      (1 / (N : ℝ)) * Real.log (1 / (1 + C * Real.exp ((N : ℝ) * r))⁻¹ - 1) =
        r + (1 / (N : ℝ)) * Real.log C := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hexp : 1 / (1 + C * Real.exp ((N : ℝ) * r))⁻¹ - 1 = C * Real.exp ((N : ℝ) * r) := by
      rw [one_div, inv_inv, add_sub_cancel_left]
    rw [hexp, Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp]
    field_simp [hN_pos.ne']
    ring
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hinv : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.add (hinv.mul_const (Real.log C))

/-- The matched formal response probability `formalRespProb` exhibits strong discrimination
(`HasStrongDiscrimination`) whenever $\alpha, E > 0$ and $\max\{E - \Delta, 0\} < b < E$. -/
theorem hasStrongDiscrimination_formalRespProb {α E Δ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hb_gt : max (E - Δ) 0 < b) (hb_lt : b < E) :
    HasStrongDiscrimination b (formalRespProb α E Δ b) := by
  rw [hasStrongDiscrimination_iff]
  refine ⟨lambdaExponent α E Δ, ?_, ?_, ?_⟩
  · intro σ
    rcases lt_trichotomy Δ (critDelta α E σ) with hlt | heq | hgt
    · rw [lambdaExponent_of_lt hlt]
      have hcongr : (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log (1 / formalRespProb α E Δ b N σ - 1)) =
          fun N : ℕ ↦ (1 / (N : ℝ)) *
            Real.log (1 / (1 + discrConstSubcrit α E Δ σ *
              Real.exp ((N : ℝ) * (E - b)))⁻¹ - 1) := by
        ext N
        rw [formalRespProb_def, ite_eq_left hlt, formalRespProbSubcrit_def]
      rw [hcongr]
      exact tendsto_log_rate_of_exp (discrConstSubcrit_pos hα hE hlt)
    · have hnot : ¬ Δ < critDelta α E σ := not_lt_of_ge heq.symm.le
      rw [lambdaExponent_of_not_lt hnot, psiExponent_eq_E_of_eq hα hE heq]
      set C : ℝ := Real.exp E / steadySignalFrac E σ
      have hC : 0 < C := div_pos (Real.exp_pos _) (steadySignalFrac_pos hE σ)
      have hev : ∀ᶠ N : ℕ in atTop,
          (1 / (N : ℝ)) * Real.log (1 / formalRespProb α E Δ b N σ - 1) =
            (E - b) + (1 / (N : ℝ)) * Real.log C - (1 / (N : ℝ)) * Real.log N := by
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        rw [formalRespProb_def, ite_eq_right hnot, ite_eq_left heq, formalRespProbCrit_def]
        have h1 : 1 / (1 + C * (Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)))⁻¹ - 1 =
            (C * Real.exp ((N : ℝ) * (E - b))) / (N : ℝ) := by
          rw [one_div, inv_inv, add_sub_cancel_left, mul_div_assoc']
        rw [h1, Real.log_div (mul_pos hC (Real.exp_pos _)).ne' hN_pos.ne',
          Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp, one_div, mul_sub, mul_add,
          inv_mul_cancel_left₀ hN_pos.ne']
        ring
      refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
      have hinv : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hlogN : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log N) atTop (𝓝 0) := by
        have h1 : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h2 := h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
        have hevN : ∀ᶠ N : ℕ in atTop,
            (1 / (N : ℝ)) * Real.log N = Real.log N * Real.exp (-Real.log N) := by
          filter_upwards [eventually_ge_atTop 1] with N hN
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
          rw [Real.exp_neg, Real.exp_log hN_pos]
          ring
        exact Tendsto.congr' (hevN.mono fun _ h ↦ h.symm) h2
      simpa using ((tendsto_const_nhds.add (hinv.mul_const (Real.log C))).sub hlogN)
    · have hnot : ¬ Δ < critDelta α E σ := not_lt_of_gt hgt
      rw [lambdaExponent_of_not_lt hnot]
      have hcongr : (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log (1 / formalRespProb α E Δ b N σ - 1)) =
          fun N : ℕ ↦ (1 / (N : ℝ)) *
            Real.log (1 / (1 + discrConstSupercrit α E Δ σ *
              Real.exp ((N : ℝ) * (psiExponent α E Δ σ - b)))⁻¹ - 1) := by
        ext N
        rw [formalRespProb_def, ite_eq_right hnot, ite_eq_right hgt.ne',
          formalRespProbSupercrit_def]
      rw [hcongr]
      exact tendsto_log_rate_of_exp (discrConstSupercrit_pos hα hE hgt)
  · obtain ⟨σc, ⟨hlam_c, hcrit_c⟩, _⟩ :=
      (existsUnique_critSigma_iff hα hE Δ b).mpr ⟨hb_gt, hb_lt⟩
    refine ⟨σc, σc + 1, ?_⟩
    have hlt : lambdaExponent α E Δ σc < lambdaExponent α E Δ (σc + 1) := by
      rw [hlam_c]
      by_cases hlt2 : Δ < critDelta α E (σc + 1)
      · rw [lambdaExponent_of_lt hlt2]
        exact hb_lt
      · rw [lambdaExponent_of_not_lt hlt2]
        have hψc : psiExponent α E Δ σc = b := by
          rwa [lambdaExponent_of_not_lt (not_lt_of_gt hcrit_c)] at hlam_c
        rw [← hψc]
        exact strictMono_psiExponent hα E Δ (lt_add_one σc)
    exact hlt.ne
  · obtain ⟨σc, ⟨hlam_c, _⟩, _⟩ :=
      (existsUnique_critSigma_iff hα hE Δ b).mpr ⟨hb_gt, hb_lt⟩
    exact ⟨σc, hlam_c⟩

end DiscriminationConstants

end Papers.arxiv_2508_19983
