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

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Algebra.Order.Field

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Kinetic Proofreading Parameters, Cycle Detailed Balance, and Critical Thresholds

This module formalizes the kinetic rate definitions, Wegscheider cycle detailed-balance ratio,
characteristic growth rates, critical threshold $\Delta_c(\sigma)$, decay exponent
$\lambda_\Delta(\sigma, E)$, and strong discrimination predicate from Section 2 and Section 4.3
of E. Franco and J. J. L. Velázquez, *Critical lack of equilibrium in stochastic kinetic
proofreading* (`arXiv:2508.19983`).

## Main declarations

- `Papers.arxiv_2508_19983.ligandEnergy`, `Papers.arxiv_2508_19983.attachmentRate`,
  `Papers.arxiv_2508_19983.detachmentRate`, `Papers.arxiv_2508_19983.phosphorylationRate`,
  `Papers.arxiv_2508_19983.dephosphorylationRate`,
  `Papers.arxiv_2508_19983.cycleLackOfDetailedBalance`: reaction rates and cycle ratio $e^\Delta$.
- `Papers.arxiv_2508_19983.seriesSN`: truncated attachment sum $\sum_{k=1}^N e^{-k E}$.
- `Papers.arxiv_2508_19983.omegaZero`, `Papers.arxiv_2508_19983.omegaDisc`,
  `Papers.arxiv_2508_19983.phiRate`, `Papers.arxiv_2508_19983.phiRateTwo`,
  `Papers.arxiv_2508_19983.critDelta`, `Papers.arxiv_2508_19983.psiExponent`,
  `Papers.arxiv_2508_19983.lambdaExponent`: characteristic roots and critical threshold
  $\Delta_c(\sigma)$.
- `Papers.arxiv_2508_19983.steadySignalFrac`, `Papers.arxiv_2508_19983.coeffAZero`,
  `Papers.arxiv_2508_19983.coeffBZero`, `Papers.arxiv_2508_19983.coeffGZero`,
  `Papers.arxiv_2508_19983.HasStrongDiscrimination`,
  `Papers.arxiv_2508_19983.not_hasStrongDiscrimination_of_tendsto_const`,
  `Papers.arxiv_2508_19983.hasStrongDiscrimination_logistic_witness`: quasi-steady-state
  constants and strong discrimination condition.
- `Papers.arxiv_2508_19983.strictAnti_phiRate`, `Papers.arxiv_2508_19983.hasDerivAt_phiRate`,
  `Papers.arxiv_2508_19983.strictMono_psiExponent`,
  `Papers.arxiv_2508_19983.tendsto_psiExponent_atTop`,
  `Papers.arxiv_2508_19983.tendsto_psiExponent_atBot`,
  `Papers.arxiv_2508_19983.existsUnique_critSigma_iff`,
  `Papers.arxiv_2508_19983.tendsto_psiExponent_atTop_delta`: monotonicity, binding-energy
  limits, unique critical energy $\sigma_c$, and large-$\Delta$ limit.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`):
- Section 2.1: energies $E_k = \sigma + k E$, rates $K_{R_1^{(k)}},
  K_{-R_1^{(k)}}, K_{R_2^{(k)}}, K_{-R_2^{(k)}}$, `\label{lack of db}`
  (`cycleLackOfDetailedBalance_eq_exp`), $S_N(E)$ (`seriesSN_eq_div`).
- Section 2.2: `\label{def:strong discr}` (`HasStrongDiscrimination`), `\label{Delta_c}`.
- Section 2.3 & Section 4.3: `\label{varphi}`, `\label{conditions on b}`
  (`tendsto_psiExponent_atTop`, `tendsto_psiExponent_atBot`, `existsUnique_critSigma_iff`).
- Section 4.1 & Section 6: `\label{overline nS}` (`steadySignalFrac`), $A(0)$, $B(0)$, $G$
  (`coeffGZero_sub_coeffAZero_eq_mul`).

## Formalization notes

In Section 2.3 (line 454 of `main.tex`), it is claimed that $\lim_{\Delta \to \infty}
\psi_\Delta(\sigma, E) = E$ for fixed $\alpha, \sigma, E > 0$. In fact, as $\Delta \to \infty$
with $\alpha, \sigma, E$ fixed, $\varphi(\sigma) \to e^E$ and therefore
$\lim_{\Delta \to \infty} \psi_\Delta(\sigma, E) = 0$ (`tendsto_psiExponent_atTop_delta`).
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2508_19983

/-! ### Energies, Rates, and Cycle Detailed-Balance Ratio -/

section RatesAndCycles

/-- Energy $E_k = \sigma + k E$ of the $k$-th phosphorylated ligand-receptor complex ($E_S = 0$). -/
noncomputable def ligandEnergy (σ E : ℝ) (k : ℕ) : ℝ := σ + (k : ℝ) * E

theorem ligandEnergy_def (σ E : ℝ) (k : ℕ) : ligandEnergy σ E k = σ + (k : ℝ) * E := rfl

@[simp, grind =]
theorem ligandEnergy_zero (σ E : ℝ) : ligandEnergy σ E 0 = σ := by simp [ligandEnergy_def]

/-- Attachment rate $K_{R_1^{(k)}} = e^{-E_k} e^\sigma = e^{-k E}$ for $S \to C_k$. -/
noncomputable def attachmentRate (E : ℝ) (k : ℕ) : ℝ := Real.exp (- (k : ℝ) * E)

theorem attachmentRate_def (E : ℝ) (k : ℕ) :
    attachmentRate E k = Real.exp (- (k : ℝ) * E) := rfl

@[simp, grind =]
theorem attachmentRate_zero (E : ℝ) : attachmentRate E 0 = 1 := by simp [attachmentRate_def]

theorem attachmentRate_pos (E : ℝ) (k : ℕ) : 0 < attachmentRate E k := Real.exp_pos _

/-- Detachment rate $K_{-R_1^{(k)}} = e^\sigma$ for $C_k \to S$. -/
noncomputable def detachmentRate (σ : ℝ) : ℝ := Real.exp σ

theorem detachmentRate_def (σ : ℝ) : detachmentRate σ = Real.exp σ := rfl

theorem detachmentRate_pos (σ : ℝ) : 0 < detachmentRate σ := Real.exp_pos σ

/-- Phosphorylation rate $K_{R_2^{(k)}} = \alpha e^\Delta$ for $C_k \to C_{k+1}$. -/
noncomputable def phosphorylationRate (α Δ : ℝ) : ℝ := α * Real.exp Δ

theorem phosphorylationRate_def (α Δ : ℝ) : phosphorylationRate α Δ = α * Real.exp Δ := rfl

theorem phosphorylationRate_pos {α : ℝ} (hα : 0 < α) (Δ : ℝ) : 0 < phosphorylationRate α Δ :=
  mul_pos hα (Real.exp_pos Δ)

/-- Dephosphorylation rate $K_{-R_2^{(k)}} = \alpha e^{E_k - E_{k-1}} = \alpha e^E$ for
$C_k \to C_{k-1}$. -/
noncomputable def dephosphorylationRate (α E : ℝ) : ℝ := α * Real.exp E

theorem dephosphorylationRate_def (α E : ℝ) : dephosphorylationRate α E = α * Real.exp E := rfl

theorem dephosphorylationRate_pos {α : ℝ} (hα : 0 < α) (E : ℝ) : 0 < dephosphorylationRate α E :=
  mul_pos hα (Real.exp_pos E)

/-- Wegscheider product ratio around the elementary cycle $S \to C_k \to C_{k+1} \to S$. -/
noncomputable def cycleLackOfDetailedBalance (α E Δ σ : ℝ) (k : ℕ) : ℝ :=
  (attachmentRate E k * phosphorylationRate α Δ * detachmentRate σ) /
    (detachmentRate σ * dephosphorylationRate α E * attachmentRate E (k + 1))

theorem cycleLackOfDetailedBalance_def (α E Δ σ : ℝ) (k : ℕ) :
    cycleLackOfDetailedBalance α E Δ σ k =
      (attachmentRate E k * phosphorylationRate α Δ * detachmentRate σ) /
        (detachmentRate σ * dephosphorylationRate α E * attachmentRate E (k + 1)) := rfl

/-- For every elementary cycle $\omega_k$, the Wegscheider product ratio equals $e^\Delta$. -/
@[simp]
theorem cycleLackOfDetailedBalance_eq_exp {α : ℝ} (hα : α ≠ 0) (E Δ σ : ℝ) (k : ℕ) :
    cycleLackOfDetailedBalance α E Δ σ k = Real.exp Δ := by
  rw [cycleLackOfDetailedBalance_def, attachmentRate_def, attachmentRate_def,
    phosphorylationRate_def, detachmentRate_def, dephosphorylationRate_def]
  have hS : Real.exp σ ≠ 0 := Real.exp_ne_zero σ
  have hE : Real.exp E ≠ 0 := Real.exp_ne_zero E
  have hk1 : Real.exp (-((k + 1 : ℕ) : ℝ) * E) =
      Real.exp (-(k : ℝ) * E) * (Real.exp E)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [hk1]
  field_simp

/-- Truncated geometric sum $S_N(E) = \sum_{k=1}^N e^{-k E}$ appearing in the free-ligand
equation. -/
noncomputable def seriesSN (E : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, Real.exp (-(k : ℝ) * E)

theorem seriesSN_def (E : ℝ) (N : ℕ) :
    seriesSN E N = ∑ k ∈ Finset.Icc 1 N, Real.exp (-(k : ℝ) * E) := rfl

@[simp, grind =]
theorem seriesSN_zero (E : ℝ) : seriesSN E 0 = 0 := by simp [seriesSN_def]

theorem seriesSN_nonneg (E : ℝ) (N : ℕ) : 0 ≤ seriesSN E N :=
  Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le

/-- Closed-form geometric evaluation $S_N(E) = \frac{1 - e^{-N E}}{e^E - 1}$ for $E \neq 0$. -/
theorem seriesSN_eq_div {E : ℝ} (hE : E ≠ 0) (N : ℕ) :
    seriesSN E N = (1 - Real.exp (-(N : ℝ) * E)) / (Real.exp E - 1) := by
  rw [seriesSN_def]
  have hr : Real.exp (-E) ≠ 1 := by
    intro h
    exact hE (by linarith [Real.exp_injective (by simpa using h : Real.exp (-E) = Real.exp 0)])
  have hsum : (∑ k ∈ Finset.Icc 1 N, Real.exp (-(k : ℝ) * E)) =
      Real.exp (-E) * ∑ k ∈ Finset.range N, (Real.exp (-E)) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
      rw [Nat.cast_sub hk.1]
      ring
  rw [hsum, geom_sum_eq hr, ← Real.exp_nat_mul]
  have hE_ne : Real.exp E ≠ 0 := Real.exp_ne_zero E
  have hE1 : Real.exp E - 1 ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ hE (Real.exp_injective (by simpa using h : Real.exp E = Real.exp 0)))
  have h1m : 1 - Real.exp E ≠ 0 := fun h ↦ hE1 (by linarith)
  have hEn : Real.exp (-E) = (Real.exp E)⁻¹ := Real.exp_neg E
  have hNn : Real.exp ((N : ℝ) * (-E)) = Real.exp (-(N : ℝ) * E) := by congr 1; ring
  rw [hNn, hEn]
  field_simp
  ring

/-- As $N \to \infty$ for $E > 0$, $S_N(E)$ converges to
$(e^E - 1)^{-1} = \frac{e^{-E}}{1 - e^{-E}}$. -/
theorem tendsto_seriesSN_atTop {E : ℝ} (hE : 0 < E) :
    Tendsto (seriesSN E) atTop (𝓝 ((Real.exp E - 1)⁻¹)) := by
  have hcongr : seriesSN E = fun N : ℕ ↦ (1 - Real.exp (-(N : ℝ) * E)) / (Real.exp E - 1) :=
    funext (seriesSN_eq_div hE.ne')
  rw [hcongr]
  have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-(N : ℝ) * E)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (-E) * (N : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hE) tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, mul_comm] using Real.tendsto_exp_atBot.comp h1
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).div_const (Real.exp E - 1)

end RatesAndCycles

/-! ### Characteristic Roots, Critical Lack of Detailed Balance, and Decay Exponents -/

section CharacteristicFunctions

/-- Zero-frequency characteristic sum $\Omega(0) = e^\sigma + \alpha(e^E + e^\Delta)$. -/
noncomputable def omegaZero (α E Δ σ : ℝ) : ℝ :=
  Real.exp σ + α * (Real.exp E + Real.exp Δ)

theorem omegaZero_def (α E Δ σ : ℝ) :
    omegaZero α E Δ σ = Real.exp σ + α * (Real.exp E + Real.exp Δ) := rfl

theorem omegaZero_pos {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) : 0 < omegaZero α E Δ σ := by
  rw [omegaZero_def]
  positivity

/-- Discriminant $\Omega(0)^2 - 4\alpha^2 e^{\Delta + E}$ of the spatial recurrence. -/
noncomputable def omegaDisc (α E Δ σ : ℝ) : ℝ :=
  omegaZero α E Δ σ ^ 2 - 4 * α ^ 2 * Real.exp (Δ + E)

theorem omegaDisc_def (α E Δ σ : ℝ) :
    omegaDisc α E Δ σ = omegaZero α E Δ σ ^ 2 - 4 * α ^ 2 * Real.exp (Δ + E) := rfl

/-- Exact sum-of-squares decomposition proving $\Omega(0)^2 - 4\alpha^2 e^{\Delta + E} > 0$. -/
theorem omegaDisc_eq_sq_add (α E Δ σ : ℝ) :
    omegaDisc α E Δ σ =
      (Real.exp σ + α * (Real.exp Δ - Real.exp E)) ^ 2 + 4 * α * Real.exp (σ + E) := by
  rw [omegaDisc_def, omegaZero_def, Real.exp_add, Real.exp_add]
  ring

/-- The spatial discriminant is strictly positive whenever $\alpha > 0$. -/
theorem omegaDisc_pos {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) : 0 < omegaDisc α E Δ σ := by
  rw [omegaDisc_eq_sq_add]
  positivity

/-- Smaller characteristic multiplier $\varphi(\sigma) = e^E \theta_1(0)$. -/
noncomputable def phiRate (α E Δ σ : ℝ) : ℝ :=
  (omegaZero α E Δ σ - Real.sqrt (omegaDisc α E Δ σ)) / (2 * α)

theorem phiRate_def (α E Δ σ : ℝ) :
    phiRate α E Δ σ = (omegaZero α E Δ σ - Real.sqrt (omegaDisc α E Δ σ)) / (2 * α) := rfl

/-- Larger characteristic multiplier $\varphi_2(\sigma) = e^E \theta_2(0)$. -/
noncomputable def phiRateTwo (α E Δ σ : ℝ) : ℝ :=
  (omegaZero α E Δ σ + Real.sqrt (omegaDisc α E Δ σ)) / (2 * α)

theorem phiRateTwo_def (α E Δ σ : ℝ) :
    phiRateTwo α E Δ σ =
      (omegaZero α E Δ σ + Real.sqrt (omegaDisc α E Δ σ)) / (2 * α) := rfl

/-- Product of the two characteristic roots: $\varphi(\sigma)\varphi_2(\sigma) = e^{\Delta + E}$. -/
theorem phiRate_mul_phiRateTwo {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    phiRate α E Δ σ * phiRateTwo α E Δ σ = Real.exp (Δ + E) := by
  rw [phiRate_def, phiRateTwo_def]
  have hsq : Real.sqrt (omegaDisc α E Δ σ) ^ 2 = omegaDisc α E Δ σ :=
    Real.sq_sqrt (omegaDisc_pos hα E Δ σ).le
  calc
    ((omegaZero α E Δ σ - Real.sqrt (omegaDisc α E Δ σ)) / (2 * α)) *
        ((omegaZero α E Δ σ + Real.sqrt (omegaDisc α E Δ σ)) / (2 * α))
      = (omegaZero α E Δ σ ^ 2 - Real.sqrt (omegaDisc α E Δ σ) ^ 2) / (4 * α ^ 2) := by ring
    _ = (omegaZero α E Δ σ ^ 2 - omegaDisc α E Δ σ) / (4 * α ^ 2) := by rw [hsq]
    _ = (4 * α ^ 2 * Real.exp (Δ + E)) / (4 * α ^ 2) := by rw [omegaDisc_def]; ring
    _ = Real.exp (Δ + E) := by field_simp [hα.ne']

/-- Sum of the two characteristic roots:
$\varphi(\sigma) + \varphi_2(\sigma) = \Omega(0)/\alpha$. -/
theorem phiRate_add_phiRateTwo {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    phiRate α E Δ σ + phiRateTwo α E Δ σ = omegaZero α E Δ σ / α := by
  rw [phiRate_def, phiRateTwo_def]
  field_simp [hα.ne']
  ring

/-- Quadratic equation
$\alpha \varphi(\sigma)^2 - \Omega(0) \varphi(\sigma) + \alpha e^{\Delta + E} = 0$. -/
theorem phiRate_quadratic {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    α * phiRate α E Δ σ ^ 2 - omegaZero α E Δ σ * phiRate α E Δ σ +
      α * Real.exp (Δ + E) = 0 := by
  have hprod := phiRate_mul_phiRateTwo hα E Δ σ
  have hsum := phiRate_add_phiRateTwo hα E Δ σ
  calc
    α * phiRate α E Δ σ ^ 2 - omegaZero α E Δ σ * phiRate α E Δ σ + α * Real.exp (Δ + E)
      = α * phiRate α E Δ σ ^ 2 - α * (phiRate α E Δ σ + phiRateTwo α E Δ σ) *
          phiRate α E Δ σ + α * (phiRate α E Δ σ * phiRateTwo α E Δ σ) := by
          rw [hsum, hprod]; field_simp [hα.ne']
    _ = 0 := by ring

/-- Quadratic equation for $\varphi_2(\sigma)$. -/
theorem phiRateTwo_quadratic {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    α * phiRateTwo α E Δ σ ^ 2 - omegaZero α E Δ σ * phiRateTwo α E Δ σ +
      α * Real.exp (Δ + E) = 0 := by
  have hprod := phiRate_mul_phiRateTwo hα E Δ σ
  have hsum := phiRate_add_phiRateTwo hα E Δ σ
  calc
    α * phiRateTwo α E Δ σ ^ 2 - omegaZero α E Δ σ * phiRateTwo α E Δ σ + α * Real.exp (Δ + E)
      = α * phiRateTwo α E Δ σ ^ 2 - α * (phiRate α E Δ σ + phiRateTwo α E Δ σ) *
          phiRateTwo α E Δ σ + α * (phiRate α E Δ σ * phiRateTwo α E Δ σ) := by
          rw [hsum, hprod]; field_simp [hα.ne']
    _ = 0 := by ring

/-- Rationalized form
$\varphi(\sigma) = \frac{2\alpha e^{\Delta + E}}{\Omega(0) +
\sqrt{\Omega(0)^2 - 4\alpha^2 e^{\Delta + E}}}$. -/
theorem phiRate_eq_div {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    phiRate α E Δ σ =
      2 * α * Real.exp (Δ + E) / (omegaZero α E Δ σ + Real.sqrt (omegaDisc α E Δ σ)) := by
  have h2pos : 0 < phiRateTwo α E Δ σ := by
    rw [phiRateTwo_def]
    exact div_pos (add_pos_of_pos_of_nonneg (omegaZero_pos hα E Δ σ) (Real.sqrt_nonneg _))
      (by positivity)
  have hprod := phiRate_mul_phiRateTwo hα E Δ σ
  have h1 : phiRate α E Δ σ = Real.exp (Δ + E) / phiRateTwo α E Δ σ :=
    eq_div_of_mul_eq h2pos.ne' hprod
  rw [h1, phiRateTwo_def]
  field_simp [hα.ne']

/-- Positivity of $\varphi(\sigma)$ for all $\alpha > 0$. -/
theorem phiRate_pos {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) : 0 < phiRate α E Δ σ := by
  rw [phiRate_eq_div hα]
  exact div_pos (by positivity)
    (add_pos_of_pos_of_nonneg (omegaZero_pos hα E Δ σ) (Real.sqrt_nonneg _))

/-- Strict separation $\varphi(\sigma) < e^E < \varphi_2(\sigma)$ for all $\alpha > 0$. -/
theorem phiRate_lt_exp {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    phiRate α E Δ σ < Real.exp E := by
  rw [phiRate_def, div_lt_iff₀ (by positivity), sub_lt_comm]
  by_cases hle : omegaZero α E Δ σ - Real.exp E * (2 * α) ≤ 0
  · exact lt_of_le_of_lt hle (Real.sqrt_pos.mpr (omegaDisc_pos hα E Δ σ))
  · push Not at hle
    rw [← Real.sqrt_sq hle.le]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [omegaDisc_def, omegaZero_def, Real.exp_add]
    have hpos : 0 < 4 * α * Real.exp (σ + E) := by positivity
    rw [Real.exp_add] at hpos
    nlinarith

/-- Strict lower bound $e^E < \varphi_2(\sigma)$ for all $\alpha > 0$. -/
theorem exp_lt_phiRateTwo {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    Real.exp E < phiRateTwo α E Δ σ := by
  rw [phiRateTwo_def, lt_div_iff₀ (by positivity)]
  have hsub : Real.exp E * (2 * α) - omegaZero α E Δ σ < Real.sqrt (omegaDisc α E Δ σ) := by
    by_cases hle : Real.exp E * (2 * α) - omegaZero α E Δ σ ≤ 0
    · exact lt_of_le_of_lt hle (Real.sqrt_pos.mpr (omegaDisc_pos hα E Δ σ))
    · push Not at hle
      rw [← Real.sqrt_sq hle.le]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      rw [omegaDisc_def, omegaZero_def, Real.exp_add]
      have hpos : 0 < 4 * α * Real.exp (σ + E) := by positivity
      rw [Real.exp_add] at hpos
      nlinarith
  linarith

/-- Strict separation $\varphi(\sigma) < \varphi_2(\sigma)$ for all $\alpha > 0$. -/
theorem phiRate_lt_phiRateTwo {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    phiRate α E Δ σ < phiRateTwo α E Δ σ :=
  (phiRate_lt_exp hα E Δ σ).trans (exp_lt_phiRateTwo hα E Δ σ)

/-- Reciprocal identity $\varphi_2(\sigma)^{-1} = \varphi(\sigma) e^{-(E + \Delta)}$. -/
theorem inv_phiRateTwo {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    (phiRateTwo α E Δ σ)⁻¹ = phiRate α E Δ σ * Real.exp (-(E + Δ)) := by
  have hprod := phiRate_mul_phiRateTwo hα E Δ σ
  rw [inv_eq_iff_eq_inv]
  have hinv : (phiRate α E Δ σ * Real.exp (-(E + Δ)))⁻¹ =
      Real.exp (E + Δ) / phiRate α E Δ σ := by
    rw [mul_inv, inv_eq_one_div, Real.exp_neg, inv_inv]
    ring
  rw [hinv]
  exact eq_div_of_mul_eq (phiRate_pos hα E Δ σ).ne' (by rw [mul_comm, hprod, add_comm])

/-- Critical lack of detailed balance
$\Delta_c(\sigma) = \log\left(1 + \frac{e^\sigma}{\alpha(e^E - 1)}\right)$. -/
noncomputable def critDelta (α E σ : ℝ) : ℝ :=
  Real.log (1 + Real.exp σ / (α * (Real.exp E - 1)))

theorem critDelta_def (α E σ : ℝ) :
    critDelta α E σ = Real.log (1 + Real.exp σ / (α * (Real.exp E - 1))) := rfl

theorem critDelta_pos {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (σ : ℝ) : 0 < critDelta α E σ := by
  rw [critDelta_def]
  apply Real.log_pos
  have hden : 0 < α * (Real.exp E - 1) := mul_pos hα (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE))
  linarith [div_pos (Real.exp_pos σ) hden]

/-- Exponential of $\Delta_c(\sigma)$ equals $1 + \frac{e^\sigma}{\alpha(e^E - 1)}$ when
$\alpha, E > 0$. -/
theorem exp_critDelta {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (σ : ℝ) :
    Real.exp (critDelta α E σ) = 1 + Real.exp σ / (α * (Real.exp E - 1)) := by
  rw [critDelta_def, Real.exp_log]
  have hden : 0 < α * (Real.exp E - 1) := mul_pos hα (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE))
  positivity

private lemma quad_at_one_eq {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    (omegaZero α E Δ σ - 2 * α) ^ 2 - omegaDisc α E Δ σ =
      4 * α ^ 2 * (Real.exp E - 1) * (Real.exp Δ - Real.exp (critDelta α E σ)) := by
  rw [omegaDisc_def, omegaZero_def, exp_critDelta hα hE σ, Real.exp_add]
  have hE1 : Real.exp E - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)).ne'
  have hden : α * (Real.exp E - 1) ≠ 0 := mul_ne_zero hα.ne' hE1
  field_simp
  ring

/-- Subcritical characterization: $\varphi(\sigma) < 1 \iff \Delta < \Delta_c(\sigma)$ for
$\alpha, E > 0$. -/
theorem phiRate_lt_one_iff {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    phiRate α E Δ σ < 1 ↔ Δ < critDelta α E σ := by
  rw [phiRate_def, div_lt_one (by positivity), sub_lt_comm]
  have hquad := quad_at_one_eq hα hE Δ σ
  have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  constructor
  · intro hsqrt
    by_contra! hle
    have hΔpos : 0 < Δ := (critDelta_pos hα hE σ).trans_le hle
    have hnonneg : 0 ≤ omegaZero α E Δ σ - 2 * α := by
      rw [omegaZero_def]
      have h1 : 1 < Real.exp Δ := Real.one_lt_exp_iff.mpr hΔpos
      have h2 : 1 < Real.exp E := Real.one_lt_exp_iff.mpr hE
      nlinarith [Real.exp_pos σ]
    have hsq : (omegaZero α E Δ σ - 2 * α) ^ 2 < omegaDisc α E Δ σ := by
      rw [← Real.sqrt_sq hnonneg] at hsqrt
      exact (Real.sqrt_lt_sqrt_iff (sq_nonneg _)).mp hsqrt
    have hexp_le : Real.exp (critDelta α E σ) ≤ Real.exp Δ := Real.exp_le_exp.mpr hle
    have hdiff_nonneg : 0 ≤ 4 * α ^ 2 * (Real.exp E - 1) *
        (Real.exp Δ - Real.exp (critDelta α E σ)) :=
      mul_nonneg (mul_pos (by positivity) hE1).le (sub_nonneg.mpr hexp_le)
    linarith
  · intro hΔ
    have hexp_lt : Real.exp Δ < Real.exp (critDelta α E σ) := Real.exp_lt_exp.mpr hΔ
    have hdiff_neg : 4 * α ^ 2 * (Real.exp E - 1) *
        (Real.exp Δ - Real.exp (critDelta α E σ)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (by positivity) hE1) (sub_neg.mpr hexp_lt)
    have hsq_lt : (omegaZero α E Δ σ - 2 * α) ^ 2 < omegaDisc α E Δ σ := by linarith
    have habs : |omegaZero α E Δ σ - 2 * α| < Real.sqrt (omegaDisc α E Δ σ) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    exact lt_of_le_of_lt (le_abs_self _) habs

/-- Critical characterization: $\varphi(\sigma) = 1 \iff \Delta = \Delta_c(\sigma)$ for
$\alpha, E > 0$. -/
theorem phiRate_eq_one_iff {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    phiRate α E Δ σ = 1 ↔ Δ = critDelta α E σ := by
  have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  have hquad := quad_at_one_eq hα hE Δ σ
  constructor
  · intro h1
    have h2 : omegaZero α E Δ σ - 2 * α = Real.sqrt (omegaDisc α E Δ σ) := by
      rw [phiRate_def, div_eq_one_iff_eq (by positivity)] at h1
      linarith
    have h3 : (omegaZero α E Δ σ - 2 * α) ^ 2 = omegaDisc α E Δ σ := by
      rw [h2, Real.sq_sqrt (omegaDisc_pos hα E Δ σ).le]
    have h4 : 4 * α ^ 2 * (Real.exp E - 1) * (Real.exp Δ - Real.exp (critDelta α E σ)) = 0 := by
      linarith
    have hc : 4 * α ^ 2 * (Real.exp E - 1) ≠ 0 := (mul_pos (by positivity) hE1).ne'
    have h5 : Real.exp Δ = Real.exp (critDelta α E σ) := by
      rcases mul_eq_zero.mp h4 with h0 | h0
      · exact absurd h0 hc
      · linarith
    exact Real.exp_injective h5
  · rintro rfl
    have hnonneg : 0 ≤ omegaZero α E (critDelta α E σ) σ - 2 * α := by
      rw [omegaZero_def, exp_critDelta hα hE σ]
      have hden : α * (Real.exp E - 1) ≠ 0 := (mul_pos hα hE1).ne'
      have hcalc : Real.exp σ + α * (Real.exp E + (1 + Real.exp σ / (α * (Real.exp E - 1)))) -
          2 * α = Real.exp σ * Real.exp E / (Real.exp E - 1) + α * (Real.exp E - 1) := by
        field_simp; ring
      rw [hcalc]
      positivity
    have hsq : omegaDisc α E (critDelta α E σ) σ =
        (omegaZero α E (critDelta α E σ) σ - 2 * α) ^ 2 := by
      rw [sub_self, mul_zero] at hquad
      linarith
    rw [phiRate_def, hsq, Real.sqrt_sq hnonneg]
    field_simp [hα.ne']
    ring

/-- Supercritical characterization: $\varphi(\sigma) > 1 \iff \Delta > \Delta_c(\sigma)$ for
$\alpha, E > 0$. -/
theorem phiRate_gt_one_iff {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    1 < phiRate α E Δ σ ↔ critDelta α E σ < Δ := by
  rcases lt_trichotomy Δ (critDelta α E σ) with hlt | heq | hgt
  · have h1 := (phiRate_lt_one_iff hα hE Δ σ).mpr hlt
    exact ⟨fun h ↦ absurd (h.trans h1) (lt_irrefl _), fun h ↦ absurd (hlt.trans h) (lt_irrefl _)⟩
  · subst heq
    have h1 := (phiRate_eq_one_iff hα hE _ σ).mpr rfl
    rw [h1]
    simp
  · refine ⟨fun _ ↦ hgt, fun _ ↦ ?_⟩
    by_contra! hle
    rcases eq_or_lt_of_le hle with h1 | h1
    · exact hgt.ne' ((phiRate_eq_one_iff hα hE Δ σ).mp h1)
    · exact (lt_asymm hgt) ((phiRate_lt_one_iff hα hE Δ σ).mp h1)

/-- Non-critical denominator nonvanishing: $e^\sigma - \alpha(e^\Delta - 1)(e^E - 1) \neq 0$ iff
$\Delta \neq \Delta_c(\sigma)$. -/
theorem denomAZero_ne_zero_iff {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0 ↔ Δ ≠ critDelta α E σ := by
  have hE1 : Real.exp E - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)).ne'
  have hid : Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) =
      α * (Real.exp E - 1) * (Real.exp (critDelta α E σ) - Real.exp Δ) := by
    rw [exp_critDelta hα hE σ]
    have hden : α * (Real.exp E - 1) ≠ 0 := mul_ne_zero hα.ne' hE1
    field_simp; ring
  rw [hid, mul_ne_zero_iff, mul_ne_zero_iff]
  have hsub : Real.exp (critDelta α E σ) - Real.exp Δ ≠ 0 ↔ Δ ≠ critDelta α E σ := by
    rw [sub_ne_zero, Real.exp_injective.ne_iff]
    exact ne_comm
  simp only [hα.ne', hE1, hsub, ne_eq, not_false_eq_true, and_self, true_and]

/-- Spatial decay exponent $\psi_\Delta(\sigma, E) = E - \log \varphi(\sigma)$. -/
noncomputable def psiExponent (α E Δ σ : ℝ) : ℝ :=
  E - Real.log (phiRate α E Δ σ)

theorem psiExponent_def (α E Δ σ : ℝ) :
    psiExponent α E Δ σ = E - Real.log (phiRate α E Δ σ) := rfl

/-- Positivity $\psi_\Delta(\sigma, E) > 0$ for all $\alpha > 0$ (since $\varphi(\sigma) < e^E$). -/
theorem psiExponent_pos {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    0 < psiExponent α E Δ σ := by
  rw [psiExponent_def, sub_pos]
  have hlog : Real.log (phiRate α E Δ σ) < Real.log (Real.exp E) :=
    Real.log_lt_log (phiRate_pos hα E Δ σ) (phiRate_lt_exp hα E Δ σ)
  rwa [Real.log_exp] at hlog

/-- At the critical threshold $\Delta = \Delta_c(\sigma)$, $\psi_{\Delta_c}(\sigma, E) = E$. -/
theorem psiExponent_eq_E_of_eq {α E : ℝ} (hα : 0 < α) (hE : 0 < E) {Δ σ : ℝ}
    (hΔ : Δ = critDelta α E σ) : psiExponent α E Δ σ = E := by
  rw [psiExponent_def, (phiRate_eq_one_iff hα hE Δ σ).mpr hΔ, Real.log_one, sub_zero]

/-- In the supercritical regime $\Delta > \Delta_c(\sigma)$, $\psi_\Delta(\sigma, E) < E$. -/
theorem psiExponent_lt_E_iff {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    psiExponent α E Δ σ < E ↔ critDelta α E σ < Δ := by
  rw [psiExponent_def, sub_lt_self_iff, Real.log_pos_iff (phiRate_pos hα E Δ σ).le]
  exact phiRate_gt_one_iff hα hE Δ σ

/-- Piecewise decay exponent $\lambda_\Delta(\sigma, E)$ equal to $E$ for
$\Delta < \Delta_c(\sigma)$ and $\psi_\Delta(\sigma, E)$ for $\Delta \ge \Delta_c(\sigma)$. -/
noncomputable def lambdaExponent (α E Δ σ : ℝ) : ℝ :=
  if Δ < critDelta α E σ then E else psiExponent α E Δ σ

theorem lambdaExponent_def (α E Δ σ : ℝ) :
    lambdaExponent α E Δ σ = if Δ < critDelta α E σ then E else psiExponent α E Δ σ := rfl

@[simp]
theorem lambdaExponent_of_lt {α E Δ σ : ℝ} (h : Δ < critDelta α E σ) :
    lambdaExponent α E Δ σ = E := by
  simp [lambdaExponent_def, h]

@[simp]
theorem lambdaExponent_of_not_lt {α E Δ σ : ℝ} (h : ¬ Δ < critDelta α E σ) :
    lambdaExponent α E Δ σ = psiExponent α E Δ σ := by
  simp [lambdaExponent_def, h]

theorem lambdaExponent_pos {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ σ : ℝ) :
    0 < lambdaExponent α E Δ σ := by
  by_cases h : Δ < critDelta α E σ
  · rw [lambdaExponent_of_lt h]; exact hE
  · rw [lambdaExponent_of_not_lt h]; exact psiExponent_pos hα E Δ σ

end CharacteristicFunctions

/-! ### Quasi-Steady-State Constants and Strong Discrimination -/

section ConstantsAndDiscrimination

/-- Quasi-steady-state free-ligand fraction
$\overline{n}_S = \frac{e^\sigma}{e^\sigma + \frac{e^E}{e^E - 1}}$. -/
noncomputable def steadySignalFrac (E σ : ℝ) : ℝ :=
  Real.exp σ / (Real.exp σ + Real.exp E / (Real.exp E - 1))

theorem steadySignalFrac_def (E σ : ℝ) :
    steadySignalFrac E σ = Real.exp σ / (Real.exp σ + Real.exp E / (Real.exp E - 1)) := rfl

theorem steadySignalFrac_pos {E : ℝ} (hE : 0 < E) (σ : ℝ) : 0 < steadySignalFrac E σ := by
  rw [steadySignalFrac_def]
  have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  positivity

theorem steadySignalFrac_lt_one {E : ℝ} (hE : 0 < E) (σ : ℝ) : steadySignalFrac E σ < 1 := by
  rw [steadySignalFrac_def]
  have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  have hden : 0 < Real.exp σ + Real.exp E / (Real.exp E - 1) := by positivity
  rw [div_lt_one hden]
  linarith [div_pos (Real.exp_pos E) hE1]

/-- Particular-solution constant
$A(0) = \left(e^\sigma - \alpha(e^\Delta - 1)(e^E - 1)\right)^{-1}$. -/
noncomputable def coeffAZero (α E Δ σ : ℝ) : ℝ :=
  (Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1))⁻¹

theorem coeffAZero_def (α E Δ σ : ℝ) :
    coeffAZero α E Δ σ = (Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1))⁻¹ := rfl

theorem coeffAZero_pos_of_lt {α E Δ σ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ < critDelta α E σ) : 0 < coeffAZero α E Δ σ := by
  rw [coeffAZero_def, inv_pos]
  have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  have h1 : Real.exp Δ < 1 + Real.exp σ / (α * (Real.exp E - 1)) := by
    rw [← exp_critDelta hα hE σ]
    exact Real.exp_lt_exp.mpr hΔ
  have hden : α * (Real.exp E - 1) ≠ 0 := (mul_pos hα hE1).ne'
  have h2 : α * (Real.exp E - 1) * Real.exp Δ < Real.exp σ + α * (Real.exp E - 1) := by
    calc
      α * (Real.exp E - 1) * Real.exp Δ
        < α * (Real.exp E - 1) * (1 + Real.exp σ / (α * (Real.exp E - 1))) :=
          mul_lt_mul_of_pos_left h1 (mul_pos hα hE1)
      _ = Real.exp σ + α * (Real.exp E - 1) := by field_simp; ring
  linarith

theorem coeffAZero_neg_of_gt {α E Δ σ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) : coeffAZero α E Δ σ < 0 := by
  rw [coeffAZero_def, inv_lt_zero]
  have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  have h1 : 1 + Real.exp σ / (α * (Real.exp E - 1)) < Real.exp Δ := by
    rw [← exp_critDelta hα hE σ]
    exact Real.exp_lt_exp.mpr hΔ
  have hden : α * (Real.exp E - 1) ≠ 0 := (mul_pos hα hE1).ne'
  have h2 : Real.exp σ + α * (Real.exp E - 1) < α * (Real.exp E - 1) * Real.exp Δ := by
    calc
      Real.exp σ + α * (Real.exp E - 1)
        = α * (Real.exp E - 1) * (1 + Real.exp σ / (α * (Real.exp E - 1))) := by
          field_simp; ring
      _ < α * (Real.exp E - 1) * Real.exp Δ := mul_lt_mul_of_pos_left h1 (mul_pos hα hE1)
  linarith

/-- Boundary-matching constant
$B(0) = -\frac{\alpha e^E (e^\Delta - 1)}{e^\sigma + \alpha e^\Delta - \alpha \varphi(\sigma)}$. -/
noncomputable def coeffBZero (α E Δ σ : ℝ) : ℝ :=
  - (α * Real.exp E * (Real.exp Δ - 1)) /
    (Real.exp σ + α * Real.exp Δ - α * phiRate α E Δ σ)

theorem coeffBZero_def (α E Δ σ : ℝ) :
    coeffBZero α E Δ σ =
      - (α * Real.exp E * (Real.exp Δ - 1)) /
        (Real.exp σ + α * Real.exp Δ - α * phiRate α E Δ σ) := rfl

theorem denomBZero_pos {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    0 < Real.exp σ + α * Real.exp Δ - α * phiRate α E Δ σ := by
  have hsum := phiRate_add_phiRateTwo hα E Δ σ
  have h2lt : Real.exp E < phiRateTwo α E Δ σ := exp_lt_phiRateTwo hα E Δ σ
  have hid : Real.exp σ + α * Real.exp Δ - α * phiRate α E Δ σ =
      α * (phiRateTwo α E Δ σ - Real.exp E) := by
    rw [omegaZero_def] at hsum
    have hcalc : α * (phiRate α E Δ σ + phiRateTwo α E Δ σ) =
        Real.exp σ + α * (Real.exp E + Real.exp Δ) := by
      rw [hsum]; field_simp [hα.ne']
    linarith
  rw [hid]
  exact mul_pos hα (sub_pos.mpr h2lt)

theorem coeffBZero_neg_of_pos {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) (E σ : ℝ) :
    coeffBZero α E Δ σ < 0 := by
  rw [coeffBZero_def]
  have hnum : 0 < α * Real.exp E * (Real.exp Δ - 1) :=
    mul_pos (mul_pos hα (Real.exp_pos E)) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hΔ))
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) (denomBZero_pos hα E Δ σ)

/-- Boundary ratio $G = \frac{1 + \alpha A(0)(1 - \varphi(\sigma))}{e^\sigma + \alpha e^\Delta -
\alpha \varphi(\sigma)}$. -/
noncomputable def coeffGZero (α E Δ σ : ℝ) : ℝ :=
  (1 + α * coeffAZero α E Δ σ * (1 - phiRate α E Δ σ)) /
    (Real.exp σ + α * Real.exp Δ - α * phiRate α E Δ σ)

theorem coeffGZero_def (α E Δ σ : ℝ) :
    coeffGZero α E Δ σ =
      (1 + α * coeffAZero α E Δ σ * (1 - phiRate α E Δ σ)) /
        (Real.exp σ + α * Real.exp Δ - α * phiRate α E Δ σ) := rfl

/-- Exact algebraic identity $G - A(0) = B(0) A(0)$ when $\Delta \neq \Delta_c(\sigma)$. -/
theorem coeffGZero_sub_coeffAZero_eq_mul {α E : ℝ} (hα : 0 < α) (hE : 0 < E)
    {Δ σ : ℝ} (hΔ : Δ ≠ critDelta α E σ) :
    coeffGZero α E Δ σ - coeffAZero α E Δ σ = coeffBZero α E Δ σ * coeffAZero α E Δ σ := by
  rw [coeffGZero_def, coeffBZero_def, coeffAZero_def]
  have hAden : Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0 :=
    (denomAZero_ne_zero_iff hα hE Δ σ).mpr hΔ
  have hBden : Real.exp σ + α * Real.exp Δ - α * phiRate α E Δ σ ≠ 0 :=
    (denomBZero_pos hα E Δ σ).ne'
  field_simp
  ring

/-- Positivity $G - A(0) > 0$ in the supercritical regime $\Delta > \Delta_c(\sigma)$ when
$E > 0$. -/
theorem coeffGZero_sub_coeffAZero_pos_of_gt {α E Δ σ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) :
    0 < coeffGZero α E Δ σ - coeffAZero α E Δ σ := by
  rw [coeffGZero_sub_coeffAZero_eq_mul hα hE hΔ.ne']
  have hΔpos : 0 < Δ := (critDelta_pos hα hE σ).trans hΔ
  exact mul_pos_of_neg_of_neg (coeffBZero_neg_of_pos hα hΔpos E σ)
    (coeffAZero_neg_of_gt hα hE hΔ)

/-- Strong discrimination property (Definition `def:strong discr`, `main.tex:383-393`) for a
threshold parameter $b \in \mathbb{R}$ and family of response probabilities
$p_{\mathrm{res}, N}(\sigma)$: there exists an exponent function $\lambda : \mathbb{R} \to
\mathbb{R}$ such that:
1. $\lim_{N \to \infty} \frac{1}{N} \log\left(\frac{1}{p_{\mathrm{res}, N}(\sigma)} - 1\right)
   = \lambda(\sigma) - b$ for every $\sigma \in \mathbb{R}$,
2. $\lambda$ depends nontrivially on $\sigma$ ($\exists \sigma_1, \sigma_2, \lambda(\sigma_1) \ne
   \lambda(\sigma_2)$), and
3. there exists a critical binding energy $\sigma_c \in \mathbb{R}$ such that
   $\lambda(\sigma_c) = b$. -/
def HasStrongDiscrimination (b : ℝ) (pRes : ℕ → ℝ → ℝ) : Prop :=
  ∃ lam : ℝ → ℝ,
    (∀ σ : ℝ,
      Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log (1 / pRes N σ - 1))
        atTop (𝓝 (lam σ - b))) ∧
    (∃ σ₁ σ₂ : ℝ, lam σ₁ ≠ lam σ₂) ∧
    (∃ σc : ℝ, lam σc = b)

theorem hasStrongDiscrimination_iff (b : ℝ) (pRes : ℕ → ℝ → ℝ) :
    HasStrongDiscrimination b pRes ↔
      ∃ lam : ℝ → ℝ,
        (∀ σ : ℝ,
          Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log (1 / pRes N σ - 1))
            atTop (𝓝 (lam σ - b))) ∧
        (∃ σ₁ σ₂ : ℝ, lam σ₁ ≠ lam σ₂) ∧
        (∃ σc : ℝ, lam σc = b) :=
  Iff.rfl

/-- If the normalized log-odds $\frac{1}{N} \log(1 / p_{\mathrm{res}, N}(\sigma) - 1)$ converge
to a constant $c$ independent of $\sigma$, then `pRes` does not satisfy `HasStrongDiscrimination`:
by uniqueness of limits, any witnessing exponent $\lambda(\sigma)$ would equal $c + b$ identically
in $\sigma$. -/
theorem not_hasStrongDiscrimination_of_tendsto_const {b c : ℝ} {pRes : ℕ → ℝ → ℝ}
    (hconst : ∀ σ : ℝ,
      Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log (1 / pRes N σ - 1))
        atTop (𝓝 c)) :
    ¬ HasStrongDiscrimination b pRes := by
  rintro ⟨lam, hlim, ⟨σ₁, σ₂, hne⟩, _⟩
  have h1 : lam σ₁ - b = c := tendsto_nhds_unique (hlim σ₁) (hconst σ₁)
  have h2 : lam σ₂ - b = c := tendsto_nhds_unique (hlim σ₂) (hconst σ₂)
  exact hne (by linarith)

/-- Non-vacuity witness for `HasStrongDiscrimination`: the logistic family
$p_{\mathrm{res}, N}(\sigma) = (1 + e^{N(\sigma - b)})^{-1}$ satisfies `HasStrongDiscrimination b`
for every $b \in \mathbb{R}$ (with $\lambda(\sigma) = \sigma$ and $\sigma_c = b$). -/
theorem hasStrongDiscrimination_logistic_witness (b : ℝ) :
    HasStrongDiscrimination b (fun N σ ↦ (1 + Real.exp ((N : ℝ) * (σ - b)))⁻¹) := by
  refine ⟨id, fun σ ↦ ?_, ⟨0, 1, zero_ne_one⟩, ⟨b, rfl⟩⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1 : 1 / (1 + Real.exp ((N : ℝ) * (σ - b)))⁻¹ - 1 = Real.exp ((N : ℝ) * (σ - b)) := by
    rw [one_div, inv_inv, add_sub_cancel_left]
  rw [h1, Real.log_exp]
  change σ - b = 1 / (N : ℝ) * ((N : ℝ) * (σ - b))
  field_simp [hN_pos.ne']

end ConstantsAndDiscrimination

/-! ### Monotonicity, Asymptotic Limits, and Critical Binding Energy -/

section MonotonicityAndLimits

/-- Derivative of $\varphi(\sigma)$ with respect to $\sigma$ (Equation `(4.41)` of the paper). -/
theorem hasDerivAt_phiRate {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    HasDerivAt (fun s ↦ phiRate α E Δ s)
      ((Real.exp σ / (2 * α)) *
        (1 - omegaZero α E Δ σ / Real.sqrt (omegaDisc α E Δ σ))) σ := by
  have hdisc_pos : 0 < omegaDisc α E Δ σ := omegaDisc_pos hα E Δ σ
  have hω : HasDerivAt (fun s ↦ omegaZero α E Δ s) (Real.exp σ) σ := by
    simpa [omegaZero_def] using (Real.hasDerivAt_exp σ).add_const (α * (Real.exp E + Real.exp Δ))
  have hdisc : HasDerivAt (fun s ↦ omegaDisc α E Δ s)
      (2 * omegaZero α E Δ σ * Real.exp σ) σ := by
    have hsq := (hω.pow 2).sub_const (4 * α ^ 2 * Real.exp (Δ + E))
    refine hsq.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ rfl) |>.congr_deriv ?_
    ring
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (omegaDisc α E Δ s))
      ((2 * omegaZero α E Δ σ * Real.exp σ) / (2 * Real.sqrt (omegaDisc α E Δ σ))) σ :=
    hdisc.sqrt hdisc_pos.ne'
  have hnum := (hω.sub hsqrt).div_const (2 * α)
  refine hnum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ rfl) |>.congr_deriv ?_
  have hne : Real.sqrt (omegaDisc α E Δ σ) ≠ 0 := (Real.sqrt_pos.mpr hdisc_pos).ne'
  field_simp [hα.ne', hne]

/-- Strictly negative derivative $\varphi'(\sigma) < 0$ for all $\alpha > 0$. -/
theorem deriv_phiRate_neg {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    deriv (fun s ↦ phiRate α E Δ s) σ < 0 := by
  rw [(hasDerivAt_phiRate hα E Δ σ).deriv]
  have hdisc_pos : 0 < omegaDisc α E Δ σ := omegaDisc_pos hα E Δ σ
  have hsqrt_pos : 0 < Real.sqrt (omegaDisc α E Δ σ) := Real.sqrt_pos.mpr hdisc_pos
  have hlt : Real.sqrt (omegaDisc α E Δ σ) < omegaZero α E Δ σ := by
    rw [← Real.sqrt_sq (omegaZero_pos hα E Δ σ).le]
    refine Real.sqrt_lt_sqrt hdisc_pos.le ?_
    rw [omegaDisc_def]
    linarith [show 0 < 4 * α ^ 2 * Real.exp (Δ + E) by positivity]
  have h1 : 1 < omegaZero α E Δ σ / Real.sqrt (omegaDisc α E Δ σ) :=
    (one_lt_div hsqrt_pos).mpr hlt
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr h1)

/-- Strict antitone monotonicity of $\sigma \mapsto \varphi(\sigma)$ on $\mathbb{R}$. -/
theorem strictAnti_phiRate {α : ℝ} (hα : 0 < α) (E Δ : ℝ) :
    StrictAnti (fun σ ↦ phiRate α E Δ σ) := by
  intro σ₁ σ₂ hlt
  change phiRate α E Δ σ₂ < phiRate α E Δ σ₁
  have hdiff : Differentiable ℝ (fun σ ↦ phiRate α E Δ σ) :=
    fun σ ↦ (hasDerivAt_phiRate hα E Δ σ).differentiableAt
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope (fun σ ↦ phiRate α E Δ σ) hlt
    hdiff.continuous.continuousOn hdiff.differentiableOn
  have hneg : deriv (fun s ↦ phiRate α E Δ s) c < 0 := deriv_phiRate_neg hα E Δ c
  have hsub : 0 < σ₂ - σ₁ := sub_pos.mpr hlt
  rw [hc, div_lt_iff₀ hsub, zero_mul] at hneg
  linarith

/-- Strict monotonicity of $\sigma \mapsto \psi_\Delta(\sigma, E)$ on $\mathbb{R}$. -/
theorem strictMono_psiExponent {α : ℝ} (hα : 0 < α) (E Δ : ℝ) :
    StrictMono (fun σ ↦ psiExponent α E Δ σ) := by
  intro σ₁ σ₂ hlt
  change psiExponent α E Δ σ₁ < psiExponent α E Δ σ₂
  rw [psiExponent_def, psiExponent_def, sub_lt_sub_iff_left]
  exact Real.log_lt_log (phiRate_pos hα E Δ σ₂) (strictAnti_phiRate hα E Δ hlt)

/-- Monotonicity of $\sigma \mapsto \lambda_\Delta(\sigma, E)$ on $\mathbb{R}$ when
$\alpha, E > 0$. -/
theorem mono_lambdaExponent {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ : ℝ) :
    Monotone (fun σ ↦ lambdaExponent α E Δ σ) := by
  intro σ₁ σ₂ hle
  change lambdaExponent α E Δ σ₁ ≤ lambdaExponent α E Δ σ₂
  have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  have hcrit_mono : critDelta α E σ₁ ≤ critDelta α E σ₂ := by
    rw [critDelta_def, critDelta_def]
    exact Real.log_le_log (by positivity)
      (add_le_add_right (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hle) (by positivity)) 1)
  by_cases h1 : Δ < critDelta α E σ₁ <;> by_cases h2 : Δ < critDelta α E σ₂
  · rw [lambdaExponent_of_lt h1, lambdaExponent_of_lt h2]
  · exfalso
    linarith
  · rw [lambdaExponent_of_not_lt h1, lambdaExponent_of_lt h2]
    push Not at h1
    rcases eq_or_lt_of_le h1 with heq | hgt
    · rw [psiExponent_eq_E_of_eq hα hE heq.symm]
    · exact ((psiExponent_lt_E_iff hα hE Δ σ₁).mpr hgt).le
  · rw [lambdaExponent_of_not_lt h1, lambdaExponent_of_not_lt h2]
    exact (strictMono_psiExponent hα E Δ).monotone hle

/-- As $\sigma \to +\infty$, $\varphi(\sigma) \to 0$. -/
theorem tendsto_phiRate_atTop {α : ℝ} (hα : 0 < α) (E Δ : ℝ) :
    Tendsto (fun σ ↦ phiRate α E Δ σ) atTop (𝓝 0) := by
  have hcongr : (fun σ ↦ phiRate α E Δ σ) = fun σ ↦
      2 * α * Real.exp (Δ + E) / (omegaZero α E Δ σ + Real.sqrt (omegaDisc α E Δ σ)) :=
    funext (phiRate_eq_div hα E Δ)
  rw [hcongr]
  have hden : Tendsto (fun σ ↦ omegaZero α E Δ σ + Real.sqrt (omegaDisc α E Δ σ)) atTop atTop := by
    refine tendsto_atTop_mono (fun σ ↦ ?_) Real.tendsto_exp_atTop
    rw [omegaZero_def]
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl (by positivity))
      (Real.sqrt_nonneg _)
  exact tendsto_const_nhds.div_atTop hden

/-- As $\sigma \to +\infty$, $\psi_\Delta(\sigma, E) \to +\infty$. -/
theorem tendsto_psiExponent_atTop {α : ℝ} (hα : 0 < α) (E Δ : ℝ) :
    Tendsto (fun σ ↦ psiExponent α E Δ σ) atTop atTop := by
  have hcongr : (fun σ ↦ psiExponent α E Δ σ) = fun σ ↦ E + (-Real.log (phiRate α E Δ σ)) := by
    ext σ
    rw [psiExponent_def, sub_eq_add_neg]
  rw [hcongr]
  have hnhds : Tendsto (fun σ ↦ phiRate α E Δ σ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_phiRate_atTop hα E Δ)
      (Eventually.of_forall (phiRate_pos hα E Δ))
  have hlog : Tendsto (fun σ ↦ Real.log (phiRate α E Δ σ)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hnhds
  exact tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp hlog)

/-- As $\sigma \to +\infty$ with $\alpha, E > 0$, $\lambda_\Delta(\sigma, E) \to E$. -/
theorem tendsto_lambdaExponent_atTop {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ : ℝ) :
    Tendsto (fun σ ↦ lambdaExponent α E Δ σ) atTop (𝓝 E) := by
  have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  have hcrit_top : Tendsto (fun σ ↦ critDelta α E σ) atTop atTop := by
    have h1 : Tendsto (fun σ : ℝ ↦ (1 : ℝ) + Real.exp σ / (α * (Real.exp E - 1)))
        atTop atTop :=
      tendsto_const_nhds.add_atTop (Real.tendsto_exp_atTop.atTop_div_const (mul_pos hα hE1))
    exact Real.tendsto_log_atTop.comp h1
  have hev : ∀ᶠ σ in atTop, lambdaExponent α E Δ σ = E := by
    filter_upwards [hcrit_top.eventually_gt_atTop Δ] with σ hσ
    exact lambdaExponent_of_lt hσ
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- As $\sigma \to -\infty$, $\varphi(\sigma) \to e^{\min(E, \Delta)}$. -/
theorem tendsto_phiRate_atBot {α : ℝ} (hα : 0 < α) (E Δ : ℝ) :
    Tendsto (fun σ ↦ phiRate α E Δ σ) atBot (𝓝 (Real.exp (min E Δ))) := by
  have homega :
      Tendsto (fun σ ↦ omegaZero α E Δ σ) atBot (𝓝 (α * (Real.exp E + Real.exp Δ))) := by
    simpa [omegaZero_def] using Real.tendsto_exp_atBot.add_const (α * (Real.exp E + Real.exp Δ))
  have hdisc : Tendsto (fun σ ↦ omegaDisc α E Δ σ) atBot
      (𝓝 ((α * (Real.exp E - Real.exp Δ)) ^ 2)) := by
    have hid : (fun σ ↦ omegaDisc α E Δ σ) = fun σ ↦
        (Real.exp σ + α * (Real.exp Δ - Real.exp E)) ^ 2 + 4 * α * Real.exp (σ + E) :=
      funext (omegaDisc_eq_sq_add α E Δ)
    rw [hid]
    have h1 : Tendsto (fun σ ↦ (Real.exp σ + α * (Real.exp Δ - Real.exp E)) ^ 2) atBot
        (𝓝 ((0 + α * (Real.exp Δ - Real.exp E)) ^ 2)) :=
      (Real.tendsto_exp_atBot.add_const _).pow 2
    have h2 : Tendsto (fun σ ↦ 4 * α * Real.exp (σ + E)) atBot (𝓝 0) := by
      have hexp : Tendsto (fun σ ↦ Real.exp (σ + E)) atBot (𝓝 0) := by
        simpa [Real.exp_add] using Real.tendsto_exp_atBot.mul_const (Real.exp E)
      simpa using hexp.const_mul (4 * α)
    have hlim := h1.add h2
    have heq : (0 + α * (Real.exp Δ - Real.exp E)) ^ 2 + 0 =
        (α * (Real.exp E - Real.exp Δ)) ^ 2 := by
      ring
    rwa [heq] at hlim
  have hsqrt : Tendsto (fun σ ↦ Real.sqrt (omegaDisc α E Δ σ)) atBot
      (𝓝 (α * |Real.exp E - Real.exp Δ|)) := by
    have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hdisc
    have heq : Real.sqrt ((α * (Real.exp E - Real.exp Δ)) ^ 2) =
        α * |Real.exp E - Real.exp Δ| := by
      rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hα]
    rwa [heq] at hcomp
  have hphi : Tendsto (fun σ ↦ phiRate α E Δ σ) atBot
      (𝓝 ((α * (Real.exp E + Real.exp Δ) - α * |Real.exp E - Real.exp Δ|) / (2 * α))) := by
    simpa [phiRate_def] using (homega.sub hsqrt).div_const (2 * α)
  have hmin : (α * (Real.exp E + Real.exp Δ) - α * |Real.exp E - Real.exp Δ|) / (2 * α) =
      Real.exp (min E Δ) := by
    rcases le_total E Δ with hED | hDE
    · rw [min_eq_left hED, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hED))]
      field_simp [hα.ne']
      ring
    · rw [min_eq_right hDE, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hDE))]
      field_simp [hα.ne']
      ring
  rwa [hmin] at hphi

/-- As $\sigma \to -\infty$, $\psi_\Delta(\sigma, E) \to \max\{E - \Delta, 0\}$. -/
theorem tendsto_psiExponent_atBot {α : ℝ} (hα : 0 < α) (E Δ : ℝ) :
    Tendsto (fun σ ↦ psiExponent α E Δ σ) atBot (𝓝 (max (E - Δ) 0)) := by
  have hlog : Tendsto (fun σ ↦ Real.log (phiRate α E Δ σ)) atBot (𝓝 (min E Δ)) := by
    have hcomp := (Real.continuousAt_log (Real.exp_ne_zero (min E Δ))).tendsto.comp
      (tendsto_phiRate_atBot hα E Δ)
    rwa [Real.log_exp] at hcomp
  have hpsi : Tendsto (fun σ ↦ psiExponent α E Δ σ) atBot (𝓝 (E - min E Δ)) := by
    simpa [psiExponent_def] using tendsto_const_nhds.sub hlog
  have hmax : E - min E Δ = max (E - Δ) 0 := by
    rcases le_total E Δ with hED | hDE
    · rw [min_eq_left hED, max_eq_right (sub_nonpos.mpr hED), sub_self]
    · rw [min_eq_right hDE, max_eq_left (sub_nonneg.mpr hDE)]
  rwa [hmax] at hpsi

/-- As $\sigma \to -\infty$ with $\alpha, E, \Delta > 0$,
$\lambda_\Delta(\sigma, E) \to \max\{E - \Delta, 0\}$. -/
theorem tendsto_lambdaExponent_atBot {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ : 0 < Δ) :
    Tendsto (fun σ ↦ lambdaExponent α E Δ σ) atBot (𝓝 (max (E - Δ) 0)) := by
  have hE1 : Real.exp E - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)).ne'
  have hden : α * (Real.exp E - 1) ≠ 0 := mul_ne_zero hα.ne' hE1
  have hcrit_bot : Tendsto (fun σ ↦ critDelta α E σ) atBot (𝓝 0) := by
    have h1 : Tendsto (fun σ : ℝ ↦ (1 : ℝ) + Real.exp σ * (α * (Real.exp E - 1))⁻¹)
        atBot (𝓝 1) := by
      simpa [hden] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (Real.tendsto_exp_atBot.mul_const ((α * (Real.exp E - 1))⁻¹))
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    simpa [critDelta_def, div_eq_mul_inv, Function.comp_def] using hlog
  have hev : ∀ᶠ σ in atBot, lambdaExponent α E Δ σ = psiExponent α E Δ σ := by
    filter_upwards [hcrit_bot.eventually (gt_mem_nhds hΔ)] with σ hσ
    exact lambdaExponent_of_not_lt (not_lt_of_gt hσ)
  exact (tendsto_psiExponent_atBot hα E Δ).congr' (hev.mono fun _ h ↦ h.symm)

/-- Necessary and sufficient condition on $b$ for the existence and uniqueness of a supercritical
critical binding energy $\sigma_c$ satisfying $\lambda_\Delta(\sigma_c, E) = b$ (Equation `(4.42)`
of the paper): $\max\{E - \Delta, 0\} < b < E$. -/
theorem existsUnique_critSigma_iff {α E : ℝ} (hα : 0 < α) (hE : 0 < E) (Δ b : ℝ) :
    (∃! σc : ℝ, lambdaExponent α E Δ σc = b ∧ critDelta α E σc < Δ) ↔
      max (E - Δ) 0 < b ∧ b < E := by
  have hcont : Continuous (fun σ ↦ psiExponent α E Δ σ) := by
    refine continuous_const.sub (Continuous.log ?_ fun σ ↦ (phiRate_pos hα E Δ σ).ne')
    refine Continuous.div (Continuous.sub ?_ ?_) continuous_const (fun _ ↦ by positivity)
    · exact Real.continuous_exp.add continuous_const
    · exact Continuous.sqrt
        (((Real.continuous_exp.add continuous_const).pow 2).sub continuous_const)
  constructor
  · rintro ⟨σc, ⟨hlam, hcrit⟩, _⟩
    have hb_eq : b = psiExponent α E Δ σc := by
      rw [← hlam, lambdaExponent_of_not_lt (not_lt_of_gt hcrit)]
    have hb_lt_E : b < E := by
      rw [hb_eq]
      exact (psiExponent_lt_E_iff hα hE Δ σc).mpr hcrit
    have hb_gt_max : max (E - Δ) 0 < b := by
      rw [hb_eq]
      have hbot := tendsto_psiExponent_atBot hα E Δ
      let σ₀ := σc - 1
      have hσ₀_lt : σ₀ < σc := sub_one_lt σc
      have h1 : max (E - Δ) 0 ≤ psiExponent α E Δ σ₀ := by
        by_contra! hlt
        obtain ⟨M', hM'⟩ := eventually_atBot.mp (hbot.eventually (lt_mem_nhds hlt))
        let σ' := min M' (σ₀ - 1)
        have hle1 : σ' ≤ σ₀ := (min_le_right _ _).trans (sub_one_lt σ₀).le
        have hle2 : σ' ≤ M' := min_le_left _ _
        have hmono := (strictMono_psiExponent hα E Δ).monotone hle1
        have hgt : psiExponent α E Δ σ₀ < psiExponent α E Δ σ' := hM' σ' hle2
        linarith
      exact h1.trans_lt (strictMono_psiExponent hα E Δ hσ₀_lt)
    exact ⟨hb_gt_max, hb_lt_E⟩
  · rintro ⟨hb_gt, hb_lt⟩
    obtain ⟨σ₁, hσ₁⟩ := ((tendsto_psiExponent_atBot hα E Δ).eventually (gt_mem_nhds hb_gt)).exists
    obtain ⟨σ₂, hσ₂⟩ :=
      ((tendsto_psiExponent_atTop hα E Δ).eventually (eventually_gt_atTop b)).exists
    have hle12 : σ₁ ≤ σ₂ :=
      (strictMono_psiExponent hα E Δ).le_iff_le.mp (hσ₁.le.trans hσ₂.le)
    obtain ⟨σc, _, hψ⟩ := intermediate_value_Icc hle12 hcont.continuousOn ⟨hσ₁.le, hσ₂.le⟩
    dsimp only at hψ
    have hcrit : critDelta α E σc < Δ :=
      (psiExponent_lt_E_iff hα hE Δ σc).mp (hψ ▸ hb_lt)
    have hlam : lambdaExponent α E Δ σc = b := by
      rw [lambdaExponent_of_not_lt (not_lt_of_gt hcrit), hψ]
    refine ⟨σc, ⟨hlam, hcrit⟩, fun σ' ⟨hlam', hcrit'⟩ ↦ ?_⟩
    have hψ' : psiExponent α E Δ σ' = b := by
      rwa [lambdaExponent_of_not_lt (not_lt_of_gt hcrit')] at hlam'
    exact (strictMono_psiExponent hα E Δ).injective (hψ'.trans hψ.symm)

/-- Large-$\Delta$ limit for fixed $\alpha > 0, E > 0, \sigma \in \mathbb{R}$: as
$\Delta \to +\infty$, $\varphi(\sigma) \to e^E$ and therefore $\psi_\Delta(\sigma, E) \to 0$
(correcting the claim $\lim_{\Delta \to \infty} \psi(\sigma, E) = E$ in Section 2.3). -/
theorem tendsto_phiRate_atTop_delta {α : ℝ} (hα : 0 < α) (E σ : ℝ) :
    Tendsto (fun Δ ↦ phiRate α E Δ σ) atTop (𝓝 (Real.exp E)) := by
  have hcongr : (fun Δ ↦ phiRate α E Δ σ) = fun Δ ↦
      2 * Real.exp E /
        (omegaZero α E Δ σ / (α * Real.exp Δ) +
          Real.sqrt (omegaDisc α E Δ σ / (α * Real.exp Δ) ^ 2)) := by
    ext Δ
    rw [phiRate_eq_div hα, Real.exp_add]
    have hpos : 0 < α * Real.exp Δ := mul_pos hα (Real.exp_pos Δ)
    rw [Real.sqrt_div (omegaDisc_pos hα E Δ σ).le, Real.sqrt_sq hpos.le]
    field_simp [hα.ne', Real.exp_ne_zero Δ]
  rw [hcongr]
  have homega_div : Tendsto (fun Δ : ℝ ↦ omegaZero α E Δ σ / (α * Real.exp Δ)) atTop (𝓝 1) := by
    have hid : (fun Δ : ℝ ↦ omegaZero α E Δ σ / (α * Real.exp Δ)) = fun Δ ↦
        1 + (Real.exp σ + α * Real.exp E) / (α * Real.exp Δ) := by
      ext Δ
      rw [omegaZero_def]
      have hne : α * Real.exp Δ ≠ 0 := (mul_pos hα (Real.exp_pos Δ)).ne'
      field_simp
      ring
    rw [hid]
    have hzero : Tendsto (fun Δ : ℝ ↦ (Real.exp σ + α * Real.exp E) / (α * Real.exp Δ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_exp_atTop.const_mul_atTop hα)
    simpa using tendsto_const_nhds.add hzero
  have hdisc_div :
      Tendsto (fun Δ : ℝ ↦ omegaDisc α E Δ σ / (α * Real.exp Δ) ^ 2) atTop (𝓝 1) := by
    have hid : (fun Δ : ℝ ↦ omegaDisc α E Δ σ / (α * Real.exp Δ) ^ 2) = fun Δ ↦
        (omegaZero α E Δ σ / (α * Real.exp Δ)) ^ 2 - 4 * Real.exp E / Real.exp Δ := by
      ext Δ
      rw [omegaDisc_def, Real.exp_add]
      have hne : α * Real.exp Δ ≠ 0 := (mul_pos hα (Real.exp_pos Δ)).ne'
      field_simp
    rw [hid]
    have hzero : Tendsto (fun Δ : ℝ ↦ 4 * Real.exp E / Real.exp Δ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_exp_atTop
    simpa using (homega_div.pow 2).sub hzero
  have hsqrt : Tendsto (fun Δ : ℝ ↦ Real.sqrt (omegaDisc α E Δ σ / (α * Real.exp Δ) ^ 2))
      atTop (𝓝 1) := by
    have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hdisc_div
    simpa [Function.comp_def] using hcomp
  have hden : Tendsto (fun Δ : ℝ ↦
      omegaZero α E Δ σ / (α * Real.exp Δ) +
        Real.sqrt (omegaDisc α E Δ σ / (α * Real.exp Δ) ^ 2)) atTop (𝓝 (1 + 1)) :=
    homega_div.add hsqrt
  have hdiv : Tendsto (fun Δ : ℝ ↦
      2 * Real.exp E /
        (omegaZero α E Δ σ / (α * Real.exp Δ) +
          Real.sqrt (omegaDisc α E Δ σ / (α * Real.exp Δ) ^ 2))) atTop
      (𝓝 (2 * Real.exp E / (1 + 1))) :=
    tendsto_const_nhds.div hden (by norm_num)
  have hval : 2 * Real.exp E / (1 + 1 : ℝ) = Real.exp E := by ring
  rwa [hval] at hdiv

/-- Exact large-$\Delta$ limit $\lim_{\Delta \to +\infty} \psi_\Delta(\sigma, E) = 0$ for fixed
$\alpha > 0, E, \sigma \in \mathbb{R}$. -/
theorem tendsto_psiExponent_atTop_delta {α : ℝ} (hα : 0 < α) (E σ : ℝ) :
    Tendsto (fun Δ ↦ psiExponent α E Δ σ) atTop (𝓝 0) := by
  have hlog : Tendsto (fun Δ ↦ Real.log (phiRate α E Δ σ)) atTop (𝓝 E) := by
    have hcomp := (Real.continuousAt_log (Real.exp_ne_zero E)).tendsto.comp
      (tendsto_phiRate_atTop_delta hα E σ)
    rwa [Real.log_exp] at hcomp
  have hsub : Tendsto (fun Δ ↦ E - Real.log (phiRate α E Δ σ)) atTop (𝓝 (E - E)) :=
    Tendsto.const_sub E hlog
  simpa [psiExponent_def] using hsub

end MonotonicityAndLimits

/-! ### Non-Vacuity Parameter Witnesses -/

section ParameterWitnesses

/-- Subcritical parameter witness from Figure 2 of the paper: $\alpha = 1$, $E = \log 3$,
$\Delta = 1/10$, $\sigma = 0$ satisfies $\Delta < \Delta_c(0)$. -/
theorem subcritical_witness_fig2 :
    (1 : ℝ) / 10 < critDelta 1 (Real.log 3) 0 := by
  rw [critDelta_def, Real.exp_zero, one_mul, Real.exp_log (by norm_num)]
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have hexp : Real.exp (1 / 10 : ℝ) < 3 / 2 := by
    have h := Real.exp_bound (x := (1 / 10 : ℝ)) (n := 2) (by norm_num)
    have habs : |Real.exp (1 / 10) - (1 + 1 / 10)| ≤ 1 / 100 := by
      have h1 : (10 ^ 2 : ℝ)⁻¹ * (3 / (2 * 2)) ≤ 1 / 100 := by norm_num
      have h2 : |Real.exp (1 / 10) - (1 + 1 / 10)| ≤ (10 ^ 2 : ℝ)⁻¹ * (3 / (2 * 2)) := by
        simpa [Finset.sum_range_succ, Nat.factorial] using h
      exact h2.trans h1
    linarith [(abs_le.mp habs).2]
  linarith

/-- Supercritical parameter witness from Figure 2 of the paper: $\alpha = 1$, $E = \log 3$,
$\Delta = 2$, $\sigma = 0$ satisfies $\Delta_c(0) < \Delta$ and
$\max\{E - \Delta, 0\} < \log 2 < E$. -/
theorem supercritical_witness_fig2 :
    critDelta 1 (Real.log 3) 0 < 2 ∧
      max (Real.log 3 - 2) 0 < Real.log 2 ∧ Real.log 2 < Real.log 3 := by
  have hcrit : critDelta 1 (Real.log 3) 0 = Real.log (3 / 2) := by
    rw [critDelta_def, Real.exp_zero, one_mul, Real.exp_log (by norm_num)]
    norm_num
  have hlt1 : critDelta 1 (Real.log 3) 0 < 2 := by
    rw [hcrit, Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h2 : (2 : ℝ) < Real.exp 2 := h1.trans (Real.exp_lt_exp.mpr (by norm_num))
    linarith
  have hlog3 : Real.log 3 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h2 : (4 : ℝ) < Real.exp 2 := by
      calc
        (4 : ℝ) = 2 * 2 := by norm_num
        _ < Real.exp 1 * Real.exp 1 := mul_lt_mul' h1.le h1 (by positivity) (by positivity)
        _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
    linarith
  have hmax : max (Real.log 3 - 2) 0 < Real.log 2 := by
    rw [max_eq_right (by linarith)]
    exact Real.log_pos (by norm_num)
  exact ⟨hlt1, hmax, Real.log_lt_log (by norm_num) (by norm_num)⟩

end ParameterWitnesses

end Papers.arxiv_2508_19983

