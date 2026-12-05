module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hasan Akin, "One-dimensional $q$-state
   modified Potts model and its thermodynamic functions", arXiv:2504.17616 (v1),
   https://arxiv.org/abs/2504.17616. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17616.SpectrumAndFreeEnergy

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Thermodynamic Functions of the 1D $q$-State Modified Potts Model

This module formalizes Section 4 of Hasan Akın,
*One-dimensional $q$-state modified Potts model and its thermodynamic functions*
(`arXiv:2504.17616v1`), deriving the exact closed-form expressions, derivative identities, and
$C^\infty$ smoothness of entropy (`Entropy1`, `Entropy1a`), magnetization per spin (`Mag-Formula1`),
magnetic susceptibility (`Susc1a`, `Susceptibility`), and specific heat capacity (`capacity`) from
`freeEnergy` and `largestEigenvalue`.

## Main declarations

- `Papers.arxiv_2504_17616.freeEnergyTemp`: temperature-parametrized free energy
  $F(T, h, J, q) = f(1/T, h, J, q)$, with `ContDiffAt ℝ ⊤` smoothness in `h`, `β ≠ 0`, `T ≠ 0`.
- `Papers.arxiv_2504_17616.entropy`, `Papers.arxiv_2504_17616.entropyTemp`: exact entropy per
  site (`Entropy1a`) and proofs of $S = -\partial F/\partial T = \beta^2 \partial f/\partial \beta$
  (`Entropy1`).
- `Papers.arxiv_2504_17616.magnetization`, `Papers.arxiv_2504_17616.magnetizationTemp`:
  magnetization per spin (`Mag-Formula1`) and proof of $m = -\partial f/\partial h$.
- `Papers.arxiv_2504_17616.susceptibility`, `Papers.arxiv_2504_17616.susceptibilityTemp`:
  magnetic susceptibility (`Susc1a`, `Susceptibility`) and proofs of
  $\chi = \partial m/\partial h = -\partial^2 f/\partial h^2$.
- `Papers.arxiv_2504_17616.heatCapacity`, `Papers.arxiv_2504_17616.heatCapacityTemp`:
  specific heat capacity (`capacity`) and proofs of
  $C = \beta^2 \partial^2_\beta \ln \lambda_{\max} = -T \partial^2_T F = T \partial_T S$.
- `Papers.arxiv_2504_17616.thermo_witness_pos_J`,
  `Papers.arxiv_2504_17616.thermo_witness_neg_J`: non-degenerate parameter witnesses verifying
  joint satisfiability on the paper's antiferromagnetic and ferromagnetic parameter regimes.

## Source correspondence

Corresponds to `Modified-Potts-Model-JSTAT.tex`, Section 4:
- `\eqref{Entropy1}`, `\eqref{Entropy1a}`: `entropy`, `entropyTemp`,
  `entropy_eq_beta_sq_mul_deriv_freeEnergy`, `entropyTemp_eq_neg_deriv_freeEnergyTemp`,
  `entropyTemp_eq`.
- `\eqref{Mag-Formula1}`: `magnetization`, `magnetizationTemp`,
  `magnetization_eq_neg_deriv_freeEnergy_h`.
- `\eqref{Susc1a}`, `\eqref{Susceptibility}`: `susceptibility`, `susceptibilityTemp`,
  `susceptibility_eq_deriv_magnetization_h`, `susceptibility_eq_neg_iteratedDeriv_two_freeEnergy_h`.
- Section 4.4 (`\eqref{capacity}`, line 780): `heatCapacity`, `heatCapacityTemp`,
  `heatCapacityTemp_eq`, `heatCapacity_eq_beta_sq_mul_iteratedDeriv_two`,
  `heatCapacityTemp_eq_neg_T_mul_iteratedDeriv_two_freeEnergyTemp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17616

open Filter Topology
open scoped ContDiff

/-! ### 1. Positivity Helpers and Temperature-Parametrized Free Energy -/

section FreeEnergySmooth

private lemma cast_sub_one_nonneg {q : ℕ} (hq : 1 ≤ q) : (0 : ℝ) ≤ (q : ℝ) - 1 :=
  sub_nonneg.mpr (Nat.one_le_cast.mpr hq)

private lemma one_add_mul_ne_zero {c E : ℝ} (hc : 0 ≤ c) (hE : 0 < E) : 1 + c * E ≠ 0 :=
  (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc hE.le)).ne'

private lemma one_add_mul_ne_zero' {c E : ℝ} (hc : 0 ≤ c) (hE : 0 < E) : 1 + E * c ≠ 0 := by
  simpa [mul_comm] using one_add_mul_ne_zero hc hE

private lemma pottsDenom_pos {q : ℕ} (hq : 1 ≤ q) (x : ℝ) :
    0 < 1 + ((q : ℝ) - 1) * Real.exp x :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (cast_sub_one_nonneg hq) (Real.exp_pos x).le)

private lemma pottsDenom_pos' {q : ℕ} (hq : 1 ≤ q) (x : ℝ) :
    0 < 1 + Real.exp x * ((q : ℝ) - 1) := by
  simpa [mul_comm] using pottsDenom_pos hq x

/-- Temperature-parametrized bulk free energy per site $F(T, h, J, q) = f(1/T, h, J, q)$
with $k_B = 1$ ($\beta = 1/T$). -/
def freeEnergyTemp (T h J : ℝ) (q : ℕ) : ℝ :=
  freeEnergy (1 / T) h J q

/-- Definitional unfolding of `freeEnergyTemp`. -/
lemma freeEnergyTemp_def (T h J : ℝ) (q : ℕ) :
    freeEnergyTemp T h J q = freeEnergy (1 / T) h J q := by rfl

/-- Expanded formula for `freeEnergyTemp` when `1 ≤ q` and `T ≠ 0`:
$F(T, h, J, q) = T h + J - T \ln(1 + (q-1)e^{2(h + J/T)})$. -/
theorem freeEnergyTemp_eq {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : T ≠ 0) (h J : ℝ) :
    freeEnergyTemp T h J q =
      T * h + J - T * Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J / T))) := by
  rw [freeEnergyTemp_def, freeEnergy_eq_neg_inv_beta_mul_add_log hq]
  have hinv : -(1 / (1 / T)) = -T := by field_simp [hT]
  rw [hinv, show 2 * h + 2 * J * (1 / T) = 2 * (h + J / T) by ring]
  field_simp [hT]
  ring

/-- `fun β' ↦ Real.log (largestEigenvalue q β' h J)` is $C^\infty$ at every `β : ℝ` for
`1 ≤ q`. -/
theorem contDiff_log_largestEigenvalue_beta {q : ℕ} (hq : 1 ≤ q) (h J : ℝ) :
    ContDiff ℝ ⊤ (fun β' : ℝ ↦ Real.log (largestEigenvalue q β' h J)) := by
  have heq : (fun β' : ℝ ↦ Real.log (largestEigenvalue q β' h J)) =
      fun β' : ℝ ↦ -h - J * β' + Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β'))) := by
    ext β'
    have hd := pottsDenom_pos hq (2 * h + 2 * J * β')
    rw [largestEigenvalue_def, Real.log_mul (Real.exp_pos _).ne' hd.ne', Real.log_exp]
    ring_nf
  rw [heq]
  refine (contDiff_const.sub (contDiff_const.mul contDiff_id)).add ?_
  refine ContDiff.log ?_ fun β' ↦ (pottsDenom_pos hq (2 * (h + J * β'))).ne'
  exact contDiff_const.add (contDiff_const.mul
    ((contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id))).exp))

/-- For `1 ≤ q` and fixed `β, J : ℝ`, `fun h' ↦ freeEnergy β h' J q` is $C^\infty$ on `ℝ`. -/
theorem contDiff_freeEnergy_h {q : ℕ} (hq : 1 ≤ q) (β J : ℝ) :
    ContDiff ℝ ⊤ (fun h' : ℝ ↦ freeEnergy β h' J q) := by
  have heq : (fun h' : ℝ ↦ freeEnergy β h' J q) =
      fun h' : ℝ ↦ -(1 / β) *
        (-h' - J * β + Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * h' + 2 * J * β))) := by
    ext h'
    exact freeEnergy_eq_neg_inv_beta_mul_add_log hq β h' J
  rw [heq]
  refine contDiff_const.mul ((contDiff_id.neg.sub contDiff_const).add ?_)
  refine ContDiff.log ?_ fun h' ↦ (pottsDenom_pos hq (2 * h' + 2 * J * β)).ne'
  exact contDiff_const.add (contDiff_const.mul
    (((contDiff_const.mul contDiff_id).add contDiff_const).exp))

/-- For `1 ≤ q` and `β ≠ 0`, `fun β' ↦ freeEnergy β' h J q` is $C^\infty$ at `β`. -/
theorem contDiffAt_freeEnergy_beta {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ : β ≠ 0) (h J : ℝ) :
    ContDiffAt ℝ ⊤ (fun β' : ℝ ↦ freeEnergy β' h J q) β := by
  have heq : (fun β' : ℝ ↦ freeEnergy β' h J q) =
      fun β' : ℝ ↦ -(1 / β') * Real.log (largestEigenvalue q β' h J) := by
    ext β'
    exact freeEnergy_eq_neg_inv_beta_mul_log_largestEigenvalue β' h J q
  rw [heq]
  refine ((contDiffAt_const.div contDiffAt_id hβ).neg).mul ?_
  exact (contDiff_log_largestEigenvalue_beta hq h J).contDiffAt

/-- For `1 ≤ q` and `T ≠ 0`, `fun T' ↦ freeEnergyTemp T' h J q` is $C^\infty$ at `T`. -/
theorem contDiffAt_freeEnergyTemp_T {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : T ≠ 0) (h J : ℝ) :
    ContDiffAt ℝ ⊤ (fun T' : ℝ ↦ freeEnergyTemp T' h J q) T := by
  have h1T : 1 / T ≠ 0 := one_div_ne_zero hT
  have hcomp :=
    (contDiffAt_freeEnergy_beta hq h1T h J).comp T (contDiffAt_const.div contDiffAt_id hT)
  exact hcomp

end FreeEnergySmooth

/-! ### 2. Entropy (`Entropy1`, `Entropy1a`) -/

section Entropy

/-- Entropy per site $S(\beta, h, J, q)$ (`Entropy1a`). -/
def entropy (β h J : ℝ) (q : ℕ) : ℝ :=
  (J * (1 - ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) * β +
    (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) *
      Real.log (Real.exp (-h - J * β) * (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))))) /
    (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β)))

/-- Definitional unfolding of `entropy`. -/
lemma entropy_def (β h J : ℝ) (q : ℕ) :
    entropy β h J q =
      (J * (1 - ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) * β +
        (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) *
          Real.log (Real.exp (-h - J * β) * (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))))) /
        (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) := by rfl

/-- Temperature-parametrized entropy $S(T, h, J, q) = S(1/T, h, J, q)$. -/
def entropyTemp (T h J : ℝ) (q : ℕ) : ℝ :=
  entropy (1 / T) h J q

/-- Definitional unfolding of `entropyTemp`. -/
lemma entropyTemp_def (T h J : ℝ) (q : ℕ) :
    entropyTemp T h J q = entropy (1 / T) h J q := by rfl

/-- Exact match of `entropyTemp` with the second expression in `\eqref{Entropy1a}` for `T ≠ 0`. -/
theorem entropyTemp_eq {T : ℝ} (hT : T ≠ 0) (h J : ℝ) (q : ℕ) :
    entropyTemp T h J q =
      (J * (1 - Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1)) * T⁻¹ +
        (1 + Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1)) *
          Real.log (Real.exp (-(J + h * T) / T) *
            (1 + Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1)))) /
        (1 + Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1)) := by
  rw [entropyTemp_def, entropy_def]
  have h1 : J * (1 / T) = J / T := by ring
  have h2 : -h - J / T = -(J + h * T) / T := by field_simp [hT]; ring
  rw [h1, h2]
  simp only [one_div, mul_comm ((q : ℝ) - 1) _]

/-- Simplified closed form for `entropy` when `1 ≤ q`:
$S(\beta, h, J, q) = -h + \ln(1 + (q-1)e^{2(h+J\beta)}) -
  \frac{2 J \beta (q-1)e^{2(h+J\beta)}}{1 + (q-1)e^{2(h+J\beta)}}$. -/
theorem entropy_eq_simplified {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    entropy β h J q =
      -h + Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) -
        (2 * J * β * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) /
          (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) := by
  have hd := pottsDenom_pos hq (2 * (h + J * β))
  rw [entropy_def, Real.log_mul (Real.exp_pos _).ne' hd.ne', Real.log_exp]
  set E := Real.exp (2 * (h + J * β))
  set c : ℝ := (q : ℝ) - 1
  field_simp [one_add_mul_ne_zero (c := c) (E := E) (cast_sub_one_nonneg hq) (Real.exp_pos _)]
  ring

/-- Simplified closed form for `entropyTemp` when `1 ≤ q`. -/
theorem entropyTemp_eq_simplified {q : ℕ} (hq : 1 ≤ q) (T h J : ℝ) :
    entropyTemp T h J q =
      -h + Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J / T))) -
        (2 * (J / T) * ((q : ℝ) - 1) * Real.exp (2 * (h + J / T))) /
          (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J / T))) := by
  rw [entropyTemp_def, entropy_eq_simplified hq]
  simp only [mul_one_div]
  ring

private lemma hasDerivAt_one_div {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 1 / t) (-1 / x ^ 2) x := by
  convert hasDerivAt_inv hx using 1
  · ext t; simp [one_div]
  · ring

private lemma hasDerivAt_neg_one_div {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -(1 / t)) (1 / x ^ 2) x := by
  convert (hasDerivAt_one_div hx).fun_neg using 1
  ring

private lemma hasDerivAt_pottsExp_beta (h J β : ℝ) :
    HasDerivAt (fun β' : ℝ ↦ Real.exp (2 * (h + J * β')))
      (2 * J * Real.exp (2 * (h + J * β))) β := by
  have hlin : HasDerivAt (fun β' : ℝ ↦ 2 * (h + J * β')) (2 * J) β := by
    convert (((hasDerivAt_id β).const_mul J).const_add h).const_mul 2 using 1
    · ext β'; simp [id]
    · ring
  simpa [mul_comm] using hlin.exp

private lemma hasDerivAt_log_pottsDenom_beta {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    HasDerivAt (fun β' : ℝ ↦ Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β'))))
      ((2 * J * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) /
        (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β)))) β := by
  have hd := pottsDenom_pos hq (2 * (h + J * β))
  have hnum : HasDerivAt (fun β' : ℝ ↦ 1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β')))
      (2 * J * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) β := by
    have hm := (hasDerivAt_pottsExp_beta h J β).const_mul ((q : ℝ) - 1)
    simpa [mul_left_comm, mul_assoc] using hm.const_add 1
  exact hnum.log hd.ne'

/-- Exact first derivative of `β' ↦ Real.log (largestEigenvalue q β' h J)`. -/
theorem hasDerivAt_log_largestEigenvalue_beta {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    HasDerivAt (fun β' : ℝ ↦ Real.log (largestEigenvalue q β' h J))
      (-(J * (1 - ((q : ℝ) - 1) * Real.exp (2 * (h + J * β)))) /
        (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β)))) β := by
  have heq : (fun β' : ℝ ↦ Real.log (largestEigenvalue q β' h J)) =
      fun β' : ℝ ↦ -h - J * β' + Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β'))) := by
    ext β'
    have hd := pottsDenom_pos hq (2 * h + 2 * J * β')
    rw [largestEigenvalue_def, Real.log_mul (Real.exp_pos _).ne' hd.ne', Real.log_exp]
    ring_nf
  rw [heq]
  have hlin : HasDerivAt (fun β' : ℝ ↦ -h - J * β') (-J) β := by
    convert (hasDerivAt_const β (-h)).fun_sub ((hasDerivAt_const β J).fun_mul (hasDerivAt_id β))
      using 1
    · ext β'; simp [id]
    · ring
  convert hlin.add (hasDerivAt_log_pottsDenom_beta hq β h J) using 1
  set E := Real.exp (2 * (h + J * β))
  set c : ℝ := (q : ℝ) - 1
  field_simp [one_add_mul_ne_zero (c := c) (E := E) (cast_sub_one_nonneg hq) (Real.exp_pos _)]
  ring

/-- Exact derivative of `freeEnergy` with respect to `β` (`β ≠ 0`, `1 ≤ q`):
$\partial_\beta f(\beta, h, J, q) = S(\beta, h, J, q) / \beta^2$. -/
theorem hasDerivAt_freeEnergy_beta {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ : β ≠ 0) (h J : ℝ) :
    HasDerivAt (fun β' : ℝ ↦ freeEnergy β' h J q) (entropy β h J q / β ^ 2) β := by
  have heq : (fun β' : ℝ ↦ freeEnergy β' h J q) =
      fun β' : ℝ ↦ -(1 / β') * Real.log (largestEigenvalue q β' h J) := by
    ext β'
    exact freeEnergy_eq_neg_inv_beta_mul_log_largestEigenvalue β' h J q
  rw [heq]
  have hinv := hasDerivAt_neg_one_div hβ
  have hL := hasDerivAt_log_largestEigenvalue_beta hq β h J
  convert hinv.mul hL using 1
  have hl : Real.log (largestEigenvalue q β h J) =
      Real.log (Real.exp (-h - J * β) * (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β)))) := by
    rw [largestEigenvalue_def]
    ring_nf
  rw [entropy_def, ← hl]
  set E := Real.exp (2 * (h + J * β))
  set c : ℝ := (q : ℝ) - 1
  field_simp [hβ,
    one_add_mul_ne_zero (c := c) (E := E) (cast_sub_one_nonneg hq) (Real.exp_pos _)]
  ring

/-- Exact derivative of `freeEnergyTemp` with respect to `T` (`T ≠ 0`, `1 ≤ q`):
$\partial_T F(T, h, J, q) = -S(T, h, J, q)$. -/
theorem hasDerivAt_freeEnergyTemp_T {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : T ≠ 0) (h J : ℝ) :
    HasDerivAt (fun T' : ℝ ↦ freeEnergyTemp T' h J q) (-entropyTemp T h J q) T := by
  have h1T : 1 / T ≠ 0 := one_div_ne_zero hT
  have heq : (fun T' : ℝ ↦ freeEnergyTemp T' h J q) =
      (fun β' : ℝ ↦ freeEnergy β' h J q) ∘ (fun T' : ℝ ↦ 1 / T') := rfl
  rw [heq]
  convert (hasDerivAt_freeEnergy_beta hq h1T h J).comp T (hasDerivAt_one_div hT) using 1
  rw [entropyTemp_def]
  field_simp [hT]

/-- First equality of `\eqref{Entropy1}`: $S(\beta, h, J, q) = \beta^2 \partial_\beta f$. -/
theorem entropy_eq_beta_sq_mul_deriv_freeEnergy {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ : β ≠ 0)
    (h J : ℝ) :
    entropy β h J q = β ^ 2 * deriv (fun β' : ℝ ↦ freeEnergy β' h J q) β := by
  rw [(hasDerivAt_freeEnergy_beta hq hβ h J).deriv]
  field_simp [hβ]

/-- Second equality of `\eqref{Entropy1}`: $S(T, h, J, q) = -\partial_T F$. -/
theorem entropyTemp_eq_neg_deriv_freeEnergyTemp {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : T ≠ 0)
    (h J : ℝ) :
    entropyTemp T h J q = -deriv (fun T' : ℝ ↦ freeEnergyTemp T' h J q) T := by
  rw [(hasDerivAt_freeEnergyTemp_T hq hT h J).deriv, neg_neg]

/-- `fun β' ↦ entropy β' h J q` is $C^\infty$ on `ℝ` when `1 ≤ q`. -/
theorem contDiff_entropy_beta {q : ℕ} (hq : 1 ≤ q) (h J : ℝ) :
    ContDiff ℝ ⊤ (fun β' : ℝ ↦ entropy β' h J q) := by
  have heq : (fun β' : ℝ ↦ entropy β' h J q) =
      fun β' : ℝ ↦ -h + Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β'))) -
        (2 * J * β' * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β'))) /
          (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β'))) := by
    ext β'
    exact entropy_eq_simplified hq β' h J
  rw [heq]
  have hden : ContDiff ℝ ⊤ (fun β' : ℝ ↦ 1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β'))) :=
    contDiff_const.add (contDiff_const.mul
      ((contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id))).exp))
  have hden_ne : ∀ β' : ℝ, 1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β')) ≠ 0 := fun β' ↦
    (pottsDenom_pos hq (2 * (h + J * β'))).ne'
  refine (contDiff_const.add (hden.log hden_ne)).sub ?_
  have hnum : ContDiff ℝ ⊤
      (fun β' : ℝ ↦ 2 * J * β' * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β'))) :=
    (((contDiff_const.mul contDiff_id).mul contDiff_const).mul
      ((contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id))).exp))
  exact hnum.div hden hden_ne

/-- `fun T' ↦ entropyTemp T' h J q` is $C^\infty$ at every `T ≠ 0` when `1 ≤ q`. -/
theorem contDiffAt_entropyTemp_T {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : T ≠ 0) (h J : ℝ) :
    ContDiffAt ℝ ⊤ (fun T' : ℝ ↦ entropyTemp T' h J q) T :=
  (contDiff_entropy_beta hq h J).contDiffAt.comp T (contDiffAt_const.div contDiffAt_id hT)

end Entropy

/-! ### 3. Magnetization per Spin (`Mag-Formula1`) -/

section Magnetization

/-- Magnetization per spin $m(\beta, h, J, q)$ (`Mag-Formula1`). -/
def magnetization (β h J : ℝ) (q : ℕ) : ℝ :=
  (-1 + Real.exp (2 * (h + J * β)) * ((q : ℝ) - 1)) /
    ((1 + Real.exp (2 * (h + J * β)) * ((q : ℝ) - 1)) * β)

/-- Definitional unfolding of `magnetization`. -/
lemma magnetization_def (β h J : ℝ) (q : ℕ) :
    magnetization β h J q =
      (-1 + Real.exp (2 * (h + J * β)) * ((q : ℝ) - 1)) /
        ((1 + Real.exp (2 * (h + J * β)) * ((q : ℝ) - 1)) * β) := by rfl

/-- Temperature-parametrized magnetization $m(T, h, J, q) = m(1/T, h, J, q)$. -/
def magnetizationTemp (T h J : ℝ) (q : ℕ) : ℝ :=
  magnetization (1 / T) h J q

/-- Definitional unfolding of `magnetizationTemp`. -/
lemma magnetizationTemp_def (T h J : ℝ) (q : ℕ) :
    magnetizationTemp T h J q = magnetization (1 / T) h J q := by rfl

/-- Equivalent `1 - 2 / denom` representation of `magnetization` for `1 ≤ q` and `β ≠ 0`. -/
theorem magnetization_eq_sub {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ : β ≠ 0) (h J : ℝ) :
    magnetization β h J q =
      (1 / β) * (1 - 2 / (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β)))) := by
  rw [magnetization_def]
  set E := Real.exp (2 * (h + J * β))
  set c : ℝ := (q : ℝ) - 1
  field_simp [hβ,
    one_add_mul_ne_zero (c := c) (E := E) (cast_sub_one_nonneg hq) (Real.exp_pos _),
    one_add_mul_ne_zero' (c := c) (E := E) (cast_sub_one_nonneg hq) (Real.exp_pos _)]
  ring

/-- Temperature-parametrized magnetization when `T ≠ 0`. -/
theorem magnetizationTemp_eq {T : ℝ} (hT : T ≠ 0) (h J : ℝ) (q : ℕ) :
    magnetizationTemp T h J q =
      T * ((-1 + Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1)) /
        (1 + Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1))) := by
  rw [magnetizationTemp_def, magnetization_def,
    show 2 * (h + J * (1 / T)) = 2 * (h + J / T) by ring]
  field_simp [hT]

private lemma hasDerivAt_pottsDenom_h (q : ℕ) (β h J : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ 1 + ((q : ℝ) - 1) * Real.exp (2 * (h' + J * β)))
      (2 * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) h := by
  have hexp : HasDerivAt (fun h' : ℝ ↦ Real.exp (2 * (h' + J * β)))
      (2 * Real.exp (2 * (h + J * β))) h := by
    have hlin : HasDerivAt (fun h' : ℝ ↦ 2 * (h' + J * β)) 2 h := by
      simpa using ((hasDerivAt_id h).add_const (J * β)).const_mul 2
    simpa [mul_comm] using hlin.exp
  simpa [mul_left_comm, mul_assoc] using (hexp.const_mul ((q : ℝ) - 1)).const_add 1

/-- Exact derivative of `fun h' ↦ freeEnergy β h' J q` (`1 ≤ q`, `β ≠ 0`):
$\partial_h f(\beta, h, J, q) = -m(\beta, h, J, q)$. -/
theorem hasDerivAt_freeEnergy_h {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ : β ≠ 0) (h J : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ freeEnergy β h' J q) (-magnetization β h J q) h := by
  have heq : (fun h' : ℝ ↦ freeEnergy β h' J q) =
      fun h' : ℝ ↦ -(1 / β) *
        (-h' - J * β + Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * (h' + J * β)))) := by
    ext h'
    rw [freeEnergy_eq_neg_inv_beta_mul_add_log hq β h' J,
      show 2 * h' + 2 * J * β = 2 * (h' + J * β) by ring]
  rw [heq]
  have hd := pottsDenom_pos hq (2 * (h + J * β))
  have hlog := (hasDerivAt_pottsDenom_h q β h J).log hd.ne'
  have hinner : HasDerivAt (fun h' : ℝ ↦ -h' - J * β) (-1) h := by
    simpa using (hasDerivAt_id h).neg.sub_const (J * β)
  convert (hinner.add hlog).const_mul (-(1 / β)) using 1
  rw [magnetization_eq_sub hq hβ h J]
  set E := Real.exp (2 * (h + J * β))
  set c : ℝ := (q : ℝ) - 1
  field_simp [hβ,
    one_add_mul_ne_zero (c := c) (E := E) (cast_sub_one_nonneg hq) (Real.exp_pos _)]
  ring

/-- `magnetization β h J q = -deriv (fun h' ↦ freeEnergy β h' J q) h` (`\eqref{Mag-Formula1}`). -/
theorem magnetization_eq_neg_deriv_freeEnergy_h {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ : β ≠ 0)
    (h J : ℝ) :
    magnetization β h J q = -deriv (fun h' : ℝ ↦ freeEnergy β h' J q) h := by
  rw [(hasDerivAt_freeEnergy_h hq hβ h J).deriv, neg_neg]

/-- `fun h' ↦ magnetization β h' J q` is $C^\infty$ on `ℝ` when `1 ≤ q`. -/
theorem contDiff_magnetization_h {q : ℕ} (hq : 1 ≤ q) (β J : ℝ) :
    ContDiff ℝ ⊤ (fun h' : ℝ ↦ magnetization β h' J q) := by
  have hden : ContDiff ℝ ⊤
      (fun h' : ℝ ↦ (1 + Real.exp (2 * (h' + J * β)) * ((q : ℝ) - 1)) * β) :=
    (contDiff_const.add (((contDiff_const.mul (contDiff_id.add contDiff_const)).exp).mul
      contDiff_const)).mul contDiff_const
  rcases eq_or_ne β 0 with rfl | hβ
  · have hz : (fun h' : ℝ ↦ magnetization 0 h' J q) = 0 := by
      ext h'; simp [magnetization_def]
    rw [hz]
    exact contDiff_const
  · refine ContDiff.div ?_ hden fun h' ↦ mul_ne_zero (pottsDenom_pos' hq (2 * (h' + J * β))).ne' hβ
    exact contDiff_const.add
      (((contDiff_const.mul (contDiff_id.add contDiff_const)).exp).mul contDiff_const)

/-- `fun β' ↦ magnetization β' h J q` is $C^\infty$ at every `β ≠ 0` when `1 ≤ q`. -/
theorem contDiffAt_magnetization_beta {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ : β ≠ 0) (h J : ℝ) :
    ContDiffAt ℝ ⊤ (fun β' : ℝ ↦ magnetization β' h J q) β := by
  refine ContDiffAt.div ?_ ?_ (mul_ne_zero (pottsDenom_pos' hq (2 * (h + J * β))).ne' hβ)
  · exact contDiffAt_const.add
      (((contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).exp).mul
        contDiffAt_const)
  · exact (contDiffAt_const.add
      (((contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).exp).mul
        contDiffAt_const)).mul contDiffAt_id

end Magnetization

/-! ### 4. Magnetic Susceptibility (`Susc1a`, `Susceptibility`) -/

section Susceptibility

/-- Magnetic susceptibility $\chi(\beta, h, J, q)$ (`Susceptibility`). -/
def susceptibility (β h J : ℝ) (q : ℕ) : ℝ :=
  (4 * Real.exp (2 * (h + J * β)) * ((q : ℝ) - 1)) /
    ((1 + Real.exp (2 * (h + J * β)) * ((q : ℝ) - 1)) ^ 2 * β)

/-- Definitional unfolding of `susceptibility`. -/
lemma susceptibility_def (β h J : ℝ) (q : ℕ) :
    susceptibility β h J q =
      (4 * Real.exp (2 * (h + J * β)) * ((q : ℝ) - 1)) /
        ((1 + Real.exp (2 * (h + J * β)) * ((q : ℝ) - 1)) ^ 2 * β) := by rfl

/-- Temperature-parametrized susceptibility $\chi(T, h, J, q) = \chi(1/T, h, J, q)$. -/
def susceptibilityTemp (T h J : ℝ) (q : ℕ) : ℝ :=
  susceptibility (1 / T) h J q

/-- Definitional unfolding of `susceptibilityTemp`. -/
lemma susceptibilityTemp_def (T h J : ℝ) (q : ℕ) :
    susceptibilityTemp T h J q = susceptibility (1 / T) h J q := by rfl

/-- Temperature-parametrized susceptibility for `T ≠ 0`. -/
theorem susceptibilityTemp_eq {T : ℝ} (hT : T ≠ 0) (h J : ℝ) (q : ℕ) :
    susceptibilityTemp T h J q =
      T * ((4 * Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1)) /
        (1 + Real.exp (2 * (h + J / T)) * ((q : ℝ) - 1)) ^ 2) := by
  rw [susceptibilityTemp_def, susceptibility_def,
    show 2 * (h + J * (1 / T)) = 2 * (h + J / T) by ring]
  field_simp [hT]

/-- Exact derivative of `fun h' ↦ magnetization β h' J q` (`1 ≤ q`, `β ≠ 0`):
$\partial_h m(\beta, h, J, q) = \chi(\beta, h, J, q)$. -/
theorem hasDerivAt_magnetization_h {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ : β ≠ 0) (h J : ℝ) :
    HasDerivAt (fun h' : ℝ ↦ magnetization β h' J q) (susceptibility β h J q) h := by
  have heq : (fun h' : ℝ ↦ magnetization β h' J q) =
      fun h' : ℝ ↦ (1 / β) * (1 - 2 / (1 + ((q : ℝ) - 1) * Real.exp (2 * (h' + J * β)))) := by
    ext h'
    exact magnetization_eq_sub hq hβ h' J
  rw [heq]
  have hd := pottsDenom_pos hq (2 * (h + J * β))
  have hfrac := (hasDerivAt_const h (2 : ℝ)).div (hasDerivAt_pottsDenom_h q β h J) hd.ne'
  have hsub := (hasDerivAt_const h (1 : ℝ)).sub hfrac
  convert hsub.const_mul (1 / β) using 1
  rw [susceptibility_def]
  set E := Real.exp (2 * (h + J * β))
  set c : ℝ := (q : ℝ) - 1
  field_simp [hβ,
    one_add_mul_ne_zero (c := c) (E := E) (cast_sub_one_nonneg hq) (Real.exp_pos _),
    one_add_mul_ne_zero' (c := c) (E := E) (cast_sub_one_nonneg hq) (Real.exp_pos _)]
  ring

/-- `\eqref{Susc1a}`: $\chi(\beta, h, J, q) = \partial_h m(\beta, h, J, q)$. -/
theorem susceptibility_eq_deriv_magnetization_h {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ : β ≠ 0)
    (h J : ℝ) :
    susceptibility β h J q = deriv (fun h' : ℝ ↦ magnetization β h' J q) h :=
  (hasDerivAt_magnetization_h hq hβ h J).deriv.symm

/-- `\eqref{Susceptibility}`: $\chi(\beta, h, J, q) = -\partial_h^2 f(\beta, h, J, q)$. -/
theorem susceptibility_eq_neg_iteratedDeriv_two_freeEnergy_h {q : ℕ} (hq : 1 ≤ q) {β : ℝ}
    (hβ : β ≠ 0) (h J : ℝ) :
    susceptibility β h J q = -iteratedDeriv 2 (fun h' : ℝ ↦ freeEnergy β h' J q) h := by
  have heq : (iteratedDeriv 1 (fun h' : ℝ ↦ freeEnergy β h' J q)) =
      fun h' : ℝ ↦ -magnetization β h' J q := by
    ext h'
    rw [iteratedDeriv_one]
    exact (hasDerivAt_freeEnergy_h hq hβ h' J).deriv
  rw [iteratedDeriv_succ, heq]
  have hneg := (hasDerivAt_magnetization_h hq hβ h J).fun_neg
  rw [hneg.deriv, neg_neg]

/-- `fun h' ↦ susceptibility β h' J q` is $C^\infty$ on `ℝ` when `1 ≤ q`. -/
theorem contDiff_susceptibility_h {q : ℕ} (hq : 1 ≤ q) (β J : ℝ) :
    ContDiff ℝ ⊤ (fun h' : ℝ ↦ susceptibility β h' J q) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · have hz : (fun h' : ℝ ↦ susceptibility 0 h' J q) = 0 := by
      ext h'; simp [susceptibility_def]
    rw [hz]
    exact contDiff_const
  · have hden : ContDiff ℝ ⊤
        (fun h' : ℝ ↦ (1 + Real.exp (2 * (h' + J * β)) * ((q : ℝ) - 1)) ^ 2 * β) :=
      ((contDiff_const.add (((contDiff_const.mul (contDiff_id.add contDiff_const)).exp).mul
        contDiff_const)).pow 2).mul contDiff_const
    refine ContDiff.div ?_ hden fun h' ↦
      mul_ne_zero (pow_ne_zero 2 (pottsDenom_pos' hq (2 * (h' + J * β))).ne') hβ
    exact (contDiff_const.mul
      ((contDiff_const.mul (contDiff_id.add contDiff_const)).exp)).mul contDiff_const

/-- `fun β' ↦ susceptibility β' h J q` is $C^\infty$ at every `β ≠ 0` when `1 ≤ q`. -/
theorem contDiffAt_susceptibility_beta {q : ℕ} (hq : 1 ≤ q) {β : ℝ} (hβ : β ≠ 0) (h J : ℝ) :
    ContDiffAt ℝ ⊤ (fun β' : ℝ ↦ susceptibility β' h J q) β := by
  refine ContDiffAt.div ?_ ?_
      (mul_ne_zero (pow_ne_zero 2 (pottsDenom_pos' hq (2 * (h + J * β))).ne') hβ)
  · exact (contDiffAt_const.mul
      ((contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).exp)).mul
      contDiffAt_const
  · exact ((contDiffAt_const.add
      (((contDiffAt_const.mul (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).exp).mul
        contDiffAt_const)).pow 2).mul contDiffAt_id

end Susceptibility

/-! ### 5. Specific Heat Capacity (`capacity`) -/

section HeatCapacity

/-- Specific heat capacity $C(\beta, h, J, q)$ with $k_B = 1$ (Section 4.4). -/
def heatCapacity (β h J : ℝ) (q : ℕ) : ℝ :=
  (4 * β ^ 2 * J ^ 2 * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) /
    (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) ^ 2

/-- Definitional unfolding of `heatCapacity`. -/
lemma heatCapacity_def (β h J : ℝ) (q : ℕ) :
    heatCapacity β h J q =
      (4 * β ^ 2 * J ^ 2 * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) /
        (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) ^ 2 := by rfl

/-- Temperature-parametrized specific heat capacity $C(T, h, J, q) = C(1/T, h, J, q)$. -/
def heatCapacityTemp (T h J : ℝ) (q : ℕ) : ℝ :=
  heatCapacity (1 / T) h J q

/-- Definitional unfolding of `heatCapacityTemp`. -/
lemma heatCapacityTemp_def (T h J : ℝ) (q : ℕ) :
    heatCapacityTemp T h J q = heatCapacity (1 / T) h J q := by rfl

/-- Exact match of `heatCapacityTemp` with `\eqref{capacity}` for `T ≠ 0`. -/
theorem heatCapacityTemp_eq {T : ℝ} (hT : T ≠ 0) (h J : ℝ) (q : ℕ) :
    heatCapacityTemp T h J q =
      (4 * Real.exp (2 * h + 2 * J / T) * J ^ 2 * ((q : ℝ) - 1)) /
        ((1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J / T))) ^ 2 * T ^ 2) := by
  rw [heatCapacityTemp_def, heatCapacity_def]
  have he1 : 2 * (h + J * (1 / T)) = 2 * h + 2 * J / T := by ring
  rw [he1]
  conv_lhs => rhs; rw [show 2 * h + 2 * J / T = 2 * (h + J / T) by ring]
  field_simp [hT]

/-- `heatCapacity` is nonnegative for all `1 ≤ q` and `β, h, J : ℝ`. -/
theorem heatCapacity_nonneg {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    0 ≤ heatCapacity β h J q := by
  rw [heatCapacity_def]
  have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  positivity

/-- `heatCapacityTemp` is nonnegative for all `1 ≤ q` and `T, h, J : ℝ`. -/
theorem heatCapacityTemp_nonneg {q : ℕ} (hq : 1 ≤ q) (T h J : ℝ) :
    0 ≤ heatCapacityTemp T h J q :=
  heatCapacity_nonneg hq (1 / T) h J

/-- For `2 ≤ q`, `β ≠ 0`, and `J ≠ 0`, `heatCapacity β h J q` is strictly positive. -/
theorem heatCapacity_pos {q : ℕ} (hq : 2 ≤ q) {β : ℝ} (hβ : β ≠ 0) (h : ℝ) {J : ℝ}
    (hJ : J ≠ 0) :
    0 < heatCapacity β h J q := by
  rw [heatCapacity_def]
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hd := pottsDenom_pos (by omega : 1 ≤ q) (2 * (h + J * β))
  positivity

/-- For `2 ≤ q`, `T ≠ 0`, and `J ≠ 0`, `heatCapacityTemp T h J q` is strictly positive. -/
theorem heatCapacityTemp_pos {q : ℕ} (hq : 2 ≤ q) {T : ℝ} (hT : T ≠ 0) (h : ℝ) {J : ℝ}
    (hJ : J ≠ 0) :
    0 < heatCapacityTemp T h J q :=
  heatCapacity_pos hq (one_div_ne_zero hT) h hJ

/-- Second derivative of `β' ↦ Real.log (largestEigenvalue q β' h J)` for `1 ≤ q`. -/
theorem iteratedDeriv_two_log_largestEigenvalue_beta {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    iteratedDeriv 2 (fun β' : ℝ ↦ Real.log (largestEigenvalue q β' h J)) β =
      (4 * J ^ 2 * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) /
        (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) ^ 2 := by
  have heq : (iteratedDeriv 1 (fun β' : ℝ ↦ Real.log (largestEigenvalue q β' h J))) =
      fun β' : ℝ ↦ -(J * (1 - ((q : ℝ) - 1) * Real.exp (2 * (h + J * β')))) /
        (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β'))) := by
    ext β'
    rw [iteratedDeriv_one]
    exact (hasDerivAt_log_largestEigenvalue_beta hq β' h J).deriv
  have heq' : (fun β' : ℝ ↦ -(J * (1 - ((q : ℝ) - 1) * Real.exp (2 * (h + J * β')))) /
        (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β')))) =
      fun β' : ℝ ↦ J - 2 * J / (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β'))) := by
    ext β'
    set E := Real.exp (2 * (h + J * β'))
    set c : ℝ := (q : ℝ) - 1
    field_simp [one_add_mul_ne_zero (c := c) (E := E) (cast_sub_one_nonneg hq) (Real.exp_pos _)]
    ring
  rw [iteratedDeriv_succ, heq, heq']
  have hd := pottsDenom_pos hq (2 * (h + J * β))
  have hden : HasDerivAt (fun β' : ℝ ↦ 1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β')))
      (2 * J * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) β := by
    simpa [mul_left_comm, mul_assoc] using
      ((hasDerivAt_pottsExp_beta h J β).const_mul ((q : ℝ) - 1)).const_add 1
  have hquot := (hasDerivAt_const β (2 * J)).div hden hd.ne'
  have hdiff := (hasDerivAt_const β J).sub hquot
  convert hdiff.deriv using 1
  set E := Real.exp (2 * (h + J * β))
  set c : ℝ := (q : ℝ) - 1
  field_simp [one_add_mul_ne_zero (c := c) (E := E) (cast_sub_one_nonneg hq) (Real.exp_pos _)]
  ring

/-- Line 780 formula ($k_B = 1$):
$C(\beta, h, J, q) = \beta^2 \partial_\beta^2 \ln \lambda_{\max}$. -/
theorem heatCapacity_eq_beta_sq_mul_iteratedDeriv_two {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    heatCapacity β h J q =
      β ^ 2 * iteratedDeriv 2 (fun β' : ℝ ↦ Real.log (largestEigenvalue q β' h J)) β := by
  rw [heatCapacity_def, iteratedDeriv_two_log_largestEigenvalue_beta hq β h J]
  ring

/-- Exact derivative of `fun β' ↦ entropy β' h J q` (`1 ≤ q`):
$\partial_\beta S(\beta, h, J, q) = -\beta \partial_\beta^2 \ln \lambda_{\max}$. -/
theorem hasDerivAt_entropy_beta {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    HasDerivAt (fun β' : ℝ ↦ entropy β' h J q)
      (-(4 * β * J ^ 2 * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) /
        (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) ^ 2) β := by
  have heq : (fun β' : ℝ ↦ entropy β' h J q) =
      fun β' : ℝ ↦ -h + Real.log (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β'))) -
        (2 * J * β' * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β'))) /
          (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β'))) := by
    ext β'
    exact entropy_eq_simplified hq β' h J
  rw [heq]
  have hd := pottsDenom_pos hq (2 * (h + J * β))
  have hexp := hasDerivAt_pottsExp_beta h J β
  have hden : HasDerivAt (fun β' : ℝ ↦ 1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β')))
      (2 * J * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) β := by
    simpa [mul_left_comm, mul_assoc] using (hexp.const_mul ((q : ℝ) - 1)).const_add 1
  have hlog := hasDerivAt_log_pottsDenom_beta hq β h J
  have hnum : HasDerivAt (fun β' : ℝ ↦ 2 * J * β' * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β')))
      ((2 * J * ((q : ℝ) - 1) * Real.exp (2 * (h + J * β))) +
        2 * J * β * ((q : ℝ) - 1) * (2 * J * Real.exp (2 * (h + J * β)))) β := by
    have hlin : HasDerivAt (fun β' : ℝ ↦ 2 * J * β' * ((q : ℝ) - 1))
        (2 * J * ((q : ℝ) - 1)) β := by
      have h1 : HasDerivAt (fun β' : ℝ ↦ 2 * J * β') (2 * J) β := by
        simpa using (hasDerivAt_id β).const_mul (2 * J)
      simpa using h1.mul_const ((q : ℝ) - 1)
    convert hlin.mul hexp using 1
  have hfrac := hnum.div hden hd.ne'
  have h1 := ((hasDerivAt_const β (-h)).add hlog).sub hfrac
  convert h1 using 1
  set E := Real.exp (2 * (h + J * β))
  set c : ℝ := (q : ℝ) - 1
  field_simp [one_add_mul_ne_zero (c := c) (E := E) (cast_sub_one_nonneg hq) (Real.exp_pos _)]
  ring

/-- Exact derivative of `fun T' ↦ entropyTemp T' h J q` (`1 ≤ q`, `T ≠ 0`). -/
theorem hasDerivAt_entropyTemp_T {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : T ≠ 0) (h J : ℝ) :
    HasDerivAt (fun T' : ℝ ↦ entropyTemp T' h J q) (heatCapacityTemp T h J q / T) T := by
  have heq : (fun T' : ℝ ↦ entropyTemp T' h J q) =
      (fun β' : ℝ ↦ entropy β' h J q) ∘ (fun T' : ℝ ↦ 1 / T') := rfl
  rw [heq]
  convert (hasDerivAt_entropy_beta hq (1 / T) h J).comp T (hasDerivAt_one_div hT) using 1
  rw [heatCapacityTemp_def, heatCapacity_def]
  field_simp [hT]

/-- Thermodynamic identity $C(\beta, h, J, q) = -\beta \partial_\beta S(\beta, h, J, q)$. -/
theorem heatCapacity_eq_neg_beta_mul_deriv_entropy {q : ℕ} (hq : 1 ≤ q) (β h J : ℝ) :
    heatCapacity β h J q = -β * deriv (fun β' : ℝ ↦ entropy β' h J q) β := by
  rw [(hasDerivAt_entropy_beta hq β h J).deriv, heatCapacity_def]
  ring

/-- Thermodynamic identity $C(T, h, J, q) = T \partial_T S(T, h, J, q)$ for `T ≠ 0`. -/
theorem heatCapacityTemp_eq_T_mul_deriv_entropyTemp {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : T ≠ 0)
    (h J : ℝ) :
    heatCapacityTemp T h J q = T * deriv (fun T' : ℝ ↦ entropyTemp T' h J q) T := by
  rw [(hasDerivAt_entropyTemp_T hq hT h J).deriv]
  field_simp [hT]

/-- `\eqref{capacity}` second-derivative identity:
$C(T, h, J, q) = -T \frac{\partial^2 F}{\partial T^2}(T, h, J, q)$ for `1 ≤ q` and `T ≠ 0`. -/
theorem heatCapacityTemp_eq_neg_T_mul_iteratedDeriv_two_freeEnergyTemp {q : ℕ} (hq : 1 ≤ q)
    {T : ℝ} (hT : T ≠ 0) (h J : ℝ) :
    heatCapacityTemp T h J q = -T * iteratedDeriv 2 (fun T' : ℝ ↦ freeEnergyTemp T' h J q) T := by
  have hev : (iteratedDeriv 1 (fun T' : ℝ ↦ freeEnergyTemp T' h J q)) =ᶠ[nhds T]
      fun T' : ℝ ↦ -entropyTemp T' h J q := by
    filter_upwards [eventually_ne_nhds hT] with T' hT'
    rw [iteratedDeriv_one]
    exact (hasDerivAt_freeEnergyTemp_T hq hT' h J).deriv
  have hderiv : HasDerivAt (iteratedDeriv 1 (fun T' : ℝ ↦ freeEnergyTemp T' h J q))
      (-(heatCapacityTemp T h J q / T)) T :=
    (hasDerivAt_entropyTemp_T hq hT h J).fun_neg.congr_of_eventuallyEq hev
  rw [iteratedDeriv_succ, hderiv.deriv]
  field_simp [hT]

/-- `fun β' ↦ heatCapacity β' h J q` is $C^\infty$ on `ℝ` when `1 ≤ q`. -/
theorem contDiff_heatCapacity_beta {q : ℕ} (hq : 1 ≤ q) (h J : ℝ) :
    ContDiff ℝ ⊤ (fun β' : ℝ ↦ heatCapacity β' h J q) := by
  have hden : ContDiff ℝ ⊤ (fun β' : ℝ ↦ (1 + ((q : ℝ) - 1) * Real.exp (2 * (h + J * β'))) ^ 2) :=
    (contDiff_const.add (contDiff_const.mul
      ((contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id))).exp))).pow 2
  refine ContDiff.div ?_ hden fun β' ↦ pow_ne_zero 2 (pottsDenom_pos hq (2 * (h + J * β'))).ne'
  exact ((((contDiff_const.mul (contDiff_id.pow 2)).mul contDiff_const).mul contDiff_const).mul
    ((contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id))).exp))

/-- `fun T' ↦ heatCapacityTemp T' h J q` is $C^\infty$ at every `T ≠ 0` when `1 ≤ q`. -/
theorem contDiffAt_heatCapacityTemp_T {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : T ≠ 0) (h J : ℝ) :
    ContDiffAt ℝ ⊤ (fun T' : ℝ ↦ heatCapacityTemp T' h J q) T :=
  (contDiff_heatCapacity_beta hq h J).contDiffAt.comp T (contDiffAt_const.div contDiffAt_id hT)

end HeatCapacity

/-! ### 6. Concrete Parameter Witnesses -/

section Witnesses

/-- Non-vacuity witness on ferromagnetic figure parameters (`J = 9 > 0, h = -8, q = 10, T = 1`). -/
theorem thermo_witness_pos_J :
    freeEnergyTemp 1 (-8) 9 10 = freeEnergy 1 (-8) 9 10 ∧
      0 < susceptibilityTemp 1 (-8) 9 10 ∧
      0 < heatCapacityTemp 1 (-8) 9 10 := by
  refine ⟨by simp [freeEnergyTemp_def], ?_, ?_⟩
  · rw [susceptibilityTemp_eq one_ne_zero]
    have hd := pottsDenom_pos' (by omega : 1 ≤ 10) (2 * ((-8 : ℝ) + 9 / 1))
    norm_num at hd ⊢
    positivity
  · exact heatCapacityTemp_pos (by omega) one_ne_zero (-8) (by norm_num)

/-- Non-vacuity witness on antiferromagnetic figure parameters
(`J = -3 < 0, h = 4, q = 22, β = 9/10`). -/
theorem thermo_witness_neg_J :
    0 < largestEigenvalue 22 (9 / 10) 4 (-3) ∧
      0 < susceptibility (9 / 10) 4 (-3) 22 ∧
      0 < heatCapacity (9 / 10) 4 (-3) 22 := by
  refine ⟨largestEigenvalue_pos (by omega) _ _ _, ?_, ?_⟩
  · rw [susceptibility_def]
    have hd := pottsDenom_pos' (by omega : 1 ≤ 22) (2 * ((4 : ℝ) + (-3) * (9 / 10)))
    have hq1 : (0 : ℝ) < (22 : ℝ) - 1 := by norm_num
    positivity
  · exact heatCapacity_pos (by omega) (by norm_num) 4 (by norm_num)

end Witnesses

end Papers.arxiv_2504_17616
