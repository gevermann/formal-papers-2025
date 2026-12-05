module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bouhmady, Mustapha Serhani, Nadia
   Raissi, "Dynamic Decision Modeling for Viable Short and Long Term Production Policies: An HJB
   Approach", arXiv:2509.12205 (2025-09-15), https://arxiv.org/abs/2509.12205. Original paper
   copyright (c) 2025 Achraf Bouhmady, Mustapha Serhani, and Nadia Raissi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2509_12205.Hamiltonians
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Lax–Friedrichs Numerical Schemes, CFL Stability, and Sensitivity Analysis

Formalizes the Lax–Friedrichs finite-difference schemes in Appendix 7.1 (finite-horizon backward
update) and Appendix 7.2 (infinite-horizon stationary iteration) together with the mesh-resolution
discretization parameters (Section 6.1, Table 3) and parameter sensitivity comparative statics
(Section 6.3, Table 4).

## Main declarations

* **Discrete spatial gradients and Lax–Friedrichs Hamiltonian (Appendix 7.1)**:
  `discreteGradPos`, `discreteGradNeg`, `laxFriedrichsHam`, `laxFriedrichsHam_diag`,
  `laxFriedrichsHam_antitone_pos`, `laxFriedrichsHam_monotone_neg`.
* **Finite-horizon Lax–Friedrichs step and CFL stability**:
  `finiteHorizonLFStep`, `finiteHorizonLFStep_monotone`, `abs_finiteHorizonLFStep_sub_le`,
  and index-discrepancy witness `paperLFScheme_index_typo_ne`.
* **Infinite-horizon stationary Lax–Friedrichs scheme (Appendix 7.2)**:
  `infiniteHorizonLFStep`, `infiniteHorizonLFStep_monotone`, `abs_infiniteHorizonLFStep_sub_le`,
  `abs_iterate_infiniteHorizonLFStep_sub_le`, `contractingWith_infiniteHorizonLFStep`,
  `discreteViabilityKernel`.
* **Table 3 mesh refinement and Section 6.3 sensitivity comparative statics**:
  `meshPointCount`, `table3GridSizes`, `shortTermLFBound0`, `shortTermLFBound1`,
  `shortTermHam_lipschitz_on_constraint`, `table4SensitivityRanges`,
  `table1Params_mem_table4_midpoints`,
  `linearDemand_mono_a`, `linearDemand_anti_b`, `linearDemand_mono_c`, `linearDemand_mono_rho`,
  `shortTermHamiltonian_mono_a`, `shortTermHamiltonian_anti_b`, `shortTermHamiltonian_mono_c`,
  `shortTermHamiltonian_mono_rho`, `longTermHamiltonian_mono_a`, `longTermHamiltonian_anti_b`,
  `longTermHamiltonian_mono_c`, `longTermHamiltonian_mono_rho`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.12205`, 2025-09-15):
Section 6.1 Table 3 (`lines 1016–1032`), Section 6.3 Table 4 (`lines 1101–1146`), and
Appendix 7.1–7.2 (`lines 1165–1225`).

## Formalization notes

* Appendix 7.1 (`line 1181`): the discrete spatial gradient display for `D^+ v^{n+1}(x_I)` and
  `D^- v^{n+1}(x_I)` writes `v^n` on the right-hand side instead of `v^{n+1}` (as used in
  equations `(\ref{LF})` on `line 1176` and `line 1185`); witnessed by
  `paperLFScheme_index_typo_ne`.
* Section 6.1 Table 3 (`line 1026`): row `M_I = M_P = 513` displays `\Delta t = 0.0079` while the
  halving sequence `M = 65, 129, 257` uses `\Delta t = 0.0062, 0.00315, 0.00158` (preserving
  `CFL ≈ 0.8`), reflecting a decimal-place shift relative to `0.00079`.
-/

public section

open Filter Set
open scoped Topology NNReal BoundedContinuousFunction

namespace Papers.arxiv_2509_12205

/-! ### 1. Finite-Horizon Lax–Friedrichs Scheme and CFL Stability (Appendix 7.1) -/

section FiniteHorizonLF

/-- Discrete grid spatial point `x_I` with coordinate `i ↦ (I i : ℝ) * dx`. -/
@[expose] def gridCoord {d : ℕ} (dx : ℝ) (I : Fin d → ℤ) (i : Fin d) : ℝ := (I i : ℝ) * dx

@[simp, grind =]
theorem gridCoord_apply {d : ℕ} (dx : ℝ) (I : Fin d → ℤ) (i : Fin d) :
    gridCoord dx I i = (I i : ℝ) * dx := rfl

theorem gridCoord_def {d : ℕ} (dx : ℝ) (I : Fin d → ℤ) :
    gridCoord dx I = fun i ↦ (I i : ℝ) * dx := rfl

/-- Discrete spatial forward difference operator `D^+_{x_i} φ(x_I)`. -/
@[expose] noncomputable def discreteGradPos {d : ℕ} (dx : ℝ) (φ : (Fin d → ℤ) → ℝ)
    (I : Fin d → ℤ) (i : Fin d) : ℝ :=
  (φ (Function.update I i (I i + 1)) - φ I) / dx

@[simp, grind =]
theorem discreteGradPos_apply {d : ℕ} (dx : ℝ) (φ : (Fin d → ℤ) → ℝ) (I : Fin d → ℤ)
    (i : Fin d) :
    discreteGradPos dx φ I i = (φ (Function.update I i (I i + 1)) - φ I) / dx := rfl

theorem discreteGradPos_def {d : ℕ} (dx : ℝ) (φ : (Fin d → ℤ) → ℝ) (I : Fin d → ℤ) :
    discreteGradPos dx φ I = fun i ↦ (φ (Function.update I i (I i + 1)) - φ I) / dx := rfl

/-- Discrete spatial backward difference operator `D^-_{x_i} φ(x_I)`. -/
@[expose] noncomputable def discreteGradNeg {d : ℕ} (dx : ℝ) (φ : (Fin d → ℤ) → ℝ)
    (I : Fin d → ℤ) (i : Fin d) : ℝ :=
  (φ I - φ (Function.update I i (I i - 1))) / dx

@[simp, grind =]
theorem discreteGradNeg_apply {d : ℕ} (dx : ℝ) (φ : (Fin d → ℤ) → ℝ) (I : Fin d → ℤ)
    (i : Fin d) :
    discreteGradNeg dx φ I i = (φ I - φ (Function.update I i (I i - 1))) / dx := rfl

theorem discreteGradNeg_def {d : ℕ} (dx : ℝ) (φ : (Fin d → ℤ) → ℝ) (I : Fin d → ℤ) :
    discreteGradNeg dx φ I = fun i ↦ (φ I - φ (Function.update I i (I i - 1))) / dx := rfl

/-- Lax–Friedrichs numerical Hamiltonian `ℋ^{LF}(x, p^+, p^-)`. -/
@[expose] noncomputable def laxFriedrichsHam {d : ℕ} (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (C : (Fin d → ℝ) → Fin d → ℝ) (x pPos pNeg : Fin d → ℝ) : ℝ :=
  H x (fun i ↦ (pPos i + pNeg i) / 2) - ∑ i : Fin d, (C x i / 2) * (pPos i - pNeg i)

@[simp, grind =]
theorem laxFriedrichsHam_apply {d : ℕ} (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (C : (Fin d → ℝ) → Fin d → ℝ) (x pPos pNeg : Fin d → ℝ) :
    laxFriedrichsHam H C x pPos pNeg =
      H x (fun i ↦ (pPos i + pNeg i) / 2) - ∑ i : Fin d, (C x i / 2) * (pPos i - pNeg i) := rfl

theorem laxFriedrichsHam_def {d : ℕ} (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (C : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) :
    laxFriedrichsHam H C x = fun pPos pNeg ↦
      H x (fun i ↦ (pPos i + pNeg i) / 2) - ∑ i : Fin d, (C x i / 2) * (pPos i - pNeg i) := rfl

/-- Consistency of the Lax–Friedrichs numerical Hamiltonian on identical forward and backward
discrete gradients: `ℋ^{LF}(x, p, p) = H(x, p)`. -/
theorem laxFriedrichsHam_diag {d : ℕ} (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (C : (Fin d → ℝ) → Fin d → ℝ) (x p : Fin d → ℝ) :
    laxFriedrichsHam H C x p p = H x p := by
  simp [laxFriedrichsHam_apply]

/-- Antitonicity of `laxFriedrichsHam` in the forward gradient argument `pPos` under the
coordinatewise Lipschitz bound `|H x p - H x q| ≤ ∑ i, C x i * |p i - q i|`. -/
theorem laxFriedrichsHam_antitone_pos {d : ℕ} {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {C : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (hLip : ∀ p q, |H x p - H x q| ≤ ∑ i : Fin d, C x i * |p i - q i|)
    {pPos₁ pPos₂ pNeg : Fin d → ℝ} (hle : pPos₁ ≤ pPos₂) :
    laxFriedrichsHam H C x pPos₂ pNeg ≤ laxFriedrichsHam H C x pPos₁ pNeg := by
  have hbound := hLip (fun i ↦ (pPos₂ i + pNeg i) / 2) (fun i ↦ (pPos₁ i + pNeg i) / 2)
  have hH : H x (fun i ↦ (pPos₂ i + pNeg i) / 2) - H x (fun i ↦ (pPos₁ i + pNeg i) / 2) ≤
      ∑ i : Fin d, (C x i / 2) * (pPos₂ i - pPos₁ i) := by
    refine (le_abs_self _).trans (hbound.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
    have hpi : 0 ≤ pPos₂ i - pPos₁ i := sub_nonneg.mpr (hle i)
    rw [show (pPos₂ i + pNeg i) / 2 - (pPos₁ i + pNeg i) / 2 = (pPos₂ i - pPos₁ i) / 2 by ring,
      abs_div, abs_of_nonneg hpi, show |(2 : ℝ)| = 2 by norm_num]
    ring
  have hsum : ∑ i : Fin d, (C x i / 2) * (pPos₂ i - pPos₁ i) =
      ∑ i : Fin d, (C x i / 2) * (pPos₂ i - pNeg i) -
        ∑ i : Fin d, (C x i / 2) * (pPos₁ i - pNeg i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [laxFriedrichsHam_apply]
  linarith

/-- Monotonicity of `laxFriedrichsHam` in the backward gradient argument `pNeg` under the
coordinatewise Lipschitz bound `|H x p - H x q| ≤ ∑ i, C x i * |p i - q i|`. -/
theorem laxFriedrichsHam_monotone_neg {d : ℕ} {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {C : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (hLip : ∀ p q, |H x p - H x q| ≤ ∑ i : Fin d, C x i * |p i - q i|)
    {pPos pNeg₁ pNeg₂ : Fin d → ℝ} (hle : pNeg₁ ≤ pNeg₂) :
    laxFriedrichsHam H C x pPos pNeg₁ ≤ laxFriedrichsHam H C x pPos pNeg₂ := by
  have hbound := hLip (fun i ↦ (pPos i + pNeg₁ i) / 2) (fun i ↦ (pPos i + pNeg₂ i) / 2)
  have hH : H x (fun i ↦ (pPos i + pNeg₁ i) / 2) - H x (fun i ↦ (pPos i + pNeg₂ i) / 2) ≤
      ∑ i : Fin d, (C x i / 2) * (pNeg₂ i - pNeg₁ i) := by
    refine (le_abs_self _).trans (hbound.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
    have hpi : 0 ≤ pNeg₂ i - pNeg₁ i := sub_nonneg.mpr (hle i)
    rw [show (pPos i + pNeg₁ i) / 2 - (pPos i + pNeg₂ i) / 2 = -((pNeg₂ i - pNeg₁ i) / 2) by ring,
      abs_neg, abs_div, abs_of_nonneg hpi, show |(2 : ℝ)| = 2 by norm_num]
    ring
  have hsum : ∑ i : Fin d, (C x i / 2) * (pNeg₂ i - pNeg₁ i) =
      ∑ i : Fin d, (C x i / 2) * (pPos i - pNeg₁ i) -
        ∑ i : Fin d, (C x i / 2) * (pPos i - pNeg₂ i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [laxFriedrichsHam_apply]
  linarith

/-- Explicit backward Lax–Friedrichs time step (`line 1185`) for the finite-horizon HJB obstacle
problem. -/
@[expose] noncomputable def finiteHorizonLFStep {d : ℕ} (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (C : (Fin d → ℝ) → Fin d → ℝ) (dx dt : ℝ) (g vNext : (Fin d → ℤ) → ℝ)
    (I : Fin d → ℤ) : ℝ :=
  min (vNext I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
    (discreteGradPos dx vNext I) (discreteGradNeg dx vNext I)) (g I)

@[simp, grind =]
theorem finiteHorizonLFStep_apply {d : ℕ} (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (C : (Fin d → ℝ) → Fin d → ℝ) (dx dt : ℝ) (g vNext : (Fin d → ℤ) → ℝ)
    (I : Fin d → ℤ) :
    finiteHorizonLFStep H C dx dt g vNext I =
      min (vNext I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
        (discreteGradPos dx vNext I) (discreteGradNeg dx vNext I)) (g I) := rfl

theorem finiteHorizonLFStep_def {d : ℕ} (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (C : (Fin d → ℝ) → Fin d → ℝ) (dx dt : ℝ) (g : (Fin d → ℤ) → ℝ) :
    finiteHorizonLFStep H C dx dt g = fun vNext I ↦
      min (vNext I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
        (discreteGradPos dx vNext I) (discreteGradNeg dx vNext I)) (g I) := rfl

private lemma lfCenter_monotone_aux {d : ℕ} {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {C : (Fin d → ℝ) → Fin d → ℝ} {dx dt lam : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hLip : ∀ x p q, |H x p - H x q| ≤ ∑ i : Fin d, C x i * |p i - q i|)
    (I : Fin d → ℤ) (hcfl : lam * dt + (dt / dx) * ∑ i : Fin d, C (fun i ↦ (I i : ℝ) * dx) i ≤ 1)
    {v w : (Fin d → ℤ) → ℝ} (hle : v ≤ w) :
    (1 - lam * dt) * v I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
        (discreteGradPos dx v I) (discreteGradNeg dx v I) ≤
      (1 - lam * dt) * w I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
        (discreteGradPos dx w I) (discreteGradNeg dx w I) := by
  let xI : Fin d → ℝ := fun i ↦ (I i : ℝ) * dx
  let pPosW : Fin d → ℝ := fun i ↦ (w (Function.update I i (I i + 1)) - v I) / dx
  let pNegW : Fin d → ℝ := fun i ↦ (v I - w (Function.update I i (I i - 1))) / dx
  have hv_le_w : v I ≤ w I := hle I
  have hpPos_le : discreteGradPos dx v I ≤ pPosW := fun i ↦ by
    simp only [discreteGradPos_apply, pPosW]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hle _) _) hdx.le
  have hpNeg_ge : pNegW ≤ discreteGradNeg dx v I := fun i ↦ by
    simp only [discreteGradNeg_apply, pNegW]
    exact div_le_div_of_nonneg_right (sub_le_sub_left (hle _) _) hdx.le
  have hH_step1 : laxFriedrichsHam H C xI pPosW pNegW ≤
      laxFriedrichsHam H C xI (discreteGradPos dx v I) (discreteGradNeg dx v I) :=
    (laxFriedrichsHam_antitone_pos (hLip xI) hpPos_le).trans
      (laxFriedrichsHam_monotone_neg (hLip xI) hpNeg_ge)
  have hshift :
      laxFriedrichsHam H C xI (discreteGradPos dx w I) (discreteGradNeg dx w I) -
        laxFriedrichsHam H C xI pPosW pNegW =
        (∑ i : Fin d, C xI i) * ((w I - v I) / dx) := by
    have hmid : (fun i ↦ (discreteGradPos dx w I i + discreteGradNeg dx w I i) / 2) =
        fun i ↦ (pPosW i + pNegW i) / 2 := by
      ext i
      simp only [discreteGradPos_apply, discreteGradNeg_apply, pPosW, pNegW]
      ring
    simp only [laxFriedrichsHam_apply, hmid]
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [discreteGradPos_apply, discreteGradNeg_apply, pPosW, pNegW]
    have hdx_ne : dx ≠ 0 := hdx.ne'
    field_simp [hdx_ne]
    ring
  have hdiff :
      ((1 - lam * dt) * w I - dt * laxFriedrichsHam H C xI
          (discreteGradPos dx w I) (discreteGradNeg dx w I)) -
        ((1 - lam * dt) * v I - dt * laxFriedrichsHam H C xI pPosW pNegW) =
      (1 - lam * dt - (dt / dx) * ∑ i : Fin d, C xI i) * (w I - v I) := by
    calc
      ((1 - lam * dt) * w I - dt * laxFriedrichsHam H C xI
          (discreteGradPos dx w I) (discreteGradNeg dx w I)) -
        ((1 - lam * dt) * v I - dt * laxFriedrichsHam H C xI pPosW pNegW)
        = (1 - lam * dt) * (w I - v I) -
            dt * (laxFriedrichsHam H C xI (discreteGradPos dx w I) (discreteGradNeg dx w I) -
              laxFriedrichsHam H C xI pPosW pNegW) := by ring
      _ = (1 - lam * dt) * (w I - v I) -
            dt * ((∑ i : Fin d, C xI i) * ((w I - v I) / dx)) := by rw [hshift]
      _ = (1 - lam * dt - (dt / dx) * ∑ i : Fin d, C xI i) * (w I - v I) := by ring
  have hcfl_nn : 0 ≤ (1 - lam * dt - (dt / dx) * ∑ i : Fin d, C xI i) * (w I - v I) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr hv_le_w)
  nlinarith [mul_le_mul_of_nonneg_left hH_step1 hdt]

/-- **CFL Monotonicity (`line 1189`)**: if `0 < dx`, `0 ≤ dt`, `H` is coordinatewise
Lipschitz with bounds `C`, and the CFL condition `(dt / dx) * ∑ i, C x_I i ≤ 1` holds at every
grid point `I`, then `finiteHorizonLFStep H C dx dt g` is monotone on grid functions. -/
theorem finiteHorizonLFStep_monotone {d : ℕ} {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {C : (Fin d → ℝ) → Fin d → ℝ} {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hLip : ∀ x p q, |H x p - H x q| ≤ ∑ i : Fin d, C x i * |p i - q i|)
    (hcfl : ∀ I : Fin d → ℤ, (dt / dx) * ∑ i : Fin d, C (fun i ↦ (I i : ℝ) * dx) i ≤ 1)
    (g : (Fin d → ℤ) → ℝ) :
    Monotone (finiteHorizonLFStep H C dx dt g) := by
  intro v w hle I
  simp only [finiteHorizonLFStep_apply]
  refine min_le_min ?_ le_rfl
  have hcfl' : (0 : ℝ) * dt + (dt / dx) * ∑ i : Fin d, C (fun i ↦ (I i : ℝ) * dx) i ≤ 1 := by
    simpa only [zero_mul, zero_add] using hcfl I
  simpa only [zero_mul, sub_zero, one_mul] using
    lfCenter_monotone_aux hdx hdt hLip I hcfl' hle

private lemma finiteHorizonLFStep_add_const_le {d : ℕ} {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {C : (Fin d → ℝ) → Fin d → ℝ} (dx dt : ℝ) (g v : (Fin d → ℤ) → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (I : Fin d → ℤ) :
    finiteHorizonLFStep H C dx dt g (fun J ↦ v J + M) I ≤
      finiteHorizonLFStep H C dx dt g v I + M := by
  have hgp : discreteGradPos dx (fun J ↦ v J + M) I = discreteGradPos dx v I := by
    ext i; simp only [discreteGradPos_apply]; ring
  have hgn : discreteGradNeg dx (fun J ↦ v J + M) I = discreteGradNeg dx v I := by
    ext i; simp only [discreteGradNeg_apply]; ring
  simp only [finiteHorizonLFStep_apply, hgp, hgn]
  have heq : v I + M - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
      (discreteGradPos dx v I) (discreteGradNeg dx v I) =
      (v I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
        (discreteGradPos dx v I) (discreteGradNeg dx v I)) + M := by ring
  rw [heq]
  calc min ((v I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
        (discreteGradPos dx v I) (discreteGradNeg dx v I)) + M) (g I)
    _ ≤ min ((v I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
          (discreteGradPos dx v I) (discreteGradNeg dx v I)) + M) (g I + M) :=
        min_le_min le_rfl (le_add_of_nonneg_right hM)
    _ = min (v I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
          (discreteGradPos dx v I) (discreteGradNeg dx v I)) (g I) + M :=
        min_add_add_right _ _ _

/-- **CFL `L^∞` Non-Expansiveness**: under the CFL condition `(dt / dx) * ∑ i, C x_I i ≤ 1`,
the explicit backward Lax–Friedrichs step is non-expansive in the uniform norm `|v - w| ≤ M`. -/
theorem abs_finiteHorizonLFStep_sub_le {d : ℕ} {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ}
    {C : (Fin d → ℝ) → Fin d → ℝ} {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hLip : ∀ x p q, |H x p - H x q| ≤ ∑ i : Fin d, C x i * |p i - q i|)
    (hcfl : ∀ I : Fin d → ℤ, (dt / dx) * ∑ i : Fin d, C (fun i ↦ (I i : ℝ) * dx) i ≤ 1)
    (g v w : (Fin d → ℤ) → ℝ) {M : ℝ} (hM : ∀ I, |v I - w I| ≤ M) (I : Fin d → ℤ) :
    |finiteHorizonLFStep H C dx dt g v I - finiteHorizonLFStep H C dx dt g w I| ≤ M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hmono := finiteHorizonLFStep_monotone hdx hdt hLip hcfl g
  have hvw : v ≤ fun J ↦ w J + M := fun J ↦ by linarith [(abs_le.mp (hM J)).2]
  have hwv : w ≤ fun J ↦ v J + M := fun J ↦ by linarith [(abs_le.mp (hM J)).1]
  have h1 : finiteHorizonLFStep H C dx dt g v I ≤
      finiteHorizonLFStep H C dx dt g w I + M :=
    (hmono hvw I).trans (finiteHorizonLFStep_add_const_le dx dt g w M hM_nn I)
  have h2 : finiteHorizonLFStep H C dx dt g w I ≤
      finiteHorizonLFStep H C dx dt g v I + M :=
    (hmono hwv I).trans (finiteHorizonLFStep_add_const_le dx dt g v M hM_nn I)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Statement-discrepancy witness (Appendix 7.1, `line 1181`)**: the display for
`D^+ v^{n+1}(x_I)` writes `v^n` on the right-hand side instead of `v^{n+1}`, whereas equations
`(\ref{LF})` (`line 1176`) and `line 1185` require evaluating `D^+` and `D^-` at `v^{n+1}` on an
explicit step. -/
theorem paperLFScheme_index_typo_ne :
    let vNext : (Fin 1 → ℤ) → ℝ := fun I ↦ (I 0 : ℝ)
    let vCurr : (Fin 1 → ℤ) → ℝ := fun _ ↦ 0
    discreteGradPos (1 : ℝ) vNext 0 ≠ discreteGradPos (1 : ℝ) vCurr 0 := by
  intro vNext vCurr heq
  have h0 := congrFun heq 0
  simp only [vNext, vCurr, discreteGradPos_apply, Function.update_self] at h0
  norm_num at h0

end FiniteHorizonLF

/-! ### 2. Infinite-Horizon Stationary Lax–Friedrichs Iteration (Appendix 7.2) -/

section InfiniteHorizonLF

/-- Stationary infinite-horizon Lax–Friedrichs iteration step (`lines 1196–1216`) for
`min { u_t + λ u + H(x, ∇u), u - Γ } = 0`:
`u^{n+1}_I = min ((1 - λ Δt) u^n_I - Δt ℋ^{LF}(x_I, D^+ u^n_I, D^- u^n_I), Γ_I)`. -/
@[expose] noncomputable def infiniteHorizonLFStep {d : ℕ} (lam : ℝ)
    (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (C : (Fin d → ℝ) → Fin d → ℝ)
    (dx dt : ℝ) (Γ u : (Fin d → ℤ) → ℝ) (I : Fin d → ℤ) : ℝ :=
  min ((1 - lam * dt) * u I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
    (discreteGradPos dx u I) (discreteGradNeg dx u I)) (Γ I)

@[simp, grind =]
theorem infiniteHorizonLFStep_apply {d : ℕ} (lam : ℝ) (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (C : (Fin d → ℝ) → Fin d → ℝ) (dx dt : ℝ) (Γ u : (Fin d → ℤ) → ℝ) (I : Fin d → ℤ) :
    infiniteHorizonLFStep lam H C dx dt Γ u I =
      min ((1 - lam * dt) * u I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
        (discreteGradPos dx u I) (discreteGradNeg dx u I)) (Γ I) := rfl

theorem infiniteHorizonLFStep_def {d : ℕ} (lam : ℝ) (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (C : (Fin d → ℝ) → Fin d → ℝ) (dx dt : ℝ) (Γ : (Fin d → ℤ) → ℝ) :
    infiniteHorizonLFStep lam H C dx dt Γ = fun u I ↦
      min ((1 - lam * dt) * u I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
        (discreteGradPos dx u I) (discreteGradNeg dx u I)) (Γ I) := rfl

/-- At `lam = 0`, `infiniteHorizonLFStep` reduces to `finiteHorizonLFStep`. -/
theorem infiniteHorizonLFStep_zero_eq_finiteHorizonLFStep {d : ℕ}
    (H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (C : (Fin d → ℝ) → Fin d → ℝ)
    (dx dt : ℝ) (Γ u : (Fin d → ℤ) → ℝ) :
    infiniteHorizonLFStep 0 H C dx dt Γ u = finiteHorizonLFStep H C dx dt Γ u := by
  ext I
  simp [infiniteHorizonLFStep_apply, finiteHorizonLFStep_apply]

/-- Monotonicity of `infiniteHorizonLFStep` under the discounted CFL condition
`lam * dt + (dt / dx) * ∑ i, C x_I i ≤ 1`. -/
theorem infiniteHorizonLFStep_monotone {d : ℕ} {lam : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {C : (Fin d → ℝ) → Fin d → ℝ}
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (hLip : ∀ x p q, |H x p - H x q| ≤ ∑ i : Fin d, C x i * |p i - q i|)
    (hcfl : ∀ I : Fin d → ℤ,
      lam * dt + (dt / dx) * ∑ i : Fin d, C (fun i ↦ (I i : ℝ) * dx) i ≤ 1)
    (Γ : (Fin d → ℤ) → ℝ) :
    Monotone (infiniteHorizonLFStep lam H C dx dt Γ) := fun _ _ hle I ↦ by
  simp only [infiniteHorizonLFStep_apply]
  exact min_le_min (lfCenter_monotone_aux hdx hdt hLip I (hcfl I) hle) le_rfl

private lemma infiniteHorizonLFStep_add_const_le {d : ℕ} (lam : ℝ)
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {C : (Fin d → ℝ) → Fin d → ℝ}
    (dx dt : ℝ) (h1dt : 0 ≤ 1 - lam * dt) (Γ u : (Fin d → ℤ) → ℝ)
    (M : ℝ) (hM : 0 ≤ M) (I : Fin d → ℤ) :
    infiniteHorizonLFStep lam H C dx dt Γ (fun J ↦ u J + M) I ≤
      infiniteHorizonLFStep lam H C dx dt Γ u I + (1 - lam * dt) * M := by
  have hgp : discreteGradPos dx (fun J ↦ u J + M) I = discreteGradPos dx u I := by
    ext i; simp only [discreteGradPos_apply]; ring
  have hgn : discreteGradNeg dx (fun J ↦ u J + M) I = discreteGradNeg dx u I := by
    ext i; simp only [discreteGradNeg_apply]; ring
  simp only [infiniteHorizonLFStep_apply, hgp, hgn]
  have heq : (1 - lam * dt) * (u I + M) - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
      (discreteGradPos dx u I) (discreteGradNeg dx u I) =
      ((1 - lam * dt) * u I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
        (discreteGradPos dx u I) (discreteGradNeg dx u I)) + (1 - lam * dt) * M := by ring
  rw [heq]
  have hm : 0 ≤ (1 - lam * dt) * M := mul_nonneg h1dt hM
  calc min (((1 - lam * dt) * u I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
          (discreteGradPos dx u I) (discreteGradNeg dx u I)) + (1 - lam * dt) * M) (Γ I)
    _ ≤ min (((1 - lam * dt) * u I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
          (discreteGradPos dx u I) (discreteGradNeg dx u I)) + (1 - lam * dt) * M)
          (Γ I + (1 - lam * dt) * M) := min_le_min le_rfl (le_add_of_nonneg_right hm)
    _ = min ((1 - lam * dt) * u I - dt * laxFriedrichsHam H C (fun i ↦ (I i : ℝ) * dx)
          (discreteGradPos dx u I) (discreteGradNeg dx u I)) (Γ I) + (1 - lam * dt) * M :=
        min_add_add_right _ _ _

/-- **Strict `L^∞` Contraction of the Stationary Lax–Friedrichs Operator**: under `0 < lam`,
`0 < dx`, `0 < dt`, `0 ≤ C`, coordinatewise Lipschitz `H`, and the discounted CFL condition
`lam * dt + (dt / dx) * ∑ i, C x_I i ≤ 1`, the contraction factor `1 - lam * dt` lies in `[0, 1)`
and `|T u I - T w I| ≤ (1 - lam * dt) * M` whenever `∀ J, |u J - w J| ≤ M`. -/
theorem abs_infiniteHorizonLFStep_sub_le {d : ℕ} {lam : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {C : (Fin d → ℝ) → Fin d → ℝ}
    {dx dt : ℝ} (hlam : 0 < lam) (hdx : 0 < dx) (hdt : 0 < dt)
    (hC : ∀ (I : Fin d → ℤ) (i : Fin d), 0 ≤ C (fun j ↦ (I j : ℝ) * dx) i)
    (hLip : ∀ x p q, |H x p - H x q| ≤ ∑ i : Fin d, C x i * |p i - q i|)
    (hcfl : ∀ I : Fin d → ℤ,
      lam * dt + (dt / dx) * ∑ i : Fin d, C (fun j ↦ (I j : ℝ) * dx) i ≤ 1)
    (Γ u w : (Fin d → ℤ) → ℝ) {M : ℝ} (hM : ∀ I, |u I - w I| ≤ M) (I : Fin d → ℤ) :
    |infiniteHorizonLFStep lam H C dx dt Γ u I - infiniteHorizonLFStep lam H C dx dt Γ w I| ≤
        (1 - lam * dt) * M ∧
      0 ≤ 1 - lam * dt ∧ 1 - lam * dt < 1 := by
  have hsum_nn : 0 ≤ (dt / dx) * ∑ i : Fin d, C (fun j ↦ (I j : ℝ) * dx) i :=
    mul_nonneg (div_nonneg hdt.le hdx.le) (Finset.sum_nonneg fun i _ ↦ hC I i)
  have hfac_nn : 0 ≤ 1 - lam * dt := by linarith [hcfl I]
  have hfac_lt : 1 - lam * dt < 1 := by nlinarith [mul_pos hlam hdt]
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hmono := infiniteHorizonLFStep_monotone hdx hdt.le hLip hcfl Γ
  have huw : u ≤ fun J ↦ w J + M := fun J ↦ by linarith [(abs_le.mp (hM J)).2]
  have hwu : w ≤ fun J ↦ u J + M := fun J ↦ by linarith [(abs_le.mp (hM J)).1]
  have h1 : infiniteHorizonLFStep lam H C dx dt Γ u I ≤
      infiniteHorizonLFStep lam H C dx dt Γ w I + (1 - lam * dt) * M :=
    (hmono huw I).trans (infiniteHorizonLFStep_add_const_le lam dx dt hfac_nn Γ w M hM_nn I)
  have h2 : infiniteHorizonLFStep lam H C dx dt Γ w I ≤
      infiniteHorizonLFStep lam H C dx dt Γ u I + (1 - lam * dt) * M :=
    (hmono hwu I).trans (infiniteHorizonLFStep_add_const_le lam dx dt hfac_nn Γ u M hM_nn I)
  exact ⟨abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩, hfac_nn, hfac_lt⟩

/-- Geometric convergence of the stationary Lax–Friedrichs iterates `(T^[n] u₀)` toward any
stationary fixed point `uStar` (`T uStar = uStar`). -/
theorem abs_iterate_infiniteHorizonLFStep_sub_le {d : ℕ} {lam : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {C : (Fin d → ℝ) → Fin d → ℝ}
    {dx dt : ℝ} (hlam : 0 < lam) (hdx : 0 < dx) (hdt : 0 < dt)
    (hC : ∀ (I : Fin d → ℤ) (i : Fin d), 0 ≤ C (fun j ↦ (I j : ℝ) * dx) i)
    (hLip : ∀ x p q, |H x p - H x q| ≤ ∑ i : Fin d, C x i * |p i - q i|)
    (hcfl : ∀ I : Fin d → ℤ,
      lam * dt + (dt / dx) * ∑ i : Fin d, C (fun j ↦ (I j : ℝ) * dx) i ≤ 1)
    (Γ u₀ uStar : (Fin d → ℤ) → ℝ)
    (hfix : infiniteHorizonLFStep lam H C dx dt Γ uStar = uStar)
    {M : ℝ} (hM : ∀ I, |u₀ I - uStar I| ≤ M) (n : ℕ) (I : Fin d → ℤ) :
    |((infiniteHorizonLFStep lam H C dx dt Γ)^[n] u₀) I - uStar I| ≤
      (1 - lam * dt) ^ n * M := by
  have hstep : ∀ (n : ℕ) (I : Fin d → ℤ),
      |((infiniteHorizonLFStep lam H C dx dt Γ)^[n] u₀) I - uStar I| ≤ (1 - lam * dt) ^ n * M := by
    intro k
    induction k with
    | zero =>
      intro J
      simpa only [Function.iterate_zero_apply, pow_zero, one_mul] using hM J
    | succ k ih =>
      intro J
      rw [Function.iterate_succ_apply']
      conv_lhs => rw [← hfix]
      have hres := abs_infiniteHorizonLFStep_sub_le hlam hdx hdt hC hLip hcfl Γ
        ((infiniteHorizonLFStep lam H C dx dt Γ)^[k] u₀) uStar ih J
      refine hres.1.trans_eq ?_
      rw [pow_succ']
      ring
  exact hstep n I

private lemma abs_infiniteHorizonLFStep_le_of_bdd {d : ℕ} {lam : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {C : (Fin d → ℝ) → Fin d → ℝ}
    {dx dt : ℝ} (hlam : 0 < lam) (hdx : 0 < dx) (hdt : 0 < dt)
    (hC : ∀ (I : Fin d → ℤ) (i : Fin d), 0 ≤ C (fun j ↦ (I j : ℝ) * dx) i)
    (hLip : ∀ x p q, |H x p - H x q| ≤ ∑ i : Fin d, C x i * |p i - q i|)
    (hcfl : ∀ I : Fin d → ℤ,
      lam * dt + (dt / dx) * ∑ i : Fin d, C (fun j ↦ (I j : ℝ) * dx) i ≤ 1)
    {BH : ℝ} (hH0 : ∀ I : Fin d → ℤ, |H (fun j ↦ (I j : ℝ) * dx) 0| ≤ BH)
    (Γ u : (Fin d → ℤ) →ᵇ ℝ) (I : Fin d → ℤ) :
    |infiniteHorizonLFStep lam H C dx dt Γ u I| ≤
      (1 - lam * dt) * ‖u‖ + max (dt * BH) ‖Γ‖ := by
  have hzero_gradPos : discreteGradPos dx (0 : (Fin d → ℤ) → ℝ) I = 0 := by
    ext i; simp only [discreteGradPos_apply, Pi.zero_apply, sub_zero, zero_div]
  have hzero_gradNeg : discreteGradNeg dx (0 : (Fin d → ℤ) → ℝ) I = 0 := by
    ext i; simp only [discreteGradNeg_apply, Pi.zero_apply, sub_zero, zero_div]
  have hT0 : |infiniteHorizonLFStep lam H C dx dt Γ (0 : (Fin d → ℤ) → ℝ) I| ≤
      max (dt * BH) ‖Γ‖ := by
    simp only [infiniteHorizonLFStep_apply, Pi.zero_apply, mul_zero, zero_sub,
      hzero_gradPos, hzero_gradNeg, laxFriedrichsHam_diag]
    have h1 : |-dt * H (fun j ↦ (I j : ℝ) * dx) 0| ≤ dt * BH := by
      rw [abs_mul, abs_neg, abs_of_nonneg hdt.le]
      exact mul_le_mul_of_nonneg_left (hH0 I) hdt.le
    have h2 : |Γ I| ≤ ‖Γ‖ := by
      simpa only [Real.norm_eq_abs] using Γ.norm_coe_le_norm I
    rcases min_choice (-(dt * H (fun j ↦ (I j : ℝ) * dx) 0)) (Γ I) with h | h <;>
      rw [h]
    · rw [← neg_mul]
      exact h1.trans (le_max_left _ _)
    · exact h2.trans (le_max_right _ _)
  have hu : ∀ J : Fin d → ℤ, |u J - (0 : (Fin d → ℤ) → ℝ) J| ≤ ‖u‖ := fun J ↦ by
    simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using u.norm_coe_le_norm J
  have hdiff := (abs_infiniteHorizonLFStep_sub_le hlam hdx hdt hC hLip hcfl Γ u 0 hu I).1
  calc |infiniteHorizonLFStep lam H C dx dt Γ u I|
    _ = |(infiniteHorizonLFStep lam H C dx dt Γ u I -
          infiniteHorizonLFStep lam H C dx dt Γ 0 I) +
          infiniteHorizonLFStep lam H C dx dt Γ 0 I| := by ring_nf
    _ ≤ |infiniteHorizonLFStep lam H C dx dt Γ u I -
          infiniteHorizonLFStep lam H C dx dt Γ 0 I| +
        |infiniteHorizonLFStep lam H C dx dt Γ 0 I| := abs_add_le _ _
    _ ≤ (1 - lam * dt) * ‖u‖ + max (dt * BH) ‖Γ‖ := add_le_add hdiff hT0

/-- Banach contraction formulation on the bounded discrete grid space `(Fin d → ℤ) →ᵇ ℝ`:
when `Γ` is bounded and `x ↦ H x 0` is bounded on the grid, the stationary Lax–Friedrichs
operator restricts to a `ContractingWith` map with factor `1 - lam * dt < 1`, yielding a unique
fixed point via `ContractingWith.fixedPoint`. -/
theorem contractingWith_infiniteHorizonLFStep {d : ℕ} {lam : ℝ}
    {H : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} {C : (Fin d → ℝ) → Fin d → ℝ}
    {dx dt : ℝ} (hlam : 0 < lam) (hdx : 0 < dx) (hdt : 0 < dt)
    (hC : ∀ (I : Fin d → ℤ) (i : Fin d), 0 ≤ C (fun j ↦ (I j : ℝ) * dx) i)
    (hLip : ∀ x p q, |H x p - H x q| ≤ ∑ i : Fin d, C x i * |p i - q i|)
    (hcfl : ∀ I : Fin d → ℤ,
      lam * dt + (dt / dx) * ∑ i : Fin d, C (fun j ↦ (I j : ℝ) * dx) i ≤ 1)
    {BH : ℝ} (hH0 : ∀ I : Fin d → ℤ, |H (fun j ↦ (I j : ℝ) * dx) 0| ≤ BH)
    (Γ : (Fin d → ℤ) →ᵇ ℝ) :
    ∃ (K : ℝ≥0) (T : ((Fin d → ℤ) →ᵇ ℝ) → ((Fin d → ℤ) →ᵇ ℝ)),
      (K : ℝ) = 1 - lam * dt ∧
      (∀ u I, T u I = infiniteHorizonLFStep lam H C dx dt Γ u I) ∧
      ContractingWith K T ∧
      ∃ uStar : (Fin d → ℤ) →ᵇ ℝ,
        Function.IsFixedPt T uStar ∧
        ∀ u₀ : (Fin d → ℤ) →ᵇ ℝ,
          Tendsto (fun n ↦ T^[n] u₀) atTop (𝓝 uStar) := by
  have hsum_nn : 0 ≤ (dt / dx) * ∑ i : Fin d, C (fun j ↦ ((0 : Fin d → ℤ) j : ℝ) * dx) i :=
    mul_nonneg (div_nonneg hdt.le hdx.le) (Finset.sum_nonneg fun i _ ↦ hC 0 i)
  have hfac_nn : 0 ≤ 1 - lam * dt := by linarith [hcfl 0]
  have hfac_lt : 1 - lam * dt < 1 := by nlinarith [mul_pos hlam hdt]
  let K : ℝ≥0 := ⟨1 - lam * dt, hfac_nn⟩
  let T : ((Fin d → ℤ) →ᵇ ℝ) → ((Fin d → ℤ) →ᵇ ℝ) := fun u ↦
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
      (infiniteHorizonLFStep lam H C dx dt Γ u) ((1 - lam * dt) * ‖u‖ + max (dt * BH) ‖Γ‖)
      (fun I ↦ by simpa only [Real.norm_eq_abs] using
        abs_infiniteHorizonLFStep_le_of_bdd hlam hdx hdt hC hLip hcfl hH0 Γ u I)
  have hcontr : ContractingWith K T := by
    refine ⟨?_, ?_⟩
    · exact NNReal.coe_lt_coe.mp (by change 1 - lam * dt < 1; exact hfac_lt)
    · refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      change dist (T u) (T v) ≤ (1 - lam * dt) * dist u v
      rw [BoundedContinuousFunction.dist_le (mul_nonneg hfac_nn dist_nonneg)]
      intro I
      have hdist : ∀ J : Fin d → ℤ, |u J - v J| ≤ dist u v := fun J ↦ by
        simpa only [Real.dist_eq] using
          BoundedContinuousFunction.dist_coe_le_dist (f := u) (g := v) J
      have hstep := abs_infiniteHorizonLFStep_sub_le hlam hdx hdt hC hLip hcfl Γ u v hdist I
      simpa only [Real.dist_eq, T,
        BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete] using hstep.1
  exact ⟨K, T, rfl, fun u I ↦ rfl, hcontr, hcontr.fixedPoint T,
    hcontr.fixedPoint_isFixedPt, fun u₀ ↦ hcontr.tendsto_iterate_fixedPoint u₀⟩

/-- Discrete viability kernel approximation (`line 1220`):
`Viab_H^~ = { y ∈ G_h | u_h(y) ≤ 0 }`. -/
def discreteViabilityKernel {d : ℕ} (u_h : (Fin d → ℤ) → ℝ) : Set (Fin d → ℤ) :=
  {I | u_h I ≤ 0}

@[simp, grind =]
theorem mem_discreteViabilityKernel_iff {d : ℕ} {u_h : (Fin d → ℤ) → ℝ} {I : Fin d → ℤ} :
    I ∈ discreteViabilityKernel u_h ↔ u_h I ≤ 0 := Iff.rfl

end InfiniteHorizonLF

/-! ### 3. Section 6.1 Table 3 Grid Refinement and Section 6.3 Sensitivity Analysis -/

section MeshAndSensitivity

/-- Mesh point count along each coordinate axis in Table 3 (`line 1016`): `M(k) = 2^k + 1`. -/
@[expose] def meshPointCount (k : ℕ) : ℕ := 2 ^ k + 1

@[simp, grind =]
theorem meshPointCount_apply (k : ℕ) : meshPointCount k = 2 ^ k + 1 := rfl

/-- Verification of the five Table 3 / Figure 6 grid sizes `65, 129, 257, 513, 1025`
(`k = 6, 7, 8, 9, 10`) and positivity of `Δx = 3 / (M(k) - 1)`. -/
theorem table3GridSizes :
    meshPointCount 6 = 65 ∧ meshPointCount 7 = 129 ∧ meshPointCount 8 = 257 ∧
      meshPointCount 9 = 513 ∧ meshPointCount 10 = 1025 ∧
      ∀ k : ℕ, 0 < ((3 : ℝ) / (meshPointCount k - 1 : ℝ)) := by
  refine ⟨by norm_num [meshPointCount], by norm_num [meshPointCount], by norm_num [meshPointCount],
    by norm_num [meshPointCount], by norm_num [meshPointCount], fun k ↦ ?_⟩
  have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hden : (0 : ℝ) < (meshPointCount k - 1 : ℝ) := by
    simp only [meshPointCount, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    linarith
  exact div_pos (by norm_num) hden

/-- Coordinatewise `ζ₀`-Lipschitz bound `C₀(x)` of `shortTermHamiltonian P q x` on state `x`:
`|β x₁ + γ x₀| + α * ρ * uMax * max |a - b p̲ + c q| |a - b p̄ + c q|`. -/
noncomputable def shortTermLFBound0 (P : ProductionParameters) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |P.β * x 1 + P.γ * x 0| +
    |P.α| * (P.ρ * P.uMax * max |P.a - P.b * P.pMin + P.c * q| |P.a - P.b * P.pMax + P.c * q|)

@[simp, grind =]
theorem shortTermLFBound0_apply (P : ProductionParameters) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    shortTermLFBound0 P q x =
      |P.β * x 1 + P.γ * x 0| +
        |P.α| * (P.ρ * P.uMax *
          max |P.a - P.b * P.pMin + P.c * q| |P.a - P.b * P.pMax + P.c * q|) := by
  simp [shortTermLFBound0]

theorem shortTermLFBound0_def (P : ProductionParameters) (q : ℝ) :
    shortTermLFBound0 P q = fun x ↦
      |P.β * x 1 + P.γ * x 0| +
        |P.α| * (P.ρ * P.uMax *
          max |P.a - P.b * P.pMin + P.c * q| |P.a - P.b * P.pMax + P.c * q|) := by
  ext x; simp [shortTermLFBound0]

/-- Coordinatewise `ζ₁`-Lipschitz bound `C₁(x)` of `shortTermHamiltonian P q x` on state `x`:
`|θ x₁ - x₀| + ρ * uMax * max |a - b p̲ + c q| |a - b p̄ + c q|`. -/
noncomputable def shortTermLFBound1 (P : ProductionParameters) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |P.θ * x 1 - x 0| +
    P.ρ * P.uMax * max |P.a - P.b * P.pMin + P.c * q| |P.a - P.b * P.pMax + P.c * q|

@[simp, grind =]
theorem shortTermLFBound1_apply (P : ProductionParameters) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    shortTermLFBound1 P q x =
      |P.θ * x 1 - x 0| +
        P.ρ * P.uMax * max |P.a - P.b * P.pMin + P.c * q| |P.a - P.b * P.pMax + P.c * q| := by
  simp [shortTermLFBound1]

theorem shortTermLFBound1_def (P : ProductionParameters) (q : ℝ) :
    shortTermLFBound1 P q = fun x ↦
      |P.θ * x 1 - x 0| +
        P.ρ * P.uMax * max |P.a - P.b * P.pMin + P.c * q| |P.a - P.b * P.pMax + P.c * q| := by
  ext x; simp [shortTermLFBound1]

/-- Uniform coordinatewise Lipschitz bound for `shortTermHamiltonian P q` in the momentum variable,
valid on any state `x` and specialized cleanly to `K̂ = [1, 4] × [1, 4]`. -/
theorem shortTermHam_lipschitz_coordinatewise {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) (q : ℝ) (x p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    |shortTermHamiltonian P q x p₁ - shortTermHamiltonian P q x p₂| ≤
      shortTermLFBound0 P q x * |p₁ 0 - p₂ 0| + shortTermLFBound1 P q x * |p₁ 1 - p₂ 1| := by
  rw [shortTermHamiltonian_eq_max hP hp, shortTermHamiltonian_eq_max hP hp]
  let A₁ := (p₁ 1 - P.α * p₁ 0) * (P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * q))
  let B₁ := (p₁ 1 - P.α * p₁ 0) * (P.ρ * P.uMax * (P.a - P.b * P.pMax + P.c * q))
  let A₂ := (p₂ 1 - P.α * p₂ 0) * (P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * q))
  let B₂ := (p₂ 1 - P.α * p₂ 0) * (P.ρ * P.uMax * (P.a - P.b * P.pMax + P.c * q))
  let M := P.ρ * P.uMax * max |P.a - P.b * P.pMin + P.c * q| |P.a - P.b * P.pMax + P.c * q|
  have hru : 0 ≤ P.ρ * P.uMax := mul_nonneg hP.1 hP.2.2.2.2.2.2.2.2.2.2
  have hM_min : |P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * q)| ≤ M := by
    rw [abs_mul, abs_of_nonneg hru]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hru
  have hM_max : |P.ρ * P.uMax * (P.a - P.b * P.pMax + P.c * q)| ≤ M := by
    rw [abs_mul, abs_of_nonneg hru]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hru
  have hA : |A₁ - A₂| ≤ M * |(p₁ 1 - p₂ 1) - P.α * (p₁ 0 - p₂ 0)| := by
    have heq : A₁ - A₂ = ((p₁ 1 - p₂ 1) - P.α * (p₁ 0 - p₂ 0)) *
        (P.ρ * P.uMax * (P.a - P.b * P.pMin + P.c * q)) := by dsimp [A₁, A₂]; ring
    rw [heq, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hM_min (abs_nonneg _)
  have hB : |B₁ - B₂| ≤ M * |(p₁ 1 - p₂ 1) - P.α * (p₁ 0 - p₂ 0)| := by
    have heq : B₁ - B₂ = ((p₁ 1 - p₂ 1) - P.α * (p₁ 0 - p₂ 0)) *
        (P.ρ * P.uMax * (P.a - P.b * P.pMax + P.c * q)) := by dsimp [B₁, B₂]; ring
    rw [heq, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hM_max (abs_nonneg _)
  have hmax : |max 0 (max A₁ B₁) - max 0 (max A₂ B₂)| ≤
      M * (|p₁ 1 - p₂ 1| + |P.α| * |p₁ 0 - p₂ 0|) := by
    have h0 : |max (0 : ℝ) (max A₁ B₁) - max 0 (max A₂ B₂)| ≤ |max A₁ B₁ - max A₂ B₂| := by
      simpa only [max_comm (0 : ℝ)] using abs_max_sub_max_le_abs (max A₁ B₁) (max A₂ B₂) (0 : ℝ)
    have htri : |(p₁ 1 - p₂ 1) - P.α * (p₁ 0 - p₂ 0)| ≤ |p₁ 1 - p₂ 1| + |P.α| * |p₁ 0 - p₂ 0| :=
      (abs_sub _ _).trans_eq (by rw [abs_mul])
    have hM_nn : 0 ≤ M := mul_nonneg hru ((abs_nonneg _).trans (le_max_left _ _))
    calc |max 0 (max A₁ B₁) - max 0 (max A₂ B₂)|
      _ ≤ |max A₁ B₁ - max A₂ B₂| := h0
      _ ≤ max |A₁ - A₂| |B₁ - B₂| := abs_max_sub_max_le_max A₁ B₁ A₂ B₂
      _ ≤ M * |(p₁ 1 - p₂ 1) - P.α * (p₁ 0 - p₂ 0)| := max_le hA hB
      _ ≤ M * (|p₁ 1 - p₂ 1| + |P.α| * |p₁ 0 - p₂ 0|) := mul_le_mul_of_nonneg_left htri hM_nn
  have hlin : |((P.θ * x 1 - x 0) * p₁ 1 + (P.β * x 1 + P.γ * x 0) * p₁ 0) -
      ((P.θ * x 1 - x 0) * p₂ 1 + (P.β * x 1 + P.γ * x 0) * p₂ 0)| ≤
      |P.θ * x 1 - x 0| * |p₁ 1 - p₂ 1| + |P.β * x 1 + P.γ * x 0| * |p₁ 0 - p₂ 0| := by
    rw [show ((P.θ * x 1 - x 0) * p₁ 1 + (P.β * x 1 + P.γ * x 0) * p₁ 0) -
        ((P.θ * x 1 - x 0) * p₂ 1 + (P.β * x 1 + P.γ * x 0) * p₂ 0) =
        (P.θ * x 1 - x 0) * (p₁ 1 - p₂ 1) + (P.β * x 1 + P.γ * x 0) * (p₁ 0 - p₂ 0) by ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
  have htot := abs_add_le
    (((P.θ * x 1 - x 0) * p₁ 1 + (P.β * x 1 + P.γ * x 0) * p₁ 0) -
      ((P.θ * x 1 - x 0) * p₂ 1 + (P.β * x 1 + P.γ * x 0) * p₂ 0))
    (max 0 (max A₁ B₁) - max 0 (max A₂ B₂))
  have hdiff_eq : ((P.θ * x 1 - x 0) * p₁ 1 + (P.β * x 1 + P.γ * x 0) * p₁ 0 + max 0 (max A₁ B₁)) -
      ((P.θ * x 1 - x 0) * p₂ 1 + (P.β * x 1 + P.γ * x 0) * p₂ 0 + max 0 (max A₂ B₂)) =
      (((P.θ * x 1 - x 0) * p₁ 1 + (P.β * x 1 + P.γ * x 0) * p₁ 0) -
        ((P.θ * x 1 - x 0) * p₂ 1 + (P.β * x 1 + P.γ * x 0) * p₂ 0)) +
      (max 0 (max A₁ B₁) - max 0 (max A₂ B₂)) := by ring
  rw [hdiff_eq]
  simp only [shortTermLFBound0_apply, shortTermLFBound1_apply]
  dsimp [A₁, B₁, A₂, B₂, M] at hlin hmax htot ⊢
  linarith

/-- On `K̂ = [1, 4] × [1, 4]` with Table 1 parameters and `q = 40`, the uniform coordinatewise
Lax–Friedrichs dissipation constants satisfy `C₀ ≤ 3.52` and `C₁ ≤ 7.3`, hence
`C₀ + C₁ ≤ 10.82`. -/
theorem shortTermHam_lipschitz_on_constraint {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ shortTermConstraintSet table1ShortTermConstraints)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 2)) :
    |shortTermHamiltonian table1Params 40 x p₁ - shortTermHamiltonian table1Params 40 x p₂| ≤
      (3.52 : ℝ) * |p₁ 0 - p₂ 0| + (7.3 : ℝ) * |p₁ 1 - p₂ 1| := by
  have hcoord := shortTermHam_lipschitz_coordinatewise table1Params_nonneg
    table1Params_pMin_le_pMax 40 x p₁ p₂
  rw [mem_shortTermConstraintSet_iff] at hx
  have hpm : table1ShortTermConstraints.prodMin = 1 := rfl
  have hpM : table1ShortTermConstraints.prodMax = 4 := rfl
  have him : table1ShortTermConstraints.invMin = 1 := rfl
  have hiM : table1ShortTermConstraints.invMax = 4 := rfl
  rw [hpm, hpM, him, hiM, mem_Icc, mem_Icc] at hx
  have hβ : table1Params.β = 0.1 := rfl
  have hγ : table1Params.γ = 0.1 := rfl
  have hθ : table1Params.θ = 0.1 := rfl
  have hα : table1Params.α = 0.8 := rfl
  have hρ : table1Params.ρ = 0.2 := rfl
  have hu : table1Params.uMax = 1 := rfl
  have ha : table1Params.a = 20 := rfl
  have hb : table1Params.b = 0.2 := rfl
  have hc : table1Params.c = 0.3 := rfl
  have hp0 : table1Params.pMin = 75 := rfl
  have hp1 : table1Params.pMax = 150 := rfl
  have hc0 : shortTermLFBound0 table1Params 40 x ≤ 3.52 := by
    rw [shortTermLFBound0_apply, hβ, hγ, hα, hρ, hu, ha, hb, hc, hp0, hp1]
    have hlin : |0.1 * x 1 + 0.1 * x 0| ≤ 0.8 := by
      rw [abs_le]
      exact ⟨by linarith [hx.1.1, hx.2.1], by linarith [hx.1.2, hx.2.2]⟩
    norm_num at hlin ⊢
    linarith
  have hc1 : shortTermLFBound1 table1Params 40 x ≤ 7.3 := by
    rw [shortTermLFBound1_apply, hθ, hρ, hu, ha, hb, hc, hp0, hp1]
    have hlin : |0.1 * x 1 - x 0| ≤ 3.9 := by
      rw [abs_le]
      exact ⟨by linarith [hx.1.2, hx.2.1], by linarith [hx.1.1, hx.2.2]⟩
    norm_num at hlin ⊢
    linarith
  have h0 := mul_le_mul_of_nonneg_right hc0 (abs_nonneg (p₁ 0 - p₂ 0))
  have h1 := mul_le_mul_of_nonneg_right hc1 (abs_nonneg (p₁ 1 - p₂ 1))
  linarith

/-- Table 4 sensitivity analysis parameter intervals (`lines 1106–1121`):
`a ∈ [15, 25]`, `b ∈ [0.15, 0.25]`, `c ∈ [0.2, 0.4]`, `ρ ∈ [0.15, 0.25]`. -/
def table4SensitivityRanges (a b c ρ : ℝ) : Prop :=
  a ∈ Icc 15 25 ∧ b ∈ Icc 0.15 0.25 ∧ c ∈ Icc 0.2 0.4 ∧ ρ ∈ Icc 0.15 0.25

@[simp, grind =]
theorem table4SensitivityRanges_iff (a b c ρ : ℝ) :
    table4SensitivityRanges a b c ρ ↔
      a ∈ Icc 15 25 ∧ b ∈ Icc 0.15 0.25 ∧ c ∈ Icc 0.2 0.4 ∧ ρ ∈ Icc 0.15 0.25 := Iff.rfl

/-- Baseline Table 1 parameters lie strictly at the midpoints of all four Table 4 sensitivity
intervals. -/
theorem table1Params_mem_table4_midpoints :
    table4SensitivityRanges table1Params.a table1Params.b table1Params.c table1Params.ρ ∧
      table1Params.a = (15 + 25) / 2 ∧ table1Params.b = (0.15 + 0.25) / 2 ∧
      table1Params.c = (0.2 + 0.4) / 2 ∧ table1Params.ρ = (0.15 + 0.25) / 2 := by
  have ha : table1Params.a = 20 := rfl
  have hb : table1Params.b = 0.2 := rfl
  have hc : table1Params.c = 0.3 := rfl
  have hρ : table1Params.ρ = 0.2 := rfl
  rw [table4SensitivityRanges_iff, ha, hb, hc, hρ]
  simp only [mem_Icc]
  norm_num

/-- Demand `linearDemand` is nondecreasing in baseline intercept `a` when `0 ≤ ρ` and `0 ≤ U`. -/
theorem linearDemand_mono_a {a₁ a₂ ρ b c p U q : ℝ} (ha : a₁ ≤ a₂) (hρ : 0 ≤ ρ) (hU : 0 ≤ U) :
    linearDemand ρ a₁ b c p U q ≤ linearDemand ρ a₂ b c p U q := by
  simp only [linearDemand_def]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hρ hU)

/-- Demand `linearDemand` is nonincreasing in price sensitivity `b` when `0 ≤ ρ`, `0 ≤ U`, and
`0 ≤ p`. -/
theorem linearDemand_anti_b {b₁ b₂ ρ a c p U q : ℝ} (hb : b₁ ≤ b₂)
    (hρ : 0 ≤ ρ) (hU : 0 ≤ U) (hp : 0 ≤ p) :
    linearDemand ρ a b₂ c p U q ≤ linearDemand ρ a b₁ c p U q := by
  simp only [linearDemand_def]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hρ hU)

/-- Demand `linearDemand` is nondecreasing in quality impact `c` when `0 ≤ ρ`, `0 ≤ U`, and
`0 ≤ q`. -/
theorem linearDemand_mono_c {c₁ c₂ ρ a b p U q : ℝ} (hc : c₁ ≤ c₂)
    (hρ : 0 ≤ ρ) (hU : 0 ≤ U) (hq : 0 ≤ q) :
    linearDemand ρ a b c₁ p U q ≤ linearDemand ρ a b c₂ p U q := by
  simp only [linearDemand_def]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hρ hU)

/-- Demand `linearDemand` is nondecreasing in advertising effectiveness `ρ` when `0 ≤ U` and
`0 ≤ a - b * p + c * q`. -/
theorem linearDemand_mono_rho {ρ₁ ρ₂ a b c p U q : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (hU : 0 ≤ U) (hdem : 0 ≤ a - b * p + c * q) :
    linearDemand ρ₁ a b c p U q ≤ linearDemand ρ₂ a b c p U q := by
  simp only [linearDemand_def]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ hU) hdem

private lemma shortTermHamiltonian_mono_of_demand_le {P₁ P₂ : ProductionParameters}
    (hP₁ : P₁.Nonneg) (hp₁ : P₁.pMin ≤ P₁.pMax)
    (hP₂ : P₂.Nonneg) (hp₂ : P₂.pMin ≤ P₂.pMax)
    (q : ℝ) (x ζ : EuclideanSpace ℝ (Fin 2))
    (hθ : P₁.θ = P₂.θ) (hβ : P₁.β = P₂.β) (hγ : P₁.γ = P₂.γ) (hα : P₁.α = P₂.α)
    (hMin : P₁.ρ * P₁.uMax * (P₁.a - P₁.b * P₁.pMin + P₁.c * q) ≤
      P₂.ρ * P₂.uMax * (P₂.a - P₂.b * P₂.pMin + P₂.c * q))
    (hMax : P₁.ρ * P₁.uMax * (P₁.a - P₁.b * P₁.pMax + P₁.c * q) ≤
      P₂.ρ * P₂.uMax * (P₂.a - P₂.b * P₂.pMax + P₂.c * q))
    (hη : 0 ≤ ζ 1 - P₁.α * ζ 0) :
    shortTermHamiltonian P₁ q x ζ ≤ shortTermHamiltonian P₂ q x ζ := by
  rw [shortTermHamiltonian_eq_max hP₁ hp₁, shortTermHamiltonian_eq_max hP₂ hp₂, hθ, hβ, hγ, hα]
  have hη₂ : 0 ≤ ζ 1 - P₂.α * ζ 0 := hα ▸ hη
  refine add_le_add le_rfl (max_le_max le_rfl (max_le_max ?_ ?_))
  · exact mul_le_mul_of_nonneg_left hMin hη₂
  · exact mul_le_mul_of_nonneg_left hMax hη₂

/-- `shortTermHamiltonian` is nondecreasing in `a` when `0 ≤ ζ 1 - P.α * ζ 0`. -/
theorem shortTermHamiltonian_mono_a {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) (ha₁ : 0 ≤ a₁) (q : ℝ)
    (x ζ : EuclideanSpace ℝ (Fin 2)) (hη : 0 ≤ ζ 1 - P.α * ζ 0) :
    shortTermHamiltonian { P with a := a₁ } q x ζ ≤
      shortTermHamiltonian { P with a := a₂ } q x ζ := by
  have hP₁ : ({ P with a := a₁ } : ProductionParameters).Nonneg :=
    ⟨hP.1, ha₁, hP.2.2⟩
  have hP₂ : ({ P with a := a₂ } : ProductionParameters).Nonneg :=
    ⟨hP.1, ha₁.trans ha, hP.2.2⟩
  refine shortTermHamiltonian_mono_of_demand_le hP₁ hp hP₂ hp q x ζ rfl rfl rfl rfl ?_ ?_ hη
  · exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hP.1 hP.2.2.2.2.2.2.2.2.2.2)
  · exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hP.1 hP.2.2.2.2.2.2.2.2.2.2)

/-- `shortTermHamiltonian` is nonincreasing in `b` when `0 ≤ ζ 1 - P.α * ζ 0`. -/
theorem shortTermHamiltonian_anti_b {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (hb₁ : 0 ≤ b₁) (q : ℝ)
    (x ζ : EuclideanSpace ℝ (Fin 2)) (hη : 0 ≤ ζ 1 - P.α * ζ 0) :
    shortTermHamiltonian { P with b := b₂ } q x ζ ≤
      shortTermHamiltonian { P with b := b₁ } q x ζ := by
  have hP₂ : ({ P with b := b₂ } : ProductionParameters).Nonneg :=
    ⟨hP.1, hP.2.1, hb₁.trans hb, hP.2.2.2⟩
  have hP₁ : ({ P with b := b₁ } : ProductionParameters).Nonneg :=
    ⟨hP.1, hP.2.1, hb₁, hP.2.2.2⟩
  have hpMin_nn : 0 ≤ P.pMin := hP.2.2.2.2.2.2.2.2.2.1
  have hpMax_nn : 0 ≤ P.pMax := hpMin_nn.trans hp
  refine shortTermHamiltonian_mono_of_demand_le hP₂ hp hP₁ hp q x ζ rfl rfl rfl rfl ?_ ?_ hη
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hP.1 hP.2.2.2.2.2.2.2.2.2.2)
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hP.1 hP.2.2.2.2.2.2.2.2.2.2)

/-- `shortTermHamiltonian` is nondecreasing in `c` when `0 ≤ q` and `0 ≤ ζ 1 - P.α * ζ 0`. -/
theorem shortTermHamiltonian_mono_c {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (hc₁ : 0 ≤ c₁) {q : ℝ} (hq : 0 ≤ q)
    (x ζ : EuclideanSpace ℝ (Fin 2)) (hη : 0 ≤ ζ 1 - P.α * ζ 0) :
    shortTermHamiltonian { P with c := c₁ } q x ζ ≤
      shortTermHamiltonian { P with c := c₂ } q x ζ := by
  have hP₁ : ({ P with c := c₁ } : ProductionParameters).Nonneg :=
    ⟨hP.1, hP.2.1, hP.2.2.1, hc₁, hP.2.2.2.2⟩
  have hP₂ : ({ P with c := c₂ } : ProductionParameters).Nonneg :=
    ⟨hP.1, hP.2.1, hP.2.2.1, hc₁.trans hc, hP.2.2.2.2⟩
  refine shortTermHamiltonian_mono_of_demand_le hP₁ hp hP₂ hp q x ζ rfl rfl rfl rfl ?_ ?_ hη
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hP.1 hP.2.2.2.2.2.2.2.2.2.2)
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hP.1 hP.2.2.2.2.2.2.2.2.2.2)

/-- `shortTermHamiltonian` is nondecreasing in `ρ` when `0 ≤ a - b * p̄ + c * q` and
`0 ≤ ζ 1 - P.α * ζ 0`. -/
theorem shortTermHamiltonian_mono_rho {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (hρ₁ : 0 ≤ ρ₁) {q : ℝ}
    (hq : 0 ≤ P.a - P.b * P.pMax + P.c * q) (x ζ : EuclideanSpace ℝ (Fin 2))
    (hη : 0 ≤ ζ 1 - P.α * ζ 0) :
    shortTermHamiltonian { P with ρ := ρ₁ } q x ζ ≤
      shortTermHamiltonian { P with ρ := ρ₂ } q x ζ := by
  have hP₁ : ({ P with ρ := ρ₁ } : ProductionParameters).Nonneg := ⟨hρ₁, hP.2⟩
  have hP₂ : ({ P with ρ := ρ₂ } : ProductionParameters).Nonneg := ⟨hρ₁.trans hρ, hP.2⟩
  have hu : 0 ≤ P.uMax := hP.2.2.2.2.2.2.2.2.2.2
  have hqMin : 0 ≤ P.a - P.b * P.pMin + P.c * q := by nlinarith [hP.2.2.1]
  refine shortTermHamiltonian_mono_of_demand_le hP₁ hp hP₂ hp q x ζ rfl rfl rfl rfl ?_ ?_ hη
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ hu) hqMin
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ hu) hq

private lemma longTermHamiltonian_mono_of_demand_le {P₁ P₂ : ProductionParameters}
    (hp₁ : P₁.pMin ≤ P₁.pMax) (hp₂ : P₂.pMin ≤ P₂.pMax) {sbar : ℝ} (hs : 0 ≤ sbar)
    (U : ℝ) (x ζ : EuclideanSpace ℝ (Fin 3))
    (hθ : P₁.θ = P₂.θ) (hβ : P₁.β = P₂.β) (hγ : P₁.γ = P₂.γ) (hδ : P₁.δ = P₂.δ)
    (hα : P₁.α = P₂.α)
    (hMin : P₁.ρ * U * (P₁.a - P₁.b * P₁.pMin + P₁.c * x 1) ≤
      P₂.ρ * U * (P₂.a - P₂.b * P₂.pMin + P₂.c * x 1))
    (hMax : P₁.ρ * U * (P₁.a - P₁.b * P₁.pMax + P₁.c * x 1) ≤
      P₂.ρ * U * (P₂.a - P₂.b * P₂.pMax + P₂.c * x 1))
    (hη : 0 ≤ ζ 2 - P₁.α * ζ 0) :
    longTermHamiltonian P₁ U sbar x ζ ≤ longTermHamiltonian P₂ U sbar x ζ := by
  rw [longTermHamiltonian_eq_max hp₁ hs, longTermHamiltonian_eq_max hp₂ hs, hθ, hβ, hγ, hδ, hα]
  have hη₂ : 0 ≤ ζ 2 - P₂.α * ζ 0 := hα ▸ hη
  exact add_le_add le_rfl (max_le_max (mul_le_mul_of_nonneg_left hMin hη₂)
    (mul_le_mul_of_nonneg_left hMax hη₂))

/-- `longTermHamiltonian` is nondecreasing in `a` when `0 ≤ ρ`, `0 ≤ U`, and
`0 ≤ ζ 2 - P.α * ζ 0`. -/
theorem longTermHamiltonian_mono_a {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) {sbar U : ℝ} (hs : 0 ≤ sbar)
    (hU : 0 ≤ U) (x ζ : EuclideanSpace ℝ (Fin 3)) (hη : 0 ≤ ζ 2 - P.α * ζ 0) :
    longTermHamiltonian { P with a := a₁ } U sbar x ζ ≤
      longTermHamiltonian { P with a := a₂ } U sbar x ζ := by
  refine longTermHamiltonian_mono_of_demand_le (P₁ := { P with a := a₁ })
    (P₂ := { P with a := a₂ }) hp hp hs U x ζ rfl rfl rfl rfl rfl ?_ ?_ hη
  · exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hP.1 hU)
  · exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hP.1 hU)

/-- `longTermHamiltonian` is nonincreasing in `b` when `0 ≤ ρ`, `0 ≤ U`, and
`0 ≤ ζ 2 - P.α * ζ 0`. -/
theorem longTermHamiltonian_anti_b {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) {sbar U : ℝ} (hs : 0 ≤ sbar)
    (hU : 0 ≤ U) (x ζ : EuclideanSpace ℝ (Fin 3)) (hη : 0 ≤ ζ 2 - P.α * ζ 0) :
    longTermHamiltonian { P with b := b₂ } U sbar x ζ ≤
      longTermHamiltonian { P with b := b₁ } U sbar x ζ := by
  have hpMin_nn : 0 ≤ P.pMin := hP.2.2.2.2.2.2.2.2.2.1
  have hpMax_nn : 0 ≤ P.pMax := hpMin_nn.trans hp
  refine longTermHamiltonian_mono_of_demand_le (P₁ := { P with b := b₂ })
    (P₂ := { P with b := b₁ }) hp hp hs U x ζ rfl rfl rfl rfl rfl ?_ ?_ hη
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hP.1 hU)
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hP.1 hU)

/-- `longTermHamiltonian` is nondecreasing in `c` when `0 ≤ ρ`, `0 ≤ U`, `0 ≤ x 1`, and
`0 ≤ ζ 2 - P.α * ζ 0`. -/
theorem longTermHamiltonian_mono_c {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) {sbar U : ℝ} (hs : 0 ≤ sbar)
    (hU : 0 ≤ U) {x ζ : EuclideanSpace ℝ (Fin 3)} (hx1 : 0 ≤ x 1)
    (hη : 0 ≤ ζ 2 - P.α * ζ 0) :
    longTermHamiltonian { P with c := c₁ } U sbar x ζ ≤
      longTermHamiltonian { P with c := c₂ } U sbar x ζ := by
  refine longTermHamiltonian_mono_of_demand_le (P₁ := { P with c := c₁ })
    (P₂ := { P with c := c₂ }) hp hp hs U x ζ rfl rfl rfl rfl rfl ?_ ?_ hη
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hP.1 hU)
  · exact mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hP.1 hU)

/-- `longTermHamiltonian` is nondecreasing in `ρ` when `0 ≤ U`,
`0 ≤ P.a - P.b * P.pMax + P.c * x 1`, and `0 ≤ ζ 2 - P.α * ζ 0`. -/
theorem longTermHamiltonian_mono_rho {P : ProductionParameters} (hP : P.Nonneg)
    (hp : P.pMin ≤ P.pMax) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) {sbar U : ℝ} (hs : 0 ≤ sbar)
    (hU : 0 ≤ U) {x ζ : EuclideanSpace ℝ (Fin 3)}
    (hdem : 0 ≤ P.a - P.b * P.pMax + P.c * x 1) (hη : 0 ≤ ζ 2 - P.α * ζ 0) :
    longTermHamiltonian { P with ρ := ρ₁ } U sbar x ζ ≤
      longTermHamiltonian { P with ρ := ρ₂ } U sbar x ζ := by
  have hdemMin : 0 ≤ P.a - P.b * P.pMin + P.c * x 1 := by nlinarith [hP.2.2.1]
  refine longTermHamiltonian_mono_of_demand_le (P₁ := { P with ρ := ρ₁ })
    (P₂ := { P with ρ := ρ₂ }) hp hp hs U x ζ rfl rfl rfl rfl rfl ?_ ?_ hη
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ hU) hdemMin
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hρ hU) hdem

end MeshAndSensitivity

end Papers.arxiv_2509_12205

end
