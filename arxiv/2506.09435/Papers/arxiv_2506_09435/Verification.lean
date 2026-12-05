module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Visbech, Anders Melander, Allan Peter
   Engsig-Karup, "FNPF-SEM: A parallel spectral element model in Firedrake for fully nonlinear
   water wave simulations", arXiv:2506.09435, https://arxiv.org/abs/2506.09435. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2506_09435.Variational

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Model Verification, Parallel Scaling Laws, and Validation Observables

This module formalizes the verification metrics, convergence-rate dominance theorems, parallel
strong- and weak-scaling identities (including Amdahl's law and extruded mesh
degree-of-freedom counts), and physical validation observables and benchmark domain geometries for
the three-dimensional fully nonlinear and linearized potential-flow spectral element model
(FNPF-SEM) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **$hp$-convergence error metrics and rates**: `surfaceVelInfError`, `nodalVelInfError`,
  `surfaceVelInfError_nonneg`, `surfaceVelInfError_comm`, `surfaceVelInfError_triangle`,
  `nodalVelInfError_nonneg`, `nodalVelInfError_triangle`, `nodalVelInfError_eq_sup'`,
  `HasAlgebraicConvergenceOrder`, `HasSpectralConvergenceRate`,
  `HasAlgebraicConvergenceOrder.mono`, `HasSpectralConvergenceRate.superAlgebraic`.
* **Parallel scaling laws and extruded mesh DoF identities**: `strongScalingSpeedup`,
  `strongScalingEfficiency`, `weakScalingEfficiency`, `strongScalingEfficiency_eq_speedup_div`,
  `strongScalingEfficiency_self`, `weakScalingEfficiency_self`,
  `strongScalingEfficiency_eq_one_iff`, `amdahl_strongScalingEfficiency`,
  `periodicRectSurfElemCount`, `periodicRectVolElemCount`, `periodicRectSurfDoF`,
  `periodicRectVolDoF`.
* **Validation observables, Fourier harmonic projection, and benchmark geometries**:
  `maxFreeSurfaceRunup`, `normMaxRunup`, `freeSurfaceVariation`, `normFreeSurfaceVariation`,
  `freeSurfaceVariation_nonneg`, `freeSurfaceVariation_add_const`,
  `freeSurfaceVariation_const_mul`, `maxFreeSurfaceRunup_airyEta`,
  `freeSurfaceVariation_airyEta`, `normFreeSurfaceVariation_airyEta`, `harmonicCosCoeff`,
  `harmonicSinCoeff`, `harmonicAmplitude`, `harmonicReconstruction`, `harmonicCosCoeff_cos_same`,
  `harmonicSinCoeff_cos_same`, `harmonicCosCoeff_cos_of_ne`, `harmonicSinCoeff_cos_of_ne`,
  `harmonicReconstruction_cos_eq`, `submergedBarDepth`, `continuous_submergedBarDepth`,
  `submergedBarDepth_mem_Icc`, `cylinderExteriorHorizDomain`,
  `cylinderExteriorHorizDomain_nonempty`, `vBreakwaterArmEndpoint`,
  `angle_vBreakwaterArmEndpoint`.

## Source correspondence

* `Texts/Results_verification.tex` and
  `Texts/Appendix.tex`: free-surface vertical velocity $\infty$-norm
  error, algebraic $\mathcal{O}(h_{\max}^p)$ $h$-convergence, and exponential $p$-convergence.
* `Texts/Results_verification.tex`: strong- and weak-scaling efficiency, speedup, Amdahl's law,
  and periodic
  prismatic mesh element and degree-of-freedom counts.
* `Texts/Results_validation.tex` and `Texts/Appendix.tex`: harmonic Fourier projection,
  maximum free-surface run-up $\eta_m/(2H)$, free-surface variation $\eta_v/H$, submerged bar
  bathymetry, vertical cylinder exterior domain, and V-shaped breakwater arm geometry.

## Formalization Notes

None in Section 4 or the Appendix.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2506_09435

/-! ### 1. $hp$-Convergence Error Metrics and Rates -/

/-- Free-surface vertical velocity $\infty$-norm error
$\|w_{\eta}^{\mathrm{true}} - w_{\eta}\|_{\infty, S} =
\sup_{p \in S} |w_{\eta}^{\mathrm{true}}(p) - w_{\eta}(p)|$. -/
def surfaceVelInfError (S : Set HorizPoint) (wTrue wNum : HorizPoint → ℝ) : ℝ :=
  sSup ((fun p ↦ |wTrue p - wNum p|) '' S)

/-- Defining formula for `surfaceVelInfError`. -/
theorem surfaceVelInfError_def (S : Set HorizPoint) (wTrue wNum : HorizPoint → ℝ) :
    surfaceVelInfError S wTrue wNum = sSup ((fun p ↦ |wTrue p - wNum p|) '' S) := by rfl

/-- Pointwise supremum expansion of `surfaceVelInfError`. -/
@[simp, grind =] theorem surfaceVelInfError_apply (S : Set HorizPoint)
    (wTrue wNum : HorizPoint → ℝ) :
    surfaceVelInfError S wTrue wNum = sSup ((fun p ↦ |wTrue p - wNum p|) '' S) := by rfl

/-- Pointwise bound $|w_{\eta}^{\mathrm{true}}(p) - w_{\eta}(p)| \le
\|w_{\eta}^{\mathrm{true}} - w_{\eta}\|_{\infty, S}$ for $p \in S$. -/
theorem abs_sub_le_surfaceVelInfError {S : Set HorizPoint} {wTrue wNum : HorizPoint → ℝ}
    (hbdd : BddAbove ((fun p ↦ |wTrue p - wNum p|) '' S)) {p : HorizPoint} (hp : p ∈ S) :
    |wTrue p - wNum p| ≤ surfaceVelInfError S wTrue wNum :=
  le_csSup hbdd (mem_image_of_mem _ hp)

/-- Non-negativity of `surfaceVelInfError` on a nonempty bounded-error domain $S$. -/
theorem surfaceVelInfError_nonneg {S : Set HorizPoint} (hS : S.Nonempty)
    {wTrue wNum : HorizPoint → ℝ} (hbdd : BddAbove ((fun p ↦ |wTrue p - wNum p|) '' S)) :
    0 ≤ surfaceVelInfError S wTrue wNum := by
  rcases hS with ⟨p, hp⟩
  exact (abs_nonneg _).trans (abs_sub_le_surfaceVelInfError hbdd hp)

/-- Zero error when numerical and reference vertical velocities coincide on nonempty $S$. -/
theorem surfaceVelInfError_self {S : Set HorizPoint} (hS : S.Nonempty) (w : HorizPoint → ℝ) :
    surfaceVelInfError S w w = 0 := by
  have himg : ((fun p ↦ |w p - w p|) '' S) = {0} := by
    ext x; constructor
    · rintro ⟨p, _, rfl⟩; simp
    · rintro rfl; rcases hS with ⟨p, hp⟩; exact ⟨p, hp, by simp⟩
  rw [surfaceVelInfError_apply, himg, csSup_singleton]

/-- Symmetry of `surfaceVelInfError` in the reference and numerical fields. -/
theorem surfaceVelInfError_comm (S : Set HorizPoint) (w₁ w₂ : HorizPoint → ℝ) :
    surfaceVelInfError S w₁ w₂ = surfaceVelInfError S w₂ w₁ := by
  simp only [surfaceVelInfError_apply, abs_sub_comm]

/-- Triangle inequality for `surfaceVelInfError` on a nonempty set $S$. -/
theorem surfaceVelInfError_triangle {S : Set HorizPoint} (hS : S.Nonempty)
    (w₁ w₂ w₃ : HorizPoint → ℝ)
    (hbdd₁₂ : BddAbove ((fun p ↦ |w₁ p - w₂ p|) '' S))
    (hbdd₂₃ : BddAbove ((fun p ↦ |w₂ p - w₃ p|) '' S)) :
    surfaceVelInfError S w₁ w₃ ≤
      surfaceVelInfError S w₁ w₂ + surfaceVelInfError S w₂ w₃ := by
  rw [surfaceVelInfError_apply]
  refine csSup_le (hS.image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact (abs_sub_le (w₁ p) (w₂ p) (w₃ p)).trans
    (add_le_add (abs_sub_le_surfaceVelInfError hbdd₁₂ hp)
      (abs_sub_le_surfaceVelInfError hbdd₂₃ hp))

/-- Finite-node discrete maximum error $\max_{i \in \mathcal{N}} |w^{\mathrm{true}}_i - w_i|$. -/
def nodalVelInfError {ι : Type*} (nodes : Finset ι) (wTrue wNum : ι → ℝ) : ℝ :=
  sSup ((fun i ↦ |wTrue i - wNum i|) '' (nodes : Set ι))

/-- Defining formula for `nodalVelInfError`. -/
theorem nodalVelInfError_def {ι : Type*} (nodes : Finset ι) (wTrue wNum : ι → ℝ) :
    nodalVelInfError nodes wTrue wNum =
      sSup ((fun i ↦ |wTrue i - wNum i|) '' (nodes : Set ι)) := by rfl

/-- Pointwise evaluation of `nodalVelInfError`. -/
@[simp, grind =] theorem nodalVelInfError_apply {ι : Type*} (nodes : Finset ι)
    (wTrue wNum : ι → ℝ) :
    nodalVelInfError nodes wTrue wNum =
      sSup ((fun i ↦ |wTrue i - wNum i|) '' (nodes : Set ι)) := by rfl

private lemma bddAbove_nodalVelInfError_image {ι : Type*} (nodes : Finset ι)
    (wTrue wNum : ι → ℝ) :
    BddAbove ((fun i ↦ |wTrue i - wNum i|) '' (nodes : Set ι)) := by
  have heq : ((fun i ↦ |wTrue i - wNum i|) '' (nodes : Set ι)) =
      ↑(nodes.image fun i ↦ |wTrue i - wNum i|) := by
    ext x; simp
  rw [heq]
  exact Finset.bddAbove _

/-- Pointwise bound $|w^{\mathrm{true}}_i - w_i| \le \mathrm{nodalVelInfError}$ for $i \in
\mathrm{nodes}$. -/
theorem abs_sub_le_nodalVelInfError {ι : Type*} {nodes : Finset ι} {wTrue wNum : ι → ℝ}
    {i : ι} (hi : i ∈ nodes) :
    |wTrue i - wNum i| ≤ nodalVelInfError nodes wTrue wNum :=
  le_csSup (bddAbove_nodalVelInfError_image nodes wTrue wNum) (mem_image_of_mem _ hi)

/-- Non-negativity of `nodalVelInfError` for any finite node set (including empty). -/
theorem nodalVelInfError_nonneg {ι : Type*} (nodes : Finset ι) (wTrue wNum : ι → ℝ) :
    0 ≤ nodalVelInfError nodes wTrue wNum := by
  rcases nodes.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · simp [nodalVelInfError_apply]
  · exact (abs_nonneg _).trans (abs_sub_le_nodalVelInfError hi)

/-- Zero nodal error when `wTrue` and `wNum` agree on `nodes`. -/
theorem nodalVelInfError_self {ι : Type*} (nodes : Finset ι) (w : ι → ℝ) :
    nodalVelInfError nodes w w = 0 := by
  rcases nodes.eq_empty_or_nonempty with rfl | hne
  · simp [nodalVelInfError_apply]
  · have himg : ((fun i ↦ |w i - w i|) '' (nodes : Set ι)) = {0} := by
      ext x; constructor
      · rintro ⟨i, _, rfl⟩; simp
      · rintro rfl; rcases hne with ⟨i, hi⟩; exact ⟨i, hi, by simp⟩
    rw [nodalVelInfError_apply, himg, csSup_singleton]

/-- Symmetry of `nodalVelInfError`. -/
theorem nodalVelInfError_comm {ι : Type*} (nodes : Finset ι) (w₁ w₂ : ι → ℝ) :
    nodalVelInfError nodes w₁ w₂ = nodalVelInfError nodes w₂ w₁ := by
  simp only [nodalVelInfError_apply, abs_sub_comm]

/-- Triangle inequality for `nodalVelInfError`. -/
theorem nodalVelInfError_triangle {ι : Type*} (nodes : Finset ι) (w₁ w₂ w₃ : ι → ℝ) :
    nodalVelInfError nodes w₁ w₃ ≤
      nodalVelInfError nodes w₁ w₂ + nodalVelInfError nodes w₂ w₃ := by
  rcases nodes.eq_empty_or_nonempty with rfl | hne
  · simp [nodalVelInfError_apply]
  · rw [nodalVelInfError_apply]
    refine csSup_le ((Finset.coe_nonempty.mpr hne).image _) ?_
    rintro _ ⟨i, hi, rfl⟩
    exact (abs_sub_le (w₁ i) (w₂ i) (w₃ i)).trans
      (add_le_add (abs_sub_le_nodalVelInfError hi) (abs_sub_le_nodalVelInfError hi))

/-- On a nonempty `Finset`, `nodalVelInfError` equals `Finset.sup'`. -/
theorem nodalVelInfError_eq_sup' {ι : Type*} {nodes : Finset ι} (hne : nodes.Nonempty)
    (wTrue wNum : ι → ℝ) :
    nodalVelInfError nodes wTrue wNum = nodes.sup' hne (fun i ↦ |wTrue i - wNum i|) := by
  apply le_antisymm
  · refine csSup_le ((Finset.coe_nonempty.mpr hne).image _) ?_
    rintro _ ⟨i, hi, rfl⟩
    exact Finset.le_sup' (fun j ↦ |wTrue j - wNum j|) hi
  · refine Finset.sup'_le hne _ fun i hi ↦ ?_
    exact abs_sub_le_nodalVelInfError hi

/-- Discrete nodal error at points in $S$ is bounded above by `surfaceVelInfError S`. -/
theorem nodalVelInfError_le_surfaceVelInfError {ι : Type*} (nodes : Finset ι)
    (nodePos : ι → HorizPoint) {S : Set HorizPoint} (hsub : ∀ i ∈ nodes, nodePos i ∈ S)
    (wTrue wNum : HorizPoint → ℝ)
    (hbdd : BddAbove ((fun p ↦ |wTrue p - wNum p|) '' S)) :
    nodalVelInfError nodes (wTrue ∘ nodePos) (wNum ∘ nodePos) ≤
      surfaceVelInfError S wTrue wNum := by
  rcases nodes.eq_empty_or_nonempty with rfl | hne
  · rw [nodalVelInfError_apply, Finset.coe_empty, image_empty, Real.sSup_empty]
    rcases hsub with _
    by_cases hS : S.Nonempty
    · exact surfaceVelInfError_nonneg hS hbdd
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      simp [surfaceVelInfError_apply, hS]
  · rw [nodalVelInfError_eq_sup' hne]
    exact Finset.sup'_le hne _ fun i hi ↦ abs_sub_le_surfaceVelInfError hbdd (hsub i hi)

/-- Algebraic $h$-convergence of order $p$: $\exists C > 0,\;\forall h_{\max} \in (0, 1),\;
E(h_{\max}) \le C\,h_{\max}^p$. -/
def HasAlgebraicConvergenceOrder (E : ℝ → ℝ) (p : ℕ) : Prop :=
  ∃ C > 0, ∀ hMax ∈ Set.Ioo (0 : ℝ) 1, E hMax ≤ C * hMax ^ p

/-- Defining formula for `HasAlgebraicConvergenceOrder`. -/
theorem hasAlgebraicConvergenceOrder_def (E : ℝ → ℝ) (p : ℕ) :
    HasAlgebraicConvergenceOrder E p =
      (∃ C > 0, ∀ hMax ∈ Set.Ioo (0 : ℝ) 1, E hMax ≤ C * hMax ^ p) := by rfl

/-- Unfolding equivalence for `HasAlgebraicConvergenceOrder`. -/
@[grind =] theorem hasAlgebraicConvergenceOrder_iff (E : ℝ → ℝ) (p : ℕ) :
    HasAlgebraicConvergenceOrder E p ↔
      ∃ C > 0, ∀ hMax ∈ Set.Ioo (0 : ℝ) 1, E hMax ≤ C * hMax ^ p := by rfl

/-- Spectral (exponential) $p$-convergence: $\exists C > 0,\;\exists \alpha > 0,\;\forall p \in
\mathbb{N},\; E(p) \le C e^{-\alpha p}$. -/
def HasSpectralConvergenceRate (E : ℕ → ℝ) : Prop :=
  ∃ C > 0, ∃ α > 0, ∀ p : ℕ, E p ≤ C * Real.exp (-α * p)

/-- Defining formula for `HasSpectralConvergenceRate`. -/
theorem hasSpectralConvergenceRate_def (E : ℕ → ℝ) :
    HasSpectralConvergenceRate E =
      (∃ C > 0, ∃ α > 0, ∀ p : ℕ, E p ≤ C * Real.exp (-α * p)) := by rfl

/-- Unfolding equivalence for `HasSpectralConvergenceRate`. -/
@[grind =] theorem hasSpectralConvergenceRate_iff (E : ℕ → ℝ) :
    HasSpectralConvergenceRate E ↔
      ∃ C > 0, ∃ α > 0, ∀ p : ℕ, E p ≤ C * Real.exp (-α * p) := by rfl

/-- Monotonicity of algebraic convergence order on $h_{\max} \in (0, 1)$: order $p_2$ implies
order $p_1$ whenever $p_1 \le p_2$. -/
theorem HasAlgebraicConvergenceOrder.mono {E : ℝ → ℝ} {p₁ p₂ : ℕ} (hp : p₁ ≤ p₂)
    (hE : HasAlgebraicConvergenceOrder E p₂) : HasAlgebraicConvergenceOrder E p₁ := by
  rcases hE with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun hMax hh ↦ (hbound hMax hh).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.1.le hh.2.le hp) hC.le

/-- **Super-algebraic dominance of spectral convergence**: if $E(p) \le C e^{-\alpha p}$ with
$C, \alpha > 0$, then for every algebraic degree $m \in \mathbb{N}$ there exists $C_m > 0$ such
that $E(p) \le C_m / p^m$ for all $p \ge 1$. -/
theorem HasSpectralConvergenceRate.superAlgebraic {E : ℕ → ℝ}
    (hE : HasSpectralConvergenceRate E) (m : ℕ) :
    ∃ Cm > 0, ∀ p : ℕ, 1 ≤ p → E p ≤ Cm / (p : ℝ) ^ m := by
  rcases hE with ⟨C, hC, α, hα, hbound⟩
  have hm_fac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hαm_pos : (0 : ℝ) < α ^ m := pow_pos hα m
  refine ⟨C * (m.factorial : ℝ) / α ^ m, div_pos (mul_pos hC hm_fac_pos) hαm_pos, fun p hp ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos hp_pos m
  have hx_nonneg : 0 ≤ α * (p : ℝ) := mul_nonneg hα.le hp_pos.le
  have hexp_ge : (α * (p : ℝ)) ^ m / (m.factorial : ℝ) ≤ Real.exp (α * (p : ℝ)) := by
    have hsum := Real.sum_le_exp_of_nonneg hx_nonneg (m + 1)
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    exact (Finset.single_le_sum (fun k _ ↦ div_nonneg (pow_nonneg hx_nonneg k)
      (Nat.cast_nonneg k.factorial)) hmem).trans hsum
  have hneg_exp : Real.exp (-α * (p : ℝ)) ≤
      (m.factorial : ℝ) / (α ^ m * (p : ℝ) ^ m) := by
    have hrew : -α * (p : ℝ) = -(α * (p : ℝ)) := by ring
    rw [hrew, Real.exp_neg, ← mul_pow]
    have hpow_pos : (0 : ℝ) < (α * (p : ℝ)) ^ m := pow_pos (mul_pos hα hp_pos) m
    rw [inv_le_comm₀ (Real.exp_pos _) (div_pos hm_fac_pos hpow_pos)]
    rwa [inv_div]
  refine (hbound p).trans ?_
  calc
    C * Real.exp (-α * (p : ℝ)) ≤ C * ((m.factorial : ℝ) / (α ^ m * (p : ℝ) ^ m)) :=
      mul_le_mul_of_nonneg_left hneg_exp hC.le
    _ = (C * (m.factorial : ℝ) / α ^ m) / (p : ℝ) ^ m := by ring

/-- Dyadic refinement mesh sizes $h_{\max}(k) = (1/2)^{k + 2}$ ($0.25, 0.125, 0.0625, \dots$)
lie strictly inside $(0, 1)$ for every $k \in \mathbb{N}$. -/
theorem dyadicMeshSize_mem_Ioo (k : ℕ) : ((1 / 2 : ℝ) ^ (k + 2)) ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨pow_pos (by norm_num) _, pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩

/-! ### 2. Strong Scaling, Weak Scaling, and Parallel Mesh DoF Identities -/

/-- Parallel strong-scaling speedup $S_s = T^b / T_{N_n}$. -/
def strongScalingSpeedup (Tb T : ℝ) : ℝ := Tb / T

/-- Defining formula for `strongScalingSpeedup`. -/
theorem strongScalingSpeedup_def (Tb T : ℝ) : strongScalingSpeedup Tb T = Tb / T := by rfl

/-- Pointwise evaluation of `strongScalingSpeedup`. -/
@[simp, grind =] theorem strongScalingSpeedup_apply (Tb T : ℝ) :
    strongScalingSpeedup Tb T = Tb / T := by rfl

/-- Parallel strong-scaling efficiency $\gamma_s = (T^b N_n^b) / (T_{N_n} N_n)$. -/
def strongScalingEfficiency (Tb Nb T N : ℝ) : ℝ := (Tb * Nb) / (T * N)

/-- Defining formula for `strongScalingEfficiency`. -/
theorem strongScalingEfficiency_def (Tb Nb T N : ℝ) :
    strongScalingEfficiency Tb Nb T N = (Tb * Nb) / (T * N) := by rfl

/-- Pointwise evaluation of `strongScalingEfficiency`. -/
@[simp, grind =] theorem strongScalingEfficiency_apply (Tb Nb T N : ℝ) :
    strongScalingEfficiency Tb Nb T N = (Tb * Nb) / (T * N) := by rfl

/-- Parallel weak-scaling efficiency $\gamma_w = T^b / T_{N_n}$. -/
def weakScalingEfficiency (Tb T : ℝ) : ℝ := Tb / T

/-- Defining formula for `weakScalingEfficiency`. -/
theorem weakScalingEfficiency_def (Tb T : ℝ) : weakScalingEfficiency Tb T = Tb / T := by rfl

/-- Pointwise evaluation of `weakScalingEfficiency`. -/
@[simp, grind =] theorem weakScalingEfficiency_apply (Tb T : ℝ) :
    weakScalingEfficiency Tb T = Tb / T := by rfl

/-- Relation $\gamma_s = S_s / (N_n / N_n^b)$ between strong-scaling efficiency and speedup. -/
theorem strongScalingEfficiency_eq_speedup_div {Tb Nb T N : ℝ}
    (hNb : Nb ≠ 0) (hN : N ≠ 0) (hT : T ≠ 0) :
    strongScalingEfficiency Tb Nb T N = strongScalingSpeedup Tb T / (N / Nb) := by
  simp only [strongScalingEfficiency_apply, strongScalingSpeedup_apply]
  field_simp

/-- Baseline normalization $\gamma_s = 1$ at the reference configuration $(T^b, N_n^b)$. -/
theorem strongScalingEfficiency_self {Tb Nb : ℝ} (hTb : Tb ≠ 0) (hNb : Nb ≠ 0) :
    strongScalingEfficiency Tb Nb Tb Nb = 1 := by
  simp only [strongScalingEfficiency_apply]
  exact div_self (mul_ne_zero hTb hNb)

/-- Baseline normalization $\gamma_w = 1$ when $T_{N_n} = T^b$. -/
theorem weakScalingEfficiency_self {Tb : ℝ} (hTb : Tb ≠ 0) :
    weakScalingEfficiency Tb Tb = 1 := by
  simp only [weakScalingEfficiency_apply]
  exact div_self hTb

/-- Ideal strong-scaling equivalence: $\gamma_s = 1 \iff S_s = N_n / N_n^b$. -/
theorem strongScalingEfficiency_eq_one_iff {Tb Nb T N : ℝ}
    (_hTb : 0 < Tb) (hNb : 0 < Nb) (hT : 0 < T) (hN : 0 < N) :
    strongScalingEfficiency Tb Nb T N = 1 ↔ strongScalingSpeedup Tb T = N / Nb := by
  rw [strongScalingEfficiency_eq_speedup_div hNb.ne' hN.ne' hT.ne',
    div_eq_one_iff_eq (div_ne_zero hN.ne' hNb.ne')]

/-- **Amdahl's Law**: for serial fraction $s \in (0, 1)$, if
$T(N) = T^b (s + (1 - s) / (N / N_n^b))$ with $N \ge N_n^b > 0$ and $T^b > 0$, then strong-scaling
efficiency satisfies $\gamma_s = (s (N / N_n^b) + (1 - s))^{-1} \le 1$ and speedup is strictly
bounded by $1 / s$. -/
theorem amdahl_strongScalingEfficiency {Tb Nb s : ℝ} {T : ℝ → ℝ} {N : ℝ}
    (hTb : 0 < Tb) (hNb : 0 < Nb) (hN : Nb ≤ N) (hs0 : 0 < s) (hs1 : s < 1)
    (hT : T N = Tb * (s + (1 - s) / (N / Nb))) :
    strongScalingEfficiency Tb Nb (T N) N = 1 / (s * (N / Nb) + (1 - s)) ∧
      strongScalingEfficiency Tb Nb (T N) N ≤ 1 ∧
      strongScalingSpeedup Tb (T N) < 1 / s := by
  have hN_pos : 0 < N := lt_of_lt_of_le hNb hN
  have hratio_ge : 1 ≤ N / Nb := (one_le_div hNb).mpr hN
  have hratio_pos : 0 < N / Nb := lt_of_lt_of_le zero_lt_one hratio_ge
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs1
  have hdenom_ge : 1 ≤ s * (N / Nb) + (1 - s) := by nlinarith
  have hdenom_pos : 0 < s * (N / Nb) + (1 - s) := lt_of_lt_of_le zero_lt_one hdenom_ge
  have hfac_gt : s < s + (1 - s) / (N / Nb) := lt_add_of_pos_right s (div_pos h1s_pos hratio_pos)
  have hfac_pos : 0 < s + (1 - s) / (N / Nb) := lt_trans hs0 hfac_gt
  have heff : strongScalingEfficiency Tb Nb (T N) N = 1 / (s * (N / Nb) + (1 - s)) := by
    rw [strongScalingEfficiency_apply, hT]
    have hTb_ne : Tb ≠ 0 := hTb.ne'
    have hNb_ne : Nb ≠ 0 := hNb.ne'
    have hN_ne : N ≠ 0 := hN_pos.ne'
    have hd_ne : s * (N / Nb) + (1 - s) ≠ 0 := hdenom_pos.ne'
    have hf_ne : s + (1 - s) / (N / Nb) ≠ 0 := hfac_pos.ne'
    field_simp
  refine ⟨heff, ?_, ?_⟩
  · rw [heff]
    exact div_le_one_of_le₀ hdenom_ge hdenom_pos.le
  · rw [strongScalingSpeedup_apply, hT, div_mul_eq_div_div, div_self hTb.ne']
    exact one_div_lt_one_div_of_lt hs0 hfac_gt

/-- Number of triangular elements $N_{\Gamma^\eta} = 2 N_x N_y$ on a divided $N_x \times N_y$
horizontal grid. -/
def periodicRectSurfElemCount (Nx Ny : ℕ) : ℕ := 2 * Nx * Ny

/-- Defining formula for `periodicRectSurfElemCount`. -/
theorem periodicRectSurfElemCount_def (Nx Ny : ℕ) :
    periodicRectSurfElemCount Nx Ny = 2 * Nx * Ny := by rfl

/-- Pointwise evaluation of `periodicRectSurfElemCount`. -/
@[simp, grind =] theorem periodicRectSurfElemCount_apply (Nx Ny : ℕ) :
    periodicRectSurfElemCount Nx Ny = 2 * Nx * Ny := by rfl

/-- Number of 3D prismatic elements $N_\Omega = N_z \cdot (2 N_x N_y)$ on a vertically extruded
rectangular grid. -/
def periodicRectVolElemCount (Nx Ny Nz : ℕ) : ℕ :=
  extrudedElementCount Nz (periodicRectSurfElemCount Nx Ny)

/-- Defining formula for `periodicRectVolElemCount`. -/
theorem periodicRectVolElemCount_def (Nx Ny Nz : ℕ) :
    periodicRectVolElemCount Nx Ny Nz =
      extrudedElementCount Nz (periodicRectSurfElemCount Nx Ny) := by rfl

/-- Pointwise evaluation of `periodicRectVolElemCount`. -/
@[simp, grind =] theorem periodicRectVolElemCount_apply (Nx Ny Nz : ℕ) :
    periodicRectVolElemCount Nx Ny Nz = Nz * (2 * Nx * Ny) := by
  rw [periodicRectVolElemCount_def, extrudedElementCount_apply, periodicRectSurfElemCount_apply]

/-- Global free-surface degree-of-freedom count $\mathrm{DoF}(\mathcal{T}_{\Gamma^\eta}) =
(p N_x)(p N_y)$ on a periodic $N_x \times N_y$ grid. -/
def periodicRectSurfDoF (p Nx Ny : ℕ) : ℕ := (p * Nx) * (p * Ny)

/-- Defining formula for `periodicRectSurfDoF`. -/
theorem periodicRectSurfDoF_def (p Nx Ny : ℕ) :
    periodicRectSurfDoF p Nx Ny = (p * Nx) * (p * Ny) := by rfl

/-- Pointwise evaluation of `periodicRectSurfDoF`. -/
@[simp, grind =] theorem periodicRectSurfDoF_apply (p Nx Ny : ℕ) :
    periodicRectSurfDoF p Nx Ny = (p * Nx) * (p * Ny) := by rfl

/-- Global 3D volume degree-of-freedom count $\mathrm{DoF}(\mathcal{T}_\Omega) =
(p N_z + 1) (p N_x) (p N_y)$ on an extruded periodic grid. -/
def periodicRectVolDoF (p Nx Ny Nz : ℕ) : ℕ :=
  extrudedVolumeDoF p Nz (periodicRectSurfDoF p Nx Ny)

/-- Defining formula for `periodicRectVolDoF`. -/
theorem periodicRectVolDoF_def (p Nx Ny Nz : ℕ) :
    periodicRectVolDoF p Nx Ny Nz =
      extrudedVolumeDoF p Nz (periodicRectSurfDoF p Nx Ny) := by rfl

/-- Pointwise evaluation of `periodicRectVolDoF`. -/
@[simp, grind =] theorem periodicRectVolDoF_apply (p Nx Ny Nz : ℕ) :
    periodicRectVolDoF p Nx Ny Nz = (p * Nz + 1) * ((p * Nx) * (p * Ny)) := by
  rw [periodicRectVolDoF_def, extrudedVolumeDoF_apply, periodicRectSurfDoF_apply]

/-- Exact element and DoF identities for the strong-scaling and profiling meshes ($N_z = 4$,
$N_x = N_y \in \{64, 128, 181\}$, $p \in \{3, 4, 5\}$). -/
theorem strongScaling_mesh_dof_identities :
    (periodicRectSurfElemCount 64 64 = 8192 ∧ periodicRectVolElemCount 64 64 4 = 32768 ∧
      periodicRectSurfDoF 3 64 64 = 36864 ∧ periodicRectVolDoF 3 64 64 4 = 479232 ∧
      periodicRectSurfDoF 4 64 64 = 65536 ∧ periodicRectVolDoF 4 64 64 4 = 1114112 ∧
      periodicRectSurfDoF 5 64 64 = 102400 ∧ periodicRectVolDoF 5 64 64 4 = 2150400) ∧
    (periodicRectSurfElemCount 128 128 = 32768 ∧ periodicRectVolElemCount 128 128 4 = 131072 ∧
      periodicRectSurfDoF 3 128 128 = 147456 ∧ periodicRectVolDoF 3 128 128 4 = 1916928 ∧
      periodicRectSurfDoF 4 128 128 = 262144 ∧ periodicRectVolDoF 4 128 128 4 = 4456448 ∧
      periodicRectSurfDoF 5 128 128 = 409600 ∧ periodicRectVolDoF 5 128 128 4 = 8601600) ∧
    (periodicRectSurfElemCount 181 181 = 65522 ∧ periodicRectVolElemCount 181 181 4 = 262088 ∧
      periodicRectSurfDoF 3 181 181 = 294849 ∧ periodicRectVolDoF 3 181 181 4 = 3833037 ∧
      periodicRectSurfDoF 4 181 181 = 524176 ∧ periodicRectVolDoF 4 181 181 4 = 8910992 ∧
      periodicRectSurfDoF 5 181 181 = 819025 ∧ periodicRectVolDoF 5 181 181 4 = 17199525) := by
  simp only [periodicRectSurfElemCount_apply, periodicRectVolElemCount_apply,
    periodicRectSurfDoF_apply, periodicRectVolDoF_apply]
  decide

/-- Exact per-core and full-machine DoF identities for the weak-scaling meshes ($N_y = N_z = 4$,
$p = 5$, $N_x = 2^{k+1}$ for $k = 1, \dots, 6$, and $300$ cores reaching $80{,}640{,}000$ DoFs). -/
theorem weakScaling_mesh_dof_identities :
    (periodicRectVolElemCount 4 4 4 = 128 ∧
      periodicRectSurfDoF 5 4 4 = 400 ∧ periodicRectVolDoF 5 4 4 4 = 8400) ∧
    (periodicRectVolElemCount 8 4 4 = 256 ∧
      periodicRectSurfDoF 5 8 4 = 800 ∧ periodicRectVolDoF 5 8 4 4 = 16800) ∧
    (periodicRectVolElemCount 16 4 4 = 512 ∧
      periodicRectSurfDoF 5 16 4 = 1600 ∧ periodicRectVolDoF 5 16 4 4 = 33600) ∧
    (periodicRectVolElemCount 32 4 4 = 1024 ∧
      periodicRectSurfDoF 5 32 4 = 3200 ∧ periodicRectVolDoF 5 32 4 4 = 67200) ∧
    (periodicRectVolElemCount 64 4 4 = 2048 ∧
      periodicRectSurfDoF 5 64 4 = 6400 ∧ periodicRectVolDoF 5 64 4 4 = 134400) ∧
    (periodicRectVolElemCount 128 4 4 = 4096 ∧
      periodicRectSurfDoF 5 128 4 = 12800 ∧ periodicRectVolDoF 5 128 4 4 = 268800) ∧
    300 * periodicRectVolDoF 5 128 4 4 = 80640000 := by
  simp only [periodicRectVolElemCount_apply, periodicRectSurfDoF_apply, periodicRectVolDoF_apply]
  decide

/-! ### 3. Validation Observables, Fourier Harmonic Analysis, and Benchmark Geometries -/

/-- Maximum free-surface run-up $\eta_m(p) = \sup_{t \in T} \eta(p, t)$ at horizontal point $p$. -/
def maxFreeSurfaceRunup (η : HorizPoint × ℝ → ℝ) (Tset : Set ℝ) (p : HorizPoint) : ℝ :=
  sSup ((fun t ↦ η (p, t)) '' Tset)

/-- Defining formula for `maxFreeSurfaceRunup`. -/
theorem maxFreeSurfaceRunup_def (η : HorizPoint × ℝ → ℝ) (Tset : Set ℝ) (p : HorizPoint) :
    maxFreeSurfaceRunup η Tset p = sSup ((fun t ↦ η (p, t)) '' Tset) := by rfl

/-- Pointwise evaluation of `maxFreeSurfaceRunup`. -/
@[simp, grind =] theorem maxFreeSurfaceRunup_apply (η : HorizPoint × ℝ → ℝ) (Tset : Set ℝ)
    (p : HorizPoint) :
    maxFreeSurfaceRunup η Tset p = sSup ((fun t ↦ η (p, t)) '' Tset) := by rfl

/-- Non-dimensional maximum free-surface run-up $\eta_m(p) / (2 H)$. -/
def normMaxRunup (η : HorizPoint × ℝ → ℝ) (Tset : Set ℝ) (H : ℝ) (p : HorizPoint) : ℝ :=
  maxFreeSurfaceRunup η Tset p / (2 * H)

/-- Defining formula for `normMaxRunup`. -/
theorem normMaxRunup_def (η : HorizPoint × ℝ → ℝ) (Tset : Set ℝ) (H : ℝ) (p : HorizPoint) :
    normMaxRunup η Tset H p = maxFreeSurfaceRunup η Tset p / (2 * H) := by rfl

/-- Pointwise evaluation of `normMaxRunup`. -/
@[simp, grind =] theorem normMaxRunup_apply (η : HorizPoint × ℝ → ℝ) (Tset : Set ℝ)
    (H : ℝ) (p : HorizPoint) :
    normMaxRunup η Tset H p = maxFreeSurfaceRunup η Tset p / (2 * H) := by rfl

/-- Time-independent free-surface elevation variation
$\eta_v(p) = \sup_{t \in T} \eta(p, t) - \inf_{t \in T} \eta(p, t)$. -/
def freeSurfaceVariation (η : HorizPoint × ℝ → ℝ) (Tset : Set ℝ) (p : HorizPoint) : ℝ :=
  sSup ((fun t ↦ η (p, t)) '' Tset) - sInf ((fun t ↦ η (p, t)) '' Tset)

/-- Defining formula for `freeSurfaceVariation`. -/
theorem freeSurfaceVariation_def (η : HorizPoint × ℝ → ℝ) (Tset : Set ℝ) (p : HorizPoint) :
    freeSurfaceVariation η Tset p =
      sSup ((fun t ↦ η (p, t)) '' Tset) - sInf ((fun t ↦ η (p, t)) '' Tset) := by rfl

/-- Pointwise evaluation of `freeSurfaceVariation`. -/
@[simp, grind =] theorem freeSurfaceVariation_apply (η : HorizPoint × ℝ → ℝ) (Tset : Set ℝ)
    (p : HorizPoint) :
    freeSurfaceVariation η Tset p =
      sSup ((fun t ↦ η (p, t)) '' Tset) - sInf ((fun t ↦ η (p, t)) '' Tset) := by rfl

/-- Non-dimensional free-surface elevation variation $\eta_v(p) / H$. -/
def normFreeSurfaceVariation (η : HorizPoint × ℝ → ℝ) (Tset : Set ℝ) (H : ℝ)
    (p : HorizPoint) : ℝ :=
  freeSurfaceVariation η Tset p / H

/-- Defining formula for `normFreeSurfaceVariation`. -/
theorem normFreeSurfaceVariation_def (η : HorizPoint × ℝ → ℝ) (Tset : Set ℝ) (H : ℝ)
    (p : HorizPoint) :
    normFreeSurfaceVariation η Tset H p = freeSurfaceVariation η Tset p / H := by rfl

/-- Pointwise evaluation of `normFreeSurfaceVariation`. -/
@[simp, grind =] theorem normFreeSurfaceVariation_apply (η : HorizPoint × ℝ → ℝ)
    (Tset : Set ℝ) (H : ℝ) (p : HorizPoint) :
    normFreeSurfaceVariation η Tset H p = freeSurfaceVariation η Tset p / H := by rfl

/-- Non-negativity of `freeSurfaceVariation` when $T$ is nonempty and $\eta(p, \cdot)$ is bounded
below and above on $T$. -/
theorem freeSurfaceVariation_nonneg {η : HorizPoint × ℝ → ℝ} {Tset : Set ℝ} {p : HorizPoint}
    (hT : Tset.Nonempty)
    (hlo : BddBelow ((fun t ↦ η (p, t)) '' Tset))
    (hhi : BddAbove ((fun t ↦ η (p, t)) '' Tset)) :
    0 ≤ freeSurfaceVariation η Tset p :=
  sub_nonneg.mpr (csInf_le_csSup (hT.image _) hlo hhi)

private lemma sSup_image_add_const {S : Set ℝ} (hS : S.Nonempty) (hhi : BddAbove S) (c : ℝ) :
    sSup ((fun x ↦ x + c) '' S) = sSup S + c := by
  apply le_antisymm
  · refine csSup_le (hS.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact add_le_add_left (le_csSup hhi hx) c
  · rw [← le_sub_iff_add_le]
    refine csSup_le hS fun x hx ↦ ?_
    rw [le_sub_iff_add_le]
    refine le_csSup ?_ (mem_image_of_mem _ hx)
    rcases hhi with ⟨M, hM⟩
    refine ⟨M + c, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact add_le_add_left (hM hy) c

private lemma sInf_image_add_const {S : Set ℝ} (hS : S.Nonempty) (hlo : BddBelow S) (c : ℝ) :
    sInf ((fun x ↦ x + c) '' S) = sInf S + c := by
  apply le_antisymm
  · rw [← sub_le_iff_le_add]
    refine le_csInf hS fun x hx ↦ ?_
    rw [sub_le_iff_le_add]
    refine csInf_le ?_ (mem_image_of_mem _ hx)
    rcases hlo with ⟨m, hm⟩
    refine ⟨m + c, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact add_le_add_left (hm hy) c
  · refine le_csInf (hS.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact add_le_add_left (csInf_le hlo hx) c

/-- Vertical datum shift invariance: $\eta_v(\eta + c) = \eta_v(\eta)$. -/
theorem freeSurfaceVariation_add_const {η : HorizPoint × ℝ → ℝ} {Tset : Set ℝ} {p : HorizPoint}
    (hT : Tset.Nonempty)
    (hlo : BddBelow ((fun t ↦ η (p, t)) '' Tset))
    (hhi : BddAbove ((fun t ↦ η (p, t)) '' Tset)) (c : ℝ) :
    freeSurfaceVariation (fun pt ↦ η pt + c) Tset p = freeSurfaceVariation η Tset p := by
  have himg : ((fun t ↦ η (p, t) + c) '' Tset) =
      (fun x ↦ x + c) '' ((fun t ↦ η (p, t)) '' Tset) := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨η (p, t), ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
  rw [freeSurfaceVariation_apply, freeSurfaceVariation_apply, himg,
    sSup_image_add_const (hT.image _) hhi c, sInf_image_add_const (hT.image _) hlo c]
  ring

private lemma sSup_image_mul_of_pos {S : Set ℝ} (hS : S.Nonempty) (hhi : BddAbove S)
    {c : ℝ} (hc : 0 < c) :
    sSup ((fun x ↦ c * x) '' S) = c * sSup S := by
  apply le_antisymm
  · refine csSup_le (hS.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hhi hx) hc.le
  · have hbdd : BddAbove ((fun x ↦ c * x) '' S) := by
      rcases hhi with ⟨M, hM⟩
      refine ⟨c * M, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (hM hy) hc.le
    have hdiv : sSup S ≤ sSup ((fun x ↦ c * x) '' S) / c := by
      refine csSup_le hS fun x hx ↦ ?_
      rw [le_div_iff₀' hc]
      exact le_csSup hbdd (mem_image_of_mem _ hx)
    exact (le_div_iff₀' hc).mp hdiv

private lemma sInf_image_mul_of_pos {S : Set ℝ} (hS : S.Nonempty) (hlo : BddBelow S)
    {c : ℝ} (hc : 0 < c) :
    sInf ((fun x ↦ c * x) '' S) = c * sInf S := by
  apply le_antisymm
  · have hbdd : BddBelow ((fun x ↦ c * x) '' S) := by
      rcases hlo with ⟨m, hm⟩
      refine ⟨c * m, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (hm hy) hc.le
    have hdiv : sInf ((fun x ↦ c * x) '' S) / c ≤ sInf S := by
      refine le_csInf hS fun x hx ↦ ?_
      rw [div_le_iff₀' hc]
      exact csInf_le hbdd (mem_image_of_mem _ hx)
    exact (div_le_iff₀' hc).mp hdiv
  · refine le_csInf (hS.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (csInf_le hlo hx) hc.le

private lemma sSup_image_mul_of_neg {S : Set ℝ} (hS : S.Nonempty) (hlo : BddBelow S)
    {c : ℝ} (hc : c < 0) :
    sSup ((fun x ↦ c * x) '' S) = c * sInf S := by
  apply le_antisymm
  · refine csSup_le (hS.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonpos_left (csInf_le hlo hx) hc.le
  · have hbdd : BddAbove ((fun x ↦ c * x) '' S) := by
      rcases hlo with ⟨m, hm⟩
      refine ⟨c * m, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonpos_left (hm hy) hc.le
    have hdiv : sSup ((fun x ↦ c * x) '' S) / c ≤ sInf S := by
      refine le_csInf hS fun x hx ↦ ?_
      rw [div_le_iff_of_neg hc, mul_comm]
      exact le_csSup hbdd (mem_image_of_mem _ hx)
    have h1 := (div_le_iff_of_neg hc).mp hdiv
    linarith

private lemma sInf_image_mul_of_neg {S : Set ℝ} (hS : S.Nonempty) (hhi : BddAbove S)
    {c : ℝ} (hc : c < 0) :
    sInf ((fun x ↦ c * x) '' S) = c * sSup S := by
  apply le_antisymm
  · have hbdd : BddBelow ((fun x ↦ c * x) '' S) := by
      rcases hhi with ⟨M, hM⟩
      refine ⟨c * M, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact mul_le_mul_of_nonpos_left (hM hy) hc.le
    have hdiv : sSup S ≤ sInf ((fun x ↦ c * x) '' S) / c := by
      refine csSup_le hS fun x hx ↦ ?_
      rw [le_div_iff_of_neg hc, mul_comm]
      exact csInf_le hbdd (mem_image_of_mem _ hx)
    have h1 := (le_div_iff_of_neg hc).mp hdiv
    linarith
  · refine le_csInf (hS.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonpos_left (le_csSup hhi hx) hc.le

/-- Absolute homogeneity of `freeSurfaceVariation`: $\eta_v(c \eta) = |c| \eta_v(\eta)$. -/
theorem freeSurfaceVariation_const_mul {η : HorizPoint × ℝ → ℝ} {Tset : Set ℝ} {p : HorizPoint}
    (hT : Tset.Nonempty)
    (hlo : BddBelow ((fun t ↦ η (p, t)) '' Tset))
    (hhi : BddAbove ((fun t ↦ η (p, t)) '' Tset)) (c : ℝ) :
    freeSurfaceVariation (fun pt ↦ c * η pt) Tset p = |c| * freeSurfaceVariation η Tset p := by
  have himg : ((fun t ↦ c * η (p, t)) '' Tset) =
      (fun x ↦ c * x) '' ((fun t ↦ η (p, t)) '' Tset) := by
    ext y; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨η (p, t), ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
  rw [freeSurfaceVariation_apply, freeSurfaceVariation_apply, himg]
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · rw [sSup_image_mul_of_neg (hT.image _) hlo hc_neg,
      sInf_image_mul_of_neg (hT.image _) hhi hc_neg, abs_of_neg hc_neg]
    ring
  · have himg0 : ((fun x : ℝ ↦ (0 : ℝ) * x) '' ((fun t ↦ η (p, t)) '' Tset)) = {0} := by
      ext y; constructor
      · rintro ⟨x, _, rfl⟩; simp
      · rintro rfl; rcases hT.image (fun t ↦ η (p, t)) with ⟨x, hx⟩; exact ⟨x, hx, by simp⟩
    rw [himg0, csSup_singleton, csInf_singleton, abs_zero]; ring
  · rw [sSup_image_mul_of_pos (hT.image _) hhi hc_pos,
      sInf_image_mul_of_pos (hT.image _) hlo hc_pos, abs_of_pos hc_pos]
    ring

private lemma exists_airyEta_eq_amp {A : ℝ} (kVec : HorizPoint) {freq : ℝ} (hω : 0 < freq)
    (p : HorizPoint) :
    ∃ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi / freq), airyEta A kVec freq (p, t) = A := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  let θ := ⟪kVec, p⟫
  let m : ℤ := ⌊θ / (2 * Real.pi)⌋
  have hm_le : (m : ℝ) * (2 * Real.pi) ≤ θ := by
    have h1 : (m : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    exact (le_div_iff₀ h2pi).mp h1
  have hm_gt : θ - 2 * Real.pi < (m : ℝ) * (2 * Real.pi) := by
    have h1 : θ / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : θ < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp h1
    linarith
  refine ⟨(θ - (m : ℝ) * (2 * Real.pi)) / freq, ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (sub_nonneg.mpr hm_le) hω.le
  · exact div_le_div_of_nonneg_right (by linarith) hω.le
  · rw [airyEta_apply]
    have hphase : ⟪kVec, p⟫ - freq * ((θ - (m : ℝ) * (2 * Real.pi)) / freq) =
        (m : ℝ) * (2 * Real.pi) := by
      dsimp only [θ]; field_simp [hω.ne']; ring
    rw [hphase, Real.cos_int_mul_two_pi, mul_one]

private lemma exists_airyEta_eq_neg_amp {A : ℝ} (kVec : HorizPoint) {freq : ℝ} (hω : 0 < freq)
    (p : HorizPoint) :
    ∃ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi / freq), airyEta A kVec freq (p, t) = -A := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  let θ := ⟪kVec, p⟫
  let m : ℤ := ⌊(θ - Real.pi) / (2 * Real.pi)⌋
  have hm_le : (m : ℝ) * (2 * Real.pi) + Real.pi ≤ θ := by
    have h1 : (m : ℝ) ≤ (θ - Real.pi) / (2 * Real.pi) := Int.floor_le _
    linarith [(le_div_iff₀ h2pi).mp h1]
  have hm_gt : θ - 2 * Real.pi < (m : ℝ) * (2 * Real.pi) + Real.pi := by
    have h1 : (θ - Real.pi) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : θ - Real.pi < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp h1
    linarith
  refine ⟨(θ - ((m : ℝ) * (2 * Real.pi) + Real.pi)) / freq, ⟨?_, ?_⟩, ?_⟩
  · exact div_nonneg (sub_nonneg.mpr hm_le) hω.le
  · exact div_le_div_of_nonneg_right (by linarith) hω.le
  · rw [airyEta_apply]
    have hphase : ⟪kVec, p⟫ - freq * ((θ - ((m : ℝ) * (2 * Real.pi) + Real.pi)) / freq) =
        Real.pi + (m : ℝ) * (2 * Real.pi) := by
      dsimp only [θ]; field_simp [hω.ne']; ring
    rw [hphase, Real.cos_add_int_mul_two_pi, Real.cos_pi, mul_neg_one]

/-- Exact maximum run-up of a progressive Airy wave over one wave period $T = 2\pi / \omega$:
$\eta_m(p) = A$. -/
theorem maxFreeSurfaceRunup_airyEta {A freq : ℝ} (hA : 0 < A) (hω : 0 < freq)
    (kVec p : HorizPoint) :
    maxFreeSurfaceRunup (airyEta A kVec freq) (Set.Icc 0 (2 * Real.pi / freq)) p = A := by
  rcases exists_airyEta_eq_amp kVec hω p with ⟨t₀, ht₀, hval₀⟩
  rw [maxFreeSurfaceRunup_apply]
  apply le_antisymm
  · refine csSup_le ⟨airyEta A kVec freq (p, t₀), mem_image_of_mem _ ht₀⟩ ?_
    rintro _ ⟨t, _, rfl⟩
    dsimp only
    rw [airyEta_apply]
    exact mul_le_of_le_one_right hA.le (Real.cos_le_one _)
  · refine le_csSup ⟨A, ?_⟩ ⟨t₀, ht₀, hval₀⟩
    rintro _ ⟨t, _, rfl⟩
    dsimp only
    rw [airyEta_apply]
    exact mul_le_of_le_one_right hA.le (Real.cos_le_one _)

/-- Exact free-surface elevation variation of a progressive Airy wave over one wave period:
$\eta_v(p) = 2 A$. -/
theorem freeSurfaceVariation_airyEta {A freq : ℝ} (hA : 0 < A) (hω : 0 < freq)
    (kVec p : HorizPoint) :
    freeSurfaceVariation (airyEta A kVec freq) (Set.Icc 0 (2 * Real.pi / freq)) p = 2 * A := by
  rcases exists_airyEta_eq_neg_amp kVec hω p with ⟨t₁, ht₁, hval₁⟩
  have hinf : sInf ((fun t ↦ airyEta A kVec freq (p, t)) '' Set.Icc 0 (2 * Real.pi / freq)) =
      -A := by
    apply le_antisymm
    · refine csInf_le ⟨-A, ?_⟩ ⟨t₁, ht₁, hval₁⟩
      rintro _ ⟨t, _, rfl⟩
      dsimp only
      rw [airyEta_apply]
      nlinarith [Real.neg_one_le_cos (⟪kVec, p⟫ - freq * t)]
    · refine le_csInf ⟨airyEta A kVec freq (p, t₁), mem_image_of_mem _ ht₁⟩ ?_
      rintro _ ⟨t, _, rfl⟩
      dsimp only
      rw [airyEta_apply]
      nlinarith [Real.neg_one_le_cos (⟪kVec, p⟫ - freq * t)]
  rw [freeSurfaceVariation_apply, ← maxFreeSurfaceRunup_apply,
    maxFreeSurfaceRunup_airyEta hA hω kVec p, hinf]
  ring

/-- Normalized free-surface variation $\eta_v(p) / H = 1$ for a progressive Airy wave of wave
height $H = 2 A$. -/
theorem normFreeSurfaceVariation_airyEta {A freq : ℝ} (hA : 0 < A) (hω : 0 < freq)
    (kVec p : HorizPoint) :
    normFreeSurfaceVariation (airyEta A kVec freq)
      (Set.Icc 0 (2 * Real.pi / freq)) (2 * A) p = 1 := by
  rw [normFreeSurfaceVariation_apply, freeSurfaceVariation_airyEta hA hω kVec p]
  exact div_self (mul_ne_zero two_ne_zero hA.ne')

/-- $n$-th Fourier cosine harmonic coefficient
$a_n = \frac{2}{T} \int_0^T s(t) \cos(2\pi n t / T)\,dt$. -/
def harmonicCosCoeff (T : ℝ) (n : ℕ) (s : ℝ → ℝ) : ℝ :=
  (2 / T) * ∫ t in (0 : ℝ)..T, s t * Real.cos (2 * Real.pi * n * t / T)

/-- Defining formula for `harmonicCosCoeff`. -/
theorem harmonicCosCoeff_def (T : ℝ) (n : ℕ) (s : ℝ → ℝ) :
    harmonicCosCoeff T n s =
      (2 / T) * ∫ t in (0 : ℝ)..T, s t * Real.cos (2 * Real.pi * n * t / T) := by rfl

/-- Pointwise evaluation of `harmonicCosCoeff`. -/
@[simp, grind =] theorem harmonicCosCoeff_apply (T : ℝ) (n : ℕ) (s : ℝ → ℝ) :
    harmonicCosCoeff T n s =
      (2 / T) * ∫ t in (0 : ℝ)..T, s t * Real.cos (2 * Real.pi * n * t / T) := by rfl

/-- $n$-th Fourier sine harmonic coefficient
$b_n = \frac{2}{T} \int_0^T s(t) \sin(2\pi n t / T)\,dt$. -/
def harmonicSinCoeff (T : ℝ) (n : ℕ) (s : ℝ → ℝ) : ℝ :=
  (2 / T) * ∫ t in (0 : ℝ)..T, s t * Real.sin (2 * Real.pi * n * t / T)

/-- Defining formula for `harmonicSinCoeff`. -/
theorem harmonicSinCoeff_def (T : ℝ) (n : ℕ) (s : ℝ → ℝ) :
    harmonicSinCoeff T n s =
      (2 / T) * ∫ t in (0 : ℝ)..T, s t * Real.sin (2 * Real.pi * n * t / T) := by rfl

/-- Pointwise evaluation of `harmonicSinCoeff`. -/
@[simp, grind =] theorem harmonicSinCoeff_apply (T : ℝ) (n : ℕ) (s : ℝ → ℝ) :
    harmonicSinCoeff T n s =
      (2 / T) * ∫ t in (0 : ℝ)..T, s t * Real.sin (2 * Real.pi * n * t / T) := by rfl

/-- $n$-th harmonic amplitude $A_n = \sqrt{a_n^2 + b_n^2}$. -/
def harmonicAmplitude (T : ℝ) (n : ℕ) (s : ℝ → ℝ) : ℝ :=
  Real.sqrt (harmonicCosCoeff T n s ^ 2 + harmonicSinCoeff T n s ^ 2)

/-- Defining formula for `harmonicAmplitude`. -/
theorem harmonicAmplitude_def (T : ℝ) (n : ℕ) (s : ℝ → ℝ) :
    harmonicAmplitude T n s =
      Real.sqrt (harmonicCosCoeff T n s ^ 2 + harmonicSinCoeff T n s ^ 2) := by rfl

/-- Pointwise evaluation of `harmonicAmplitude`. -/
@[simp, grind =] theorem harmonicAmplitude_apply (T : ℝ) (n : ℕ) (s : ℝ → ℝ) :
    harmonicAmplitude T n s =
      Real.sqrt (harmonicCosCoeff T n s ^ 2 + harmonicSinCoeff T n s ^ 2) := by rfl

/-- $N$-mode harmonic Fourier reconstruction
$\hat{s}_N(t) = a_0 + \sum_{n=1}^N \bigl(a_n \cos(2\pi n t / T) + b_n \sin(2\pi n t / T)\bigr)$. -/
def harmonicReconstruction (T : ℝ) (N : ℕ) (a0 : ℝ) (s : ℝ → ℝ) (t : ℝ) : ℝ :=
  a0 + ∑ n ∈ Finset.Icc 1 N,
    (harmonicCosCoeff T n s * Real.cos (2 * Real.pi * n * t / T) +
      harmonicSinCoeff T n s * Real.sin (2 * Real.pi * n * t / T))

/-- Defining formula for `harmonicReconstruction`. -/
theorem harmonicReconstruction_def (T : ℝ) (N : ℕ) (a0 : ℝ) (s : ℝ → ℝ) :
    harmonicReconstruction T N a0 s = fun t ↦ a0 + ∑ n ∈ Finset.Icc 1 N,
      (harmonicCosCoeff T n s * Real.cos (2 * Real.pi * n * t / T) +
        harmonicSinCoeff T n s * Real.sin (2 * Real.pi * n * t / T)) := by rfl

/-- Pointwise evaluation of `harmonicReconstruction`. -/
@[simp, grind =] theorem harmonicReconstruction_apply (T : ℝ) (N : ℕ) (a0 : ℝ)
    (s : ℝ → ℝ) (t : ℝ) :
    harmonicReconstruction T N a0 s t = a0 + ∑ n ∈ Finset.Icc 1 N,
      (harmonicCosCoeff T n s * Real.cos (2 * Real.pi * n * t / T) +
        harmonicSinCoeff T n s * Real.sin (2 * Real.pi * n * t / T)) := by rfl

private lemma intervalIntegral_cos_int_two_pi_div {T : ℝ} (hT : T ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..T, Real.cos (2 * Real.pi * (k : ℝ) * t / T) = 0 := by
  let ω : ℝ := 2 * Real.pi * (k : ℝ) / T
  have hω : ω ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)) hT
  have hfun : (fun t : ℝ ↦ Real.cos (2 * Real.pi * (k : ℝ) * t / T)) =
      fun t ↦ Real.cos (ω * t) := by
    ext t; dsimp only [ω]; ring_nf
  rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ Real.sin (ω * t) / ω) (f' := fun t ↦ Real.cos (ω * t))
    (fun t _ ↦ (((Real.hasDerivAt_sin (ω * t)).comp t
      ((hasDerivAt_id t).const_mul ω)).div_const ω).congr_deriv (by field_simp))
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
  have hT_arg : ω * T = ((2 * k : ℤ) : ℝ) * Real.pi := by
    dsimp only [ω]; field_simp [hT]; push_cast; ring
  rw [hT_arg, Real.sin_int_mul_pi, mul_zero, Real.sin_zero]; ring

private lemma intervalIntegral_sin_int_two_pi_div {T : ℝ} (hT : T ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..T, Real.sin (2 * Real.pi * (k : ℝ) * t / T) = 0 := by
  let ω : ℝ := 2 * Real.pi * (k : ℝ) / T
  have hω : ω ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)) hT
  have hfun : (fun t : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * t / T)) =
      fun t ↦ Real.sin (ω * t) := by
    ext t; dsimp only [ω]; ring_nf
  rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ -Real.cos (ω * t) / ω) (f' := fun t ↦ Real.sin (ω * t))
    (fun t _ ↦ ((((Real.hasDerivAt_cos (ω * t)).comp t
      ((hasDerivAt_id t).const_mul ω)).neg).div_const ω).congr_deriv (by field_simp))
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
  have hT_arg : ω * T = (0 : ℝ) + (k : ℝ) * (2 * Real.pi) := by
    dsimp only [ω]; field_simp [hT]; ring
  rw [hT_arg, Real.cos_add_int_mul_two_pi, mul_zero, Real.cos_zero]; ring

/-- Exact extraction of the $m$-th cosine harmonic amplitude ($1 \le m$, $0 < T$):
`harmonicCosCoeff T m (fun t ↦ A * Real.cos (2 * Real.pi * m * t / T)) = A`. -/
theorem harmonicCosCoeff_cos_same {T A : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m) :
    harmonicCosCoeff T m (fun t ↦ A * Real.cos (2 * Real.pi * m * t / T)) = A := by
  have hsplit : (fun t : ℝ ↦ (A * Real.cos (2 * Real.pi * m * t / T)) *
        Real.cos (2 * Real.pi * m * t / T)) =
      fun t ↦ (A / 2) * (1 + Real.cos (2 * Real.pi * (((2 * m : ℤ) : ℤ) : ℝ) * t / T)) := by
    ext t
    have hprod : Real.cos (2 * Real.pi * m * t / T) * Real.cos (2 * Real.pi * m * t / T) =
        (1 + Real.cos (2 * Real.pi * (((2 * m : ℤ) : ℤ) : ℝ) * t / T)) / 2 := by
      have h2 : 2 * Real.pi * (((2 * m : ℤ) : ℤ) : ℝ) * t / T =
          2 * (2 * Real.pi * m * t / T) := by push_cast; ring
      rw [h2, Real.cos_two_mul]; ring
    calc
      (A * Real.cos (2 * Real.pi * m * t / T)) * Real.cos (2 * Real.pi * m * t / T)
          = A * (Real.cos (2 * Real.pi * m * t / T) * Real.cos (2 * Real.pi * m * t / T)) := by ring
      _ = (A / 2) * (1 + Real.cos (2 * Real.pi * (((2 * m : ℤ) : ℤ) : ℝ) * t / T)) := by
        rw [hprod]; ring
  have hk_ne : (2 * m : ℤ) ≠ 0 := by omega
  have hcont : Continuous (fun t : ℝ ↦
      Real.cos (2 * Real.pi * (((2 * m : ℤ) : ℤ) : ℝ) * t / T)) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const T)
  rw [harmonicCosCoeff_apply, hsplit, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hcont.intervalIntegrable 0 T),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral_cos_int_two_pi_div hT.ne' hk_ne]
  field_simp [hT.ne']; ring

/-- Vanishing of the $m$-th sine coefficient on a pure $m$-th cosine harmonic ($1 \le m$, $0 < T$).
-/
theorem harmonicSinCoeff_cos_same {T A : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m) :
    harmonicSinCoeff T m (fun t ↦ A * Real.cos (2 * Real.pi * m * t / T)) = 0 := by
  have hsplit : (fun t : ℝ ↦ (A * Real.cos (2 * Real.pi * m * t / T)) *
        Real.sin (2 * Real.pi * m * t / T)) =
      fun t ↦ (A / 2) * Real.sin (2 * Real.pi * (((2 * m : ℤ) : ℤ) : ℝ) * t / T) := by
    ext t
    have h2 : 2 * Real.pi * (((2 * m : ℤ) : ℤ) : ℝ) * t / T =
        2 * (2 * Real.pi * m * t / T) := by push_cast; ring
    rw [h2, Real.sin_two_mul]; ring
  have hk_ne : (2 * m : ℤ) ≠ 0 := by omega
  rw [harmonicSinCoeff_apply, hsplit, intervalIntegral.integral_const_mul,
    intervalIntegral_sin_int_two_pi_div hT.ne' hk_ne]
  ring

/-- Orthogonality of distinct cosine modes ($n \neq m$, $1 \le m$, $1 \le n$, $0 < T$):
`harmonicCosCoeff T n (fun t ↦ A * Real.cos (2 * Real.pi * m * t / T)) = 0`. -/
theorem harmonicCosCoeff_cos_of_ne {T A : ℝ} (hT : 0 < T) {m n : ℕ}
    (_hm : 1 ≤ m) (_hn : 1 ≤ n) (hne : n ≠ m) :
    harmonicCosCoeff T n (fun t ↦ A * Real.cos (2 * Real.pi * m * t / T)) = 0 := by
  have hsplit : (fun t : ℝ ↦ (A * Real.cos (2 * Real.pi * m * t / T)) *
        Real.cos (2 * Real.pi * n * t / T)) =
      fun t ↦ (A / 2) * (Real.cos (2 * Real.pi * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t / T) +
        Real.cos (2 * Real.pi * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t / T)) := by
    ext t
    have hsub : 2 * Real.pi * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t / T =
        2 * Real.pi * m * t / T - 2 * Real.pi * n * t / T := by push_cast; ring
    have hadd : 2 * Real.pi * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t / T =
        2 * Real.pi * m * t / T + 2 * Real.pi * n * t / T := by push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]; ring
  have hk1 : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
  have hk2 : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
  have hc1 : Continuous (fun t : ℝ ↦
      Real.cos (2 * Real.pi * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t / T)) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const T)
  have hc2 : Continuous (fun t : ℝ ↦
      Real.cos (2 * Real.pi * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t / T)) :=
    Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const T)
  rw [harmonicCosCoeff_apply, hsplit, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hc1.intervalIntegrable 0 T) (hc2.intervalIntegrable 0 T),
    intervalIntegral_cos_int_two_pi_div hT.ne' hk1,
    intervalIntegral_cos_int_two_pi_div hT.ne' hk2]
  ring

/-- Orthogonality of cosine and sine modes for $n \neq m$ ($1 \le m$, $1 \le n$, $0 < T$):
`harmonicSinCoeff T n (fun t ↦ A * Real.cos (2 * Real.pi * m * t / T)) = 0`. -/
theorem harmonicSinCoeff_cos_of_ne {T A : ℝ} (hT : 0 < T) {m n : ℕ}
    (_hm : 1 ≤ m) (_hn : 1 ≤ n) (hne : n ≠ m) :
    harmonicSinCoeff T n (fun t ↦ A * Real.cos (2 * Real.pi * m * t / T)) = 0 := by
  have hsplit : (fun t : ℝ ↦ (A * Real.cos (2 * Real.pi * m * t / T)) *
        Real.sin (2 * Real.pi * n * t / T)) =
      fun t ↦ (A / 2) * (Real.sin (2 * Real.pi * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t / T) -
        Real.sin (2 * Real.pi * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t / T)) := by
    ext t
    have hadd : 2 * Real.pi * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t / T =
        2 * Real.pi * m * t / T + 2 * Real.pi * n * t / T := by push_cast; ring
    have hsub : 2 * Real.pi * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t / T =
        2 * Real.pi * m * t / T - 2 * Real.pi * n * t / T := by push_cast; ring
    rw [hadd, hsub, Real.sin_add, Real.sin_sub]; ring
  have hk1 : (m : ℤ) + (n : ℤ) ≠ 0 := by omega
  have hk2 : (m : ℤ) - (n : ℤ) ≠ 0 := by omega
  have hs1 : Continuous (fun t : ℝ ↦
      Real.sin (2 * Real.pi * (((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t / T)) :=
    Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const T)
  have hs2 : Continuous (fun t : ℝ ↦
      Real.sin (2 * Real.pi * (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t / T)) :=
    Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const T)
  rw [harmonicSinCoeff_apply, hsplit, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hs1.intervalIntegrable 0 T) (hs2.intervalIntegrable 0 T),
    intervalIntegral_sin_int_two_pi_div hT.ne' hk1,
    intervalIntegral_sin_int_two_pi_div hT.ne' hk2]
  ring

/-- Exact $m$-th harmonic amplitude $A_m = |A|$ of a pure $m$-th cosine mode ($1 \le m$, $0 < T$).
-/
theorem harmonicAmplitude_cos_same {T A : ℝ} (hT : 0 < T) {m : ℕ} (hm : 1 ≤ m) :
    harmonicAmplitude T m (fun t ↦ A * Real.cos (2 * Real.pi * m * t / T)) = |A| := by
  rw [harmonicAmplitude_apply, harmonicCosCoeff_cos_same hT hm,
    harmonicSinCoeff_cos_same hT hm]
  simp [Real.sqrt_sq_eq_abs]

/-- Exact $N$-mode harmonic reconstruction of a pure $m$-th cosine mode ($1 \le m \le N$, $0 < T$).
-/
theorem harmonicReconstruction_cos_eq {T A : ℝ} (hT : 0 < T) {m N : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) (t : ℝ) :
    harmonicReconstruction T N 0 (fun τ ↦ A * Real.cos (2 * Real.pi * m * τ / T)) t =
      A * Real.cos (2 * Real.pi * m * t / T) := by
  rw [harmonicReconstruction_apply, zero_add,
    Finset.sum_eq_single m
      (fun n hn hne ↦ by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [harmonicCosCoeff_cos_of_ne hT hm hn1 hne,
          harmonicSinCoeff_cos_of_ne hT hm hn1 hne]; ring)
      (fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨hm, hmN⟩)).elim),
    harmonicCosCoeff_cos_same hT hm, harmonicSinCoeff_cos_same hT hm]
  ring

/-- Beji–Battjes submerged bar bathymetry $h(x)$: $h = 0.4\,\mathrm{m}$ for $x \le 6$ and
$x \ge 17$, $1{:}20$ incline on $[6, 12]$, flat crest $h = 0.1\,\mathrm{m}$ on $[12, 14]$, and
$1{:}10$ decline on $[14, 17]$. -/
def submergedBarDepth (x : ℝ) : ℝ :=
  max (0.1 : ℝ) (min (0.4 : ℝ) (max (0.4 - (x - 6) / 20) (0.1 + (x - 14) / 10)))

/-- Defining formula for `submergedBarDepth`. -/
theorem submergedBarDepth_def (x : ℝ) :
    submergedBarDepth x =
      max (0.1 : ℝ) (min (0.4 : ℝ) (max (0.4 - (x - 6) / 20) (0.1 + (x - 14) / 10))) := by rfl

/-- Pointwise evaluation of `submergedBarDepth`. -/
@[simp, grind =] theorem submergedBarDepth_apply (x : ℝ) :
    submergedBarDepth x =
      max (0.1 : ℝ) (min (0.4 : ℝ) (max (0.4 - (x - 6) / 20) (0.1 + (x - 14) / 10))) := by rfl

/-- Continuity of `submergedBarDepth` on $\mathbb{R}$. -/
theorem continuous_submergedBarDepth : Continuous submergedBarDepth :=
  continuous_const.max (continuous_const.min
    ((continuous_const.sub ((continuous_id.sub continuous_const).div_const 20)).max
      (continuous_const.add ((continuous_id.sub continuous_const).div_const 10))))

/-- Global water-depth bounds $0.1 \le h(x) \le 0.4$ across the submerged bar flume. -/
theorem submergedBarDepth_mem_Icc (x : ℝ) : submergedBarDepth x ∈ Set.Icc (0.1 : ℝ) 0.4 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Upstream flat depth $h(x) = 0.4$ for $x \le 6$. -/
theorem submergedBarDepth_of_le_six {x : ℝ} (hx : x ≤ 6) : submergedBarDepth x = 0.4 := by
  rw [submergedBarDepth_apply]
  have h1 : 0.4 ≤ 0.4 - (x - 6) / 20 := by linarith
  have h2 : 0.4 ≤ max (0.4 - (x - 6) / 20) (0.1 + (x - 14) / 10) := h1.trans (le_max_left _ _)
  rw [min_eq_left h2, max_eq_right (by norm_num)]

/-- $1{:}20$ upslope profile $h(x) = 0.4 - (x - 6) / 20$ on $[6, 12]$. -/
theorem submergedBarDepth_of_mem_Icc_six_twelve {x : ℝ} (hx : x ∈ Set.Icc (6 : ℝ) 12) :
    submergedBarDepth x = 0.4 - (x - 6) / 20 := by
  rcases hx with ⟨hx6, hx12⟩
  rw [submergedBarDepth_apply]
  have h1 : 0.1 + (x - 14) / 10 ≤ 0.4 - (x - 6) / 20 := by linarith
  have h2 : 0.4 - (x - 6) / 20 ≤ 0.4 := by linarith
  have h3 : 0.1 ≤ 0.4 - (x - 6) / 20 := by linarith
  rw [max_eq_left h1, min_eq_right h2, max_eq_right h3]

/-- Flat bar-crest depth $h(x) = 0.1$ on $[12, 14]$. -/
theorem submergedBarDepth_of_mem_Icc_twelve_fourteen {x : ℝ} (hx : x ∈ Set.Icc (12 : ℝ) 14) :
    submergedBarDepth x = 0.1 := by
  rcases hx with ⟨hx12, hx14⟩
  rw [submergedBarDepth_apply]
  have h1 : 0.4 - (x - 6) / 20 ≤ 0.1 := by linarith
  have h2 : 0.1 + (x - 14) / 10 ≤ 0.1 := by linarith
  have h3 : max (0.4 - (x - 6) / 20) (0.1 + (x - 14) / 10) ≤ 0.1 := max_le h1 h2
  rw [min_eq_right (h3.trans (by norm_num)), max_eq_left h3]

/-- $1{:}10$ downslope profile $h(x) = 0.1 + (x - 14) / 10$ on $[14, 17]$. -/
theorem submergedBarDepth_of_mem_Icc_fourteen_seventeen {x : ℝ}
    (hx : x ∈ Set.Icc (14 : ℝ) 17) :
    submergedBarDepth x = 0.1 + (x - 14) / 10 := by
  rcases hx with ⟨hx14, hx17⟩
  rw [submergedBarDepth_apply]
  have h1 : 0.4 - (x - 6) / 20 ≤ 0.1 + (x - 14) / 10 := by linarith
  have h2 : 0.1 + (x - 14) / 10 ≤ 0.4 := by linarith
  have h3 : 0.1 ≤ 0.1 + (x - 14) / 10 := by linarith
  rw [max_eq_right h1, min_eq_right h2, max_eq_right h3]

/-- Downstream flat depth $h(x) = 0.4$ for $x \ge 17$. -/
theorem submergedBarDepth_of_seventeen_le {x : ℝ} (hx : 17 ≤ x) : submergedBarDepth x = 0.4 := by
  rw [submergedBarDepth_apply]
  have h1 : 0.4 ≤ 0.1 + (x - 14) / 10 := by linarith
  have h2 : 0.4 ≤ max (0.4 - (x - 6) / 20) (0.1 + (x - 14) / 10) := h1.trans (le_max_right _ _)
  rw [min_eq_left h2, max_eq_right (by norm_num)]

/-- Horizontal exterior domain $[0, 12L] \times [0, 8L] \setminus \overline{B((6L, 0), R)}$ for the
half-domain vertical surface-piercing cylinder benchmark. -/
def cylinderExteriorHorizDomain (L R : ℝ) : Set HorizPoint :=
  { p | p 0 ∈ Set.Icc 0 (12 * L) ∧ p 1 ∈ Set.Icc 0 (8 * L) ∧
    R ^ 2 < (p 0 - 6 * L) ^ 2 + p 1 ^ 2 }

/-- Defining formula for `cylinderExteriorHorizDomain`. -/
theorem cylinderExteriorHorizDomain_def (L R : ℝ) :
    cylinderExteriorHorizDomain L R =
      { p | p 0 ∈ Set.Icc 0 (12 * L) ∧ p 1 ∈ Set.Icc 0 (8 * L) ∧
        R ^ 2 < (p 0 - 6 * L) ^ 2 + p 1 ^ 2 } := by rfl

/-- Membership characterization for `cylinderExteriorHorizDomain`. -/
@[simp, grind =] theorem mem_cylinderExteriorHorizDomain_iff {L R : ℝ} {p : HorizPoint} :
    p ∈ cylinderExteriorHorizDomain L R ↔
      p 0 ∈ Set.Icc 0 (12 * L) ∧ p 1 ∈ Set.Icc 0 (8 * L) ∧
        R ^ 2 < (p 0 - 6 * L) ^ 2 + p 1 ^ 2 := by rfl

/-- Nonemptiness of `cylinderExteriorHorizDomain L R` whenever $0 < L$ and $0 \le R < 4 L$
(covering both linear $L = 1, R = 0.5$ and nonlinear $L = 2.73, R = 0.1625$ test cases). -/
theorem cylinderExteriorHorizDomain_nonempty {L R : ℝ} (hL : 0 < L) (hR0 : 0 ≤ R)
    (hR : R < 4 * L) :
    (cylinderExteriorHorizDomain L R).Nonempty := by
  let p : HorizPoint := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![6 * L, 4 * L]
  have hp0 : p 0 = 6 * L := rfl
  have hp1 : p 1 = 4 * L := rfl
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [hp0]; exact ⟨by linarith, by linarith⟩
  · rw [hp1]; exact ⟨by linarith, by linarith⟩
  · rw [hp0, hp1]
    have hsq : R ^ 2 < (4 * L) ^ 2 := pow_lt_pow_left₀ hR hR0 two_ne_zero
    linarith

/-- Endpoint $(b \cos \beta, \pm b \sin \beta)$ of the upper (`upper = true`) or lower
(`upper = false`) arm of the V-shaped breakwater emanating from $(0, 0)$. -/
def vBreakwaterArmEndpoint (b beta : ℝ) (upper : Bool) : HorizPoint :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![b * Real.cos beta, if upper then b * Real.sin beta else -(b * Real.sin beta)]

/-- Defining formula for `vBreakwaterArmEndpoint`. -/
theorem vBreakwaterArmEndpoint_def (b beta : ℝ) (upper : Bool) :
    vBreakwaterArmEndpoint b beta upper =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![b * Real.cos beta, if upper then b * Real.sin beta else -(b * Real.sin beta)] := by
  rfl

/-- Coordinate evaluation of `vBreakwaterArmEndpoint`. -/
@[simp, grind =] theorem vBreakwaterArmEndpoint_apply (b beta : ℝ) (upper : Bool) (i : Fin 2) :
    vBreakwaterArmEndpoint b beta upper i =
      (![b * Real.cos beta, if upper then b * Real.sin beta else -(b * Real.sin beta)] :
        Fin 2 → ℝ) i := by
  simp [vBreakwaterArmEndpoint]

/-- Exact arm length $\|v_{\mathrm{UBA}}\| = \|v_{\mathrm{LBA}}\| = b$ for $0 \le b$. -/
theorem norm_vBreakwaterArmEndpoint {b : ℝ} (hb : 0 ≤ b) (beta : ℝ) (upper : Bool) :
    ‖vBreakwaterArmEndpoint b beta upper‖ = b := by
  have hsq : ‖vBreakwaterArmEndpoint b beta upper‖ ^ 2 = b ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    cases upper <;> simp only [vBreakwaterArmEndpoint_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.false_eq_true, ↓reduceIte]
    · calc
        (b * Real.cos beta) ^ 2 + (-(b * Real.sin beta)) ^ 2
            = b ^ 2 * (Real.cos beta ^ 2 + Real.sin beta ^ 2) := by ring
        _ = b ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    · calc
        (b * Real.cos beta) ^ 2 + (b * Real.sin beta) ^ 2
            = b ^ 2 * (Real.cos beta ^ 2 + Real.sin beta ^ 2) := by ring
        _ = b ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  nlinarith [norm_nonneg (vBreakwaterArmEndpoint b beta upper)]

/-- Exact internal angle $2\beta = \pi / 3$ between the upper and lower breakwater arms when
$0 < b$ and $\beta = \pi / 6$. -/
theorem angle_vBreakwaterArmEndpoint {b : ℝ} (hb : 0 < b) :
    InnerProductGeometry.angle
        (vBreakwaterArmEndpoint b (Real.pi / 6) true)
        (vBreakwaterArmEndpoint b (Real.pi / 6) false) =
      Real.pi / 3 := by
  rw [InnerProductGeometry.angle,
    norm_vBreakwaterArmEndpoint hb.le (Real.pi / 6) true,
    norm_vBreakwaterArmEndpoint hb.le (Real.pi / 6) false]
  have hinner : ⟪vBreakwaterArmEndpoint b (Real.pi / 6) true,
      vBreakwaterArmEndpoint b (Real.pi / 6) false⟫ =
      b ^ 2 * Real.cos (Real.pi / 3) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [vBreakwaterArmEndpoint_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte, Bool.false_eq_true, star_trivial]
    have hcos2 : Real.cos (Real.pi / 3) =
        Real.cos (Real.pi / 6) ^ 2 - Real.sin (Real.pi / 6) ^ 2 := by
      have harg : Real.pi / 3 = 2 * (Real.pi / 6) := by ring
      rw [harg, Real.cos_two_mul, ← Real.cos_sq_add_sin_sq (Real.pi / 6)]; ring
    rw [hcos2]; ring
  rw [hinner]
  have hdiv : b ^ 2 * Real.cos (Real.pi / 3) / (b * b) = Real.cos (Real.pi / 3) := by
    field_simp [hb.ne']
  rw [hdiv]
  exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

end Papers.arxiv_2506_09435
