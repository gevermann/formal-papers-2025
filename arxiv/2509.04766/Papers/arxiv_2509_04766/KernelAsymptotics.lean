module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Enrico Valdinoci,
   "Stability and Self-Organized Patterns in Coupled Ecohydrological--Fire Dynamics: A Model of
   Vegetation--Rainfall--Bushfire Interactions", arXiv:2509.04766 (v1),
   https://arxiv.org/abs/2509.04766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Harmonic.Polyharmonic.Pizzetti
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Appendix B: Pizzetti's Formula and Radial Kernel Asymptotics

This module formalizes Appendix B and the differential approximation of the
nonlocal radial plant-competition integral `\eqref{PROVV2}` by the iterated-Laplacian series
`\eqref{NUOVO7}` in Dipierro and Valdinoci (`arXiv:2509.04766v1`), under standard Lean axioms.

## Main declarations

* `pizzettiSurfaceCoeff`, `pizzettiSurfaceCoeff_pos`: spherical Pizzetti surface coefficients
  `C_{n,j}` (`0 < C_{n,j}`).
* `spherePizzettiRemainder`: `m`-step remainder for the unnormalized spherical surface integral
  `ρ^{n-1} ∫_{∂B_1} u(p + ρ θ) dΣ_θ`.
* `integral_toSphere_eq_pizzetti_add_remainder`, `abs_spherePizzettiRemainder_le`,
  `spherePizzettiRemainder_isBigO`: iterated spherical Pizzetti expansion and
  its `O(ρ^{n + 2N})` remainder bound as `ρ → 0⁺`.
* `kernelCoeff`, `kernelCoeff_pos`: effective iterated-Laplacian coefficients `ℓ_j ∈ (0, +∞)`
  (`\eqref{NUOVO7}`) associated with a radial competition kernel `K(y) = K₀(‖y‖)`.
* `integral_radialKernel_eq_sum_add_remainder`, `abs_radialKernel_remainder_le`: polar-coordinate
  expansion of `∫ K₀(‖y‖) v(x + y) dy` (`\eqref{PROVV2}`) and remainder bound.
* `kernelCoeff_rescaled`, `abs_radialKernel_rescaled_remainder_le`: short-range kernel rescaling
  `δ^{-n} K₀(ρ / δ)` (`0 < δ ≤ 1`), showing `ℓ_j(δ) = δ^{2j} ℓ_j` and `O(δ^{2(N+1)})` truncation
  error.
* `planarLinearHatKernel_witness`: concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- Source file: `FTuring-250804.tex` (`arXiv:2509.04766v1`).
- Equations `\eqref{PROVV2}`, `\eqref{NUOVO7}`, and Appendix B.

## Formalization Notes

None.
-/

@[expose] public section

open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology

namespace Papers.arxiv_2509_04766

/-! ### 1. Iterated Spherical Pizzetti Formula -/

section SphericalPizzetti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Spherical Pizzetti surface coefficient `C_{n,j} = |S^{n-1}| * c_{n,j}` appearing in the
unnormalized spherical integral expansion. -/
noncomputable def pizzettiSurfaceCoeff (μ : Measure E) (j : ℕ) : ℝ :=
  μ.toSphere.real Set.univ * pizzettiSphereCoeff (Module.finrank ℝ E) j

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] in
/-- Definitional unfolding of `pizzettiSurfaceCoeff`. -/
theorem pizzettiSurfaceCoeff_def (μ : Measure E) (j : ℕ) :
    pizzettiSurfaceCoeff μ j =
      μ.toSphere.real Set.univ * pizzettiSphereCoeff (Module.finrank ℝ E) j := rfl

/-- Every spherical Pizzetti surface coefficient `C_{n,j}` is strictly positive. -/
theorem pizzettiSurfaceCoeff_pos (μ : Measure E) [μ.IsAddHaarMeasure] (j : ℕ) :
    0 < pizzettiSurfaceCoeff μ j := by
  have : NeZero μ.toSphere := ⟨μ.toSphere_ne_zero⟩
  exact mul_pos MeasureTheory.measureReal_univ_pos
    (pizzettiSphereCoeff_pos Module.finrank_pos j)

/-- Unnormalized `m`-step spherical Pizzetti remainder on `∂B_ρ(p)`:
`ρ^{n - 1} * |S^{n - 1}| * (radialPizzettiOp n)^[m] (t ↦ ⨍ θ, Δ^m u(p + t θ)) ρ`. -/
noncomputable def spherePizzettiRemainder (μ : Measure E) (m : ℕ) (u : E → ℝ) (p : E) (ρ : ℝ) :
    ℝ :=
  ρ ^ (Module.finrank ℝ E - 1) * μ.toSphere.real Set.univ *
    (radialPizzettiOp (Module.finrank ℝ E))^[m]
      (fun t ↦ ⨍ θ : sphere (0 : E) 1, iteratedLaplacian m u (p + t • (θ : E)) ∂μ.toSphere) ρ

omit [BorelSpace E] [Nontrivial E] in
/-- Definitional unfolding of `spherePizzettiRemainder`. -/
theorem spherePizzettiRemainder_def (μ : Measure E) (m : ℕ) (u : E → ℝ) (p : E) (ρ : ℝ) :
    spherePizzettiRemainder μ m u p ρ =
      ρ ^ (Module.finrank ℝ E - 1) * μ.toSphere.real Set.univ *
        (radialPizzettiOp (Module.finrank ℝ E))^[m]
          (fun t ↦ ⨍ θ : sphere (0 : E) 1,
            iteratedLaplacian m u (p + t • (θ : E)) ∂μ.toSphere) ρ := rfl

private lemma continuousOn_radialPizzetti_inner_aux {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R)) :
    ContinuousOn
      (fun τ : ℝ ↦ τ ^ (1 - (n : ℤ)) * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * g ρ) (Icc 0 R) := by
  set F : ℝ → ℝ := fun τ ↦ τ ^ (1 - (n : ℤ)) * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * g ρ
  have hprod : ContinuousOn (fun ρ : ℝ ↦ ρ ^ (n - 1) * g ρ) (Icc 0 R) :=
    (continuousOn_pow _).mul hg
  have hI_cont : ContinuousOn (fun τ : ℝ ↦ ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * g ρ) (Icc 0 R) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := fun ρ : ℝ ↦ ρ ^ (n - 1) * g ρ) (a := 0) (b := R)
      (by rw [uIcc_of_le hR]; exact hprod.integrableOn_Icc)
    rwa [uIcc_of_le hR] at hprim
  intro τ hτ
  rcases hτ.1.eq_or_lt with rfl | hτpos
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, hR⟩)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    refine ⟨ε * n / (M + 1), by positivity, fun s hs hdist ↦ ?_⟩
    rw [Real.dist_eq, show F 0 = 0 by simp [F], sub_zero]
    rcases hs.1.eq_or_lt with rfl | hspos
    · simpa [F] using hε
    · have hbound : |∫ ρ in (0 : ℝ)..s, ρ ^ (n - 1) * g ρ| ≤
          ∫ ρ in (0 : ℝ)..s, ρ ^ (n - 1) * M :=
        (intervalIntegral.norm_integral_le_integral_norm hspos.le).trans <|
          intervalIntegral.integral_mono_on hspos.le
            ((hprod.norm.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hspos.le)
            (((continuous_pow _).mul continuous_const).intervalIntegrable _ _) fun ρ hρ ↦ by
              rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hρ.1 _)]
              exact mul_le_mul_of_nonneg_left (hM ρ ⟨hρ.1, hρ.2.trans hs.2⟩) (pow_nonneg hρ.1 _)
      have hpow : ∫ ρ in (0 : ℝ)..s, ρ ^ (n - 1) * M = M * s ^ n / n := by
        have hncast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
        rw [intervalIntegral.integral_mul_const, integral_pow, zero_pow (by omega), sub_zero,
          Nat.sub_add_cancel hn, hncast]; ring
      have hzpow : s ^ (1 - (n : ℤ)) * s ^ n = s := by
        rw [← zpow_natCast s n, ← zpow_add₀ hspos.ne']; simp
      have hFbound : |F s| ≤ M / n * s := by
        simp only [F, abs_mul, abs_of_nonneg (zpow_nonneg hspos.le _)]
        calc s ^ (1 - (n : ℤ)) * |∫ ρ in (0 : ℝ)..s, ρ ^ (n - 1) * g ρ|
            ≤ s ^ (1 - (n : ℤ)) * (M * s ^ n / n) := by
              rw [← hpow]; exact mul_le_mul_of_nonneg_left hbound (zpow_nonneg hspos.le _)
          _ = M / n * (s ^ (1 - (n : ℤ)) * s ^ n) := by ring
          _ = M / n * s := by rw [hzpow]
      have hs_lt : s < ε * n / (M + 1) := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hspos] at hdist; exact hdist
      calc |F s| ≤ M / n * s := hFbound
        _ ≤ (M + 1) / n * s := by gcongr; linarith
        _ < (M + 1) / n * (ε * n / (M + 1)) := mul_lt_mul_of_pos_left hs_lt (by positivity)
        _ = ε := by field_simp
  · exact (continuousAt_zpow₀ τ (1 - (n : ℤ)) (Or.inl hτpos.ne')).continuousWithinAt.mul
      (hI_cont τ hτ)

private lemma continuousOn_radialPizzettiOp_iterate_aux {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    (k : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 R)) :
    ContinuousOn ((radialPizzettiOp n)^[k] g) (Icc 0 R) := by
  induction k with
  | zero => exact hg
  | succ k ih => rw [Function.iterate_succ_apply']; exact continuousOn_radialPizzettiOp hn hR ih

private lemma radialPizzettiOp_add_aux {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : ContinuousOn g₁ (Icc 0 R)) (hg₂ : ContinuousOn g₂ (Icc 0 R))
    {s : ℝ} (hs : s ∈ Icc 0 R) :
    radialPizzettiOp n (fun t ↦ g₁ t + g₂ t) s =
      radialPizzettiOp n g₁ s + radialPizzettiOp n g₂ s := by
  have hi : ∀ g, ContinuousOn g (Icc 0 R) → ∀ τ ∈ Icc 0 R,
      IntervalIntegrable (fun ρ : ℝ ↦ ρ ^ (n - 1) * g ρ) volume 0 τ := fun _ hg τ hτ ↦
    ((continuousOn_pow _).mul hg |>.mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc
      hτ.1
  have hcongr : ∀ τ ∈ uIcc (0 : ℝ) s,
      τ ^ (1 - (n : ℤ)) * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * (g₁ ρ + g₂ ρ) =
        (τ ^ (1 - (n : ℤ)) * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * g₁ ρ) +
        (τ ^ (1 - (n : ℤ)) * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * g₂ ρ) := fun τ hτ ↦ by
    rw [uIcc_of_le hs.1] at hτ
    have hτR : τ ∈ Icc 0 R := ⟨hτ.1, hτ.2.trans hs.2⟩
    have hmul : (fun ρ : ℝ ↦ ρ ^ (n - 1) * (g₁ ρ + g₂ ρ)) =
        fun ρ ↦ ρ ^ (n - 1) * g₁ ρ + ρ ^ (n - 1) * g₂ ρ := by ext ρ; ring
    rw [hmul, intervalIntegral.integral_add (hi g₁ hg₁ τ hτR) (hi g₂ hg₂ τ hτR), mul_add]
  rw [radialPizzettiOp_def, radialPizzettiOp_def, radialPizzettiOp_def,
    intervalIntegral.integral_congr hcongr]
  exact intervalIntegral.integral_add
    (((continuousOn_radialPizzetti_inner_aux hn hR hg₁).mono
      (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
    (((continuousOn_radialPizzetti_inner_aux hn hR hg₂).mono
      (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)

private lemma radialPizzettiOp_const_mul_aux (n : ℕ) (c : ℝ) (g : ℝ → ℝ) (s : ℝ) :
    radialPizzettiOp n (fun t ↦ c * g t) s = c * radialPizzettiOp n g s := by
  simp only [radialPizzettiOp_def]
  have h1 : ∀ τ : ℝ, ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * (c * g ρ) =
      c * ∫ ρ in (0 : ℝ)..τ, ρ ^ (n - 1) * g ρ := fun τ ↦ by
    rw [← intervalIntegral.integral_const_mul]; congr 1 with ρ; ring
  simp_rw [h1]; rw [← intervalIntegral.integral_const_mul]; congr 1 with τ; ring

private lemma radialPizzettiOp_congr_Icc_aux (n : ℕ) {g₁ g₂ : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (h : EqOn g₁ g₂ (Icc 0 s)) : radialPizzettiOp n g₁ s = radialPizzettiOp n g₂ s := by
  simp only [radialPizzettiOp_def]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hs] at hτ
  congr 1; refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
  rw [uIcc_of_le hτ.1] at hρ; rw [h ⟨hρ.1, hρ.2.trans hτ.2⟩]

private lemma radialPizzettiOp_iterate_congr_Icc_aux (n k : ℕ) {g₁ g₂ : ℝ → ℝ} {R : ℝ}
    (h : EqOn g₁ g₂ (Icc 0 R)) :
    EqOn ((radialPizzettiOp n)^[k] g₁) ((radialPizzettiOp n)^[k] g₂) (Icc 0 R) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro s hs; simp only [Function.iterate_succ_apply']
    exact radialPizzettiOp_congr_Icc_aux n hs.1 (ih.mono (Icc_subset_Icc le_rfl hs.2))

private lemma radialPizzettiOp_mono_aux {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : ContinuousOn g₁ (Icc 0 R)) (hg₂ : ContinuousOn g₂ (Icc 0 R))
    (hle : ∀ t ∈ Icc 0 R, g₁ t ≤ g₂ t) {s : ℝ} (hs : s ∈ Icc 0 R) :
    radialPizzettiOp n g₁ s ≤ radialPizzettiOp n g₂ s := by
  rw [radialPizzettiOp_def, radialPizzettiOp_def]
  refine intervalIntegral.integral_mono_on hs.1
    (((continuousOn_radialPizzetti_inner_aux hn hR hg₁).mono
      (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1)
    (((continuousOn_radialPizzetti_inner_aux hn hR hg₂).mono
      (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1) fun τ hτ ↦
    mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hτ.1
      ((((continuousOn_pow _).mul hg₁).mono
        (Icc_subset_Icc le_rfl (hτ.2.trans hs.2))).intervalIntegrable_of_Icc hτ.1)
      ((((continuousOn_pow _).mul hg₂).mono
        (Icc_subset_Icc le_rfl (hτ.2.trans hs.2))).intervalIntegrable_of_Icc hτ.1)
      fun ρ hρ ↦ mul_le_mul_of_nonneg_left (hle ρ ⟨hρ.1, hρ.2.trans (hτ.2.trans hs.2)⟩)
        (pow_nonneg hρ.1 _)) (zpow_nonneg hτ.1 _)

private lemma radialPizzettiOp_iterate_mono_aux {n : ℕ} (hn : 1 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    (k : ℕ) {g₁ g₂ : ℝ → ℝ} (hg₁ : ContinuousOn g₁ (Icc 0 R)) (hg₂ : ContinuousOn g₂ (Icc 0 R))
    (hle : ∀ t ∈ Icc 0 R, g₁ t ≤ g₂ t) :
    ∀ s ∈ Icc 0 R, (radialPizzettiOp n)^[k] g₁ s ≤ (radialPizzettiOp n)^[k] g₂ s := by
  induction k with
  | zero => exact hle
  | succ k ih =>
    intro s hs; simp only [Function.iterate_succ_apply']
    exact radialPizzettiOp_mono_aux hn hR (continuousOn_radialPizzettiOp_iterate_aux hn hR k hg₁)
      (continuousOn_radialPizzettiOp_iterate_aux hn hR k hg₂) ih hs

private lemma radialPizzettiOp_iterate_const_aux {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (c : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    (radialPizzettiOp n)^[k] (fun _ : ℝ ↦ c) s = pizzettiSphereCoeff n k * c * s ^ (2 * k) := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', radialPizzettiOp_congr_Icc_aux n hs (fun _ ht ↦ ih ht.1),
      radialPizzettiOp_const_mul_aux, radialPizzettiOp_pow_two_mul hn k hs,
      pizzettiSphereCoeff_succ]
    ring

omit [Nontrivial E] in
private lemma continuousOn_average_toSphere_smul_aux (μ : Measure E) [μ.IsAddHaarMeasure]
    {v : E → ℝ} {R : ℝ} (hv : ContinuousOn v (closedBall (0 : E) R)) :
    ContinuousOn (fun t : ℝ ↦ ⨍ θ : sphere (0 : E) 1, v (t • (θ : E)) ∂μ.toSphere) (Icc 0 R) := by
  have heq : (fun t : ℝ ↦ ⨍ θ : sphere (0 : E) 1, v (t • (θ : E)) ∂μ.toSphere) =
      fun t ↦ (μ.toSphere.real univ)⁻¹ * ∫ θ : sphere (0 : E) 1, v (t • (θ : E)) ∂μ.toSphere := by
    ext t; rw [average_eq, smul_eq_mul]
  rw [heq]; exact continuousOn_const.mul hv.integral_toSphere_smul

private lemma average_toSphere_eq_pizzetti_add_remainder_zero_aux (μ : Measure E)
    [μ.IsAddHaarMeasure] {m : ℕ} {u : E → ℝ} {R : ℝ}
    (hR : 0 < R) (hu : ∀ x ∈ closedBall (0 : E) R, ContDiffAt ℝ (2 * m : ℕ) u x)
    {s : ℝ} (hs : s ∈ Icc 0 R) :
    ⨍ θ : sphere (0 : E) 1, u (s • (θ : E)) ∂μ.toSphere =
      (∑ j ∈ Finset.range m, pizzettiSphereCoeff (Module.finrank ℝ E) j * s ^ (2 * j) *
          iteratedLaplacian j u 0) +
        (radialPizzettiOp (Module.finrank ℝ E))^[m]
          (fun t ↦ ⨍ θ : sphere (0 : E) 1, iteratedLaplacian m u (t • (θ : E)) ∂μ.toSphere) s := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  induction m generalizing u s with
  | zero => simp
  | succ m ih =>
    have hu_le : ∀ x ∈ closedBall (0 : E) R, ContDiffAt ℝ (2 * m : ℕ) u x := fun x hx ↦
      (hu x hx).of_le (by exact_mod_cast (show 2 * m ≤ 2 * (m + 1) by omega))
    have hΔm_cd : ∀ x ∈ closedBall (0 : E) R, ContDiffAt ℝ 2 (iteratedLaplacian m u) x :=
      fun x hx ↦ (hu x hx).iteratedLaplacian (by
        have hcast : 2 + 2 * m = 2 * (m + 1) := by omega
        have hcast' : (2 : WithTop ℕ∞) + ((2 * m : ℕ) : WithTop ℕ∞) =
            ((2 * (m + 1) : ℕ) : WithTop ℕ∞) := by rw [← hcast, Nat.cast_add]; rfl
        exact hcast'.le)
    have hΔm_cont : ContinuousOn (iteratedLaplacian m u) (closedBall (0 : E) R) :=
      fun x hx ↦ (hΔm_cd x hx).continuousAt.continuousWithinAt
    have hΔm1_cont : ContinuousOn (Δ (iteratedLaplacian m u)) (closedBall (0 : E) R) :=
      fun x hx ↦ ((hΔm_cd x hx).laplacian (k := 0) (by norm_num)).continuousAt.continuousWithinAt
    have hstep : EqOn (fun t ↦ ⨍ θ : sphere (0 : E) 1,
          iteratedLaplacian m u (t • (θ : E)) ∂μ.toSphere)
        (fun t ↦ iteratedLaplacian m u 0 + radialPizzettiOp n
          (fun τ ↦ ⨍ θ : sphere (0 : E) 1,
            iteratedLaplacian (m + 1) u (τ • (θ : E)) ∂μ.toSphere) t) (Icc 0 R) := fun t ht ↦ by
      rw [iteratedLaplacian_succ]
      exact average_toSphere_eq_add_radialPizzettiOp (μ := μ) hR
        (fun x hx ↦ (hΔm_cd x (ball_subset_closedBall hx)).contDiffWithinAt)
        hΔm_cont hΔm1_cont ht
    have hΔm1_avg_cont : ContinuousOn
        (fun τ ↦ ⨍ θ : sphere (0 : E) 1, iteratedLaplacian (m + 1) u (τ • (θ : E)) ∂μ.toSphere)
        (Icc 0 R) := by
      rw [iteratedLaplacian_succ]; exact continuousOn_average_toSphere_smul_aux μ hΔm1_cont
    have hadd_iter : ∀ k : ℕ, ∀ t ∈ Icc 0 R,
        (radialPizzettiOp n)^[k] (fun τ ↦ iteratedLaplacian m u 0 + radialPizzettiOp n
          (fun ρ ↦ ⨍ θ : sphere (0 : E) 1,
            iteratedLaplacian (m + 1) u (ρ • (θ : E)) ∂μ.toSphere) τ) t =
        (radialPizzettiOp n)^[k] (fun _ ↦ iteratedLaplacian m u 0) t +
        (radialPizzettiOp n)^[k + 1]
          (fun ρ ↦ ⨍ θ : sphere (0 : E) 1,
            iteratedLaplacian (m + 1) u (ρ • (θ : E)) ∂μ.toSphere) t := by
      intro k; induction k with
      | zero => intro t _; rfl
      | succ k ihk =>
        intro t ht
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply' (radialPizzettiOp n) (k + 1),
          radialPizzettiOp_congr_Icc_aux n ht.1 (fun τ hτ ↦ ihk τ ⟨hτ.1, hτ.2.trans ht.2⟩)]
        exact radialPizzettiOp_add_aux hn hR.le
          (continuousOn_radialPizzettiOp_iterate_aux hn hR.le k continuousOn_const)
          (continuousOn_radialPizzettiOp_iterate_aux hn hR.le (k + 1) hΔm1_avg_cont) ht
    rw [ih hu_le hs, Finset.sum_range_succ,
      radialPizzettiOp_iterate_congr_Icc_aux n m hstep hs, hadd_iter m s hs,
      radialPizzettiOp_iterate_const_aux hn m (iteratedLaplacian m u 0) hs.1]
    ring

/-- **Iterated spherical Pizzetti expansion (`\label{0apjclrgh}`, lines 941–944)**:
for `u : E → ℝ` of class `C^{2(N+1)}` on `closedBall p R` (`R > 0`) and `ρ ∈ [0, R]`,
`ρ^{n-1} ∫_{∂B_1(0)} u(p + ρ θ) dΣ_θ = ∑_{j=0}^N C_{n,j} ρ^{n-1+2j} Δ^j u(p) + R_{N+1}(ρ)`. -/
theorem integral_toSphere_eq_pizzetti_add_remainder (μ : Measure E) [μ.IsAddHaarMeasure]
    {N : ℕ} {u : E → ℝ} {p : E} {R : ℝ}
    (hR : 0 < R) (hu : ∀ x ∈ closedBall p R, ContDiffAt ℝ (2 * (N + 1) : ℕ) u x)
    {ρ : ℝ} (hρ : ρ ∈ Icc 0 R) :
    ρ ^ (Module.finrank ℝ E - 1) *
        ∫ θ : sphere (0 : E) 1, u (p + ρ • (θ : E)) ∂μ.toSphere =
      (∑ j ∈ Finset.range (N + 1),
          pizzettiSurfaceCoeff μ j * ρ ^ (Module.finrank ℝ E - 1 + 2 * j) *
            iteratedLaplacian j u p) +
        spherePizzettiRemainder μ (N + 1) u p ρ := by
  set n := Module.finrank ℝ E
  have : NeZero μ.toSphere := ⟨μ.toSphere_ne_zero⟩
  set v : E → ℝ := fun y ↦ u (y + p)
  have hv_cd : ∀ y ∈ closedBall (0 : E) R, ContDiffAt ℝ (2 * (N + 1) : ℕ) v y := fun y hy ↦
    (hu (y + p) (by simpa [mem_closedBall, dist_eq_norm] using hy)).comp y
      (contDiffAt_id.add contDiffAt_const)
  have havg := average_toSphere_eq_pizzetti_add_remainder_zero_aux μ hR hv_cd hρ
  have hsph : ∫ θ : sphere (0 : E) 1, u (p + ρ • (θ : E)) ∂μ.toSphere =
      μ.toSphere.real Set.univ * ⨍ θ : sphere (0 : E) 1, v (ρ • (θ : E)) ∂μ.toSphere := by
    have hcongr : (fun θ : sphere (0 : E) 1 ↦ u (p + ρ • (θ : E))) =
        fun θ : sphere (0 : E) 1 ↦ v (ρ • (θ : E)) := by
      ext θ; simp only [v, add_comm]
    rw [hcongr, average_eq, smul_eq_mul, mul_inv_cancel_left₀ measureReal_univ_ne_zero]
  have hrem_eq : spherePizzettiRemainder μ (N + 1) u p ρ =
      ρ ^ (n - 1) * μ.toSphere.real Set.univ * (radialPizzettiOp n)^[N + 1]
        (fun t ↦ ⨍ θ : sphere (0 : E) 1, iteratedLaplacian (N + 1) v (t • (θ : E)) ∂μ.toSphere)
        ρ := by
    have hfn : (fun t : ℝ ↦ ⨍ θ : sphere (0 : E) 1,
          iteratedLaplacian (N + 1) u (p + t • (θ : E)) ∂μ.toSphere) =
        fun t : ℝ ↦ ⨍ θ : sphere (0 : E) 1,
          iteratedLaplacian (N + 1) v (t • (θ : E)) ∂μ.toSphere := by
      funext t; refine average_congr (ae_of_all _ fun θ ↦ ?_)
      dsimp only [v]
      rw [congrFun (iteratedLaplacian_comp_add_right (N + 1) u p) (t • (θ : E)),
        add_comm p (t • (θ : E))]
    rw [spherePizzettiRemainder_def, hfn]
  rw [hsph, havg, hrem_eq, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hlap : iteratedLaplacian j v 0 = iteratedLaplacian j u p := by
      simpa [v] using congrFun (iteratedLaplacian_comp_add_right j u p) 0
    rw [hlap, pizzettiSurfaceCoeff_def, pow_add]
    ring
  · ring

/-- Uniform `O(ρ^{n + 2N})` bound on the unnormalized `(N + 1)`-step spherical Pizzetti
remainder on `[0, R]`: whenever `|Δ^{N+1} u(y)| ≤ M` on `closedBall p R`,
`|spherePizzettiRemainder μ (N + 1) u p ρ| ≤ C_{n, N+1} * M * ρ^{n - 1 + 2(N + 1)}`. -/
theorem abs_spherePizzettiRemainder_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {N : ℕ} {u : E → ℝ} {p : E} {R M : ℝ}
    (hR : 0 < R) (hu : ∀ x ∈ closedBall p R, ContDiffAt ℝ (2 * (N + 1) : ℕ) u x)
    (hM : ∀ y ∈ closedBall p R, |iteratedLaplacian (N + 1) u y| ≤ M)
    {ρ : ℝ} (hρ : ρ ∈ Icc 0 R) :
    |spherePizzettiRemainder μ (N + 1) u p ρ| ≤
      pizzettiSurfaceCoeff μ (N + 1) * M * ρ ^ (Module.finrank ℝ E - 1 + 2 * (N + 1)) := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  have : NeZero μ.toSphere := ⟨μ.toSphere_ne_zero⟩
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM p (mem_closedBall_self hR.le))
  set g : ℝ → ℝ := fun t ↦
    ⨍ θ : sphere (0 : E) 1, iteratedLaplacian (N + 1) u (p + t • (θ : E)) ∂μ.toSphere
  have hg_cont : ContinuousOn g (Icc 0 R) := by
    have hΔ_cont : ContinuousOn (iteratedLaplacian (N + 1) u) (closedBall p R) := fun y hy ↦
      ((hu y hy).iteratedLaplacian (k := 0) (by rw [zero_add])).continuousAt.continuousWithinAt
    have hΔ_shift : ContinuousOn (fun y : E ↦ iteratedLaplacian (N + 1) u (y + p))
        (closedBall (0 : E) R) :=
      hΔ_cont.comp (continuousOn_id.add continuousOn_const) fun y hy ↦ by
        simpa [mem_closedBall, dist_eq_norm] using hy
    have heq : g = fun t ↦ ⨍ θ : sphere (0 : E) 1,
        (fun y ↦ iteratedLaplacian (N + 1) u (y + p)) (t • (θ : E)) ∂μ.toSphere := by
      funext t; refine average_congr (ae_of_all _ fun θ ↦ ?_); simp only [add_comm]
    rw [heq]; exact continuousOn_average_toSphere_smul_aux μ hΔ_shift
  have hbounds : ∀ t ∈ Icc 0 R, -M ≤ g t ∧ g t ≤ M := fun t ht ↦ by
    have hmem : ∀ θ : sphere (0 : E) 1, p + t • (θ : E) ∈ closedBall p R := fun θ ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ,
        mul_one, Real.norm_of_nonneg ht.1]; exact ht.2
    have hpt : ∀ θ : sphere (0 : E) 1,
        -M ≤ iteratedLaplacian (N + 1) u (p + t • (θ : E)) ∧
        iteratedLaplacian (N + 1) u (p + t • (θ : E)) ≤ M := fun θ ↦
      abs_le.mp (hM _ (hmem θ))
    have hΔ_cont : ContinuousOn (iteratedLaplacian (N + 1) u) (closedBall p R) := fun y hy ↦
      ((hu y hy).iteratedLaplacian (k := 0) (by rw [zero_add])).continuousAt.continuousWithinAt
    have hint : Integrable (fun θ : sphere (0 : E) 1 ↦
        iteratedLaplacian (N + 1) u (p + t • (θ : E))) μ.toSphere := by
      have hcomp := hΔ_cont.comp_continuous
        (Continuous.add continuous_const (Continuous.smul continuous_const continuous_subtype_val) :
          Continuous fun θ : sphere (0 : E) 1 ↦ p + t • (θ : E)) hmem
      exact hcomp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hinv_nn : 0 ≤ (μ.toSphere.real univ)⁻¹ := inv_nonneg.mpr measureReal_nonneg
    have hconst_int : ∀ c₀ : ℝ,
        (μ.toSphere.real univ)⁻¹ * ∫ _θ : sphere (0 : E) 1, c₀ ∂μ.toSphere = c₀ := fun c₀ ↦ by
      rw [integral_const, smul_eq_mul, inv_mul_cancel_left₀ measureReal_univ_ne_zero]
    constructor
    · rw [← hconst_int (-M)]; simp only [g, average_eq, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_mono (integrable_const _) hint fun θ ↦ (hpt θ).1) hinv_nn
    · rw [← hconst_int M]; simp only [g, average_eq, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (integral_mono hint (integrable_const _) fun θ ↦ (hpt θ).2) hinv_nn
  have hlo : -pizzettiSphereCoeff n (N + 1) * M * ρ ^ (2 * (N + 1)) ≤
      (radialPizzettiOp n)^[N + 1] g ρ := by
    have hc := radialPizzettiOp_iterate_const_aux hn (N + 1) (-M) hρ.1
    have hmono := radialPizzettiOp_iterate_mono_aux hn hR.le (N + 1)
      continuousOn_const hg_cont (fun t ht ↦ (hbounds t ht).1) ρ hρ
    linarith
  have hhi : (radialPizzettiOp n)^[N + 1] g ρ ≤
      pizzettiSphereCoeff n (N + 1) * M * ρ ^ (2 * (N + 1)) := by
    have hc := radialPizzettiOp_iterate_const_aux hn (N + 1) M hρ.1
    have hmono := radialPizzettiOp_iterate_mono_aux hn hR.le (N + 1)
      hg_cont continuousOn_const (fun t ht ↦ (hbounds t ht).2) ρ hρ
    linarith
  have habs_op : |(radialPizzettiOp n)^[N + 1] g ρ| ≤
      pizzettiSphereCoeff n (N + 1) * M * ρ ^ (2 * (N + 1)) := abs_le.mpr ⟨by linarith, hhi⟩
  rw [spherePizzettiRemainder_def]
  have hnn : 0 ≤ ρ ^ (n - 1) * μ.toSphere.real Set.univ :=
    mul_nonneg (pow_nonneg hρ.1 _) measureReal_nonneg
  rw [abs_mul, abs_of_nonneg hnn]
  calc ρ ^ (n - 1) * μ.toSphere.real Set.univ * |(radialPizzettiOp n)^[N + 1] g ρ|
      ≤ ρ ^ (n - 1) * μ.toSphere.real Set.univ *
          (pizzettiSphereCoeff n (N + 1) * M * ρ ^ (2 * (N + 1))) :=
        mul_le_mul_of_nonneg_left habs_op hnn
    _ = pizzettiSurfaceCoeff μ (N + 1) * M * ρ ^ (n - 1 + 2 * (N + 1)) := by
        rw [pizzettiSurfaceCoeff_def, pow_add]; ring

/-- Asymptotic `O(ρ^{n + 2N})` rate of `spherePizzettiRemainder μ (N + 1) u p ρ` as `ρ → 0⁺`
(`\label{0apjclrgh}`, line 942). -/
theorem spherePizzettiRemainder_isBigO (μ : Measure E) [μ.IsAddHaarMeasure]
    {N : ℕ} {u : E → ℝ} {p : E} {R : ℝ}
    (hR : 0 < R) (hu : ∀ x ∈ closedBall p R, ContDiffAt ℝ (2 * (N + 1) : ℕ) u x) :
    spherePizzettiRemainder μ (N + 1) u p =O[𝓝[≥] 0]
      (fun ρ : ℝ ↦ ρ ^ (Module.finrank ℝ E + 2 * N)) := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  have hΔ_cont : ContinuousOn (iteratedLaplacian (N + 1) u) (closedBall p R) := fun y hy ↦
    ((hu y hy).iteratedLaplacian (k := 0) (by rw [zero_add])).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_closedBall p R |>.exists_bound_of_continuousOn hΔ_cont
  have hM' : ∀ y ∈ closedBall p R, |iteratedLaplacian (N + 1) u y| ≤ M := fun y hy ↦ by
    simpa [Real.norm_eq_abs] using hM y hy
  rw [Asymptotics.isBigO_iff]
  refine ⟨pizzettiSurfaceCoeff μ (N + 1) * max M 0 * R, ?_⟩
  filter_upwards [Icc_mem_nhdsGE hR] with ρ hρ
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hρ.1 _)]
  have hexp : n - 1 + 2 * (N + 1) = n + 2 * N + 1 := by omega
  have hM0 : ∀ y ∈ closedBall p R, |iteratedLaplacian (N + 1) u y| ≤ max M 0 := fun y hy ↦
    (hM' y hy).trans (le_max_left _ _)
  have hle := abs_spherePizzettiRemainder_le μ hR hu hM0 hρ
  rw [hexp, pow_succ] at hle
  have hcoeff_nn : 0 ≤ pizzettiSurfaceCoeff μ (N + 1) * max M 0 :=
    mul_nonneg (pizzettiSurfaceCoeff_pos μ (N + 1)).le (le_max_right _ _)
  calc |spherePizzettiRemainder μ (N + 1) u p ρ|
      ≤ pizzettiSurfaceCoeff μ (N + 1) * max M 0 * (ρ ^ (n + 2 * N) * ρ) := hle
    _ = pizzettiSurfaceCoeff μ (N + 1) * max M 0 * ρ * ρ ^ (n + 2 * N) := by ring
    _ ≤ pizzettiSurfaceCoeff μ (N + 1) * max M 0 * R * ρ ^ (n + 2 * N) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hρ.2 hcoeff_nn) (pow_nonneg hρ.1 _)

end SphericalPizzetti

/-! ### 2. Radial Kernel Convolution Expansion (`\eqref{PROVV2}` → `\eqref{NUOVO7}`) -/

section RadialKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Effective iterated-Laplacian coefficient `ℓ_j` (`\eqref{NUOVO7}`, line 422) associated with
a radial kernel profile `K₀ : ℝ → ℝ` on `[0, R]`:
`ℓ_j = C_{n,j} * ∫ ρ in 0..R, ρ^{n - 1 + 2j} * K₀(ρ)`. -/
noncomputable def kernelCoeff (μ : Measure E) (K₀ : ℝ → ℝ) (R : ℝ) (j : ℕ) : ℝ :=
  pizzettiSurfaceCoeff μ j * ∫ ρ in (0 : ℝ)..R, ρ ^ (Module.finrank ℝ E - 1 + 2 * j) * K₀ ρ

omit [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E] in
/-- Definitional unfolding of `kernelCoeff`. -/
theorem kernelCoeff_def (μ : Measure E) (K₀ : ℝ → ℝ) (R : ℝ) (j : ℕ) :
    kernelCoeff μ K₀ R j =
      pizzettiSurfaceCoeff μ j *
        ∫ ρ in (0 : ℝ)..R, ρ ^ (Module.finrank ℝ E - 1 + 2 * j) * K₀ ρ := rfl

/-- Positivity of every effective iterated-Laplacian coefficient `ℓ_j ∈ (0, +∞)` (`\eqref{NUOVO7}`,
line 423) whenever `K₀` is continuous and nonnegative on `[0, R]` and strictly positive at some
point `r₀ ∈ (0, R)`. -/
theorem kernelCoeff_pos (μ : Measure E) [μ.IsAddHaarMeasure]
    {K₀ : ℝ → ℝ} {R r₀ : ℝ} (hR : 0 < R) (hK_cont : ContinuousOn K₀ (Icc 0 R))
    (hK_nonneg : ∀ ρ ∈ Icc 0 R, 0 ≤ K₀ ρ) (hr₀ : r₀ ∈ Ioo 0 R) (hK_pos : 0 < K₀ r₀) (j : ℕ) :
    0 < kernelCoeff μ K₀ R j := by
  set n := Module.finrank ℝ E
  have hprod_cont : ContinuousOn (fun ρ : ℝ ↦ ρ ^ (n - 1 + 2 * j) * K₀ ρ) (Icc 0 R) :=
    (continuousOn_pow _).mul hK_cont
  have hprod_nonneg : ∀ ρ ∈ Ioc 0 R, 0 ≤ ρ ^ (n - 1 + 2 * j) * K₀ ρ := fun ρ hρ ↦
    mul_nonneg (pow_nonneg hρ.1.le _) (hK_nonneg ρ ⟨hρ.1.le, hρ.2⟩)
  have hprod_pos : 0 < r₀ ^ (n - 1 + 2 * j) * K₀ r₀ :=
    mul_pos (pow_pos hr₀.1 _) hK_pos
  have hint_pos : 0 < ∫ ρ in (0 : ℝ)..R, ρ ^ (n - 1 + 2 * j) * K₀ ρ :=
    intervalIntegral.integral_pos hR hprod_cont hprod_nonneg ⟨r₀, Ioo_subset_Icc_self hr₀,
      hprod_pos⟩
  exact mul_pos (pizzettiSurfaceCoeff_pos μ j) hint_pos

/-- **Polar-coordinate Pizzetti expansion of the nonlocal radial kernel integral (`\eqref{PROVV2}` →
`\eqref{NUOVO7}`, lines 948–954)**: for `K₀` continuous on `[0, R]` with `K₀(ρ) = 0` for `ρ ≥ R`
and `v` of class `C^{2(N+1)}` on `closedBall x R`,
`∫ y, K₀(‖y‖) * v(x + y) ∂μ = ∑_{j=0}^N ℓ_j Δ^j v(x) + ∫ ρ in 0..R, K₀(ρ) R_{N+1}(ρ)`. -/
theorem integral_radialKernel_eq_sum_add_remainder (μ : Measure E) [μ.IsAddHaarMeasure]
    {N : ℕ} {K₀ : ℝ → ℝ} {v : E → ℝ} {x : E} {R : ℝ}
    (hR : 0 < R) (hK_cont : ContinuousOn K₀ (Icc 0 R)) (hK_supp : ∀ ρ ≥ R, K₀ ρ = 0)
    (hv : ∀ y ∈ closedBall x R, ContDiffAt ℝ (2 * (N + 1) : ℕ) v y) :
    ∫ y : E, K₀ ‖y‖ * v (x + y) ∂μ =
      (∑ j ∈ Finset.range (N + 1), kernelCoeff μ K₀ R j * iteratedLaplacian j v x) +
        ∫ ρ in (0 : ℝ)..R, K₀ ρ * spherePizzettiRemainder μ (N + 1) v x ρ := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  have : NeZero μ.toSphere := ⟨μ.toSphere_ne_zero⟩
  have hv_cont : ContinuousOn v (closedBall x R) := fun y hy ↦
    (hv y hy).continuousAt.continuousWithinAt
  have hv_shift_cont : ContinuousOn (fun y : E ↦ v (x + y)) (closedBall (0 : E) R) :=
    hv_cont.comp (continuousOn_const.add continuousOn_id) fun y hy ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hy
  have hint_ball : IntegrableOn (fun y : E ↦ K₀ ‖y‖ * v (x + y)) (ball (0 : E) R) μ := by
    have hcont_ball : ContinuousOn (fun y : E ↦ K₀ ‖y‖ * v (x + y)) (closedBall (0 : E) R) := by
      refine (hK_cont.comp continuous_norm.continuousOn fun y hy ↦ ?_).mul hv_shift_cont
      exact ⟨norm_nonneg y, mem_closedBall_zero_iff.mp hy⟩
    exact (hcont_ball.integrableOn_compact (isCompact_closedBall 0 R)).mono_set
      ball_subset_closedBall
  have hfull_eq_ball : ∫ y : E, K₀ ‖y‖ * v (x + y) ∂μ =
      ∫ y in ball (0 : E) R, K₀ ‖y‖ * v (x + y) ∂μ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
    have hnorm : R ≤ ‖y‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hy)
    simp [hK_supp ‖y‖ hnorm]
  have hpolar : ∫ y in ball (0 : E) R, K₀ ‖y‖ * v (x + y) ∂μ =
      ∫ ρ in (0 : ℝ)..R, K₀ ρ *
        (ρ ^ (n - 1) * ∫ θ : sphere (0 : E) 1, v (x + ρ • (θ : E)) ∂μ.toSphere) := by
    rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint_ball, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hR.le]
    refine intervalIntegral.integral_congr fun ρ hρ ↦ ?_
    rw [uIcc_of_le hR.le] at hρ
    have hinner : ∫ θ : sphere (0 : E) 1, K₀ ‖ρ • (θ : E)‖ * v (x + ρ • (θ : E)) ∂μ.toSphere =
        K₀ ρ * ∫ θ : sphere (0 : E) 1, v (x + ρ • (θ : E)) ∂μ.toSphere := by
      have hcongr : (fun θ : sphere (0 : E) 1 ↦
            K₀ ‖ρ • (θ : E)‖ * v (x + ρ • (θ : E))) =
          fun θ : sphere (0 : E) 1 ↦ K₀ ρ * v (x + ρ • (θ : E)) := by
        funext θ
        have hnorm : ‖ρ • (θ : E)‖ = ρ := by
          rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hρ.1]
        rw [hnorm]
      rw [hcongr, MeasureTheory.integral_const_mul]
    rw [smul_eq_mul, hinner]; ring
  have hcongr : ∀ ρ ∈ uIcc (0 : ℝ) R,
      K₀ ρ * (ρ ^ (n - 1) * ∫ θ : sphere (0 : E) 1, v (x + ρ • (θ : E)) ∂μ.toSphere) =
        (∑ j ∈ Finset.range (N + 1),
            (pizzettiSurfaceCoeff μ j * iteratedLaplacian j v x) *
              (ρ ^ (n - 1 + 2 * j) * K₀ ρ)) +
          K₀ ρ * spherePizzettiRemainder μ (N + 1) v x ρ := fun ρ hρ ↦ by
    rw [uIcc_of_le hR.le] at hρ
    rw [integral_toSphere_eq_pizzetti_add_remainder μ hR hv hρ, mul_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hpoly_int : ∀ j ∈ Finset.range (N + 1),
      IntervalIntegrable (fun ρ : ℝ ↦
        (pizzettiSurfaceCoeff μ j * iteratedLaplacian j v x) *
          (ρ ^ (n - 1 + 2 * j) * K₀ ρ)) volume 0 R := fun j _ ↦
    (continuousOn_const.mul ((continuousOn_pow _).mul hK_cont)).intervalIntegrable_of_Icc hR.le
  have hsum_int : IntervalIntegrable (fun ρ : ℝ ↦
      ∑ j ∈ Finset.range (N + 1),
        (pizzettiSurfaceCoeff μ j * iteratedLaplacian j v x) *
          (ρ ^ (n - 1 + 2 * j) * K₀ ρ)) volume 0 R := by
    have hfn : (fun ρ : ℝ ↦ ∑ j ∈ Finset.range (N + 1),
          (pizzettiSurfaceCoeff μ j * iteratedLaplacian j v x) *
            (ρ ^ (n - 1 + 2 * j) * K₀ ρ)) =
        ∑ j ∈ Finset.range (N + 1), fun ρ : ℝ ↦
          (pizzettiSurfaceCoeff μ j * iteratedLaplacian j v x) *
            (ρ ^ (n - 1 + 2 * j) * K₀ ρ) := by
      funext ρ; simp only [Finset.sum_apply]
    rw [hfn]; exact IntervalIntegrable.sum _ hpoly_int
  have hrem_cont : ContinuousOn (fun ρ : ℝ ↦ spherePizzettiRemainder μ (N +
    1) v x ρ) (Icc 0 R) := by
    have hΔ_cont : ContinuousOn (iteratedLaplacian (N + 1) v) (closedBall x R) := fun y hy ↦
      ((hv y hy).iteratedLaplacian (k := 0) (by rw [zero_add])).continuousAt.continuousWithinAt
    have hΔ_shift : ContinuousOn (fun y : E ↦ iteratedLaplacian (N + 1) v (y + x))
        (closedBall (0 : E) R) :=
      hΔ_cont.comp (continuousOn_id.add continuousOn_const) fun y hy ↦ by
        simpa [mem_closedBall, dist_eq_norm] using hy
    have havg_cont : ContinuousOn (fun t : ℝ ↦
          ⨍ θ : sphere (0 : E) 1, iteratedLaplacian (N + 1) v (x + t • (θ : E)) ∂μ.toSphere)
        (Icc 0 R) := by
      have heq : (fun t : ℝ ↦ ⨍ θ : sphere (0 : E) 1,
            iteratedLaplacian (N + 1) v (x + t • (θ : E)) ∂μ.toSphere) =
          fun t : ℝ ↦ ⨍ θ : sphere (0 : E) 1,
            (fun y ↦ iteratedLaplacian (N + 1) v (y + x)) (t • (θ : E)) ∂μ.toSphere := by
        funext t; refine average_congr (ae_of_all _ fun θ ↦ ?_); simp only [add_comm]
      rw [heq]; exact continuousOn_average_toSphere_smul_aux μ hΔ_shift
    have hfn : (fun ρ : ℝ ↦ spherePizzettiRemainder μ (N + 1) v x ρ) =
        fun ρ : ℝ ↦ (ρ ^ (n - 1) * μ.toSphere.real Set.univ) *
          (radialPizzettiOp n)^[N + 1] (fun t ↦ ⨍ θ : sphere (0 : E) 1,
            iteratedLaplacian (N + 1) v (x + t • (θ : E)) ∂μ.toSphere) ρ := by
      funext ρ; rw [spherePizzettiRemainder_def]
    rw [hfn]
    exact ((continuousOn_pow _).mul continuousOn_const).mul
      (continuousOn_radialPizzettiOp_iterate_aux hn hR.le (N + 1) havg_cont)
  have hrem_int : IntervalIntegrable (fun ρ : ℝ ↦
      K₀ ρ * spherePizzettiRemainder μ (N + 1) v x ρ) volume 0 R :=
    (hK_cont.mul hrem_cont).intervalIntegrable_of_Icc hR.le
  rw [hfull_eq_ball, hpolar, intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_add hsum_int hrem_int,
    intervalIntegral.integral_finsetSum hpoly_int]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, kernelCoeff_def]; ring

/-- Uniform remainder bound for the nonlocal radial kernel convolution expansion
(`\eqref{PROVV2}` → `\eqref{NUOVO7}`): when `0 ≤ K₀` on `[0, R]` and
`|Δ^{N+1} v(y)| ≤ M` on `closedBall x R`, the truncation error at order `N` is at most
`ℓ_{N+1} * M`. -/
theorem abs_radialKernel_remainder_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {N : ℕ} {K₀ : ℝ → ℝ} {v : E → ℝ} {x : E} {R M : ℝ}
    (hR : 0 < R) (hK_cont : ContinuousOn K₀ (Icc 0 R)) (hK_nonneg : ∀ ρ ∈ Icc 0 R, 0 ≤ K₀ ρ)
    (hK_supp : ∀ ρ ≥ R, K₀ ρ = 0)
    (hv : ∀ y ∈ closedBall x R, ContDiffAt ℝ (2 * (N + 1) : ℕ) v y)
    (hM : ∀ y ∈ closedBall x R, |iteratedLaplacian (N + 1) v y| ≤ M) :
    |∫ y : E, K₀ ‖y‖ * v (x + y) ∂μ -
        ∑ j ∈ Finset.range (N + 1), kernelCoeff μ K₀ R j * iteratedLaplacian j v x| ≤
      kernelCoeff μ K₀ R (N + 1) * M := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  have : NeZero μ.toSphere := ⟨μ.toSphere_ne_zero⟩
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM x (mem_closedBall_self hR.le))
  rw [integral_radialKernel_eq_sum_add_remainder μ hR hK_cont hK_supp hv, add_sub_cancel_left]
  have hrem_cont : ContinuousOn (fun ρ : ℝ ↦ spherePizzettiRemainder μ (N +
    1) v x ρ) (Icc 0 R) := by
    have hΔ_cont : ContinuousOn (iteratedLaplacian (N + 1) v) (closedBall x R) := fun y hy ↦
      ((hv y hy).iteratedLaplacian (k := 0) (by rw [zero_add])).continuousAt.continuousWithinAt
    have hΔ_shift : ContinuousOn (fun y : E ↦ iteratedLaplacian (N + 1) v (y + x))
        (closedBall (0 : E) R) :=
      hΔ_cont.comp (continuousOn_id.add continuousOn_const) fun y hy ↦ by
        simpa [mem_closedBall, dist_eq_norm] using hy
    have havg_cont : ContinuousOn (fun t : ℝ ↦
          ⨍ θ : sphere (0 : E) 1, iteratedLaplacian (N + 1) v (x + t • (θ : E)) ∂μ.toSphere)
        (Icc 0 R) := by
      have heq : (fun t : ℝ ↦ ⨍ θ : sphere (0 : E) 1,
            iteratedLaplacian (N + 1) v (x + t • (θ : E)) ∂μ.toSphere) =
          fun t : ℝ ↦ ⨍ θ : sphere (0 : E) 1,
            (fun y ↦ iteratedLaplacian (N + 1) v (y + x)) (t • (θ : E)) ∂μ.toSphere := by
        funext t; refine average_congr (ae_of_all _ fun θ ↦ ?_); simp only [add_comm]
      rw [heq]; exact continuousOn_average_toSphere_smul_aux μ hΔ_shift
    have hfn : (fun ρ : ℝ ↦ spherePizzettiRemainder μ (N + 1) v x ρ) =
        fun ρ : ℝ ↦ (ρ ^ (n - 1) * μ.toSphere.real Set.univ) *
          (radialPizzettiOp n)^[N + 1] (fun t ↦ ⨍ θ : sphere (0 : E) 1,
            iteratedLaplacian (N + 1) v (x + t • (θ : E)) ∂μ.toSphere) ρ := by
      funext ρ; rw [spherePizzettiRemainder_def]
    rw [hfn]
    exact ((continuousOn_pow _).mul continuousOn_const).mul
      (continuousOn_radialPizzettiOp_iterate_aux hn hR.le (N + 1) havg_cont)
  have hint_prod : IntervalIntegrable (fun ρ : ℝ ↦
      K₀ ρ * spherePizzettiRemainder μ (N + 1) v x ρ) volume 0 R :=
    (hK_cont.mul hrem_cont).intervalIntegrable_of_Icc hR.le
  have hint_rhs : IntervalIntegrable (fun ρ : ℝ ↦
      (pizzettiSurfaceCoeff μ (N + 1) * M) * (ρ ^ (n - 1 + 2 * (N + 1)) * K₀ ρ))
      volume 0 R :=
    (continuousOn_const.mul ((continuousOn_pow _).mul hK_cont)).intervalIntegrable_of_Icc hR.le
  calc |∫ ρ in (0 : ℝ)..R, K₀ ρ * spherePizzettiRemainder μ (N + 1) v x ρ|
      = ‖∫ ρ in (0 : ℝ)..R, K₀ ρ * spherePizzettiRemainder μ (N + 1) v x ρ‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ ρ in (0 : ℝ)..R, ‖K₀ ρ * spherePizzettiRemainder μ (N + 1) v x ρ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hR.le
    _ ≤ ∫ ρ in (0 : ℝ)..R,
          (pizzettiSurfaceCoeff μ (N + 1) * M) * (ρ ^ (n - 1 + 2 * (N + 1)) * K₀ ρ) := by
        refine intervalIntegral.integral_mono_on hR.le hint_prod.norm hint_rhs fun ρ hρ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nonneg ρ hρ)]
        have hle := abs_spherePizzettiRemainder_le μ hR hv hM hρ
        calc K₀ ρ * |spherePizzettiRemainder μ (N + 1) v x ρ|
            ≤ K₀ ρ * (pizzettiSurfaceCoeff μ (N + 1) * M * ρ ^ (n - 1 + 2 * (N + 1))) :=
              mul_le_mul_of_nonneg_left hle (hK_nonneg ρ hρ)
          _ = (pizzettiSurfaceCoeff μ (N + 1) * M) * (ρ ^ (n - 1 + 2 * (N + 1)) * K₀ ρ) := by
              ring
    _ = kernelCoeff μ K₀ R (N + 1) * M := by
        rw [intervalIntegral.integral_const_mul, kernelCoeff_def]; ring

omit [BorelSpace E] in
/-- Short-range rescaling of the effective coefficients (`\eqref{NUOVO7}`, line 417):
for `K_δ(ρ) = δ^{-n} K₀(ρ / δ)` (`0 < δ ≤ 1`), the `j`-th coefficient on `[0, R]` equals
`δ ^ (2 * j) * kernelCoeff μ K₀ R j`. -/
theorem kernelCoeff_rescaled (μ : Measure E)
    {K₀ : ℝ → ℝ} {R δ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hK_cont : ContinuousOn K₀ (Icc 0 R)) (hK_supp : ∀ ρ ≥ R, K₀ ρ = 0) (j : ℕ) :
    kernelCoeff μ (fun ρ ↦ δ ^ (-(Module.finrank ℝ E : ℤ)) * K₀ (ρ / δ)) R j =
      δ ^ (2 * j) * kernelCoeff μ K₀ R j := by
  set n := Module.finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos
  have hRδ : R * δ ≤ R := mul_le_of_le_one_right hR.le hδ1
  have hsub : ∫ ρ in (0 : ℝ)..R,
      ρ ^ (n - 1 + 2 * j) * (δ ^ (-(n : ℤ)) * K₀ (ρ / δ)) =
      δ ^ (2 * j) * ∫ u in (0 : ℝ)..R, u ^ (n - 1 + 2 * j) * K₀ u := by
    have hrewrite : (fun ρ : ℝ ↦ ρ ^ (n - 1 + 2 * j) * (δ ^ (-(n : ℤ)) * K₀ (ρ / δ))) =
        fun ρ : ℝ ↦ δ ^ (2 * j - 1 : ℤ) * ((ρ / δ) ^ (n - 1 + 2 * j) * K₀ (ρ / δ)) := by
      funext ρ
      have hdiv : (ρ / δ) ^ (n - 1 + 2 * j) =
        ρ ^ (n - 1 + 2 * j) * δ ^ (-((n - 1 + 2 * j : ℕ) : ℤ)) := by
        rw [div_pow, div_eq_mul_inv, ← zpow_natCast δ, ← zpow_neg]
      rw [hdiv]
      have hz : δ ^ (2 * j - 1 : ℤ) * δ ^ (-((n - 1 + 2 * j : ℕ) : ℤ)) = δ ^ (-(n : ℤ)) := by
        rw [← zpow_add₀ hδ0.ne']
        congr 1; push_cast [Nat.cast_sub hn]; ring
      calc ρ ^ (n - 1 + 2 * j) * (δ ^ (-(n : ℤ)) * K₀ (ρ / δ))
          = ρ ^ (n - 1 + 2 * j) *
              ((δ ^ (2 * j - 1 : ℤ) * δ ^ (-((n - 1 + 2 * j : ℕ) : ℤ))) * K₀ (ρ / δ)) := by
            rw [hz]
        _ = δ ^ (2 * j - 1 : ℤ) *
              ((ρ ^ (n - 1 + 2 * j) * δ ^ (-((n - 1 + 2 * j : ℕ) : ℤ))) * K₀ (ρ / δ)) := by
            ring
    rw [hrewrite, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_div (f := fun u : ℝ ↦ u ^ (n - 1 + 2 * j) * K₀ u) hδ0.ne',
      zero_div, smul_eq_mul]
    have hsplit : ∫ u in (0 : ℝ)..(R / δ), u ^ (n - 1 + 2 * j) * K₀ u =
        (∫ u in (0 : ℝ)..R, u ^ (n - 1 + 2 * j) * K₀ u) +
        (∫ u in R..(R / δ), u ^ (n - 1 + 2 * j) * K₀ u) := by
      have hR_le : R ≤ R / δ := (le_div_iff₀ hδ0).mpr hRδ
      refine (intervalIntegral.integral_add_adjacent_intervals ?_ ?_).symm
      · exact ((continuousOn_pow _).mul hK_cont).intervalIntegrable_of_Icc hR.le
      · have hzero_on : EqOn (fun u : ℝ ↦ u ^ (n - 1 + 2 * j) * K₀ u) (0 : ℝ → ℝ) (Icc R (R / δ)) :=
          fun u hu ↦ by simp [hK_supp u hu.1]
        exact (continuousOn_const.congr hzero_on).intervalIntegrable_of_Icc hR_le
    have htail : ∫ u in R..(R / δ), u ^ (n - 1 + 2 * j) * K₀ u = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [uIcc_of_le ((le_div_iff₀ hδ0).mpr hRδ)] at hu
      simp [hK_supp u hu.1]
    rw [hsplit, htail, add_zero]
    have hz2 : δ ^ (2 * j - 1 : ℤ) * δ = δ ^ (2 * j) := by
      rw [← zpow_natCast δ (2 * j)]
      conv_lhs => rhs; rw [← zpow_one δ]
      rw [← zpow_add₀ hδ0.ne']
      congr 1; push_cast; ring
    calc δ ^ (2 * j - 1 : ℤ) * (δ * ∫ u in (0 : ℝ)..R, u ^ (n - 1 + 2 * j) * K₀ u)
        = (δ ^ (2 * j - 1 : ℤ) * δ) * ∫ u in (0 : ℝ)..R, u ^ (n - 1 + 2 * j) * K₀ u := by ring
      _ = δ ^ (2 * j) * ∫ u in (0 : ℝ)..R, u ^ (n - 1 + 2 * j) * K₀ u := by rw [hz2]
  rw [kernelCoeff_def, kernelCoeff_def, hsub]; ring

/-- Short-range remainder decay (`O(δ^{2(N+1)})`) under kernel rescaling
`K_δ(ρ) = δ^{-n} K₀(ρ / δ)` (`0 < δ ≤ 1`, `\eqref{PROVV2}` → `\eqref{NUOVO7}`, line 417):
the truncation error at order `N` is bounded by `δ^{2(N+1)} * ℓ_{N+1} * M`. -/
theorem abs_radialKernel_rescaled_remainder_le (μ : Measure E) [μ.IsAddHaarMeasure]
    {N : ℕ} {K₀ : ℝ → ℝ} {v : E → ℝ} {x : E} {R M δ : ℝ}
    (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hK_cont : ContinuousOn K₀ (Icc 0 R)) (hK_nonneg : ∀ ρ ∈ Icc 0 R, 0 ≤ K₀ ρ)
    (hK_supp : ∀ ρ ≥ R, K₀ ρ = 0)
    (hv : ∀ y ∈ closedBall x R, ContDiffAt ℝ (2 * (N + 1) : ℕ) v y)
    (hM : ∀ y ∈ closedBall x R, |iteratedLaplacian (N + 1) v y| ≤ M) :
    |∫ y : E, (δ ^ (-(Module.finrank ℝ E : ℤ)) * K₀ (‖y‖ / δ)) * v (x + y) ∂μ -
        ∑ j ∈ Finset.range (N + 1),
          kernelCoeff μ (fun ρ ↦ δ ^ (-(Module.finrank ℝ E : ℤ)) * K₀ (ρ / δ)) R j *
            iteratedLaplacian j v x| ≤
      δ ^ (2 * (N + 1)) * kernelCoeff μ K₀ R (N + 1) * M := by
  set n := Module.finrank ℝ E
  set Kδ : ℝ → ℝ := fun ρ ↦ δ ^ (-(n : ℤ)) * K₀ (ρ / δ)
  have hK_cont_Ici : ContinuousOn K₀ (Ici 0) := by
    rw [← Icc_union_Ici_eq_Ici hR.le]
    exact hK_cont.union_of_isClosed
      (continuousOn_const.congr fun ρ hρ ↦ hK_supp ρ hρ) isClosed_Icc isClosed_Ici
  have hKδ_cont : ContinuousOn Kδ (Icc 0 R) :=
    continuousOn_const.mul
      (hK_cont_Ici.comp (continuousOn_id.div_const δ) fun ρ hρ ↦ div_nonneg hρ.1 hδ0.le)
  have hKδ_nonneg : ∀ ρ ∈ Icc 0 R, 0 ≤ Kδ ρ := fun ρ hρ ↦ by
    refine mul_nonneg (zpow_nonneg hδ0.le _) ?_
    rcases le_total (ρ / δ) R with hle | hge
    · exact hK_nonneg (ρ / δ) ⟨div_nonneg hρ.1 hδ0.le, hle⟩
    · rw [hK_supp (ρ / δ) hge]
  have hKδ_supp : ∀ ρ ≥ R, Kδ ρ = 0 := fun ρ hρ ↦ by
    have hdiv : R ≤ ρ / δ := le_div_iff₀ hδ0 |>.mpr ((mul_le_of_le_one_right hR.le hδ1).trans hρ)
    simp [Kδ, hK_supp (ρ / δ) hdiv]
  have hle := abs_radialKernel_remainder_le μ hR hKδ_cont hKδ_nonneg hKδ_supp hv hM
  rw [kernelCoeff_rescaled μ hR hδ0 hδ1 hK_cont hK_supp (N + 1)] at hle
  exact hle

end RadialKernel

/-! ### 3. Concrete Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section Witness

private lemma iteratedLaplacian_two_norm_sq_fin2 :
    iteratedLaplacian 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = 0 := by
  have hΔ : Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun _ ↦ (4 : ℝ) := by
    funext y; rw [TauCeti.laplacian_norm_sq]; norm_num
  rw [iteratedLaplacian_succ' 1, hΔ, iteratedLaplacian_one, laplacian_const]

/-- Concrete non-vacuity witness for Appendix B and `\eqref{PROVV2}` → `\eqref{NUOVO7}` on
`EuclideanSpace ℝ (Fin 2)` with `volume`, linear hat kernel `K₀(ρ) = max 0 (1 - ρ)` (`R = 1`),
biharmonic test function `v(y) = ‖y‖ ^ 2`, and order `N = 1`:
proving `0 < ℓ₀`, `0 < ℓ₁`, and exact vanishing of the order-1 remainder:
`∫ y, K₀ ‖y‖ * ‖y‖ ^ 2 = ℓ₀ * 0 + ℓ₁ * 4`. -/
theorem planarLinearHatKernel_witness :
    let K₀ : ℝ → ℝ := fun ρ ↦ max 0 (1 - ρ)
    let v : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ‖y‖ ^ 2
    0 < kernelCoeff (volume : Measure (EuclideanSpace ℝ (Fin 2))) K₀ 1 0 ∧
    0 < kernelCoeff (volume : Measure (EuclideanSpace ℝ (Fin 2))) K₀ 1 1 ∧
    ∫ y : EuclideanSpace ℝ (Fin 2), K₀ ‖y‖ * v (0 + y) =
      kernelCoeff (volume : Measure (EuclideanSpace ℝ (Fin 2))) K₀ 1 0 * 0 +
      kernelCoeff (volume : Measure (EuclideanSpace ℝ (Fin 2))) K₀ 1 1 * 4 := by
  intro K₀ v
  have hK_cont : ContinuousOn K₀ (Icc 0 1) :=
    (continuous_const.max (continuous_const.sub continuous_id)).continuousOn
  have hK_nonneg : ∀ ρ ∈ Icc 0 1, 0 ≤ K₀ ρ := fun ρ _ ↦ le_max_left _ _
  have hK_supp : ∀ ρ ≥ 1, K₀ ρ = 0 := fun ρ hρ ↦ max_eq_left (by linarith)
  have hr₀ : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hK_pos : 0 < K₀ (1 / 2) := by simp [K₀]; norm_num
  have hv_cd : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ContDiffAt ℝ (2 * (1 + 1) : ℕ) v y := fun y _ ↦
    (contDiff_norm_sq ℝ).contDiffAt
  have hM : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1,
      |iteratedLaplacian (1 + 1) v y| ≤ 0 := fun y _ ↦ by
    have h2 : iteratedLaplacian 2 v = 0 := iteratedLaplacian_two_norm_sq_fin2
    rw [show 1 + 1 = 2 from rfl, h2, Pi.zero_apply, abs_zero]
  have hrem := abs_radialKernel_remainder_le (volume : Measure (EuclideanSpace ℝ (Fin 2)))
    zero_lt_one hK_cont hK_nonneg hK_supp hv_cd hM
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at hrem
  have h0 : iteratedLaplacian 0 v 0 = 0 := by simp [v, iteratedLaplacian_zero]
  have h1 : iteratedLaplacian 1 v 0 = 4 := by
    rw [iteratedLaplacian_one, TauCeti.laplacian_norm_sq]; norm_num
  refine ⟨kernelCoeff_pos volume zero_lt_one hK_cont hK_nonneg hr₀ hK_pos 0,
    kernelCoeff_pos volume zero_lt_one hK_cont hK_nonneg hr₀ hK_pos 1, ?_⟩
  rw [hrem, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]

end Witness

end Papers.arxiv_2509_04766
