/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bisna Mary Eldo, Sarbendu Rakshit, Naoki
   Masuda, "Dimensional reduction of dynamical systems on graphons", arXiv:2503.17268 (v2),
   https://arxiv.org/abs/2503.17268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17268.Defs
public import Papers.arxiv_2503_17268.ExistenceBoundedness
public import Papers.arxiv_2503_17268.ConvergenceGalerkin
public import Papers.arxiv_2503_17268.DimensionReduction
public import Papers.arxiv_2503_17268.InvariantDomain

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.ODE.Gronwall.Interior

/-! # Bounded-Domain Convergence, Galerkin Equivalence, and Reduction Limits (v2)
Lifts convergence, Galerkin equivalence, GBB observable convergence, and 1D reduced ODE
convergence to `IsSelfLipschitzOn (Icc a b)`, `IsCouplingLipschitzOn (Icc a b)`, and
`invariantDomain` (`arXiv:2503.17268v2`), proved under standard Lean axioms. -/

public section
noncomputable section
open Filter MeasureTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped ENNReal InnerProductSpace NNReal Topology unitInterval
namespace Papers.arxiv_2503_17268

/-! ### 1. Cell-Average Preservation of `[a, b]` -/
/-- Cell averages of an $L^2(I)$ function taking values a.e. in $[a, b]$ lie in $[a, b]$. -/
theorem cellAvgStep_mem_Icc (N : ℕ) [NeZero N] {a b : ℝ}
    (g : Lp ℝ 2 (volume : Measure I)) (hg : g ∈ invariantDomain (Icc a b) 2) :
    ∀ i : Fin N, cellAvgStep N g i ∈ Icc a b := by
  intro i; rw [mem_invariantDomain_iff] at hg
  let s : Set I := cellFin N ⁻¹' {i}
  have hs_vol : (volume : Measure I).real s = (N : ℝ)⁻¹ := by
    dsimp only [s]; rw [measureReal_def, preimage_cellFin_singleton,
      volume_preimage_cellIdx i.isLt, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hg_int : IntegrableOn (g : I → ℝ) s volume :=
    ((Lp.memLp g).integrable one_le_two).integrableOn
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlo : (N : ℝ)⁻¹ * a ≤ ∫ y in s, (g : I → ℝ) y := by
    simpa [setIntegral_const, smul_eq_mul, hs_vol] using integral_mono_ae
      (integrableOn_const (measure_ne_top _ _)) hg_int
      (ae_restrict_of_ae (by filter_upwards [hg] with y hy; exact hy.1))
  have hhi : ∫ y in s, (g : I → ℝ) y ≤ (N : ℝ)⁻¹ * b := by
    simpa [setIntegral_const, smul_eq_mul, hs_vol] using integral_mono_ae hg_int
      (integrableOn_const (measure_ne_top _ _))
      (ae_restrict_of_ae (by filter_upwards [hg] with y hy; exact hy.2))
  rw [cellAvgStep_apply]; change (N : ℝ) * ∫ y in s, (g : I → ℝ) y ∈ Icc a b
  have hNinv : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hN_pos.ne'
  have hlo' := mul_le_mul_of_nonneg_left hlo hN_pos.le
  have hhi' := mul_le_mul_of_nonneg_left hhi hN_pos.le
  rw [← mul_assoc, hNinv, one_mul] at hlo'; rw [← mul_assoc, hNinv, one_mul] at hhi'
  exact ⟨hlo', hhi'⟩

/-- The equipartition $L^2(I)$ projection preserves `invariantDomain (Icc a b) 2`. -/
theorem cellAvgStepLp_mem_invariantDomain (N : ℕ) [NeZero N] {a b : ℝ}
    (g : Lp ℝ 2 (volume : Measure I)) (hg : g ∈ invariantDomain (Icc a b) 2) :
    cellAvgStepLp N g ∈ invariantDomain (Icc a b) 2 := by
  rw [mem_invariantDomain_iff, cellAvgStepLp_def]
  filter_upwards [coeFn_stepFunLp 2 (cellAvgStep N g)] with y hy
  rw [hy, stepFun_apply]; exact cellAvgStep_mem_Icc N g hg (cellFin N y)

/-- `stepFunLp 2 u` lies in `invariantDomain (Icc a b) 2` iff each `u i` lies in `[a, b]`. -/
theorem stepFunLp_mem_invariantDomain_iff {N : ℕ} [NeZero N] (a b : ℝ) (u : Fin N → ℝ) :
    stepFunLp 2 u ∈ invariantDomain (Icc a b) 2 ↔ ∀ i : Fin N, u i ∈ Icc a b := by
  refine ⟨fun hu i ↦ ?_, fun hu ↦ ?_⟩
  · simpa only [cellAvgStep_stepFunLp] using cellAvgStep_mem_Icc N (stepFunLp 2 u) hu i
  · rw [mem_invariantDomain_iff]; filter_upwards [coeFn_stepFunLp 2 u] with y hy
    rw [hy, stepFun_apply]; exact hu (cellFin N y)

/-! ### 2. Intrinsic Finite-Network and 1D Reduced Solution Predicates & Producers -/
/-- Intrinsic finite-network ODE solution predicate on `[0, T]` inside `Ω`. -/
def IsFiniteNetworkSolutionOn (Ω : Set ℝ) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {N : ℕ}
    (A : Fin N → Fin N → ℝ) (T : ℝ) (gN : Fin N → ℝ) (xN : ℝ → Fin N → ℝ) : Prop :=
  xN 0 = gN ∧ (∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin N, xN t i ∈ Ω) ∧
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt xN (finiteNetworkRHS f G A (xN t)) (Icc 0 T) t

@[simp, grind =]
theorem isFiniteNetworkSolutionOn_iff (Ω : Set ℝ) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {N : ℕ}
    (A : Fin N → Fin N → ℝ) (T : ℝ) (gN : Fin N → ℝ) (xN : ℝ → Fin N → ℝ) :
    IsFiniteNetworkSolutionOn Ω f G A T gN xN ↔
      xN 0 = gN ∧ (∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin N, xN t i ∈ Ω) ∧
        ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt xN (finiteNetworkRHS f G A (xN t)) (Icc 0 T) t :=
  Iff.rfl

/-- Intrinsic 1D reduced GBB ODE solution predicate on `[0, T]` inside `Ω`. -/
def IsGBBReducedSolutionOn (Ω : Set ℝ) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (β : ℝ) (T : ℝ)
    (x₀ : ℝ) (x : ℝ → ℝ) : Prop :=
  x 0 = x₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, x t ∈ Ω) ∧
    ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt x (gbbReducedRHS f G β (x t)) (Icc 0 T) t

@[simp, grind =]
theorem isGBBReducedSolutionOn_iff (Ω : Set ℝ) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (β : ℝ) (T : ℝ)
    (x₀ : ℝ) (x : ℝ → ℝ) :
    IsGBBReducedSolutionOn Ω f G β T x₀ x ↔
      x 0 = x₀ ∧ (∀ t ∈ Icc (0 : ℝ) T, x t ∈ Ω) ∧
        ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt x (gbbReducedRHS f G β (x t)) (Icc 0 T) t :=
  Iff.rfl

private lemma finiteNetworkRHS_extend_eq (a b : ℝ) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    {N : ℕ} (A : Fin N → Fin N → ℝ) {u : Fin N → ℝ} (hu : ∀ i : Fin N, u i ∈ Icc a b) :
    finiteNetworkRHS (extendSelfIcc a b f) (extendCouplingIcc a b G) A u =
      finiteNetworkRHS f G A u := by
  ext i; rw [finiteNetworkRHS_def, finiteNetworkRHS_def]; dsimp only
  rw [extendSelfIcc_eq_of_mem f (hu i)]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ by rw [extendCouplingIcc_eq_of_mem G (hu i) (hu j)]
private lemma gbbReducedRHS_extend_eq (a b : ℝ) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (β : ℝ)
    {u : ℝ} (hu : u ∈ Icc a b) :
    gbbReducedRHS (extendSelfIcc a b f) (extendCouplingIcc a b G) β u = gbbReducedRHS f G β u := by
  rw [gbbReducedRHS_def, gbbReducedRHS_def, extendSelfIcc_eq_of_mem f hu,
    extendCouplingIcc_eq_of_mem G hu hu]
private lemma eqOn_of_hasDerivWithinAt_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {K : ℝ≥0} (hT : 0 ≤ T) {x y : ℝ → E} {F : E → E}
    (hx0 : x 0 = y 0) (hx : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt x (F (x t)) (Icc 0 T) t)
    (hy : ∀ t : ℝ, HasDerivAt y (F (y t)) t) (hF : LipschitzWith K F) :
    Set.EqOn x y (Icc 0 T) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · intro t ht; rw [le_antisymm ht.2 ht.1, hx0]
  · have hinit : ‖x 0 - y 0‖ ≤ 0 := by rw [hx0, sub_self, norm_zero]
    have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (t₀ := 0) (K := (K : ℝ))
      ⟨le_rfl, hT_pos.le⟩ (ContinuousOn.sub (fun t ht ↦ (hx t ht).continuousWithinAt)
        (continuous_iff_continuousAt.mpr fun t ↦ (hy t).continuousAt).continuousOn)
      (fun t ht ↦ ((hx t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub (hy t))
      hinit fun t _ ↦ by
        rw [add_zero, Pi.sub_apply, ← dist_eq_norm, ← dist_eq_norm]; exact hF.dist_le_mul _ _
    intro t ht
    have hz : gronwallBound 0 (K : ℝ) 0 |t - 0| = 0 := by
      by_cases hK0 : (K : ℝ) = 0 <;> simp [gronwallBound_K0, gronwallBound_of_K_ne_0, hK0]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hgron t ht).trans_eq hz))

/-- Any `IsFiniteNetworkSolutionOn` in `[a, b]` equals the extended `finiteNetworkSolution`. -/
theorem eqOn_finiteNetworkSolution_extend {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (A : Fin N → Fin N → ℝ) (hA : ∀ i j, A i j ∈ I)
    {gN : Fin N → ℝ} {xN : ℝ → Fin N → ℝ}
    (hxN : IsFiniteNetworkSolutionOn (Icc a b) f G A T gN xN) :
    Set.EqOn xN (finiteNetworkSolution (extendSelfIcc a b f) (extendCouplingIcc a b G)
      (isSelfLipschitz_extendSelfIcc hab hf)
      (isCouplingLipschitz_extendCouplingIcc hab hG) A hA gN) (Icc 0 T) := by
  rcases hxN with ⟨hx0, hx_mem, hx_deriv⟩
  let fExt := extendSelfIcc a b f; let GExt := extendCouplingIcc a b G
  let hfExt := isSelfLipschitz_extendSelfIcc hab hf
  let hGExt := isCouplingLipschitz_extendCouplingIcc hab hG
  exact eqOn_of_hasDerivWithinAt_lipschitz hT
    (hx0.trans (finiteNetworkSolution_zero _ _ _ _ A hA gN).symm)
    (fun t ht ↦ by rw [finiteNetworkRHS_extend_eq a b f G A (hx_mem t ht)]; exact hx_deriv t ht)
    (hasDerivAt_finiteNetworkSolution fExt GExt hfExt hGExt A hA gN)
    (finiteNetworkRHS_lipschitzWith fExt GExt hfExt hGExt A hA)

/-- Any `IsGBBReducedSolutionOn` in `[a, b]` equals the extended `gbbReducedSolution`. -/
theorem eqOn_gbbReducedSolution_extend {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {T : ℝ} (hT : 0 ≤ T) {β x₀ : ℝ} {x : ℝ → ℝ}
    (hx : IsGBBReducedSolutionOn (Icc a b) f G β T x₀ x) :
    Set.EqOn x (gbbReducedSolution (extendSelfIcc a b f) (extendCouplingIcc a b G)
      (isSelfLipschitz_extendSelfIcc hab hf)
      (isCouplingLipschitz_extendCouplingIcc hab hG) β x₀) (Icc 0 T) := by
  rcases hx with ⟨hx0, hx_mem, hx_deriv⟩
  let fExt := extendSelfIcc a b f; let GExt := extendCouplingIcc a b G
  let hfExt := isSelfLipschitz_extendSelfIcc hab hf
  let hGExt := isCouplingLipschitz_extendCouplingIcc hab hG
  exact eqOn_of_hasDerivWithinAt_lipschitz hT
    (hx0.trans (gbbReducedSolution_zero _ _ _ _ β x₀).symm)
    (fun t ht ↦ by rw [gbbReducedRHS_extend_eq a b f G β (hx_mem t ht)]; exact hx_deriv t ht)
    (hasDerivAt_gbbReducedSolution fExt GExt hfExt hGExt β x₀)
    (gbbReducedRHS_lipschitzWith fExt GExt hfExt hGExt β)

private lemma hasDerivAt_clampExcessSq (a b r : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x - clampIcc a b x) ^ 2) (2 * (r - clampIcc a b r)) r := by
  rw [hasDerivAt_iff_tendsto]
  have herr : ∀ δ : ℝ, |(r + δ - clampIcc a b (r + δ)) ^ 2 - (r - clampIcc a b r) ^ 2 -
      2 * (r - clampIcc a b r) * δ| ≤ δ ^ 2 := fun δ ↦ by
    simp only [clampIcc_apply, max_def, min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
      nlinarith [sq_nonneg (r + δ - a), sq_nonneg (r + δ - b), sq_nonneg (r - a), sq_nonneg (r - b)]
  have hup : ∀ r' : ℝ, ‖r' - r‖⁻¹ * ‖(r' - clampIcc a b r') ^ 2 - (r - clampIcc a b r) ^ 2 -
      (r' - r) • (2 * (r - clampIcc a b r))‖ ≤ ‖r' - r‖ := fun r' ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]; by_cases h0 : |r' - r| = 0
    · simp [h0]
    · have h := herr (r' - r)
      rw [show r + (r' - r) = r' by ring, show 2 * (r - clampIcc a b r) * (r' - r) =
        (r' - r) * (2 * (r - clampIcc a b r)) by ring] at h
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
        (by rw [← sq_abs (r' - r), sq, ← mul_assoc, inv_mul_cancel₀ h0, one_mul])
  have hcont : Continuous fun t : ℝ ↦ ‖t - r‖ := (continuous_id.sub continuous_const).norm
  exact squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) hup
    (by simpa only [sub_self, norm_zero] using hcont.tendsto r)

private lemma clampIcc_lt_a {a b r : ℝ} (hab : a ≤ b) (hr : r < a) : clampIcc a b r = a := by
  rw [clampIcc_apply, min_eq_left (hr.le.trans hab), max_eq_left hr.le]
private lemma clampIcc_gt_b {a b r : ℝ} (hab : a ≤ b) (hr : b < r) : clampIcc a b r = b := by
  rw [clampIcc_apply, min_eq_right hr.le, max_eq_right hab]
private lemma mem_Icc_of_deriv_inward {N : ℕ} {a b : ℝ} (hab : a ≤ b)
    {x dx : ℝ → Fin N → ℝ} (hx : ∀ s : ℝ, HasDerivAt x (dx s) s)
    (hx0 : ∀ i : Fin N, x 0 i ∈ Icc a b) (hlo : ∀ s : ℝ, ∀ j : Fin N, x s j < a → 0 ≤ dx s j)
    (hhi : ∀ s : ℝ, ∀ j : Fin N, b < x s j → dx s j ≤ 0) :
    ∀ t ≥ (0 : ℝ), ∀ i : Fin N, x t i ∈ Icc a b := by
  let Φ : ℝ → ℝ := fun s ↦ ∑ j : Fin N, (x s j - clampIcc a b (x s j)) ^ 2
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ
      (∑ j : Fin N, 2 * (x s j - clampIcc a b (x s j)) * dx s j) s := fun s ↦
    HasDerivAt.fun_sum fun j _ ↦ by
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
        (hasDerivAt_clampExcessSq a b (x s j)).comp s ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin N ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt s (hx s))
  have hΦ_anti : AntitoneOn Φ (Ici (0 : ℝ)) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun s ↦ (hΦ_deriv s).continuousAt).continuousOn
    (fun s _ ↦ (hΦ_deriv s).differentiableAt.differentiableWithinAt) fun s _ ↦ by
      rw [(hΦ_deriv s).deriv]; refine Finset.sum_nonpos fun j _ ↦ ?_
      rcases lt_trichotomy (x s j) a with hlt | heq | hgt
      · exact mul_nonpos_of_nonpos_of_nonneg (by rw [clampIcc_lt_a hab hlt]; linarith) (hlo s j hlt)
      · rw [clampIcc_eq_self ⟨heq.symm.le, heq ▸ hab⟩, sub_self, mul_zero, zero_mul]
      · rcases le_or_gt (x s j) b with hle | hgtb
        · rw [clampIcc_eq_self ⟨hgt.le, hle⟩, sub_self, mul_zero, zero_mul]
        · exact mul_nonpos_of_nonneg_of_nonpos
            (by rw [clampIcc_gt_b hab hgtb]; linarith) (hhi s j hgtb)
  have hΦ0 : Φ 0 = 0 := Finset.sum_eq_zero fun j _ ↦ by
    rw [clampIcc_eq_self (hx0 j), sub_self, zero_pow two_ne_zero]
  intro t ht i
  have hi_sq : (x t i - clampIcc a b (x t i)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp (le_antisymm
      ((hΦ_anti (Set.mem_Ici.mpr le_rfl) ht ht).trans_eq hΦ0)
      (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)) i (Finset.mem_univ i)
  rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hi_sq)]; exact clampIcc_mem hab (x t i)

/-- Inward boundary condition gives `IsFiniteNetworkSolutionOn` on `[a, b]` for all `[0, T]`. -/
theorem isFiniteNetworkSolutionOn_of_inward_pointwise {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {N : ℕ} (A : Fin N → Fin N → ℝ) (hA : ∀ i j, A i j ∈ I)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc a b, 0 ≤ f a + s * G a v)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc a b, f b + s * G b v ≤ 0)
    (T : ℝ) {gN : Fin N → ℝ} (hgN : ∀ i : Fin N, gN i ∈ Icc a b) :
    IsFiniteNetworkSolutionOn (Icc a b) f G A T gN
      (finiteNetworkSolution (extendSelfIcc a b f) (extendCouplingIcc a b G)
        (isSelfLipschitz_extendSelfIcc hab hf)
        (isCouplingLipschitz_extendCouplingIcc hab hG) A hA gN) := by
  let fExt := extendSelfIcc a b f; let GExt := extendCouplingIcc a b G
  let hfExt := isSelfLipschitz_extendSelfIcc hab hf
  let hGExt := isCouplingLipschitz_extendCouplingIcc hab hG
  let xN := finiteNetworkSolution fExt GExt hfExt hGExt A hA gN
  obtain ⟨v₀, hv₀, hv₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, hab⟩⟩
    ((hGExt.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.congr
      fun v hv ↦ (extendCouplingIcc_eq_of_mem G ⟨le_rfl, hab⟩ hv).symm)
  obtain ⟨v₁, hv₁, hv₁_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩⟩
    ((hGExt.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.congr
      fun v hv ↦ (extendCouplingIcc_eq_of_mem G ⟨hab, le_rfl⟩ hv).symm)
  have hN_pos : ∀ j : Fin N, (0 : ℝ) < N := fun j ↦ Nat.cast_pos.mpr (Fin.pos j)
  have hdeg_mem : ∀ j : Fin N, ((N : ℝ)⁻¹ * ∑ k : Fin N, A j k) ∈ Icc (0 : ℝ) 1 := fun j ↦
    ⟨mul_nonneg (inv_nonneg.mpr (hN_pos j).le) (Finset.sum_nonneg fun k _ ↦ (hA j k).1),
      calc (N : ℝ)⁻¹ * ∑ k : Fin N, A j k ≤ (N : ℝ)⁻¹ * ∑ _ : Fin N, (1 : ℝ) := by
            gcongr with k _; exact (hA j k).2
        _ = 1 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
            inv_mul_cancel₀ (hN_pos j).ne']⟩
  have hx_deriv : ∀ s : ℝ, HasDerivAt xN (finiteNetworkRHS fExt GExt A (xN s)) s :=
    hasDerivAt_finiteNetworkSolution fExt GExt hfExt hGExt A hA gN
  have hx_mem : ∀ t ≥ (0 : ℝ), ∀ i : Fin N, xN t i ∈ Icc a b :=
    mem_Icc_of_deriv_inward hab hx_deriv
      (fun i ↦ by dsimp only [xN]; rw [finiteNetworkSolution_zero]; exact hgN i)
      (fun s j hlt ↦ by
        have hsum : ((N : ℝ)⁻¹ * ∑ k : Fin N, A j k) * G a v₀ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N,
            A j k * G a (clampIcc a b (xN s k)) := by
          rw [mul_assoc, Finset.sum_mul]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (hv₀_min (clampIcc_mem hab (xN s k))) (hA j k).1) (inv_nonneg.mpr (hN_pos j).le)
        rw [finiteNetworkRHS_def]; dsimp only [fExt, GExt]
        simp_rw [extendSelfIcc_apply, extendCouplingIcc_apply, clampIcc_lt_a hab hlt]
        linarith [ha _ (hdeg_mem j) v₀ hv₀])
      (fun s j hgt ↦ by
        have hsum : (N : ℝ)⁻¹ * ∑ k : Fin N, A j k * G b (clampIcc a b (xN s k)) ≤
            ((N : ℝ)⁻¹ * ∑ k : Fin N, A j k) * G b v₁ := by
          rw [mul_assoc, Finset.sum_mul]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (hv₁_max (clampIcc_mem hab (xN s k))) (hA j k).1) (inv_nonneg.mpr (hN_pos j).le)
        rw [finiteNetworkRHS_def]; dsimp only [fExt, GExt]
        simp_rw [extendSelfIcc_apply, extendCouplingIcc_apply, clampIcc_gt_b hab hgt]
        linarith [hb _ (hdeg_mem j) v₁ hv₁])
  refine ⟨finiteNetworkSolution_zero _ _ _ _ A hA gN, fun t ht i ↦ hx_mem t ht.1 i, fun t ht ↦ ?_⟩
  rw [← finiteNetworkRHS_extend_eq a b f G A (hx_mem t ht.1)]; exact (hx_deriv t).hasDerivWithinAt

/-- Inward boundary condition gives `IsGBBReducedSolutionOn` on `[a, b]` for every `[0, T]`. -/
theorem isGBBReducedSolutionOn_of_inward {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    (β : ℝ) (ha : 0 ≤ f a + β * G a a) (hb : f b + β * G b b ≤ 0)
    (T : ℝ) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) :
    IsGBBReducedSolutionOn (Icc a b) f G β T x₀
      (gbbReducedSolution (extendSelfIcc a b f) (extendCouplingIcc a b G)
        (isSelfLipschitz_extendSelfIcc hab hf)
        (isCouplingLipschitz_extendCouplingIcc hab hG) β x₀) := by
  let fExt := extendSelfIcc a b f; let GExt := extendCouplingIcc a b G
  let hfExt := isSelfLipschitz_extendSelfIcc hab hf
  let hGExt := isCouplingLipschitz_extendCouplingIcc hab hG
  let x := gbbReducedSolution fExt GExt hfExt hGExt β x₀
  let lift : ℝ →L[ℝ] (Fin 1 → ℝ) := ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have hx_mem : ∀ t ≥ (0 : ℝ), x t ∈ Icc a b := fun t ht ↦ by
    change lift (x t) 0 ∈ Icc a b
    exact mem_Icc_of_deriv_inward hab
      (fun s ↦ lift.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_gbbReducedSolution fExt GExt hfExt hGExt β x₀ s))
      (fun _ ↦ by change x 0 ∈ Icc a b; dsimp only [x]; rwa [gbbReducedSolution_zero])
      (fun s _ hlt ↦ by
        change x s < a at hlt; change 0 ≤ gbbReducedRHS fExt GExt β (x s)
        rw [gbbReducedRHS_def]; dsimp only [fExt, GExt]
        rw [extendSelfIcc_apply, extendCouplingIcc_apply, clampIcc_lt_a hab hlt]; exact ha)
      (fun s _ hgt ↦ by
        change b < x s at hgt; change gbbReducedRHS fExt GExt β (x s) ≤ 0
        rw [gbbReducedRHS_def]; dsimp only [fExt, GExt]
        rw [extendSelfIcc_apply, extendCouplingIcc_apply, clampIcc_gt_b hab hgt]; exact hb) t ht 0
  refine ⟨gbbReducedSolution_zero _ _ _ _ β x₀, fun t ht ↦ hx_mem t ht.1, fun t ht ↦ ?_⟩
  rw [← gbbReducedRHS_extend_eq a b f G β (hx_mem t ht.1)]
  exact (hasDerivAt_gbbReducedSolution fExt GExt hfExt hGExt β x₀ t).hasDerivWithinAt

/-! ### 3. v2 Lemma 1 and Theorem 2 -/
private lemma abs_extendCouplingIcc_le {a b : ℝ} (hab : a ≤ b)
    (G : ℝ → ℝ → ℝ) {LG : ℝ} (hG : IsCouplingLipschitzOn (Icc a b) G LG) (u v : ℝ) :
    |extendCouplingIcc a b G u v| ≤ |G a a| + 4 * LG * max |a| |b| + 1 := by
  let u' := clampIcc a b u; let v' := clampIcc a b v
  have hu' := clampIcc_mem hab u; have hv' := clampIcc_mem hab v
  have hbd : ∀ w ∈ Icc a b, |w - a| ≤ 2 * max |a| |b| := fun w hw ↦ by
    have hw_le : |w| ≤ max |a| |b| := abs_le.mpr
      ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le a) hw.1),
        le_trans hw.2 (le_trans (le_abs_self b) (le_max_right _ _))⟩
    exact (abs_sub _ _).trans (by linarith [le_max_left |a| |b|])
  calc |extendCouplingIcc a b G u v| = |G u' v'| := by rw [extendCouplingIcc_apply]
    _ ≤ |G u' v' - G a a| + |G a a| := by
      simpa [sub_add_cancel] using abs_add_le (G u' v' - G a a) (G a a)
    _ ≤ LG * (|u' - a| + |v' - a|) + |G a a| :=
      add_le_add (hG.abs_sub_le_add hu' hv' ⟨le_rfl, hab⟩ ⟨le_rfl, hab⟩) le_rfl
    _ ≤ LG * (2 * max |a| |b| + 2 * max |a| |b|) + |G a a| :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add (hbd u' hu') (hbd v' hv')) hG.nonneg) le_rfl
    _ ≤ |G a a| + 4 * LG * max |a| |b| + 1 := by linarith
private lemma tendsto_sqrt_inducedStepGraphon_L2 (W : Graphon I (volume : Measure I)) :
    Filter.Tendsto (fun N : ℕ ↦ Real.sqrt (∫ p : I × I,
      (inducedStepGraphon W (N + 1) p.1 p.2 - W p.1 p.2) ^ 2
        ∂((volume : Measure I).prod (volume : Measure I)))) atTop (𝓝 0) := by
  have hc := (Real.continuous_sqrt.tendsto 0).comp (inducedStepGraphon_tendsto_L2 W)
  rwa [Real.sqrt_zero] at hc
private lemma tendsto_norm_cellAvgStep_sub (g : Lp ℝ 2 (volume : Measure I)) :
    Filter.Tendsto (fun N : ℕ ↦ ‖stepFunLp 2 (cellAvgStep (N + 1) g) - g‖) atTop (𝓝 0) := by
  have htend := tendsto_cellAvgStepLp_L2 g
  rw [tendsto_iff_norm_sub_tendsto_zero] at htend; simpa only [cellAvgStepLp_def] using htend

/-- v2 Lemma 1 (`\label{lemma_1}`, `arXiv_v2.tex:261–268`): quantitative Grönwall bound on `[0, T]`
for solutions staying in `[a, b]` with `C₁ = |G a a| + 4 * LG * max |a| |b| + 1`. -/
theorem lemma_1_convergence_invariant {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {T : ℝ} (hT : 0 < T) (W : Graphon I (volume : Measure I)) (N : ℕ) [NeZero N]
    (g : Lp ℝ 2 (volume : Measure I)) (gN : Fin N → ℝ) (x : ℝ → Lp ℝ 2 (volume : Measure I))
    (hx : IsGraphonSolutionOn (Icc a b) f G W 2 T g x) (xN : ℝ → Fin N → ℝ)
    (hxN : IsFiniteNetworkSolutionOn (Icc a b) f G
      (fun i j ↦ (inducedBlockMatrix W N i j : ℝ)) T gN xN) :
    let C₁ : ℝ := |G a a| + 4 * LG * max |a| |b| + 1
    ∀ t ∈ Icc (0 : ℝ) T,
      ‖stepFunLp 2 (xN t) - x t‖ ≤
        (‖stepFunLp 2 gN - g‖ +
          C₁ * Real.sqrt (∫ p : I × I, (inducedStepGraphon W N p.1 p.2 - W p.1 p.2) ^ 2
            ∂((volume : Measure I).prod (volume : Measure I))) * T) *
          Real.exp (3 * max Lf LG * T) := by
  let fExt := extendSelfIcc a b f; let GExt := extendCouplingIcc a b G
  let xExt := graphonSolutionOn a b hab f G hf hG W 2 g
  let A : Fin N → Fin N → ℝ := fun i j ↦ (inducedBlockMatrix W N i j : ℝ)
  have hA : ∀ i j, A i j ∈ I := fun i j ↦ (inducedBlockMatrix W N i j).2
  have hx_eq := eqOn_graphonSolutionOn_of_isGraphonSolutionOn a b hab f G hf hG W 2 hT hx
  have hxN_eq := eqOn_finiteNetworkSolution_extend hab f G hf hG hT.le A hA hxN
  have hx_sol : IsGraphonSolution fExt GExt (isSelfLipschitz_extendSelfIcc hab hf)
      (isCouplingLipschitz_extendCouplingIcc hab hG) W 2 g xExt := by
    dsimp only [xExt]; rw [graphonSolutionOn_def]
    exact isGraphonSolution_graphonSolution _ _ _ _ W 2 g
  dsimp only; intro t ht; rw [hxN_eq ht, hx_eq ht]
  exact lemma_1_convergence fExt GExt _ _ hT.le W N gN _
    (isFiniteNetworkSolution_finiteNetworkSolution fExt GExt _ _ A hA gN) g xExt hx_sol
    (fun s _ ↦ ae_of_all _ fun p ↦ abs_extendCouplingIcc_le hab G hG _ _) t ht

/-- Supremum-over-`[0, T]` form of v2 Lemma 1. -/
theorem lemma_1_convergence_invariant_iSup {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {T : ℝ} (hT : 0 < T) (W : Graphon I (volume : Measure I)) (N : ℕ) [NeZero N]
    (g : Lp ℝ 2 (volume : Measure I)) (gN : Fin N → ℝ) (x : ℝ → Lp ℝ 2 (volume : Measure I))
    (hx : IsGraphonSolutionOn (Icc a b) f G W 2 T g x) (xN : ℝ → Fin N → ℝ)
    (hxN : IsFiniteNetworkSolutionOn (Icc a b) f G
      (fun i j ↦ (inducedBlockMatrix W N i j : ℝ)) T gN xN) :
    let C₁ : ℝ := |G a a| + 4 * LG * max |a| |b| + 1
    ⨆ t : Icc (0 : ℝ) T, ‖stepFunLp 2 (xN t.1) - x t.1‖ ≤
      (‖stepFunLp 2 gN - g‖ +
        C₁ * Real.sqrt (∫ p : I × I, (inducedStepGraphon W N p.1 p.2 - W p.1 p.2) ^ 2
          ∂((volume : Measure I).prod (volume : Measure I))) * T) *
        Real.exp (3 * max Lf LG * T) := by
  have hle := lemma_1_convergence_invariant hab f G hf hG hT W N g gN x hx xN hxN
  exact Real.iSup_le (fun t ↦ hle t.1 t.2) ((norm_nonneg _).trans (hle 0 ⟨le_rfl, hT.le⟩))

/-- v2 Theorem 2 (`\label{thm:convergence}`, `arXiv_v2.tex:271–281`): uniform $L^2(I)$ convergence
on `[0, T]` of finite-network to graphon solutions staying in `[a, b]`. -/
theorem theorem_convergence_invariant {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {T : ℝ} (hT : 0 < T) (W : Graphon I (volume : Measure I))
    (g : Lp ℝ 2 (volume : Measure I)) (x : ℝ → Lp ℝ 2 (volume : Measure I))
    (hx : IsGraphonSolutionOn (Icc a b) f G W 2 T g x) (gN : (N : ℕ) → Fin (N + 1) → ℝ)
    (hgN : Filter.Tendsto (fun N : ℕ ↦ ‖stepFunLp 2 (gN N) - g‖) atTop (𝓝 0))
    (xN : (N : ℕ) → ℝ → Fin (N + 1) → ℝ)
    (hxN : ∀ N : ℕ, IsFiniteNetworkSolutionOn (Icc a b) f G
      (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)) T (gN N) (xN N)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T, ‖stepFunLp 2 (xN N t.1) - x t.1‖) atTop (𝓝 0) := by
  let C₁ : ℝ := |G a a| + 4 * LG * max |a| |b| + 1
  let B : ℕ → ℝ := fun N ↦ (‖stepFunLp 2 (gN N) - g‖ +
      C₁ * Real.sqrt (∫ p : I × I, (inducedStepGraphon W (N + 1) p.1 p.2 - W p.1 p.2) ^ 2
        ∂((volume : Measure I).prod (volume : Measure I))) * T) * Real.exp (3 * max Lf LG * T)
  have hB_bd : ∀ N, ∀ t : Icc (0 : ℝ) T, ‖stepFunLp 2 (xN N t.1) - x t.1‖ ≤ B N := fun N t ↦
    lemma_1_convergence_invariant hab f G hf hG hT W (N + 1) g (gN N) x hx (xN N) (hxN N) t.1 t.2
  have hB_tendsto : Filter.Tendsto B atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using ((hgN.add
      (((tendsto_sqrt_inducedStepGraphon_L2 W).const_mul C₁).mul_const T)).mul_const _ :
        Filter.Tendsto B atTop _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_tendsto
    (fun N ↦ le_ciSup_of_le ⟨B N, Set.forall_mem_range.mpr (hB_bd N)⟩ ⟨0, le_rfl, hT.le⟩
      (norm_nonneg _))
    fun N ↦ Real.iSup_le (hB_bd N) ((norm_nonneg _).trans (hB_bd N ⟨0, le_rfl, hT.le⟩))

/-- Corollary of v2 Theorem 2 for cell-averaged initial data. -/
theorem theorem_convergence_cellAvg_invariant {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {T : ℝ} (hT : 0 < T) (W : Graphon I (volume : Measure I))
    (g : Lp ℝ 2 (volume : Measure I)) (x : ℝ → Lp ℝ 2 (volume : Measure I))
    (hx : IsGraphonSolutionOn (Icc a b) f G W 2 T g x)
    (xN : (N : ℕ) → ℝ → Fin (N + 1) → ℝ)
    (hxN : ∀ N : ℕ, IsFiniteNetworkSolutionOn (Icc a b) f G
      (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)) T (cellAvgStep (N + 1) g) (xN N)) :
    Filter.Tendsto
      (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T, ‖stepFunLp 2 (xN N t.1) - x t.1‖) atTop (𝓝 0) :=
  theorem_convergence_invariant hab f G hf hG hT W g x hx (fun N ↦ cellAvgStep (N + 1) g)
    (tendsto_norm_cellAvgStep_sub g) xN hxN

/-! ### 4. v2 Theorem 3: Galerkin Equivalence on Invariant Domain -/
private def cellAvgProjCLM (N : ℕ) [NeZero N] :
    Lp ℝ 2 (volume : Measure I) →L[ℝ] (Fin N → ℝ) where
  toFun g i := ⟪g, stepFunLp 2 (Pi.single i (1 : ℝ))⟫_ℝ /
    ⟪stepFunLp 2 (Pi.single i (1 : ℝ)), stepFunLp 2 (Pi.single i (1 : ℝ))⟫_ℝ
  map_add' g₁ g₂ := by ext i; simp [inner_add_left, add_div]
  map_smul' c g := by ext i; simp [inner_smul_left, mul_div_assoc]
  cont := continuous_pi fun i ↦ (continuous_id.inner continuous_const).div_const _
private lemma cellAvgProjCLM_stepFunLp (N : ℕ) [NeZero N] (u : Fin N → ℝ) :
    cellAvgProjCLM N (stepFunLp 2 u) = u := by
  have heq : cellAvgProjCLM N (stepFunLp 2 u) = cellAvgStep N (stepFunLp 2 u) := by
    ext i; exact (cellAvgStep_eq_inner_div N (stepFunLp 2 u) i).symm
  rw [heq, cellAvgStep_stepFunLp]

/-- v2 Theorem 3 (`\label{sec_galerkin}`, `arXiv_v2.tex:322–328`): Galerkin equivalence on
`[0, T]` inside `invariantDomain (Icc a b) 2` for `stepFunLp 2 (xN t)` and `xN`. -/
theorem theorem_galerkin_equiv_invariant {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    (W : Graphon I (volume : Measure I)) {N : ℕ} [NeZero N] (T : ℝ)
    (g : Lp ℝ 2 (volume : Measure I)) (xN : ℝ → Fin N → ℝ) :
    (stepFunLp 2 (xN 0) = cellAvgStepLp N g ∧
      (∀ t ∈ Icc (0 : ℝ) T, stepFunLp 2 (xN t) ∈ invariantDomain (Icc a b) 2) ∧
      ∃ xN_deriv : ℝ → Fin N → ℝ, ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt (fun s ↦ stepFunLp 2 (xN s)) (stepFunLp 2 (xN_deriv t)) (Icc 0 T) t ∧
          ∃ rhs : Lp ℝ 2 (volume : Measure I),
            (rhs : I → ℝ) =ᵐ[volume] graphonRHSMap f G W (stepFunLp 2 (xN t)) ∧
              ∀ i : Fin N,
                ⟪stepFunLp 2 (xN_deriv t) - rhs, stepFunLp 2 (Pi.single i (1 : ℝ))⟫_ℝ = 0) ↔
      IsFiniteNetworkSolutionOn (Icc a b) f G (fun i j ↦ (inducedBlockMatrix W N i j : ℝ))
        T (cellAvgStep N g) xN := by
  classical
  let fExt := extendSelfIcc a b f; let GExt := extendCouplingIcc a b G
  let hfExt := isSelfLipschitz_extendSelfIcc hab hf
  let hGExt := isCouplingLipschitz_extendCouplingIcc hab hG
  let A : Fin N → Fin N → ℝ := fun i j ↦ (inducedBlockMatrix W N i j : ℝ)
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsum_single : ∀ (v : Fin N → ℝ) (i : Fin N),
      ∑ j : Fin N, v j * (Pi.single i (1 : ℝ) : Fin N → ℝ) j = v i := fun v i ↦ by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])]; simp
  constructor
  · rintro ⟨h0, hmem, xN_deriv, hgal⟩
    have hxN_mem : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin N, xN t i ∈ Icc a b :=
      fun t ht ↦ (stepFunLp_mem_invariantDomain_iff a b (xN t)).mp (hmem t ht)
    refine ⟨stepFunLp_injective N (by rwa [← cellAvgStepLp_def]), hxN_mem, fun t ht ↦ ?_⟩
    obtain ⟨hderiv_lp, rhs, hrhs_ae, hproj⟩ := hgal t ht
    have hderiv_coord := (cellAvgProjCLM N).hasFDerivAt.comp_hasDerivWithinAt t hderiv_lp
    simp only [Function.comp_def, cellAvgProjCLM_stepFunLp] at hderiv_coord
    have hrhs_eq_lp : rhs = graphonRHSLp fExt GExt hfExt hGExt W 2 (stepFunLp 2 (xN t)) :=
      Lp.ext <| hrhs_ae.trans ((coeFn_graphonRHSLp fExt GExt hfExt hGExt W 2
        (stepFunLp 2 (xN t))).trans (graphonRHSMap_congr_invariant f G W (hmem t ht))).symm
    have hderiv_eq : xN_deriv t = finiteNetworkRHS f G A (xN t) := by
      ext i; have hi := hproj i
      rw [hrhs_eq_lp, inner_sub_left, sub_eq_zero, inner_stepFunLp_eq,
        inner_graphonRHSLp_stepFunLp_single, hsum_single,
        finiteNetworkRHS_extend_eq a b f G A (hxN_mem t ht)] at hi
      exact mul_left_cancel₀ (inv_ne_zero hN) hi
    rwa [hderiv_eq] at hderiv_coord
  · rintro ⟨hx0, hxN_mem, hxN_deriv⟩
    refine ⟨by rw [hx0, cellAvgStepLp_def],
      fun t ht ↦ (stepFunLp_mem_invariantDomain_iff a b (xN t)).mpr (hxN_mem t ht),
      fun t ↦ finiteNetworkRHS f G A (xN t), fun t ht ↦ ⟨?_, ?_⟩⟩
    · simpa only [Function.comp_def, stepFunLpCLM_apply] using
        (stepFunLpCLM 2 (N := N)).hasFDerivAt.comp_hasDerivWithinAt t (hxN_deriv t ht)
    · refine ⟨graphonRHSLp fExt GExt hfExt hGExt W 2 (stepFunLp 2 (xN t)),
        (coeFn_graphonRHSLp fExt GExt hfExt hGExt W 2 (stepFunLp 2 (xN t))).trans
          (graphonRHSMap_congr_invariant f G W
            ((stepFunLp_mem_invariantDomain_iff a b (xN t)).mpr (hxN_mem t ht))), fun i ↦ ?_⟩
      rw [inner_sub_left, inner_stepFunLp_eq, inner_graphonRHSLp_stepFunLp_single,
        hsum_single, finiteNetworkRHS_extend_eq a b f G A (hxN_mem t ht), sub_self]

/-! ### 5. v2 Theorem 5 and Lemma 2 -/
private lemma sqrt_integral_graphon_sq_le_one_loc (V : Graphon I (volume : Measure I)) :
    Real.sqrt (∫ p : I × I, V p.1 p.2 ^ 2
      ∂((volume : Measure I).prod (volume : Measure I))) ≤ 1 := by
  let μ₂ : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  have hint : Integrable (fun p : I × I ↦ V p.1 p.2 ^ 2) μ₂ :=
    Integrable.of_bound (V.measurable.pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_sq]; nlinarith [V.nonneg p.1 p.2, V.le_one p.1 p.2])
  have hle : ∫ p : I × I, V p.1 p.2 ^ 2 ∂μ₂ ≤ 1 := by
    simpa [measureReal_def] using integral_mono hint (integrable_const (1 : ℝ)) fun p ↦ by
      nlinarith [V.nonneg p.1 p.2, V.le_one p.1 p.2]
  exact (Real.sqrt_le_sqrt hle).trans_eq Real.sqrt_one
private lemma norm_le_max_abs_of_isGraphonSolutionOn (a b : ℝ) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (W : Graphon I (volume : Measure I)) {T : ℝ} (hT : 0 < T) (g : Lp ℝ 2 (volume : Measure I))
    (x : ℝ → Lp ℝ 2 (volume : Measure I)) (hx : IsGraphonSolutionOn (Icc a b) f G W 2 T g x) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖x t‖ ≤ max |a| |b| := fun t ht ↦ by
  have hbd : ∀ᵐ y : I ∂volume, ‖(x t : I → ℝ) y‖ ≤ max |a| |b| := by
    filter_upwards [(remark_1_uniform_linfty_bound a b f G W 2 hT g x hx).1 t ht] with y hy
    rwa [Real.norm_eq_abs]
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound (le_max_of_le_left (abs_nonneg a)) hbd

/-- v2 Theorem 5 (`\label{thm:dim_red_convergence}`, `arXiv_v2.tex:595–598`): uniform convergence
on `[0, T]` (`T ≥ 0`) of discrete to continuum GBB observables for solutions staying in `[a, b]`. -/
theorem theorem_dim_red_convergence_invariant {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {T : ℝ} (hT : 0 ≤ T) (W : Graphon I (volume : Measure I))
    (hW_pos : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    (g : Lp ℝ 2 (volume : Measure I)) (x : ℝ → Lp ℝ 2 (volume : Measure I))
    (hx : IsGraphonSolutionOn (Icc a b) f G W 2 T g x) (gN : (N : ℕ) → Fin (N + 1) → ℝ)
    (hgN : Filter.Tendsto (fun N : ℕ ↦ ‖stepFunLp 2 (gN N) - g‖) atTop (𝓝 0))
    (xN : (N : ℕ) → ℝ → Fin (N + 1) → ℝ)
    (hxN : ∀ N : ℕ, IsFiniteNetworkSolutionOn (Icc a b) f G
      (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)) T (gN N) (xN N)) :
    Filter.Tendsto (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T,
      |gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)) (xN N t.1) -
        gbbOp W (x t.1)|) atTop (𝓝 0) := by
  let μ₂ : Measure (I × I) := (volume : Measure I).prod (volume : Measure I)
  let D : ℝ := ∫ p : I × I, W p.1 p.2 ∂μ₂
  let S₂ : ℕ → ℝ := fun N ↦
    Real.sqrt (∫ p : I × I, (inducedStepGraphon W (N + 1) p.1 p.2 - W p.1 p.2) ^ 2 ∂μ₂)
  have hS₂ : Filter.Tendsto S₂ atTop (𝓝 0) := tendsto_sqrt_inducedStepGraphon_L2 W
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · let B₀ : ℕ → ℝ := fun N ↦ (‖stepFunLp 2 (gN N) - g‖ + ‖g‖ * S₂ N) / D
    have hconst : ∀ N : ℕ, (⨆ t : Icc (0 : ℝ) 0,
        |gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)) (xN N t.1) -
          gbbOp W (x t.1)|) =
        |gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)) (gN N) -
          gbbOp W g| := fun N ↦ by
      have : Nonempty (Icc (0 : ℝ) 0) := ⟨⟨0, le_rfl, le_rfl⟩⟩
      have hfun : (fun t : Icc (0 : ℝ) 0 ↦
          |gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)) (xN N t.1) -
            gbbOp W (x t.1)|) =
          fun _ ↦ |gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)) (gN N) -
            gbbOp W g| := by
        funext t
        have ht0 : t.1 = 0 := le_antisymm t.2.2 t.2.1
        rw [ht0, (hxN N).1, ((isGraphonSolutionOn_iff _ _ _ _ _ _ _ _).mp hx).1]
      rw [hfun, ciSup_const]
    have hB₀_bd : ∀ N : ℕ,
        |gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)) (gN N) -
          gbbOp W g| ≤ B₀ N := fun N ↦ by
      rw [gbbDiscreteOp_eq_gbbOp]
      have hcs := abs_gbbOp_step_sub_gbbOp_le W hW_pos (N + 1) (stepFunLp 2 (gN N)) g
      have hnum : ‖stepFunLp 2 (gN N) - g‖ *
            Real.sqrt (∫ p : I × I, inducedStepGraphon W (N + 1) p.1 p.2 ^ 2 ∂μ₂) +
            ‖g‖ * S₂ N ≤ ‖stepFunLp 2 (gN N) - g‖ * 1 + ‖g‖ * S₂ N :=
        add_le_add
          (mul_le_mul_of_nonneg_left (sqrt_integral_graphon_sq_le_one_loc _) (norm_nonneg _))
          le_rfl
      exact hcs.trans ((div_le_div_of_nonneg_right hnum hW_pos.le).trans_eq
        (by dsimp only [B₀, D, μ₂]; simp only [mul_one]))
    have hB₀_tendsto : Filter.Tendsto B₀ atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero, zero_div] using ((hgN.add (hS₂.const_mul ‖g‖)).div_const D)
    simp_rw [hconst]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB₀_tendsto
      (fun _ ↦ abs_nonneg _) hB₀_bd
  · let M : ℝ := max |a| |b|
    let S₁ : ℕ → ℝ := fun N ↦ ⨆ t : Icc (0 : ℝ) T, ‖stepFunLp 2 (xN N t.1) - x t.1‖
    let B : ℕ → ℝ := fun N ↦ (S₁ N + M * S₂ N) / D
    have hx_bd := norm_le_max_abs_of_isGraphonSolutionOn a b f G W hT_pos g x hx
    have hB_bd : ∀ N : ℕ, ∀ t : Icc (0 : ℝ) T,
        |gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)) (xN N t.1) -
          gbbOp W (x t.1)| ≤ B N := fun N t ↦ by
      rw [gbbDiscreteOp_eq_gbbOp]
      have hcs := abs_gbbOp_step_sub_gbbOp_le W hW_pos (N + 1) (stepFunLp 2 (xN N t.1)) (x t.1)
      have hbdd : BddAbove (Set.range fun s : Icc (0 : ℝ) T ↦ ‖stepFunLp 2 (xN N s.1) - x s.1‖) :=
        ⟨_, Set.forall_mem_range.mpr fun s ↦ lemma_1_convergence_invariant hab f G hf hG hT_pos W
          (N + 1) g (gN N) x hx (xN N) (hxN N) s.1 s.2⟩
      have h1 : ‖stepFunLp 2 (xN N t.1) - x t.1‖ ≤ S₁ N := le_ciSup hbdd t
      have hnum : ‖stepFunLp 2 (xN N t.1) - x t.1‖ *
            Real.sqrt (∫ p : I × I, inducedStepGraphon W (N + 1) p.1 p.2 ^ 2 ∂μ₂) +
            ‖x t.1‖ * S₂ N ≤ S₁ N * 1 + M * S₂ N :=
        add_le_add (mul_le_mul h1 (sqrt_integral_graphon_sq_le_one_loc _) (Real.sqrt_nonneg _)
          ((norm_nonneg _).trans h1))
            (mul_le_mul_of_nonneg_right (hx_bd t.1 t.2) (Real.sqrt_nonneg _))
      exact hcs.trans ((div_le_div_of_nonneg_right hnum hW_pos.le).trans_eq
        (by dsimp only [B, D, μ₂]; simp only [mul_one]))
    have hS₁ := theorem_convergence_invariant hab f G hf hG hT_pos W g x hx gN hgN xN hxN
    have hB_tendsto : Filter.Tendsto B atTop (𝓝 0) := by
      simpa only [add_zero, mul_zero, zero_div] using ((hS₁.add (hS₂.const_mul M)).div_const D)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_tendsto
      (fun N ↦ le_ciSup_of_le ⟨B N, Set.forall_mem_range.mpr (hB_bd N)⟩ ⟨0, le_rfl, hT_pos.le⟩
        (abs_nonneg _))
      fun N ↦ Real.iSup_le (hB_bd N) ((abs_nonneg _).trans (hB_bd N ⟨0, le_rfl, hT_pos.le⟩))

/-- Corollary of v2 Theorem 5 (`T ≥ 0`) for cell-averaged initial data `cellAvgStep (N + 1) g`. -/
theorem theorem_dim_red_convergence_cellAvg_invariant {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {T : ℝ} (hT : 0 ≤ T) (W : Graphon I (volume : Measure I))
    (hW_pos : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    (g : Lp ℝ 2 (volume : Measure I)) (x : ℝ → Lp ℝ 2 (volume : Measure I))
    (hx : IsGraphonSolutionOn (Icc a b) f G W 2 T g x)
    (xN : (N : ℕ) → ℝ → Fin (N + 1) → ℝ)
    (hxN : ∀ N : ℕ, IsFiniteNetworkSolutionOn (Icc a b) f G
      (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)) T (cellAvgStep (N + 1) g) (xN N)) :
    Filter.Tendsto (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T,
      |gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)) (xN N t.1) -
        gbbOp W (x t.1)|) atTop (𝓝 0) :=
  theorem_dim_red_convergence_invariant hab f G hf hG hT W hW_pos g x hx
    (fun N ↦ cellAvgStep (N + 1) g) (tendsto_norm_cellAvgStep_sub g) xN hxN

/-- v2 Lemma 2 (`\label{lemma_2}`, `\eqref{eq:1-dimen_ini}`–`\eqref{eq:1-dimen_cgs}`, Sec. 4.1 &
App. C): uniform and $L^2([0, T])$ convergence of 1D reduced GBB solutions staying in `[a, b]`. -/
theorem lemma_2_gbb_convergence_invariant {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {T : ℝ} (hT : 0 < T) (W : Graphon I (volume : Measure I))
    (hW_pos : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)))
    (x₀ : ℝ) (x₀N : ℕ → ℝ) (x : ℝ → ℝ)
    (hx : IsGBBReducedSolutionOn (Icc a b) f G (gbbOp W (graphonWeightedDegreeLp W)) T x₀ x)
    (xN : ℕ → ℝ → ℝ)
    (hxN : ∀ N : ℕ, IsGBBReducedSolutionOn (Icc a b) f G
      (gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
        (discreteWeightedDegree (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))))
      T (x₀N N) (xN N))
    (hx₀ : Filter.Tendsto
      (fun N : ℕ ↦ ‖Lp.const (2 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) T)) (x₀N N - x₀)‖)
      atTop (𝓝 0)) :
    Filter.Tendsto (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T, |xN N t.1 - x t.1|) atTop (𝓝 0) ∧
      Filter.Tendsto (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) T,
        ‖Lp.const (2 : ℝ≥0∞) (volume.restrict (Icc (0 : ℝ) T)) (xN N t.1 - x t.1)‖)
        atTop (𝓝 0) := by
  let fExt := extendSelfIcc a b f; let GExt := extendCouplingIcc a b G
  have hx_eq := eqOn_gbbReducedSolution_extend hab f G hf hG hT.le hx
  have hxN_eq := fun N ↦ eqOn_gbbReducedSolution_extend hab f G hf hG hT.le (hxN N)
  have heq : ∀ N (t : Icc (0 : ℝ) T), xN N t.1 - x t.1 =
      gbbReducedSolution fExt GExt (isSelfLipschitz_extendSelfIcc hab hf)
        (isCouplingLipschitz_extendCouplingIcc hab hG)
        (gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
          (discreteWeightedDegree (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))))
        (x₀N N) t.1 -
        gbbReducedSolution fExt GExt (isSelfLipschitz_extendSelfIcc hab hf)
          (isCouplingLipschitz_extendCouplingIcc hab hG)
          (gbbOp W (graphonWeightedDegreeLp W)) x₀ t.1 :=
    fun N t ↦ by rw [hxN_eq N t.2, hx_eq t.2]
  simp_rw [heq]; exact lemma_2_gbb_convergence fExt GExt _ _ hT W hW_pos x₀ x₀N hx₀

/-! ### 6. Bounded-Domain Weak Solutions (v2 Definition 1) -/
/-- Bounded-domain weak solution predicate (v2 Definition 1): a trajectory
$\mathbf{x} \in H^1((0,T); L^2(I))$ staying in `invariantDomain Ω 2` on $[0, T]$ with initial
value $\mathbf{g}$ and weak time derivative matching `graphonRHSMap f G W` a.e. on $(0, T)$. -/
def IsWeakSolutionOn (Ω : Set ℝ) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (W : Graphon I (volume : Measure I)) {T : ℝ} (hT : 0 < T)
    (g : Lp ℝ 2 (volume : Measure I))
    (x : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure I))) 0 T) :
    Prop :=
  TauCeti.EvolutionSpace.toContinuousMap hT x ⟨0, le_rfl, hT.le⟩ = g ∧
    (∀ t : Icc (0 : ℝ) T, TauCeti.EvolutionSpace.toContinuousMap hT x t ∈ invariantDomain Ω 2) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∃ rhs : Lp ℝ 2 (volume : Measure I),
      (rhs : I → ℝ) =ᵐ[volume] graphonRHSMap f G W (TauCeti.EvolutionSpace.value x t) ∧
        ∀ v : Lp ℝ 2 (volume : Measure I),
          TauCeti.EvolutionSpace.timeDeriv x t v - ⟪rhs, v⟫_ℝ = 0

@[simp, grind =]
theorem isWeakSolutionOn_iff (Ω : Set ℝ) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (W : Graphon I (volume : Measure I)) {T : ℝ} (hT : 0 < T)
    (g : Lp ℝ 2 (volume : Measure I))
    (x : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure I))) 0 T) :
    IsWeakSolutionOn Ω f G W hT g x ↔
      TauCeti.EvolutionSpace.toContinuousMap hT x ⟨0, le_rfl, hT.le⟩ = g ∧
        (∀ t : Icc (0 : ℝ) T,
          TauCeti.EvolutionSpace.toContinuousMap hT x t ∈ invariantDomain Ω 2) ∧
        ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∃ rhs : Lp ℝ 2 (volume : Measure I),
          (rhs : I → ℝ) =ᵐ[volume] graphonRHSMap f G W (TauCeti.EvolutionSpace.value x t) ∧
            ∀ v : Lp ℝ 2 (volume : Measure I),
              TauCeti.EvolutionSpace.timeDeriv x t v - ⟪rhs, v⟫_ℝ = 0 :=
  Iff.rfl

/-- Bridge to bounded-domain Definition 1: every `IsGraphonSolutionOn` on
`[0, T]` staying in `[a, b]` yields an `IsWeakSolutionOn` agreeing with `x` a.e. on `(0, T)` and
pointwise on `[0, T]`. -/
theorem isWeakSolutionOn_of_isGraphonSolutionOn {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    (W : Graphon I (volume : Measure I)) {T : ℝ} (hT : 0 < T)
    (g : Lp ℝ 2 (volume : Measure I)) (x : ℝ → Lp ℝ 2 (volume : Measure I))
    (hx : IsGraphonSolutionOn (Icc a b) f G W 2 T g x) :
    ∃ u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure I))) 0 T,
      IsWeakSolutionOn (Icc a b) f G W hT g u ∧
        TauCeti.EvolutionSpace.value u =ᵐ[volume.restrict (Ioo 0 T)] x ∧
        ∀ t : Icc (0 : ℝ) T, TauCeti.EvolutionSpace.toContinuousMap hT u t = x t.1 := by
  let fExt := extendSelfIcc a b f
  let GExt := extendCouplingIcc a b G
  let hfExt := isSelfLipschitz_extendSelfIcc hab hf
  let hGExt := isCouplingLipschitz_extendCouplingIcc hab hG
  let xExt := graphonSolutionOn a b hab f G hf hG W 2 g
  have hx_mem : ∀ t ∈ Icc (0 : ℝ) T, x t ∈ invariantDomain (Icc a b) 2 :=
    ((isGraphonSolutionOn_iff _ _ _ _ _ _ _ _).mp hx).2.1
  have hx_eq : Set.EqOn x xExt (Icc 0 T) :=
    eqOn_graphonSolutionOn_of_isGraphonSolutionOn a b hab f G hf hG W 2 hT hx
  have hxExt_sol : IsGraphonSolution fExt GExt hfExt hGExt W 2 g xExt := by
    dsimp only [xExt]
    rw [graphonSolutionOn_def]
    exact isGraphonSolution_graphonSolution _ _ _ _ W 2 g
  refine Exists.elim
    (isWeakSolution_of_isGraphonSolution fExt GExt hfExt hGExt W hT g xExt hxExt_sol)
    fun u hu_all ↦ ?_
  have hu_weak := (isWeakSolution_iff fExt GExt hfExt hGExt W hT g u).mp hu_all.1
  have hu_val := hu_all.2.1
  have hu_cont := hu_all.2.2
  have hu_cont_x : ∀ t : Icc (0 : ℝ) T, TauCeti.EvolutionSpace.toContinuousMap hT u t = x t.1 :=
    fun t ↦ (hu_cont t).trans (hx_eq t.2).symm
  have hu_val_x : TauCeti.EvolutionSpace.value u =ᵐ[volume.restrict (Ioo 0 T)] x := by
    filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
    exact ht.trans (hx_eq ⟨ht_mem.1.le, ht_mem.2.le⟩).symm
  refine ⟨u, (isWeakSolutionOn_iff (Icc a b) f G W hT g u).mpr ⟨hu_weak.1, fun t ↦ ?_, ?_⟩,
    hu_val_x, hu_cont_x⟩
  · rw [hu_cont_x t]
    exact hx_mem t.1 t.2
  · filter_upwards [hu_weak.2, hu_val_x, ae_restrict_mem measurableSet_Ioo] with t ht_eq ht_val
      ht_mem
    have hu_mem : TauCeti.EvolutionSpace.value u t ∈ invariantDomain (Icc a b) 2 := by
      rw [ht_val]
      exact hx_mem t ⟨ht_mem.1.le, ht_mem.2.le⟩
    exact ⟨graphonRHSLp fExt GExt hfExt hGExt W 2 (TauCeti.EvolutionSpace.value u t),
      (coeFn_graphonRHSLp fExt GExt hfExt hGExt W 2 _).trans
        (graphonRHSMap_congr_invariant f G W hu_mem), ht_eq⟩

/-- On `Set.univ`, `IsWeakSolutionOn` is equivalent to the globally Lipschitz `IsWeakSolution`. -/
theorem isWeakSolutionOn_univ_iff_isWeakSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) {T : ℝ} (hT : 0 < T)
    (g : Lp ℝ 2 (volume : Measure I))
    (u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure I))) 0 T) :
    IsWeakSolutionOn Set.univ f G W hT g u ↔ IsWeakSolution f G hf hG W hT g u := by
  refine (isWeakSolutionOn_iff Set.univ f G W hT g u).trans
    (Iff.trans ?_ (isWeakSolution_iff f G hf hG W hT g u).symm)
  constructor
  · rintro ⟨h0, _, hweak⟩
    refine ⟨h0, ?_⟩
    filter_upwards [hweak] with t ⟨rhs, hrhs_ae, ht⟩
    have hrhs_eq : rhs = graphonRHSLp f G hf hG W 2 (TauCeti.EvolutionSpace.value u t) :=
      Lp.ext <| hrhs_ae.trans (coeFn_graphonRHSLp f G hf hG W 2 _).symm
    rwa [hrhs_eq] at ht
  · rintro ⟨h0, hweak⟩
    refine ⟨h0, fun _ ↦ (mem_invariantDomain_iff _ _ _).mpr (ae_of_all _ fun _ ↦ Set.mem_univ _),
      ?_⟩
    filter_upwards [hweak] with t ht
    exact ⟨graphonRHSLp f G hf hG W 2 (TauCeti.EvolutionSpace.value u t),
      coeFn_graphonRHSLp f G hf hG W 2 _, ht⟩

/-! ### 7. Joint Non-Vacuity Witnesses -/
/-- Joint non-vacuity witness instantiating `IsGraphonSolutionOn`, `IsFiniteNetworkSolutionOn`,
`IsGBBReducedSolutionOn`, and cell averages on `[0, 1]` (`f = -id`, `G(_, y) = y/2`, `W = 1/2`). -/
theorem witness_invariant_convergence_pipeline :
    let f : ℝ → ℝ := fun x ↦ -x
    let G : ℝ → ℝ → ℝ := fun _ y ↦ y / 2
    let W : Graphon I (volume : Measure I) := Graphon.const volume ⟨1 / 2, by norm_num, by norm_num⟩
    let g : Lp ℝ 2 (volume : Measure I) := Lp.const 2 volume (1 / 2)
    let A₂ : Fin 2 → Fin 2 → ℝ := fun i j ↦ (inducedBlockMatrix W 2 i j : ℝ)
    let β := gbbOp W (graphonWeightedDegreeLp W)
    g ∈ invariantDomain (Icc 0 1) 2 ∧ (∀ i : Fin 2, cellAvgStep 2 g i ∈ Icc 0 1) ∧
      (∃ x : ℝ → Lp ℝ 2 (volume : Measure I), IsGraphonSolutionOn (Icc 0 1) f G W 2 1 g x) ∧
      (∃ xN₂ : ℝ → Fin 2 → ℝ, IsFiniteNetworkSolutionOn (Icc 0 1) f G A₂ 1 (cellAvgStep 2 g) xN₂) ∧
      (∃ xR : ℝ → ℝ, IsGBBReducedSolutionOn (Icc 0 1) f G β 1 (1 / 2) xR) := by
  intro f G W g A₂ β
  have hf : IsSelfLipschitzOn (Icc 0 1) f 1 := (isSelfLipschitzOn_iff _ _ _).mpr ⟨zero_le_one,
    fun x _ x' _ ↦ by dsimp only [f]; rw [neg_sub_neg, abs_sub_comm, one_mul]⟩
  have hG : IsCouplingLipschitzOn (Icc 0 1) G 1 := (isCouplingLipschitzOn_iff _ _ _).mpr
    ⟨zero_le_one, fun x₁ _ y₁ _ x₂ _ y₂ _ ↦ by
      have h1 : |G x₁ y₁ - G x₂ y₂| ≤ |y₁ - y₂| := by
        dsimp only [G]; rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg (y₁ - y₂)]
      simpa only [one_mul] using
        h1.trans (Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg (x₁ - x₂)]))⟩
  have hg : g ∈ invariantDomain (Icc 0 1) 2 := (mem_invariantDomain_iff _ _ _).mpr <| by
    filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) (volume : Measure I) (1 / 2 : ℝ)] with y hy
    rw [hy, Function.const_apply]; norm_num
  have ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ f 0 + s * G 0 v := fun s hs v hv ↦ by
    dsimp only [f, G]; nlinarith [hs.1, hv.1]
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, f 1 + s * G 1 v ≤ 0 := fun s hs v hv ↦ by
    dsimp only [f, G]; nlinarith [hs.1, hs.2, hv.1, hv.2]
  have hβ_mem : β ∈ Icc (0 : ℝ) 1 := by
    have hs : ∀ y : I, graphonWeightedDegree W y = 1 / 2 := fun y ↦ by
      rw [graphonWeightedDegree_def]; simp [W]
    have hcongr : (fun y : I ↦ graphonWeightedDegree W y *
        (graphonWeightedDegreeLp W : I → ℝ) y) =ᵐ[volume] fun _ : I ↦ (1 / 4 : ℝ) := by
      filter_upwards [coeFn_graphonWeightedDegreeLp W] with y hy; rw [hy, hs y]; norm_num
    have hnum : ∫ y : I, graphonWeightedDegree W y *
        (graphonWeightedDegreeLp W : I → ℝ) y = 1 / 4 := by
      rw [integral_congr_ae hcongr]; simp [measureReal_def]
    have hden : ∫ y : I, graphonWeightedDegree W y = 1 / 2 := by simp [hs, measureReal_def]
    dsimp only [β]; rw [gbbOp_def, hnum, hden]; norm_num
  exact ⟨hg, cellAvgStep_mem_Icc 2 g hg,
    ⟨_, isGraphonSolutionOn_graphonSolutionOn 0 1 zero_le_one f G hf hG W 2
      (isPositivelyInvariantDomain_of_inward_pointwise zero_le_one f G hf hG W 2 ha hb) 1 hg⟩,
    ⟨_, isFiniteNetworkSolutionOn_of_inward_pointwise zero_le_one f G hf hG A₂
      (fun i j ↦ (inducedBlockMatrix W 2 i j).2) ha hb 1 (cellAvgStep_mem_Icc 2 g hg)⟩,
    ⟨_, isGBBReducedSolutionOn_of_inward zero_le_one f G hf hG β
      (ha β hβ_mem 0 ⟨le_rfl, zero_le_one⟩)
      (hb β hβ_mem 1 ⟨zero_le_one, le_rfl⟩) 1 (by norm_num)⟩⟩

/-- Non-vacuity witness for bounded-domain weak solutions (`IsWeakSolutionOn`) and the `T = 0`
case of `theorem_dim_red_convergence_cellAvg_invariant` on `[0, 1]`. -/
theorem witness_invariant_weak_solution_pipeline :
    let f : ℝ → ℝ := fun x ↦ -x
    let G : ℝ → ℝ → ℝ := fun _ y ↦ y / 2
    let W : Graphon I (volume : Measure I) := Graphon.const volume ⟨1 / 2, by norm_num, by norm_num⟩
    let g : Lp ℝ 2 (volume : Measure I) := Lp.const 2 volume (1 / 2)
    (∃ u : TauCeti.EvolutionSpace (ContinuousLinearMap.id ℝ (Lp ℝ 2 (volume : Measure I))) 0 1,
      IsWeakSolutionOn (Icc 0 1) f G W one_pos g u) ∧
    ∃ (x : ℝ → Lp ℝ 2 (volume : Measure I)) (xN : (N : ℕ) → ℝ → Fin (N + 1) → ℝ),
      IsGraphonSolutionOn (Icc 0 1) f G W 2 0 g x ∧
        (∀ N : ℕ, IsFiniteNetworkSolutionOn (Icc 0 1) f G
          (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)) 0
          (cellAvgStep (N + 1) g) (xN N)) ∧
        Filter.Tendsto (fun N : ℕ ↦ ⨆ t : Icc (0 : ℝ) 0,
          |gbbDiscreteOp (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)) (xN N t.1) -
            gbbOp W (x t.1)|) atTop (𝓝 0) := by
  intro f G W g
  have hf : IsSelfLipschitzOn (Icc 0 1) f 1 := (isSelfLipschitzOn_iff _ _ _).mpr ⟨zero_le_one,
    fun x _ x' _ ↦ by dsimp only [f]; rw [neg_sub_neg, abs_sub_comm, one_mul]⟩
  have hG : IsCouplingLipschitzOn (Icc 0 1) G 1 := (isCouplingLipschitzOn_iff _ _ _).mpr
    ⟨zero_le_one, fun x₁ _ y₁ _ x₂ _ y₂ _ ↦ by
      have h1 : |G x₁ y₁ - G x₂ y₂| ≤ |y₁ - y₂| := by
        dsimp only [G]; rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg (y₁ - y₂)]
      simpa only [one_mul] using
        h1.trans (Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg (x₁ - x₂)]))⟩
  have hg : g ∈ invariantDomain (Icc 0 1) 2 := (mem_invariantDomain_iff _ _ _).mpr <| by
    filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) (volume : Measure I) (1 / 2 : ℝ)] with y hy
    rw [hy, Function.const_apply]; norm_num
  have ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ f 0 + s * G 0 v := fun s hs v hv ↦ by
    dsimp only [f, G]; nlinarith [hs.1, hv.1]
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, f 1 + s * G 1 v ≤ 0 := fun s hs v hv ↦ by
    dsimp only [f, G]; nlinarith [hs.1, hs.2, hv.1, hv.2]
  have hinv := isPositivelyInvariantDomain_of_inward_pointwise zero_le_one f G hf hG W 2 ha hb
  let x0 : ℝ → Lp ℝ 2 (volume : Measure I) := graphonSolutionOn 0 1 zero_le_one f G hf hG W 2 g
  have hx1 := isGraphonSolutionOn_graphonSolutionOn 0 1 zero_le_one f G hf hG W 2 hinv 1 hg
  have huEx :=
    isWeakSolutionOn_of_isGraphonSolutionOn zero_le_one f G hf hG W one_pos g x0 hx1
  have hx0 := isGraphonSolutionOn_graphonSolutionOn 0 1 zero_le_one f G hf hG W 2 hinv 0 hg
  let xN0 : (N : ℕ) → ℝ → Fin (N + 1) → ℝ := fun N ↦
    finiteNetworkSolution (extendSelfIcc 0 1 f) (extendCouplingIcc 0 1 G)
      (isSelfLipschitz_extendSelfIcc zero_le_one hf)
      (isCouplingLipschitz_extendCouplingIcc zero_le_one hG)
      (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
      (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2)
      (cellAvgStep (N + 1) g)
  have hxN0 : ∀ N : ℕ, IsFiniteNetworkSolutionOn (Icc 0 1) f G
      (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ)) 0 (cellAvgStep (N + 1) g)
      (xN0 N) := fun N ↦
    isFiniteNetworkSolutionOn_of_inward_pointwise zero_le_one f G hf hG
      (fun i j ↦ (inducedBlockMatrix W (N + 1) i j : ℝ))
      (fun i j ↦ (inducedBlockMatrix W (N + 1) i j).2) ha hb 0 (cellAvgStep_mem_Icc (N + 1) g hg)
  have hW_pos : 0 < ∫ p : I × I, W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)) := by
    simp [W, measureReal_def]
  exact ⟨huEx.imp (fun _ h ↦ h.1), x0, xN0, hx0, hxN0,
    theorem_dim_red_convergence_cellAvg_invariant zero_le_one f G hf hG le_rfl W hW_pos g x0 hx0
      xN0 hxN0⟩

end Papers.arxiv_2503_17268
