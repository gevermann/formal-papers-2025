/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saverio Salzo, "The iterates of FISTA
   converge even under inexact computations and stochastic gradients", arXiv:2511.12665 (v4),
   https://arxiv.org/abs/2511.12665. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2511_12665.BasicFacts
public import Papers.arxiv_2511_12665.Defs
public import Papers.arxiv_2511_12665.ParametersAndPrep
public import Papers.arxiv_2511_12665.StochasticDefs
public import Papers.arxiv_2511_12665.StochasticOracle

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# One-Step Transition Kernel and Energy Recursion for Stochastic FISTA

This module develops the auxiliary sequences `(v_k)`, `(w_k)`, the state Lyapunov energy
`stochEnergyState`, the one-step transition kernel `stochStepEnergy`, and its one-step expectation
recursion `stochStepEnergy_integral_le` used in the proof of Theorem 3.13
(`\label{thm:composite_fista_general}`, Section 3.3 lines 1330–1495 of `arXiv:2511.12665v4`).

## Source correspondence

Read against `Iterates_of_Inexact_FISTA_v4.tex`
(`arXiv:2511.12665v4`, compiled up to `\end{document}` at line 2139):

* Auxiliary sequences `(v_k)` and `(w_k)` (lines 1336–1370): `stochV`, `stochV_eq_add_smul`,
  `stochY_eq_v`, `stochV_succ_eq`, `stochW`, `stochV_w_relations`.
* One-step energy kernel and expectation recursion (lines 1375–1495): `stochEnergyState`,
  `stochStepEnergy`, `stochStepEnergy_eq_energyState_succ`, `measurable_stochStepEnergy`,
  `stochStepEnergy_nonneg`, `stochEnergyState_nonneg`, `stochStepEnergy_integral_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2511_12665

private lemma lowerSemicontinuous_measurable {H : Type*} [TopologicalSpace H]
    [MeasurableSpace H] [BorelSpace H] {g : H → EReal} (hg : LowerSemicontinuous g) :
    Measurable g :=
  hg.measurable

private lemma isStochOracleAssump_map {H Ω Z : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {ζ : Ω → Z}
    {uHat : H → Z → H} {Δ Γ : Set ℝ} {ρ σ τ χ : ℝ}
    (hass : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ) :
    IsStochOracleAssump (P.map ζ) f g id uHat Δ Γ ρ σ τ χ := by
  have hid : IdentDistrib id ζ (P.map ζ) P :=
    ⟨aemeasurable_id, hass.base.measurable_zeta.aemeasurable, Measure.map_id⟩
  have hbase := isStochOracleBase_iff.mp hass.base
  refine isStochOracleAssump_iff.mpr ⟨?_, hass.one_le_rho, hass.nonneg_sigma, hass.nonneg_tau,
    hass.nonneg_chi, ?_, ?_⟩
  · refine isStochOracleBase_iff.mpr ⟨measurable_id, hass.base.measurable_uHat, fun x ↦ ?_,
      hass.base.nonempty_delta, hbase.2.2.2.2.1, hass.base.nonempty_gamma,
      hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2⟩
    have hcomp_u : IdentDistrib (fun z ↦ uHat x z) (fun ω ↦ uHat x (ζ ω)) (P.map ζ) P :=
      hid.comp (hass.base.measurable_uHat.comp (measurable_const.prodMk measurable_id))
    refine ⟨?_, ?_⟩
    · exact hcomp_u.norm.pow.integrable_iff.mpr (hass.base.integrable_sq_uHat x)
    · have hint_eq : ∫ z, uHat x z ∂(P.map ζ) = ∫ ω, uHat x (ζ ω) ∂P := hcomp_u.integral_eq
      dsimp only [id_eq]
      rw [hint_eq, hass.base.integral_uHat x]
  · intro γ hγ y
    have hγ_pos := hass.base.pos_of_mem_gamma hγ
    let γNN : ℝ≥0 := ⟨γ, hγ_pos.le⟩
    have hγNN : 0 < γNN := hγ_pos
    have hmeas_G : Measurable (fun z ↦ stochGradMap g uHat γ y z) := by
      have hm_u : Measurable (fun z ↦ uHat y z) :=
        hass.base.measurable_uHat.comp (measurable_const.prodMk measurable_id)
      have hcont_prox : Continuous (TauCeti.proximalMap g γNN) :=
        (TauCeti.lipschitzWith_proximalMap hF.proper_g hF.convex_g hF.lsc_g hγNN).continuous
      have heq : (fun z ↦ stochGradMap g uHat γ y z) =
          fun z ↦ γ⁻¹ • (y - TauCeti.proximalMap g γNN (y - γ • uHat y z)) :=
        funext fun z ↦ stochGradMap_of_pos g uHat hγ_pos y z
      rw [heq]
      exact ((continuous_const.sub (hcont_prox.comp
        (continuous_const.sub (continuous_const_smul γ)))).const_smul γ⁻¹).measurable.comp hm_u
    have hmeas_Err : Measurable (fun z ↦ uHat y z - gradient f y) :=
      (hass.base.measurable_uHat.comp (measurable_const.prodMk measurable_id)).sub measurable_const
    have hcomp_in : ∫ z, ⟪stochGradMap g uHat γ y z, uHat y z - gradient f y⟫ ∂(P.map ζ) =
        ∫ ω, ⟪stochGradMap g uHat γ y (ζ ω), uHat y (ζ ω) - gradient f y⟫ ∂P :=
      (hid.comp (continuous_inner.measurable.comp (hmeas_G.prodMk hmeas_Err))).integral_eq
    have hcomp_sq : ∫ z, ‖stochGradMap g uHat γ y z‖ ^ 2 ∂(P.map ζ) =
        ∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P :=
      (hid.comp (hmeas_G.norm.pow_const 2)).integral_eq
    dsimp only [id_eq]
    rw [hcomp_in, hcomp_sq]
    exact hass.growth_bound hγ y
  · intro γ hγ δ hδ y
    have hγ_pos := hass.base.pos_of_mem_gamma hγ
    let γNN : ℝ≥0 := ⟨γ, hγ_pos.le⟩
    have hγNN : 0 < γNN := hγ_pos
    have hmeas_G : Measurable (fun z ↦ stochGradMap g uHat γ y z) := by
      have hm_u : Measurable (fun z ↦ uHat y z) :=
        hass.base.measurable_uHat.comp (measurable_const.prodMk measurable_id)
      have hcont_prox : Continuous (TauCeti.proximalMap g γNN) :=
        (TauCeti.lipschitzWith_proximalMap hF.proper_g hF.convex_g hF.lsc_g hγNN).continuous
      have heq : (fun z ↦ stochGradMap g uHat γ y z) =
          fun z ↦ γ⁻¹ • (y - TauCeti.proximalMap g γNN (y - γ • uHat y z)) :=
        funext fun z ↦ stochGradMap_of_pos g uHat hγ_pos y z
      rw [heq]
      exact ((continuous_const.sub (hcont_prox.comp
        (continuous_const.sub (continuous_const_smul γ)))).const_smul γ⁻¹).measurable.comp hm_u
    have hmeas_Err : Measurable (fun z ↦ uHat y z - gradient f y) :=
      (hass.base.measurable_uHat.comp (measurable_const.prodMk measurable_id)).sub measurable_const
    have hcomp_norm : ∫ z, ‖uHat y z - gradient f y‖ ∂(P.map ζ) =
        ∫ ω, ‖uHat y (ζ ω) - gradient f y‖ ∂P :=
      (hid.comp hmeas_Err.norm).integral_eq
    have hcomp_sq : ∫ z, ‖stochGradMap g uHat γ y z‖ ^ 2 ∂(P.map ζ) =
        ∫ ω, ‖stochGradMap g uHat γ y (ζ ω)‖ ^ 2 ∂P :=
      (hid.comp (hmeas_G.norm.pow_const 2)).integral_eq
    dsimp only [id_eq]
    rw [hcomp_norm, hcomp_sq]
    exact hass.delta_norm_bound hγ hδ y

/-! ### Auxiliary sequences `v_k` and `w_k` -/

/-- Auxiliary anchor sequence `v_k` for inexact stochastic FISTA (`v_0 = y_0` and
`v_{k+1} = x_k + (t_k / ρ) (x_{k+1} - y_k) + t_k (y_k - x_k)`). -/
@[expose] def stochV {H Ω : Type*} [AddCommGroup H] [Module ℝ H] (t : ℕ → ℝ) (ρ : ℝ)
    (x y : ℕ → Ω → H) : ℕ → Ω → H
  | 0 => y 0
  | k + 1 => fun ω ↦
      x k ω + (ρ⁻¹ * t k) • (x (k + 1) ω - y k ω) + t k • (y k ω - x k ω)

/-- Closed-form identity `v_k = x_k + t_k (y_k - x_k)` under `IsInexactStochFISTA`. -/
lemma stochV_eq_add_smul {H Ω Z : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] {g : H → EReal} {uHat : H → Z → H} {proxOp : ℝ → ℝ → H → H}
    {Δ Γ : Set ℝ} {γ t δ : ℕ → ℝ} {ρ : ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}
    (halg : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y) (k : ℕ) (ω : Ω) :
    stochV t ρ x y k ω = x k ω + t k • (y k ω - x k ω) := by
  cases k with
  | zero =>
    simp [stochV, halg.weights.zero_eq]
  | succ m =>
    have ht_ne : t (m + 1) ≠ 0 := halg.weights.ne_zero (m + 1)
    rw [halg.y_succ m ω]
    dsimp [stochV]
    have h1 : t (m + 1) * ((t m - 1) / t (m + 1)) = t m - 1 := mul_div_cancel₀ _ ht_ne
    have h2 : t (m + 1) * ((t m / t (m + 1)) * (ρ⁻¹ - 1)) = t m * (ρ⁻¹ - 1) := by
      calc t (m + 1) * ((t m / t (m + 1)) * (ρ⁻¹ - 1))
          = (t (m + 1) * (t m / t (m + 1))) * (ρ⁻¹ - 1) := by ring
        _ = t m * (ρ⁻¹ - 1) := by rw [mul_div_cancel₀ _ ht_ne]
    simp only [smul_add, smul_sub, sub_smul, one_smul, smul_smul, h1, h2]
    module

/-- Convex combination representation `y_k = (1 - t_k⁻¹) x_k + t_k⁻¹ v_k`. -/
lemma stochY_eq_v {H Ω Z : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] {g : H → EReal} {uHat : H → Z → H} {proxOp : ℝ → ℝ → H → H}
    {Δ Γ : Set ℝ} {γ t δ : ℕ → ℝ} {ρ : ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}
    (halg : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y) (k : ℕ) (ω : Ω) :
    y k ω = (1 - (t k)⁻¹) • x k ω + (t k)⁻¹ • stochV t ρ x y k ω := by
  have ht_ne : t k ≠ 0 := halg.weights.ne_zero k
  rw [stochV_eq_add_smul halg k ω]
  simp only [smul_add, smul_sub, sub_smul, one_smul, smul_smul, inv_mul_cancel₀ ht_ne]
  abel

/-- One-step update `v_{k+1} = v_k + (t_k / ρ) (x_{k+1} - y_k)`. -/
lemma stochV_succ_eq {H Ω Z : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] {g : H → EReal} {uHat : H → Z → H} {proxOp : ℝ → ℝ → H → H}
    {Δ Γ : Set ℝ} {γ t δ : ℕ → ℝ} {ρ : ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}
    (halg : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y) (k : ℕ) (ω : Ω) :
    stochV t ρ x y (k + 1) ω =
      stochV t ρ x y k ω + (ρ⁻¹ * t k) • (x (k + 1) ω - y k ω) := by
  rw [stochV_eq_add_smul halg k ω]
  dsimp [stochV]
  abel

/-- Auxiliary sequence `w_k = x_k + t_k (x_{k+1} - x_k)` relating `(x_k)` and `(v_k)`. -/
def stochW {H Ω : Type*} [AddCommGroup H] [Module ℝ H] (t : ℕ → ℝ)
    (x : ℕ → Ω → H) (k : ℕ) (ω : Ω) : H :=
  x k ω + t k • (x (k + 1) ω - x k ω)

/-- Defining formula for `stochW`. -/
theorem stochW_def {H Ω : Type*} [AddCommGroup H] [Module ℝ H] (t : ℕ → ℝ)
    (x : ℕ → Ω → H) (k : ℕ) (ω : Ω) :
    stochW t x k ω = x k ω + t k • (x (k + 1) ω - x k ω) := by rfl

/-- Identities connecting `v_{k+1}`, `v_k`, `w_k`, `x_{k+1}`, and `x_k`. -/
lemma stochV_w_relations {H Ω Z : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace H] {g : H → EReal} {uHat : H → Z → H} {proxOp : ℝ → ℝ → H → H}
    {Δ Γ : Set ℝ} {γ t δ : ℕ → ℝ} {ρ : ℝ} {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}
    (halg : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y) (k : ℕ) (ω : Ω) :
    stochV t ρ x y (k + 1) ω =
      stochV t ρ x y k ω + ρ⁻¹ • (stochW t x k ω - stochV t ρ x y k ω) ∧
    stochW t x k ω =
      stochV t ρ x y k ω + ρ • (stochV t ρ x y (k + 1) ω - stochV t ρ x y k ω) ∧
    x (k + 1) ω = (1 - (t k)⁻¹) • x k ω + (t k)⁻¹ • stochW t x k ω := by
  have hρ_ne : ρ ≠ 0 := (zero_lt_one.trans_le halg.one_le_rho).ne'
  have ht_ne : t k ≠ 0 := halg.weights.ne_zero k
  have hv_k := stochV_eq_add_smul halg k ω
  have hv_succ := stochV_succ_eq halg k ω
  have h1 : stochV t ρ x y (k + 1) ω =
      stochV t ρ x y k ω + ρ⁻¹ • (stochW t x k ω - stochV t ρ x y k ω) := by
    rw [hv_succ, hv_k]
    dsimp [stochW]
    simp only [smul_add, smul_sub, smul_smul]
    abel
  have h2 : stochW t x k ω =
      stochV t ρ x y k ω + ρ • (stochV t ρ x y (k + 1) ω - stochV t ρ x y k ω) := by
    rw [h1]
    simp only [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hρ_ne, one_smul]
    abel
  have h3 : x (k + 1) ω = (1 - (t k)⁻¹) • x k ω + (t k)⁻¹ • stochW t x k ω := by
    dsimp [stochW]
    simp only [smul_add, smul_sub, sub_smul, one_smul, smul_smul, inv_mul_cancel₀ ht_ne]
    abel
  exact ⟨h1, h2, h3⟩

/-! ### Energy state and one-step transition kernel -/

/-- State Lyapunov energy `E_k(xStar, (x_k, y_k))` at step `k`. -/
def stochEnergyState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (g : H → EReal) (γ t : ℕ → ℝ) (ρ : ℝ) (xStar : H) (k : ℕ) (xy : H × H) : ℝ :=
  (match k with
    | 0 => 0
    | m + 1 => 2 * ρ⁻¹ * γ m * t m ^ 2 * (TauCeti.compositeObj f g xy.1 - optVal f g)) +
    ‖(xy.1 + t k • (xy.2 - xy.1)) - xStar‖ ^ 2

/-- Defining formula for `stochEnergyState`. -/
theorem stochEnergyState_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (g : H → EReal) (γ t : ℕ → ℝ) (ρ : ℝ) (xStar : H) (k : ℕ) (xy : H × H) :
    stochEnergyState f g γ t ρ xStar k xy =
      (match k with
        | 0 => 0
        | m + 1 => 2 * ρ⁻¹ * γ m * t m ^ 2 * (TauCeti.compositeObj f g xy.1 - optVal f g)) +
        ‖(xy.1 + t k • (xy.2 - xy.1)) - xStar‖ ^ 2 := by rfl

/-- Deterministic one-step transition kernel mapping `((x_k, y_k), ζ_k)` to `E_{k+1}`. -/
@[expose] def stochStepEnergy {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → ℝ) (g : H → EReal) (uHat : H → Z → H) (proxOp : ℝ → ℝ → H → H)
    (γ t δ : ℕ → ℝ) (ρ : ℝ) (xStar : H) (k : ℕ) (xyz : (H × H) × Z) : ℝ :=
  let xPlus := proxOp (δ k) (γ k) (xyz.1.2 - γ k • uHat xyz.1.2 xyz.2)
  let vPrev := xyz.1.1 + t k • (xyz.1.2 - xyz.1.1)
  let vNext := vPrev + (ρ⁻¹ * t k) • (xPlus - xyz.1.2)
  2 * ρ⁻¹ * γ k * t k ^ 2 * (TauCeti.compositeObj f g xPlus - optVal f g) + ‖vNext - xStar‖ ^ 2

/-- Evaluation of `stochStepEnergy` on `((x k ω, y k ω), ζSeq k ω)` equals `E_{k+1}(ω)`. -/
lemma stochStepEnergy_eq_energyState_succ {H Ω Z : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace H] {f : H → ℝ} {g : H → EReal}
    {uHat : H → Z → H} {proxOp : ℝ → ℝ → H → H} {Δ Γ : Set ℝ} {γ t δ : ℕ → ℝ} {ρ : ℝ}
    {ζSeq : ℕ → Ω → Z} {x y : ℕ → Ω → H}
    (halg : IsInexactStochFISTA g uHat proxOp Δ Γ γ t δ ρ ζSeq x y)
    (xStar : H) (k : ℕ) (ω : Ω) :
    stochStepEnergy f g uHat proxOp γ t δ ρ xStar k ((x k ω, y k ω), ζSeq k ω) =
      stochEnergyState f g γ t ρ xStar (k + 1) (x (k + 1) ω, y (k + 1) ω) := by
  dsimp [stochStepEnergy, stochEnergyState]
  have hx : proxOp (δ k) (γ k) (y k ω - γ k • uHat (y k ω) (ζSeq k ω)) = x (k + 1) ω :=
    (halg.x_succ k ω).symm
  have hv : x k ω + t k • (y k ω - x k ω) + (ρ⁻¹ * t k) • (x (k + 1) ω - y k ω) =
      x (k + 1) ω + t (k + 1) • (y (k + 1) ω - x (k + 1) ω) := by
    rw [← stochV_eq_add_smul halg k ω, ← stochV_succ_eq halg k ω,
      stochV_eq_add_smul halg (k + 1) ω]
  rw [hx, hv]

/-- Joint Borel measurability of the one-step transition kernel `stochStepEnergy`. -/
lemma measurable_stochStepEnergy {H Z : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    [mZ : MeasurableSpace Z] {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {uHat : H → Z → H} (hu : Measurable (Function.uncurry uHat))
    {proxOp : ℝ → ℝ → H → H} {γ t δ : ℕ → ℝ} (k : ℕ) (hp : Measurable (proxOp (δ k) (γ k)))
    (ρ : ℝ) (xStar : H) :
    Measurable (stochStepEnergy f g uHat proxOp γ t δ ρ xStar k) := by
  have hy_m : Measurable (fun xyz : (H × H) × Z ↦ xyz.1.2) := measurable_snd.comp measurable_fst
  have hx_m : Measurable (fun xyz : (H × H) × Z ↦ xyz.1.1) := measurable_fst.comp measurable_fst
  have hz_m : Measurable (fun xyz : (H × H) × Z ↦ xyz.2) := measurable_snd
  have hu_m : Measurable (fun xyz : (H × H) × Z ↦ uHat xyz.1.2 xyz.2) :=
    hu.comp (hy_m.prodMk hz_m)
  have hadd : Measurable (fun p : H × H ↦ p.1 + p.2) := continuous_add.measurable
  have hsub : Measurable (fun p : H × H ↦ p.1 - p.2) := continuous_sub.measurable
  have hxPlus_m : Measurable (fun xyz : (H × H) × Z ↦
      proxOp (δ k) (γ k) (xyz.1.2 - γ k • uHat xyz.1.2 xyz.2)) :=
    hp.comp (hsub.comp (hy_m.prodMk (hu_m.const_smul (γ k))))
  have hg_m : Measurable g := lowerSemicontinuous_measurable hF.lsc_g
  have hcomp_m : Measurable (fun w : H ↦ TauCeti.compositeObj f g w - optVal f g) :=
    ((hF.smooth_f.continuous.measurable.add (hg_m.ereal_toReal)).sub measurable_const)
  have hvPrev_m : Measurable (fun xyz : (H × H) × Z ↦
      xyz.1.1 + t k • (xyz.1.2 - xyz.1.1)) :=
    hadd.comp (hx_m.prodMk ((hsub.comp (hy_m.prodMk hx_m)).const_smul (t k)))
  have hvNext_m : Measurable (fun xyz : (H × H) × Z ↦
      (xyz.1.1 + t k • (xyz.1.2 - xyz.1.1)) +
        (ρ⁻¹ * t k) • (proxOp (δ k) (γ k) (xyz.1.2 - γ k • uHat xyz.1.2 xyz.2) - xyz.1.2)) :=
    hadd.comp (hvPrev_m.prodMk ((hsub.comp (hxPlus_m.prodMk hy_m)).const_smul (ρ⁻¹ * t k)))
  exact ((hcomp_m.comp hxPlus_m).const_mul (2 * ρ⁻¹ * γ k * t k ^ 2)).add
    ((hsub.comp (hvNext_m.prodMk measurable_const)).norm.pow_const 2)

/-- Nonnegativity of the one-step transition kernel `stochStepEnergy`. -/
lemma stochStepEnergy_nonneg {H Z : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {uHat : H → Z → H} {proxOp : ℝ → ℝ → H → H}
    {γ t δ : ℕ → ℝ} {ρ : ℝ} (k : ℕ) (hγ : 0 < γ k) (hρ : 1 ≤ ρ)
    (hprox : ∀ z : H, IsInexactProx (fun w ↦ (γ k : EReal) * g w) z (proxOp (δ k) (γ k) z) (δ k))
    (xStar : H) (xyz : (H × H) × Z) :
    0 ≤ stochStepEnergy f g uHat proxOp γ t δ ρ xStar k xyz := by
  dsimp [stochStepEnergy]
  have hgx : g (proxOp (δ k) (γ k) (xyz.1.2 - γ k • uHat xyz.1.2 xyz.2)) ≠ ⊤ :=
    ne_top_of_isInexactProx_scaled hF.proper_g hγ (hprox _)
  have hr : 0 ≤ TauCeti.compositeObj f g
      (proxOp (δ k) (γ k) (xyz.1.2 - γ k • uHat xyz.1.2 xyz.2)) - optVal f g :=
    sub_nonneg.mpr (hF.optVal_le_compositeObj hgx)
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  exact add_nonneg (mul_nonneg (by positivity) hr) (sq_nonneg _)

/-- Nonnegativity of `stochEnergyState` whenever `k = 0` or `x_k ∈ dom(g)`. -/
lemma stochEnergyState_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {γ t : ℕ → ℝ} {ρ : ℝ} (hγ : ∀ k, 0 < γ k) (hρ : 1 ≤ ρ)
    (xStar : H) (k : ℕ) (xy : H × H) (hxy : k = 0 ∨ g xy.1 ≠ ⊤) :
    0 ≤ stochEnergyState f g γ t ρ xStar k xy := by
  dsimp [stochEnergyState]
  cases k with
  | zero => simp
  | succ m =>
    have hgx : g xy.1 ≠ ⊤ := hxy.resolve_left (Nat.succ_ne_zero m)
    have hr : 0 ≤ TauCeti.compositeObj f g xy.1 - optVal f g :=
      sub_nonneg.mpr (hF.optVal_le_compositeObj hgx)
    have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
    have hγm : 0 < γ m := hγ m
    exact add_nonneg (mul_nonneg (by positivity) hr) (sq_nonneg _)

/-- Pointwise descent inequality for the one-step transition kernel `stochStepEnergy`. -/
private lemma stochStepEnergy_pointwise_le {H Z : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {uHat : H → Z → H} {proxOp : ℝ → ℝ → H → H}
    {γ t δ : ℕ → ℝ} {ρ : ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_succ : ∀ k, γ (k + 1) ≤ γ k)
    (hγ_ub : ∀ k, γ k ≤ 1 / (ρ * L)) (hρ : 1 ≤ ρ)
    (ht : TauCeti.IsNesterovWeightSeq t) (hδ_nonneg : ∀ k, 0 ≤ δ k)
    (hprox_opt : ∀ k z, IsInexactProx (fun w ↦ (γ k : EReal) * g w) z (proxOp (δ k) (γ k) z) (δ k))
    {xStar : H} (hxStar : xStar ∈ optSet f g) (k : ℕ) (xy : H × H) (hxy : k = 0 ∨ g xy.1 ≠ ⊤)
    (z : Z) :
    let ϑ : ℝ := 1 - ρ⁻¹
    let xPrev : H := xy.1
    let yCur : H := xy.2
    let vPrev : H := xPrev + t k • (yCur - xPrev)
    let xPlus : H := proxOp (δ k) (γ k) (yCur - γ k • uHat yCur z)
    let vNext : H := vPrev + (ρ⁻¹ * t k) • (xPlus - yCur)
    let Gtilde : H := (γ k)⁻¹ • (yCur - xPlus)
    let bHat : H := uHat yCur z - gradient f yCur
    stochStepEnergy f g uHat proxOp γ t δ ρ xStar k (xy, z) ≤
      stochEnergyState f g γ t ρ xStar k xy -
        2 * ϑ * (γ k ^ 2 * t k ^ 2 / ρ) * ‖Gtilde‖ ^ 2 -
        2 * (γ k * t k / ρ) * ⟪vPrev - xStar, bHat⟫ +
        2 * (γ k ^ 2 * t k ^ 2 / ρ) * ⟪Gtilde, bHat⟫ +
        2 * t k * (1 - ρ⁻¹) * δ k * ‖vPrev - xStar‖ +
        2 * t k * δ k * ‖vNext - xStar‖ +
        t k ^ 2 * δ k ^ 2 / ρ := by
  intro ϑ xPrev yCur vPrev xPlus vNext Gtilde bHat
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hγk : 0 < γ k := hγ_pos k
  have hδk : 0 ≤ δ k := hδ_nonneg k
  have htk_pos : 0 < t k := ht.pos k
  have htk_ne : t k ≠ 0 := ht.ne_zero k
  let zConv : H := (1 - (t k)⁻¹) • xPrev + (t k)⁻¹ • xStar
  have hgzConv : g zConv ≠ ⊤ := by
    cases k with
    | zero =>
      have hz0 : zConv = xStar := by simp [zConv, ht.zero_eq]
      rw [hz0]; exact hF.g_ne_top_of_mem_optSet hxStar
    | succ m =>
      have hxPrev_top : g xPrev ≠ ⊤ := hxy.resolve_left (Nat.succ_ne_zero m)
      have h0 : 0 ≤ 1 - (t (m + 1))⁻¹ :=
        sub_nonneg.mpr (inv_le_one_of_one_le₀ (ht.one_le (m + 1)))
      have h1 : 0 ≤ (t (m + 1))⁻¹ := inv_nonneg.mpr (ht.nonneg (m + 1))
      exact hF.convexOn_compositeObj.1 hxPrev_top (hF.g_ne_top_of_mem_optSet hxStar) h0 h1 (by ring)
  have hFzConv : TauCeti.compositeObj f g zConv - optVal f g ≤
      (1 - (t k)⁻¹) * (TauCeti.compositeObj f g xPrev - optVal f g) := by
    cases k with
    | zero =>
      have hz0 : zConv = xStar := by simp [zConv, ht.zero_eq]
      rw [hz0, hF.compositeObj_eq_optVal_of_mem_optSet hxStar, ht.zero_eq]; simp
    | succ m =>
      have hxPrev_top : g xPrev ≠ ⊤ := hxy.resolve_left (Nat.succ_ne_zero m)
      have h0 : 0 ≤ 1 - (t (m + 1))⁻¹ :=
        sub_nonneg.mpr (inv_le_one_of_one_le₀ (ht.one_le (m + 1)))
      have h1 : 0 ≤ (t (m + 1))⁻¹ := inv_nonneg.mpr (ht.nonneg (m + 1))
      have hconv := hF.convexOn_compositeObj.2 hxPrev_top (hF.g_ne_top_of_mem_optSet hxStar)
        h0 h1 (by ring)
      rw [smul_eq_mul, smul_eq_mul, hF.compositeObj_eq_optVal_of_mem_optSet hxStar] at hconv
      dsimp only [zConv]; linarith
  have hyCur_z : yCur - zConv = (t k)⁻¹ • (vPrev - xStar) := by
    dsimp [vPrev, zConv]
    simp only [smul_add, smul_sub, sub_smul, one_smul, smul_smul, inv_mul_cancel₀ htk_ne]
    abel
  have hxPlus_z_v : xPlus - zConv =
      (t k)⁻¹ • ((1 - ρ) • (vPrev - xStar) + ρ • (vNext - xStar)) := by
    have hcomb : xPlus - ((1 - (t k)⁻¹) • xPrev + (t k)⁻¹ • xStar) =
        (t k)⁻¹ • ((1 - ρ) • (xPrev + t k • (yCur - xPrev) - xStar) +
          ρ • (xPrev + t k • (yCur - xPrev) + (ρ⁻¹ * t k) • (xPlus - yCur) - xStar)) := by
      have h1 : (1 - ρ) • (xPrev + t k • (yCur - xPrev) - xStar) +
          ρ • (xPrev + t k • (yCur - xPrev) + (ρ⁻¹ * t k) • (xPlus - yCur) - xStar) =
          (xPrev - xStar) + t k • (xPlus - xPrev) := by
        simp only [smul_add, smul_sub, sub_smul, one_smul, smul_smul,
          ← mul_assoc ρ ρ⁻¹, mul_inv_cancel₀ hρ_ne, one_mul]
        module
      rw [h1, smul_add, smul_sub, smul_smul, inv_mul_cancel₀ htk_ne, one_smul, sub_smul, one_smul]
      abel
    exact hcomb
  have hxPlus_z_G : xPlus - zConv = (t k)⁻¹ • (vPrev - xStar) - γ k • Gtilde := by
    have h1 : xPlus = yCur - γ k • Gtilde := by
      dsimp [Gtilde]
      simp only [smul_sub, smul_smul, mul_inv_cancel₀ hγk.ne', one_smul]
      abel
    rw [h1, show yCur - γ k • Gtilde - zConv = (yCur - zConv) - γ k • Gtilde by abel, hyCur_z]
  have hvNext_G : vNext = vPrev - (γ k * t k / ρ) • Gtilde := by
    dsimp [vNext, Gtilde]
    have hc : ρ⁻¹ * t k = (γ k * t k / ρ) * (γ k)⁻¹ := by field_simp
    rw [hc, mul_smul, ← neg_sub yCur xPlus, smul_neg, smul_neg, ← sub_eq_add_neg]
  have hprox_z : IsInexactProx (fun w ↦ (γ k : EReal) * g w)
      (yCur - γ k • (gradient f yCur + bHat)) xPlus (δ k) := by
    have hid : gradient f yCur + bHat = uHat yCur z := by dsimp [bHat]; abel
    rw [hid]; exact hprox_opt k _
  obtain ⟨_, δ₁, δ₂, hδ₁, hδ₂, hsum12, e, he, hdesc_all⟩ :=
    inexactProxGrad_descent_ineq hF.convex_f hF.smooth_f hF.proper_g hF.convex_g hF.lsc_g
      hγk hprox_z
  have hδ₁_le : δ₁ ≤ δ k :=
    (abs_le_of_sq_le_sq' (by linarith only [hsum12, sq_nonneg δ₂]) hδk).2
  have hδ₂_le : δ₂ ≤ δ k :=
    (abs_le_of_sq_le_sq' (by linarith only [hsum12, sq_nonneg δ₁]) hδk).2
  have hdesc := hdesc_all zConv hgzConv
  have hyx : yCur - xPlus = γ k • Gtilde := by
    dsimp [Gtilde]; simp only [smul_sub, smul_smul, mul_inv_cancel₀ hγk.ne', one_smul]
  have hnorm_diff : ‖yCur - zConv‖ ^ 2 - ‖xPlus - zConv‖ ^ 2 =
      (ρ / t k ^ 2) * (‖vPrev - xStar‖ ^ 2 - ‖vNext - xStar‖ ^ 2) +
        γ k ^ 2 * (ρ⁻¹ - 1) * ‖Gtilde‖ ^ 2 := by
    have hcomb_sq : ∀ u w : H, ‖(1 - ρ) • u + ρ • w‖ ^ 2 =
        (1 - ρ) * ‖u‖ ^ 2 + ρ * ‖w‖ ^ 2 - (1 - ρ) * ρ * ‖u - w‖ ^ 2 := by
      intro u w
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        norm_sub_sq_real]
      ring
    rw [hyCur_z, hxPlus_z_v, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr htk_pos.le), mul_pow, mul_pow, hcomb_sq]
    have huw : (vPrev - xStar) - (vNext - xStar) = (γ k * t k / ρ) • Gtilde := by
      rw [hvNext_G]; abel
    rw [huw, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    field_simp [htk_ne, hρ_ne]
    ring
  have hinner_split : ⟪xPlus - zConv, e - γ k • bHat⟫ =
      ⟪xPlus - zConv, e⟫ - γ k * ⟪xPlus - zConv, bHat⟫ := by
    rw [inner_sub_right, real_inner_smul_right]
  have hb_term : -2 * γ k * ⟪xPlus - zConv, bHat⟫ =
      -2 * (γ k / t k) * ⟪vPrev - xStar, bHat⟫ + 2 * γ k ^ 2 * ⟪Gtilde, bHat⟫ := by
    rw [hxPlus_z_G, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have he_term : 2 * ⟪xPlus - zConv, e⟫ ≤
      2 * (ρ - 1) * δ k / t k * ‖vPrev - xStar‖ +
        2 * ρ * δ k / t k * ‖vNext - xStar‖ := by
    rw [hxPlus_z_v, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    have h1 : (1 - ρ) * ⟪vPrev - xStar, e⟫ ≤ (ρ - 1) * δ k * ‖vPrev - xStar‖ := by
      have habs : |⟪vPrev - xStar, e⟫| ≤ ‖vPrev - xStar‖ * ‖e‖ := abs_real_inner_le_norm _ _
      have hneg : -(ρ - 1) * ⟪vPrev - xStar, e⟫ ≤ (ρ - 1) * (‖vPrev - xStar‖ * δ k) := by
        have hρ1 : 0 ≤ ρ - 1 := sub_nonneg.mpr hρ
        have hle1 : -⟪vPrev - xStar, e⟫ ≤ ‖vPrev - xStar‖ * δ k :=
          (neg_le_abs _).trans (habs.trans (mul_le_mul_of_nonneg_left
            (he.trans hδ₂_le) (norm_nonneg _)))
        calc -(ρ - 1) * ⟪vPrev - xStar, e⟫
            = (ρ - 1) * -⟪vPrev - xStar, e⟫ := by ring
          _ ≤ (ρ - 1) * (‖vPrev - xStar‖ * δ k) := mul_le_mul_of_nonneg_left hle1 hρ1
      linarith only [hneg]
    have h2 : ρ * ⟪vNext - xStar, e⟫ ≤ ρ * δ k * ‖vNext - xStar‖ := by
      have hle2 : ⟪vNext - xStar, e⟫ ≤ ‖vNext - xStar‖ * δ k :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (he.trans hδ₂_le) (norm_nonneg _))
      calc ρ * ⟪vNext - xStar, e⟫ ≤ ρ * (‖vNext - xStar‖ * δ k) :=
            mul_le_mul_of_nonneg_left hle2 hρ_pos.le
        _ = ρ * δ k * ‖vNext - xStar‖ := by ring
    have hinv_nonneg : 0 ≤ (t k)⁻¹ := inv_nonneg.mpr htk_pos.le
    calc 2 * ((t k)⁻¹ * ((1 - ρ) * ⟪vPrev - xStar, e⟫ + ρ * ⟪vNext - xStar, e⟫))
        ≤ 2 * ((t k)⁻¹ * ((ρ - 1) * δ k * ‖vPrev - xStar‖ +
            ρ * δ k * ‖vNext - xStar‖)) := by gcongr
      _ = 2 * (ρ - 1) * δ k / t k * ‖vPrev - xStar‖ +
            2 * ρ * δ k / t k * ‖vNext - xStar‖ := by ring
  have hquad_G : -(1 - γ k * L) * ‖yCur - xPlus‖ ^ 2 +
      γ k ^ 2 * (ρ⁻¹ - 1) * ‖Gtilde‖ ^ 2 ≤
      -2 * ϑ * γ k ^ 2 * ‖Gtilde‖ ^ 2 := by
    rw [hyx, norm_smul, Real.norm_of_nonneg hγk.le, mul_pow]
    have hγL_le : γ k * L ≤ ρ⁻¹ := by
      have h1 := mul_le_mul_of_nonneg_right (hγ_ub k) hF.pos_L.le
      have hid : 1 / (ρ * L) * L = ρ⁻¹ := by field_simp [hρ_ne, hF.pos_L.ne']
      linarith only [h1, hid]
    have hcoef : -(1 - γ k * L) + (ρ⁻¹ - 1) ≤ -2 * ϑ := by dsimp [ϑ]; linarith only [hγL_le]
    calc -(1 - γ k * L) * (γ k ^ 2 * ‖Gtilde‖ ^ 2) + γ k ^ 2 * (ρ⁻¹ - 1) * ‖Gtilde‖ ^ 2
        = (-(1 - γ k * L) + (ρ⁻¹ - 1)) * (γ k ^ 2 * ‖Gtilde‖ ^ 2) := by ring
      _ ≤ (-2 * ϑ) * (γ k ^ 2 * ‖Gtilde‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = -2 * ϑ * γ k ^ 2 * ‖Gtilde‖ ^ 2 := by ring
  have hdesc_scaled : 2 * γ k * ((TauCeti.compositeObj f g xPlus - optVal f g) -
      (TauCeti.compositeObj f g zConv - optVal f g)) ≤
      (ρ / t k ^ 2) * (‖vPrev - xStar‖ ^ 2 - ‖vNext - xStar‖ ^ 2) -
        2 * ϑ * γ k ^ 2 * ‖Gtilde‖ ^ 2 -
        2 * (γ k / t k) * ⟪vPrev - xStar, bHat⟫ +
        2 * γ k ^ 2 * ⟪Gtilde, bHat⟫ +
        2 * (ρ - 1) * δ k / t k * ‖vPrev - xStar‖ +
        2 * ρ * δ k / t k * ‖vNext - xStar‖ + δ k ^ 2 := by
    have hsub_eq : TauCeti.compositeObj f g xPlus - TauCeti.compositeObj f g zConv =
        (TauCeti.compositeObj f g xPlus - optVal f g) -
          (TauCeti.compositeObj f g zConv - optVal f g) := by ring
    have hδ1_sq : δ₁ ^ 2 ≤ δ k ^ 2 := pow_le_pow_left₀ hδ₁ hδ₁_le 2
    rw [← hsub_eq]
    linarith only [hdesc, hnorm_diff, hinner_split, hb_term, he_term, hquad_G, hδ1_sq]
  have hmul := mul_le_mul_of_nonneg_left hdesc_scaled (by positivity : 0 ≤ t k ^ 2 / ρ)
  have hprev_energy :
      2 * ρ⁻¹ * (t k ^ 2 * (1 - (t k)⁻¹)) * γ k *
        (TauCeti.compositeObj f g xPrev - optVal f g) + ‖vPrev - xStar‖ ^ 2 ≤
      stochEnergyState f g γ t ρ xStar k xy := by
    cases k with
    | zero => simp [stochEnergyState, ht.zero_eq, vPrev, xPrev, yCur]
    | succ m =>
      have h0 : 0 ≤ 1 - (t (m + 1))⁻¹ :=
        sub_nonneg.mpr (inv_le_one_of_one_le₀ (ht.one_le (m + 1)))
      have hsq_le : t (m + 1) ^ 2 * (1 - (t (m + 1))⁻¹) ≤ t m ^ 2 := by
        have ht_ne' : t (m + 1) ≠ 0 := ht.ne_zero (m + 1)
        have hid : t (m + 1) ^ 2 * (1 - (t (m + 1))⁻¹) = t (m + 1) ^ 2 - t (m + 1) := by
          field_simp
        rw [hid]; exact ht.sq_sub_le m
      have hxPrev_top : g xPrev ≠ ⊤ := hxy.resolve_left (Nat.succ_ne_zero m)
      have hr : 0 ≤ TauCeti.compositeObj f g xPrev - optVal f g :=
        sub_nonneg.mpr (hF.optVal_le_compositeObj hxPrev_top)
      have hγ_le := hγ_succ m
      have hprod_le : (t (m + 1) ^ 2 * (1 - (t (m + 1))⁻¹)) * γ (m + 1) ≤ γ m * t m ^ 2 := by
        rw [mul_comm]
        exact mul_le_mul hγ_le hsq_le (mul_nonneg (sq_nonneg _) h0) (hγ_pos m).le
      have hterm_le : 2 * ρ⁻¹ * (t (m + 1) ^ 2 * (1 - (t (m + 1))⁻¹)) * γ (m + 1) *
          (TauCeti.compositeObj f g xPrev - optVal f g) ≤
          2 * ρ⁻¹ * γ m * t m ^ 2 * (TauCeti.compositeObj f g xPrev - optVal f g) := by
        calc 2 * ρ⁻¹ * (t (m + 1) ^ 2 * (1 - (t (m + 1))⁻¹)) * γ (m + 1) *
              (TauCeti.compositeObj f g xPrev - optVal f g)
            = (2 * ρ⁻¹) * ((t (m + 1) ^ 2 * (1 - (t (m + 1))⁻¹)) * γ (m + 1)) *
                (TauCeti.compositeObj f g xPrev - optVal f g) := by ring
          _ ≤ (2 * ρ⁻¹) * (γ m * t m ^ 2) *
                (TauCeti.compositeObj f g xPrev - optVal f g) := by gcongr
          _ = 2 * ρ⁻¹ * γ m * t m ^ 2 * (TauCeti.compositeObj f g xPrev - optVal f g) := by ring
      dsimp [stochEnergyState, vPrev, xPrev, yCur]
      linarith only [hterm_le]
  have hFz_scaled := mul_le_mul_of_nonneg_left hFzConv
    (by positivity : 0 ≤ 2 * ρ⁻¹ * t k ^ 2 * γ k)
  have hL_alg : (t k ^ 2 / ρ) * (2 * γ k * ((TauCeti.compositeObj f g xPlus - optVal f g) -
      (TauCeti.compositeObj f g zConv - optVal f g))) =
      2 * ρ⁻¹ * γ k * t k ^ 2 * (TauCeti.compositeObj f g xPlus - optVal f g) -
        2 * ρ⁻¹ * t k ^ 2 * γ k * (TauCeti.compositeObj f g zConv - optVal f g) := by
    field_simp [hρ_ne]
  have hR_alg : (t k ^ 2 / ρ) * ((ρ / t k ^ 2) * (‖vPrev - xStar‖ ^ 2 - ‖vNext - xStar‖ ^ 2) -
      2 * ϑ * γ k ^ 2 * ‖Gtilde‖ ^ 2 -
      2 * (γ k / t k) * ⟪vPrev - xStar, bHat⟫ +
      2 * γ k ^ 2 * ⟪Gtilde, bHat⟫ +
      2 * (ρ - 1) * δ k / t k * ‖vPrev - xStar‖ +
      2 * ρ * δ k / t k * ‖vNext - xStar‖ + δ k ^ 2) =
      ‖vPrev - xStar‖ ^ 2 - ‖vNext - xStar‖ ^ 2 -
        2 * ϑ * (γ k ^ 2 * t k ^ 2 / ρ) * ‖Gtilde‖ ^ 2 -
        2 * (γ k * t k / ρ) * ⟪vPrev - xStar, bHat⟫ +
        2 * (γ k ^ 2 * t k ^ 2 / ρ) * ⟪Gtilde, bHat⟫ +
        2 * t k * (1 - ρ⁻¹) * δ k * ‖vPrev - xStar‖ +
        2 * t k * δ k * ‖vNext - xStar‖ +
        t k ^ 2 * δ k ^ 2 / ρ := by
    have h1 : (t k ^ 2 / ρ) * ((ρ / t k ^ 2) * (‖vPrev - xStar‖ ^ 2 - ‖vNext - xStar‖ ^ 2)) =
        ‖vPrev - xStar‖ ^ 2 - ‖vNext - xStar‖ ^ 2 := by field_simp
    have h2 : (t k ^ 2 / ρ) * (2 * (γ k / t k) * ⟪vPrev - xStar, bHat⟫) =
        2 * (γ k * t k / ρ) * ⟪vPrev - xStar, bHat⟫ := by field_simp
    have h3 : (t k ^ 2 / ρ) * (2 * (ρ - 1) * δ k / t k * ‖vPrev - xStar‖) =
        2 * t k * (1 - ρ⁻¹) * δ k * ‖vPrev - xStar‖ := by field_simp
    have h4 : (t k ^ 2 / ρ) * (2 * ρ * δ k / t k * ‖vNext - xStar‖) =
        2 * t k * δ k * ‖vNext - xStar‖ := by field_simp
    calc (t k ^ 2 / ρ) * ((ρ / t k ^ 2) * (‖vPrev - xStar‖ ^ 2 - ‖vNext - xStar‖ ^ 2) -
          2 * ϑ * γ k ^ 2 * ‖Gtilde‖ ^ 2 -
          2 * (γ k / t k) * ⟪vPrev - xStar, bHat⟫ +
          2 * γ k ^ 2 * ⟪Gtilde, bHat⟫ +
          2 * (ρ - 1) * δ k / t k * ‖vPrev - xStar‖ +
          2 * ρ * δ k / t k * ‖vNext - xStar‖ + δ k ^ 2)
        = (t k ^ 2 / ρ) * ((ρ / t k ^ 2) * (‖vPrev - xStar‖ ^ 2 - ‖vNext - xStar‖ ^ 2)) -
          2 * ϑ * (γ k ^ 2 * t k ^ 2 / ρ) * ‖Gtilde‖ ^ 2 -
          (t k ^ 2 / ρ) * (2 * (γ k / t k) * ⟪vPrev - xStar, bHat⟫) +
          2 * (γ k ^ 2 * t k ^ 2 / ρ) * ⟪Gtilde, bHat⟫ +
          (t k ^ 2 / ρ) * (2 * (ρ - 1) * δ k / t k * ‖vPrev - xStar‖) +
          (t k ^ 2 / ρ) * (2 * ρ * δ k / t k * ‖vNext - xStar‖) +
          t k ^ 2 * δ k ^ 2 / ρ := by ring
      _ = _ := by rw [h1, h2, h3, h4]
  dsimp [stochStepEnergy]
  change 2 * ρ⁻¹ * γ k * t k ^ 2 * (TauCeti.compositeObj f g xPlus - optVal f g) +
    ‖vNext - xStar‖ ^ 2 ≤ _
  rw [hL_alg, hR_alg] at hmul
  have h_assoc :
      2 * ρ⁻¹ * t k ^ 2 * γ k * ((1 - (t k)⁻¹) * (TauCeti.compositeObj f g xPrev - optVal f g)) =
        2 * ρ⁻¹ * (t k ^ 2 * (1 - (t k)⁻¹)) * γ k *
          (TauCeti.compositeObj f g xPrev - optVal f g) := by
    ring
  linarith only [hmul, hFz_scaled, hprev_energy, h_assoc]

/-- One-step expectation recursion for the deterministic transition kernel `stochStepEnergy`
integrated against `P.map ζ`. -/
lemma stochStepEnergy_integral_le {H Ω Z : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H] [mΩ : MeasurableSpace Ω] [mZ : MeasurableSpace Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ} {f : H → ℝ} {g : H → EReal}
    (hF : IsCompositeAssump L f g) {ζ : Ω → Z} {uHat : H → Z → H}
    {proxOp : ℝ → ℝ → H → H} {Δ Γ : Set ℝ} {ρ σ τ χ : ℝ}
    (hass : IsStochOracleAssump P f g ζ uHat Δ Γ ρ σ τ χ)
    {γ t δ : ℕ → ℝ} (hγ_pos : ∀ k, 0 < γ k) (hγ_succ : ∀ k, γ (k + 1) ≤ γ k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγ_ub : ∀ k, γ k ≤ 1 / (ρ * L))
    (ht : TauCeti.IsNesterovWeightSeq t) (hδ_mem : ∀ k, δ k ∈ Δ)
    (hprox_m : ∀ k, Measurable (proxOp (δ k) (γ k)))
    (hprox_opt : ∀ k z, IsInexactProx (fun w ↦ (γ k : EReal) * g w) z (proxOp (δ k) (γ k) z) (δ k))
    {xStar : H} (hxStar : xStar ∈ optSet f g) (k : ℕ) (xy : H × H) (hxy : k = 0 ∨ g xy.1 ≠ ⊤) :
    let μZ : Measure Z := P.map ζ
    let c1 : ℝ := 2 * (6 - 5 / ρ + 2 * τ) * t k * δ k
    let c2 : ℝ := (1 / ρ) * (t k ^ 2 * δ k ^ 2 * (3 - 2 / ρ + 2 * τ) +
      2 * γ k ^ 2 * t k ^ 2 * σ ^ 2 + 2 * γ k * t k ^ 2 * δ k * χ)
    Integrable (fun z ↦ stochStepEnergy f g uHat proxOp γ t δ ρ xStar k (xy, z)) μZ ∧
      ∫ z, stochStepEnergy f g uHat proxOp γ t δ ρ xStar k (xy, z) ∂μZ ≤
        stochEnergyState f g γ t ρ xStar k xy +
          c1 * Real.sqrt (∫ z, stochStepEnergy f g uHat proxOp γ t δ ρ xStar k (xy, z) ∂μZ) + c2 ∧
      ∫ z, stochStepEnergy f g uHat proxOp γ t δ ρ xStar k (xy, z) ∂μZ ≤
        2 * stochEnergyState f g γ t ρ xStar k xy + 2 * c1 ^ 2 + 2 * c2 := by
  intro μZ c1 c2
  have : IsProbabilityMeasure μZ :=
    ⟨by rw [Measure.map_apply hass.base.measurable_zeta MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩
  have hassZ : IsStochOracleAssump μZ f g id uHat Δ Γ ρ σ τ χ := isStochOracleAssump_map hF hass
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hass.one_le_rho
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hγk : 0 < γ k := hγ_pos k
  have htk_pos : 0 < t k := ht.pos k
  let ϑ : ℝ := 1 - ρ⁻¹
  have hϑ0 : 0 ≤ ϑ := by dsimp [ϑ]; linarith [inv_le_one_of_one_le₀ hass.one_le_rho]
  let A : ℝ := 2 * ϑ + τ
  let B : ℝ := ϑ + τ
  let xPrev : H := xy.1
  let yCur : H := xy.2
  let vPrev : H := xPrev + t k • (yCur - xPrev)
  let xPlus : Z → H := fun z ↦ proxOp (δ k) (γ k) (yCur - γ k • uHat yCur z)
  let vNext : Z → H := fun z ↦ vPrev + (ρ⁻¹ * t k) • (xPlus z - yCur)
  let Gtilde : Z → H := fun z ↦ (γ k)⁻¹ • (yCur - xPlus z)
  let bHat : Z → H := fun z ↦ uHat yCur z - gradient f yCur
  have hvNext_G : ∀ z, vNext z = vPrev - (γ k * t k / ρ) • Gtilde z := by
    intro z
    dsimp [vNext, Gtilde]
    have hc : ρ⁻¹ * t k = (γ k * t k / ρ) * (γ k)⁻¹ := by field_simp
    rw [hc, mul_smul, ← neg_sub yCur (xPlus z), smul_neg, smul_neg, ← sub_eq_add_neg]
  have hpt : ∀ z : Z, stochStepEnergy f g uHat proxOp γ t δ ρ xStar k (xy, z) ≤
      stochEnergyState f g γ t ρ xStar k xy -
        2 * ϑ * (γ k ^ 2 * t k ^ 2 / ρ) * ‖Gtilde z‖ ^ 2 -
        2 * (γ k * t k / ρ) * ⟪vPrev - xStar, bHat z⟫ +
        2 * (γ k ^ 2 * t k ^ 2 / ρ) * ⟪Gtilde z, bHat z⟫ +
        2 * t k * (1 - ρ⁻¹) * δ k * ‖vPrev - xStar‖ +
        2 * t k * δ k * ‖vNext z - xStar‖ +
        t k ^ 2 * δ k ^ 2 / ρ := fun z ↦
    stochStepEnergy_pointwise_le hF hγ_pos hγ_succ hγ_ub hass.one_le_rho ht
      (fun n ↦ hass.base.nonneg_of_mem_delta (hδ_mem n)) hprox_opt hxStar k xy hxy z
  -- Integrability wrt μZ of all terms on the RHS
  obtain ⟨hb2, hb_int, _, hb_zero⟩ := hassZ.base.integrable_sq_sub_grad yCur
  obtain ⟨hGm, hG2, _⟩ := hassZ.base.integrable_sq_inexactStochGradMap hF.proper_g hF.convex_g
    hF.lsc_g (hγ_mem k) (hprox_m k) (hprox_opt k) yCur
  have hm_G : AEStronglyMeasurable Gtilde μZ := hGm.stronglyMeasurable.aestronglyMeasurable
  have hm_b : AEStronglyMeasurable bHat μZ := hb_int.aestronglyMeasurable
  have hGb_int : Integrable (fun z ↦ ⟪Gtilde z, bHat z⟫) μZ :=
    integrable_inner_of_integrable_sq hm_G hm_b hG2 hb2
  have hvb_int : Integrable (fun z ↦ ⟪vPrev - xStar, bHat z⟫) μZ := by
    have heq : (fun z ↦ ⟪vPrev - xStar, bHat z⟫) =
        fun z ↦ (innerSL ℝ (vPrev - xStar)) (bHat z) := by
      ext z; rw [innerSL_apply_apply]
    rw [heq]; exact (innerSL ℝ (vPrev - xStar)).integrable_comp hb_int
  have hvb_zero : ∫ z, ⟪vPrev - xStar, bHat z⟫ ∂μZ = 0 := by
    have hb_int' : Integrable bHat μZ := hb_int
    change ∫ z, bHat z ∂μZ = 0 at hb_zero
    have heq : (fun z ↦ ⟪vPrev - xStar, bHat z⟫) =
        fun z ↦ (innerSL ℝ (vPrev - xStar)) (bHat z) := by
      ext z; rw [innerSL_apply_apply]
    rw [heq, (innerSL ℝ (vPrev - xStar)).integral_comp_comm hb_int', hb_zero, map_zero]
  have hm_vNext : AEStronglyMeasurable (fun z ↦ vNext z - xStar) μZ := by
    have heq : (fun z ↦ vNext z - xStar) =
        fun z ↦ (vPrev - xStar) - (γ k * t k / ρ) • Gtilde z := by
      ext z; rw [hvNext_G z]; abel
    rw [heq]; exact aestronglyMeasurable_const.sub (hm_G.const_smul _)
  have hvNext2 : Integrable (fun z ↦ ‖vNext z - xStar‖ ^ 2) μZ := by
    refine ((integrable_const (2 * ‖vPrev - xStar‖ ^ 2)).add
      (hG2.const_mul (2 * (γ k * t k / ρ) ^ 2))).mono' (hm_vNext.norm.pow 2) ?_
    filter_upwards with z
    simp only [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    have htri : ‖vNext z - xStar‖ ≤ ‖vPrev - xStar‖ + (γ k * t k / ρ) * ‖Gtilde z‖ := by
      rw [hvNext_G z, show vPrev - (γ k * t k / ρ) • Gtilde z - xStar =
        (vPrev - xStar) - (γ k * t k / ρ) • Gtilde z by abel]
      calc ‖(vPrev - xStar) - (γ k * t k / ρ) • Gtilde z‖
          ≤ ‖vPrev - xStar‖ + ‖(γ k * t k / ρ) • Gtilde z‖ := norm_sub_le _ _
        _ = ‖vPrev - xStar‖ + (γ k * t k / ρ) * ‖Gtilde z‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hsq : (‖vPrev - xStar‖ + (γ k * t k / ρ) * ‖Gtilde z‖) ^ 2 ≤
        2 * ‖vPrev - xStar‖ ^ 2 + 2 * (γ k * t k / ρ) ^ 2 * ‖Gtilde z‖ ^ 2 := by
      nlinarith [sq_nonneg (‖vPrev - xStar‖ - (γ k * t k / ρ) * ‖Gtilde z‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  obtain ⟨hvNext1, hvNext_jensen⟩ :=
    integral_sqrt_le_sqrt_integral (fun z ↦ sq_nonneg ‖vNext z - xStar‖) hvNext2
  have hvNext_norm_int : Integrable (fun z ↦ ‖vNext z - xStar‖) μZ := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hvNext1
  have hvNext_norm_le : ∫ z, ‖vNext z - xStar‖ ∂μZ ≤
      Real.sqrt (∫ z, ‖vNext z - xStar‖ ^ 2 ∂μZ) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hvNext_jensen
  -- Construct integrable majorant for stochStepEnergy
  let Cconst : ℝ := stochEnergyState f g γ t ρ xStar k xy +
    2 * t k * (1 - ρ⁻¹) * δ k * ‖vPrev - xStar‖ + t k ^ 2 * δ k ^ 2 / ρ
  have hG2' : Integrable (fun z ↦ ‖Gtilde z‖ ^ 2) μZ := hG2
  have hrhs_int : Integrable (fun z ↦ Cconst -
      2 * ϑ * (γ k ^ 2 * t k ^ 2 / ρ) * ‖Gtilde z‖ ^ 2 -
      2 * (γ k * t k / ρ) * ⟪vPrev - xStar, bHat z⟫ +
      2 * (γ k ^ 2 * t k ^ 2 / ρ) * ⟪Gtilde z, bHat z⟫ +
      2 * t k * δ k * ‖vNext z - xStar‖) μZ :=
    ((((integrable_const Cconst).sub (hG2'.const_mul _)).sub (hvb_int.const_mul _)).add
      (hGb_int.const_mul _)).add (hvNext_norm_int.const_mul _)
  have hm_step : AEStronglyMeasurable
      (fun z ↦ stochStepEnergy f g uHat proxOp γ t δ ρ xStar k (xy, z)) μZ :=
    ((measurable_stochStepEnergy hF hass.base.measurable_uHat k (hprox_m k) ρ xStar).comp
      (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
  have hstep_int : Integrable
      (fun z ↦ stochStepEnergy f g uHat proxOp γ t δ ρ xStar k (xy, z)) μZ := by
    refine hrhs_int.mono' hm_step ?_
    filter_upwards with z
    have h0 := stochStepEnergy_nonneg (uHat := uHat) (t := t) hF k hγk hass.one_le_rho
      (hprox_opt k) xStar (xy, z)
    rw [Real.norm_of_nonneg h0]
    linarith [hpt z]
  -- Integrate the pointwise bound and apply Lemma 3.12(iii) + Minkowski
  have hint_mono := integral_mono hstep_int hrhs_int fun z ↦ by
    dsimp [Cconst]; linarith [hpt z]
  have hrhs_eval : ∫ z, (Cconst -
      2 * ϑ * (γ k ^ 2 * t k ^ 2 / ρ) * ‖Gtilde z‖ ^ 2 -
      2 * (γ k * t k / ρ) * ⟪vPrev - xStar, bHat z⟫ +
      2 * (γ k ^ 2 * t k ^ 2 / ρ) * ⟪Gtilde z, bHat z⟫ +
      2 * t k * δ k * ‖vNext z - xStar‖) ∂μZ =
      Cconst - 2 * ϑ * (γ k ^ 2 * t k ^ 2 / ρ) * (∫ z, ‖Gtilde z‖ ^ 2 ∂μZ) +
        2 * (γ k ^ 2 * t k ^ 2 / ρ) * (∫ z, ⟪Gtilde z, bHat z⟫ ∂μZ) +
        2 * t k * δ k * (∫ z, ‖vNext z - xStar‖ ∂μZ) := by
    have h1 : Integrable (fun z ↦ Cconst - 2 * ϑ * (γ k ^ 2 * t k ^ 2 / ρ) * ‖Gtilde z‖ ^ 2) μZ :=
      (integrable_const Cconst).sub (hG2'.const_mul _)
    have h2 : Integrable (fun z ↦ Cconst - 2 * ϑ * (γ k ^ 2 * t k ^ 2 / ρ) * ‖Gtilde z‖ ^ 2 -
        2 * (γ k * t k / ρ) * ⟪vPrev - xStar, bHat z⟫) μZ :=
      h1.sub (hvb_int.const_mul _)
    have h3 : Integrable (fun z ↦ Cconst - 2 * ϑ * (γ k ^ 2 * t k ^ 2 / ρ) * ‖Gtilde z‖ ^ 2 -
        2 * (γ k * t k / ρ) * ⟪vPrev - xStar, bHat z⟫ +
        2 * (γ k ^ 2 * t k ^ 2 / ρ) * ⟪Gtilde z, bHat z⟫) μZ :=
      h2.add (hGb_int.const_mul _)
    rw [integral_add h3 (hvNext_norm_int.const_mul _),
      integral_add h2 (hGb_int.const_mul _),
      integral_sub h1 (hvb_int.const_mul _),
      integral_sub (integrable_const Cconst) (hG2'.const_mul _),
      integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, hvb_zero]
    simp only [probReal_univ, one_smul, mul_zero, sub_zero]
  have hlem312 := inexactStochGradMap_inner_err_bound hassZ hF.proper_g hF.convex_g hF.lsc_g
    (hδ_mem k) (hγ_mem k) (hprox_m k) (hprox_opt k) yCur
  have hmink : (γ k * t k / ρ) * Real.sqrt (∫ z, ‖Gtilde z‖ ^ 2 ∂μZ) ≤
      ‖vPrev - xStar‖ + Real.sqrt (∫ z, ‖vNext z - xStar‖ ^ 2 ∂μZ) := by
    have heq_G : ∀ z, (γ k * t k / ρ) • Gtilde z = (vPrev - xStar) - (vNext z - xStar) := by
      intro z; rw [hvNext_G z]; abel
    have h1 : (γ k * t k / ρ) * Real.sqrt (∫ z, ‖Gtilde z‖ ^ 2 ∂μZ) =
        Real.sqrt (∫ z, ‖(γ k * t k / ρ) • Gtilde z‖ ^ 2 ∂μZ) := by
      have hid : (fun z ↦ ‖(γ k * t k / ρ) • Gtilde z‖ ^ 2) =
          fun z ↦ (γ k * t k / ρ) ^ 2 * ‖Gtilde z‖ ^ 2 := by
        ext z; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      rw [hid, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h2 : Real.sqrt (∫ z, ‖(vPrev - xStar) - (vNext z - xStar)‖ ^ 2 ∂μZ) ≤
        ‖vPrev - xStar‖ + Real.sqrt (∫ z, ‖vNext z - xStar‖ ^ 2 ∂μZ) := by
      have hsub_add : (fun z ↦ ‖(vPrev - xStar) - (vNext z - xStar)‖ ^ 2) =
          fun z ↦ ‖(vPrev - xStar) + (-(vNext z - xStar))‖ ^ 2 := by
        ext z; rw [sub_eq_add_neg]
      rw [hsub_add]
      have hm_neg : AEStronglyMeasurable (fun z ↦ -(vNext z - xStar)) μZ := hm_vNext.neg
      have hint_neg : Integrable (fun z ↦ ‖-(vNext z - xStar)‖ ^ 2) μZ := by
        simpa only [norm_neg] using hvNext2
      have hm := sqrt_integral_norm_add_sq_le aestronglyMeasurable_const hm_neg
        (integrable_const (‖vPrev - xStar‖ ^ 2)) hint_neg
      have hconst_sq : Real.sqrt (∫ _ : Z, ‖vPrev - xStar‖ ^ 2 ∂μZ) = ‖vPrev - xStar‖ := by
        rw [integral_const]; simp [Real.sqrt_sq (norm_nonneg _)]
      simpa only [norm_neg, hconst_sq] using hm
    rw [h1]
    simp_rw [heq_G]
    exact h2
  let Eprev : ℝ := stochEnergyState f g γ t ρ xStar k xy
  let Enext : ℝ := ∫ z, stochStepEnergy f g uHat proxOp γ t δ ρ xStar k (xy, z) ∂μZ
  have hEprev_nonneg : 0 ≤ Eprev :=
    stochEnergyState_nonneg hF hγ_pos hass.one_le_rho xStar k xy hxy
  have hEnext_nonneg : 0 ≤ Enext :=
    integral_nonneg fun z ↦
      stochStepEnergy_nonneg hF k hγk hass.one_le_rho (hprox_opt k) xStar (xy, z)
  have hvPrev_le : ‖vPrev - xStar‖ ≤ Real.sqrt Eprev := by
    have hsq : ‖vPrev - xStar‖ ^ 2 ≤ Eprev := by
      dsimp [Eprev, stochEnergyState, vPrev, xPrev, yCur]
      cases k with
      | zero => simp
      | succ m =>
        have hxPrev_top : g xPrev ≠ ⊤ := hxy.resolve_left (Nat.succ_ne_zero m)
        have hr : 0 ≤ TauCeti.compositeObj f g xPrev - optVal f g :=
          sub_nonneg.mpr (hF.optVal_le_compositeObj hxPrev_top)
        have hγm : 0 < γ m := hγ_pos m
        linarith [show 0 ≤ 2 * ρ⁻¹ * γ m * t m ^ 2 *
          (TauCeti.compositeObj f g xPrev - optVal f g) by positivity]
    exact Real.le_sqrt_of_sq_le hsq
  have hvNext_sqrt_le : Real.sqrt (∫ z, ‖vNext z - xStar‖ ^ 2 ∂μZ) ≤ Real.sqrt Enext := by
    refine Real.sqrt_le_sqrt (integral_mono hvNext2 hstep_int fun z ↦ ?_)
    dsimp [stochStepEnergy]
    have hgx : g (xPlus z) ≠ ⊤ := ne_top_of_isInexactProx_scaled hF.proper_g hγk (hprox_opt k _)
    have hr : 0 ≤ TauCeti.compositeObj f g (xPlus z) - optVal f g :=
      sub_nonneg.mpr (hF.optVal_le_compositeObj hgx)
    linarith [show 0 ≤ 2 * ρ⁻¹ * γ k * t k ^ 2 *
      (TauCeti.compositeObj f g (xPlus z) - optVal f g) by positivity]
  have htk0 : 0 ≤ t k := ht.nonneg k
  have hδk0 : 0 ≤ δ k := hass.base.nonneg_of_mem_delta (hδ_mem k)
  have hτ0 : 0 ≤ τ := hass.nonneg_tau
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hstep1 : Enext ≤ Eprev +
      2 * t k * δ k * (3 * (1 - ρ⁻¹) + τ) * Real.sqrt Eprev +
      2 * t k * δ k * (2 * (1 - ρ⁻¹) + τ + 1) * Real.sqrt Enext + c2 := by
    have h312_scaled := mul_le_mul_of_nonneg_left hlem312
      (by positivity : 0 ≤ 2 * (γ k ^ 2 * t k ^ 2 / ρ))
    have hG_scaled : 2 * (γ k * t k ^ 2 * δ k / ρ) * A * Real.sqrt (∫ z, ‖Gtilde z‖ ^ 2 ∂μZ) ≤
        2 * t k * δ k * A * (Real.sqrt Eprev + Real.sqrt Enext) := by
      have h1 : 2 * (γ k * t k ^ 2 * δ k / ρ) * A * Real.sqrt (∫ z, ‖Gtilde z‖ ^ 2 ∂μZ) =
          (2 * t k * δ k * A) * ((γ k * t k / ρ) * Real.sqrt (∫ z, ‖Gtilde z‖ ^ 2 ∂μZ)) := by
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hmink.trans (add_le_add hvPrev_le hvNext_sqrt_le))
        (by positivity)
    have hv1_scaled : 2 * t k * (1 - ρ⁻¹) * δ k * ‖vPrev - xStar‖ ≤
        2 * t k * (1 - ρ⁻¹) * δ k * Real.sqrt Eprev :=
      mul_le_mul_of_nonneg_left hvPrev_le (by positivity)
    have hv2_scaled : 2 * t k * δ k * (∫ z, ‖vNext z - xStar‖ ∂μZ) ≤
        2 * t k * δ k * Real.sqrt Enext :=
      mul_le_mul_of_nonneg_left (hvNext_norm_le.trans hvNext_sqrt_le) (by positivity)
    have halg_cancel : Cconst - 2 * ϑ * (γ k ^ 2 * t k ^ 2 / ρ) * (∫ z, ‖Gtilde z‖ ^ 2 ∂μZ) +
        2 * (γ k ^ 2 * t k ^ 2 / ρ) * (ϑ * (∫ z, ‖Gtilde z‖ ^ 2 ∂μZ) +
          (A * δ k / γ k) * Real.sqrt (∫ z, ‖Gtilde z‖ ^ 2 ∂μZ) +
          (B * δ k ^ 2 / γ k ^ 2) + σ ^ 2 + χ * δ k / γ k) +
        2 * t k * δ k * (∫ z, ‖vNext z - xStar‖ ∂μZ) =
        Eprev + 2 * t k * (1 - ρ⁻¹) * δ k * ‖vPrev - xStar‖ +
          2 * (γ k * t k ^ 2 * δ k / ρ) * A * Real.sqrt (∫ z, ‖Gtilde z‖ ^ 2 ∂μZ) +
          2 * t k * δ k * (∫ z, ‖vNext z - xStar‖ ∂μZ) + c2 := by
      dsimp [Cconst, Eprev, c2, A, B, ϑ]
      field_simp [hγk.ne', hρ_ne]
      ring
    have hrhs_combined : Eprev + 2 * t k * (1 - ρ⁻¹) * δ k * Real.sqrt Eprev +
        2 * t k * δ k * A * (Real.sqrt Eprev + Real.sqrt Enext) +
        2 * t k * δ k * Real.sqrt Enext + c2 =
        Eprev + 2 * t k * δ k * (3 * (1 - ρ⁻¹) + τ) * Real.sqrt Eprev +
          2 * t k * δ k * (2 * (1 - ρ⁻¹) + τ + 1) * Real.sqrt Enext + c2 := by
      dsimp [A, ϑ]; ring
    rw [hrhs_eval] at hint_mono
    have hint_mono' : Enext ≤ Cconst - 2 * ϑ * (γ k ^ 2 * t k ^ 2 / ρ) * (∫ z, ‖Gtilde z‖ ^ 2 ∂μZ) +
        2 * (γ k ^ 2 * t k ^ 2 / ρ) * (∫ z, ⟪Gtilde z, bHat z⟫ ∂μZ) +
        2 * t k * δ k * (∫ z, ‖vNext z - xStar‖ ∂μZ) := hint_mono
    have h312' : 2 * (γ k ^ 2 * t k ^ 2 / ρ) * (∫ z, ⟪Gtilde z, bHat z⟫ ∂μZ) ≤
        2 * (γ k ^ 2 * t k ^ 2 / ρ) * (ϑ * (∫ z, ‖Gtilde z‖ ^ 2 ∂μZ) +
          (A * δ k / γ k) * Real.sqrt (∫ z, ‖Gtilde z‖ ^ 2 ∂μZ) +
          (B * δ k ^ 2 / γ k ^ 2) + σ ^ 2 + χ * δ k / γ k) := h312_scaled
    linarith only [hint_mono', h312', halg_cancel, hv1_scaled, hG_scaled, hv2_scaled, hrhs_combined]
  have hstep2 : Enext ≤ Eprev + c1 * Real.sqrt Enext + c2 := by
    have hsum_c1 : 2 * t k * δ k * (3 * (1 - ρ⁻¹) + τ) +
        2 * t k * δ k * (2 * (1 - ρ⁻¹) + τ + 1) = c1 := by
      dsimp [c1]; field_simp [hρ_ne]; ring
    by_cases hcmp : Enext ≤ Eprev
    · have hc1_nonneg : 0 ≤ c1 := by
        rw [← hsum_c1]; positivity
      have hc2_nonneg : 0 ≤ c2 := by
        dsimp [c2]
        have h3 : 0 ≤ 3 - 2 / ρ + 2 * τ := by
          have : 2 / ρ ≤ 2 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
          linarith
        have hρ_inv : 0 ≤ 1 / ρ := one_div_nonneg.mpr hρ_pos.le
        have hσ0 := hass.nonneg_sigma
        have hχ0 := hass.nonneg_chi
        positivity
      have hmul_c1 := mul_nonneg hc1_nonneg (Real.sqrt_nonneg Enext)
      linarith only [hcmp, hmul_c1, hc2_nonneg]
    · have hlt : Eprev < Enext := lt_of_not_ge hcmp
      have hsq_le : Real.sqrt Eprev ≤ Real.sqrt Enext := Real.sqrt_le_sqrt hlt.le
      have ha0 : 0 ≤ 2 * t k * δ k * (3 * (1 - ρ⁻¹) + τ) := by positivity
      have hmul_a := mul_le_mul_of_nonneg_left hsq_le ha0
      have hc1_mul : (2 * t k * δ k * (3 * (1 - ρ⁻¹) + τ) +
          2 * t k * δ k * (2 * (1 - ρ⁻¹) + τ + 1)) * Real.sqrt Enext = c1 * Real.sqrt Enext :=
        congrArg (· * Real.sqrt Enext) hsum_c1
      have hdist : (2 * t k * δ k * (3 * (1 - ρ⁻¹) + τ) +
          2 * t k * δ k * (2 * (1 - ρ⁻¹) + τ + 1)) * Real.sqrt Enext =
          2 * t k * δ k * (3 * (1 - ρ⁻¹) + τ) * Real.sqrt Enext +
            2 * t k * δ k * (2 * (1 - ρ⁻¹) + τ + 1) * Real.sqrt Enext := by ring
      linarith only [hstep1, hmul_a, hc1_mul, hdist]
  have hstep3 : Enext ≤ 2 * Eprev + 2 * c1 ^ 2 + 2 * c2 := by
    have hc1_nonneg : 0 ≤ c1 := by
      have h6 : 0 ≤ 6 - 5 / ρ + 2 * τ := by
        have : 5 / ρ ≤ 5 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
        linarith
      positivity
    have hc2_nonneg : 0 ≤ c2 := by
      dsimp [c2]
      have h3 : 0 ≤ 3 - 2 / ρ + 2 * τ := by
        have : 2 / ρ ≤ 2 := (div_le_iff₀ hρ_pos).mpr (by linarith [hass.one_le_rho])
        linarith
      have hρ_inv : 0 ≤ 1 / ρ := one_div_nonneg.mpr hρ_pos.le
      have hσ0 := hass.nonneg_sigma
      have hχ0 := hass.nonneg_chi
      positivity
    set s : ℝ := Real.sqrt Enext
    have hs_sq : s ^ 2 = Enext := Real.sq_sqrt hEnext_nonneg
    have hstep2' : s ^ 2 ≤ Eprev + c1 * s + c2 := by simpa only [hs_sq] using hstep2
    have hquad : (s - c1 / 2) ^ 2 ≤ (c1 / 2) ^ 2 + Eprev + c2 := by
      have hid : (s - c1 / 2) ^ 2 = s ^ 2 - c1 * s + (c1 / 2) ^ 2 := by ring
      linarith only [hstep2', hid]
    have hs_ub : s ≤ c1 + Real.sqrt (Eprev + c2) := by
      have h1 : s - c1 / 2 ≤ Real.sqrt ((c1 / 2) ^ 2 + Eprev + c2) := by
        have hsr := Real.sqrt_le_sqrt hquad
        exact (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm ▸ hsr)
      have h2 : Real.sqrt ((c1 / 2) ^ 2 + Eprev + c2) ≤ c1 / 2 + Real.sqrt (Eprev + c2) := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have hsq := Real.sq_sqrt (add_nonneg hEprev_nonneg hc2_nonneg)
        have hcross : 0 ≤ 2 * (c1 / 2) * Real.sqrt (Eprev + c2) := by positivity
        have hid : (c1 / 2 + Real.sqrt (Eprev + c2)) ^ 2 =
            (c1 / 2) ^ 2 + 2 * (c1 / 2) * Real.sqrt (Eprev + c2) +
              Real.sqrt (Eprev + c2) ^ 2 := by ring
        linarith only [hsq, hcross, hid]
      linarith only [h1, h2]
    have hsq_ub : Enext ≤ (c1 + Real.sqrt (Eprev + c2)) ^ 2 := by
      rw [← hs_sq]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs_ub 2
    have hfinal : (c1 + Real.sqrt (Eprev + c2)) ^ 2 ≤ 2 * Eprev + 2 * c1 ^ 2 + 2 * c2 := by
      have hsq := Real.sq_sqrt (add_nonneg hEprev_nonneg hc2_nonneg)
      have hdiff_sq : 0 ≤ (c1 - Real.sqrt (Eprev + c2)) ^ 2 := sq_nonneg _
      have hid1 : (c1 + Real.sqrt (Eprev + c2)) ^ 2 + (c1 - Real.sqrt (Eprev + c2)) ^ 2 =
          2 * c1 ^ 2 + 2 * Real.sqrt (Eprev + c2) ^ 2 := by ring
      linarith only [hsq, hdiff_sq, hid1]
    exact hsq_ub.trans hfinal
  exact ⟨hstep_int, hstep2, hstep3⟩

end Papers.arxiv_2511_12665

end
