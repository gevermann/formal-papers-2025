module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Derrida, "Lecture notes on large
   deviations in non-equilibrium diffusive systems", arXiv:2505.15618,
   https://arxiv.org/abs/2505.15618v1, DOI: https://doi.org/10.21468/SciPostPhysLectNotes.106.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_15618/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Continuous
public import Papers.arxiv_2505_15618.MacroscopicFluctuation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MFT Current Large Deviations and Time-Reversal Fluctuation Theorem (`arXiv:2505.15618v1`)

Formalization of Section 15 of Bernard Derrida, *Lecture notes on large deviations in
non-equilibrium diffusive systems* (`arXiv:2505.15618v1`, SciPost Phys. Lect. Notes 106 (2025),
DOI `10.21468/SciPostPhysLectNotes.106`, CC0 1.0) under standard Lean axioms.

## Main declarations

- Section 15 (MFT current large deviations and time-reversal fluctuation theorem):
  `HasMeanMacroCurrent`, `mftTimeRevDensity`, `mftTimeRevCurrent`,
  `satisfiesContinuity1D_mftTimeRev`, `mftTimeRevDensity_boundary`,
  `hasMeanMacroCurrent_mftTimeRevCurrent`, `mftIntegratedCurrent_sub_zero_eq`,
  `mftAction_sub_timeRev_boundary_eq`, `inv_mul_mftAction_sub_timeRev_eq`,
  `inv_mul_mftAction_sub_timeRev_periodic`, `tendsto_inv_mul_mftAction_sub_timeRev`,
  `exists_nonPeriodic_mftAction_sub_timeRev_witness`.

## Source correspondence

- `main.tex` (`arXiv:2505.15618v1`):
  - Section 15 (`\label{QtI}`, Remark on `\label{eqAA}`, lines 1739–1770).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_15618

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

private lemma int_icc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable f volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab hf

private lemma ibp_unit {u u' v v' : ℝ → ℝ} (hu : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (hu' : ContinuousOn u' (Icc 0 1)) (hv' : ContinuousOn v' (Icc 0 1)) :
    ∫ x in (0 : ℝ)..1, u x * v' x = u 1 * v 1 - u 0 * v 0 - ∫ x in (0 : ℝ)..1, u' x * v x := by
  rw [← uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at hu hv
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (int_icc zero_le_one hu') (int_icc zero_le_one hv')

private lemma integrableOn_uIoc_swap_gen {F : ℝ → ℝ → ℝ} {a b τ₀ τ : ℝ} (hab : a ≤ b)
    (hτ : τ₀ ≤ τ) (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc τ₀ τ)) :
    IntegrableOn (Function.uncurry fun t x ↦ F x t) (uIoc τ₀ τ ×ˢ uIoc a b) := by
  refine ((hF.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set ?_).swap
  rw [uIoc_of_le hab, uIoc_of_le hτ]
  exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self

private lemma intervalIntegrable_spatial_gen {F : ℝ → ℝ → ℝ} {a b τ₀ τ : ℝ} (hab : a ≤ b)
    (hτ : τ₀ ≤ τ) (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc τ₀ τ)) :
    IntervalIntegrable (fun t ↦ ∫ x in a..b, F x t) volume τ₀ τ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ]
  have hint := integrableOn_uIoc_swap_gen hab hτ hF
  rw [uIoc_of_le hab, uIoc_of_le hτ, IntegrableOn, Measure.volume_eq_prod,
    ← Measure.prod_restrict] at hint
  simp_rw [intervalIntegral.integral_of_le hab]; exact hint.integral_prod_left

private lemma cont_slice_x {F : ℝ → ℝ → ℝ} {a b τ₀ τ : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc τ₀ τ)) {t : ℝ} (ht : t ∈ Icc τ₀ τ) :
    ContinuousOn (fun x ↦ F x t) (Icc a b) :=
  (hF.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨hx, ht⟩).congr fun _ _ ↦ rfl

private lemma cont_slice_t {F : ℝ → ℝ → ℝ} {a b τ₀ τ : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc τ₀ τ)) {x : ℝ} (hx : x ∈ Icc a b) :
    ContinuousOn (fun t ↦ F x t) (Icc τ₀ τ) :=
  (hF.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hx, ht⟩).congr fun _ _ ↦ rfl

private lemma eqOn_closure_Icc_prod {F G : ℝ → ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hF : ContinuousOn (Function.uncurry F) (Icc (0 : ℝ) 1 ×ˢ Icc 0 τ))
    (hG : ContinuousOn (Function.uncurry G) (Icc (0 : ℝ) 1 ×ˢ Icc 0 τ))
    (hEq : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo 0 τ, F x t = G x t) :
    EqOn (Function.uncurry F) (Function.uncurry G) (Icc (0 : ℝ) 1 ×ˢ Icc 0 τ) := by
  refine Set.EqOn.of_subset_closure
    (fun (p : ℝ × ℝ) (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo 0 τ) ↦ hEq p.1 hp.1 p.2 hp.2) hF hG
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) ?_
  rw [closure_prod_eq, closure_Ioo (zero_ne_one' ℝ), closure_Ioo hτ.ne]

/-! ### Section 15: MFT Current Large Deviations and Time-Reversal Fluctuation Theorem -/

/-- Macroscopic time-integrated current constraint `∫_{0..τ} j(x, t) dt = q * τ` across `[0, 1]`. -/
def HasMeanMacroCurrent (j : ℝ → ℝ → ℝ) (τ q : ℝ) : Prop :=
  ∀ x ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..τ, j x t = q * τ

theorem hasMeanMacroCurrent_def :
    HasMeanMacroCurrent = fun (j : ℝ → ℝ → ℝ) (τ q : ℝ) ↦
      ∀ x ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..τ, j x t = q * τ := rfl

@[simp]
theorem hasMeanMacroCurrent_iff {j : ℝ → ℝ → ℝ} {τ q : ℝ} :
    HasMeanMacroCurrent j τ q ↔ ∀ x ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..τ, j x t = q * τ := Iff.rfl

/-- Time-reversed macroscopic density trajectory `ρ̃(x, t) = ρ(x, τ - t)` on horizon `[0, τ]`. -/
def mftTimeRevDensity (τ : ℝ) (ρ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := ρ x (τ - t)

theorem mftTimeRevDensity_def (τ : ℝ) (ρ : ℝ → ℝ → ℝ) :
    mftTimeRevDensity τ ρ = fun x t ↦ ρ x (τ - t) := rfl

@[simp, grind =]
theorem mftTimeRevDensity_apply (τ : ℝ) (ρ : ℝ → ℝ → ℝ) (x t : ℝ) :
    mftTimeRevDensity τ ρ x t = ρ x (τ - t) := rfl

/-- Time-reversed macroscopic current trajectory `j̃(x, t) = -j(x, τ - t)` on horizon `[0, τ]`. -/
def mftTimeRevCurrent (τ : ℝ) (j : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := -j x (τ - t)

theorem mftTimeRevCurrent_def (τ : ℝ) (j : ℝ → ℝ → ℝ) :
    mftTimeRevCurrent τ j = fun x t ↦ -j x (τ - t) := rfl

@[simp, grind =]
theorem mftTimeRevCurrent_apply (τ : ℝ) (j : ℝ → ℝ → ℝ) (x t : ℝ) :
    mftTimeRevCurrent τ j x t = -j x (τ - t) := rfl

/-- Time reversal on `[0, τ]` preserves the 1D continuity equation `∂_t ρ = -∂_x j`. -/
theorem satisfiesContinuity1D_mftTimeRev {ρ j : ℝ → ℝ → ℝ} {τ : ℝ}
    (hcont : SatisfiesContinuity1D ρ j 0 τ)
    (hρ_t : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo 0 τ, DifferentiableAt ℝ (ρ x) s) :
    SatisfiesContinuity1D (mftTimeRevDensity τ ρ) (mftTimeRevCurrent τ j) 0 τ := by
  intro x hx t ht
  have hτt : τ - t ∈ Ioo 0 τ := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hdt : HasDerivAt (fun s ↦ mftTimeRevDensity τ ρ x s) (-deriv (ρ x) (τ - t)) t :=
    (((hρ_t x hx (τ - t) hτt).hasDerivAt.comp t
      ((hasDerivAt_const t τ).sub (hasDerivAt_id t))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  have hdx : deriv (fun y ↦ mftTimeRevCurrent τ j y t) x = -deriv (fun y ↦ j y (τ - t)) x := by
    simp
  rw [hdt.deriv, hdx, hcont x hx (τ - t) hτt]

/-- Time reversal preserves fixed reservoir densities `ρ₁` at `x = 0` and `ρ₂` at `x = 1`. -/
theorem mftTimeRevDensity_boundary {ρ : ℝ → ℝ → ℝ} {τ ρ₁ ρ₂ : ℝ}
    (hbc : ∀ t ∈ Icc 0 τ, ρ 0 t = ρ₁ ∧ ρ 1 t = ρ₂) :
    ∀ t ∈ Icc 0 τ, mftTimeRevDensity τ ρ 0 t = ρ₁ ∧ mftTimeRevDensity τ ρ 1 t = ρ₂ :=
  fun t ht ↦ hbc (τ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Time reversal negates the mean macroscopic current from `q` to `-q`. -/
theorem hasMeanMacroCurrent_mftTimeRevCurrent {j : ℝ → ℝ → ℝ} {τ q : ℝ}
    (hj : HasMeanMacroCurrent j τ q) : HasMeanMacroCurrent (mftTimeRevCurrent τ j) τ (-q) := by
  intro x hx
  simp only [mftTimeRevCurrent_apply, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero, hj x hx]
  ring

/-- Spatial difference of time-averaged fluxes equals minus the net mass change. -/
theorem mftIntegratedCurrent_sub_zero_eq {ρ j : ℝ → ℝ → ℝ} {τ x : ℝ} (hτ : 0 < τ)
    (hx : x ∈ Icc (0 : ℝ) 1) (hcont : SatisfiesContinuity1D ρ j 0 τ)
    (hj_x : ∀ t ∈ Icc 0 τ, ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt (j · t) (deriv (j · t) y) y)
    (hρ_t : ∀ y ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 τ, HasDerivAt (ρ y) (deriv (ρ y) t) t)
    (hjx_c : ContinuousOn (Function.uncurry fun y t ↦ deriv (j · t) y) (Icc 0 1 ×ˢ Icc 0 τ))
    (hρt_c : ContinuousOn (Function.uncurry fun y t ↦ deriv (ρ y) t) (Icc 0 1 ×ˢ Icc 0 τ))
    (hjx_int : IntervalIntegrable (fun t ↦ j x t) volume 0 τ)
    (hj0_int : IntervalIntegrable (fun t ↦ j 0 t) volume 0 τ) :
    (∫ t in (0 : ℝ)..τ, j x t) - ∫ t in (0 : ℝ)..τ, j 0 t =
      -∫ y in (0 : ℝ)..x, (ρ y τ - ρ y 0) := by
  have hx0 : (0 : ℝ) ≤ x := hx.1
  have hτ0 : 0 ≤ τ := hτ.le
  have hrect : EqOn (Function.uncurry fun y t ↦ deriv (j · t) y)
      (Function.uncurry fun y t ↦ -deriv (ρ y) t) (Icc 0 1 ×ˢ Icc 0 τ) :=
    eqOn_closure_Icc_prod hτ hjx_c hρt_c.neg fun y hy t ht ↦ by
      rw [hcont y hy t ht, neg_neg]
  have hjx_sub : ContinuousOn (Function.uncurry fun y t ↦ deriv (j · t) y) (Icc 0 x ×ˢ Icc 0 τ) :=
    hjx_c.mono (prod_mono (Icc_subset_Icc_right hx.2) Subset.rfl)
  have hρt_sub : ContinuousOn (Function.uncurry fun y t ↦ deriv (ρ y) t) (Icc 0 x ×ˢ Icc 0 τ) :=
    hρt_c.mono (prod_mono (Icc_subset_Icc_right hx.2) Subset.rfl)
  have h1 : ∀ t ∈ Icc 0 τ, j x t - j 0 t = ∫ y in (0 : ℝ)..x, deriv (j · t) y := fun t ht ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hj_x t ht y ⟨(uIcc_of_le hx0 ▸ hy).1, (uIcc_of_le hx0 ▸ hy).2.trans hx.2⟩)
      (int_icc hx0 (cont_slice_x hjx_sub ht))).symm
  have h2 : ∀ y ∈ Icc (0 : ℝ) x, ρ y τ - ρ y 0 = ∫ t in (0 : ℝ)..τ, deriv (ρ y) t := fun y hy ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hρ_t y ⟨hy.1, hy.2.trans hx.2⟩ t (uIcc_of_le hτ0 ▸ ht))
      (int_icc hτ0 (cont_slice_t hρt_sub hy))).symm
  rw [← intervalIntegral.integral_sub hjx_int hj0_int]
  have hlhs : ∫ t in (0 : ℝ)..τ, (j x t - j 0 t) =
      ∫ t in (0 : ℝ)..τ, ∫ y in (0 : ℝ)..x, deriv (j · t) y := by
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le hτ0]; exact h1
  have hrhs : ∫ y in (0 : ℝ)..x, (ρ y τ - ρ y 0) =
      ∫ y in (0 : ℝ)..x, ∫ t in (0 : ℝ)..τ, deriv (ρ y) t := by
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le hx0]; exact h2
  rw [hlhs, hrhs, ← intervalIntegral.integral_neg,
    MeasureTheory.intervalIntegral_intervalIntegral_swap
      (integrableOn_uIoc_swap_gen hx0 hτ0 hjx_sub)]
  refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le hx0]; intro y hy
  dsimp only; rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le hτ0]; intro t ht
  dsimp only; exact @hrect (y, t) ⟨⟨hy.1, hy.2.trans hx.2⟩, ht⟩

/-- Exact finite-horizon MFT action difference between a trajectory `(ρ, j)` and its time
reversal `(mftTimeRevDensity τ ρ, mftTimeRevCurrent τ j)` under the Einstein relation
`2 D = σ f''` on a density domain `U`. -/
theorem mftAction_sub_timeRev_boundary_eq {D σ f : ℝ → ℝ} {U : Set ℝ} {ρ j : ℝ → ℝ → ℝ}
    {τ ρ₁ ρ₂ q : ℝ} (hτ : 0 < τ)
    (heinstein : ∀ r ∈ U, 2 * D r = σ r * deriv (deriv f) r) (hσ_ne : ∀ r ∈ U, σ r ≠ 0)
    (hf_deriv : ∀ r ∈ U, HasDerivAt f (deriv f r) r)
    (hf'_deriv : ∀ r ∈ U, HasDerivAt (deriv f) (deriv (deriv f) r) r)
    (hf''_cont : ContinuousOn (deriv (deriv f)) U)
    (hρ_mem : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 τ, ρ x t ∈ U)
    (hcont : SatisfiesContinuity1D ρ j 0 τ)
    (hbc : ∀ t ∈ Icc 0 τ, ρ 0 t = ρ₁ ∧ ρ 1 t = ρ₂)
    (hj0 : ∫ t in (0 : ℝ)..τ, j 0 t = q * τ)
    (hj1 : ∫ t in (0 : ℝ)..τ, j 1 t = q * τ)
    (hρ_x : ∀ t ∈ Icc 0 τ, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ ρ y t) (deriv (fun y ↦ ρ y t) x) x)
    (hj_x : ∀ t ∈ Icc 0 τ, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ j y t) (deriv (fun y ↦ j y t) x) x)
    (hρ_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 τ, HasDerivAt (ρ x) (deriv (ρ x) t) t)
    (hρ_c : ContinuousOn (Function.uncurry ρ) (Icc 0 1 ×ˢ Icc 0 τ))
    (hj_c : ContinuousOn (Function.uncurry j) (Icc 0 1 ×ˢ Icc 0 τ))
    (hρx_c : ContinuousOn (Function.uncurry fun x t ↦ deriv (fun y ↦ ρ y t) x)
      (Icc 0 1 ×ˢ Icc 0 τ))
    (hjx_c : ContinuousOn (Function.uncurry fun x t ↦ deriv (fun y ↦ j y t) x)
      (Icc 0 1 ×ˢ Icc 0 τ))
    (hρt_c : ContinuousOn (Function.uncurry fun x t ↦ deriv (ρ x) t) (Icc 0 1 ×ˢ Icc 0 τ))
    (hDρ_c : ContinuousOn (Function.uncurry fun x t ↦ D (ρ x t)) (Icc 0 1 ×ˢ Icc 0 τ))
    (hσρ_c : ContinuousOn (Function.uncurry fun x t ↦ σ (ρ x t)) (Icc 0 1 ×ˢ Icc 0 τ)) :
    mftAction D σ 0 τ ρ j -
        mftAction D σ 0 τ (mftTimeRevDensity τ ρ) (mftTimeRevCurrent τ j) =
      q * τ * (deriv f ρ₂ - deriv f ρ₁) +
        ((∫ x in (0 : ℝ)..1, f (ρ x τ)) - ∫ x in (0 : ℝ)..1, f (ρ x 0)) := by
  have hτ0 : 0 ≤ τ := hτ.le
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hf'_cont : ContinuousOn (deriv f) U :=
    fun r hr ↦ (hf'_deriv r hr).continuousAt.continuousWithinAt
  have hf_cont : ContinuousOn f U :=
    fun r hr ↦ (hf_deriv r hr).continuousAt.continuousWithinAt
  have hρ_maps : MapsTo (Function.uncurry ρ) (Icc (0 : ℝ) 1 ×ˢ Icc 0 τ) U :=
    fun ⟨x, t⟩ hxt ↦ hρ_mem x hxt.1 t hxt.2
  have hlag_c : ContinuousOn (Function.uncurry fun x t ↦
      mftLagrangian D σ (ρ x t) (deriv (fun y ↦ ρ y t) x) (j x t)) (Icc 0 1 ×ˢ Icc 0 τ) := by
    refine ContinuousOn.congr (f := Function.uncurry fun x t ↦
        (j x t + D (ρ x t) * deriv (fun y ↦ ρ y t) x) ^ 2 / (2 * σ (ρ x t))) ?_
      fun ⟨_, _⟩ _ ↦ rfl
    exact ((hj_c.add (hDρ_c.mul hρx_c)).pow 2).div (continuousOn_const.mul hσρ_c)
      fun ⟨x, t⟩ hxt ↦ mul_ne_zero two_ne_zero (hσ_ne _ (hρ_mem x hxt.1 t hxt.2))
  have hrev_eq : mftAction D σ 0 τ (mftTimeRevDensity τ ρ) (mftTimeRevCurrent τ j) =
      ∫ t in (0 : ℝ)..τ, ∫ x in (0 : ℝ)..1,
        mftLagrangian D σ (ρ x t) (deriv (fun y ↦ ρ y t) x) (-j x t) := by
    rw [mftAction_apply]
    have hflip : ∀ t : ℝ, (∫ x in (0 : ℝ)..1,
        mftLagrangian D σ (mftTimeRevDensity τ ρ x t)
          (deriv (fun y ↦ mftTimeRevDensity τ ρ y t) x) (mftTimeRevCurrent τ j x t)) =
        ∫ x in (0 : ℝ)..1, mftLagrangian D σ (ρ x (τ - t))
          (deriv (fun y ↦ ρ y (τ - t)) x) (-j x (τ - t)) := fun _ ↦ rfl
    simp_rw [hflip]
    rw [intervalIntegral.integral_comp_sub_left (fun s ↦ ∫ x in (0 : ℝ)..1,
      mftLagrangian D σ (ρ x s) (deriv (fun y ↦ ρ y s) x) (-j x s))]
    simp [sub_zero]
  have hlag_neg_c : ContinuousOn (Function.uncurry fun x t ↦
      mftLagrangian D σ (ρ x t) (deriv (fun y ↦ ρ y t) x) (-j x t)) (Icc 0 1 ×ˢ Icc 0 τ) := by
    refine ContinuousOn.congr (f := Function.uncurry fun x t ↦
        (-j x t + D (ρ x t) * deriv (fun y ↦ ρ y t) x) ^ 2 / (2 * σ (ρ x t))) ?_
      fun ⟨_, _⟩ _ ↦ rfl
    exact ((hj_c.neg.add (hDρ_c.mul hρx_c)).pow 2).div (continuousOn_const.mul hσρ_c)
      fun ⟨x, t⟩ hxt ↦ mul_ne_zero two_ne_zero (hσ_ne _ (hρ_mem x hxt.1 t hxt.2))
  have hsub_act : mftAction D σ 0 τ ρ j -
      mftAction D σ 0 τ (mftTimeRevDensity τ ρ) (mftTimeRevCurrent τ j) =
      ∫ t in (0 : ℝ)..τ, ∫ x in (0 : ℝ)..1, j x t * deriv (fun y ↦ deriv f (ρ y t)) x := by
    rw [hrev_eq, mftAction_apply, ← intervalIntegral.integral_sub
      (intervalIntegrable_spatial_gen h01 hτ0 hlag_c)
      (intervalIntegrable_spatial_gen h01 hτ0 hlag_neg_c)]
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le hτ0]; intro t ht
    dsimp only
    rw [← intervalIntegral.integral_sub
      (int_icc h01 (cont_slice_x hlag_c ht))
      (int_icc h01 (cont_slice_x hlag_neg_c ht))]
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le h01]; intro x hx
    have hxt : ρ x t ∈ U := hρ_mem x hx t ht
    have hcomp : HasDerivAt (fun y ↦ deriv f (ρ y t))
        (deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x) x :=
      ((hf'_deriv (ρ x t) hxt).comp x (hρ_x t ht x hx)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have hσne := hσ_ne (ρ x t) hxt
    have hEin := heinstein (ρ x t) hxt
    dsimp only; rw [mftLagrangian_def, mftLagrangian_def, hcomp.deriv]
    field_simp [hσne]
    linear_combination 2 * j x t * deriv (fun y ↦ ρ y t) x * hEin
  rw [hsub_act]
  have hibp : ∀ t ∈ Icc 0 τ, (∫ x in (0 : ℝ)..1, j x t * deriv (fun y ↦ deriv f (ρ y t)) x) =
      j 1 t * deriv f ρ₂ - j 0 t * deriv f ρ₁ -
        ∫ x in (0 : ℝ)..1, deriv (fun y ↦ j y t) x * deriv f (ρ x t) := by
    intro t ht
    have hcomp : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun y ↦ deriv f (ρ y t))
        (deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x) x := fun x hx ↦
      ((hf'_deriv (ρ x t) (hρ_mem x hx t ht)).comp x (hρ_x t ht x hx)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    have h_res := ibp_unit (hj_x t ht) hcomp (cont_slice_x hjx_c ht)
      ((hf''_cont.comp (cont_slice_x hρ_c ht) fun x hx ↦ hρ_mem x hx t ht).mul
        (cont_slice_x hρx_c ht))
    obtain ⟨h0, h1⟩ := hbc t ht
    have hcongr : (∫ x in (0 : ℝ)..1, j x t * deriv (fun y ↦ deriv f (ρ y t)) x) =
        ∫ x in (0 : ℝ)..1, j x t * (deriv (deriv f) (ρ x t) * deriv (fun y ↦ ρ y t) x) := by
      refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le h01]
      intro x hx; dsimp only; rw [(hcomp x hx).deriv]
    rw [hcongr, h_res, h0, h1]
  have hint_b1 : IntervalIntegrable (fun t ↦ j 1 t * deriv f ρ₂) volume 0 τ :=
    (int_icc hτ0 (cont_slice_t hj_c ⟨zero_le_one, le_rfl⟩)).mul_const _
  have hint_b0 : IntervalIntegrable (fun t ↦ j 0 t * deriv f ρ₁) volume 0 τ :=
    (int_icc hτ0 (cont_slice_t hj_c ⟨le_rfl, zero_le_one⟩)).mul_const _
  have hdx_f_c : ContinuousOn (Function.uncurry fun x t ↦
      deriv (fun y ↦ j y t) x * deriv f (ρ x t)) (Icc 0 1 ×ˢ Icc 0 τ) :=
    hjx_c.mul (hf'_cont.comp hρ_c hρ_maps)
  have hint_dx : IntervalIntegrable
      (fun t ↦ ∫ x in (0 : ℝ)..1, deriv (fun y ↦ j y t) x * deriv f (ρ x t)) volume 0 τ :=
    intervalIntegrable_spatial_gen h01 hτ0 hdx_f_c
  have hsplit : ∫ t in (0 : ℝ)..τ, ∫ x in (0 : ℝ)..1, j x t * deriv (fun y ↦ deriv f (ρ y t)) x =
      (∫ t in (0 : ℝ)..τ, j 1 t * deriv f ρ₂) - (∫ t in (0 : ℝ)..τ, j 0 t * deriv f ρ₁) -
        ∫ t in (0 : ℝ)..τ, ∫ x in (0 : ℝ)..1, deriv (fun y ↦ j y t) x * deriv f (ρ x t) := by
    rw [← intervalIntegral.integral_sub hint_b1 hint_b0,
      ← intervalIntegral.integral_sub (hint_b1.sub hint_b0) hint_dx]
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le hτ0]; exact hibp
  have hb_term : (∫ t in (0 : ℝ)..τ, j 1 t * deriv f ρ₂) -
      (∫ t in (0 : ℝ)..τ, j 0 t * deriv f ρ₁) = q * τ * (deriv f ρ₂ - deriv f ρ₁) := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, hj1, hj0]
    ring
  have hrect : EqOn (Function.uncurry fun x t ↦ deriv (fun y ↦ j y t) x)
      (Function.uncurry fun x t ↦ -deriv (ρ x) t) (Icc 0 1 ×ˢ Icc 0 τ) :=
    eqOn_closure_Icc_prod hτ hjx_c hρt_c.neg fun x hx t ht ↦ by
      rw [hcont x hx t ht, neg_neg]
  have hint_ftc : ∀ x ∈ Icc (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..τ, -deriv (ρ x) t * deriv f (ρ x t)) = -(f (ρ x τ) - f (ρ x 0)) := by
    intro x hx
    have hcomp : ∀ t ∈ uIcc 0 τ,
        HasDerivAt (fun s ↦ f (ρ x s)) (deriv f (ρ x t) * deriv (ρ x) t) t :=
      fun t ht ↦ (hf_deriv (ρ x t) (hρ_mem x hx t (uIcc_of_le hτ0 ▸ ht))).comp t
        (hρ_t x hx t (uIcc_of_le hτ0 ▸ ht))
    have hc : ContinuousOn (fun t ↦ deriv f (ρ x t) * deriv (ρ x) t) (Icc 0 τ) :=
      (hf'_cont.comp (cont_slice_t hρ_c hx) fun t ht ↦ hρ_mem x hx t ht).mul
        (cont_slice_t hρt_c hx)
    have hpos := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp (int_icc hτ0 hc)
    calc ∫ t in (0 : ℝ)..τ, -deriv (ρ x) t * deriv f (ρ x t)
        = ∫ t in (0 : ℝ)..τ, -(deriv f (ρ x t) * deriv (ρ x) t) :=
          intervalIntegral.integral_congr fun t _ ↦ by ring
      _ = -(∫ t in (0 : ℝ)..τ, deriv f (ρ x t) * deriv (ρ x) t) :=
          intervalIntegral.integral_neg
      _ = -(f (ρ x τ) - f (ρ x 0)) := congrArg Neg.neg hpos
  have hvol_term : ∫ t in (0 : ℝ)..τ, ∫ x in (0 : ℝ)..1, deriv (fun y ↦ j y t) x * deriv f (ρ x t) =
      -((∫ x in (0 : ℝ)..1, f (ρ x τ)) - ∫ x in (0 : ℝ)..1, f (ρ x 0)) := by
    rw [MeasureTheory.intervalIntegral_intervalIntegral_swap
      (integrableOn_uIoc_swap_gen h01 hτ0 hdx_f_c)]
    have hswap : ∫ x in (0 : ℝ)..1, ∫ t in (0 : ℝ)..τ, deriv (fun y ↦ j y t) x * deriv f (ρ x t) =
        ∫ x in (0 : ℝ)..1, -(f (ρ x τ) - f (ρ x 0)) := by
      refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le h01]; intro x hx
      calc ∫ t in (0 : ℝ)..τ, deriv (fun y ↦ j y t) x * deriv f (ρ x t)
          = ∫ t in (0 : ℝ)..τ, -deriv (ρ x) t * deriv f (ρ x t) := by
            refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le hτ0]; intro t ht
            dsimp only
            have hxy : deriv (fun y ↦ j y t) x = -deriv (ρ x) t := @hrect (x, t) ⟨hx, ht⟩
            rw [hxy]
        _ = -(f (ρ x τ) - f (ρ x 0)) := hint_ftc x hx
    rw [hswap, intervalIntegral.integral_neg]
    congr 1
    exact intervalIntegral.integral_sub
      (int_icc h01 (hf_cont.comp (cont_slice_x hρ_c ⟨hτ0, le_rfl⟩)
        fun x hx ↦ hρ_mem x hx τ ⟨hτ0, le_rfl⟩))
      (int_icc h01 (hf_cont.comp (cont_slice_x hρ_c ⟨le_rfl, hτ0⟩)
        fun x hx ↦ hρ_mem x hx 0 ⟨le_rfl, hτ0⟩))
  rw [hsplit, hb_term, hvol_term]; ring

/-- Scaled finite-horizon MFT action difference between `(ρ, j)` and its time reversal on a
density domain `U`. -/
theorem inv_mul_mftAction_sub_timeRev_eq {D σ f : ℝ → ℝ} {U : Set ℝ} {ρ j : ℝ → ℝ → ℝ}
    {τ ρ₁ ρ₂ q : ℝ} (hτ : 0 < τ)
    (heinstein : ∀ r ∈ U, 2 * D r = σ r * deriv (deriv f) r) (hσ_ne : ∀ r ∈ U, σ r ≠ 0)
    (hf_deriv : ∀ r ∈ U, HasDerivAt f (deriv f r) r)
    (hf'_deriv : ∀ r ∈ U, HasDerivAt (deriv f) (deriv (deriv f) r) r)
    (hf''_cont : ContinuousOn (deriv (deriv f)) U)
    (hρ_mem : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 τ, ρ x t ∈ U)
    (hcont : SatisfiesContinuity1D ρ j 0 τ)
    (hbc : ∀ t ∈ Icc 0 τ, ρ 0 t = ρ₁ ∧ ρ 1 t = ρ₂)
    (hj0 : ∫ t in (0 : ℝ)..τ, j 0 t = q * τ)
    (hj1 : ∫ t in (0 : ℝ)..τ, j 1 t = q * τ)
    (hρ_x : ∀ t ∈ Icc 0 τ, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ ρ y t) (deriv (fun y ↦ ρ y t) x) x)
    (hj_x : ∀ t ∈ Icc 0 τ, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ j y t) (deriv (fun y ↦ j y t) x) x)
    (hρ_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 τ, HasDerivAt (ρ x) (deriv (ρ x) t) t)
    (hρ_c : ContinuousOn (Function.uncurry ρ) (Icc 0 1 ×ˢ Icc 0 τ))
    (hj_c : ContinuousOn (Function.uncurry j) (Icc 0 1 ×ˢ Icc 0 τ))
    (hρx_c : ContinuousOn (Function.uncurry fun x t ↦ deriv (fun y ↦ ρ y t) x)
      (Icc 0 1 ×ˢ Icc 0 τ))
    (hjx_c : ContinuousOn (Function.uncurry fun x t ↦ deriv (fun y ↦ j y t) x)
      (Icc 0 1 ×ˢ Icc 0 τ))
    (hρt_c : ContinuousOn (Function.uncurry fun x t ↦ deriv (ρ x) t) (Icc 0 1 ×ˢ Icc 0 τ))
    (hDρ_c : ContinuousOn (Function.uncurry fun x t ↦ D (ρ x t)) (Icc 0 1 ×ˢ Icc 0 τ))
    (hσρ_c : ContinuousOn (Function.uncurry fun x t ↦ σ (ρ x t)) (Icc 0 1 ×ˢ Icc 0 τ)) :
    τ⁻¹ * (mftAction D σ 0 τ ρ j -
        mftAction D σ 0 τ (mftTimeRevDensity τ ρ) (mftTimeRevCurrent τ j)) =
      q * (deriv f ρ₂ - deriv f ρ₁) +
        τ⁻¹ * ((∫ x in (0 : ℝ)..1, f (ρ x τ)) - ∫ x in (0 : ℝ)..1, f (ρ x 0)) := by
  rw [mftAction_sub_timeRev_boundary_eq hτ heinstein hσ_ne hf_deriv hf'_deriv hf''_cont hρ_mem
    hcont hbc hj0 hj1 hρ_x hj_x hρ_t hρ_c hj_c hρx_c hjx_c hρt_c hDρ_c hσρ_c]
  have hτne := hτ.ne'
  field_simp [hτne]

/-- Exact time-periodic MFT Gallavotti–Cohen fluctuation identity when `ρ(x, τ) = ρ(x, 0)`,
recovering both `q (f'(ρ₂) - f'(ρ₁))` and `q ∫_{ρ₁}^{ρ₂} 2 D(ρ) / σ(ρ) dρ`. -/
theorem inv_mul_mftAction_sub_timeRev_periodic {D σ f : ℝ → ℝ} {U : Set ℝ} {ρ j : ℝ → ℝ → ℝ}
    {τ ρ₁ ρ₂ q : ℝ} (hτ : 0 < τ)
    (heinstein : ∀ r ∈ U, 2 * D r = σ r * deriv (deriv f) r) (hσ_ne : ∀ r ∈ U, σ r ≠ 0)
    (hf_deriv : ∀ r ∈ U, HasDerivAt f (deriv f r) r)
    (hf'_deriv : ∀ r ∈ U, HasDerivAt (deriv f) (deriv (deriv f) r) r)
    (hf''_cont : ContinuousOn (deriv (deriv f)) U)
    (hρ_mem : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 τ, ρ x t ∈ U)
    (hIcc_sub : uIcc ρ₁ ρ₂ ⊆ U)
    (hcont : SatisfiesContinuity1D ρ j 0 τ)
    (hbc : ∀ t ∈ Icc 0 τ, ρ 0 t = ρ₁ ∧ ρ 1 t = ρ₂)
    (hper : ∀ x ∈ Icc (0 : ℝ) 1, ρ x τ = ρ x 0)
    (hj0 : ∫ t in (0 : ℝ)..τ, j 0 t = q * τ)
    (hj1 : ∫ t in (0 : ℝ)..τ, j 1 t = q * τ)
    (hρ_x : ∀ t ∈ Icc 0 τ, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ ρ y t) (deriv (fun y ↦ ρ y t) x) x)
    (hj_x : ∀ t ∈ Icc 0 τ, ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun y ↦ j y t) (deriv (fun y ↦ j y t) x) x)
    (hρ_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 τ, HasDerivAt (ρ x) (deriv (ρ x) t) t)
    (hρ_c : ContinuousOn (Function.uncurry ρ) (Icc 0 1 ×ˢ Icc 0 τ))
    (hj_c : ContinuousOn (Function.uncurry j) (Icc 0 1 ×ˢ Icc 0 τ))
    (hρx_c : ContinuousOn (Function.uncurry fun x t ↦ deriv (fun y ↦ ρ y t) x)
      (Icc 0 1 ×ˢ Icc 0 τ))
    (hjx_c : ContinuousOn (Function.uncurry fun x t ↦ deriv (fun y ↦ j y t) x)
      (Icc 0 1 ×ˢ Icc 0 τ))
    (hρt_c : ContinuousOn (Function.uncurry fun x t ↦ deriv (ρ x) t) (Icc 0 1 ×ˢ Icc 0 τ))
    (hDρ_c : ContinuousOn (Function.uncurry fun x t ↦ D (ρ x t)) (Icc 0 1 ×ˢ Icc 0 τ))
    (hσρ_c : ContinuousOn (Function.uncurry fun x t ↦ σ (ρ x t)) (Icc 0 1 ×ˢ Icc 0 τ)) :
    τ⁻¹ * (mftAction D σ 0 τ ρ j -
        mftAction D σ 0 τ (mftTimeRevDensity τ ρ) (mftTimeRevCurrent τ j)) =
      q * (deriv f ρ₂ - deriv f ρ₁) ∧
      q * (deriv f ρ₂ - deriv f ρ₁) = q * ∫ r in ρ₁..ρ₂, 2 * D r / σ r := by
  have hid := inv_mul_mftAction_sub_timeRev_eq hτ heinstein hσ_ne hf_deriv hf'_deriv hf''_cont
    hρ_mem hcont hbc hj0 hj1 hρ_x hj_x hρ_t hρ_c hj_c hρx_c hjx_c hρt_c hDρ_c hσρ_c
  have hzero : (∫ x in (0 : ℝ)..1, f (ρ x τ)) = ∫ x in (0 : ℝ)..1, f (ρ x 0) := by
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le zero_le_one]
    intro x hx; dsimp only; rw [hper x hx]
  have hftc : deriv f ρ₂ - deriv f ρ₁ = ∫ r in ρ₁..ρ₂, 2 * D r / σ r := by
    have heq : deriv f ρ₂ - deriv f ρ₁ = ∫ r in ρ₁..ρ₂, deriv (deriv f) r :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ hf'_deriv r (hIcc_sub hr))
        (hf''_cont.mono hIcc_sub).intervalIntegrable).symm
    rw [heq]; refine intervalIntegral.integral_congr fun r hr ↦ ?_
    have hrU := hIcc_sub hr
    have hσne := hσ_ne r hrU; have hE := heinstein r hrU; field_simp [hσne]; linarith
  rw [hzero, sub_self, mul_zero, add_zero] at hid
  exact ⟨hid, congrArg (q * ·) hftc⟩

/-- Asymptotic `τ → ∞` MFT Gallavotti–Cohen theorem for uniformly bounded free
energy `|f(ρ(x, t))| ≤ M` on a density domain `U`. -/
theorem tendsto_inv_mul_mftAction_sub_timeRev {D σ f : ℝ → ℝ} {U : Set ℝ}
    {ρs js : ℝ → ℝ → ℝ → ℝ} {ρ₁ ρ₂ q M : ℝ}
    (heinstein : ∀ r ∈ U, 2 * D r = σ r * deriv (deriv f) r) (hσ_ne : ∀ r ∈ U, σ r ≠ 0)
    (hf_deriv : ∀ r ∈ U, HasDerivAt f (deriv f r) r)
    (hf'_deriv : ∀ r ∈ U, HasDerivAt (deriv f) (deriv (deriv f) r) r)
    (hf''_cont : ContinuousOn (deriv (deriv f)) U)
    (hbound : ∀ τ > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 τ, |f (ρs τ x t)| ≤ M)
    (hcond : ∀ τ > 0,
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 τ, ρs τ x t ∈ U) ∧
      SatisfiesContinuity1D (ρs τ) (js τ) 0 τ ∧
      (∀ t ∈ Icc 0 τ, ρs τ 0 t = ρ₁ ∧ ρs τ 1 t = ρ₂) ∧
      ((∫ t in (0 : ℝ)..τ, js τ 0 t = q * τ) ∧ (∫ t in (0 : ℝ)..τ, js τ 1 t = q * τ)) ∧
      (∀ t ∈ Icc 0 τ, ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun y ↦ ρs τ y t) (deriv (fun y ↦ ρs τ y t) x) x) ∧
      (∀ t ∈ Icc 0 τ, ∀ x ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun y ↦ js τ y t) (deriv (fun y ↦ js τ y t) x) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 τ, HasDerivAt (ρs τ x) (deriv (ρs τ x) t) t) ∧
      ContinuousOn (Function.uncurry (ρs τ)) (Icc 0 1 ×ˢ Icc 0 τ) ∧
      ContinuousOn (Function.uncurry (js τ)) (Icc 0 1 ×ˢ Icc 0 τ) ∧
      ContinuousOn (Function.uncurry fun x t ↦ deriv (fun y ↦ ρs τ y t) x)
        (Icc 0 1 ×ˢ Icc 0 τ) ∧
      ContinuousOn (Function.uncurry fun x t ↦ deriv (fun y ↦ js τ y t) x)
        (Icc 0 1 ×ˢ Icc 0 τ) ∧
      ContinuousOn (Function.uncurry fun x t ↦ deriv (ρs τ x) t) (Icc 0 1 ×ˢ Icc 0 τ) ∧
      ContinuousOn (Function.uncurry fun x t ↦ D (ρs τ x t)) (Icc 0 1 ×ˢ Icc 0 τ) ∧
      ContinuousOn (Function.uncurry fun x t ↦ σ (ρs τ x t)) (Icc 0 1 ×ˢ Icc 0 τ)) :
    Tendsto (fun τ ↦ τ⁻¹ * (mftAction D σ 0 τ (ρs τ) (js τ) -
      mftAction D σ 0 τ (mftTimeRevDensity τ (ρs τ)) (mftTimeRevCurrent τ (js τ))))
      atTop (𝓝 (q * (deriv f ρ₂ - deriv f ρ₁))) := by
  have hlim_rem : Tendsto (fun τ : ℝ ↦ τ⁻¹ * ((∫ x in (0 : ℝ)..1, f (ρs τ x τ)) -
      ∫ x in (0 : ℝ)..1, f (ρs τ x 0))) atTop (𝓝 0) := by
    have hzero : Tendsto (fun τ : ℝ ↦ τ⁻¹ * (2 * M)) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul_const (2 * M)
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have hbd1 : |∫ x in (0 : ℝ)..1, f (ρs τ x τ)| ≤ M := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x ↦ f (ρs τ x τ)) (a := (0 : ℝ)) (b := 1) (C := M) fun x hx ↦ by
          rw [Real.norm_eq_abs]
          exact hbound τ hτ x ⟨(uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx).1.le,
            (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx).2⟩ τ ⟨hτ.le, le_rfl⟩
      simpa [Real.norm_eq_abs] using hle
    have hbd0 : |∫ x in (0 : ℝ)..1, f (ρs τ x 0)| ≤ M := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun x ↦ f (ρs τ x 0)) (a := (0 : ℝ)) (b := 1) (C := M) fun x hx ↦ by
          rw [Real.norm_eq_abs]
          exact hbound τ hτ x ⟨(uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx).1.le,
            (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hx).2⟩ 0 ⟨le_rfl, hτ.le⟩
      simpa [Real.norm_eq_abs] using hle
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hτ)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hbd1 hbd0) |>.trans_eq
      (two_mul M).symm) (inv_nonneg.mpr hτ.le)
  have hev : (fun τ ↦ τ⁻¹ * (mftAction D σ 0 τ (ρs τ) (js τ) -
      mftAction D σ 0 τ (mftTimeRevDensity τ (ρs τ)) (mftTimeRevCurrent τ (js τ)))) =ᶠ[atTop]
      fun τ ↦ q * (deriv f ρ₂ - deriv f ρ₁) +
        τ⁻¹ * ((∫ x in (0 : ℝ)..1, f (ρs τ x τ)) - ∫ x in (0 : ℝ)..1, f (ρs τ x 0)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    obtain ⟨hmem, h1, h2, ⟨hj0, hj1⟩, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hcond τ hτ
    exact inv_mul_mftAction_sub_timeRev_eq hτ heinstein hσ_ne hf_deriv hf'_deriv hf''_cont
      hmem h1 h2 hj0 hj1 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.add hlim_rem

/-- Explicit non-periodic smooth trajectory family witnessing non-vacuity and non-collapse of the
boundary free-energy term on `U = (0, 1)` for `D = σ = 1`, `f(r) = r²`, `ρ₁ = 1/4`, `ρ₂ = 3/4`,
and `q = 1`. -/
theorem exists_nonPeriodic_mftAction_sub_timeRev_witness :
    ∃ ρs js : ℝ → ℝ → ℝ → ℝ,
      (∀ r ∈ Ioo (0 : ℝ) 1, 2 * (1 : ℝ) = (1 : ℝ) * deriv (deriv (fun r : ℝ ↦ r ^ 2)) r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1, (1 : ℝ) ≠ 0) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ r ^ 2) (deriv (fun r : ℝ ↦ r ^ 2) r) r) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (deriv (fun r : ℝ ↦ r ^ 2)) (deriv (deriv (fun r : ℝ ↦ r ^ 2)) r) r) ∧
      ContinuousOn (deriv (deriv (fun r : ℝ ↦ r ^ 2))) (Ioo (0 : ℝ) 1) ∧
      (∀ τ > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 τ, |(ρs τ x t) ^ 2| ≤ 1) ∧
      (∀ τ > 0,
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 τ, ρs τ x t ∈ Ioo (0 : ℝ) 1) ∧
        SatisfiesContinuity1D (ρs τ) (js τ) 0 τ ∧
        (∀ t ∈ Icc 0 τ, ρs τ 0 t = 1 / 4 ∧ ρs τ 1 t = 3 / 4) ∧
        ((∫ t in (0 : ℝ)..τ, js τ 0 t = 1 * τ) ∧ (∫ t in (0 : ℝ)..τ, js τ 1 t = 1 * τ)) ∧
        (∀ t ∈ Icc 0 τ, ∀ x ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun y ↦ ρs τ y t) (deriv (fun y ↦ ρs τ y t) x) x) ∧
        (∀ t ∈ Icc 0 τ, ∀ x ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun y ↦ js τ y t) (deriv (fun y ↦ js τ y t) x) x) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 τ, HasDerivAt (ρs τ x) (deriv (ρs τ x) t) t) ∧
        ContinuousOn (Function.uncurry (ρs τ)) (Icc 0 1 ×ˢ Icc 0 τ) ∧
        ContinuousOn (Function.uncurry (js τ)) (Icc 0 1 ×ˢ Icc 0 τ) ∧
        ContinuousOn (Function.uncurry fun x t ↦ deriv (fun y ↦ ρs τ y t) x)
          (Icc 0 1 ×ˢ Icc 0 τ) ∧
        ContinuousOn (Function.uncurry fun x t ↦ deriv (fun y ↦ js τ y t) x)
          (Icc 0 1 ×ˢ Icc 0 τ) ∧
        ContinuousOn (Function.uncurry fun x t ↦ deriv (ρs τ x) t) (Icc 0 1 ×ˢ Icc 0 τ) ∧
        ContinuousOn (Function.uncurry fun _ _ ↦ (1 : ℝ)) (Icc 0 1 ×ˢ Icc 0 τ) ∧
        ContinuousOn (Function.uncurry fun _ _ ↦ (1 : ℝ)) (Icc 0 1 ×ˢ Icc 0 τ)) ∧
      (∀ τ > 0,
        ρs τ (1 / 4) τ ≠ ρs τ (1 / 4) 0 ∧
        (∫ x in (0 : ℝ)..1, (ρs τ x τ) ^ 2) - ∫ x in (0 : ℝ)..1, (ρs τ x 0) ^ 2 ≠ 0) := by
  let φ : ℝ → ℝ := fun x ↦ x * (1 - x) * (1 - 2 * x)
  let Φ : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x) ^ 2 / 2
  let ρs : ℝ → ℝ → ℝ → ℝ := fun τ x t ↦ 1 / 4 + x / 2 + (t / (2 * τ)) * φ x
  let js : ℝ → ℝ → ℝ → ℝ := fun τ x _ ↦ 1 - (1 / (2 * τ)) * Φ x
  have hf1 : deriv (fun r : ℝ ↦ r ^ 2) = fun r ↦ 2 * r := by
    ext r; simp
  have hf2 : deriv (deriv (fun r : ℝ ↦ r ^ 2)) = fun _ ↦ 2 := by
    rw [hf1]; ext r; simp
  have hφ_c : Continuous φ :=
    (continuous_id.mul (continuous_const.sub continuous_id)).mul
      (continuous_const.sub (continuous_const.mul continuous_id))
  have hΦ_c : Continuous Φ :=
    ((continuous_id.pow 2).mul ((continuous_const.sub continuous_id).pow 2)).div_const 2
  have hφ_d : ∀ x, HasDerivAt φ (1 - 6 * x + 6 * x ^ 2) x := fun x ↦
    (((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub (hasDerivAt_id x))).mul
      ((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 2))).congr_deriv (by simp; ring)
  have hΦ_d : ∀ x, HasDerivAt Φ (φ x) x := fun x ↦
    (((hasDerivAt_pow 2 x).mul
      (((hasDerivAt_const x 1).sub (hasDerivAt_id x)).pow 2)).div_const 2).congr_deriv
      (by simp [φ]; ring)
  have hρx_d : ∀ τ x t, HasDerivAt (fun y ↦ ρs τ y t)
      (1 / 2 + (t / (2 * τ)) * (1 - 6 * x + 6 * x ^ 2)) x := fun τ x t ↦
    (((hasDerivAt_const x (1 / 4)).add ((hasDerivAt_id x).div_const 2)).add
      ((hφ_d x).const_mul (t / (2 * τ)))).congr_deriv (by ring)
  have hjx_d : ∀ τ x t, HasDerivAt (fun y ↦ js τ y t) (-(1 / (2 * τ)) * φ x) x := fun τ x t ↦
    ((hasDerivAt_const x 1).sub ((hΦ_d x).const_mul (1 / (2 * τ)))).congr_deriv (by ring)
  have hρt_d : ∀ τ x t, HasDerivAt (ρs τ x) ((1 / (2 * τ)) * φ x) t := fun τ x t ↦
    ((hasDerivAt_const t (1 / 4 + x / 2)).add
      (((hasDerivAt_id t).div_const (2 * τ)).mul_const (φ x))).congr_deriv (by ring)
  have hrange : ∀ τ > 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 τ,
      1 / 8 ≤ ρs τ x t ∧ ρs τ x t ≤ 7 / 8 := by
    intro τ hτ x hx t ht
    have h2τ : 0 < 2 * τ := by linarith
    have hs0 : 0 ≤ t / (2 * τ) := div_nonneg ht.1 h2τ.le
    have hs1 : t / (2 * τ) ≤ 1 / 2 := (div_le_iff₀ h2τ).mpr (by linarith [ht.2])
    have hq0 : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
    have hq1 : x * (1 - x) ≤ 1 / 4 := by
      linarith [sq_nonneg (x - 1 / 2), show (x - 1 / 2) ^ 2 = 1 / 4 - x * (1 - x) by ring]
    have hφ_hi : φ x ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (by linarith [hx.1] : 1 - 2 * x ≤ 1) hq0).trans (by linarith)
    have hφ_lo : -(1 / 4 : ℝ) ≤ φ x :=
      (by linarith : -(1 / 4 : ℝ) ≤ x * (1 - x) * (-1)).trans
        (mul_le_mul_of_nonneg_left (by linarith [hx.2] : -1 ≤ 1 - 2 * x) hq0)
    have hprod_hi : (t / (2 * τ)) * φ x ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_left hφ_hi hs0).trans (by linarith)
    have hprod_lo : -(1 / 8 : ℝ) ≤ (t / (2 * τ)) * φ x :=
      (by linarith : -(1 / 8 : ℝ) ≤ (t / (2 * τ)) * (-(1 / 4))).trans
        (mul_le_mul_of_nonneg_left hφ_lo hs0)
    dsimp only [ρs]; constructor <;> linarith [hx.1, hx.2]
  refine ⟨ρs, js, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r _; simp [hf2]
  · intro r _; exact one_ne_zero
  · intro r _; rw [hf1]; simpa using hasDerivAt_pow 2 r
  · intro r _; rw [hf2, hf1]; simpa using (hasDerivAt_id r).const_mul 2
  · rw [hf2]; exact continuousOn_const
  · intro τ hτ x hx t ht
    obtain ⟨hlo, hhi⟩ := hrange τ hτ x hx t ht
    rw [abs_of_nonneg (sq_nonneg _), sq]
    exact (mul_le_mul_of_nonneg_left (by linarith : ρs τ x t ≤ 1) (by linarith)).trans (by linarith)
  · intro τ hτ
    refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx t ht
      obtain ⟨hlo, hhi⟩ := hrange τ hτ x hx t ht
      exact ⟨by linarith, by linarith⟩
    · intro x _ t _
      rw [(hρt_d τ x t).deriv, (hjx_d τ x t).deriv]; ring
    · intro t _; simp [ρs, φ]; ring
    · simp [js, Φ]
    · simp [js, Φ]
    · intro t _ x _; rw [(hρx_d τ x t).deriv]; exact hρx_d τ x t
    · intro t _ x _; rw [(hjx_d τ x t).deriv]; exact hjx_d τ x t
    · intro x _ t _; rw [(hρt_d τ x t).deriv]; exact hρt_d τ x t
    · exact ((continuous_const.add (continuous_fst.div_const 2)).add
        ((continuous_snd.div_const (2 * τ)).mul (hφ_c.comp continuous_fst))).continuousOn
    · exact (continuous_const.sub (continuous_const.mul (hΦ_c.comp continuous_fst))).continuousOn
    · refine ContinuousOn.congr (f := fun p : ℝ × ℝ ↦
        1 / 2 + (p.2 / (2 * τ)) * (1 - 6 * p.1 + 6 * p.1 ^ 2)) ?_
        fun ⟨x, t⟩ _ ↦ (hρx_d τ x t).deriv
      exact (continuous_const.add ((continuous_snd.div_const (2 * τ)).mul
        ((continuous_const.sub (continuous_const.mul continuous_fst)).add
          (continuous_const.mul (continuous_fst.pow 2))))).continuousOn
    · refine ContinuousOn.congr (f := fun p : ℝ × ℝ ↦ -(1 / (2 * τ)) * φ p.1) ?_
        fun ⟨x, t⟩ _ ↦ (hjx_d τ x t).deriv
      exact (continuous_const.mul (hφ_c.comp continuous_fst)).continuousOn
    · refine ContinuousOn.congr (f := fun p : ℝ × ℝ ↦ (1 / (2 * τ)) * φ p.1) ?_
        fun ⟨x, t⟩ _ ↦ (hρt_d τ x t).deriv
      exact (continuous_const.mul (hφ_c.comp continuous_fst)).continuousOn
    · exact continuousOn_const
    · exact continuousOn_const
  · intro τ hτ
    have hτne : τ ≠ 0 := hτ.ne'
    have hτhalf : τ / (2 * τ) = 1 / 2 := by rw [mul_comm 2 τ, ← div_div, div_self hτne]
    constructor
    · intro heq
      have h2 : φ (1 / 4) = 3 / 32 := by dsimp only [φ]; ring
      dsimp only [ρs] at heq
      rw [hτhalf, h2, zero_div] at heq; linarith
    · let P : ℝ → ℝ := fun x ↦
        x ^ 2 / 8 - 5 * x ^ 4 / 8 + 17 * x ^ 5 / 20 - x ^ 6 / 2 + x ^ 7 / 7
      have hP_d : ∀ x, HasDerivAt P ((ρs τ x τ) ^ 2 - (ρs τ x 0) ^ 2) x := fun x ↦ by
        have hd : HasDerivAt P
            (x / 4 - 5 * x ^ 3 / 2 + 17 * x ^ 4 / 4 - 3 * x ^ 5 + x ^ 6) x :=
          ((((((hasDerivAt_pow 2 x).div_const 8).sub
            (((hasDerivAt_pow 4 x).const_mul 5).div_const 8)).add
            (((hasDerivAt_pow 5 x).const_mul 17).div_const 20)).sub
            ((hasDerivAt_pow 6 x).div_const 2)).add
            ((hasDerivAt_pow 7 x).div_const 7)).congr_deriv (by ring)
        refine hd.congr_deriv ?_
        dsimp only [ρs, φ]; rw [hτhalf]; ring
      have hcτ : Continuous (fun x ↦ (ρs τ x τ) ^ 2) :=
        ((continuous_const.add (continuous_id.div_const 2)).add
          (continuous_const.mul hφ_c)).pow 2
      have hc0 : Continuous (fun x ↦ (ρs τ x 0) ^ 2) :=
        ((continuous_const.add (continuous_id.div_const 2)).add
          (continuous_const.mul hφ_c)).pow 2
      rw [← intervalIntegral.integral_sub (hcτ.intervalIntegrable 0 1) (hc0.intervalIntegrable 0 1),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hP_d x)
          ((hcτ.sub hc0).intervalIntegrable 0 1)]
      dsimp only [P]; intro h; linarith

end

end Papers.arxiv_2505_15618
