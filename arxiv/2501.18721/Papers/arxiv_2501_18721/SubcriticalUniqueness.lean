module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18721.CEVConvolutionCauchy
public import Papers.arxiv_2501_18721.SublinearUniqueness
public import Papers.arxiv_2501_18721.TacklindUniqueness

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Subcritical Boundary Regime ($\alpha < 1$, $x \to 0^+$): Counterexamples and Uniqueness

Formalization of Section 5.4 ($\alpha < 1$, $x \to 0^+$) of Ekaterina A. Ladykova and Olga S.
Rozanova, *On non-uniqueness in the option valuation problem* (`arXiv:2501.18721v1`):

1. **Bounded zero-data Cauchy counterexamples (Section 5.4 growth bound)**:
   - `cevSubcriticalNullSol σ α = 1 - cevConvolutionCauchy σ α (fun _ ↦ 1)` for all $\alpha < 1$,
     satisfying $0 < U(t, x) < 1$ and $U(0, x) = 0$.
   - Elementary closed form `cevThreeQuarterNullSol` at $\alpha = 3/4 \in [1/2, 1)$, proving
     `refutes_superlin_of_three_quarter` against the Section 5.4 growth bound ($x f(1/x) \to 0$
     and $x^{\varepsilon - 1}$ integrable singularities without a boundary condition at $x = 0$).
2. **Repaired Section 5.4 uniqueness theorems via Kelvin duality**:
   - `cev_eq_of_tendsto_zero_of_linearGrowth_of_le_one`: uniform vanishing $|U - V| \le f(x) \to 0$
     as $x \to 0^+$ together with linear growth at $+\infty$ forces $U = V$ for all $\alpha \le 1$.
   - `cev_eq_of_tendsto_zero_of_tacklind_of_lt_one`: uniform vanishing at $x \to 0^+$ together with
     `HasCEVTacklindGrowthAtTopOn α` at $+\infty$ forces $U = V$ for all $\alpha < 1$.

## Main declarations

- `Papers.arxiv_2501_18721.cevSubcriticalNullSol`,
  `Papers.arxiv_2501_18721.cevSubcriticalNullSol_isCEVCauchySol`,
  `Papers.arxiv_2501_18721.cevSubcriticalNullSol_pos_lt_one`.
- `Papers.arxiv_2501_18721.cevThreeQuarterNullSol`,
  `Papers.arxiv_2501_18721.cevThreeQuarterNullSol_eq_subcritical`,
  `Papers.arxiv_2501_18721.refutes_superlin_of_three_quarter`.
- `Papers.arxiv_2501_18721.cev_eq_of_tendsto_zero_of_linearGrowth_of_le_one`,
  `Papers.arxiv_2501_18721.cev_eq_of_tendsto_zero_of_tacklind_of_lt_one`.

## Source correspondence

- **Section 5.4 ($\alpha < 1$ near $x = 0$, growth bound at `main.tex` L424--435)**:
  `Papers.arxiv_2501_18721.cevSubcriticalNullSol`,
  `Papers.arxiv_2501_18721.cevThreeQuarterNullSol`,
  `Papers.arxiv_2501_18721.refutes_superlin_of_three_quarter`,
  `Papers.arxiv_2501_18721.cev_eq_of_tendsto_zero_of_linearGrowth_of_le_one`,
  `Papers.arxiv_2501_18721.cev_eq_of_tendsto_zero_of_tacklind_of_lt_one`.

## Formalization Notes

- **Section 5.4, lines 424--433 (`main.tex` growth bound)**: Under $|U(t, x)| \le f(x)$ with
  $x f(1/x) \to 0$ as $x \to 0^+$ (and allowing $x^{\varepsilon - 1}$ singularities without
  boundary data at $x = 0$ for $1/2 \le \alpha < 1$), `cevThreeQuarterNullSol` ($\alpha = 3/4$)
  is a strictly positive zero-data CEV Cauchy solution bounded by $1$
  (`refutes_superlin_of_three_quarter`). Uniqueness holds under $f(x) \to 0$ as $x \to 0^+$
  paired with linear or Täcklind growth at $+\infty$.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2501_18721

open Filter MeasureTheory ParabolicPDE Set

/-! ### 1. Bounded Zero-Data Solutions and Refutation of the Section 5.4 Bound ($\alpha < 1$) -/

/-- Bounded zero-data CEV Cauchy solution `1 - cevConvolutionCauchy σ α (fun _ ↦ 1)` for
$\alpha < 1$. -/
def cevSubcriticalNullSol (σ α t x : ℝ) : ℝ :=
  if t ≤ 0 then 0 else 1 - cevConvolutionCauchy σ α (fun _ ↦ 1) t x

/-- Unfolding formula for `cevSubcriticalNullSol`. -/
theorem cevSubcriticalNullSol_def (σ α t x : ℝ) :
    cevSubcriticalNullSol σ α t x =
      if t ≤ 0 then 0 else 1 - cevConvolutionCauchy σ α (fun _ ↦ 1) t x := by rfl

/-- Simp/grind unfolding formula for `cevSubcriticalNullSol`. -/
@[simp, grind =]
theorem cevSubcriticalNullSol_apply (σ α t x : ℝ) :
    cevSubcriticalNullSol σ α t x =
      if t ≤ 0 then 0 else 1 - cevConvolutionCauchy σ α (fun _ ↦ 1) t x := by rfl

/-- For $\sigma > 0$ and $\alpha < 1$, `cevSubcriticalNullSol σ α` is a classical CEV Cauchy
solution with zero initial data satisfying $0 < U(t, x) < 1$ on $(0, \infty) \times (0, \infty)$. -/
theorem cevSubcriticalNullSol_isCEVCauchySol {σ α : ℝ} (hσ : 0 < σ) (hα : α < 1) (T : ℝ) :
    IsCEVCauchySol σ α T (fun _ ↦ 0) (cevSubcriticalNullSol σ α) := by
  have h1 : IsCEVCauchySol σ α T (fun _ ↦ 1) (fun _ _ ↦ 1) :=
    isCEVCauchySol_iff.mpr ⟨continuousOn_const,
      solvesCEVPDEOn_congr_pos (fun _ _ _ ↦ by ring) (solvesCEVPDEOn_affine σ α _ 1 0),
      fun _ _ ↦ rfl⟩
  have hc := h1.sub (cevConvolutionCauchy_isCEVCauchySol hσ hα.ne T continuousOn_const
    (fun _ _ ↦ by rw [abs_one]; linarith : ∀ η > 0, |(1 : ℝ)| ≤ 1 + 0 * η))
  have heq : ∀ t ≥ 0, ∀ x > 0,
      cevSubcriticalNullSol σ α t x = 1 - cevConvolutionCauchy σ α (fun _ ↦ 1) t x := by
    intro t ht x _
    rcases ht.eq_or_lt with rfl | ht_pos
    · simp
    · simp [not_le.mpr ht_pos]
  rw [isCEVCauchySol_iff] at hc ⊢
  refine ⟨hc.1.congr fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ by
      dsimp only [Function.uncurry]; exact heq t ht.1 x hx, ?_,
    fun x _ ↦ cevSubcriticalNullSol_apply σ α 0 x ▸ by simp⟩
  exact solvesCEVPDEOn_congr_pos (U₁ := fun t x ↦ 1 - cevConvolutionCauchy σ α (fun _ ↦ 1) t x)
    (U₂ := cevSubcriticalNullSol σ α) (fun s x _ ↦ by
      by_cases hs : s ≤ 0
      · simp [hs]
      · simp [hs]) hc.2.1

/-- Positivity and uniform bound $0 < U(t, x) < 1$ for `cevSubcriticalNullSol σ α` when
$\sigma > 0$, $\alpha < 1$, $t > 0$, and $x > 0$. -/
theorem cevSubcriticalNullSol_pos_lt_one {σ α t x : ℝ}
    (hσ : 0 < σ) (hα : α < 1) (ht : 0 < t) (hx : 0 < x) :
    0 < cevSubcriticalNullSol σ α t x ∧ cevSubcriticalNullSol σ α t x < 1 := by
  rw [cevSubcriticalNullSol_def]
  simp only [not_le.mpr ht, ↓reduceIte, cevConvolutionCauchy_of_pos σ α _ ht,
    cevConvolutionSol_const_one_of_lt_one hσ hα ht hx]
  exact ⟨sub_pos.mpr (TauCeti.regularizedGamma_lt_one _ _), sub_lt_self _
    (TauCeti.regularizedGamma_pos (neg_pos.mpr (fellerNu_neg hα))
      (div_pos (fellerCoord_pos hσ hα.ne hx) (by positivity)))⟩

/-- Explicit elementary $\alpha = 3/4 \in [1/2, 1)$ zero-data CEV Cauchy solution
$U(t, x) = (1 + 8\sqrt{x} / (\sigma^2 t)) \exp(-8\sqrt{x} / (\sigma^2 t))$, refuting
the Section 5.4 growth bound (`main.tex` L424--433). -/
def cevThreeQuarterNullSol (σ t x : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else (1 + 8 * Real.sqrt x / (σ ^ 2 * t)) * Real.exp (-8 * Real.sqrt x / (σ ^ 2 * t))

/-- Unfolding formula for `cevThreeQuarterNullSol`. -/
theorem cevThreeQuarterNullSol_def (σ t x : ℝ) :
    cevThreeQuarterNullSol σ t x =
      if t ≤ 0 then 0
      else (1 + 8 * Real.sqrt x / (σ ^ 2 * t)) * Real.exp (-8 * Real.sqrt x / (σ ^ 2 * t)) := by
  rfl

/-- Simp/grind unfolding formula for `cevThreeQuarterNullSol`. -/
@[simp, grind =]
theorem cevThreeQuarterNullSol_apply (σ t x : ℝ) :
    cevThreeQuarterNullSol σ t x =
      if t ≤ 0 then 0
      else (1 + 8 * Real.sqrt x / (σ ^ 2 * t)) * Real.exp (-8 * Real.sqrt x / (σ ^ 2 * t)) := by
  rfl

/-- For $\sigma > 0$, $t \ge 0$, and $x > 0$, `cevThreeQuarterNullSol σ t x` coincides with
`cevSubcriticalNullSol σ (3 / 4) t x`. -/
theorem cevThreeQuarterNullSol_eq_subcritical {σ t x : ℝ} (hσ : 0 < σ) (hx : 0 < x) :
    cevThreeQuarterNullSol σ t x = cevSubcriticalNullSol σ (3 / 4) t x := by
  rcases le_or_gt t 0 with ht | ht
  · simp [ht]
  · rw [cevThreeQuarterNullSol_def, cevSubcriticalNullSol_def]
    simp only [not_le.mpr ht, ↓reduceIte]
    rw [cevConvolutionCauchy_of_pos _ _ _ ht,
      cevConvolutionSol_const_one_of_lt_one hσ (by norm_num : (3 / 4 : ℝ) < 1) ht hx]
    have hnu : -fellerNu (3 / 4) = ((2 : ℕ) : ℝ) := by rw [fellerNu_def]; norm_num
    have hcoord : fellerCoord σ (3 / 4) x / (2 * t) = 8 * Real.sqrt x / (σ ^ 2 * t) := by
      rw [fellerCoord_def, show (2 : ℝ) * (1 - 3 / 4) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      field_simp [hσ.ne', ht.ne']; ring
    rw [hnu, hcoord, TauCeti.regularizedGamma_natCast (by norm_num) (by positivity)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one]
    rw [show -8 * Real.sqrt x / (σ ^ 2 * t) = -(8 * Real.sqrt x / (σ ^ 2 * t)) by ring]
    ring

/-- **Source Erratum (Section 5.4 growth bound, `main.tex` L424--433)**: For $\sigma > 0$ and
$T > 0$, taking $\alpha = 3/4 \in [1/2, 1)$ and
$f(x) = \mathbf{1}_{x \le 1} x^{-1/2} + \mathbf{1}_{x > 1}$,
`cevThreeQuarterNullSol σ` is a classical CEV Cauchy solution with zero initial data that satisfies
both $|U(t, x)| \le 1$ and $|U(t, x)| \le f(x)$ (with $\lim_{x \to 0^+} x f(1/x) = 0$ and
$\lim_{x \to 0^+} x f(x) = 0$), decays as $x \to \infty$, yet is strictly positive for all $t > 0$
and $x > 0$. -/
theorem refutes_superlin_of_three_quarter {σ : ℝ} (hσ : 0 < σ) (T : ℝ) :
    let f : ℝ → ℝ := fun x ↦ if x ≤ 1 then x ^ (-(1 / 2 : ℝ)) else 1
    IsCEVCauchySol σ (3 / 4) T (fun _ ↦ 0) (cevThreeQuarterNullSol σ) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x > 0, |cevThreeQuarterNullSol σ t x| ≤ 1 ∧
        |cevThreeQuarterNullSol σ t x| ≤ f x) ∧
      Tendsto (fun x ↦ x * f x⁻¹) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun x ↦ x * f x) (𝓝[>] 0) (𝓝 0) ∧
      (∀ t > 0, Tendsto (cevThreeQuarterNullSol σ t) atTop (𝓝 0)) ∧
      (∀ t > 0, ∀ x > 0, 0 < cevThreeQuarterNullSol σ t x) := by
  intro f
  have hsub := cevSubcriticalNullSol_isCEVCauchySol hσ (by norm_num : (3 / 4 : ℝ) < 1) T
  have heq_pos : ∀ s : ℝ, ∀ x > 0,
      cevThreeQuarterNullSol σ s x = cevSubcriticalNullSol σ (3 / 4) s x :=
    fun _ _ hx ↦ cevThreeQuarterNullSol_eq_subcritical hσ hx
  rw [isCEVCauchySol_iff] at hsub
  have hcauchy : IsCEVCauchySol σ (3 / 4) T (fun _ ↦ 0) (cevThreeQuarterNullSol σ) :=
    isCEVCauchySol_iff.mpr
      ⟨hsub.1.congr fun ⟨s, x⟩ ⟨_, hx⟩ ↦ by
        dsimp only [Function.uncurry]; exact heq_pos s x hx,
       solvesCEVPDEOn_congr_pos (fun s x hx ↦ (heq_pos s x hx).symm) hsub.2.1,
       fun x _ ↦ by simp⟩
  have hbd : ∀ t ∈ Set.Icc 0 T, ∀ x > 0,
      |cevThreeQuarterNullSol σ t x| ≤ 1 ∧ |cevThreeQuarterNullSol σ t x| ≤ f x := by
    intro t _ x hx
    have hle1 : |cevThreeQuarterNullSol σ t x| ≤ 1 := by
      rcases le_or_gt t 0 with ht | ht
      · simp [ht]
      · rw [heq_pos t x hx]
        obtain ⟨hp, hl⟩ :=
          cevSubcriticalNullSol_pos_lt_one (α := 3 / 4) hσ (by norm_num) ht hx
        rw [abs_of_pos hp]; exact hl.le
    refine ⟨hle1, hle1.trans ?_⟩
    dsimp only [f]
    split_ifs with hx1
    · rw [Real.rpow_neg hx.le, one_le_inv₀ (Real.rpow_pos_of_pos hx _)]
      exact Real.rpow_le_one hx.le hx1 (by norm_num)
    · exact le_rfl
  have hlim_inv : Tendsto (fun x ↦ x * f x⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun x : ℝ ↦ x * f x⁻¹) =ᶠ[𝓝[>] 0] fun x ↦ x := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin]
        with x (hx1 : x < 1) (hx0 : 0 < x)
      have : ¬ x⁻¹ ≤ 1 := not_le.mpr (one_lt_inv₀ hx0 |>.mpr hx1)
      simp [f, this]
    exact (tendsto_nhdsWithin_of_tendsto_nhds continuousAt_id).congr' hev.symm
  have hlim_x : Tendsto (fun x ↦ x * f x) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun x : ℝ ↦ x * f x) =ᶠ[𝓝[>] 0] fun x ↦ x ^ (1 / 2 : ℝ) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin]
        with x (hx1 : x < 1) (hx0 : 0 < x)
      simp only [f, hx1.le, ↓reduceIte]
      calc x * x ^ (-(1 / 2 : ℝ)) = x ^ (1 : ℝ) * x ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
        _ = x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    have hcont : Continuous (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)
    exact (tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using hcont.tendsto 0)).congr'
      hev.symm
  have hlim_inf : ∀ t > 0, Tendsto (cevThreeQuarterNullSol σ t) atTop (𝓝 0) := by
    intro t ht
    have hu : Tendsto (fun x : ℝ ↦ 8 * Real.sqrt x / (σ ^ 2 * t)) atTop atTop :=
      ((Real.tendsto_sqrt_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 8)).atTop_div_const
        (by positivity : 0 < σ ^ 2 * t))
    have h1 : Tendsto (fun u : ℝ ↦ (1 + u) * Real.exp (-u)) atTop (𝓝 0) := by
      have hid := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).add
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      rw [add_zero] at hid
      exact hid.congr fun u ↦ by simp only [pow_zero, one_mul, pow_one]; ring
    exact (h1.comp hu).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ by
      dsimp only [Function.comp_def]
      rw [cevThreeQuarterNullSol_def]
      simp only [not_le.mpr ht, ↓reduceIte]
      congr 2; ring)
  have hpos : ∀ t > 0, ∀ x > 0, 0 < cevThreeQuarterNullSol σ t x := fun t ht x hx ↦ by
    rw [heq_pos t x hx]
    exact (cevSubcriticalNullSol_pos_lt_one (α := 3 / 4) hσ (by norm_num) ht hx).1
  exact ⟨hcauchy, hbd, hlim_inv, hlim_x, hlim_inf, hpos⟩

/-! ### 2. Repaired Section 5.4 Uniqueness Theorems ($\alpha \le 1$) -/

/-- **Repaired Section 5.4 uniqueness theorem via Kelvin duality**: for $\sigma > 0$ and
$\alpha \le 1$, two classical CEV Cauchy solutions sharing initial data $\Phi$ whose difference
vanishes uniformly at $0^+$ (`|U t x - V t x| ≤ f x` with `f x → 0` as `x → 0⁺`) and has at most
linear growth at $+\infty$ (`|U t x - V t x| ≤ M₀ x` for $x > x_0$) coincide everywhere on
$[0, T] \times (0, \infty)$. -/
theorem cev_eq_of_tendsto_zero_of_linearGrowth_of_le_one {σ α T : ℝ} {Φ : ℝ → ℝ}
    {U V : ℝ → ℝ → ℝ}
    (hσ : 0 < σ) (hα : α ≤ 1) (hU : IsCEVCauchySol σ α T Φ U) (hV : IsCEVCauchySol σ α T Φ V)
    (hf : ∃ f : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, ∀ x > 0, |U t x - V t x| ≤ f x) ∧
      Tendsto f (𝓝[>] 0) (𝓝 0))
    (hlin : ∃ M₀ x₀, 0 < x₀ ∧ ∀ t ∈ Set.Icc 0 T, ∀ x > x₀, |U t x - V t x| ≤ M₀ * x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x > 0, U t x = V t x := by
  obtain ⟨f, hf_bd, hf_lim⟩ := hf
  obtain ⟨M₀, x₀, hx₀, hM₀⟩ := hlin
  set W : ℝ → ℝ → ℝ := kelvinInvert (fun t x ↦ U t x - V t x)
  have hW : IsCEVCauchySol σ (2 - α) T (fun _ ↦ 0) W := by
    have hdiff : IsCEVCauchySol σ α T (fun _ ↦ 0) (fun t x ↦ U t x - V t x) := by
      simpa only [sub_self] using hU.sub hV
    simpa only [mul_zero] using (isCEVCauchySol_kelvinInvert_iff (σ := σ) (α := α) (T := T)
      (Φ := fun _ ↦ (0 : ℝ)) (U := fun t x ↦ U t x - V t x)).mpr hdiff
  have hW0 : ∃ M₁ z₀, 0 < z₀ ∧ ∀ t ∈ Set.Icc 0 T, ∀ z ∈ Set.Ioo 0 z₀, |W t z| ≤ M₁ := by
    refine ⟨M₀, x₀⁻¹, inv_pos.mpr hx₀, fun t ht z hz ↦ ?_⟩
    have hx : x₀ < z⁻¹ := (lt_inv_comm₀ hx₀ hz.1).mpr hz.2
    dsimp only [W]
    rw [kelvinInvert_apply, abs_mul, abs_of_pos hz.1]
    exact (mul_le_mul_of_nonneg_left (hM₀ t ht z⁻¹ hx) hz.1.le).trans_eq
      (by rw [← mul_assoc, mul_comm z M₀, mul_assoc, mul_inv_cancel₀ hz.1.ne', mul_one])
  have hWf : ∃ g : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, ∀ z > 0, |W t z| ≤ g z) ∧
      Tendsto (fun z ↦ g z / z) atTop (𝓝 0) := by
    refine ⟨fun z ↦ z * f z⁻¹, fun t ht z hz ↦ ?_, ?_⟩
    · dsimp only [W]
      rw [kelvinInvert_apply, abs_mul, abs_of_pos hz]
      exact mul_le_mul_of_nonneg_left (hf_bd t ht z⁻¹ (inv_pos.mpr hz)) hz.le
    · have hinv : Tendsto (fun z : ℝ ↦ z⁻¹) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_inv_atTop_zero, (eventually_gt_atTop (0 : ℝ)).mono fun _ hz ↦ inv_pos.mpr hz⟩
      exact (hf_lim.comp hinv).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun z hz ↦ by
        dsimp only [Function.comp_def]; rw [mul_div_cancel_left₀ _ hz.ne'])
  have hW_zero := cev_eq_zero_of_sublinear_of_one_le hσ (by linarith) hW hW0 hWf
  intro t ht x hx
  have hxinv := hW_zero t ht x⁻¹ (inv_pos.mpr hx)
  dsimp only [W] at hxinv
  rw [kelvinInvert_apply, inv_inv] at hxinv
  exact sub_eq_zero.mp
    (mul_left_cancel₀ (inv_ne_zero hx.ne') (by simpa only [mul_zero] using hxinv))

/-- **Repaired Section 5.4 uniqueness in the full Täcklind class at $+\infty$ for $\alpha < 1$**:
uniform vanishing $|U(t, x) - V(t, x)| \le f(x) \to 0$ as $x \to 0^+$ together with
`HasCEVTacklindGrowthAtTopOn α` at $+\infty$ implies $U = V$ on $[0, T] \times (0, \infty)$. -/
theorem cev_eq_of_tendsto_zero_of_tacklind_of_lt_one {σ α T : ℝ} {Φ : ℝ → ℝ}
    {U V : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (hσ : 0 < σ) (hα : α < 1) (hh : IsTacklindFunction h)
    (hU : IsCEVCauchySol σ α T Φ U) (hV : IsCEVCauchySol σ α T Φ V)
    (hUg : HasCEVTacklindGrowthAtTopOn α U T h) (hVg : HasCEVTacklindGrowthAtTopOn α V T h)
    (hf : ∃ f : ℝ → ℝ, (∀ t ∈ Set.Icc 0 T, ∀ x > 0, |U t x - V t x| ≤ f x) ∧
      Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x > 0, U t x = V t x := by
  obtain ⟨f, hf_bd, hf_lim⟩ := hf
  refine cev_eq_of_hasCEVTacklindGrowthAtTopOn_of_tendsto_zero hσ hα hh hU hV hUg hVg ?_
  intro ε hε
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf_lim ε hε
  refine ⟨δ, hδ, fun t ht x hx ↦ (hf_bd t ht x hx.1).trans ?_⟩
  have hdist := hδ_lt hx.1 (by simpa only [Real.dist_eq, sub_zero, abs_of_pos hx.1] using hx.2)
  rw [Real.dist_eq, sub_zero] at hdist
  exact (le_abs_self (f x)).trans hdist.le

end Papers.arxiv_2501_18721

end
