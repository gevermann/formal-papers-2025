module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina A. Ladykova, Olga S. Rozanova,
   "On non-uniqueness in the option valuation problem", arXiv:2501.18721 (v1),
   https://arxiv.org/abs/2501.18721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2501_18721.FundamentalSolution
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Probability.Distributions.NoncentralChiSquared.PDF

/-!
# Total Spatial Mass and Boundary Flux of Feller's Fundamental Solution

Formalization of the spatial mass balance and boundary flux conditions for the Kepinski--Feller
fundamental solution $\mathcal{E}_\alpha(t, y; \xi)$ from Section 2 of Ekaterina A. Ladykova and
Olga S. Rozanova, *On non-uniqueness in the option valuation problem* (`arXiv:2501.18721v1`).

## Main declarations

- **Total spatial mass of $\mathcal{E}_\alpha$ and singular boundary component**:
  - `Papers.arxiv_2501_18721.integral_fellerFundSol_Ioi_of_one_lt`:
    $\int_0^\infty \mathcal{E}_\alpha(t, y; \xi)\,dy = 1$ for $\alpha > 1$.
  - `Papers.arxiv_2501_18721.integral_fellerFundSol_Ioi_of_lt_one`,
    `Papers.arxiv_2501_18721.integral_fellerFundSol_Ioi_lt_one_of_lt_one`:
    $\int_0^\infty \mathcal{E}_\alpha(t, y; \xi)\,dy =
    \gamma(-\nu, \xi/(2t)) / \Gamma(-\nu) < 1$ for $\alpha < 1$.
  - `Papers.arxiv_2501_18721.fellerFullMeasure`,
    `Papers.arxiv_2501_18721.fellerFullMeasure_univ_eq_one`,
    `Papers.arxiv_2501_18721.dirac_singleton_zero_of_pos`: mass-preserving probability measure
    with singular Dirac mass at $y = 0$.
- **Boundary flux**:
  - `Papers.arxiv_2501_18721.fellerFlux`,
    `Papers.arxiv_2501_18721.tendsto_fellerFlux_nhdsGT_zero_of_one_lt`,
    `Papers.arxiv_2501_18721.tendsto_fellerFlux_forward_nhdsGT_zero_of_lt_one`,
    `Papers.arxiv_2501_18721.tendsto_fellerFlux_atTop`.

## Source correspondence

- **Mass conservation and boundary flux** (Section 2, `main.tex`
  lines 225--237):
  `Papers.arxiv_2501_18721.integral_fellerFundSol_Ioi_of_lt_one`,
  `Papers.arxiv_2501_18721.integral_fellerFundSol_Ioi_lt_one_of_lt_one`,
  `Papers.arxiv_2501_18721.integral_fellerFundSol_Ioi_of_one_lt`,
  `Papers.arxiv_2501_18721.fellerFullMeasure`,
  `Papers.arxiv_2501_18721.fellerFullMeasure_univ_eq_one`,
  `Papers.arxiv_2501_18721.dirac_singleton_zero_of_pos`,
  `Papers.arxiv_2501_18721.fellerFlux`,
  `Papers.arxiv_2501_18721.tendsto_fellerFlux_nhdsGT_zero_of_one_lt`,
  `Papers.arxiv_2501_18721.tendsto_fellerFlux_forward_nhdsGT_zero_of_lt_one`,
  `Papers.arxiv_2501_18721.tendsto_fellerFlux_atTop`.

## Formalization Notes

- **Section 2, line 233 of `arXiv:2501.18721v1` ($\delta(\xi)$ vs. $\delta_0$ at $y = 0$)**:
  Line 233 prints the singular absorbing-boundary atom as $\delta(\xi)$ rather than $\delta_0$ (at
  $y = 0$). Using `Measure.dirac 0` yields a probability measure (`fellerFullMeasure_univ_eq_one`),
  whereas `Measure.dirac ξ` assigns zero mass to $\{0\}$ (`dirac_singleton_zero_of_pos`).
- **Section 2, lines 235--236 of `arXiv:2501.18721v1` (boundary flux drift parameter)**:
  Line 236 writes the zero-flux condition for $\alpha > 1$ with $c = (3-2\alpha)/(1-\alpha)$
  (`fellerBackwardC α`), whereas $(t, y) \mapsto \mathcal{E}_\alpha(t, y; \xi)$ solves the
  forward equation with $c_{\mathrm{fwd}} = (1-2\alpha)/(1-\alpha)$ (`fellerForwardC α`). For
  $\alpha > 1$, the boundary flux vanishes at both $0^+$ and $+\infty$ for either drift
  (`tendsto_fellerFlux_nhdsGT_zero_of_one_lt`, `tendsto_fellerFlux_atTop`), whereas for $\alpha < 1$
  the forward boundary flux at $0^+$ is strictly positive
  (`tendsto_fellerFlux_forward_nhdsGT_zero_of_lt_one`).
-/

public section

open scoped Topology

namespace Papers.arxiv_2501_18721

open Filter Set MeasureTheory

/-! ### 1. Total Spatial Integral of `fellerFundSol` over `(0, ∞)` -/

private lemma fellerFundSol_eq_noncentralChiSquared_of_one_lt {α t y ξ : ℝ}
    (hα : 1 < α) (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    fellerFundSol α t y ξ = t⁻¹ * TauCeti.Probability.noncentralChiSquaredPDFReal
      (2 * (1 + fellerNu α)) ⟨ξ / t, (div_pos hξ ht).le⟩ (y / t) := by
  have hν : 0 < fellerNu α := fellerNu_pos hα
  set l : NNReal := ⟨ξ / t, (div_pos hξ ht).le⟩
  have hl_pos : 0 < l := Subtype.mk_lt_mk.mpr (div_pos hξ ht)
  have hl_coe : (l : ℝ) = ξ / t := rfl
  rw [TauCeti.Probability.noncentralChiSquaredPDFReal_eq_besselI (by linarith)
      hl_pos (div_pos hy ht),
    fellerFundSol_def, abs_of_pos hν, hl_coe,
    show 2 * (1 + fellerNu α) / 4 - 1 / 2 = fellerNu α / 2 by ring,
    show 2 * (1 + fellerNu α) / 2 - 1 = fellerNu α by ring,
    show (y / t) / (ξ / t) = y / ξ by field_simp [ht.ne'],
    show -(y / t + ξ / t) / 2 = -(y + ξ) / (2 * t) by ring,
    show Real.sqrt ((ξ / t) * (y / t)) = Real.sqrt (y * ξ) / t by
      rw [show (ξ / t) * (y / t) = (y * ξ) / t ^ 2 by ring,
        Real.sqrt_div (mul_pos hy hξ).le, Real.sqrt_sq ht.le]]
  ring

/-- For $\alpha > 1$ ($\nu > 0$), $\mathcal{E}_\alpha(t, \cdot; \xi)$ has unit total mass
$\int_0^\infty \mathcal{E}_\alpha(t, y; \xi)\,dy = 1$ (`main.tex` line 236). -/
theorem integral_fellerFundSol_Ioi_of_one_lt {α t ξ : ℝ}
    (hα : 1 < α) (ht : 0 < t) (hξ : 0 < ξ) :
    ∫ y in Ioi 0, fellerFundSol α t y ξ = 1 := by
  have hν : 0 < fellerNu α := fellerNu_pos hα
  set k := 2 * (1 + fellerNu α); set l : NNReal := ⟨ξ / t, (div_pos hξ ht).le⟩
  rw [setIntegral_congr_fun measurableSet_Ioi
      (fun y hy ↦ fellerFundSol_eq_noncentralChiSquared_of_one_lt hα ht hy hξ),
    integral_const_mul,
    show (fun y : ℝ ↦ TauCeti.Probability.noncentralChiSquaredPDFReal k l (y / t)) =
      (fun y : ℝ ↦ TauCeti.Probability.noncentralChiSquaredPDFReal k l (t⁻¹ * y)) by
      ext y; ring_nf,
    MeasureTheory.integral_comp_mul_left_Ioi
      (TauCeti.Probability.noncentralChiSquaredPDFReal k l) 0 (inv_pos.mpr ht),
    mul_zero, inv_inv, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  have hIic : ∫ z in Iic (0 : ℝ), TauCeti.Probability.noncentralChiSquaredPDFReal k l z = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun _ hz ↦
      TauCeti.Probability.noncentralChiSquaredPDFReal_of_nonpos hz
  have huniv := setIntegral_union (s := Iic (0 : ℝ)) (t := Ioi (0 : ℝ))
    (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    (TauCeti.Probability.integrable_noncentralChiSquaredPDFReal k l).integrableOn
    (TauCeti.Probability.integrable_noncentralChiSquaredPDFReal k l).integrableOn
  rw [Iic_union_Ioi, setIntegral_univ, hIic, zero_add] at huniv
  exact huniv.symm.trans
    (TauCeti.Probability.integral_noncentralChiSquaredPDFReal_eq_one (by linarith) l)

private noncomputable def fellerSubTerm (m t ξ y : ℝ) (r : ℕ) : ℝ :=
  (Real.exp (-ξ / (2 * t)) * (ξ / (2 * t)) ^ ((r : ℝ) + m) / Real.Gamma ((r : ℝ) + 1 + m)) *
    ((y / (2 * t)) ^ r * Real.exp (-y / (2 * t)) / (2 * t * (r.factorial : ℝ)))

private lemma hasSum_fellerSubTerm_of_lt_one {α t y ξ : ℝ}
    (hα : α < 1) (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    HasSum (fellerSubTerm (-fellerNu α) t ξ y) (fellerFundSol α t y ξ) := by
  set m := -fellerNu α
  have hs := (Real.hasSum_besselI m (Real.sqrt (y * ξ) / t)).mul_left
    ((1 / (2 * t)) * (y / ξ) ^ (fellerNu α / 2) * Real.exp (-(y + ξ) / (2 * t)))
  have hfund_eq :
      1 / (2 * t) * (y / ξ) ^ (fellerNu α / 2) * Real.exp (-(y + ξ) / (2 * t)) *
        Real.besselI m (Real.sqrt (y * ξ) / t) = fellerFundSol α t y ξ := by
    rw [fellerFundSol_def, abs_of_neg (fellerNu_neg hα)]
  rw [hfund_eq] at hs
  refine hs.congr_fun fun r ↦ ?_
  have h2t : 0 < 2 * t := by positivity
  have hsq : (Real.sqrt (y * ξ) / t / 2) ^ (2 * (r : ℝ) + m) =
      y ^ ((r : ℝ) + m / 2) * ξ ^ ((r : ℝ) + m / 2) * (2 * t) ^ (-(2 * (r : ℝ) + m)) := by
    rw [div_div, mul_comm t 2, Real.div_rpow (Real.sqrt_nonneg _) h2t.le, Real.sqrt_eq_rpow,
      Real.mul_rpow hy.le hξ.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hy.le, ← Real.rpow_mul hξ.le, div_eq_mul_inv,
      ← Real.rpow_neg h2t.le, show (1 / 2 : ℝ) * (2 * (r : ℝ) + m) = (r : ℝ) + m / 2 by ring]
  have hy_pow : (y / ξ) ^ (fellerNu α / 2) * y ^ ((r : ℝ) + m / 2) = y ^ r * ξ ^ (m / 2) := by
    rw [Real.div_rpow hy.le hξ.le, div_eq_mul_inv, ← Real.rpow_neg hξ.le,
      show fellerNu α = -m by simp [m],
      show y ^ (-m / 2) * ξ ^ (-(-m / 2)) * y ^ ((r : ℝ) + m / 2) =
        (y ^ (-m / 2) * y ^ ((r : ℝ) + m / 2)) * ξ ^ (m / 2) by ring,
      ← Real.rpow_add hy, show -m / 2 + ((r : ℝ) + m / 2) = (r : ℝ) by ring, Real.rpow_natCast]
  have hξ_pow : ξ ^ (m / 2) * ξ ^ ((r : ℝ) + m / 2) = ξ ^ ((r : ℝ) + m) := by
    rw [← Real.rpow_add hξ]; congr 1; ring
  have ht_pow : (1 / (2 * t)) * (2 * t) ^ (-(2 * (r : ℝ) + m)) =
      (2 * t) ^ (-((r : ℝ) + m)) * (((2 * t) ^ r)⁻¹ * (2 * t)⁻¹) := by
    rw [show 1 / (2 * t) = (2 * t) ^ (-1 : ℝ) by rw [Real.rpow_neg h2t.le, Real.rpow_one, one_div],
      ← Real.rpow_add h2t, ← Real.rpow_natCast (2 * t) r, ← Real.rpow_neg h2t.le,
      ← Real.rpow_neg_one (2 * t), ← Real.rpow_add h2t, ← Real.rpow_add h2t]
    congr 1; ring
  rw [fellerSubTerm, hsq, show Real.exp (-(y + ξ) / (2 * t)) =
      Real.exp (-ξ / (2 * t)) * Real.exp (-y / (2 * t)) by rw [← Real.exp_add]; congr 1; ring,
    Real.div_rpow hξ.le h2t.le, div_pow,
    div_eq_mul_inv (ξ ^ ((r : ℝ) + m)), ← Real.rpow_neg h2t.le,
    div_eq_mul_inv (y ^ r)]
  symm
  calc (1 / (2 * t)) * (y / ξ) ^ (fellerNu α / 2) *
        (Real.exp (-ξ / (2 * t)) * Real.exp (-y / (2 * t))) *
        ((y ^ ((r : ℝ) + m / 2) * ξ ^ ((r : ℝ) + m / 2) * (2 * t) ^ (-(2 * (r : ℝ) + m))) /
          ((r.factorial : ℝ) * Real.Gamma ((r : ℝ) + m + 1)))
      = ((1 / (2 * t)) * (2 * t) ^ (-(2 * (r : ℝ) + m))) *
          (((y / ξ) ^ (fellerNu α / 2) * y ^ ((r : ℝ) + m / 2)) * ξ ^ ((r : ℝ) + m / 2)) *
          Real.exp (-ξ / (2 * t)) * Real.exp (-y / (2 * t)) /
          ((r.factorial : ℝ) * Real.Gamma ((r : ℝ) + m + 1)) := by ring
    _ = _ := by
        rw [ht_pow, hy_pow, mul_assoc (y ^ r), hξ_pow,
          show (r : ℝ) + m + 1 = (r : ℝ) + 1 + m by ring]
        ring

private lemma integral_fellerSubTerm_Ioi {m t ξ : ℝ} (ht : 0 < t) (r : ℕ) :
    ∫ y in Ioi 0, fellerSubTerm m t ξ y r =
      Real.exp (-ξ / (2 * t)) * (ξ / (2 * t)) ^ ((r : ℝ) + m) / Real.Gamma ((r : ℝ) + 1 + m) := by
  have h2t : 0 < 2 * t := by positivity
  have hgam : ∫ u in Ioi 0, u ^ r * Real.exp (-u) = (r.factorial : ℝ) := by
    have hg := Real.Gamma_eq_integral (s := (r : ℝ) + 1) (by positivity)
    rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at hg
    rw [hg]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [Real.rpow_natCast]; ring
  have hscale : ∫ y in Ioi 0, (y / (2 * t)) ^ r * Real.exp (-y / (2 * t)) =
      (2 * t) * (r.factorial : ℝ) := by
    have hc := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ u ^ r * Real.exp (-u)) 0 (inv_pos.mpr h2t)
    rw [mul_zero, inv_inv, smul_eq_mul, hgam] at hc
    rw [← hc]; refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_; ring_nf
  simp only [fellerSubTerm, div_eq_mul_inv]
  rw [integral_const_mul, integral_mul_const]
  have hscale' : ∫ a in Ioi 0, (a * (2 * t)⁻¹) ^ r * Real.exp (-a * (2 * t)⁻¹) =
      (2 * t) * (r.factorial : ℝ) := by
    rw [← hscale]; refine setIntegral_congr_fun measurableSet_Ioi fun a _ ↦ ?_; ring_nf
  rw [hscale']
  field_simp [h2t.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))]

private lemma hasSum_regularizedGamma_series {m z : ℝ} (hm : 0 < m) (hz : 0 < z) :
    HasSum (fun r : ℕ ↦ Real.exp (-z) * z ^ ((r : ℝ) + m) / Real.Gamma ((r : ℝ) + 1 + m))
      (TauCeti.regularizedGamma m z) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun r ↦ by
    have : 0 < Real.Gamma ((r : ℝ) + 1 + m) := Real.Gamma_pos_of_pos (by positivity); positivity)]
  have htel : ∀ N : ℕ,
      ∑ r ∈ Finset.range N, Real.exp (-z) * z ^ ((r : ℝ) + m) / Real.Gamma ((r : ℝ) + 1 + m) =
        TauCeti.regularizedGamma m z - TauCeti.regularizedGamma (m + N) z := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one,
        show m + ((N : ℝ) + 1) = (m + (N : ℝ)) + 1 by ring,
        TauCeti.regularizedGamma_add_one (by positivity) hz.le,
        show (N : ℝ) + m = m + (N : ℝ) by ring, show (N : ℝ) + 1 + m = m + (N : ℝ) + 1 by ring]
      ring
  have hrem : Tendsto (fun N : ℕ ↦ TauCeti.regularizedGamma (m + N) z) atTop (𝓝 0) := by
    have hdom : Tendsto (fun N : ℕ ↦ z ^ (m + 1) / Real.Gamma (m + 1) *
        (z ^ (N - 1) / ((N - 1).factorial : ℝ))) atTop (𝓝 0) := by
      have hs : Tendsto (fun k : ℕ ↦ z ^ (m + 1) / Real.Gamma (m + 1) *
          (z ^ k / (k.factorial : ℝ))) atTop (𝓝 0) := by
        simpa using ((Real.summable_pow_div_factorial z).tendsto_atTop_zero).const_mul
          (z ^ (m + 1) / Real.Gamma (m + 1))
      exact hs.comp (tendsto_sub_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun N ↦ TauCeti.regularizedGamma_nonneg _ _) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
    have hmN : 0 < m + ((k + 1 : ℕ) : ℝ) := by positivity
    have hexp_pos : 0 ≤ m + ((k + 1 : ℕ) : ℝ) - 1 := by simp; linarith
    rw [TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral hz.le,
      div_le_iff₀ (Real.Gamma_pos_of_pos hmN)]
    have hint : ∫ u in (0 : ℝ)..z, u ^ (m + ((k + 1 : ℕ) : ℝ) - 1) * Real.exp (-u) ≤
        ∫ _ in (0 : ℝ)..z, z ^ (m + ((k + 1 : ℕ) : ℝ) - 1) :=
      intervalIntegral.integral_mono_on hz.le
        (TauCeti.intervalIntegrable_rpow_mul_exp_neg (by linarith) 0 z)
        intervalIntegrable_const fun u hu ↦
        (mul_le_of_le_one_right (Real.rpow_nonneg hu.1 _)
          (Real.exp_le_one_iff.mpr (by linarith [hu.1]))).trans
          (Real.rpow_le_rpow hu.1 hu.2 hexp_pos)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm z] at hint
    have hgam_le : ∀ j : ℕ, Real.Gamma (m + 1) * (j.factorial : ℝ) ≤
        Real.Gamma (m + ((j + 1 : ℕ) : ℝ)) := by
      intro j; induction j with
      | zero => simp
      | succ j ihj =>
        have hstep : m + ((j + 1 + 1 : ℕ) : ℝ) = (m + ((j + 1 : ℕ) : ℝ)) + 1 := by
          push_cast; ring
        have hrec := Real.Gamma_add_one (by positivity : m + ((j + 1 : ℕ) : ℝ) ≠ 0)
        rw [hstep, hrec, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        calc Real.Gamma (m + 1) * (((j : ℝ) + 1) * (j.factorial : ℝ))
            = ((j : ℝ) + 1) * (Real.Gamma (m + 1) * (j.factorial : ℝ)) := by ring
          _ ≤ (m + ((j + 1 : ℕ) : ℝ)) * Real.Gamma (m + ((j + 1 : ℕ) : ℝ)) :=
              mul_le_mul (by push_cast; linarith) ihj (by positivity) (by positivity)
          _ = (m + ((j : ℝ) + 1)) * Real.Gamma (m + ((j : ℝ) + 1)) := by push_cast; rfl
    have hgam1 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by positivity)
    rw [Nat.add_sub_cancel]
    calc ∫ u in (0 : ℝ)..z, u ^ (m + ((k + 1 : ℕ) : ℝ) - 1) * Real.exp (-u)
        ≤ z ^ (m + ((k + 1 : ℕ) : ℝ) - 1) * z := hint
      _ = z ^ (m + 1) * z ^ k := by
          rw [Nat.cast_add, Nat.cast_one, show m + ((k : ℝ) + 1) - 1 = m + (k : ℝ) by ring,
            Real.rpow_add hz, Real.rpow_add_one hz.ne', Real.rpow_natCast]
          ring
      _ = (z ^ (m + 1) / Real.Gamma (m + 1) * (z ^ k / (k.factorial : ℝ))) *
            (Real.Gamma (m + 1) * (k.factorial : ℝ)) := by
          field_simp [hgam1.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
      _ ≤ (z ^ (m + 1) / Real.Gamma (m + 1) * (z ^ k / (k.factorial : ℝ))) *
            Real.Gamma (m + ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (hgam_le k) (by positivity)
  simp_rw [htel]; simpa using tendsto_const_nhds.sub hrem

private lemma lintegral_fellerFundSol_Ioi_of_lt_one {α t ξ : ℝ}
    (hα : α < 1) (ht : 0 < t) (hξ : 0 < ξ) :
    ∫⁻ y in Ioi 0, ENNReal.ofReal (fellerFundSol α t y ξ) =
      ENNReal.ofReal (TauCeti.regularizedGamma (-fellerNu α) (ξ / (2 * t))) := by
  have hm : 0 < -fellerNu α := neg_pos.mpr (fellerNu_neg hα)
  set m := -fellerNu α
  have hnonneg : ∀ r : ℕ, ∀ y ∈ Ioi (0 : ℝ), 0 ≤ fellerSubTerm m t ξ y r :=
    fun r y (hy : 0 < y) ↦ by
      have : 0 < Real.Gamma ((r : ℝ) + 1 + m) := Real.Gamma_pos_of_pos (by positivity)
      unfold fellerSubTerm; positivity
  have hcongr : (fun y ↦ ENNReal.ofReal (fellerFundSol α t y ξ)) =ᵐ[volume.restrict (Ioi 0)]
      fun y ↦ ∑' r : ℕ, ENNReal.ofReal (fellerSubTerm m t ξ y r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    rw [← (hasSum_fellerSubTerm_of_lt_one hα ht hy hξ).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun r ↦ hnonneg r y hy)
        (hasSum_fellerSubTerm_of_lt_one hα ht hy hξ).summable]
  rw [lintegral_congr_ae hcongr,
    MeasureTheory.lintegral_tsum (fun r ↦ (by unfold fellerSubTerm; fun_prop :
      Measurable fun y ↦ fellerSubTerm m t ξ y r).ennreal_ofReal.aemeasurable)]
  have hterm_lin : ∀ r : ℕ, ∫⁻ y in Ioi 0, ENNReal.ofReal (fellerSubTerm m t ξ y r) =
      ENNReal.ofReal (Real.exp (-ξ / (2 * t)) * (ξ / (2 * t)) ^ ((r : ℝ) + m) /
        Real.Gamma ((r : ℝ) + 1 + m)) := by
    intro r
    have hint_term : IntegrableOn (fellerSubTerm m t ξ · r) (Ioi 0) := by
      have h2t_inv : 0 < (2 * t)⁻¹ := inv_pos.mpr (by positivity)
      have hgam_int : IntegrableOn
          (fun x : ℝ ↦ Real.exp (-x) * x ^ ((r : ℝ) + 1 - 1)) (Ioi 0) :=
        Real.GammaIntegral_convergent (s := (r : ℝ) + 1) (by positivity)
      have hcomp : IntegrableOn
          (fun y : ℝ ↦ Real.exp (-((2 * t)⁻¹ * y)) * ((2 * t)⁻¹ * y) ^ ((r : ℝ) + 1 - 1))
          (Ioi 0) := by
        rw [MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
          (fun x : ℝ ↦ Real.exp (-x) * x ^ ((r : ℝ) + 1 - 1)) 0 h2t_inv, mul_zero]
        exact hgam_int
      have h1 : IntegrableOn
          (fun y : ℝ ↦ (y / (2 * t)) ^ r * Real.exp (-y / (2 * t))) (Ioi 0) :=
        hcomp.congr_fun (fun y _ ↦ by
          simp only [add_sub_cancel_right, Real.rpow_natCast]; ring) measurableSet_Ioi
      exact IntegrableOn.congr_fun
        ((h1.mul_const (2 * t * (r.factorial : ℝ))⁻¹).const_mul
          (Real.exp (-ξ / (2 * t)) * (ξ / (2 * t)) ^ ((r : ℝ) + m) /
            Real.Gamma ((r : ℝ) + 1 + m)))
        (fun y _ ↦ by simp only [fellerSubTerm, div_eq_mul_inv]) measurableSet_Ioi
    rw [← ofReal_integral_eq_lintegral_ofReal hint_term
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ hnonneg r y hy),
      integral_fellerSubTerm_Ioi ht r]
  simp_rw [hterm_lin]
  have hs := hasSum_regularizedGamma_series hm (div_pos hξ (by positivity : 0 < 2 * t))
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun r ↦ by
    have : 0 < Real.Gamma ((r : ℝ) + 1 + m) := Real.Gamma_pos_of_pos (by positivity); positivity)
    hs.summable, neg_div]

/-- For every $\alpha \ne 1$ and $t, \xi > 0$, $y \mapsto \mathcal{E}_\alpha(t, y; \xi)$ is
integrable on $(0, \infty)$. -/
theorem integrableOn_fellerFundSol_Ioi {α t ξ : ℝ}
    (hα : α ≠ 1) (ht : 0 < t) (hξ : 0 < ξ) :
    IntegrableOn (fun y ↦ fellerFundSol α t y ξ) (Ioi 0) := by
  rcases lt_or_gt_of_ne hα with hlt | hgt
  · have hmeas : Measurable (fun y ↦ fellerFundSol α t y ξ) := by
      rw [show (fun y ↦ fellerFundSol α t y ξ) = fun y ↦ (1 / (2 * t)) *
          (y / ξ) ^ (fellerNu α / 2) * Real.exp (-(y + ξ) / (2 * t)) *
          Real.besselI |fellerNu α| (Real.sqrt (y * ξ) / t) from
        funext fun y ↦ fellerFundSol_def α t y ξ]
      fun_prop [Real.measurable_besselI]
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    have hnorm : ∀ᵐ y ∂volume.restrict (Ioi 0),
        (‖fellerFundSol α t y ξ‖ₑ : ENNReal) = ENNReal.ofReal (fellerFundSol α t y ξ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      rw [Real.eNorm_eq_ofReal (fellerFundSol_pos ht hy hξ).le]
    rw [HasFiniteIntegral, lintegral_congr_ae hnorm,
      lintegral_fellerFundSol_Ioi_of_lt_one hlt ht hξ]
    exact ENNReal.ofReal_lt_top
  · set k := 2 * (1 + fellerNu α); set l : NNReal := ⟨ξ / t, (div_pos hξ ht).le⟩
    have h1 : IntegrableOn (fun y : ℝ ↦
        t⁻¹ * TauCeti.Probability.noncentralChiSquaredPDFReal k l (t⁻¹ * y)) (Ioi 0) :=
      ((MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (TauCeti.Probability.noncentralChiSquaredPDFReal k l) 0 (inv_pos.mpr ht)).mpr
        (TauCeti.Probability.integrable_noncentralChiSquaredPDFReal k l).integrableOn).const_mul _
    refine h1.congr_fun (fun y (hy : 0 < y) ↦ ?_) measurableSet_Ioi
    rw [fellerFundSol_eq_noncentralChiSquared_of_one_lt hgt ht hy hξ, div_eq_inv_mul y t]

/-- For $\alpha < 1$ (in particular $0 < \alpha < 1$, where $\nu < 0$),
$\int_0^\infty \mathcal{E}_\alpha(t, y; \xi)\,dy = \gamma(-\nu, \xi/(2t)) / \Gamma(-\nu)$
(`main.tex` line 228). -/
theorem integral_fellerFundSol_Ioi_of_lt_one {α t ξ : ℝ}
    (hα : α < 1) (ht : 0 < t) (hξ : 0 < ξ) :
    ∫ y in Ioi 0, fellerFundSol α t y ξ =
      TauCeti.lowerIncompleteGamma (-fellerNu α) (ξ / (2 * t)) / Real.Gamma (-fellerNu α) := by
  have hlin := lintegral_fellerFundSol_Ioi_of_lt_one hα ht hξ
  have hint_E := integrableOn_fellerFundSol_Ioi hα.ne ht hξ
  rw [← TauCeti.regularizedGamma_eq_div, ← ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi fun y hy ↦ (fellerFundSol_pos ht hy hξ).le)
    (TauCeti.regularizedGamma_nonneg _ _),
    ofReal_integral_eq_lintegral_ofReal hint_E
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦ (fellerFundSol_pos ht hy hξ).le),
    hlin]

/-- For $\alpha < 1$, the total spatial mass $\int_0^\infty \mathcal{E}_\alpha(t, y; \xi)\,dy < 1$
(`main.tex` line 228). -/
theorem integral_fellerFundSol_Ioi_lt_one_of_lt_one {α t ξ : ℝ}
    (hα : α < 1) (ht : 0 < t) (hξ : 0 < ξ) :
    ∫ y in Ioi 0, fellerFundSol α t y ξ < 1 := by
  rw [integral_fellerFundSol_Ioi_of_lt_one hα ht hξ, ← TauCeti.regularizedGamma_eq_div]
  exact TauCeti.regularizedGamma_lt_one _ _

/-- Mass-preserving fundamental measure on $\mathbb{R}$ for $\alpha < 1$, augmenting the continuous
density $\mathcal{E}_\alpha(t, y; \xi)$ on $(0, \infty)$ with the singular point mass
$(1 - P(-\nu, \xi/(2t)))\,\delta_0$ at $y = 0$ (`main.tex` line 233 prints $\delta(\xi)$). -/
noncomputable def fellerFullMeasure (α t ξ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun y ↦ ENNReal.ofReal (fellerFundSol α t y ξ)) +
    ENNReal.ofReal (1 - TauCeti.regularizedGamma (-fellerNu α) (ξ / (2 * t))) • Measure.dirac 0

/-- Unfolding formula for `fellerFullMeasure`. -/
theorem fellerFullMeasure_def (α t ξ : ℝ) :
    fellerFullMeasure α t ξ =
      (volume.restrict (Ioi 0)).withDensity (fun y ↦ ENNReal.ofReal (fellerFundSol α t y ξ)) +
        ENNReal.ofReal (1 - TauCeti.regularizedGamma (-fellerNu α) (ξ / (2 * t))) •
          Measure.dirac 0 := by rfl

/-- For $\alpha < 1$ and $t, \xi > 0$, `fellerFullMeasure α t ξ` is a probability measure on
$\mathbb{R}$ (`fellerFullMeasure α t ξ Set.univ = 1`), whereas a Dirac mass at $\xi > 0$ puts
zero mass at the absorbing boundary $y = 0$. -/
theorem fellerFullMeasure_univ_eq_one {α t ξ : ℝ} (hα : α < 1) (ht : 0 < t) (hξ : 0 < ξ) :
    fellerFullMeasure α t ξ Set.univ = 1 := by
  have hP_nn : 0 ≤ TauCeti.regularizedGamma (-fellerNu α) (ξ / (2 * t)) :=
    TauCeti.regularizedGamma_nonneg _ _
  have hP_lt : TauCeti.regularizedGamma (-fellerNu α) (ξ / (2 * t)) < 1 :=
    TauCeti.regularizedGamma_lt_one _ _
  rw [fellerFullMeasure_def, add_apply,
    MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_fellerFundSol_Ioi_of_lt_one hα ht hξ,
    smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply, mul_one,
    ← ENNReal.ofReal_add hP_nn (by linarith), add_sub_cancel, ENNReal.ofReal_one]

/-- A Dirac mass placed at $\xi > 0$ (as printed in line 233 of `arXiv:2501.18721v1`) assigns
zero mass to the absorbing boundary $\{0\}$. -/
theorem dirac_singleton_zero_of_pos {ξ : ℝ} (hξ : 0 < ξ) :
    Measure.dirac ξ ({0} : Set ℝ) = 0 := by
  simp [hξ.ne]

/-! ### 2. Boundary Flux and Mass Conservation vs. Absorption -/

/-- Boundary probability flux $(2 y w(y))' - c\,w(y)$ for Feller's equation with $a = 2$, $b = 0$
(`main.tex` line 236). -/
noncomputable def fellerFlux (c : ℝ) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  deriv (fun z ↦ 2 * z * w z) y - c * w y

/-- Unfolding formula for `fellerFlux`. -/
theorem fellerFlux_def (c : ℝ) (w : ℝ → ℝ) (y : ℝ) :
    fellerFlux c w y = deriv (fun z ↦ 2 * z * w z) y - c * w y := by rfl

@[simp, grind =]
theorem fellerFlux_apply (c : ℝ) (w : ℝ → ℝ) (y : ℝ) :
    fellerFlux c w y = deriv (fun z ↦ 2 * z * w z) y - c * w y := by rfl

private noncomputable def nbessel (m z : ℝ) : ℝ := (z / 2) ^ (-m) * Real.besselI m z

private lemma fellerFlux_fellerFundSol_eq_nbessel {α c t y ξ : ℝ}
    (ht : 0 < t) (hy : 0 < y) (hξ : 0 < ξ) :
    fellerFlux c (fun u ↦ fellerFundSol α t u ξ) y =
      ((ξ ^ ((|fellerNu α| - fellerNu α) / 2) / 2 ^ (|fellerNu α| + 1)) *
        (t ^ (-(|fellerNu α| + 1)) * y ^ ((fellerNu α + |fellerNu α|) / 2) *
          Real.exp (-(y + ξ) / (2 * t)))) *
        ((2 * ((fellerNu α + |fellerNu α|) / 2) + 2 - c - y / t) *
            nbessel |fellerNu α| (Real.sqrt (y * ξ) / t) +
          (y * ξ / (2 * t ^ 2)) *
            nbessel (|fellerNu α| + 1) (Real.sqrt (y * ξ) / t)) := by
  set ν := fellerNu α; set m := |ν|; set p := (ν + m) / 2
  set C₁ := (ξ ^ ((m - ν) / 2) / 2 ^ (m + 1)) * t ^ (-(m + 1))
  have hb {u : ℝ} (hu : 0 < u) : Real.besselI m (Real.sqrt (u * ξ) / t) =
      (Real.sqrt (u * ξ) / (2 * t)) ^ m * nbessel m (Real.sqrt (u * ξ) / t) := by
    rw [nbessel, div_div, mul_comm t 2, ← mul_assoc, ← Real.rpow_add (by positivity),
      add_neg_cancel, Real.rpow_zero, one_mul]
  have hsq {u : ℝ} (hu : 0 < u) : (Real.sqrt (u * ξ) / (2 * t)) ^ m =
      u ^ (m / 2) * ξ ^ (m / 2) * 2 ^ (-m) * t ^ (-m) := by
    rw [Real.div_rpow (Real.sqrt_nonneg _) (by positivity), Real.mul_rpow zero_le_two ht.le,
      Real.sqrt_eq_rpow, Real.mul_rpow hu.le hξ.le, Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hu.le, ← Real.rpow_mul hξ.le, show (1 / 2 : ℝ) * m = m / 2 by ring,
      div_eq_mul_inv, mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_neg ht.le]; ring
  have hfund {u : ℝ} (hu : 0 < u) : fellerFundSol α t u ξ =
      C₁ * (u ^ p * Real.exp (-(u + ξ) / (2 * t)) * nbessel m (Real.sqrt (u * ξ) / t)) := by
    rw [fellerFundSol_def, hb hu, hsq hu, Real.div_rpow hu.le hξ.le,
      show u ^ (ν / 2) / ξ ^ (ν / 2) = u ^ (ν / 2) * ξ ^ (-ν / 2) by
        rw [div_eq_mul_inv, ← Real.rpow_neg hξ.le]; ring]
    have hy_p : u ^ (ν / 2) * u ^ (m / 2) = u ^ p := by rw [← Real.rpow_add hu]; congr 1; ring
    have hξ_p : ξ ^ (-ν / 2) * ξ ^ (m / 2) = ξ ^ ((m - ν) / 2) := by
      rw [← Real.rpow_add hξ]; congr 1; ring
    have ht_p : (1 / (2 * t)) * (2 ^ (-m) * t ^ (-m)) = (1 / 2 ^ (m + 1)) * t ^ (-(m + 1)) := by
      rw [show 1 / (2 * t) = (2 : ℝ) ^ (-1 : ℝ) * t ^ (-1 : ℝ) by
          rw [Real.rpow_neg zero_le_two, Real.rpow_neg ht.le, Real.rpow_one, Real.rpow_one]; ring,
        show (2 : ℝ) ^ (-1 : ℝ) * t ^ (-1 : ℝ) * (2 ^ (-m) * t ^ (-m)) =
          (2 ^ (-1 : ℝ) * 2 ^ (-m)) * (t ^ (-1 : ℝ) * t ^ (-m)) by ring,
        ← Real.rpow_add zero_lt_two, ← Real.rpow_add ht,
        show (-1 : ℝ) + -m = -(m + 1) by ring, Real.rpow_neg zero_le_two, div_eq_mul_inv]; ring
    dsimp only [C₁]
    calc (1 / (2 * t)) * (u ^ (ν / 2) * ξ ^ (-ν / 2)) * Real.exp (-(u + ξ) / (2 * t)) *
          (u ^ (m / 2) * ξ ^ (m / 2) * 2 ^ (-m) * t ^ (-m) * nbessel m (Real.sqrt (u * ξ) / t))
        = ((1 / (2 * t)) * (2 ^ (-m) * t ^ (-m))) *
            ((u ^ (ν / 2) * u ^ (m / 2)) * (ξ ^ (-ν / 2) * ξ ^ (m / 2))) *
            Real.exp (-(u + ξ) / (2 * t)) * nbessel m (Real.sqrt (u * ξ) / t) := by ring
      _ = _ := by rw [ht_p, hy_p, hξ_p]; ring
  have hsq_ne : Real.sqrt (y * ξ) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hy hξ)).ne'
  have hz_ne : Real.sqrt (y * ξ) / t ≠ 0 := div_ne_zero hsq_ne ht.ne'
  have hd_z : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u * ξ) / t)
      (Real.sqrt (y * ξ) / (2 * t * y)) y := by
    have hmul : HasDerivAt (fun u : ℝ ↦ u * ξ) ξ y := by
      simpa using (hasDerivAt_id' y).mul_const ξ
    have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (u * ξ)) (ξ / (2 * Real.sqrt (y * ξ))) y :=
      ((Real.hasDerivAt_sqrt (mul_pos hy hξ).ne').comp y hmul).congr_deriv (by ring)
    refine (hsqrt.div_const t).congr_deriv ?_
    have hsq_eq : Real.sqrt (y * ξ) ^ 2 = y * ξ := Real.sq_sqrt (mul_pos hy hξ).le
    calc ξ / (2 * Real.sqrt (y * ξ)) / t
        = (y * ξ) / (2 * t * y * Real.sqrt (y * ξ)) := by field_simp [hy.ne', ht.ne', hsq_ne]
      _ = Real.sqrt (y * ξ) ^ 2 / (2 * t * y * Real.sqrt (y * ξ)) := by rw [hsq_eq]
      _ = Real.sqrt (y * ξ) / (2 * t * y) := by rw [sq]; field_simp [hy.ne', ht.ne', hsq_ne]
  have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u + ξ) / (2 * t)))
      (Real.exp (-(y + ξ) / (2 * t)) * (-1 / (2 * t))) y :=
    (Real.hasDerivAt_exp _).comp y
      ((((hasDerivAt_id' y).add_const ξ).neg.div_const (2 * t)).congr_deriv (by ring))
  have hd_nb : HasDerivAt (fun u ↦ nbessel m (Real.sqrt (u * ξ) / t))
      (((Real.sqrt (y * ξ) / t / 2) ^ (-m) * Real.besselI (m + 1) (Real.sqrt (y * ξ) / t)) *
        (Real.sqrt (y * ξ) / (2 * t * y))) y :=
    HasDerivAt.comp (h₂ := nbessel m) y (Real.hasDerivAt_rpow_neg_mul_besselI m hz_ne) hd_z
  have hd_all := ((((Real.hasDerivAt_rpow_const (Or.inl hy.ne')).mul hd_exp).mul hd_nb).const_mul
    C₁).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hy] with u hu using hfund hu)
  have hd_flux : HasDerivAt (fun z ↦ 2 * z * fellerFundSol α t z ξ)
      (2 * fellerFundSol α t y ξ + 2 * y * deriv (fun u ↦ fellerFundSol α t u ξ) y) y := by
    have h1 := ((hasDerivAt_id' y).const_mul 2).mul hd_all
    rw [← hd_all.deriv] at h1
    exact h1.congr_deriv (by ring)
  rw [fellerFlux_apply, hd_flux.deriv, hfund hy, hd_all.deriv, nbessel, nbessel,
    Real.rpow_sub_one hy.ne',
    show (Real.sqrt (y * ξ) / t / 2) ^ (-(m + 1)) =
      (Real.sqrt (y * ξ) / t / 2) ^ (-m) * (Real.sqrt (y * ξ) / t / 2)⁻¹ by
      rw [show -(m + 1) = -m + -1 by ring, Real.rpow_add (by positivity), Real.rpow_neg_one]]
  dsimp only [C₁, Pi.mul_apply, Pi.add_apply]
  have hy_p_ne : y ^ p ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
  have hξ_ne : ξ ^ ((m - ν) / 2) ≠ 0 := (Real.rpow_pos_of_pos hξ _).ne'
  have h2m_ne : (2 : ℝ) ^ (m + 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have htm_ne : t ^ (-(m + 1)) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  have hsq_self : Real.sqrt (y * ξ) ^ 2 = y * ξ := Real.sq_sqrt (mul_pos hy hξ).le
  field_simp [hy.ne', ht.ne', hsq_ne]
  ring_nf
  rw [hsq_self]
  field_simp [hy.ne', ht.ne', hsq_ne, hy_p_ne, hξ_ne, h2m_ne, htm_ne]
  ring

private lemma tendsto_nbessel_nhdsGT_zero {m t ξ : ℝ} (ht : 0 < t) (hξ : 0 < ξ) :
    Tendsto (fun y : ℝ ↦ nbessel m (Real.sqrt (y * ξ) / t))
      (𝓝[>] 0) (𝓝 (Real.Gamma (m + 1))⁻¹) := by
  refine (Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero m).comp
    (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
  · exact tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (by fun_prop : Continuous fun y : ℝ ↦ Real.sqrt (y * ξ) / t).tendsto 0)
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact div_pos (Real.sqrt_pos.mpr (mul_pos hy hξ)) ht

/-- For $\alpha > 1$, the boundary flux at $y = 0^+$ vanishes for every drift $c \in \mathbb{R}$,
in particular for $c_{\mathrm{fwd}}$ and $c_{\mathrm{back}}$ (`main.tex` line 236). -/
theorem tendsto_fellerFlux_nhdsGT_zero_of_one_lt {α c t ξ : ℝ}
    (hα : 1 < α) (ht : 0 < t) (hξ : 0 < ξ) :
    Tendsto (fun y ↦ fellerFlux c (fun u ↦ fellerFundSol α t u ξ) y) (𝓝[>] 0) (𝓝 0) := by
  have hν : 0 < fellerNu α := fellerNu_pos hα
  have hy_pow : Tendsto (fun y : ℝ ↦ y ^ fellerNu α) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ ↦ y ^ fellerNu α) :=
      continuous_id.rpow_const fun _ ↦ Or.inr hν.le
    have h0 : (0 : ℝ) ^ fellerNu α = 0 := Real.zero_rpow hν.ne'
    have hlim : Tendsto (fun y : ℝ ↦ y ^ fellerNu α) (𝓝[>] (0 : ℝ))
        (𝓝 ((0 : ℝ) ^ fellerNu α)) := (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [h0] at hlim
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-(y + ξ) / (2 * t))) (𝓝[>] 0)
      (𝓝 (Real.exp (-ξ / (2 * t)))) := tendsto_nhdsWithin_of_tendsto_nhds
    (by simpa using (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-(y + ξ) / (2 * t))).tendsto 0)
  have hlin1 : Tendsto (fun y : ℝ ↦ 2 * fellerNu α + 2 - c - y / t) (𝓝[>] 0)
      (𝓝 (2 * fellerNu α + 2 - c)) := tendsto_nhdsWithin_of_tendsto_nhds
    (by simpa using (by fun_prop : Continuous fun y : ℝ ↦ 2 * fellerNu α + 2 - c - y / t).tendsto 0)
  have hlin2 : Tendsto (fun y : ℝ ↦ y * ξ / (2 * t ^ 2)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (by fun_prop : Continuous fun y : ℝ ↦ y * ξ / (2 * t ^ 2)).tendsto 0)
  have hlim := ((tendsto_const_nhds (x :=
      (ξ ^ ((fellerNu α - fellerNu α) / 2) / 2 ^ (fellerNu α + 1)) *
        t ^ (-(fellerNu α + 1)))).mul (hy_pow.mul hexp)).mul
    ((hlin1.mul (tendsto_nbessel_nhdsGT_zero (m := fellerNu α) ht hξ)).add
      (hlin2.mul (tendsto_nbessel_nhdsGT_zero (m := fellerNu α + 1) ht hξ)))
  have hzero : (ξ ^ ((fellerNu α - fellerNu α) / 2) / 2 ^ (fellerNu α + 1)) *
      t ^ (-(fellerNu α + 1)) * (0 * Real.exp (-ξ / (2 * t))) *
      ((2 * fellerNu α + 2 - c) * (Real.Gamma (fellerNu α + 1))⁻¹ +
        0 * (Real.Gamma (fellerNu α + 1 + 1))⁻¹) = 0 := by ring
  rw [hzero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [fellerFlux_fellerFundSol_eq_nbessel ht hy hξ, abs_of_pos hν,
    show (fellerNu α + fellerNu α) / 2 = fellerNu α by ring]
  ring

/-- **Source Erratum 2b**: For $\alpha < 1$ ($\nu < 0$), the forward boundary flux at $y = 0^+$
converges to $-2\nu\,\mathcal{E}_\alpha(t, 0^+; \xi) > 0$ rather than $0$, accounting for mass
absorption at the accessible boundary $y = 0$. -/
theorem tendsto_fellerFlux_forward_nhdsGT_zero_of_lt_one {α t ξ : ℝ}
    (hα : α < 1) (ht : 0 < t) (hξ : 0 < ξ) :
    Tendsto (fun y ↦ fellerFlux (fellerForwardC α) (fun u ↦ fellerFundSol α t u ξ) y)
      (𝓝[>] 0) (𝓝 (-2 * fellerNu α * ((1 / (2 * t)) * (ξ / (2 * t)) ^ (-fellerNu α) *
        Real.exp (-ξ / (2 * t)) / Real.Gamma (1 - fellerNu α)))) := by
  have hexp : Tendsto (fun y : ℝ ↦ Real.exp (-(y + ξ) / (2 * t))) (𝓝[>] 0)
      (𝓝 (Real.exp (-ξ / (2 * t)))) := tendsto_nhdsWithin_of_tendsto_nhds
    (by simpa using (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (-(y + ξ) / (2 * t))).tendsto 0)
  have hlin1 : Tendsto (fun y : ℝ ↦ 2 * (0 : ℝ) + 2 - fellerForwardC α - y / t) (𝓝[>] 0)
      (𝓝 (-2 * fellerNu α)) := by
    have hval : 2 * (0 : ℝ) + 2 - fellerForwardC α - 0 / t = -2 * fellerNu α := by
      rw [fellerForwardC_eq_two_mul hα.ne]; ring
    have hcont : Continuous (fun y : ℝ ↦ 2 * (0 : ℝ) + 2 - fellerForwardC α - y / t) := by fun_prop
    have hlim : Tendsto (fun y : ℝ ↦ 2 * (0 : ℝ) + 2 - fellerForwardC α - y / t) (𝓝[>] 0)
        (𝓝 (2 * (0 : ℝ) + 2 - fellerForwardC α - 0 / t)) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [hval] at hlim
  have hlin2 : Tendsto (fun y : ℝ ↦ y * ξ / (2 * t ^ 2)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (by simpa using (by fun_prop : Continuous fun y : ℝ ↦ y * ξ / (2 * t ^ 2)).tendsto 0)
  have hlim := ((tendsto_const_nhds (x :=
      (ξ ^ ((-fellerNu α - fellerNu α) / 2) / 2 ^ (-fellerNu α + 1)) *
        t ^ (-(-fellerNu α + 1)))).mul hexp).mul
    ((hlin1.mul (tendsto_nbessel_nhdsGT_zero (m := -fellerNu α) ht hξ)).add
      (hlin2.mul (tendsto_nbessel_nhdsGT_zero (m := -fellerNu α + 1) ht hξ)))
  have htν : t ^ (-fellerNu α) * t ^ fellerNu α = 1 := by
    rw [← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  have hval : (ξ ^ ((-fellerNu α - fellerNu α) / 2) / 2 ^ (-fellerNu α + 1)) *
      t ^ (-(-fellerNu α + 1)) * Real.exp (-ξ / (2 * t)) *
      (-2 * fellerNu α * (Real.Gamma (-fellerNu α + 1))⁻¹ +
        0 * (Real.Gamma (-fellerNu α + 1 + 1))⁻¹) =
      -2 * fellerNu α * ((1 / (2 * t)) * (ξ / (2 * t)) ^ (-fellerNu α) *
        Real.exp (-ξ / (2 * t)) / Real.Gamma (1 - fellerNu α)) := by
    rw [show (-fellerNu α - fellerNu α) / 2 = -fellerNu α by ring,
      show -(-fellerNu α + 1) = -1 + fellerNu α by ring,
      Real.div_rpow hξ.le (by positivity), Real.mul_rpow zero_le_two ht.le,
      Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_add ht, Real.rpow_neg_one,
      show -fellerNu α + 1 = 1 - fellerNu α by ring, div_eq_mul_inv]
    field_simp [ht.ne']
    linear_combination (-2 * fellerNu α * (Real.Gamma (1 - fellerNu α))⁻¹) * htν
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [fellerFlux_fellerFundSol_eq_nbessel ht hy hξ, abs_of_neg (fellerNu_neg hα),
    show (fellerNu α + -fellerNu α) / 2 = (0 : ℝ) by ring, Real.rpow_zero]; ring

/-- For every $\alpha, c \in \mathbb{R}$ and $t, \xi > 0$, the boundary flux decays to $0$ as
$y \to +\infty$ (`main.tex` line 236). -/
theorem tendsto_fellerFlux_atTop {α c t ξ : ℝ} (ht : 0 < t) (hξ : 0 < ξ) :
    Tendsto (fun y ↦ fellerFlux c (fun u ↦ fellerFundSol α t u ξ) y) atTop (𝓝 0) := by
  set ν := fellerNu α; set m := |ν|; set p := (ν + m) / 2
  have hm : 0 ≤ m := abs_nonneg ν
  have hg0 : 0 < Real.Gamma (m + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hg1 : 0 < Real.Gamma (m + 1 + 1) := Real.Gamma_pos_of_pos (by linarith)
  set A := (ξ ^ ((m - ν) / 2) / 2 ^ (m + 1)) * t ^ (-(m + 1)) *
    ((|2 * p + 2 - c| + 1 / t + ξ / (2 * t ^ 2)) / Real.Gamma (m + 1) +
      (ξ / (2 * t ^ 2)) / Real.Gamma (m + 1 + 1))
  obtain ⟨n, hn⟩ := exists_nat_ge (p + 1)
  have hdom : Tendsto (fun y : ℝ ↦ A * (4 * t) ^ (p + 1) *
      ((y / (4 * t)) ^ n * Real.exp (-(y / (4 * t))))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      (tendsto_id.atTop_div_const (by positivity))).const_mul (A * (4 * t) ^ (p + 1))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop (16 * ξ), eventually_ge_atTop (4 * t),
    eventually_ge_atTop (1 : ℝ)] with y hy16 hy4 hy1
  have hy_pos : 0 < y := by linarith
  have hz_pos : 0 < Real.sqrt (y * ξ) / t := div_pos (Real.sqrt_pos.mpr (mul_pos hy_pos hξ)) ht
  have hnb_le {k : ℝ} (hk : 0 ≤ k) :
      |nbessel k (Real.sqrt (y * ξ) / t)| ≤
        Real.exp (Real.sqrt (y * ξ) / t) / Real.Gamma (k + 1) := by
    have hgk : 0 < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hnb_pos : 0 ≤ nbessel k (Real.sqrt (y * ξ) / t) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.besselI_pos (by linarith) hz_pos).le
    rw [abs_of_nonneg hnb_pos, nbessel,
      show Real.exp (Real.sqrt (y * ξ) / t) / Real.Gamma (k + 1) =
        (Real.sqrt (y * ξ) / t / 2) ^ (-k) *
          ((Real.sqrt (y * ξ) / t / 2) ^ k * Real.exp (Real.sqrt (y * ξ) / t) /
            Real.Gamma (k + 1)) by
        rw [← mul_div_assoc, ← mul_assoc, ← Real.rpow_add (by positivity),
          neg_add_cancel, Real.rpow_zero, one_mul]]
    exact mul_le_mul_of_nonneg_left (besselI_le_rpow_mul_exp hk hz_pos.le) (by positivity)
  have hexp_le : Real.exp (-(y + ξ) / (2 * t)) * Real.exp (Real.sqrt (y * ξ) / t) ≤
      Real.exp (-y / (4 * t)) := by
    have hsqrt_le : Real.sqrt (y * ξ) ≤ y / 4 := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
    rw [← Real.exp_add, Real.exp_le_exp]
    calc -(y + ξ) / (2 * t) + Real.sqrt (y * ξ) / t
        ≤ -(y + ξ) / (2 * t) + (y / 4) / t :=
          add_le_add_right (div_le_div_of_nonneg_right hsqrt_le ht.le) _
      _ = -y / (4 * t) - ξ / (2 * t) := by ring
      _ ≤ -y / (4 * t) := sub_le_self _ (by positivity)
  have hcoef1 : |2 * p + 2 - c - y / t| ≤ (|2 * p + 2 - c| + 1 / t) * y := by
    calc |2 * p + 2 - c - y / t| ≤ |2 * p + 2 - c| + |y / t| := abs_sub _ _
      _ = |2 * p + 2 - c| * 1 + (1 / t) * y := by rw [abs_of_pos (div_pos hy_pos ht)]; ring
      _ ≤ |2 * p + 2 - c| * y + (1 / t) * y := by gcongr
      _ = (|2 * p + 2 - c| + 1 / t) * y := by ring
  rw [Real.norm_eq_abs, fellerFlux_fellerFundSol_eq_nbessel ht hy_pos hξ, abs_mul, abs_mul, abs_mul,
    abs_mul, abs_of_pos (div_pos (Real.rpow_pos_of_pos hξ _) (Real.rpow_pos_of_pos zero_lt_two _)),
    abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos (Real.rpow_pos_of_pos hy_pos _),
    abs_of_pos (Real.exp_pos _)]
  have hbr : |(2 * p + 2 - c - y / t) * nbessel m (Real.sqrt (y * ξ) / t) +
      (y * ξ / (2 * t ^ 2)) * nbessel (m + 1) (Real.sqrt (y * ξ) / t)| ≤
      y * (((|2 * p + 2 - c| + 1 / t) / Real.Gamma (m + 1) +
        (ξ / (2 * t ^ 2)) / Real.Gamma (m + 1 + 1)) * Real.exp (Real.sqrt (y * ξ) / t)) := by
    calc _ ≤ |(2 * p + 2 - c - y / t) * nbessel m (Real.sqrt (y * ξ) / t)| +
          |(y * ξ / (2 * t ^ 2)) * nbessel (m + 1) (Real.sqrt (y * ξ) / t)| := abs_add_le _ _
      _ = |2 * p + 2 - c - y / t| * |nbessel m (Real.sqrt (y * ξ) / t)| +
          (y * ξ / (2 * t ^ 2)) * |nbessel (m + 1) (Real.sqrt (y * ξ) / t)| := by
          rw [abs_mul, abs_mul, abs_of_pos (div_pos (mul_pos hy_pos hξ) (by positivity))]
      _ ≤ ((|2 * p + 2 - c| + 1 / t) * y) *
            (Real.exp (Real.sqrt (y * ξ) / t) / Real.Gamma (m + 1)) +
          (y * ξ / (2 * t ^ 2)) *
            (Real.exp (Real.sqrt (y * ξ) / t) / Real.Gamma (m + 1 + 1)) := by
          gcongr
          · exact hnb_le hm
          · exact hnb_le (by linarith)
      _ = _ := by ring
  have hpow : (y / (4 * t)) ^ (p + 1) ≤ (y / (4 * t)) ^ n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div (by positivity)).mpr hy4) hn
  calc (ξ ^ ((m - ν) / 2) / 2 ^ (m + 1)) *
        (t ^ (-(m + 1)) * y ^ p * Real.exp (-(y + ξ) / (2 * t))) *
        |(2 * p + 2 - c - y / t) * nbessel m (Real.sqrt (y * ξ) / t) +
          (y * ξ / (2 * t ^ 2)) * nbessel (m + 1) (Real.sqrt (y * ξ) / t)|
      ≤ (ξ ^ ((m - ν) / 2) / 2 ^ (m + 1)) *
          (t ^ (-(m + 1)) * y ^ p * Real.exp (-(y + ξ) / (2 * t))) *
          (y * (((|2 * p + 2 - c| + 1 / t) / Real.Gamma (m + 1) +
            (ξ / (2 * t ^ 2)) / Real.Gamma (m + 1 + 1)) * Real.exp (Real.sqrt (y * ξ) / t))) := by
        gcongr
    _ ≤ A * y ^ (p + 1) * (Real.exp (-(y + ξ) / (2 * t)) * Real.exp (Real.sqrt (y * ξ) / t)) := by
        have hA_le : ((|2 * p + 2 - c| + 1 / t) / Real.Gamma (m + 1) +
            (ξ / (2 * t ^ 2)) / Real.Gamma (m + 1 + 1)) ≤
          ((|2 * p + 2 - c| + 1 / t + ξ / (2 * t ^ 2)) / Real.Gamma (m + 1) +
            (ξ / (2 * t ^ 2)) / Real.Gamma (m + 1 + 1)) := by
          have hadd : |2 * p + 2 - c| + 1 / t ≤ |2 * p + 2 - c| + 1 / t + ξ / (2 * t ^ 2) :=
            le_add_of_nonneg_right (by positivity)
          exact add_le_add_left (div_le_div_of_nonneg_right hadd hg0.le) _
        calc _ = (ξ ^ ((m - ν) / 2) / 2 ^ (m + 1)) * t ^ (-(m + 1)) *
              (((|2 * p + 2 - c| + 1 / t) / Real.Gamma (m + 1) +
                (ξ / (2 * t ^ 2)) / Real.Gamma (m + 1 + 1))) *
              (y ^ p * y) * (Real.exp (-(y + ξ) / (2 * t)) * Real.exp (Real.sqrt (y * ξ) / t)) := by
              ring
          _ ≤ A * y ^ (p + 1) *
              (Real.exp (-(y + ξ) / (2 * t)) * Real.exp (Real.sqrt (y * ξ) / t)) := by
              rw [Real.rpow_add_one hy_pos.ne']; dsimp only [A]; gcongr
    _ ≤ A * y ^ (p + 1) * Real.exp (-y / (4 * t)) := by gcongr
    _ ≤ A * (4 * t) ^ (p + 1) * ((y / (4 * t)) ^ n * Real.exp (-(y / (4 * t)))) := by
        have hA0 : 0 ≤ A := by positivity
        rw [show y ^ (p + 1) = (4 * t) ^ (p + 1) * (y / (4 * t)) ^ (p + 1) by
            rw [← Real.mul_rpow (by positivity) (by positivity), mul_div_cancel₀ _ (by positivity)],
          show -y / (4 * t) = -(y / (4 * t)) by ring,
          show A * ((4 * t) ^ (p + 1) * (y / (4 * t)) ^ (p + 1)) * Real.exp (-(y / (4 * t))) =
            A * (4 * t) ^ (p + 1) *
              ((y / (4 * t)) ^ (p + 1) * Real.exp (-(y / (4 * t)))) by ring]
        gcongr

end Papers.arxiv_2501_18721
