module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Josefa Caballero, Łukasz Płociniczak, and Kishin Sadarangani, "Generalized capillary-rise models:
existence and fast solvers in integral Hölder spaces", arXiv:2510.05801 (v1),
https://arxiv.org/abs/2510.05801. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2510_05801/README.md. -/

public import Papers.arxiv_2510_05801.Defs
public import Papers.arxiv_2510_05801.SpectralQuadrature

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gauss–Legendre Spectral Collocation Convergence, Counterexamples, and Exact Test Solutions

Repaired `L²`, `L∞`, and pointwise convergence bounds for `(N + 1)`-point Gauss–Legendre spectral
collocation on `ℙ_N` (`IsSpectralCollocationSol`) and on `V_N = {v ∈ ℙ_N : v(0) = 0}`
(`IsSpectralCollocationZeroSol`), bridges to `volterraOp` and `IsVolterraSolution`, counterexamples
to derivative-only bounds, and exact smooth/Hölder test solutions under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_05801.glMinWeight`, `Papers.arxiv_2510_05801.glMinWeight_pos`,
  `Papers.arxiv_2510_05801.glMinWeight_le`,
  `Papers.arxiv_2510_05801.spectralVolterraOp_clamped_eq_volterraOp`,
  `Papers.arxiv_2510_05801.spectralCollocation_smooth_error_bounds_of_isVolterraSolution`.
* `Papers.arxiv_2510_05801.spectralCollocation_error_bounds_of_residual`,
  `Papers.arxiv_2510_05801.spectralCollocation_zero_error_bounds_of_residual`,
  `Papers.arxiv_2510_05801.spectralCollocation_smooth_error_bounds`,
  `Papers.arxiv_2510_05801.spectralCollocation_zero_smooth_error_bounds`.
* `Papers.arxiv_2510_05801.counterexampleG`,
  `Papers.arxiv_2510_05801.counterexample_spectralCollocation_literal_thm3`,
  `Papers.arxiv_2510_05801.counterexample_spectralCollocation_zero_literal_thm3`,
  `Papers.arxiv_2510_05801.smooth_example_eq_sol`, `Papers.arxiv_2510_05801.holderSol`,
  `Papers.arxiv_2510_05801.holderForcing`, `Papers.arxiv_2510_05801.holder_example_eq_sol`,
  `Papers.arxiv_2510_05801.counterexample_holder_forcing_literal`.

## Source correspondence & errata

* `main.tex` (`arXiv:2510.05801v1`): `\eqref{eqn:MainEq}`,
  `\eqref{eqn:OpeartorT}`, `\eqref{eqn:SpectralCollocationSchemeWeak}`,
  `\label{thm:SpectralCollocationScheme}` (derivative-only bound refuted at `N = 1` on `ℙ_N` and
  uniquely on `V_N`; repaired on both spaces), `\eqref{eqn:NumericalSmooth}`, and
  `\eqref{eqn:NumericalHolder}` (forcing `g(t)` repaired with `√t` and `√(1 - t)`).
-/

public section

namespace Papers.arxiv_2510_05801

open scoped Polynomial

/-! ### Carrier bridge to `volterraOp` and minimum Gauss–Legendre weight -/

/-- Minimum weight `min_j w_j` of `(N + 1)`-point Gauss–Legendre quadrature on `[0, 1]`. -/
noncomputable def glMinWeight (N : ℕ) : ℝ := Finset.univ.inf' Finset.univ_nonempty (glWeight N)
theorem glMinWeight_def (N : ℕ) :
    glMinWeight N = Finset.univ.inf' Finset.univ_nonempty (glWeight N) := by rfl

/-- The minimum Gauss–Legendre weight `glMinWeight N` is strictly positive. -/
theorem glMinWeight_pos (N : ℕ) : 0 < glMinWeight N := by
  rw [glMinWeight_def, Finset.lt_inf'_iff]; exact fun j _ ↦ glWeight_pos N j

/-- Every Gauss–Legendre weight on `[0, 1]` is bounded below by `glMinWeight N`. -/
theorem glMinWeight_le (N : ℕ) (j : Fin (N + 1)) : glMinWeight N ≤ glWeight N j := by
  rw [glMinWeight_def]; exact Finset.inf'_le (glWeight N) (Finset.mem_univ j)

/-- Evaluating `spectralVolterraOp` on clamped `unitInterval` data at `t.1` coincides with
`volterraOp G f x t`. -/
theorem spectralVolterraOp_clamped_eq_volterraOp (G : C(unitInterval × unitInterval, ℝ))
    (f : C(unitInterval × ℝ, ℝ)) (x : C(unitInterval, ℝ)) (t : unitInterval) :
    spectralVolterraOp (fun u s ↦ G (unitClampIcc u, unitClampIcc s))
      (fun s v ↦ f (unitClampIcc s, v)) (fun s ↦ x (unitClampIcc s)) t.1 =
      volterraOp G f x t := by
  rw [spectralVolterraOp_apply, volterraOp_apply, unitClampIcc_coe]

/-! ### Repaired spectral collocation convergence bounds on `ℙ_N` and on `V_N` -/

private noncomputable def interpResFun (N : ℕ) (G f : ℝ → ℝ → ℝ) (xN : ℝ[X]) (t : ℝ) : ℝ :=
  |spectralVolterraOp G f (fun s ↦ xN.eval s) t -
    spectralInterp N (spectralVolterraOp G f (fun s ↦ xN.eval s)) t|

private noncomputable def quadResFun (N : ℕ) (G f : ℝ → ℝ → ℝ) (xN : ℝ[X]) (t : ℝ) : ℝ :=
  |spectralInterp N (fun u ↦ spectralVolterraOp G f (fun s ↦ xN.eval s) u -
    discreteVolterraOp N G f (fun s ↦ xN.eval s) u) t|

private theorem continuous_eval (p : ℝ[X]) : Continuous (fun s : ℝ ↦ p.eval s) :=
  continuous_iff_continuousAt.mpr fun s ↦ (p.hasDerivAt s).continuousAt

private theorem gronwall_factor_nonneg {G f : ℝ → ℝ → ℝ} {M_G L : ℝ}
    (hG : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, |G t s| ≤ M_G)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u v : ℝ, |f s u - f s v| ≤ L * |u - v|) :
    0 ≤ M_G ∧ 0 ≤ L ∧ 0 ≤ 1 + M_G * L * Real.exp (M_G * L) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have hMG : 0 ≤ M_G := (abs_nonneg _).trans (hG 0 h0 0 h0)
  have hL : 0 ≤ L := by
    have h := hf 0 h0 1 0; simp only [sub_zero, abs_one, mul_one] at h; exact (abs_nonneg _).trans h
  exact ⟨hMG, hL, by positivity⟩

private theorem continuousOn_spectralVolterraOp {G f : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hfy_cont : ContinuousOn (fun s ↦ f s (y s)) (Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (spectralVolterraOp G f y) (Set.Icc (0 : ℝ) 1) := by
  let G_map : C(unitInterval × unitInterval, ℝ) := ⟨fun p ↦ G p.1.1 p.2.1, hG_cont.comp_continuous
    (continuous_subtype_val.prodMap continuous_subtype_val) fun p ↦ Set.mk_mem_prod p.1.2 p.2.2⟩
  let f_map : C(unitInterval × ℝ, ℝ) := ⟨fun p ↦ f p.1.1 (y p.1.1), hfy_cont.comp_continuous
    (continuous_subtype_val.comp continuous_fst) fun p ↦ p.1.2⟩
  refine ((volterraOp G_map f_map 0).continuous.comp continuous_unitClampIcc).continuousOn.congr
    fun t ht ↦ ?_
  rw [Function.comp_apply, spectralVolterraOp_apply, volterraOp_apply, unitClampIcc_of_mem ht]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht.1] at hs
  change G t s * f s (y s) = G (unitClampIcc t : ℝ) (unitClampIcc s : ℝ) *
    f (unitClampIcc s : ℝ) (y (unitClampIcc s : ℝ))
  rw [unitClampIcc_of_mem ht, unitClampIcc_of_mem ⟨hs.1, hs.2.trans ht.2⟩]

private theorem error_gronwall_of_extra {N : ℕ} {G f : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {xN : ℝ[X]}
    {M_G L : ℝ} {d : ℝ → ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hG_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, |G t s| ≤ M_G)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u v : ℝ, |f s u - f s v| ≤ L * |u - v|)
    (hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1)) (hd_cont : ContinuousOn d (Set.Icc (0 : ℝ) 1))
    (hx_sol : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t = spectralVolterraOp G f x t)
    (hd_le : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |xN.eval t - spectralInterp N (discreteVolterraOp N G f (fun s ↦ xN.eval s)) t| ≤ d t) :
    let ρ : ℝ → ℝ := fun t ↦ interpResFun N G f xN t + quadResFun N G f xN t + d t
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      |x t - xN.eval t| ≤ ρ t + (M_G * L) * Real.exp (M_G * L * t) * ∫ s in (0 : ℝ)..t, ρ s) ∧
    (∀ M : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t ≤ M) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |x t - xN.eval t| ≤ (1 + M_G * L * Real.exp (M_G * L)) * M) ∧
    (Real.sqrt (∫ t in (0 : ℝ)..1, (x t - xN.eval t) ^ 2) ≤ (1 + M_G * L * Real.exp (M_G * L)) *
      (Real.sqrt (∫ t in (0 : ℝ)..1, (interpResFun N G f xN t) ^ 2) +
        Real.sqrt (∫ t in (0 : ℝ)..1, (quadResFun N G f xN t) ^ 2) +
        Real.sqrt (∫ t in (0 : ℝ)..1, (d t) ^ 2))) := by
  intro ρ; obtain ⟨hMG0, hL0, hc_pos⟩ := gronwall_factor_nonneg hG_bound hf_lip
  let yN : ℝ → ℝ := fun s ↦ xN.eval s
  have hc0 : 0 ≤ M_G * L := mul_nonneg hMG0 hL0
  have hfx : ContinuousOn (fun s ↦ f s (x s)) (Set.Icc (0 : ℝ) 1) :=
    hf_cont.comp (continuousOn_id.prodMk hx_cont) fun s hs ↦ ⟨hs, Set.mem_univ _⟩
  have hfxN : ContinuousOn (fun s ↦ f s (yN s)) (Set.Icc (0 : ℝ) 1) :=
    hf_cont.comp (continuousOn_id.prodMk (continuous_eval xN).continuousOn)
      fun s hs ↦ ⟨hs, Set.mem_univ _⟩
  have he : ContinuousOn (fun t ↦ |x t - yN t|) (Set.Icc (0 : ℝ) 1) :=
    (hx_cont.sub (continuous_eval xN).continuousOn).abs
  have hi_c : ContinuousOn (interpResFun N G f xN) (Set.Icc (0 : ℝ) 1) :=
    ((continuousOn_spectralVolterraOp hG_cont hfxN).sub
      (continuous_spectralInterp N _).continuousOn).abs
  have hq_c : ContinuousOn (quadResFun N G f xN) (Set.Icc (0 : ℝ) 1) :=
    (continuous_spectralInterp N _).continuousOn.abs
  have hρ_cont : ContinuousOn ρ (Set.Icc (0 : ℝ) 1) := (hi_c.add hq_c).add hd_cont
  have hρ_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ρ t := fun t ht ↦
    add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (hd_le t ht))
  have hineq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |x t - yN t| ≤ (M_G * L) * (∫ s in (0 : ℝ)..t, |x s - yN s|) + ρ t := fun t ht ↦ by
    have hGt : ContinuousOn (fun s ↦ G t s) (Set.Icc (0 : ℝ) 1) :=
      hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht, hs⟩
    have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right ht.2
    have hop_le : |spectralVolterraOp G f x t - spectralVolterraOp G f yN t| ≤
        (M_G * L) * ∫ s in (0 : ℝ)..t, |x s - yN s| := by
      have hint_x : IntervalIntegrable (fun s ↦ G t s * f s (x s)) MeasureTheory.volume 0 t :=
        ((hGt.mul hfx).mono hsub).intervalIntegrable_of_Icc ht.1
      have hint_y : IntervalIntegrable (fun s ↦ G t s * f s (yN s)) MeasureTheory.volume 0 t :=
        ((hGt.mul hfxN).mono hsub).intervalIntegrable_of_Icc ht.1
      rw [spectralVolterraOp_apply, spectralVolterraOp_apply,
        ← intervalIntegral.integral_sub hint_x hint_y]
      refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on ht.1
        ((((hGt.mul hfx).sub (hGt.mul hfxN)).abs.mono hsub).intervalIntegrable_of_Icc ht.1)
        (((continuousOn_const.mul he).mono hsub).intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_
      rw [← mul_sub, abs_mul]
      exact (mul_le_mul (hG_bound t ht s (hsub hs)) (hf_lip s (hsub hs) (x s) (yN s))
        (abs_nonneg _) hMG0).trans_eq (by ring)
    let zN := discreteVolterraOp N G f yN
    set A := spectralVolterraOp G f x t - spectralVolterraOp G f yN t
    set B := spectralVolterraOp G f yN t - spectralInterp N (spectralVolterraOp G f yN) t
    set C := spectralInterp N (fun u ↦ spectralVolterraOp G f yN u - zN u) t
    set D := yN t - spectralInterp N zN t
    rw [show x t - yN t = A + B + C - D by
      dsimp only [A, B, C, D]; rw [hx_sol t ht, spectralInterp_sub]; ring]
    dsimp only [ρ, interpResFun, quadResFun, yN, zN] at *
    linarith [abs_sub (A + B + C) D, abs_add_le (A + B) C, abs_add_le A B, hd_le t ht]
  refine ⟨integral_gronwall_Icc hc0 he hρ_cont hρ_nn hineq,
    fun M hM ↦ integral_gronwall_sup hc0 he hρ_cont hρ_nn hM hineq, ?_⟩
  rw [intervalIntegral.integral_congr fun t _ ↦ (sq_abs (x t - yN t)).symm]
  have h1 := l2Norm_add_le_of_continuousOn (f := fun t ↦ interpResFun N G f xN t +
    quadResFun N G f xN t) (g := d) (hi_c.add hq_c) hd_cont
  have h2 := l2Norm_add_le_of_continuousOn hi_c hq_c
  exact (integral_gronwall_l2 hc0 he hρ_cont (fun _ _ ↦ abs_nonneg _) hρ_nn hineq).trans
    (mul_le_mul_of_nonneg_left (by dsimp only [ρ]; linarith) hc_pos)

/-- **A posteriori residual Grönwall bounds for Gauss–Legendre spectral collocation**:
for a continuous solution `x` of `x = T x` on `[0, 1]` and `xN` satisfying
`IsSpectralCollocationSol N G f xN`, `|x - xN|` is bounded in pointwise, `L∞`, and `L²` norms by
`(1 + M_G L exp(M_G L))` times `interpRes = |T xN - I^N T xN|` and
`quadRes = |I^N (T xN - T^N xN)|`. -/
theorem spectralCollocation_error_bounds_of_residual {N : ℕ} {G f : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    {xN : ℝ[X]} {M_G L : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hG_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, |G t s| ≤ M_G)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u v : ℝ, |f s u - f s v| ≤ L * |u - v|)
    (hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1))
    (hx_sol : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t = spectralVolterraOp G f x t)
    (hxN_sol : IsSpectralCollocationSol N G f xN) :
    let interpRes : ℝ → ℝ := fun t ↦ |spectralVolterraOp G f (fun s ↦ xN.eval s) t -
      spectralInterp N (spectralVolterraOp G f (fun s ↦ xN.eval s)) t|
    let quadRes : ℝ → ℝ := fun t ↦ |spectralInterp N (fun u ↦
      spectralVolterraOp G f (fun s ↦ xN.eval s) u -
        discreteVolterraOp N G f (fun s ↦ xN.eval s) u) t|
    let ρN : ℝ → ℝ := fun t ↦ interpRes t + quadRes t
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      |x t - xN.eval t| ≤ ρN t + (M_G * L) * Real.exp (M_G * L * t) * ∫ s in (0 : ℝ)..t, ρN s) ∧
    (∀ E_I E_Q : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, interpRes t ≤ E_I) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, quadRes t ≤ E_Q) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |x t - xN.eval t| ≤ (1 + M_G * L * Real.exp (M_G * L)) * (E_I + E_Q)) ∧
    (Real.sqrt (∫ t in (0 : ℝ)..1, (x t - xN.eval t) ^ 2) ≤ (1 + M_G * L * Real.exp (M_G * L)) *
      (Real.sqrt (∫ t in (0 : ℝ)..1, (interpRes t) ^ 2) +
        Real.sqrt (∫ t in (0 : ℝ)..1, (quadRes t) ^ 2))) := by
  intro interpRes quadRes ρN
  obtain ⟨hpt, hsup, hl2⟩ := error_gronwall_of_extra (d := fun _ ↦ 0) hG_cont hG_bound hf_cont
    hf_lip hx_cont continuousOn_const hx_sol fun t _ ↦ by
      rw [eval_eq_spectralInterp_of_isSpectralCollocationSol hxN_sol t, sub_self, abs_zero]
  simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    intervalIntegral.integral_zero, Real.sqrt_zero] at hpt hsup hl2
  exact ⟨hpt, fun E_I E_Q hEI hEQ ↦ hsup (E_I + E_Q) fun t ht ↦ add_le_add (hEI t ht) (hEQ t ht),
    hl2⟩

private theorem zeroSol_projRes_bounds {N : ℕ} {G f : ℝ → ℝ → ℝ} {xN : ℝ[X]}
    (hxN_sol : IsSpectralCollocationZeroSol N G f xN) :
    let z : ℝ → ℝ := discreteVolterraOp N G f (fun s ↦ xN.eval s)
    (Real.sqrt (∫ t in (0 : ℝ)..1, (xN.eval t - spectralInterp N z t) ^ 2) ≤
      |spectralInterp N z 0|) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, |xN.eval t - spectralInterp N z t| ≤
      (glLebesgueConst N / Real.sqrt (glMinWeight N)) * |spectralInterp N z 0|) := by
  intro z
  obtain ⟨hxN_deg, hxN_zero, hxN_weak⟩ := (isSpectralCollocationZeroSol_iff N G f xN).mp hxN_sol
  obtain ⟨pN, hpN_deg, hpN_eval⟩ := exists_poly_spectralInterp N z
  let w : ℝ[X] := pN - Polynomial.C (pN.eval 0); let v : ℝ[X] := xN - w; let q : ℝ[X] := xN - pN
  have hw_deg : w.natDegree ≤ N :=
    (Polynomial.natDegree_sub_le pN _).trans (max_le hpN_deg (by simp))
  have hv_deg : v.natDegree ≤ N := (Polynomial.natDegree_sub_le xN w).trans (max_le hxN_deg hw_deg)
  have hq_deg : q.natDegree ≤ N :=
    (Polynomial.natDegree_sub_le xN pN).trans (max_le hxN_deg hpN_deg)
  have horth : ∑ j : Fin (N + 1), q.eval (glNode N j) * v.eval (glNode N j) * glWeight N j = 0 := by
    rw [show (∑ j : Fin (N + 1), q.eval (glNode N j) * v.eval (glNode N j) * glWeight N j) =
        discInner N (fun t ↦ xN.eval t) (fun t ↦ v.eval t) - discInner N z (fun t ↦ v.eval t) by
      rw [discInner_apply, discInner_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by
        simp only [q, Polynomial.eval_sub, hpN_eval (glNode N n), spectralInterp_node]; ring,
      hxN_weak v hv_deg (by simp [v, w, hxN_zero]), sub_self]
  have hsum_le : ∑ j : Fin (N + 1), glWeight N j * (q.eval (glNode N j)) ^ 2 ≤
      (spectralInterp N z 0) ^ 2 := by
    have hid : (spectralInterp N z 0) ^ 2 =
        (∑ j : Fin (N + 1), glWeight N j * (q.eval (glNode N j)) ^ 2) -
          2 * (∑ j : Fin (N + 1), q.eval (glNode N j) * v.eval (glNode N j) * glWeight N j) +
          ∑ j : Fin (N + 1), glWeight N j * (v.eval (glNode N j)) ^ 2 := by
      rw [← hpN_eval 0, ← mul_one ((pN.eval 0) ^ 2), ← sum_glWeight N, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [q, v, w, Polynomial.eval_sub, Polynomial.eval_C]; ring
    linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
      mul_nonneg (glWeight_pos N j).le (sq_nonneg (v.eval (glNode N j)))]
  have hsq : ∫ t in (0 : ℝ)..1, (xN.eval t - spectralInterp N z t) ^ 2 ≤
      (spectralInterp N z 0) ^ 2 := by
    rw [intervalIntegral.integral_congr fun s _ ↦ show (xN.eval s - spectralInterp N z s) ^ 2 =
      (spectralInterp N (fun r ↦ q.eval r) s) ^ 2 by
        rw [spectralInterp_poly N hq_deg s]; simp [q, hpN_eval s], integral_sq_spectralInterp]
    exact hsum_le
  refine ⟨(Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq_eq_abs _), fun t ht ↦ ?_⟩
  have hu_norm : ‖fun j : Fin (N + 1) ↦ q.eval (glNode N j)‖ ≤
      |spectralInterp N z 0| / Real.sqrt (glMinWeight N) :=
    (pi_norm_le_iff_of_nonneg (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mpr fun j ↦ by
      have hj : glMinWeight N * (q.eval (glNode N j)) ^ 2 ≤ (spectralInterp N z 0) ^ 2 :=
        (mul_le_mul_of_nonneg_right (glMinWeight_le N j) (sq_nonneg _)).trans
          ((Finset.single_le_sum (fun i _ ↦ mul_nonneg (glWeight_pos N i).le
            (sq_nonneg (q.eval (glNode N i)))) (Finset.mem_univ j)).trans hsum_le)
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs (q.eval (glNode N j)),
        ← Real.sqrt_sq_eq_abs (spectralInterp N z 0), ← Real.sqrt_div (sq_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ (glMinWeight_pos N)).mpr (by linarith))
  have hnr := Lagrange.norm_nodalReconstruct_le (glNode N) (fun j ↦ q.eval (glNode N j)) t
  rw [Real.norm_eq_abs, ← spectralInterp_apply N (fun s ↦ q.eval s) t,
    spectralInterp_poly N hq_deg t, show q.eval t = xN.eval t - spectralInterp N z t by
      simp [q, hpN_eval t]] at hnr
  exact (hnr.trans (mul_le_mul (lebesgueSum_le_glLebesgueConst N ht) hu_norm (norm_nonneg _)
    ((Lagrange.lebesgueSum_nonneg (glNode N) t).trans
      (lebesgueSum_le_glLebesgueConst N ht)))).trans_eq (by ring)

/-- **A posteriori residual Grönwall bounds on `V_N = {v ∈ ℙ_N : v(0) = 0}`**:
for a continuous solution `x` of `x = T x` on `[0, 1]` and `xN` satisfying
`IsSpectralCollocationZeroSol N G f xN`, `|x - xN|` is controlled in pointwise, `L∞`, and `L²`
norms by `interpRes`, `quadRes`, and `projRes = |xN - I^N T^N xN|` (bounded by
`interpRes 0 + quadRes 0`). -/
theorem spectralCollocation_zero_error_bounds_of_residual {N : ℕ} {G f : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    {xN : ℝ[X]} {M_G L : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hG_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, |G t s| ≤ M_G)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u v : ℝ, |f s u - f s v| ≤ L * |u - v|)
    (hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1))
    (hx_sol : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t = spectralVolterraOp G f x t)
    (hxN_sol : IsSpectralCollocationZeroSol N G f xN) :
    let interpRes : ℝ → ℝ := fun t ↦ |spectralVolterraOp G f (fun s ↦ xN.eval s) t -
      spectralInterp N (spectralVolterraOp G f (fun s ↦ xN.eval s)) t|
    let quadRes : ℝ → ℝ := fun t ↦ |spectralInterp N (fun u ↦
      spectralVolterraOp G f (fun s ↦ xN.eval s) u -
        discreteVolterraOp N G f (fun s ↦ xN.eval s) u) t|
    let projRes : ℝ → ℝ := fun t ↦
      |xN.eval t - spectralInterp N (discreteVolterraOp N G f (fun s ↦ xN.eval s)) t|
    let ρN : ℝ → ℝ := fun t ↦ interpRes t + quadRes t + projRes t
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      |x t - xN.eval t| ≤ ρN t + (M_G * L) * Real.exp (M_G * L * t) * ∫ s in (0 : ℝ)..t, ρN s) ∧
    (∀ E_I E_Q : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) 1, interpRes t ≤ E_I) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, quadRes t ≤ E_Q) → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |x t - xN.eval t| ≤ (1 + M_G * L * Real.exp (M_G * L)) *
          ((1 + glLebesgueConst N / Real.sqrt (glMinWeight N)) * (E_I + E_Q))) ∧
    (Real.sqrt (∫ t in (0 : ℝ)..1, (x t - xN.eval t) ^ 2) ≤ (1 + M_G * L * Real.exp (M_G * L)) *
      (Real.sqrt (∫ t in (0 : ℝ)..1, (interpRes t) ^ 2) +
        Real.sqrt (∫ t in (0 : ℝ)..1, (quadRes t) ^ 2) + interpRes 0 + quadRes 0)) := by
  intro interpRes quadRes projRes ρN
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have hproj_cont : ContinuousOn projRes (Set.Icc (0 : ℝ) 1) :=
    ((continuous_eval xN).sub (continuous_spectralInterp N _)).continuousOn.abs
  obtain ⟨hproj_l2, hproj_sup⟩ := zeroSol_projRes_bounds hxN_sol
  have hz0_le : |spectralInterp N (discreteVolterraOp N G f (fun s ↦ xN.eval s)) 0| ≤
      interpRes 0 + quadRes 0 := by
    rw [show spectralInterp N (discreteVolterraOp N G f (fun s ↦ xN.eval s)) 0 =
        -((spectralVolterraOp G f (fun s ↦ xN.eval s) 0 -
            spectralInterp N (spectralVolterraOp G f (fun s ↦ xN.eval s)) 0) +
          spectralInterp N (fun u ↦ spectralVolterraOp G f (fun s ↦ xN.eval s) u -
            discreteVolterraOp N G f (fun s ↦ xN.eval s) u) 0) by
      rw [spectralInterp_sub, show spectralVolterraOp G f (fun s ↦ xN.eval s) 0 = 0 by
        simp [spectralVolterraOp_apply]]; ring, abs_neg]
    exact abs_add_le _ _
  have hK_nn : 0 ≤ glLebesgueConst N / Real.sqrt (glMinWeight N) :=
    div_nonneg (zero_le_one.trans (one_le_glLebesgueConst N)) (Real.sqrt_nonneg _)
  obtain ⟨hpt, hsup, hl2⟩ := error_gronwall_of_extra (d := projRes) hG_cont hG_bound hf_cont hf_lip
    hx_cont hproj_cont hx_sol fun _ _ ↦ le_rfl
  refine ⟨hpt, fun E_I E_Q hEI hEQ ↦ hsup _ fun t ht ↦ ?_, ?_⟩
  · have hp_t := (hproj_sup t ht).trans (mul_le_mul_of_nonneg_left
      (hz0_le.trans (add_le_add (hEI 0 h0) (hEQ 0 h0))) hK_nn)
    have hi_t := hEI t ht; have hq_t := hEQ t ht
    dsimp only [interpResFun, quadResFun, interpRes, quadRes, projRes] at *; linarith
  · have hproj_l2' : Real.sqrt (∫ t in (0 : ℝ)..1, (projRes t) ^ 2) ≤ interpRes 0 + quadRes 0 := by
      rw [intervalIntegral.integral_congr fun t _ ↦ sq_abs _]; exact hproj_l2.trans hz0_le
    refine hl2.trans (mul_le_mul_of_nonneg_left ?_ (gronwall_factor_nonneg hG_bound hf_lip).2.2)
    dsimp only [interpResFun, quadResFun, interpRes, quadRes, projRes] at *; linarith

private theorem smooth_residual_bounds {N : ℕ} {G f : ℝ → ℝ → ℝ} {xN : ℝ[X]} {B_I B_Q : ℝ}
    (hTxN_smooth : ContDiffOn ℝ (N + 1)
      (spectralVolterraOp G f (fun s ↦ xN.eval s)) (Set.Icc (0 : ℝ) 1))
    (hBI : ∀ s ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin (N + 1)
      (spectralVolterraOp G f (fun r ↦ xN.eval r)) (Set.Icc (0 : ℝ) 1) s| ≤ B_I)
    (hquad_smooth : ∀ j : Fin (N + 1), ContDiffOn ℝ (2 * N + 2 : ℕ)
      (fun s ↦ G (glNode N j) s * f s (xN.eval s)) (Set.Icc (0 : ℝ) (glNode N j)))
    (hBQ : ∀ j : Fin (N + 1), ∀ s ∈ Set.Icc (0 : ℝ) (glNode N j),
      |iteratedDerivWithin (2 * N + 2)
        (fun r ↦ G (glNode N j) r * f r (xN.eval r)) (Set.Icc (0 : ℝ) (glNode N j)) s| ≤ B_Q) :
    let E_I : ℝ := B_I / ((N + 1).factorial : ℝ)
    let E_Q : ℝ := (2 * B_Q) / ((2 * N + 2).factorial : ℝ)
    (∀ t ∈ Set.Icc (0 : ℝ) 1, interpResFun N G f xN t ≤ E_I) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, quadResFun N G f xN t ≤ glLebesgueConst N * E_Q) ∧
    (Real.sqrt (∫ t in (0 : ℝ)..1, (interpResFun N G f xN t) ^ 2) ≤ E_I) ∧
    (Real.sqrt (∫ t in (0 : ℝ)..1, (quadResFun N G f xN t) ^ 2) ≤ E_Q) := by
  intro E_I E_Q
  have hEI0 : 0 ≤ E_I := div_nonneg
    ((abs_nonneg _).trans (hBI 0 (Set.left_mem_Icc.mpr zero_le_one))) (by positivity)
  have hEQ0 : 0 ≤ E_Q := div_nonneg (mul_nonneg zero_le_two
    ((abs_nonneg _).trans (hBQ 0 0 (Set.left_mem_Icc.mpr (glNode_mem_Icc N 0).1)))) (by positivity)
  have hinterp_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, interpResFun N G f xN t ≤ E_I := fun t ht ↦ by
    simpa [Real.norm_eq_abs, spectralInterp_apply, interpResFun, E_I] using
      Lagrange.norm_sub_nodalReconstruct_le_pow (M := N) (a := (0 : ℝ)) (b := 1) (B := B_I)
        zero_lt_one (injective_glNode N) (glNode_mem_Icc N) hTxN_smooth
        (fun s hs ↦ by simpa [Real.norm_eq_abs] using hBI s hs) ht
  have hquad_node : ∀ j : Fin (N + 1),
      |spectralVolterraOp G f (fun s ↦ xN.eval s) (glNode N j) -
        discreteVolterraOp N G f (fun s ↦ xN.eval s) (glNode N j)| ≤ E_Q := fun j ↦ by
    have hj_ioo := glNode_mem_Ioo N j
    have hsmooth_j : ContDiffOn ℝ ((2 * N + 1 : ℕ) + 1)
        (fun s ↦ G (glNode N j) s * f s (xN.eval s)) (Set.Icc (0 : ℝ) (0 + glNode N j)) := by
      rw [show ((2 * N + 1 : ℕ) + 1 : WithTop ℕ∞) = (2 * N + 2 : ℕ) by norm_cast, zero_add]
      exact hquad_smooth j
    have hq := Quadrature.UnitRule.norm_integral_sub_evalInterval_le_of_contDiff
      (Q := Quadrature.gaussLegendreUnitRule N) (d := 2 * N + 1)
      (Quadrature.isInUnitInterval_gaussLegendreUnitRule N)
      (Quadrature.isExactOfDegree_gaussLegendreUnitRule N)
      (t₀ := 0) (dt := glNode N j) (B := B_Q) hj_ioo.1 hsmooth_j
      (fun s hs ↦ by rw [Real.norm_eq_abs, zero_add]; exact hBQ j s (by rwa [zero_add] at hs))
    rw [Quadrature.weightNorm_gaussLegendreUnitRule N, Real.norm_eq_abs, zero_add,
      ← discreteVolterraOp_eq_evalInterval, ← spectralVolterraOp_apply] at hq
    have hBQ0 : 0 ≤ B_Q := (abs_nonneg _).trans (hBQ j 0 (Set.left_mem_Icc.mpr hj_ioo.1.le))
    refine (hq.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hj_ioo.1.le hj_ioo.2.le))).trans_eq ?_
    simp only [E_Q, show 2 * N + 1 + 1 = 2 * N + 2 by omega]; ring
  have hquad_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      quadResFun N G f xN t ≤ glLebesgueConst N * E_Q := fun t ht ↦ by
    let v : Fin (N + 1) → ℝ := fun j ↦ spectralVolterraOp G f (fun s ↦ xN.eval s) (glNode N j) -
      discreteVolterraOp N G f (fun s ↦ xN.eval s) (glNode N j)
    have hv_norm : ‖v‖ ≤ E_Q := (pi_norm_le_iff_of_nonneg hEQ0).mpr fun j ↦ by
      simpa [Real.norm_eq_abs, v] using hquad_node j
    have hnr := Lagrange.norm_nodalReconstruct_le (glNode N) v t; rw [Real.norm_eq_abs] at hnr
    exact hnr.trans (mul_le_mul (lebesgueSum_le_glLebesgueConst N ht) hv_norm (norm_nonneg _)
      ((Lagrange.lebesgueSum_nonneg (glNode N) t).trans (lebesgueSum_le_glLebesgueConst N ht)))
  have hinterp_l2 : Real.sqrt (∫ t in (0 : ℝ)..1, (interpResFun N G f xN t) ^ 2) ≤ E_I := by
    have hsq := (intervalIntegral.integral_mono_on zero_le_one
      ((((hTxN_smooth.continuousOn.sub (continuous_spectralInterp N _).continuousOn).abs).pow 2)
        |>.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const
      fun t ht ↦ pow_le_pow_left₀ (abs_nonneg _) (hinterp_pt t ht) 2).trans_eq
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul])
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hEI0)
  refine ⟨hinterp_pt, hquad_pt, hinterp_l2, ?_⟩
  dsimp only [quadResFun]; rw [intervalIntegral.integral_congr fun t _ ↦ sq_abs _]
  exact l2Norm_spectralInterp_le N hEQ0 hquad_node

/-- **High-order smooth convergence bounds for Gauss–Legendre spectral collocation**:
if `T xN ∈ C^{N+1}[0, 1]` with `|(T xN)^{(N+1)}| ≤ B_I` and `s ↦ G(t_j, s) f(s, xN(s))` is
`C^{2N+2}` on `[0, t_j]` with `(2N + 2)`-th derivative bounded by `B_Q` at `t_j = glNode N j`,
the `L²` error has no Lebesgue-constant factor while `L∞` carries `glLebesgueConst N` on `E_Q`. -/
theorem spectralCollocation_smooth_error_bounds {N : ℕ} {G f : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {xN : ℝ[X]}
    {M_G L B_I B_Q : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hG_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, |G t s| ≤ M_G)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u v : ℝ, |f s u - f s v| ≤ L * |u - v|)
    (hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1))
    (hx_sol : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t = spectralVolterraOp G f x t)
    (hxN_sol : IsSpectralCollocationSol N G f xN)
    (hTxN_smooth : ContDiffOn ℝ (N + 1)
      (spectralVolterraOp G f (fun s ↦ xN.eval s)) (Set.Icc (0 : ℝ) 1))
    (hBI : ∀ s ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin (N + 1)
      (spectralVolterraOp G f (fun r ↦ xN.eval r)) (Set.Icc (0 : ℝ) 1) s| ≤ B_I)
    (hquad_smooth : ∀ j : Fin (N + 1), ContDiffOn ℝ (2 * N + 2 : ℕ)
      (fun s ↦ G (glNode N j) s * f s (xN.eval s)) (Set.Icc (0 : ℝ) (glNode N j)))
    (hBQ : ∀ j : Fin (N + 1), ∀ s ∈ Set.Icc (0 : ℝ) (glNode N j),
      |iteratedDerivWithin (2 * N + 2)
        (fun r ↦ G (glNode N j) r * f r (xN.eval r)) (Set.Icc (0 : ℝ) (glNode N j)) s| ≤ B_Q) :
    (Real.sqrt (∫ t in (0 : ℝ)..1, (x t - xN.eval t) ^ 2) ≤ (1 + M_G * L * Real.exp (M_G * L)) *
      (B_I / ((N + 1).factorial : ℝ) + (2 * B_Q) / ((2 * N + 2).factorial : ℝ))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, |x t - xN.eval t| ≤ (1 + M_G * L * Real.exp (M_G * L)) *
      (B_I / ((N + 1).factorial : ℝ) +
        glLebesgueConst N * ((2 * B_Q) / ((2 * N + 2).factorial : ℝ)))) := by
  have hres := spectralCollocation_error_bounds_of_residual
    hG_cont hG_bound hf_cont hf_lip hx_cont hx_sol hxN_sol
  obtain ⟨hinterp_pt, hquad_pt, hinterp_l2, hquad_l2⟩ :=
    smooth_residual_bounds hTxN_smooth hBI hquad_smooth hBQ
  exact ⟨hres.2.2.trans (mul_le_mul_of_nonneg_left (add_le_add hinterp_l2 hquad_l2)
    (gronwall_factor_nonneg hG_bound hf_lip).2.2), hres.2.1 _ _ hinterp_pt hquad_pt⟩

/-- **High-order smooth convergence bounds on `V_N = {v ∈ ℙ_N : v(0) = 0}`**:
for any homogeneous spectral collocation solution `hxN_sol : IsSpectralCollocationZeroSol N G f xN`
under derivative bounds `B_I` and `B_Q`, both `L²` and `L∞` errors decay at factorial rates. -/
theorem spectralCollocation_zero_smooth_error_bounds {N : ℕ} {G f : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    {xN : ℝ[X]} {M_G L B_I B_Q : ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hG_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, |G t s| ≤ M_G)
    (hf_cont : ContinuousOn (Function.uncurry f) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hf_lip : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ u v : ℝ, |f s u - f s v| ≤ L * |u - v|)
    (hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) 1))
    (hx_sol : ∀ t ∈ Set.Icc (0 : ℝ) 1, x t = spectralVolterraOp G f x t)
    (hxN_sol : IsSpectralCollocationZeroSol N G f xN)
    (hTxN_smooth : ContDiffOn ℝ (N + 1)
      (spectralVolterraOp G f (fun s ↦ xN.eval s)) (Set.Icc (0 : ℝ) 1))
    (hBI : ∀ s ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin (N + 1)
      (spectralVolterraOp G f (fun r ↦ xN.eval r)) (Set.Icc (0 : ℝ) 1) s| ≤ B_I)
    (hquad_smooth : ∀ j : Fin (N + 1), ContDiffOn ℝ (2 * N + 2 : ℕ)
      (fun s ↦ G (glNode N j) s * f s (xN.eval s)) (Set.Icc (0 : ℝ) (glNode N j)))
    (hBQ : ∀ j : Fin (N + 1), ∀ s ∈ Set.Icc (0 : ℝ) (glNode N j),
      |iteratedDerivWithin (2 * N + 2)
        (fun r ↦ G (glNode N j) r * f r (xN.eval r)) (Set.Icc (0 : ℝ) (glNode N j)) s| ≤ B_Q) :
    (Real.sqrt (∫ t in (0 : ℝ)..1, (x t - xN.eval t) ^ 2) ≤ (1 + M_G * L * Real.exp (M_G * L)) *
      (2 * (B_I / ((N + 1).factorial : ℝ)) +
        (1 + glLebesgueConst N) * ((2 * B_Q) / ((2 * N + 2).factorial : ℝ)))) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, |x t - xN.eval t| ≤ (1 + M_G * L * Real.exp (M_G * L)) *
      ((1 + glLebesgueConst N / Real.sqrt (glMinWeight N)) *
        (B_I / ((N + 1).factorial : ℝ) +
          glLebesgueConst N * ((2 * B_Q) / ((2 * N + 2).factorial : ℝ))))) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  have hres := spectralCollocation_zero_error_bounds_of_residual
    hG_cont hG_bound hf_cont hf_lip hx_cont hx_sol hxN_sol
  obtain ⟨hinterp_pt, hquad_pt, hinterp_l2, hquad_l2⟩ :=
    smooth_residual_bounds hTxN_smooth hBI hquad_smooth hBQ
  refine ⟨hres.2.2.trans (mul_le_mul_of_nonneg_left ?_
    (gronwall_factor_nonneg hG_bound hf_lip).2.2), hres.2.1 _ _ hinterp_pt hquad_pt⟩
  dsimp only [interpResFun, quadResFun] at *; linarith [hinterp_pt 0 h0, hquad_pt 0 h0]

/-- **High-order smooth spectral collocation convergence for `IsVolterraSolution`**:
bridges `G : C(unitInterval × unitInterval, ℝ)`, `f : C(unitInterval × ℝ, ℝ)`, and
`hx_sol : IsVolterraSolution G f x` to `spectralCollocation_smooth_error_bounds` via `‖G‖`. -/
theorem spectralCollocation_smooth_error_bounds_of_isVolterraSolution {N : ℕ}
    {G : C(unitInterval × unitInterval, ℝ)} {f : C(unitInterval × ℝ, ℝ)}
    {x : C(unitInterval, ℝ)} {xN : ℝ[X]} {L B_I B_Q : ℝ} (hx_sol : IsVolterraSolution G f x)
    (hf_lip : ∀ (s : unitInterval) (u v : ℝ), |f (s, u) - f (s, v)| ≤ L * |u - v|)
    (hxN_sol : IsSpectralCollocationSol N (fun u s ↦ G (unitClampIcc u, unitClampIcc s))
      (fun s v ↦ f (unitClampIcc s, v)) xN)
    (hTxN_smooth : ContDiffOn ℝ (N + 1)
      (spectralVolterraOp (fun u s ↦ G (unitClampIcc u, unitClampIcc s))
        (fun s v ↦ f (unitClampIcc s, v)) (fun s ↦ xN.eval s)) (Set.Icc (0 : ℝ) 1))
    (hBI : ∀ s ∈ Set.Icc (0 : ℝ) 1, |iteratedDerivWithin (N + 1)
      (spectralVolterraOp (fun u s ↦ G (unitClampIcc u, unitClampIcc s))
        (fun s v ↦ f (unitClampIcc s, v)) (fun s ↦ xN.eval s)) (Set.Icc (0 : ℝ) 1) s| ≤ B_I)
    (hquad_smooth : ∀ j : Fin (N + 1), ContDiffOn ℝ (2 * N + 2 : ℕ)
      (fun s ↦ G (unitClampIcc (glNode N j), unitClampIcc s) *
        f (unitClampIcc s, xN.eval s)) (Set.Icc (0 : ℝ) (glNode N j)))
    (hBQ : ∀ j : Fin (N + 1), ∀ s ∈ Set.Icc (0 : ℝ) (glNode N j),
      |iteratedDerivWithin (2 * N + 2)
        (fun r ↦ G (unitClampIcc (glNode N j), unitClampIcc r) *
          f (unitClampIcc r, xN.eval r)) (Set.Icc (0 : ℝ) (glNode N j)) s| ≤ B_Q) :
    (Real.sqrt (∫ t in (0 : ℝ)..1, (x (unitClampIcc t) - xN.eval t) ^ 2) ≤
      (1 + ‖G‖ * L * Real.exp (‖G‖ * L)) *
        (B_I / ((N + 1).factorial : ℝ) + (2 * B_Q) / ((2 * N + 2).factorial : ℝ))) ∧
    (∀ t : unitInterval, |x t - xN.eval (t : ℝ)| ≤ (1 + ‖G‖ * L * Real.exp (‖G‖ * L)) *
      (B_I / ((N + 1).factorial : ℝ) +
        glLebesgueConst N * ((2 * B_Q) / ((2 * N + 2).factorial : ℝ)))) := by
  have hx_sol' : ∀ t ∈ Set.Icc (0 : ℝ) 1, x (unitClampIcc t) =
      spectralVolterraOp (fun u s ↦ G (unitClampIcc u, unitClampIcc s))
        (fun s v ↦ f (unitClampIcc s, v)) (fun s ↦ x (unitClampIcc s)) t := fun t ht ↦ by
    rw [DFunLike.congr_fun hx_sol (unitClampIcc t),
      ← spectralVolterraOp_clamped_eq_volterraOp G f x (unitClampIcc t), unitClampIcc_of_mem ht]
  obtain ⟨hl2, hlinf⟩ := spectralCollocation_smooth_error_bounds
    (G := fun u s ↦ G (unitClampIcc u, unitClampIcc s))
    (f := fun s v ↦ f (unitClampIcc s, v)) (x := fun s ↦ x (unitClampIcc s))
    (G.continuous.comp (continuous_unitClampIcc.prodMap continuous_unitClampIcc)).continuousOn
    (fun t _ s _ ↦ abs_kernel_le_norm G (unitClampIcc t) (unitClampIcc s))
    (f.continuous.comp (continuous_unitClampIcc.prodMap continuous_id)).continuousOn
    (fun s _ u v ↦ hf_lip (unitClampIcc s) u v)
    (x.continuous.comp continuous_unitClampIcc).continuousOn hx_sol' hxN_sol
    hTxN_smooth hBI hquad_smooth hBQ
  exact ⟨hl2, fun t ↦ by simpa only [unitClampIcc_coe] using hlinf (t : ℝ) t.2⟩

/-! ### Counterexamples to derivative-only spectral convergence bounds -/

/-- Smooth polynomial kernel `G(t, s) = 4 t s³ - 5 s⁴` satisfying `∫ s in 0..t, G(t, s) = 0`,
whose `2`-point Gauss–Legendre quadrature error on `[0, t]` equals `(1 / 36) t⁵`. -/
def counterexampleG (t s : ℝ) : ℝ := 4 * t * s ^ 3 - 5 * s ^ 4
theorem counterexampleG_def : counterexampleG = fun t s ↦ 4 * t * s ^ 3 - 5 * s ^ 4 := by rfl
@[simp, grind =] theorem counterexampleG_apply (t s : ℝ) :
    counterexampleG t s = 4 * t * s ^ 3 - 5 * s ^ 4 := by rfl

private theorem discreteVolterraOp_one_counterexampleG (y : ℝ → ℝ) (t : ℝ) :
    discreteVolterraOp 1 counterexampleG (fun _ _ ↦ 1) y t = (1 / 36 : ℝ) * t ^ 5 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [discreteVolterraOp_apply, Fin.sum_univ_two]
  simp only [counterexampleG_apply, glNode_apply, glWeight_apply,
    Quadrature.gaussLegendreUnitNodes_one_zero, Quadrature.gaussLegendreUnitNodes_one_one,
    Quadrature.gaussLegendreUnitRule_one_weights_zero,
    Quadrature.gaussLegendreUnitRule_one_weights_one, mul_one]
  field_simp [hpos.ne']; have h4 : Real.sqrt 3 ^ 4 = 9 := by nlinarith [hsq]
  ring_nf; rw [hsq, h4]; ring

private theorem zero_eq_spectralVolterraOp_counterexampleG (t : ℝ) :
    (0 : ℝ) = spectralVolterraOp counterexampleG (fun _ _ ↦ 1) (fun _ ↦ 0) t := by
  rw [spectralVolterraOp_apply]
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ t * r ^ 4 - r ^ 5) (counterexampleG t s * 1) s := fun s _ ↦ by
    convert ((hasDerivAt_pow 4 s).const_mul t).sub (hasDerivAt_pow 5 s) using 1
    simp only [Nat.add_one_sub_one, counterexampleG_apply]; ring
  have hcont : Continuous (fun s : ℝ ↦ counterexampleG t s * 1) := by
    simp only [counterexampleG_apply]; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)]; ring

private theorem not_deriv_error_bounds_of_zero {y : ℝ → ℝ}
    (hl2_pos : 0 < Real.sqrt (∫ t in (0 : ℝ)..1, ((0 : ℝ) - y t) ^ 2))
    (hlinf_pos : ∃ t ∈ Set.Icc (0 : ℝ) 1, 0 < |(0 : ℝ) - y t|) :
    let x : ℝ → ℝ := fun _ ↦ 0
    (∀ (C : ℝ) (m : ℕ), ¬ (Real.sqrt (∫ t in (0 : ℝ)..1, (x t - y t) ^ 2) ≤
      C * ((1 : ℝ) ^ (-(m : ℤ))) * Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDeriv m x t) ^ 2))) ∧
    (∀ (C : ℝ) (m : ℕ), ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1, |x t - y t| ≤
      C * ((1 : ℝ) ^ ((1 / 2 : ℝ) - m)) *
        sSup ((fun s ↦ |iteratedDeriv m x s|) '' Set.Icc (0 : ℝ) 1))) := by
  intro x
  have hderiv_zero : ∀ m : ℕ, iteratedDeriv m x = fun _ ↦ 0 := fun m ↦ by
    induction m with | zero => rfl | succ m ih => ext t; rw [iteratedDeriv_succ, ih]; simp
  refine ⟨fun C m hle ↦ ?_, fun C m hle ↦ ?_⟩
  · rw [hderiv_zero m] at hle
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      intervalIntegral.integral_zero, Real.sqrt_zero, mul_zero] at hle
    linarith [show 0 < Real.sqrt (∫ t in (0 : ℝ)..1, (x t - y t) ^ 2) from hl2_pos]
  · obtain ⟨t, ht, hpos⟩ := hlinf_pos; have hbound := hle t ht
    rw [show (fun s ↦ |iteratedDeriv m x s|) = fun _ ↦ (0 : ℝ) by ext s; simp [hderiv_zero m],
      (Set.nonempty_Icc.mpr (zero_le_one' ℝ)).image_const, csSup_singleton, mul_zero] at hbound
    linarith [show 0 < |x t - y t| from hpos]

private theorem l2_pos_of_deg_le_one {p : ℝ[X]} (hd : p.natDegree ≤ 1)
    (h1 : p.eval (glNode 1 1) ≠ 0) :
    0 < Real.sqrt (∫ t in (0 : ℝ)..1, ((0 : ℝ) - p.eval t) ^ 2) := by
  rw [intervalIntegral.integral_congr fun t _ ↦ show ((0 : ℝ) - p.eval t) ^ 2 =
    (spectralInterp 1 (fun s ↦ p.eval s) t) ^ 2 by rw [spectralInterp_poly 1 hd t]; ring,
    integral_sq_spectralInterp, Fin.sum_univ_two]
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
    (mul_nonneg (glWeight_pos 1 0).le (sq_nonneg _))
    (mul_pos (glWeight_pos 1 1) (sq_pos_of_ne_zero h1)))

private theorem eq_C_mul_X_of_natDegree_le_one_of_eval_zero {p : ℝ[X]}
    (hdeg : p.natDegree ≤ 1) (h0 : p.eval 0 = 0) :
    p = Polynomial.C (p.coeff 1) * Polynomial.X := by
  ext k; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
  rcases k with _ | _ | k
  · simp [Polynomial.coeff_zero_eq_eval_zero, h0]
  · simp
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree < k + 2 by omega)]

/-- **Counterexample to a derivative-only spectral collocation error bound**:
for `G(t, s) = 4 t s³ - 5 s⁴` and `f(s, y) = 1`, `x ≡ 0` is an exact `C^∞` solution with
`iteratedDeriv m x ≡ 0`, yet at `N = 1` there is a collocation solution `x1` with strictly positive
`L²` and `L∞` errors, refuting any bound of the form `‖x - x^N‖ ≤ C N^α ‖x^{(m)}‖`. -/
theorem counterexample_spectralCollocation_literal_thm3 :
    let G := counterexampleG; let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1; let x : ℝ → ℝ := fun _ ↦ 0
    (∀ t : ℝ, x t = spectralVolterraOp G f x t) ∧
    (∃ x1 : ℝ[X], IsSpectralCollocationSol 1 G f x1 ∧
      0 < Real.sqrt (∫ t in (0 : ℝ)..1, (x t - x1.eval t) ^ 2) ∧
      (∃ t ∈ Set.Icc (0 : ℝ) 1, 0 < |x t - x1.eval t|) ∧
      (∀ (C : ℝ) (m : ℕ), ¬ (Real.sqrt (∫ t in (0 : ℝ)..1, (x t - x1.eval t) ^ 2) ≤
        C * ((1 : ℝ) ^ (-(m : ℤ))) * Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDeriv m x t) ^ 2))) ∧
      (∀ (C : ℝ) (m : ℕ), ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1, |x t - x1.eval t| ≤
        C * ((1 : ℝ) ^ ((1 / 2 : ℝ) - m)) *
          sSup ((fun s ↦ |iteratedDeriv m x s|) '' Set.Icc (0 : ℝ) 1)))) := by
  intro G f x
  let x1 : ℝ[X] :=
    Lagrange.interpolate Finset.univ (glNode 1) (fun j ↦ (1 / 36 : ℝ) * (glNode 1 j) ^ 5)
  have hx1_deg : x1.natDegree ≤ 1 := natDegree_interpolate_glNode_le 1 _
  have hx1_node : ∀ j : Fin 2, x1.eval (glNode 1 j) = (1 / 36 : ℝ) * (glNode 1 j) ^ 5 := fun j ↦
    Lagrange.eval_interpolate_at_node _ (injective_glNode 1).injOn (Finset.mem_univ j)
  have hx1_sol : IsSpectralCollocationSol 1 G f x1 := (isSpectralCollocationSol_iff_nodal 1 G f
    x1).mpr ⟨hx1_deg, fun n ↦ by rw [hx1_node n, discreteVolterraOp_one_counterexampleG]⟩
  have h1pos : 0 < x1.eval (glNode 1 1) := by
    rw [hx1_node 1]; have := (glNode_mem_Ioo 1 1).1; positivity
  have hl2_pos := l2_pos_of_deg_le_one hx1_deg h1pos.ne'
  have hlinf_pos : ∃ t ∈ Set.Icc (0 : ℝ) 1, 0 < |x t - x1.eval t| := ⟨glNode 1 1,
    glNode_mem_Icc 1 1, by simp only [x, zero_sub, abs_neg]; exact lt_abs.mpr (.inl h1pos)⟩
  obtain ⟨hnot_l2, hnot_linf⟩ := not_deriv_error_bounds_of_zero hl2_pos hlinf_pos
  exact ⟨zero_eq_spectralVolterraOp_counterexampleG, x1, hx1_sol, hl2_pos, hlinf_pos,
    hnot_l2, hnot_linf⟩

/-- **Counterexample to a derivative-only spectral collocation error bound on `V_N`**:
for `G(t, s) = 4 t s³ - 5 s⁴` and `f(s, y) = 1`, `x ≡ 0` is an exact `C^∞` solution, yet at `N = 1`
the unique homogeneous collocation solution `x1 = C c * X` (`c > 0`) in `V_1` has strictly positive
`L²` and `L∞` errors, refuting any bound depending solely on derivatives of `x`. -/
theorem counterexample_spectralCollocation_zero_literal_thm3 :
    let G := counterexampleG; let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1; let x : ℝ → ℝ := fun _ ↦ 0
    let c : ℝ := (glNode 1 0 ^ 6 * glWeight 1 0 + glNode 1 1 ^ 6 * glWeight 1 1) /
      (36 * (glNode 1 0 ^ 2 * glWeight 1 0 + glNode 1 1 ^ 2 * glWeight 1 1))
    let x1 : ℝ[X] := Polynomial.C c * Polynomial.X
    (∀ t : ℝ, x t = spectralVolterraOp G f x t) ∧
    0 < c ∧ x1.eval 0 = 0 ∧ IsSpectralCollocationZeroSol 1 G f x1 ∧
    (∀ y : ℝ[X], IsSpectralCollocationZeroSol 1 G f y ↔ y = x1) ∧
    0 < Real.sqrt (∫ t in (0 : ℝ)..1, (x t - x1.eval t) ^ 2) ∧
    (∃ t ∈ Set.Icc (0 : ℝ) 1, 0 < |x t - x1.eval t|) ∧
    (∀ (C : ℝ) (m : ℕ), ¬ (Real.sqrt (∫ t in (0 : ℝ)..1, (x t - x1.eval t) ^ 2) ≤
      C * ((1 : ℝ) ^ (-(m : ℤ))) * Real.sqrt (∫ t in (0 : ℝ)..1, (iteratedDeriv m x t) ^ 2))) ∧
    (∀ (C : ℝ) (m : ℕ), ¬ (∀ t ∈ Set.Icc (0 : ℝ) 1, |x t - x1.eval t| ≤
      C * ((1 : ℝ) ^ ((1 / 2 : ℝ) - m)) *
        sSup ((fun s ↦ |iteratedDeriv m x s|) '' Set.Icc (0 : ℝ) 1))) := by
  intro G f x c x1
  have h0pos := (glNode_mem_Ioo 1 0).1; have h1pos := (glNode_mem_Ioo 1 1).1
  have hw0 := glWeight_pos 1 0; have hw1 := glWeight_pos 1 1
  have hD_ne : 36 * (glNode 1 0 ^ 2 * glWeight 1 0 + glNode 1 1 ^ 2 * glWeight 1 1) ≠ 0 :=
    by positivity
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hx1_deg : x1.natDegree ≤ 1 :=
    (Polynomial.natDegree_C_mul_le c Polynomial.X).trans Polynomial.natDegree_X_le
  have hx1_zero : x1.eval 0 = 0 := by simp [x1]
  have hx1_sol : IsSpectralCollocationZeroSol 1 G f x1 := by
    refine ⟨hx1_deg, hx1_zero, fun v hv_deg hv_zero ↦ ?_⟩
    rw [eq_C_mul_X_of_natDegree_le_one_of_eval_zero hv_deg hv_zero, discInner_apply,
      discInner_apply, Fin.sum_univ_two, Fin.sum_univ_two, discreteVolterraOp_one_counterexampleG,
      discreteVolterraOp_one_counterexampleG]
    simp only [x1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    dsimp only [c]; field_simp [hD_ne]
  have hx1_uniq : ∀ y : ℝ[X], IsSpectralCollocationZeroSol 1 G f y ↔ y = x1 := fun y ↦ by
    refine ⟨fun ⟨hy_deg, hy_zero, hy_weak⟩ ↦ ?_, fun hy ↦ hy ▸ hx1_sol⟩
    have hy_eq := eq_C_mul_X_of_natDegree_le_one_of_eval_zero hy_deg hy_zero
    have hX := hy_weak Polynomial.X Polynomial.natDegree_X_le Polynomial.eval_X
    rw [hy_eq, discInner_apply, discInner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      discreteVolterraOp_one_counterexampleG, discreteVolterraOp_one_counterexampleG] at hX
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hX
    have hcoeff : y.coeff 1 = c := (eq_div_iff hD_ne).mpr (by linear_combination 36 * hX)
    rw [hy_eq, hcoeff]
  have hl2_pos := l2_pos_of_deg_le_one hx1_deg (by
    simp only [x1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; positivity)
  have hlinf_pos : ∃ t ∈ Set.Icc (0 : ℝ) 1, 0 < |x t - x1.eval t| :=
    ⟨1, Set.right_mem_Icc.mpr zero_le_one, by
      simp only [x, x1, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one,
        zero_sub, abs_neg, abs_of_pos hc_pos]; exact hc_pos⟩
  obtain ⟨hnot_l2, hnot_linf⟩ := not_deriv_error_bounds_of_zero hl2_pos hlinf_pos
  exact ⟨zero_eq_spectralVolterraOp_counterexampleG, hc_pos, hx1_zero, hx1_sol, hx1_uniq,
    hl2_pos, hlinf_pos, hnot_l2, hnot_linf⟩

/-! ### Exact verification of smooth and Hölder numerical test solutions -/

/-- Exact verification of the smooth test problem `x(t) = ∫ s in 0..t, exp(t - s) * (1 + x(s))`,
whose solution is `x(t) = (1 / 2) * (exp(2 * t) - 1)`. -/
theorem smooth_example_eq_sol (t : ℝ) :
    (1 / 2 : ℝ) * (Real.exp (2 * t) - 1) =
      spectralVolterraOp (fun u s ↦ Real.exp (u - s)) (fun _ y ↦ 1 + y)
        (fun s ↦ (1 / 2 : ℝ) * (Real.exp (2 * s) - 1)) t := by
  rw [spectralVolterraOp_apply]
  let F : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * Real.exp t * (Real.exp s - Real.exp (-s))
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (Real.exp (t - s) * (1 + (1 / 2 : ℝ) * (Real.exp (2 * s) - 1))) s := fun s _ ↦ by
    have h1 := (Real.hasDerivAt_exp s).sub (by simpa using (hasDerivAt_neg s).exp)
    convert h1.const_mul ((1 / 2 : ℝ) * Real.exp t) using 1
    rw [Real.exp_sub, show 2 * s = s + s by ring, Real.exp_add, Real.exp_neg]
    have hne := (Real.exp_pos s).ne'; field_simp [hne]; ring
  have hcont : Continuous (fun s : ℝ ↦
      Real.exp (t - s) * (1 + (1 / 2 : ℝ) * (Real.exp (2 * s) - 1))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)]; dsimp only [F]
  rw [neg_zero, Real.exp_zero, sub_self, mul_zero, sub_zero, Real.exp_neg,
    show 2 * t = t + t by ring, Real.exp_add]
  have hne := (Real.exp_pos t).ne'; field_simp [hne]

/-- The non-smooth Hölder test solution `x(t) = √(1/2 - |t - 1/2|)` on `[0, 1]`. -/
noncomputable def holderSol (t : ℝ) : ℝ := Real.sqrt (1 / 2 - |t - 1 / 2|)
theorem holderSol_def : holderSol = fun t ↦ Real.sqrt (1 / 2 - |t - 1 / 2|) := by rfl
@[simp, grind =] theorem holderSol_apply (t : ℝ) :
    holderSol t = Real.sqrt (1 / 2 - |t - 1 / 2|) := by rfl

/-- Repaired forcing `g(t) = x(t) - ∫ s in 0..t, (1 + √(x(s)))` for the Hölder test problem. -/
noncomputable def holderForcing (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then Real.sqrt t - (t + (4 / 5 : ℝ) * t ^ ((5 : ℝ) / 4))
  else Real.sqrt (1 - t) -
    (t + (8 / 5 : ℝ) * (1 / 2 : ℝ) ^ ((5 : ℝ) / 4) - (4 / 5 : ℝ) * (1 - t) ^ ((5 : ℝ) / 4))
theorem holderForcing_def : holderForcing = fun t ↦
    if t ≤ 1 / 2 then Real.sqrt t - (t + (4 / 5 : ℝ) * t ^ ((5 : ℝ) / 4))
    else Real.sqrt (1 - t) - (t + (8 / 5 : ℝ) * (1 / 2 : ℝ) ^ ((5 : ℝ) / 4) -
      (4 / 5 : ℝ) * (1 - t) ^ ((5 : ℝ) / 4)) := by rfl
@[simp, grind =] theorem holderForcing_apply (t : ℝ) : holderForcing t =
    if t ≤ 1 / 2 then Real.sqrt t - (t + (4 / 5 : ℝ) * t ^ ((5 : ℝ) / 4))
    else Real.sqrt (1 - t) - (t + (8 / 5 : ℝ) * (1 / 2 : ℝ) ^ ((5 : ℝ) / 4) -
      (4 / 5 : ℝ) * (1 - t) ^ ((5 : ℝ) / 4)) := by rfl

private theorem integral_rpow_quarter {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ s in a..b, (1 + Real.sqrt (Real.sqrt s)) =
      (b - a) + (4 / 5 : ℝ) * (b ^ ((5 : ℝ) / 4) - a ^ ((5 : ℝ) / 4)) := by
  have hfun : ∀ s ∈ Set.uIcc a b,
      1 + Real.sqrt (Real.sqrt s) = 1 + s ^ ((1 : ℝ) / 4) := fun s hs ↦ by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ((le_min ha hb).trans hs.1)]; norm_num
  rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_add intervalIntegrable_const
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)), intervalIntegral.integral_const,
    smul_eq_mul, mul_one, integral_rpow (Or.inl (by norm_num))]; norm_num; ring

/-- Exact verification of the repaired non-smooth Hölder test problem: for every `t ∈ [0, 1]`,
`holderSol t = ∫ s in 0..t, (1 + √(holderSol s)) + holderForcing t`. -/
theorem holder_example_eq_sol {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    holderSol t = spectralVolterraOp (fun _ _ ↦ 1) (fun _ y ↦ 1 + Real.sqrt y) holderSol t +
      holderForcing t := by
  have hleft : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), holderSol s = Real.sqrt s := fun s hs ↦ by
    rw [holderSol_apply, abs_of_nonpos (by linarith [hs.2])]; ring_nf
  have hright : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, holderSol s = Real.sqrt (1 - s) := fun s hs ↦ by
    rw [holderSol_apply, abs_of_nonneg (by linarith [hs.1])]; ring_nf
  rw [spectralVolterraOp_apply, holderForcing_apply]; split_ifs with hle
  · have hc : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        (1 : ℝ) * (1 + Real.sqrt (holderSol s)) = 1 + Real.sqrt (Real.sqrt s) := fun s hs ↦ by
      rw [Set.uIcc_of_le ht.1] at hs; rw [one_mul, hleft s ⟨hs.1, hs.2.trans hle⟩]
    rw [hleft t ⟨ht.1, hle⟩, intervalIntegral.integral_congr hc,
      integral_rpow_quarter le_rfl ht.1, Real.zero_rpow (by norm_num)]; ring
  · push Not at hle; rw [hright t ⟨hle.le, ht.2⟩]
    have hcont : Continuous (fun s : ℝ ↦ (1 : ℝ) * (1 + Real.sqrt (holderSol s))) := by
      simp only [holderSol_apply]; fun_prop
    have hc1 : ∀ s ∈ Set.uIcc (0 : ℝ) (1 / 2),
        (1 : ℝ) * (1 + Real.sqrt (holderSol s)) = 1 + Real.sqrt (Real.sqrt s) := fun s hs ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at hs; rw [one_mul, hleft s hs]
    have hc2 : ∀ s ∈ Set.uIcc (1 / 2 : ℝ) t,
        (1 : ℝ) * (1 + Real.sqrt (holderSol s)) = 1 + Real.sqrt (Real.sqrt (1 - s)) := fun s hs ↦ by
      rw [Set.uIcc_of_le hle.le] at hs; rw [one_mul, hright s ⟨hs.1, hs.2.trans ht.2⟩]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 2))
      (hcont.intervalIntegrable (μ := MeasureTheory.volume) (1 / 2) t),
      intervalIntegral.integral_congr hc1, integral_rpow_quarter le_rfl (by norm_num),
      intervalIntegral.integral_congr hc2,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ 1 + Real.sqrt (Real.sqrt u)) 1,
      integral_rpow_quarter (by linarith [ht.2]) (by norm_num),
      Real.zero_rpow (by norm_num)]; norm_num; ring

/-- Evaluating `√(1/2 - t) - (t + (4/5) t^{5/4})` at `t = 0` yields `√(1/2) ≠ 0`, whereas
`holderSol 0 = 0` and the Volterra integral vanishes at `t = 0`. -/
theorem counterexample_holder_forcing_literal :
    holderSol 0 ≠ spectralVolterraOp (fun _ _ ↦ 1) (fun _ y ↦ 1 + Real.sqrt y) holderSol 0 +
      (Real.sqrt (1 / 2 - 0) - (0 + (4 / 5 : ℝ) * (0 : ℝ) ^ ((5 : ℝ) / 4))) := by
  intro hEq
  rw [holderSol_apply, spectralVolterraOp_apply, intervalIntegral.integral_same,
    Real.zero_rpow (by norm_num), show (1 / 2 : ℝ) - |0 - 1 / 2| = 0 by norm_num,
    Real.sqrt_zero] at hEq
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2 - 0)]

end Papers.arxiv_2510_05801
