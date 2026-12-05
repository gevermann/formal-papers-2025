module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18428.SchemeIdentification

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 5.3 Upwind Decomposition, Velocity Error (`J_6 + J_7 + J_8`), and Remainder Convergence

Formalizes the velocity-approximation part of Section 5.3 (`\label{sec.identi}`) of
`arXiv:2501.18428` under standard Lean axioms:

1. Cell interpolation weights `fracPartGrid` (`a_m`) and `compFracPartGrid` (`b_m`), continuous
   periodic nonlocal velocity `velCont` (`\lambda[u]`), remainder `schemeRemainder` (`e_m`), and
   the exact upwind identity `q1ExtDt_sub_schemeRemainder_eq` (`\label{decompo.conv}`).
2. Deterministic uniform velocity approximation bound `abs_discreteVelocity_sub_velCont_le`
   (`J_6 + J_7 + J_8`) and `tendsto_sup_discreteVelocity_sub_velCont`.
3. Distributional remainder vanishing `tendsto_integral_schemeRemainder_mul` (`\label{e.eps}`), plus
   `thetaPW` shift-integrability helpers for `SchemeConvergence.lean`.

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* Section 5.3 (`\label{decompo.conv}`, `\label{e.eps}`, `\label{J6}`–`\label{J8}`):
  `fracPartGrid`, `compFracPartGrid`, `velCont`, `schemeRemainder`,
  `q1ExtDt_sub_schemeRemainder_eq`, `abs_discreteVelocity_sub_velCont_le`,
  `tendsto_integral_schemeRemainder_mul`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2501_18428

/-! ### Fractional Grid Weights, Continuous Velocity, and Remainder `schemeRemainder` -/

/-- Fractional cell coordinate `a_m(x) = x / Δx - ⌊x / Δx⌋` (`main.tex` line 1239). -/
noncomputable def fracPartGrid (P : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  x / gridDx P N - (⌊x / gridDx P N⌋ : ℝ)

theorem fracPartGrid_def (P : ℝ) (N : ℕ) (x : ℝ) :
    fracPartGrid P N x = x / gridDx P N - (⌊x / gridDx P N⌋ : ℝ) := by rfl

/-- Complementary cell coordinate `b_m(x) = 1 - a_m(x)` (`main.tex` line 1239). -/
noncomputable def compFracPartGrid (P : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  1 - fracPartGrid P N x

theorem compFracPartGrid_def (P : ℝ) (N : ℕ) (x : ℝ) :
    compFracPartGrid P N x = 1 - fracPartGrid P N x := by rfl

theorem fracPartGrid_mem_Ico (P : ℝ) (N : ℕ) (x : ℝ) : fracPartGrid P N x ∈ Ico 0 1 := by
  rw [fracPartGrid_def]
  exact ⟨sub_nonneg.2 (Int.floor_le _), sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one _)⟩

theorem compFracPartGrid_mem_Ioc (P : ℝ) (N : ℕ) (x : ℝ) : compFracPartGrid P N x ∈ Ioc 0 1 := by
  obtain ⟨h0, h1⟩ := fracPartGrid_mem_Ico P N x
  rw [compFracPartGrid_def]
  exact ⟨sub_pos.2 h1, sub_le_self 1 h0⟩

theorem fracPartGrid_add_gridDx {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    fracPartGrid P N (x + gridDx P N) = fracPartGrid P N x := by
  have hdx := gridDx_pos hP hN
  rw [fracPartGrid_def, fracPartGrid_def, add_div, div_self hdx.ne', Int.floor_add_one,
    Int.cast_add, Int.cast_one]
  ring

theorem fracPartGrid_sub_gridDx {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    fracPartGrid P N (x - gridDx P N) = fracPartGrid P N x := by
  simpa [sub_add_cancel] using (fracPartGrid_add_gridDx hP hN (x - gridDx P N)).symm

theorem compFracPartGrid_add_gridDx {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    compFracPartGrid P N (x + gridDx P N) = compFracPartGrid P N x := by
  rw [compFracPartGrid_def, compFracPartGrid_def, fracPartGrid_add_gridDx hP hN]

theorem compFracPartGrid_sub_gridDx {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    compFracPartGrid P N (x - gridDx P N) = compFracPartGrid P N x := by
  rw [compFracPartGrid_def, compFracPartGrid_def, fracPartGrid_sub_gridDx hP hN]

theorem fracPartGrid_per {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    fracPartGrid P N (x + 2 * P) = fracPartGrid P N x := by
  have h2P : (x + 2 * P) / gridDx P N = x / gridDx P N + ((2 * N : ℤ) : ℝ) := by
    rw [gridDx_def]; push_cast; field_simp [hP.ne', Nat.cast_ne_zero.mpr hN.ne']
  rw [fracPartGrid_def, fracPartGrid_def, h2P, Int.floor_add_intCast, Int.cast_add]
  ring

theorem compFracPartGrid_per {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    compFracPartGrid P N (x + 2 * P) = compFracPartGrid P N x := by
  rw [compFracPartGrid_def, compFracPartGrid_def, fracPartGrid_per hP hN]

theorem measurable_fracPartGrid (P : ℝ) (N : ℕ) : Measurable (fracPartGrid P N) :=
  (measurable_id.div_const _).sub
    ((measurable_from_top (f := fun k : ℤ ↦ (k : ℝ))).comp ((measurable_id.div_const _).floor))

theorem measurable_compFracPartGrid (P : ℝ) (N : ℕ) : Measurable (compFracPartGrid P N) :=
  measurable_const.sub (measurable_fracPartGrid P N)

/-- Continuous periodic nonlocal velocity `λ[u](x, t) = (σ_M^P ∗ u(·, t))(x)`
(`main.tex` line 1168). -/
noncomputable def velCont (P : ℝ) (K : ℝ → ℝ) (M : ℕ) (u : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  periodicConv P (cesaroRealKernel K P M) (fun y ↦ u (y, t)) x

theorem velCont_def (P : ℝ) (K : ℝ → ℝ) (M : ℕ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    velCont P K M u x t = periodicConv P (cesaroRealKernel K P M) (fun y ↦ u (y, t)) x := by rfl

theorem velCont_per {P : ℝ} (hP : 0 < P) (K : ℝ → ℝ) (M : ℕ) (u : ℝ × ℝ → ℝ) (x t : ℝ) :
    velCont P K M u (x + 2 * P) t = velCont P K M u x t := by
  simp only [velCont_def, periodicConv_def]
  exact intervalIntegral.integral_congr fun y _ ↦ by
    rw [add_sub_right_comm, cesaroRealKernel_per K hP M (x - y)]

theorem continuous_velCont {P : ℝ} (hP : 0 < P) (K : ℝ → ℝ) (M : ℕ) {u : ℝ × ℝ → ℝ}
    (hu : Continuous u) : Continuous (Function.uncurry (velCont P K M u)) := by
  rw [Metric.continuous_iff]
  rintro ⟨x₀, t₀⟩ ε hε
  let σ := cesaroRealKernel K P M
  have hσ_cont : Continuous σ := continuous_cesaroRealKernel K P M
  let KX : Set ℝ := Icc (x₀ - P - 1) (x₀ + P + 1)
  let KU : Set (ℝ × ℝ) := Icc (-P) P ×ˢ Icc (t₀ - 1) (t₀ + 1)
  have hKX_comp : IsCompact KX := isCompact_Icc
  have hKU_comp : IsCompact KU := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Bσ, hBσ⟩ := hKX_comp.exists_bound_of_continuousOn hσ_cont.continuousOn
  obtain ⟨Bu, hBu⟩ := hKU_comp.exists_bound_of_continuousOn hu.continuousOn
  set Mσ : ℝ := max Bσ 0 + 1
  set Mu : ℝ := max Bu 0 + 1
  have hMσ : 0 < Mσ := by positivity
  have hMu : 0 < Mu := by positivity
  have huc_σ : UniformContinuousOn σ KX :=
    hKX_comp.uniformContinuousOn_of_continuous hσ_cont.continuousOn
  have huc_u : UniformContinuousOn u KU :=
    hKU_comp.uniformContinuousOn_of_continuous hu.continuousOn
  obtain ⟨δ₁, hδ₁, hσ_close⟩ := Metric.uniformContinuousOn_iff.1 huc_σ (ε / (8 * P * Mu))
    (div_pos hε (by positivity))
  obtain ⟨δ₂, hδ₂, hu_close⟩ := Metric.uniformContinuousOn_iff.1 huc_u (ε / (8 * P * Mσ))
    (div_pos hε (by positivity))
  refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁ hδ₂), ?_⟩
  rintro ⟨x, t⟩ hdist
  have hx_d : |x - x₀| < min 1 (min δ₁ δ₂) :=
    (le_max_left _ _ : dist x x₀ ≤ dist (x, t) (x₀, t₀)).trans_lt hdist
  have ht_d : |t - t₀| < min 1 (min δ₁ δ₂) :=
    (le_max_right _ _ : dist t t₀ ≤ dist (x, t) (x₀, t₀)).trans_lt hdist
  have hx_1 : |x - x₀| < 1 := hx_d.trans_le (min_le_left _ _)
  have ht_1 : |t - t₀| < 1 := ht_d.trans_le (min_le_left _ _)
  have hx_δ₁ : |x - x₀| < δ₁ := hx_d.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ht_δ₂ : |t - t₀| < δ₂ := ht_d.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [Real.dist_eq]
  change |velCont P K M u x t - velCont P K M u x₀ t₀| < ε
  simp only [velCont_def, periodicConv_def]
  have hi1 : IntervalIntegrable (fun y ↦ σ (x - y) * u (y, t)) volume (-P) P :=
    ((hσ_cont.comp (continuous_const.sub continuous_id)).mul
      (hu.comp (continuous_id.prodMk continuous_const))).intervalIntegrable (-P) P
  have hi0 : IntervalIntegrable (fun y ↦ σ (x₀ - y) * u (y, t₀)) volume (-P) P :=
    ((hσ_cont.comp (continuous_const.sub continuous_id)).mul
      (hu.comp (continuous_id.prodMk continuous_const))).intervalIntegrable (-P) P
  rw [← intervalIntegral.integral_sub hi1 hi0]
  have hle : |∫ y in (-P)..P, (σ (x - y) * u (y, t) - σ (x₀ - y) * u (y, t₀))| ≤
      ∫ _ in (-P)..P, (ε / (8 * P) + ε / (8 * P)) := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans ?_
    refine intervalIntegral.integral_mono_on (by linarith) (hi1.sub hi0).abs
      intervalIntegrable_const fun y hy ↦ ?_
    have hy_mem : y ∈ Icc (-P) P := ⟨hy.1, hy.2⟩
    have hx_KX : x - y ∈ KX := ⟨by linarith [(abs_lt.1 hx_1).1, hy.2],
      by linarith [(abs_lt.1 hx_1).2, hy.1]⟩
    have hx₀_KX : x₀ - y ∈ KX := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hyt_KU : (y, t) ∈ KU := ⟨hy_mem, ⟨by linarith [(abs_lt.1 ht_1).1],
      by linarith [(abs_lt.1 ht_1).2]⟩⟩
    have hyt₀_KU : (y, t₀) ∈ KU := ⟨hy_mem, ⟨by linarith, by linarith⟩⟩
    have hd_σ : |σ (x - y) - σ (x₀ - y)| < ε / (8 * P * Mu) := by
      refine hσ_close (x - y) hx_KX (x₀ - y) hx₀_KX ?_
      rw [Real.dist_eq, show (x - y) - (x₀ - y) = x - x₀ by ring]; exact hx_δ₁
    have hd_u : |u (y, t) - u (y, t₀)| < ε / (8 * P * Mσ) := by
      refine hu_close (y, t) hyt_KU (y, t₀) hyt₀_KU ?_
      change max (dist y y) (dist t t₀) < δ₂
      simpa [Real.dist_eq] using ht_δ₂
    have hbu_le : |u (y, t)| ≤ Mu := by
      have := (Real.norm_eq_abs _).symm.trans_le (hBu (y, t) hyt_KU)
      linarith [le_max_left Bu 0]
    have hbσ_le : |σ (x₀ - y)| ≤ Mσ := by
      have := (Real.norm_eq_abs _).symm.trans_le (hBσ (x₀ - y) hx₀_KX)
      linarith [le_max_left Bσ 0]
    have hsplit : σ (x - y) * u (y, t) - σ (x₀ - y) * u (y, t₀) =
        (σ (x - y) - σ (x₀ - y)) * u (y, t) + σ (x₀ - y) * (u (y, t) - u (y, t₀)) := by ring
    rw [hsplit]
    calc |(σ (x - y) - σ (x₀ - y)) * u (y, t) + σ (x₀ - y) * (u (y, t) - u (y, t₀))|
        ≤ |(σ (x - y) - σ (x₀ - y)) * u (y, t)| + |σ (x₀ - y) * (u (y, t) - u (y, t₀))| :=
          abs_add_le _ _
      _ = |σ (x - y) - σ (x₀ - y)| * |u (y, t)| + |σ (x₀ - y)| * |u (y, t) - u (y, t₀)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (ε / (8 * P * Mu)) * Mu + Mσ * (ε / (8 * P * Mσ)) := by gcongr
      _ = ε / (8 * P) + ε / (8 * P) := by field_simp [hP.ne', hMu.ne', hMσ.ne']
  rw [intervalIntegral.integral_const, smul_eq_mul, show P - -P = 2 * P by ring] at hle
  calc |∫ y in (-P)..P, (σ (x - y) * u (y, t) - σ (x₀ - y) * u (y, t₀))|
      ≤ 2 * P * (ε / (8 * P) + ε / (8 * P)) := hle
    _ = ε / 2 := by field_simp [hP.ne']; ring
    _ < ε := half_lt_self hε

/-- Upwind velocity approximation error remainder `e_m(x, t)` (`main.tex` lines 1181–1182). -/
noncomputable def schemeRemainder (P T LP : ℝ) (K : ℝ → ℝ) (M N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (uLim : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ :=
  if h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT then
    let k : ℤ := ⌊x / gridDx P N⌋
    let n : ℕ := min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋)
    let hn : n < NT := Nat.lt_of_le_pred h.2.2.2 (Nat.min_le_left _ _)
    let uNext := u ⟨n + 1, Nat.succ_lt_succ hn⟩
    let uCurr := u ⟨n, Nat.lt_succ_of_lt hn⟩
    let a := fracPartGrid P N x
    let b := compFracPartGrid P N x
    let lam1 := discreteVelocity P K M N uNext ((k + 1 : ℤ) : ZMod (2 * N))
    let lam0 := discreteVelocity P K M N uNext (k : ZMod (2 * N))
    let lamC := velCont P K M uLim x t
    a * ((posPart lam1 - posPart lamC) *
          (discreteGrad P N uCurr ((k + 1 : ℤ) : ZMod (2 * N)) + LP) -
        (negPart lam1 - negPart lamC) * (discreteGrad P N uCurr (k : ZMod (2 * N)) + LP)) +
      b * ((posPart lam0 - posPart lamC) * (discreteGrad P N uCurr (k : ZMod (2 * N)) + LP) -
        (negPart lam0 - negPart lamC) *
          (discreteGrad P N uCurr ((k - 1 : ℤ) : ZMod (2 * N)) + LP))
  else 0

theorem schemeRemainder_def (P T LP : ℝ) (K : ℝ → ℝ) (M N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (uLim : ℝ × ℝ → ℝ) (x t : ℝ) :
    schemeRemainder P T LP K M N NT u uLim x t =
      if h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT then
        let k : ℤ := ⌊x / gridDx P N⌋
        let n : ℕ := min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋)
        let hn : n < NT := Nat.lt_of_le_pred h.2.2.2 (Nat.min_le_left _ _)
        let uNext := u ⟨n + 1, Nat.succ_lt_succ hn⟩
        let uCurr := u ⟨n, Nat.lt_succ_of_lt hn⟩
        let a := fracPartGrid P N x
        let b := compFracPartGrid P N x
        let lam1 := discreteVelocity P K M N uNext ((k + 1 : ℤ) : ZMod (2 * N))
        let lam0 := discreteVelocity P K M N uNext (k : ZMod (2 * N))
        let lamC := velCont P K M uLim x t
        a * ((posPart lam1 - posPart lamC) *
              (discreteGrad P N uCurr ((k + 1 : ℤ) : ZMod (2 * N)) + LP) -
            (negPart lam1 - negPart lamC) * (discreteGrad P N uCurr (k : ZMod (2 * N)) + LP)) +
          b * ((posPart lam0 - posPart lamC) *
                (discreteGrad P N uCurr (k : ZMod (2 * N)) + LP) -
            (negPart lam0 - negPart lamC) *
              (discreteGrad P N uCurr ((k - 1 : ℤ) : ZMod (2 * N)) + LP))
      else 0 := by rfl

private lemma floor_add_two_period_sc {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ⌊(x + 2 * P) / gridDx P N⌋ = ⌊x / gridDx P N⌋ + (2 * N : ℤ) := by
  have h2P : (x + 2 * P) / gridDx P N = x / gridDx P N + ((2 * N : ℤ) : ℝ) := by
    rw [gridDx_def]; push_cast; field_simp [hP.ne', Nat.cast_ne_zero.mpr hN.ne']
  rw [h2P, Int.floor_add_intCast]

private lemma intCast_add_two_mul_zmod_sc (N : ℕ) (k : ℤ) :
    ((k + (2 * N : ℤ) : ℤ) : ZMod (2 * N)) = (k : ZMod (2 * N)) := by
  rw [Int.cast_add, show ((2 * N : ℤ) : ZMod (2 * N)) = ((2 * N : ℕ) : ZMod (2 * N)) by
    push_cast; rfl, ZMod.natCast_self, add_zero]

theorem schemeRemainder_per {P T LP : ℝ} (hP : 0 < P) (K : ℝ → ℝ) (M : ℕ) {N NT : ℕ}
    (hN : 0 < N) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (uLim : ℝ × ℝ → ℝ) (x t : ℝ) :
    schemeRemainder P T LP K M N NT u uLim (x + 2 * P) t =
      schemeRemainder P T LP K M N NT u uLim x t := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · have h1 : (((⌊x / gridDx P N⌋ + (2 * N : ℤ)) + 1 : ℤ) : ZMod (2 * N)) =
        ((⌊x / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N)) := by
      rw [show (⌊x / gridDx P N⌋ + (2 * N : ℤ)) + 1 = (⌊x / gridDx P N⌋ + 1) + (2 * N : ℤ) by
        ring, intCast_add_two_mul_zmod_sc]
    have h2 : (((⌊x / gridDx P N⌋ + (2 * N : ℤ)) - 1 : ℤ) : ZMod (2 * N)) =
        ((⌊x / gridDx P N⌋ - 1 : ℤ) : ZMod (2 * N)) := by
      rw [show (⌊x / gridDx P N⌋ + (2 * N : ℤ)) - 1 = (⌊x / gridDx P N⌋ - 1) + (2 * N : ℤ) by
        ring, intCast_add_two_mul_zmod_sc]
    simp only [schemeRemainder_def, dite_eq_left h, floor_add_two_period_sc hP hN x,
      intCast_add_two_mul_zmod_sc, h1, h2, fracPartGrid_per hP hN, compFracPartGrid_per hP hN,
      velCont_per hP]
  · simp only [schemeRemainder_def, dite_eq_right h]

theorem measurable_schemeRemainder (P T LP : ℝ) (K : ℝ → ℝ) (M N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) {uLim : ℝ × ℝ → ℝ} (hu : Continuous uLim) :
    Measurable (Function.uncurry (schemeRemainder P T LP K M N NT u uLim)) := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · let idx : ℝ × ℝ → ℕ :=
      fun p ↦ min (NT - 1) (Int.toNat ⌊min (max p.2 0) T / gridDt T NT⌋)
    have hidx_meas : Measurable idx :=
      (measurable_from_top (f := fun z : ℤ ↦ min (NT - 1) (Int.toNat z))).comp
        ((((measurable_snd.max measurable_const).min measurable_const).div_const _).floor)
    have hfl_meas : Measurable (fun p : ℝ × ℝ ↦ ⌊p.1 / gridDx P N⌋) :=
      (measurable_fst.div_const _).floor
    have hlamC_meas : Measurable (Function.uncurry (velCont P K M uLim)) :=
      (continuous_velCont h.1 K M hu).measurable
    have ha_meas : Measurable (fun p : ℝ × ℝ ↦ fracPartGrid P N p.1) :=
      (measurable_fracPartGrid P N).comp measurable_fst
    have hb_meas : Measurable (fun p : ℝ × ℝ ↦ compFracPartGrid P N p.1) :=
      (measurable_compFracPartGrid P N).comp measurable_fst
    let term : Fin NT → ℝ × ℝ → ℝ := fun m p ↦
      let k : ℤ := ⌊p.1 / gridDx P N⌋
      let uNext := u m.succ
      let uCurr := u m.castSucc
      let lam1 := discreteVelocity P K M N uNext ((k + 1 : ℤ) : ZMod (2 * N))
      let lam0 := discreteVelocity P K M N uNext (k : ZMod (2 * N))
      let lamC := velCont P K M uLim p.1 p.2
      fracPartGrid P N p.1 * ((posPart lam1 - posPart lamC) *
            (discreteGrad P N uCurr ((k + 1 : ℤ) : ZMod (2 * N)) + LP) -
          (negPart lam1 - negPart lamC) * (discreteGrad P N uCurr (k : ZMod (2 * N)) + LP)) +
        compFracPartGrid P N p.1 * ((posPart lam0 - posPart lamC) *
              (discreteGrad P N uCurr (k : ZMod (2 * N)) + LP) -
          (negPart lam0 - negPart lamC) *
            (discreteGrad P N uCurr ((k - 1 : ℤ) : ZMod (2 * N)) + LP))
    have heq : Function.uncurry (schemeRemainder P T LP K M N NT u uLim) = fun p : ℝ × ℝ ↦
        ∑ m : Fin NT, if idx p = m.1 then term m p else 0 := by
      ext ⟨x, t⟩
      simp only [Function.uncurry_apply_pair, schemeRemainder_def, dite_eq_left h]
      let m₀ : Fin NT := ⟨idx (x, t), Nat.lt_of_le_pred h.2.2.2 (Nat.min_le_left _ _)⟩
      rw [Fintype.sum_eq_single m₀ fun m hm ↦ ite_eq_right_iff.mpr fun h1 ↦
        (hm (Fin.ext h1.symm)).elim, ite_eq_left_iff.mpr fun h1 ↦ (h1 rfl).elim]
      rfl
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun m _ ↦
      Measurable.ite (hidx_meas (measurableSet_singleton m.1)) ?_ measurable_const
    have hpos_meas : Measurable posPart := by
      have h : posPart = fun y : ℝ ↦ max y 0 := funext posPart_eq_max
      rw [h]; exact (continuous_id.max continuous_const).measurable
    have hneg_meas : Measurable negPart := by
      have h : negPart = fun y : ℝ ↦ max (-y) 0 := funext negPart_eq_max
      rw [h]; exact (continuous_id.neg.max continuous_const).measurable
    have hposC : Measurable (fun p : ℝ × ℝ ↦ posPart (velCont P K M uLim p.1 p.2)) :=
      hpos_meas.comp hlamC_meas
    have hnegC : Measurable (fun p : ℝ × ℝ ↦ negPart (velCont P K M uLim p.1 p.2)) :=
      hneg_meas.comp hlamC_meas
    have hlam1_m : Measurable (fun p : ℝ × ℝ ↦
        discreteVelocity P K M N (u m.succ) ((⌊p.1 / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N))) :=
      (measurable_from_top (f := fun k : ℤ ↦
        discreteVelocity P K M N (u m.succ) ((k + 1 : ℤ) : ZMod (2 * N)))).comp hfl_meas
    have hlam0_m : Measurable (fun p : ℝ × ℝ ↦
        discreteVelocity P K M N (u m.succ) (⌊p.1 / gridDx P N⌋ : ZMod (2 * N))) :=
      (measurable_from_top (f := fun k : ℤ ↦
        discreteVelocity P K M N (u m.succ) (k : ZMod (2 * N)))).comp hfl_meas
    have hθ1_m : Measurable (fun p : ℝ × ℝ ↦
        discreteGrad P N (u m.castSucc) ((⌊p.1 / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N)) + LP) :=
      (measurable_from_top (f := fun k : ℤ ↦
        discreteGrad P N (u m.castSucc) ((k + 1 : ℤ) : ZMod (2 * N)) + LP)).comp hfl_meas
    have hθ0_m : Measurable (fun p : ℝ × ℝ ↦
        discreteGrad P N (u m.castSucc) (⌊p.1 / gridDx P N⌋ : ZMod (2 * N)) + LP) :=
      (measurable_from_top (f := fun k : ℤ ↦
        discreteGrad P N (u m.castSucc) (k : ZMod (2 * N)) + LP)).comp hfl_meas
    have hθm1_m : Measurable (fun p : ℝ × ℝ ↦
        discreteGrad P N (u m.castSucc) ((⌊p.1 / gridDx P N⌋ - 1 : ℤ) : ZMod (2 * N)) + LP) :=
      (measurable_from_top (f := fun k : ℤ ↦
        discreteGrad P N (u m.castSucc) ((k - 1 : ℤ) : ZMod (2 * N)) + LP)).comp hfl_meas
    have hpos1 : Measurable (fun p : ℝ × ℝ ↦
        posPart (discreteVelocity P K M N (u m.succ)
          ((⌊p.1 / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N)))) :=
      hpos_meas.comp hlam1_m
    have hneg1 : Measurable (fun p : ℝ × ℝ ↦
        negPart (discreteVelocity P K M N (u m.succ)
          ((⌊p.1 / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N)))) :=
      hneg_meas.comp hlam1_m
    have hpos0 : Measurable (fun p : ℝ × ℝ ↦
        posPart (discreteVelocity P K M N (u m.succ) (⌊p.1 / gridDx P N⌋ : ZMod (2 * N)))) :=
      hpos_meas.comp hlam0_m
    have hneg0 : Measurable (fun p : ℝ × ℝ ↦
        negPart (discreteVelocity P K M N (u m.succ) (⌊p.1 / gridDx P N⌋ : ZMod (2 * N)))) :=
      hneg_meas.comp hlam0_m
    exact (ha_meas.mul (((hpos1.sub hposC).mul hθ1_m).sub ((hneg1.sub hnegC).mul hθ0_m))).add
      (hb_meas.mul (((hpos0.sub hposC).mul hθ0_m).sub ((hneg0.sub hnegC).mul hθm1_m)))
  · rw [show Function.uncurry (schemeRemainder P T LP K M N NT u uLim) = 0 by
      ext ⟨x, t⟩; simp [schemeRemainder_def, h]]
    exact measurable_const

/-- Exact space-time upwind identity `\label{decompo.conv}` (`main.tex` lines 1245–1246). -/
theorem q1ExtDt_sub_schemeRemainder_eq {P T LP : ℝ} {K : ℝ → ℝ} {M N NT : ℕ}
    (hP : 0 < P) (hT : 0 < T) (hN : 0 < N) (hNT : 0 < NT)
    {u : Fin (NT + 1) → ZMod (2 * N) → ℝ}
    (hstep : ∀ n : Fin NT, schemeStepEq T P LP K M N NT (u n.castSucc) (u n.succ))
    (uLim : ℝ × ℝ → ℝ) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    q1ExtDt P T N NT u x t - schemeRemainder P T LP K M N NT u uLim x t =
      posPart (velCont P K M uLim x t) *
          (fracPartGrid P N x * (thetaPW P T N NT u (x + gridDx P N) t + LP) +
            compFracPartGrid P N x * (thetaPW P T N NT u x t + LP)) -
        negPart (velCont P K M uLim x t) *
          (fracPartGrid P N x * (thetaPW P T N NT u x t + LP) +
            compFracPartGrid P N x * (thetaPW P T N NT u (x - gridDx P N) t + LP)) := by
  have hcond : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT := ⟨hP, hT, hN, hNT⟩
  have hdx := gridDx_pos hP hN
  set k : ℤ := ⌊x / gridDx P N⌋
  set n : ℕ := min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋)
  obtain ⟨hn_lt, ht_cell⟩ := time_idx_of_Ioo hT hNT ht
  have hx_cell : x ∈ Icc ((k : ℝ) * gridDx P N) (((k : ℝ) + 1) * gridDx P N) :=
    ⟨(le_div_iff₀ hdx).1 (Int.floor_le _), ((div_lt_iff₀ hdx).1 (Int.lt_floor_add_one _)).le⟩
  have hqdt := q1ExtDt_cell_eq hP hT hN hNT u hn_lt hx_cell ht_cell
  have hrx : (x - (k : ℝ) * gridDx P N) / gridDx P N = fracPartGrid P N x := by
    rw [fracPartGrid_def]; dsimp only [k]; field_simp [hdx.ne']
  have h1rx : 1 - fracPartGrid P N x = compFracPartGrid P N x :=
    (compFracPartGrid_def P N x).symm
  rw [hrx, h1rx] at hqdt
  have hslope1 := discreteTimeSlope_eq_of_schemeStep ⟨n, hn_lt⟩ (hstep ⟨n, hn_lt⟩)
    ((k + 1 : ℤ) : ZMod (2 * N))
  have hslope0 := discreteTimeSlope_eq_of_schemeStep ⟨n, hn_lt⟩ (hstep ⟨n, hn_lt⟩)
    (k : ZMod (2 * N))
  have hk_add_sub : (((k + 1 : ℤ) : ZMod (2 * N)) - 1) = (k : ZMod (2 * N)) := by
    push_cast; ring
  have hk_sub_one : ((k : ZMod (2 * N)) - 1) = ((k - 1 : ℤ) : ZMod (2 * N)) := by
    push_cast; ring
  rw [hk_add_sub] at hslope1
  rw [hk_sub_one] at hslope0
  have hfl_add : ⌊(x + gridDx P N) / gridDx P N⌋ = k + 1 := by
    rw [add_div, div_self hdx.ne', Int.floor_add_one]
  have hfl_sub : ⌊(x - gridDx P N) / gridDx P N⌋ = k - 1 := by
    rw [sub_div, div_self hdx.ne', Int.floor_sub_one]
  have hth_p : thetaPW P T N NT u (x + gridDx P N) t =
      discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn_lt⟩) ((k + 1 : ℤ) : ZMod (2 * N)) := by
    rw [thetaPW_def, dite_eq_left hcond]; dsimp only; rw [hfl_add]
  have hth_0 : thetaPW P T N NT u x t =
      discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn_lt⟩) (k : ZMod (2 * N)) := by
    rw [thetaPW_def, dite_eq_left hcond]
  have hth_m : thetaPW P T N NT u (x - gridDx P N) t =
      discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn_lt⟩) ((k - 1 : ℤ) : ZMod (2 * N)) := by
    rw [thetaPW_def, dite_eq_left hcond]; dsimp only; rw [hfl_sub]
  rw [hqdt, hslope1, hslope0, hth_p, hth_0, hth_m, schemeRemainder_def, dite_eq_left hcond]
  dsimp only [Fin.castSucc_mk, Fin.succ_mk]
  ring

/-! ### Uniform Velocity Error (`J_6 + J_7 + J_8`) and Vanishing Remainder Integral -/

private lemma gridPoint_intCast_periodic_sc {P : ℝ} (hP : 0 < P) {N : ℕ} (hN : 0 < N)
    {u₀ : ℝ → ℝ} (hu_per : ∀ x, u₀ (x + 2 * P) = u₀ x) (k : ℤ) :
    u₀ (gridPoint P N (k : ZMod (2 * N))) = u₀ ((k : ℝ) * gridDx P N) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  have hmod_val : ((k : ZMod (2 * N)).val : ℤ) = k % (2 * N : ℕ) := ZMod.val_intCast k
  have hdiv : ((2 * N : ℕ) : ℤ) * (k / (2 * N : ℕ)) + k % (2 * N : ℕ) = k :=
    Int.mul_ediv_add_emod k (2 * N : ℕ)
  have hk_eq : (k : ℝ) = ((k / (2 * N : ℕ) : ℤ) : ℝ) * (2 * N : ℝ) +
      ((k : ZMod (2 * N)).val : ℝ) := by
    have h1 : (k : ℝ) = ((2 * N : ℕ) : ℝ) * ((k / (2 * N : ℕ) : ℤ) : ℝ) +
        ((k % (2 * N : ℕ) : ℤ) : ℝ) := by exact_mod_cast hdiv.symm
    rw [h1, ← hmod_val, Int.cast_natCast, mul_comm ((2 * N : ℕ) : ℝ)]
    push_cast; rfl
  have hgrid : (k : ℝ) * gridDx P N =
      gridPoint P N (k : ZMod (2 * N)) + ((k / (2 * N : ℕ) : ℤ) : ℝ) * (2 * P) := by
    rw [hk_eq, add_mul, gridPoint_def, gridDx_def]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have heq2P : (2 * (N : ℝ)) * (P / N) = 2 * P := by field_simp [hN_ne]
    rw [mul_assoc, heq2P]; ring
  rw [hgrid]
  exact (Function.Periodic.int_mul hu_per (k / (2 * N : ℕ))
    (gridPoint P N (k : ZMod (2 * N)))).symm

private lemma q1Ext_intCast_gridTime {P T : ℝ} (hP : 0 < P) (hT : 0 < T) {N NT : ℕ}
    (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    (m : ℤ) (n : Fin (NT + 1)) :
    q1Ext P T N NT u ((m : ℝ) * gridDx P N) ((n.1 : ℝ) * gridDt T NT) =
      u n (m : ZMod (2 * N)) := by
  rw [← gridPoint_intCast_periodic_sc hP hN
      (u₀ := fun x ↦ q1Ext P T N NT u x ((n.1 : ℝ) * gridDt T NT))
      (fun z ↦ q1Ext_per hP hN u z _) m,
    ← gridTime_def, q1Ext_gridPoint hP hT hN hNT]

private lemma velCont_eq_integral_zero_two_mul_P {P : ℝ} (hP : 0 < P) (K : ℝ → ℝ) (M : ℕ)
    {uLim : ℝ × ℝ → ℝ} (hu_per : ∀ x t, uLim (x + 2 * P, t) = uLim (x, t)) (x t : ℝ) :
    velCont P K M uLim x t =
      ∫ z in (0 : ℝ)..(2 * P), cesaroRealKernel K P M z * uLim (x - z, t) := by
  let h : ℝ → ℝ := fun z ↦ cesaroRealKernel K P M z * uLim (x - z, t)
  have hh_per : Function.Periodic h (2 * P) := fun z ↦ by
    dsimp only [h]
    rw [cesaroRealKernel_per K hP M z]
    have hx_sub : x - (z + 2 * P) + 2 * P = x - z := by ring
    have hu_eq : uLim (x - (z + 2 * P), t) = uLim (x - z, t) := by
      have hp := hu_per (x - (z + 2 * P)) t
      rw [hx_sub] at hp
      exact hp.symm
    rw [hu_eq]
  rw [velCont_def, periodicConv_def]
  have hcomp : ∫ y in (-P)..P, cesaroRealKernel K P M (x - y) * uLim (y, t) =
      ∫ z in (x - P)..(x + P), h z := by
    have hs := intervalIntegral.integral_comp_sub_left (fun z ↦ h z) x (a := -P) (b := P)
    simpa only [h, sub_sub_cancel, sub_neg_eq_add, add_comm (-P) x] using hs
  rw [hcomp, show x + P = (x - P) + 2 * P by ring, hh_per.intervalIntegral_add_eq (x - P) 0,
    zero_add]

/-- Deterministic uniform velocity approximation bound (`J_6 + J_7 + J_8`, `main.tex` lines
1189–1224): applies uniformly to both `i = ⌊x / Δx⌋` and `i = ⌊x / Δx⌋ + 1`. -/
theorem abs_discreteVelocity_sub_velCont_le
    {P T α C_mod : ℝ} (hP : 0 < P) (hT : 0 < T)
    {K : ℝ → ℝ} (hK : IsKernelH2 K) {M N NT : ℕ} (hM : 0 < M) (hN : 0 < N) (hNT : 0 < NT)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) (hu_linf : ∀ n i, |u n i| ≤ α)
    {uLim : ℝ × ℝ → ℝ} (hu_cont : Continuous uLim)
    (hu_per : ∀ x t, uLim (x + 2 * P, t) = uLim (x, t))
    (hu_mod : ∀ x₁ x₂ t₁ t₂, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      |q1Ext P T N NT u x₂ t₂ - q1Ext P T N NT u x₁ t₁| ≤
        6 * C_mod * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|))
    (hC_nn : 0 ≤ C_mod) {δu : ℝ} (hu_unif : ∀ p, |q1Ext P T N NT u p.1 p.2 - uLim p| ≤ δu)
    {x t : ℝ} (ht : t ∈ Ioo 0 T) {i : ℤ} (hix : |(i : ℝ) * gridDx P N - x| ≤ gridDx P N) :
    let n : ℕ := min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋)
    let hn : n < NT := Nat.lt_of_le_pred hNT (Nat.min_le_left _ _)
    |discreteVelocity P K M N (u ⟨n + 1, Nat.succ_lt_succ hn⟩) (i : ZMod (2 * N)) -
        velCont P K M uLim x t| ≤
      5 * α * l1NormReal K * fejerDerivBound P M * gridDx P N +
      5 * l1NormReal K * (6 * C_mod * (logModulus (2 * gridDx P N) + logModulus (gridDt T NT))) +
      5 * l1NormReal K * δu := by
  intro n hn
  have hdx := gridDx_pos hP hN
  have hdt := gridDt_pos hT hNT
  have hα : 0 ≤ α := (abs_nonneg _).trans (hu_linf 0 0)
  have hK_nn := l1NormReal_nonneg K
  have hδu : 0 ≤ δu := (abs_nonneg _).trans (hu_unif (0, 0))
  obtain ⟨_, ht_cell⟩ := time_idx_of_Ioo hT hNT ht
  have ht1_mem : ((n + 1 : ℕ) : ℝ) * gridDt T NT ∈ Icc 0 T := by
    have hmul : (NT : ℝ) * gridDt T NT = T := by
      rw [gridDt_def]; field_simp [Nat.cast_ne_zero.mpr hNT.ne']
    exact ⟨by positivity, (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hn : ((n + 1 : ℕ) : ℝ) ≤ NT) hdt.le).trans_eq hmul⟩
  have htn_dist : |((n + 1 : ℕ) : ℝ) * gridDt T NT - t| ≤ gridDt T NT := by
    change (n : ℝ) * gridDt T NT ≤ t ∧ t < ((n : ℝ) + 1) * gridDt T NT at ht_cell
    push_cast
    rw [abs_le]
    exact ⟨by linarith [ht_cell.1], by linarith [ht_cell.2]⟩
  have hdx2P : (2 * N : ℝ) * gridDx P N = 2 * P := by
    rw [gridDx_def]; field_simp [Nat.cast_ne_zero.mpr hN.ne']
  rw [velCont_eq_integral_zero_two_mul_P hP K M hu_per x t]
  have hvel_eq : discreteVelocity P K M N (u ⟨n + 1, Nat.succ_lt_succ hn⟩) (i : ZMod (2 * N)) =
      ∑ j ∈ Finset.range (2 * N),
        ∫ _ in ((j : ℝ) * gridDx P N)..(((j + 1 : ℕ) : ℝ) * gridDx P N),
          cesaroRealKernel K P M ((j : ℝ) * gridDx P N) *
            q1Ext P T N NT u ((i : ℝ) * gridDx P N - (j : ℝ) * gridDx P N)
              (((n + 1 : ℕ) : ℝ) * gridDt T NT) := by
    rw [discreteVelocity_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsub_len : ((j + 1 : ℕ) : ℝ) * gridDx P N - (j : ℝ) * gridDx P N = gridDx P N := by
      push_cast; ring
    rw [intervalIntegral.integral_const, smul_eq_mul, hsub_len, sigmaGrid_def,
      gridPoint_coe_natCast P hj]
    have hq_eq : q1Ext P T N NT u ((i : ℝ) * gridDx P N - (j : ℝ) * gridDx P N)
          (((n + 1 : ℕ) : ℝ) * gridDt T NT) =
        u ⟨n + 1, Nat.succ_lt_succ hn⟩ ((i : ZMod (2 * N)) - (j : ZMod (2 * N))) := by
      have harg : (i : ℝ) * gridDx P N - (j : ℝ) * gridDx P N =
          ((i - (j : ℤ) : ℤ) : ℝ) * gridDx P N := by push_cast; ring
      rw [harg, q1Ext_intCast_gridTime hP hT hN hNT u (i - (j : ℤ))
        ⟨n + 1, Nat.succ_lt_succ hn⟩]
      push_cast; rfl
    rw [hq_eq, mul_assoc]
  have hh_int : ∀ a b : ℝ,
      IntervalIntegrable (fun z ↦ cesaroRealKernel K P M z * uLim (x - z, t)) volume a b :=
    fun a b ↦ ((continuous_cesaroRealKernel K P M).mul
      (hu_cont.comp ((continuous_const.sub continuous_id).prodMk continuous_const))
      ).intervalIntegrable a b
  have hvel_split : ∫ z in (0 : ℝ)..(2 * P), cesaroRealKernel K P M z * uLim (x - z, t) =
      ∑ j ∈ Finset.range (2 * N),
        ∫ z in ((j : ℝ) * gridDx P N)..(((j + 1 : ℕ) : ℝ) * gridDx P N),
          cesaroRealKernel K P M z * uLim (x - z, t) := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := 2 * N)
      (f := fun z ↦ cesaroRealKernel K P M z * uLim (x - z, t))
      (a := fun j : ℕ ↦ (j : ℝ) * gridDx P N) (fun k _ ↦ hh_int _ _)
    simp only [Nat.cast_zero, zero_mul, Nat.cast_mul, Nat.cast_ofNat] at hsum
    rw [hdx2P] at hsum
    exact hsum.symm
  rw [hvel_eq, hvel_split, ← Finset.sum_sub_distrib]
  let J6 := fun j : ℕ ↦ ∫ z in ((j : ℝ) * gridDx P N)..(((j + 1 : ℕ) : ℝ) * gridDx P N),
    |cesaroRealKernel K P M ((j : ℝ) * gridDx P N) - cesaroRealKernel K P M z| * α
  let J7 := fun j : ℕ ↦ ∫ z in ((j : ℝ) * gridDx P N)..(((j + 1 : ℕ) : ℝ) * gridDx P N),
    |cesaroRealKernel K P M z| *
      (6 * C_mod * (logModulus (2 * gridDx P N) + logModulus (gridDt T NT)))
  let J8 := fun j : ℕ ↦ ∫ z in ((j : ℝ) * gridDx P N)..(((j + 1 : ℕ) : ℝ) * gridDx P N),
    |cesaroRealKernel K P M z| * δu
  have hcell : ∀ j ∈ Finset.range (2 * N),
      |(∫ _ in ((j : ℝ) * gridDx P N)..(((j + 1 : ℕ) : ℝ) * gridDx P N),
          cesaroRealKernel K P M ((j : ℝ) * gridDx P N) *
            q1Ext P T N NT u ((i : ℝ) * gridDx P N - (j : ℝ) * gridDx P N)
              (((n + 1 : ℕ) : ℝ) * gridDt T NT)) -
        (∫ z in ((j : ℝ) * gridDx P N)..(((j + 1 : ℕ) : ℝ) * gridDx P N),
          cesaroRealKernel K P M z * uLim (x - z, t))| ≤
      J6 j + J7 j + J8 j := fun j _ ↦ by
    set xj : ℝ := (j : ℝ) * gridDx P N
    set xj1 : ℝ := ((j + 1 : ℕ) : ℝ) * gridDx P N
    have hxj_le : xj ≤ xj1 := by
      dsimp only [xj, xj1]; push_cast; linarith
    have hiL : IntervalIntegrable (fun _ ↦ cesaroRealKernel K P M xj *
        q1Ext P T N NT u ((i : ℝ) * gridDx P N - xj) (((n + 1 : ℕ) : ℝ) * gridDt T NT))
        volume xj xj1 := intervalIntegrable_const
    have hiR : IntervalIntegrable (fun z ↦ cesaroRealKernel K P M z * uLim (x - z, t))
        volume xj xj1 := hh_int xj xj1
    rw [← intervalIntegral.integral_sub hiL hiR]
    refine (intervalIntegral.abs_integral_le_integral_abs hxj_le).trans ?_
    have hi_J6 : IntervalIntegrable (fun z ↦ |cesaroRealKernel K P M xj -
        cesaroRealKernel K P M z| * α) volume xj xj1 :=
      (((continuous_const.sub (continuous_cesaroRealKernel K P M)).abs).mul
        continuous_const).intervalIntegrable xj xj1
    have hi_J7 : IntervalIntegrable (fun z ↦ |cesaroRealKernel K P M z| *
        (6 * C_mod * (logModulus (2 * gridDx P N) + logModulus (gridDt T NT)))) volume xj xj1 :=
      ((continuous_cesaroRealKernel K P M).abs.mul continuous_const).intervalIntegrable xj xj1
    have hi_J8 : IntervalIntegrable (fun z ↦ |cesaroRealKernel K P M z| * δu) volume xj xj1 :=
      ((continuous_cesaroRealKernel K P M).abs.mul continuous_const).intervalIntegrable xj xj1
    have hmono := intervalIntegral.integral_mono_on hxj_le (hiL.sub hiR).abs
      ((hi_J6.add hi_J7).add hi_J8) fun z hz ↦ by
      have hz_dist : |z - xj| ≤ gridDx P N := by
        rw [abs_le]; constructor
        · linarith [hz.1]
        · dsimp only [xj, xj1] at hz ⊢; push_cast at hz; linarith [hz.2]
      have hq_linf : |q1Ext P T N NT u ((i : ℝ) * gridDx P N - xj)
          (((n + 1 : ℕ) : ℝ) * gridDt T NT)| ≤ α :=
        abs_q1Ext_le P T N NT u hu_linf _ _
      have hx_diff : |((i : ℝ) * gridDx P N - xj) - (x - z)| ≤ 2 * gridDx P N := by
        rw [show ((i : ℝ) * gridDx P N - xj) - (x - z) =
          ((i : ℝ) * gridDx P N - x) + (z - xj) by ring]
        exact (abs_add_le _ _).trans (by linarith)
      have hq_mod := hu_mod (x - z) ((i : ℝ) * gridDx P N - xj) t
        (((n + 1 : ℕ) : ℝ) * gridDt T NT) (Ioo_subset_Icc_self ht) ht1_mem
      have hm_x : logModulus |((i : ℝ) * gridDx P N - xj) - (x - z)| ≤
          logModulus (2 * gridDx P N) := monotone_logModulus hx_diff
      have hm_t : logModulus |(((n + 1 : ℕ) : ℝ) * gridDt T NT) - t| ≤
          logModulus (gridDt T NT) := monotone_logModulus htn_dist
      have hq_mod' : |q1Ext P T N NT u ((i : ℝ) * gridDx P N - xj)
            (((n + 1 : ℕ) : ℝ) * gridDt T NT) - q1Ext P T N NT u (x - z) t| ≤
          6 * C_mod * (logModulus (2 * gridDx P N) + logModulus (gridDt T NT)) := by
        refine hq_mod.trans ?_; gcongr
      have hq_u : |q1Ext P T N NT u (x - z) t - uLim (x - z, t)| ≤ δu := hu_unif (x - z, t)
      let q_d := q1Ext P T N NT u ((i : ℝ) * gridDx P N - xj)
        (((n + 1 : ℕ) : ℝ) * gridDt T NT)
      let q_c := q1Ext P T N NT u (x - z) t
      have htri : |cesaroRealKernel K P M xj * q_d - cesaroRealKernel K P M z * uLim (x - z, t)| ≤
          |cesaroRealKernel K P M xj - cesaroRealKernel K P M z| * α +
          |cesaroRealKernel K P M z| *
            (6 * C_mod * (logModulus (2 * gridDx P N) + logModulus (gridDt T NT))) +
          |cesaroRealKernel K P M z| * δu := by
        have hsp : cesaroRealKernel K P M xj * q_d - cesaroRealKernel K P M z * uLim (x - z, t) =
            (cesaroRealKernel K P M xj - cesaroRealKernel K P M z) * q_d +
              cesaroRealKernel K P M z * (q_d - q_c) +
              cesaroRealKernel K P M z * (q_c - uLim (x - z, t)) := by ring
        rw [hsp]
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
        gcongr
      exact htri
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_add (hi_J6.add hi_J7) hi_J8,
      intervalIntegral.integral_add hi_J6 hi_J7]
  have hsum_abs_K : ∑ j ∈ Finset.range (2 * N),
      ∫ z in ((j : ℝ) * gridDx P N)..(((j + 1 : ℕ) : ℝ) * gridDx P N),
        |cesaroRealKernel K P M z| ≤ 5 * l1NormReal K := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (n := 2 * N)
      (f := fun z ↦ |cesaroRealKernel K P M z|) (a := fun j : ℕ ↦ (j : ℝ) * gridDx P N)
      fun k _ ↦ (continuous_cesaroRealKernel K P M).abs.intervalIntegrable (μ := volume) _ _
    simp only [Nat.cast_zero, zero_mul, Nat.cast_mul, Nat.cast_ofNat] at hadj
    rw [hdx2P] at hadj
    rw [hadj]
    have hper : Function.Periodic (fun z ↦ |cesaroRealKernel K P M z|) (2 * P) := fun z ↦ by
      dsimp only; rw [cesaroRealKernel_per K hP M z]
    rw [← zero_add (2 * P), hper.intervalIntegral_add_eq 0 (-P), show -P + 2 * P = P by ring,
      intervalIntegral.integral_of_le (by linarith), ← setIntegral_congr_set Ico_ae_eq_Ioc]
    exact integral_abs_cesaroRealKernel_le hK.integrable hP hM
  have hsum_J6 : ∑ j ∈ Finset.range (2 * N), J6 j ≤
      5 * α * l1NormReal K * fejerDerivBound P M * gridDx P N := by
    have hterm_J6 : ∀ j ∈ Finset.range (2 * N), J6 j ≤
        (2 * P)⁻¹ * (5 * l1NormReal K) * fejerDerivBound P M * gridDx P N * α * gridDx P N :=
      fun j _ ↦ by
        dsimp only [J6]
        set xj := (j : ℝ) * gridDx P N
        set xj1 := ((j + 1 : ℕ) : ℝ) * gridDx P N
        have hxj_le : xj ≤ xj1 := by dsimp only [xj, xj1]; push_cast; linarith
        have hiL : IntervalIntegrable (fun z ↦ |cesaroRealKernel K P M xj -
            cesaroRealKernel K P M z| * α) volume xj xj1 :=
          (((continuous_const.sub (continuous_cesaroRealKernel K P M)).abs).mul
            continuous_const).intervalIntegrable xj xj1
        set c : ℝ := (2 * P)⁻¹ * (5 * l1NormReal K) * fejerDerivBound P M * gridDx P N * α
        have hmono : ∫ z in xj..xj1, |cesaroRealKernel K P M xj - cesaroRealKernel K P M z| * α ≤
            ∫ _ in xj..xj1, c := by
          refine intervalIntegral.integral_mono_on hxj_le hiL intervalIntegrable_const
            fun z hz ↦ ?_
          have hz_dist : |xj - z| ≤ gridDx P N := by
            rw [abs_le]; dsimp only [xj, xj1] at hz; push_cast at hz
            exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
          have hfe_nn := fejerDerivBound_nonneg hP.le M
          have hlip := (abs_cesaroRealKernel_sub_le hK.integrable hP hM xj z).trans
            (mul_le_mul_of_nonneg_left hz_dist (by positivity))
          exact mul_le_mul_of_nonneg_right hlip hα
        refine hmono.trans_eq ?_
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show xj1 - xj = gridDx P N by dsimp only [xj, xj1]; push_cast; ring]
        dsimp only [c]; ring
    refine (Finset.sum_le_sum hterm_J6).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    have h1 : (2 * (N : ℝ)) * ((2 * P)⁻¹ * (5 * l1NormReal K) * fejerDerivBound P M *
        gridDx P N * α * gridDx P N) =
        5 * α * l1NormReal K * fejerDerivBound P M * gridDx P N := by
      have heq : (2 * (N : ℝ)) * gridDx P N = 2 * P := hdx2P
      calc (2 * (N : ℝ)) * ((2 * P)⁻¹ * (5 * l1NormReal K) * fejerDerivBound P M *
            gridDx P N * α * gridDx P N)
          = ((2 * P)⁻¹ * ((2 * (N : ℝ)) * gridDx P N)) *
              (5 * α * l1NormReal K * fejerDerivBound P M * gridDx P N) := by ring
        _ = ((2 * P)⁻¹ * (2 * P)) *
              (5 * α * l1NormReal K * fejerDerivBound P M * gridDx P N) := by rw [heq]
        _ = 5 * α * l1NormReal K * fejerDerivBound P M * gridDx P N := by
            rw [inv_mul_cancel₀ (by linarith), one_mul]
    exact h1.le
  have hsum_J7 : ∑ j ∈ Finset.range (2 * N), J7 j ≤
      5 * l1NormReal K *
        (6 * C_mod * (logModulus (2 * gridDx P N) + logModulus (gridDt T NT))) := by
    simp only [J7, intervalIntegral.integral_mul_const, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsum_abs_K
      (mul_nonneg (mul_nonneg (by norm_num) hC_nn)
        (add_nonneg (logModulus_nonneg _) (logModulus_nonneg _)))
  have hsum_J8 : ∑ j ∈ Finset.range (2 * N), J8 j ≤ 5 * l1NormReal K * δu := by
    simp only [J8, intervalIntegral.integral_mul_const, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hsum_abs_K hδu
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans ?_)
  simp only [Finset.sum_add_distrib]
  linarith

private lemma tendsto_sup_discreteVelocity_sub_velCont
    {P T α C_mod : ℝ} (hP : 0 < P) (hT : 0 < T) {K : ℝ → ℝ} (hK : IsKernelH2 K) {M : ℕ}
    (hM : 0 < M) {N NT : ℕ → ℕ} (hN : ∀ k, 0 < N k) (hNT : ∀ k, 0 < NT k)
    (hdx_tend : Tendsto (fun k ↦ gridDx P (N k)) atTop (𝓝 0))
    (hdt_tend : Tendsto (fun k ↦ gridDt T (NT k)) atTop (𝓝 0))
    (uSeq : ∀ k, Fin (NT k + 1) → ZMod (2 * N k) → ℝ)
    (hu_linf : ∀ k n i, |uSeq k n i| ≤ α)
    {uLim : ℝ × ℝ → ℝ} (hu_cont : Continuous uLim)
    (hu_per : ∀ x t, uLim (x + 2 * P, t) = uLim (x, t))
    (hu_mod : ∀ k x₁ x₂ t₁ t₂, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      |q1Ext P T (N k) (NT k) (uSeq k) x₂ t₂ - q1Ext P T (N k) (NT k) (uSeq k) x₁ t₁| ≤
        6 * C_mod * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|))
    (hC_nn : 0 ≤ C_mod)
    (hu_unif : TendstoUniformly
      (fun k (p : ℝ × ℝ) ↦ q1Ext P T (N k) (NT k) (uSeq k) p.1 p.2) uLim atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ (x : ℝ) {t : ℝ}, t ∈ Ioo 0 T →
      let m : ℤ := ⌊x / gridDx P (N k)⌋
      let n : ℕ := min (NT k - 1) (Int.toNat ⌊min (max t 0) T / gridDt T (NT k)⌋)
      let hn : n < NT k := Nat.lt_of_le_pred (hNT k) (Nat.min_le_left _ _)
      |discreteVelocity P K M (N k) (uSeq k ⟨n + 1, Nat.succ_lt_succ hn⟩) (m : ZMod (2 * N k)) -
          velCont P K M uLim x t| < ε ∧
      |discreteVelocity P K M (N k) (uSeq k ⟨n + 1, Nat.succ_lt_succ hn⟩)
          ((m + 1 : ℤ) : ZMod (2 * N k)) - velCont P K M uLim x t| < ε := by
  have hK_nn := l1NormReal_nonneg K
  have hα_nn : 0 ≤ α := (abs_nonneg _).trans (hu_linf 0 0 0)
  have hfej_nn := fejerDerivBound_nonneg hP.le M
  have h1_tend : Tendsto (fun k ↦ 5 * α * l1NormReal K * fejerDerivBound P M * gridDx P (N k))
      atTop (𝓝 0) := by
    simpa using hdx_tend.const_mul (5 * α * l1NormReal K * fejerDerivBound P M)
  have h2_tend : Tendsto (fun k ↦ 5 * l1NormReal K *
      (6 * C_mod * (logModulus (2 * gridDx P (N k)) + logModulus (gridDt T (NT k)))))
      atTop (𝓝 0) := by
    have hlog_x : Tendsto (fun k ↦ logModulus (2 * gridDx P (N k))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ 2 * gridDx P (N k)) atTop (𝓝 0) := by
        simpa using hdx_tend.const_mul 2
      have h2 := (continuous_logModulus.tendsto 0).comp h1
      rwa [logModulus_zero] at h2
    have hlog_t : Tendsto (fun k ↦ logModulus (gridDt T (NT k))) atTop (𝓝 0) := by
      have h2 := (continuous_logModulus.tendsto 0).comp hdt_tend
      rwa [logModulus_zero] at h2
    simpa using ((hlog_x.add hlog_t).const_mul (6 * C_mod)).const_mul (5 * l1NormReal K)
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.1 h1_tend) (ε / 4) (by positivity)
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.1 h2_tend) (ε / 4) (by positivity)
  let δu : ℝ := ε / (4 * max (5 * l1NormReal K) 1)
  have hδu : 0 < δu := by positivity
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 hu_unif) δu hδu)
  refine ⟨max K₁ (max K₂ K₃), fun k hk x t ht ↦ ?_⟩
  have hk1 : K₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : K₂ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk3 : K₃ ≤ k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have hdx := gridDx_pos hP (hN k)
  set m : ℤ := ⌊x / gridDx P (N k)⌋
  have hm0 : |(m : ℝ) * gridDx P (N k) - x| ≤ gridDx P (N k) := by
    have hlo : (m : ℝ) * gridDx P (N k) ≤ x := (le_div_iff₀ hdx).1 (Int.floor_le _)
    have hhi : x < ((m : ℝ) + 1) * gridDx P (N k) := (div_lt_iff₀ hdx).1 (Int.lt_floor_add_one _)
    rw [abs_of_nonpos (by linarith)]; linarith
  have hm1 : |((m + 1 : ℤ) : ℝ) * gridDx P (N k) - x| ≤ gridDx P (N k) := by
    have hlo : (m : ℝ) * gridDx P (N k) ≤ x := (le_div_iff₀ hdx).1 (Int.floor_le _)
    have hhi : x < ((m : ℝ) + 1) * gridDx P (N k) := (div_lt_iff₀ hdx).1 (Int.lt_floor_add_one _)
    push_cast
    rw [abs_of_nonneg (by linarith)]; linarith
  have hunif_k : ∀ p, |q1Ext P T (N k) (NT k) (uSeq k) p.1 p.2 - uLim p| ≤ δu := fun p ↦ by
    have h := (hK₃ k hk3 p).le
    rwa [Real.dist_eq, abs_sub_comm] at h
  have hb1 : 5 * α * l1NormReal K * fejerDerivBound P M * gridDx P (N k) ≤ ε / 4 := by
    have h := (hK₁ k hk1).le
    rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by norm_num) hα_nn) hK_nn) hfej_nn) (gridDx_nonneg hP.le _))] at h
    exact h
  have hb2 : 5 * l1NormReal K * (6 * C_mod * (logModulus (2 * gridDx P (N k)) +
      logModulus (gridDt T (NT k)))) ≤ ε / 4 := by
    have h := (hK₂ k hk2).le
    rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK_nn)
      (mul_nonneg (mul_nonneg (by norm_num) hC_nn)
        (add_nonneg (logModulus_nonneg _) (logModulus_nonneg _))))] at h
    exact h
  have hb3 : 5 * l1NormReal K * δu ≤ ε / 4 := by
    calc 5 * l1NormReal K * δu
        ≤ max (5 * l1NormReal K) 1 * (ε / (4 * max (5 * l1NormReal K) 1)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hδu.le
      _ = ε / 4 := by field_simp [(lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne']
  have hdet0 := abs_discreteVelocity_sub_velCont_le hP hT hK hM (hN k) (hNT k) (uSeq k)
    (hu_linf k) hu_cont hu_per (hu_mod k) hC_nn hunif_k ht hm0
  have hdet1 := abs_discreteVelocity_sub_velCont_le hP hT hK hM (hN k) (hNT k) (uSeq k)
    (hu_linf k) hu_cont hu_per (hu_mod k) hC_nn hunif_k ht hm1
  exact ⟨by linarith, by linarith⟩

/-- Shifted spatial `L¹` integral of `thetaPW + LP` over `Ico (-P) P`. -/
theorem integral_thetaPW_add_LP_shift {P T LP : ℝ} (hP : 0 < P) (hT : 0 < T)
    {N NT : ℕ} (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    (c : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    ∫ x in Ico (-P) P, (thetaPW P T N NT u (x + c) t + LP) = 2 * P * LP := by
  have hper : Function.Periodic (fun x ↦ thetaPW P T N NT u x t + LP) (2 * P) := fun x ↦ by
    dsimp only; rw [thetaPW_per hP hN u x t]
  rw [setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_add_right (fun x ↦ thetaPW P T N NT u x t + LP) c,
    show P + c = (-P + c) + 2 * P by ring,
    hper.intervalIntegral_add_eq (-P + c) (-P), show -P + 2 * P = P by ring,
    intervalIntegral.integral_of_le (by linarith), ← setIntegral_congr_set Ico_ae_eq_Ioc]
  exact integral_thetaPW_add_LP hP hT hN hNT u ht

/-- Slicewise integrability of `(thetaPW(· + c, t) + LP)` on `Ico (-P) P`. -/
theorem integrableOn_thetaPW_shift_Ico {P T LP : ℝ} (hP : 0 < P) (hT : 0 < T)
    {N NT : ℕ} (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    (c t : ℝ) :
    IntegrableOn (fun x ↦ thetaPW P T N NT u (x + c) t + LP) (Ico (-P) P) volume := by
  have : NeZero (2 * N) := ⟨by omega⟩
  let n : Fin (NT + 1) :=
    ⟨min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋),
      Nat.lt_succ_of_lt (Nat.lt_of_le_pred hNT (Nat.min_le_left _ _))⟩
  let B : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩
    fun j : ZMod (2 * N) ↦ |discreteGrad P N (u n) j + LP|
  have hmeas : Measurable (fun x ↦ thetaPW P T N NT u (x + c) t + LP) :=
    ((measurable_thetaPW P T N NT u).comp
      ((measurable_id.add_const c).prodMk measurable_const)).add_const LP
  have hfin : IsFiniteMeasure (volume.restrict (Ico (-P) P)) := ⟨by simp⟩
  refine (integrable_const B).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, thetaPW_def, dite_eq_left ⟨hP, hT, hN, hNT⟩]
  exact Finset.le_sup' (f := fun j : ZMod (2 * N) ↦ |discreteGrad P N (u n) j + LP|)
    (Finset.mem_univ _)

/-- Product integrability of `thetaPW + LP` on `Ico (-P) P ×ˢ Ioo 0 T`. -/
theorem integrableOn_thetaPW_add_LP_prod {P T LP : ℝ} {N NT : ℕ}
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ thetaPW P T N NT u p.1 p.2 + LP)
      (Ico (-P) P ×ˢ Ioo 0 T) volume := by
  refine (integrableOn_thetaPW_prod u).add (integrableOn_const ?_)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ioo]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

/-- Product integrability of `(thetaPW(x + c, t) + LP) * w(x) * g(x, t)` on `Ico (-P) P ×ˢ Ioo 0 T`
when `w` is measurable and bounded by `1` and `g` is continuous. -/
theorem integrableOn_thetaPW_shift_mul {P T LP : ℝ} (hP : 0 < P) (hT : 0 < T)
    {N NT : ℕ} (hN : 0 < N) (hNT : 0 < NT) (u : Fin (NT + 1) → ZMod (2 * N) → ℝ)
    (c : ℝ) {w : ℝ → ℝ} (hwm : Measurable w) (hwb : ∀ x, |w x| ≤ 1)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun p : ℝ × ℝ ↦ (thetaPW P T N NT u (p.1 + c) p.2 + LP) * (w p.1 * g p))
      (Ico (-P) P ×ˢ Ioo 0 T) volume := by
  have : NeZero (2 * N) := ⟨by omega⟩
  let Ω := Ico (-P) P ×ˢ Ioo 0 T
  let B : ℝ := Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
    fun q : Fin (NT + 1) × ZMod (2 * N) ↦ |discreteGrad P N (u q.1) q.2 + LP|
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans
    (Finset.le_sup' (f := fun q : Fin (NT + 1) × ZMod (2 * N) ↦
      |discreteGrad P N (u q.1) q.2 + LP|) (Finset.mem_univ (0, 0)))
  have hfin : IsFiniteMeasure (volume.restrict Ω) := by
    rw [Measure.volume_eq_prod]
    exact ⟨by rw [Measure.restrict_apply_univ, Measure.prod_prod]
              exact ENNReal.mul_lt_top (by simp) (by simp)⟩
  obtain ⟨Bg, hBg⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-P) P ×ˢ Icc 0 T)).exists_bound_of_continuousOn hg.continuousOn
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      (thetaPW P T N NT u (p.1 + c) p.2 + LP) * (w p.1 * g p)) :=
    (((measurable_thetaPW P T N NT u).comp
      ((measurable_fst.add_const c).prodMk measurable_snd)).add_const LP).mul
      ((hwm.comp measurable_fst).mul hg.measurable)
  refine (integrable_const (B * (1 * max Bg 0))).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)] with p hp
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have h1 : |thetaPW P T N NT u (p.1 + c) p.2 + LP| ≤ B := by
    rw [thetaPW_def, dite_eq_left ⟨hP, hT, hN, hNT⟩]
    dsimp only
    let q : Fin (NT + 1) × ZMod (2 * N) :=
      (⟨min (NT - 1) (Int.toNat ⌊min (max p.2 0) T / gridDt T NT⌋),
        Nat.lt_succ_of_lt (Nat.lt_of_le_pred hNT (Nat.min_le_left _ _))⟩,
        (⌊(p.1 + c) / gridDx P N⌋ : ZMod (2 * N)))
    exact Finset.le_sup' (s := Finset.univ)
      (f := fun r : Fin (NT + 1) × ZMod (2 * N) ↦ |discreteGrad P N (u r.1) r.2 + LP|)
      (Finset.mem_univ q)
  have h2 : |g p| ≤ max Bg 0 :=
    ((Real.norm_eq_abs _).symm.trans_le
      (hBg p (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self hp))).trans (le_max_left _ _)
  exact mul_le_mul h1 (mul_le_mul (hwb p.1) h2 (abs_nonneg (g p)) zero_le_one)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB_nn

/-- Product integrability of `schemeRemainder * φ` on `Ico (-P) P ×ˢ Ioo 0 T`. -/
theorem integrableOn_schemeRemainder_mul {P T LP : ℝ} (K : ℝ → ℝ) (M N NT : ℕ)
    (u : Fin (NT + 1) → ZMod (2 * N) → ℝ) {uLim : ℝ × ℝ → ℝ} (hu : Continuous uLim)
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ schemeRemainder P T LP K M N NT u uLim p.1 p.2 * φ p)
      (Ico (-P) P ×ˢ Ioo 0 T) volume := by
  by_cases h : 0 < P ∧ 0 < T ∧ 0 < N ∧ 0 < NT
  · rcases h with ⟨hP, hT, hN, hNT⟩
    have : NeZero (2 * N) := ⟨by omega⟩
    let Ω := Ico (-P) P ×ˢ Ioo 0 T
    let Kbox := Icc (-P) P ×ˢ Icc 0 T
    have hK_comp : IsCompact Kbox := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Bvel, hBvel⟩ := hK_comp.exists_bound_of_continuousOn
      (continuous_velCont hP K M hu).continuousOn
    obtain ⟨Bφ, hBφ⟩ := hK_comp.exists_bound_of_continuousOn hφ.continuousOn
    let Bv : ℝ := Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
      fun q : Fin (NT + 1) × ZMod (2 * N) ↦ |discreteVelocity P K M N (u q.1) q.2|
    let Bg : ℝ := Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
      fun q : Fin (NT + 1) × ZMod (2 * N) ↦ |discreteGrad P N (u q.1) q.2 + LP|
    let B : ℝ := 4 * (Bv + max Bvel 0) * Bg * max Bφ 0
    have hfin : IsFiniteMeasure (volume.restrict Ω) := by
      rw [Measure.volume_eq_prod]
      exact ⟨by rw [Measure.restrict_apply_univ, Measure.prod_prod]
                exact ENNReal.mul_lt_top (by simp) (by simp)⟩
    refine (integrable_const B).mono'
      ((measurable_schemeRemainder P T LP K M N NT u hu).mul hφ.measurable).aestronglyMeasurable
      ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ioo)] with ⟨x, t⟩ hp
    have hpK : (x, t) ∈ Kbox := prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self hp
    have hφ_bd : |φ (x, t)| ≤ max Bφ 0 :=
      ((Real.norm_eq_abs _).symm.trans_le (hBφ (x, t) hpK)).trans (le_max_left _ _)
    have hvc_bd : |velCont P K M uLim x t| ≤ max Bvel 0 :=
      ((Real.norm_eq_abs _).symm.trans_le (hBvel (x, t) hpK)).trans (le_max_left _ _)
    have hrem_bd : |schemeRemainder P T LP K M N NT u uLim x t| ≤
        4 * (Bv + max Bvel 0) * Bg := by
      rw [schemeRemainder_def, dite_eq_left ⟨hP, hT, hN, hNT⟩]
      set n := min (NT - 1) (Int.toNat ⌊min (max t 0) T / gridDt T NT⌋)
      have hn : n < NT := Nat.lt_of_le_pred hNT (Nat.min_le_left _ _)
      have ha_bd := fracPartGrid_mem_Ico P N x
      have hb_bd := compFracPartGrid_mem_Ioc P N x
      have hv1 : |discreteVelocity P K M N (u ⟨n + 1, Nat.succ_lt_succ hn⟩)
          ((⌊x / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N))| ≤ Bv :=
        Finset.le_sup' (s := Finset.univ)
          (f := fun q : Fin (NT + 1) × ZMod (2 * N) ↦ |discreteVelocity P K M N (u q.1) q.2|)
          (Finset.mem_univ (⟨n + 1, Nat.succ_lt_succ hn⟩,
            ((⌊x / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N))))
      have hv0 : |discreteVelocity P K M N (u ⟨n + 1, Nat.succ_lt_succ hn⟩)
          (⌊x / gridDx P N⌋ : ZMod (2 * N))| ≤ Bv :=
        Finset.le_sup' (s := Finset.univ)
          (f := fun q : Fin (NT + 1) × ZMod (2 * N) ↦ |discreteVelocity P K M N (u q.1) q.2|)
          (Finset.mem_univ (⟨n + 1, Nat.succ_lt_succ hn⟩, (⌊x / gridDx P N⌋ : ZMod (2 * N))))
      have hg1 : |discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩)
          ((⌊x / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N)) + LP| ≤ Bg :=
        Finset.le_sup' (s := Finset.univ)
          (f := fun q : Fin (NT + 1) × ZMod (2 * N) ↦ |discreteGrad P N (u q.1) q.2 + LP|)
          (Finset.mem_univ (⟨n, Nat.lt_succ_of_lt hn⟩,
            ((⌊x / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N))))
      have hg0 : |discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩)
          (⌊x / gridDx P N⌋ : ZMod (2 * N)) + LP| ≤ Bg :=
        Finset.le_sup' (s := Finset.univ)
          (f := fun q : Fin (NT + 1) × ZMod (2 * N) ↦ |discreteGrad P N (u q.1) q.2 + LP|)
          (Finset.mem_univ (⟨n, Nat.lt_succ_of_lt hn⟩, (⌊x / gridDx P N⌋ : ZMod (2 * N))))
      have hgm1 : |discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩)
          ((⌊x / gridDx P N⌋ - 1 : ℤ) : ZMod (2 * N)) + LP| ≤ Bg :=
        Finset.le_sup' (s := Finset.univ)
          (f := fun q : Fin (NT + 1) × ZMod (2 * N) ↦ |discreteGrad P N (u q.1) q.2 + LP|)
          (Finset.mem_univ (⟨n, Nat.lt_succ_of_lt hn⟩,
            ((⌊x / gridDx P N⌋ - 1 : ℤ) : ZMod (2 * N))))
      have hp1 : |posPart (discreteVelocity P K M N (u ⟨n + 1, Nat.succ_lt_succ hn⟩)
            ((⌊x / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N))) -
          posPart (velCont P K M uLim x t)| ≤ Bv + max Bvel 0 :=
        (abs_posPart_sub_le _ _).trans ((abs_sub _ _).trans (by linarith))
      have hn1 : |negPart (discreteVelocity P K M N (u ⟨n + 1, Nat.succ_lt_succ hn⟩)
            ((⌊x / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N))) -
          negPart (velCont P K M uLim x t)| ≤ Bv + max Bvel 0 :=
        (abs_negPart_sub_le _ _).trans ((abs_sub _ _).trans (by linarith))
      have hp0 : |posPart (discreteVelocity P K M N (u ⟨n + 1, Nat.succ_lt_succ hn⟩)
            (⌊x / gridDx P N⌋ : ZMod (2 * N))) -
          posPart (velCont P K M uLim x t)| ≤ Bv + max Bvel 0 :=
        (abs_posPart_sub_le _ _).trans ((abs_sub _ _).trans (by linarith))
      have hn0 : |negPart (discreteVelocity P K M N (u ⟨n + 1, Nat.succ_lt_succ hn⟩)
            (⌊x / gridDx P N⌋ : ZMod (2 * N))) -
          negPart (velCont P K M uLim x t)| ≤ Bv + max Bvel 0 :=
        (abs_negPart_sub_le _ _).trans ((abs_sub _ _).trans (by linarith))
      have hBg_nn : 0 ≤ Bg := (abs_nonneg _).trans hg0
      have hBv_nn : 0 ≤ Bv + max Bvel 0 := add_nonneg ((abs_nonneg _).trans hv0) (le_max_right _ _)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha_bd.1, abs_of_nonneg hb_bd.1.le]
      let lam1 := discreteVelocity P K M N (u ⟨n + 1, Nat.succ_lt_succ hn⟩)
        ((⌊x / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N))
      let lam0 := discreteVelocity P K M N (u ⟨n + 1, Nat.succ_lt_succ hn⟩)
        (⌊x / gridDx P N⌋ : ZMod (2 * N))
      let lamC := velCont P K M uLim x t
      let g1v := discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩)
        ((⌊x / gridDx P N⌋ + 1 : ℤ) : ZMod (2 * N)) + LP
      let g0v := discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩)
        (⌊x / gridDx P N⌋ : ZMod (2 * N)) + LP
      let gm1v := discreteGrad P N (u ⟨n, Nat.lt_succ_of_lt hn⟩)
        ((⌊x / gridDx P N⌋ - 1 : ℤ) : ZMod (2 * N)) + LP
      have ht1 : |(posPart lam1 - posPart lamC) * g1v - (negPart lam1 - negPart lamC) * g0v| ≤
          (Bv + max Bvel 0) * Bg + (Bv + max Bvel 0) * Bg := by
        refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]; gcongr
      have ht2 : |(posPart lam0 - posPart lamC) * g0v - (negPart lam0 - negPart lamC) * gm1v| ≤
          (Bv + max Bvel 0) * Bg + (Bv + max Bvel 0) * Bg := by
        refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]; gcongr
      calc fracPartGrid P N x *
            |(posPart lam1 - posPart lamC) * g1v - (negPart lam1 - negPart lamC) * g0v| +
            compFracPartGrid P N x *
            |(posPart lam0 - posPart lamC) * g0v - (negPart lam0 - negPart lamC) * gm1v|
          ≤ 1 * (2 * (Bv + max Bvel 0) * Bg) + 1 * (2 * (Bv + max Bvel 0) * Bg) := by
            gcongr
            · linarith [ha_bd.2]
            · linarith
            · linarith [hb_bd.2]
            · linarith
        _ = 4 * (Bv + max Bvel 0) * Bg := by ring
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hrem_bd hφ_bd (abs_nonneg _) ((abs_nonneg _).trans hrem_bd)
  · rw [show (fun p : ℝ × ℝ ↦ schemeRemainder P T LP K M N NT u uLim p.1 p.2 * φ p) = 0 by
      ext ⟨x, t⟩; simp [schemeRemainder_def, h]]
    exact integrableOn_zero

/-- Convergence `∫_{I_P × (0, T)} e_m * φ → 0` (`\label{e.eps}`). -/
theorem tendsto_integral_schemeRemainder_mul
    {P T LP α C_mod : ℝ} (hP : 0 < P) (hT : 0 < T) (hLP : 0 ≤ LP)
    {K : ℝ → ℝ} (hK : IsKernelH2 K) {M : ℕ} (hM : 0 < M)
    {N NT : ℕ → ℕ} (hN : ∀ k, 0 < N k) (hNT : ∀ k, 0 < NT k)
    (hdx_tend : Tendsto (fun k ↦ gridDx P (N k)) atTop (𝓝 0))
    (hdt_tend : Tendsto (fun k ↦ gridDt T (NT k)) atTop (𝓝 0))
    (uSeq : ∀ k, Fin (NT k + 1) → ZMod (2 * N k) → ℝ)
    (hu_linf : ∀ k n i, |uSeq k n i| ≤ α)
    (hu_grad : ∀ k n i, 0 ≤ discreteGrad P (N k) (uSeq k n) i + LP)
    {uLim : ℝ × ℝ → ℝ} (hu_cont : Continuous uLim)
    (hu_per : ∀ x t, uLim (x + 2 * P, t) = uLim (x, t))
    (hu_mod : ∀ k x₁ x₂ t₁ t₂, t₁ ∈ Icc 0 T → t₂ ∈ Icc 0 T →
      |q1Ext P T (N k) (NT k) (uSeq k) x₂ t₂ - q1Ext P T (N k) (NT k) (uSeq k) x₁ t₁| ≤
        6 * C_mod * (logModulus |x₂ - x₁| + logModulus |t₂ - t₁|))
    (hC_nn : 0 ≤ C_mod)
    (hu_unif : TendstoUniformly
      (fun k (p : ℝ × ℝ) ↦ q1Ext P T (N k) (NT k) (uSeq k) p.1 p.2) uLim atTop)
    {φ : ℝ × ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun k ↦ ∫ p in Ico (-P) P ×ˢ Ioo 0 T,
        schemeRemainder P T LP K M (N k) (NT k) (uSeq k) uLim p.1 p.2 * φ p)
      atTop (𝓝 0) := by
  let Ω := Ico (-P) P ×ˢ Ioo 0 T
  obtain ⟨Bφ, hBφ⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-P) P ×ˢ Icc 0 T)).exists_bound_of_continuousOn hφ.continuousOn
  let Mφ := max Bφ 0
  let scale : ℝ := max (16 * P * LP * T * Mφ) 1
  have hscale_pos : 0 < scale := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₀, hK₀⟩ := tendsto_sup_discreteVelocity_sub_velCont hP hT hK hM hN hNT
    hdx_tend hdt_tend uSeq hu_linf hu_cont hu_per hu_mod hC_nn hu_unif
    (ε := ε / (2 * scale)) (div_pos hε (by positivity))
  refine ⟨K₀, fun k hk ↦ ?_⟩
  rw [Real.dist_0_eq_abs]
  have hint_rem := integrableOn_schemeRemainder_mul (P := P) (T := T) (LP := LP) K M (N k) (NT k)
    (uSeq k) hu_cont hφ
  let δ := ε / (2 * scale)
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  let dom : ℝ → ℝ → ℝ := fun x t ↦
    2 * δ * ((thetaPW P T (N k) (NT k) (uSeq k) (x + gridDx P (N k)) t + LP) +
      2 * (thetaPW P T (N k) (NT k) (uSeq k) x t + LP) +
      (thetaPW P T (N k) (NT k) (uSeq k) (x - gridDx P (N k)) t + LP)) * Mφ
  have hpt : ∀ x ∈ Ico (-P) P, ∀ t ∈ Ioo 0 T,
      |schemeRemainder P T LP K M (N k) (NT k) (uSeq k) uLim x t * φ (x, t)| ≤ dom x t := by
    intro x hx t ht
    have hvel := hK₀ k hk x ht
    dsimp only at hvel
    set m : ℤ := ⌊x / gridDx P (N k)⌋
    set n : ℕ := min (NT k - 1) (Int.toNat ⌊min (max t 0) T / gridDt T (NT k)⌋)
    have hn : n < NT k := Nat.lt_of_le_pred (hNT k) (Nat.min_le_left _ _)
    have hfl_add : ⌊(x + gridDx P (N k)) / gridDx P (N k)⌋ = m + 1 := by
      have hdx := gridDx_pos hP (hN k)
      rw [add_div, div_self hdx.ne', Int.floor_add_one]
    have hfl_sub : ⌊(x - gridDx P (N k)) / gridDx P (N k)⌋ = m - 1 := by
      have hdx := gridDx_pos hP (hN k)
      rw [sub_div, div_self hdx.ne', Int.floor_sub_one]
    have hcond : 0 < P ∧ 0 < T ∧ 0 < N k ∧ 0 < NT k := ⟨hP, hT, hN k, hNT k⟩
    have hth1 : thetaPW P T (N k) (NT k) (uSeq k) (x + gridDx P (N k)) t + LP =
        discreteGrad P (N k) (uSeq k ⟨n, Nat.lt_succ_of_lt hn⟩)
          ((m + 1 : ℤ) : ZMod (2 * N k)) + LP := by
      rw [thetaPW_def, dite_eq_left hcond]; dsimp only; rw [hfl_add]
    have hth0 : thetaPW P T (N k) (NT k) (uSeq k) x t + LP =
        discreteGrad P (N k) (uSeq k ⟨n, Nat.lt_succ_of_lt hn⟩) (m : ZMod (2 * N k)) + LP := by
      rw [thetaPW_def, dite_eq_left hcond]
    have hthm1 : thetaPW P T (N k) (NT k) (uSeq k) (x - gridDx P (N k)) t + LP =
        discreteGrad P (N k) (uSeq k ⟨n, Nat.lt_succ_of_lt hn⟩)
          ((m - 1 : ℤ) : ZMod (2 * N k)) + LP := by
      rw [thetaPW_def, dite_eq_left hcond]; dsimp only; rw [hfl_sub]
    have ha_bd := fracPartGrid_mem_Ico P (N k) x
    have hb_bd := compFracPartGrid_mem_Ioc P (N k) x
    have hv1p := (abs_posPart_sub_le _ _).trans hvel.2.le
    have hv1n := (abs_negPart_sub_le _ _).trans hvel.2.le
    have hv0p := (abs_posPart_sub_le _ _).trans hvel.1.le
    have hv0n := (abs_negPart_sub_le _ _).trans hvel.1.le
    have hg1 := thetaPW_add_LP_nonneg P T LP (N k) (NT k) (uSeq k) hLP (hu_grad k)
      (x + gridDx P (N k)) t
    have hg0 := thetaPW_add_LP_nonneg P T LP (N k) (NT k) (uSeq k) hLP (hu_grad k) x t
    have hgm1 := thetaPW_add_LP_nonneg P T LP (N k) (NT k) (uSeq k) hLP (hu_grad k)
      (x - gridDx P (N k)) t
    rw [hth1] at hg1; rw [hth0] at hg0; rw [hthm1] at hgm1
    have hrem : |schemeRemainder P T LP K M (N k) (NT k) (uSeq k) uLim x t| ≤
        2 * δ * ((thetaPW P T (N k) (NT k) (uSeq k) (x + gridDx P (N k)) t + LP) +
          2 * (thetaPW P T (N k) (NT k) (uSeq k) x t + LP) +
          (thetaPW P T (N k) (NT k) (uSeq k) (x - gridDx P (N k)) t + LP)) := by
      rw [schemeRemainder_def, dite_eq_left hcond, hth1, hth0, hthm1]
      dsimp only [Fin.castSucc_mk, Fin.succ_mk]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha_bd.1, abs_of_nonneg hb_bd.1.le]
      let lam1 := discreteVelocity P K M (N k) (uSeq k ⟨n + 1, Nat.succ_lt_succ hn⟩)
        ((m + 1 : ℤ) : ZMod (2 * N k))
      let lam0 := discreteVelocity P K M (N k) (uSeq k ⟨n + 1, Nat.succ_lt_succ hn⟩)
        (m : ZMod (2 * N k))
      let lamC := velCont P K M uLim x t
      let g1v := discreteGrad P (N k) (uSeq k ⟨n, Nat.lt_succ_of_lt hn⟩)
        ((m + 1 : ℤ) : ZMod (2 * N k)) + LP
      let g0v := discreteGrad P (N k) (uSeq k ⟨n, Nat.lt_succ_of_lt hn⟩) (m : ZMod (2 * N k)) + LP
      let gm1v := discreteGrad P (N k) (uSeq k ⟨n, Nat.lt_succ_of_lt hn⟩)
        ((m - 1 : ℤ) : ZMod (2 * N k)) + LP
      have hsub1 : |(posPart lam1 - posPart lamC) * g1v - (negPart lam1 - negPart lamC) * g0v| ≤
          δ * g1v + δ * g0v := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hg1, abs_of_nonneg hg0]
        gcongr
      have hsub0 : |(posPart lam0 - posPart lamC) * g0v - (negPart lam0 - negPart lamC) * gm1v| ≤
          δ * g0v + δ * gm1v := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hg0, abs_of_nonneg hgm1]
        gcongr
      have ha1 : fracPartGrid P (N k) x ≤ 1 := ha_bd.2.le
      have hb1 : compFracPartGrid P (N k) x ≤ 1 := hb_bd.2
      calc fracPartGrid P (N k) x *
            |(posPart lam1 - posPart lamC) * g1v - (negPart lam1 - negPart lamC) * g0v| +
            compFracPartGrid P (N k) x *
            |(posPart lam0 - posPart lamC) * g0v - (negPart lam0 - negPart lamC) * gm1v|
          ≤ 1 * (δ * g1v + δ * g0v) + 1 * (δ * g0v + δ * gm1v) :=
            add_le_add (mul_le_mul ha1 hsub1 (abs_nonneg _) zero_le_one)
              (mul_le_mul hb1 hsub0 (abs_nonneg _) zero_le_one)
        _ = δ * (g1v + 2 * g0v + gm1v) := by ring
        _ ≤ 2 * δ * (g1v + 2 * g0v + gm1v) :=
            mul_le_mul_of_nonneg_right (by linarith [hδ_pos]) (by linarith [hg1, hg0, hgm1])
    have hφ_bd : |φ (x, t)| ≤ Mφ :=
      ((Real.norm_eq_abs _).symm.trans_le
        (hBφ (x, t) (prod_mono Ico_subset_Icc_self Ioo_subset_Icc_self ⟨hx, ht⟩))).trans
        (le_max_left _ _)
    rw [abs_mul]
    exact mul_le_mul hrem hφ_bd (abs_nonneg _) ((abs_nonneg _).trans hrem)
  have hint_dom : IntegrableOn (fun p : ℝ × ℝ ↦ dom p.1 p.2) Ω volume := by
    have hsh : ∀ c : ℝ, IntegrableOn
        (fun p : ℝ × ℝ ↦ thetaPW P T (N k) (NT k) (uSeq k) (p.1 + c) p.2 + LP) Ω volume :=
      fun c ↦ (integrableOn_thetaPW_shift_mul hP hT (hN k) (hNT k) (uSeq k) c
        (w := fun _ ↦ 1) measurable_const (fun _ ↦ by norm_num)
        (g := fun _ ↦ 1) continuous_const).congr_fun
        (fun p _ ↦ by ring) (measurableSet_Ico.prod measurableSet_Ioo)
    have h1 := hsh (gridDx P (N k))
    have h0 : IntegrableOn (fun p : ℝ × ℝ ↦ thetaPW P T (N k) (NT k) (uSeq k) p.1 p.2 + LP)
        Ω volume :=
      (hsh 0).congr_fun (fun p _ ↦ by simp) (measurableSet_Ico.prod measurableSet_Ioo)
    have hm1 : IntegrableOn
        (fun p : ℝ × ℝ ↦ thetaPW P T (N k) (NT k) (uSeq k) (p.1 - gridDx P (N k)) p.2 + LP)
        Ω volume :=
      (hsh (-gridDx P (N k))).congr_fun (fun p _ ↦ by simp [sub_eq_add_neg])
        (measurableSet_Ico.prod measurableSet_Ioo)
    exact (((h1.add (h0.const_mul 2)).add hm1).const_mul (2 * δ)).mul_const Mφ
  have hnorm_le : |∫ p in Ω, schemeRemainder P T LP K M (N k) (NT k) (uSeq k) uLim p.1 p.2 * φ p| ≤
      ∫ p in Ω, dom p.1 p.2 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on hint_rem.norm hint_dom (measurableSet_Ico.prod measurableSet_Ioo)
      fun p hp ↦ ?_
    rw [Real.norm_eq_abs]
    exact hpt p.1 hp.1 p.2 hp.2
  have hdom_val : ∫ p in Ω, dom p.1 p.2 = 16 * P * LP * T * Mφ * δ := by
    have hdom' := hint_dom
    rw [Measure.volume_eq_prod] at hdom'
    rw [Measure.volume_eq_prod, ← setIntegral_prod_swap (Ico (-P) P) (Ioo 0 T),
      setIntegral_prod (fun z : ℝ × ℝ ↦ dom z.swap.1 z.swap.2) hdom'.swap]
    dsimp only [Prod.fst_swap, Prod.snd_swap]
    have hslice : ∀ t ∈ Ioo 0 T, ∫ x in Ico (-P) P, dom x t = 16 * P * LP * Mφ * δ := fun t ht ↦ by
      have hi1 := integrableOn_thetaPW_shift_Ico (LP := LP) hP hT (hN k) (hNT k) (uSeq k)
        (gridDx P (N k)) t
      have hi0 : IntegrableOn (fun x ↦ thetaPW P T (N k) (NT k) (uSeq k) x t + LP)
          (Ico (-P) P) volume :=
        (integrableOn_thetaPW_shift_Ico (LP := LP) hP hT (hN k) (hNT k) (uSeq k) 0 t).congr_fun
          (fun x _ ↦ by simp) measurableSet_Ico
      have him1 : IntegrableOn
          (fun x ↦ thetaPW P T (N k) (NT k) (uSeq k) (x - gridDx P (N k)) t + LP)
          (Ico (-P) P) volume :=
        (integrableOn_thetaPW_shift_Ico (LP := LP) hP hT (hN k) (hNT k) (uSeq k)
          (-gridDx P (N k)) t).congr_fun (fun x _ ↦ by simp [sub_eq_add_neg]) measurableSet_Ico
      have heq_dom : (fun x ↦ dom x t) = fun x ↦ (2 * δ * Mφ) *
          ((thetaPW P T (N k) (NT k) (uSeq k) (x + gridDx P (N k)) t + LP) +
            2 * (thetaPW P T (N k) (NT k) (uSeq k) x t + LP) +
            (thetaPW P T (N k) (NT k) (uSeq k) (x - gridDx P (N k)) t + LP)) := by
        ext x; dsimp only [dom]; ring
      have heq_m1 : (fun x ↦ thetaPW P T (N k) (NT k) (uSeq k) (x - gridDx P (N k)) t + LP) =
          fun x ↦ thetaPW P T (N k) (NT k) (uSeq k) (x + -gridDx P (N k)) t + LP := by
        ext x; simp only [sub_eq_add_neg]
      have hI1 : ∫ x in Ico (-P) P,
          (thetaPW P T (N k) (NT k) (uSeq k) (x + gridDx P (N k)) t + LP) = 2 * P * LP :=
        integral_thetaPW_add_LP_shift hP hT (hN k) (hNT k) (uSeq k) (gridDx P (N k)) ht
      have hI0 : ∫ x in Ico (-P) P,
          (thetaPW P T (N k) (NT k) (uSeq k) x t + LP) = 2 * P * LP :=
        integral_thetaPW_add_LP hP hT (hN k) (hNT k) (uSeq k) ht
      have hIm1 : ∫ x in Ico (-P) P,
          (thetaPW P T (N k) (NT k) (uSeq k) (x - gridDx P (N k)) t + LP) = 2 * P * LP := by
        rw [heq_m1]
        exact integral_thetaPW_add_LP_shift hP hT (hN k) (hNT k) (uSeq k) (-gridDx P (N k)) ht
      have hadd1 := integral_add hi1 (hi0.const_mul 2)
      have hadd2 := integral_add (hi1.add (hi0.const_mul 2)) him1
      dsimp only [Pi.add_apply] at hadd1 hadd2
      rw [heq_dom, integral_const_mul, hadd2, hadd1, integral_const_mul, hI1, hI0, hIm1]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioo hslice, setIntegral_const, smul_eq_mul,
      measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hT.le]
    ring
  rw [hdom_val] at hnorm_le
  have hsc_ge : 16 * P * LP * T * Mφ ≤ scale := le_max_left _ _
  calc |∫ p in Ω, schemeRemainder P T LP K M (N k) (NT k) (uSeq k) uLim p.1 p.2 * φ p|
      ≤ (16 * P * LP * T * Mφ) * δ := by linarith
    _ ≤ scale * δ := mul_le_mul_of_nonneg_right hsc_ge hδ_pos.le
    _ = ε / 2 := by dsimp only [δ]; field_simp [hscale_pos.ne']
    _ < ε := half_lt_self hε

end Papers.arxiv_2501_18428
