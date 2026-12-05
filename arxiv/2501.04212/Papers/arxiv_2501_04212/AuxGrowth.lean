module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junde Wu, Hao Xu, Yuehong Zhuang, "Analysis
   of a nonlinear free boundary problem modeling the radial growth of two-layer tumors",
   arXiv:2501.04212, https://arxiv.org/abs/2501.04212v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04212.AuxKVariation

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Auxiliary Two-Parameter Growth Functional `F(R, K)`, Lemma 4.2, and Erratum 5

Formalizes the auxiliary tumor growth functional `auxGrowthFunc` (`F(R, K)` in `(4.10)`), the
boundary behavior `(4.11)` at `R = R_c`, `C¹` regularity and partial derivative formulas `(4.16)`
and `(4.18)` in `K` and `R`, joint continuity of `F(R, K)` and `∂_R F(R, K)`, sharp Lemma 4.2
(including exact classification at `K = 0` and strict decrease in `K` and `R`), and the concrete
counterexample `errata_lem4_2_counterexample` for Erratum 5 (`arXiv:2501.04212v1`).

## Source correspondence

- `main.tex`, Section 4 (`(4.10)`–`(4.12)`,
  `(4.16)`, `(4.18)`).

## Formalization Notes

- At `K = 0`, `(4.15)` gave `∂𝒰/∂K ≡ 0` on `[η, 1]` and `∂η/∂K = η / f(σ̂)` (`aux_K_variation`), so
  `(4.16)` evaluates to `∂_K F(R, 0) = -(g(σ̂) + ν) η(R, 0)³ / f(σ̂)`. Under `(A3)`
  (`0 ≤ g(σ̂) + ν`), `∂_K F(R, 0) < 0` if and only if `0 < g(σ̂) + ν`; when `g(σ̂) + ν = 0`,
  `∂_K F(R, 0) = 0` (`errata_lem4_2_counterexample`). Nevertheless `K ↦ F(R, K)` remains strictly
  whole half-open interval `[0, f(σ̂) / 3)` since `∂_K F(R, K) < 0` on `(0, f(σ̂) / 3)`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff NNReal Interval

namespace Papers.arxiv_2501_04212

/-! ### 1. Auxiliary Growth Functional `F(R, K)` (`(4.10)`) and Boundary Values `(4.11)` -/

/-- Auxiliary two-parameter tumor growth functional `F(R, K)` for `R ≥ R_c` and
`K ∈ [0, f(σ̂) / 3)` (`(4.10)`). -/
noncomputable def auxGrowthFunc (f g : ℝ → ℝ) (σ₀ σHat σBar ν R K : ℝ) : ℝ :=
  (1 / R ^ 3) * ((∫ r in (auxCoreRadius f σ₀ σHat σBar R K)..R,
      g (auxProfile f σ₀ σHat (auxCoreRadius f σ₀ σHat σBar R K) K r) * r ^ 2) -
    ν / 3 * (auxCoreRadius f σ₀ σHat σBar R K) ^ 3)

theorem auxGrowthFunc_def (f g : ℝ → ℝ) (σ₀ σHat σBar ν R K : ℝ) :
    auxGrowthFunc f g σ₀ σHat σBar ν R K =
      (1 / R ^ 3) * ((∫ r in (auxCoreRadius f σ₀ σHat σBar R K)..R,
          g (auxProfile f σ₀ σHat (auxCoreRadius f σ₀ σHat σBar R K) K r) * r ^ 2) -
        ν / 3 * (auxCoreRadius f σ₀ σHat σBar R K) ^ 3) := by rfl

/-- Rescaled unit-interval formula `(4.10)_2` for `auxGrowthFunc`. -/
theorem auxGrowthFunc_eq_unit {f : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σHat σBar : ℝ} (ν : ℝ) {R K : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR : criticalRadius f σ₀ σHat σBar ≤ R) :
    auxGrowthFunc f g σ₀ σHat σBar ν R K =
      (∫ s in (auxEta f σ₀ σHat σBar R K)..1,
          g (auxScaledProfile f σ₀ σHat σBar R K s) * s ^ 2) -
        ν / 3 * (auxEta f σ₀ σHat σBar R K) ^ 3 := by
  have hR_pos := (criticalRadius_pos hf h0Hat hHatBar).trans_le hR
  set ρ := auxCoreRadius f σ₀ σHat σBar R K
  set η := auxEta f σ₀ σHat σBar R K
  have hηR := auxEta_mul_radius hf h0Hat hHatBar hR (K := K)
  have hsub := intervalIntegral.mul_integral_comp_mul_right (a := η) (b := 1) (c := R)
    (f := fun r ↦ g (auxProfile f σ₀ σHat ρ K r) * r ^ 2)
  have hcongr : ∫ s in η..1, g (auxProfile f σ₀ σHat ρ K (s * R)) * (s * R) ^ 2 =
      R ^ 2 * ∫ s in η..1, g (auxScaledProfile f σ₀ σHat σBar R K s) * s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [auxScaledProfile_eq_auxProfile]
    ring
  rw [one_mul, hηR, hcongr] at hsub
  have hint_eq : ∫ r in ρ..R, g (auxProfile f σ₀ σHat ρ K r) * r ^ 2 =
      R ^ 3 * ∫ s in η..1, g (auxScaledProfile f σ₀ σHat σBar R K s) * s ^ 2 := by
    calc ∫ r in ρ..R, g (auxProfile f σ₀ σHat ρ K r) * r ^ 2
        = R * (R ^ 2 * ∫ s in η..1, g (auxScaledProfile f σ₀ σHat σBar R K s) * s ^ 2) :=
          hsub.symm
      _ = R ^ 3 * ∫ s in η..1, g (auxScaledProfile f σ₀ σHat σBar R K s) * s ^ 2 := by ring
  have hρ3 : ρ ^ 3 = R ^ 3 * η ^ 3 := by dsimp [ρ]; rw [← hηR]; ring
  rw [auxGrowthFunc_def, hint_eq, hρ3]; field_simp [hR_pos.ne']

/-- At `R = R_c`, `auxGrowthFunc f g σ₀ σHat σBar ν R_c K` is independent of `K` and equals
`criticalGrowthFunc f g σ₀ σHat σBar`. -/
theorem auxGrowthFunc_at_criticalRadius {f : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σHat σBar : ℝ}
    (ν K : ℝ) (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) :
    auxGrowthFunc f g σ₀ σHat σBar ν (criticalRadius f σ₀ σHat σBar) K =
      criticalGrowthFunc f g σ₀ σHat σBar := by
  set Rc := criticalRadius f σ₀ σHat σBar
  have hRc_pos := criticalRadius_pos hf h0Hat hHatBar
  have hsub := intervalIntegral.mul_integral_comp_mul_right (a := (0 : ℝ)) (b := 1) (c := Rc)
    (f := fun r ↦ g (shellSolZero f σ₀ σHat r) * r ^ 2)
  have hcongr : ∫ s in (0 : ℝ)..1, g (shellSolZero f σ₀ σHat (s * Rc)) * (s * Rc) ^ 2 =
      Rc ^ 2 * criticalGrowthFunc f g σ₀ σHat σBar := by
    rw [criticalGrowthFunc_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [criticalScaledProfile_def]; ring
  rw [zero_mul, one_mul, hcongr] at hsub
  have hint : ∫ r in (0 : ℝ)..Rc, g (auxProfile f σ₀ σHat 0 K r) * r ^ 2 =
      Rc ^ 3 * criticalGrowthFunc f g σ₀ σHat σBar := by
    have heq : ∫ r in (0 : ℝ)..Rc, g (auxProfile f σ₀ σHat 0 K r) * r ^ 2 =
        ∫ r in (0 : ℝ)..Rc, g (shellSolZero f σ₀ σHat r) * r ^ 2 :=
      intervalIntegral.integral_congr fun r _ ↦ by
        rw [auxProfile_def, shellIVP_of_nonpos f σ₀ σHat le_rfl (K * 0) r]
    rw [heq, ← hsub]; ring
  rw [auxGrowthFunc_def, auxCoreRadius_at_criticalRadius, zero_pow (by decide), mul_zero,
    sub_zero, hint, one_div, inv_mul_cancel_left₀ (pow_ne_zero 3 hRc_pos.ne')]

/-- Boundary `K`-derivative `(4.11)_1`: `∂_K F(R_c, K) = 0` for all `K`. -/
theorem hasDerivAt_auxGrowthFunc_K_at_criticalRadius {f : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σHat σBar : ℝ} (ν K : ℝ) (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat)
    (hHatBar : σHat < σBar) :
    HasDerivAt (fun K' ↦ auxGrowthFunc f g σ₀ σHat σBar ν (criticalRadius f σ₀ σHat σBar) K')
      0 K ∧
      deriv (fun K' ↦ auxGrowthFunc f g σ₀ σHat σBar ν (criticalRadius f σ₀ σHat σBar) K') K =
        0 := by
  have heq : (fun K' ↦ auxGrowthFunc f g σ₀ σHat σBar ν (criticalRadius f σ₀ σHat σBar) K') =
      fun _ ↦ criticalGrowthFunc f g σ₀ σHat σBar :=
    funext fun K' ↦ auxGrowthFunc_at_criticalRadius g ν K' hf h0Hat hHatBar
  rw [heq]; exact ⟨hasDerivAt_const K _, deriv_const K _⟩

/-- Boundary positivity `(4.11)_2`: `F(R_c, K) > 0` whenever `σ^* < σ̄`. -/
theorem auxGrowthFunc_pos_at_criticalRadius {f : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σHat σTilde σBar : ℝ} (ν K : ℝ) (hf : IsConsumptionRate f σ₀)
    (hA2 : ConditionA2 g σ₀ σTilde) (h0Hat : σ₀ < σHat) (hHatTilde : σHat < σTilde)
    (h_star : criticalNutrient f g σ₀ σHat < σBar) :
    0 < auxGrowthFunc f g σ₀ σHat σBar ν (criticalRadius f σ₀ σHat σBar) K := by
  have hHatBar : σHat < σBar :=
    hHatTilde.trans ((sigmaTilde_lt_criticalNutrient hf hA2 h0Hat hHatTilde).trans h_star)
  rw [auxGrowthFunc_at_criticalRadius g ν K hf h0Hat hHatBar]
  exact (criticalGrowthFunc_pos_iff hf hA2 h0Hat hHatTilde hHatBar).mpr h_star

/-! ### 2. Local `(R, K, s)` Regularity Box and Continuity of Moving-Lower Integrals -/

private lemma partial_fst_at {F : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hF : ContDiffOn ℝ 1 F s) (hs : IsOpen s) {x y : ℝ} (hxy : (x, y) ∈ s) :
    HasDerivAt (fun t ↦ F (t, y)) (fderiv ℝ F (x, y) ((1 : ℝ), (0 : ℝ))) x := by
  have hfd := ((hF.contDiffAt (hs.mem_nhds hxy)).differentiableAt one_ne_zero).hasFDerivAt
  have hm : HasFDerivAt (fun t : ℝ ↦ (t, y))
      (((ContinuousLinearMap.id ℝ ℝ).prod 0) : ℝ →L[ℝ] ℝ × ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
  simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hfd.comp x hm).hasDerivAt

private lemma partial_fst3_at {F : ℝ × ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ × ℝ)}
    (hF : ContDiffOn ℝ 1 F s) (hs : IsOpen s) {x y z : ℝ} (hxyz : (x, y, z) ∈ s) :
    HasDerivAt (fun t ↦ F (t, y, z)) (fderiv ℝ F (x, y, z) ((1 : ℝ), (0 : ℝ), (0 : ℝ))) x := by
  have hfd := ((hF.contDiffAt (hs.mem_nhds hxyz)).differentiableAt one_ne_zero).hasFDerivAt
  have hm : HasFDerivAt (fun t : ℝ ↦ (t, y, z))
      (((ContinuousLinearMap.id ℝ ℝ).prod 0) : ℝ →L[ℝ] ℝ × ℝ × ℝ) x :=
    (hasFDerivAt_id x).prodMk ((hasFDerivAt_const y x).prodMk (hasFDerivAt_const z x))
  simpa [Function.comp_def, ContinuousLinearMap.comp_apply, Prod.zero_eq_mk] using
    (hfd.comp x hm).hasDerivAt

private lemma continuousWithinAt_integral_lower_prod {α : Type*} [MetricSpace α]
    {Φ : ℝ → α → ℝ} {η : α → ℝ} {D : Set α} {A : ℝ} {p₀ : α}
    (hA : A < η p₀) (hη_le : ∀ p ∈ D, η p ∈ Icc A 1) (hp₀ : p₀ ∈ D)
    (hη_cont : ContinuousWithinAt η D p₀)
    (hΦ_cont : ContinuousOn (uncurry Φ) (Icc A 1 ×ˢ D))
    (hΦ_unif : ∀ ε > 0, ∃ V ∈ 𝓝[D] p₀, ∀ p ∈ V, ∀ s ∈ Icc A 1, |Φ s p - Φ s p₀| < ε)
    (hΦ_bd : ∃ M > 0, ∀ p ∈ D, ∀ s ∈ Icc A 1, |Φ s p| ≤ M) :
    ContinuousWithinAt (fun p ↦ ∫ s in (η p)..1, Φ s p) D p₀ := by
  obtain ⟨M, hM, hbd⟩ := hΦ_bd
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have h1A : 0 < 1 - A + 1 := by linarith [hA, (hη_le p₀ hp₀).2]
  obtain ⟨V, hV, hV_unif⟩ := hΦ_unif (ε / (2 * (1 - A + 1))) (by positivity)
  obtain ⟨δ₁, hδ₁, hV_ball⟩ := Metric.mem_nhdsWithin_iff.mp hV
  obtain ⟨δ₂, hδ₂, hη_ball⟩ := Metric.continuousWithinAt_iff.mp hη_cont
    (ε / (2 * M)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hdist ↦ ?_⟩
  have hpV : p ∈ V := hV_ball ⟨lt_of_lt_of_le hdist (min_le_left _ _), hp⟩
  have hηp := hη_le p hp
  have hηp₀ := hη_le p₀ hp₀
  have hA1 : A ≤ 1 := hηp₀.1.trans hηp₀.2
  have hi_p_sub : IntervalIntegrable (fun s ↦ Φ s p) volume (η p) 1 :=
    (hΦ_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun s (hs : s ∈ Icc (η p) 1) ↦ ⟨⟨hηp.1.trans hs.1, hs.2⟩, hp⟩).intervalIntegrable_of_Icc
      hηp.2
  have hi_p_diff : IntervalIntegrable (fun s ↦ Φ s p) volume (η p₀) 1 :=
    (hΦ_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun s (hs : s ∈ Icc (η p₀) 1) ↦ ⟨⟨hηp₀.1.trans hs.1, hs.2⟩, hp⟩).intervalIntegrable_of_Icc
      hηp₀.2
  have hi_p₀ : IntervalIntegrable (fun s ↦ Φ s p₀) volume (η p₀) 1 :=
    (hΦ_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun s (hs : s ∈ Icc (η p₀) 1) ↦ ⟨⟨hηp₀.1.trans hs.1, hs.2⟩, hp₀⟩).intervalIntegrable_of_Icc
      hηp₀.2
  have hi_mid : IntervalIntegrable (fun s ↦ Φ s p) volume (η p) (η p₀) :=
    (hΦ_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun s hs ↦ ⟨uIcc_subset_Icc hηp hηp₀ hs, hp⟩).intervalIntegrable
  have hadj := intervalIntegral.integral_add_adjacent_intervals hi_mid hi_p_diff
  have hsub := intervalIntegral.integral_sub hi_p_diff hi_p₀
  have hsplit : (∫ s in (η p)..1, Φ s p) - (∫ s in (η p₀)..1, Φ s p₀) =
      (∫ s in (η p₀)..1, (Φ s p - Φ s p₀)) + ∫ s in (η p)..(η p₀), Φ s p := by linarith
  have hE1 : |∫ s in (η p₀)..1, (Φ s p - Φ s p₀)| < ε / 2 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := η p₀) (b := 1) (f := fun s ↦ Φ s p - Φ s p₀)
      (C := ε / (2 * (1 - A + 1))) fun s hs ↦ by
        rw [Real.norm_eq_abs]
        have hs_mem := uIcc_subset_Icc hηp₀ ⟨hA1, le_rfl⟩ (uIoc_subset_uIcc hs)
        exact (hV_unif p hpV s hs_mem).le
    rw [Real.norm_eq_abs] at hle
    have hlen : |1 - η p₀| ≤ 1 - A := by
      rw [abs_of_nonneg (sub_nonneg.mpr hηp₀.2)]; linarith [hηp₀.1]
    calc |∫ s in (η p₀)..1, (Φ s p - Φ s p₀)|
        ≤ (ε / (2 * (1 - A + 1))) * |1 - η p₀| := hle
      _ ≤ (ε / (2 * (1 - A + 1))) * (1 - A) :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ < (ε / (2 * (1 - A + 1))) * (1 - A + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = ε / 2 := by field_simp [h1A.ne']
  have hE2 : |∫ s in (η p)..(η p₀), Φ s p| < ε / 2 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := η p) (b := η p₀) (f := fun s ↦ Φ s p) (C := M) fun s hs ↦ by
        rw [Real.norm_eq_abs]
        exact hbd p hp s (uIcc_subset_Icc hηp hηp₀ (uIoc_subset_uIcc hs))
    rw [Real.norm_eq_abs] at hle
    have hdist_η := hη_ball hp (lt_of_lt_of_le hdist (min_le_right _ _))
    rw [Real.dist_eq, abs_sub_comm] at hdist_η
    calc |∫ s in (η p)..(η p₀), Φ s p|
        ≤ M * |η p₀ - η p| := hle
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hdist_η hM
      _ = ε / 2 := by field_simp [hM.ne']
  rw [Real.dist_eq, hsplit]
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma local_RK_integral_box {f : ℝ → ℝ} {σ₀ σHat σBar R₀ K₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR₀ : criticalRadius f σ₀ σHat σBar < R₀) (hK₀ : K₀ ∈ Ico 0 ((1 / 3 : ℝ) * f σHat)) :
    ∃ A δ : ℝ, 0 < A ∧ A < auxEta f σ₀ σHat σBar R₀ K₀ ∧ 0 < δ ∧
      Icc (R₀ - δ) (R₀ + δ) ⊆ Ioi (criticalRadius f σ₀ σHat σBar) ∧
      (∀ R ∈ Icc (R₀ - δ) (R₀ + δ), ∀ K ∈ Ico 0 ((1 / 3 : ℝ) * f σHat),
        |K - K₀| ≤ δ →
          auxEta f σ₀ σHat σBar R K ∈ Icc A 1 ∧
          ∀ s ∈ Icc A 1, σ₀ < auxScaledProfile f σ₀ σHat σBar R K s) := by
  set Rc := criticalRadius f σ₀ σHat σBar
  set η₀ := auxEta f σ₀ σHat σBar R₀ K₀
  have hη₀ := auxEta_mem_Ioo hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀
  have hc_U := (contDiffOn_auxScaledProfile_prod (σBar := σBar) hf h0Hat hHatBar).continuousOn
  have hc_η := continuousOn_auxEta_prod (σBar := σBar) hf h0Hat hHatBar
  have hU_at : auxScaledProfile f σ₀ σHat σBar R₀ K₀ η₀ = σHat :=
    auxScaledProfile_at_eta hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀.le
  obtain ⟨r, hr, hr_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hc_U (R₀, K₀, η₀) ⟨hR₀, hK₀, hη₀.1⟩) ((σHat - σ₀) / 2) (half_pos (sub_pos.mpr h0Hat))
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.continuousWithinAt_iff.mp
    (hc_η (R₀, K₀) ⟨hR₀, hK₀⟩) (min (r / 2) (η₀ / 2)) (lt_min (half_pos hr) (half_pos hη₀.1))
  set A : ℝ := max (η₀ / 2) (η₀ - r / 2)
  have hA_pos : 0 < A := lt_max_of_lt_left (half_pos hη₀.1)
  have hA_lt : A < η₀ := max_lt (half_lt_self hη₀.1) (by linarith)
  set δ : ℝ := min ((R₀ - Rc) / 2) (min (r / 2) (r₁ / 2))
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr hR₀)) (lt_min (half_pos hr) (half_pos hr₁))
  have hR_sub : Icc (R₀ - δ) (R₀ + δ) ⊆ Ioi Rc := fun R hR ↦
    mem_Ioi.mpr (by linarith [hR.1, min_le_left ((R₀ - Rc) / 2) (min (r / 2) (r₁ / 2)), hδ])
  refine ⟨A, δ, hA_pos, hA_lt, hδ, hR_sub, fun R hR K hK hK_dist ↦ ?_⟩
  have hR_dist : |R - R₀| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [hR.2], by linarith [hR.1]⟩
  have hRK_r₁ : dist (R, K) (R₀, K₀) < r₁ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    have hδ_r₁ : δ ≤ r₁ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact max_lt (hR_dist.trans_lt (by linarith)) (hK_dist.trans_lt (by linarith))
  have hη_dist := hr₁_ball ⟨hR_sub hR, hK⟩ hRK_r₁
  dsimp only at hη_dist
  rw [Real.dist_eq, abs_lt] at hη_dist
  have hη_mem := auxEta_mem_Ioo hf h0Hat hHatBar hK.1 hK.2 (hR_sub hR)
  have hη_ge : A ≤ auxEta f σ₀ σHat σBar R K := max_le
    (by linarith [hη_dist.1, min_le_right (r / 2) (η₀ / 2)])
    (by linarith [hη_dist.1, min_le_left (r / 2) (η₀ / 2)])
  refine ⟨⟨hη_ge, hη_mem.2.le⟩, fun s hs ↦ ?_⟩
  rcases le_or_gt (auxEta f σ₀ σHat σBar R K) s with hge | hlt
  · exact h0Hat.trans_le (auxScaledProfile_ge_sigmaHat hf h0Hat hHatBar hK.1 hK.2 (hR_sub hR).le
      hge)
  · have hs_dist : |s - η₀| < r := by
      have h1 : η₀ - r / 2 ≤ s := (le_max_right (η₀ / 2) (η₀ - r / 2)).trans hs.1
      have h2 := hη_dist.2
      have h3 : auxEta f σ₀ σHat σBar R K - η₀ < r / 2 :=
        h2.trans_le (min_le_left (r / 2) (η₀ / 2))
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hδ_r : δ ≤ r / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hp_dist : dist (R, K, s) (R₀, K₀, η₀) < r := by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (hR_dist.trans_lt (by linarith))
        (max_lt (hK_dist.trans_lt (by linarith)) hs_dist)
    have hU_dist := hr_ball ⟨hR_sub hR, hK, hA_pos.trans_le hs.1⟩ hp_dist
    rw [Real.dist_eq, hU_at, abs_lt] at hU_dist
    linarith

private lemma exists_contDiffAt_auxEta_and_U {f : ℝ → ℝ} {σ₀ σHat σBar R₀ K₀ : ℝ}
    (hf : IsConsumptionRate f σ₀) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR₀ : criticalRadius f σ₀ σHat σBar < R₀) (hK₀ : K₀ ∈ Ico 0 ((1 / 3 : ℝ) * f σHat)) :
    ∃ (φ η_ext : ℝ → ℝ → ℝ) (U_ext : ℝ → ℝ → ℝ → ℝ) (δ : ℝ), 0 < δ ∧
      Ioo (R₀ - δ) (R₀ + δ) ⊆ Ioi (criticalRadius f σ₀ σHat σBar) ∧
      ContDiffOn ℝ 1 φ.uncurry (Ioo (R₀ - δ) (R₀ + δ) ×ˢ Ioo (K₀ - δ) (K₀ + δ)) ∧
      ContDiffOn ℝ 1 η_ext.uncurry (Ioo (R₀ - δ) (R₀ + δ) ×ˢ Ioo (K₀ - δ) (K₀ + δ)) ∧
      ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ U_ext q.2.2 q.1 q.2.1)
        (Ioo (R₀ - δ) (R₀ + δ) ×ˢ Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi 0) ∧
      (∀ R ∈ Ioo (R₀ - δ) (R₀ + δ), ∀ K ∈ Ioo (K₀ - δ) (K₀ + δ) ∩ Ici 0,
        auxCoreRadius f σ₀ σHat σBar R K = φ R K ∧
        auxEta f σ₀ σHat σBar R K = η_ext R K ∧
        ∀ s > 0, auxScaledProfile f σ₀ σHat σBar R K s = U_ext s R K) := by
  set Rc := criticalRadius f σ₀ σHat σBar
  have hRc_pos := criticalRadius_pos hf h0Hat hHatBar
  obtain ⟨φ₀, hφ₀_c1, hφ₀_eq⟩ := exists_contDiffAt_auxCoreRadius_eq hf h0Hat hHatBar hR₀ hK₀
  let φ : ℝ → ℝ → ℝ := fun R K ↦ φ₀ (R, K)
  let η_ext : ℝ → ℝ → ℝ := fun R K ↦ φ R K / R
  let U_ext : ℝ → ℝ → ℝ → ℝ := fun s R K ↦ shellFlow f σ₀ σHat (φ R K) (K * φ R K) (s * R)
  have hφ₀_pos : 0 < φ₀ (R₀, K₀) := by
    rw [← hφ₀_eq.self_of_nhdsWithin ⟨hR₀, hK₀.1⟩]
    exact auxCoreRadius_pos_of_gt hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀
  obtain ⟨W, hW_mem, hW_c1⟩ := hφ₀_c1.contDiffOn le_rfl (by simp)
  have h_ev_all : ∀ᶠ p : ℝ × ℝ in 𝓝 (R₀, K₀),
      p ∈ W ∧ Rc < p.1 ∧ 0 < φ₀ p ∧
        (0 ≤ p.2 → auxCoreRadius f σ₀ σHat σBar p.1 p.2 = φ₀ p) :=
    Filter.Eventually.and (show ∀ᶠ p in 𝓝 (R₀, K₀), p ∈ W from hW_mem) <|
    Filter.Eventually.and (continuousAt_fst.eventually (lt_mem_nhds hR₀)) <|
    Filter.Eventually.and (hφ₀_c1.continuousAt.eventually (lt_mem_nhds hφ₀_pos)) <| by
      have h_sub : Ioi Rc ×ˢ Ici (0 : ℝ) ∈ 𝓝[{p : ℝ × ℝ | 0 ≤ p.2}] (R₀, K₀) := by
        rw [mem_nhdsWithin]
        exact ⟨Ioi Rc ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hR₀, trivial⟩,
          fun _ ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
      have hev1 : ∀ᶠ p : ℝ × ℝ in 𝓝[{p : ℝ × ℝ | 0 ≤ p.2}] (R₀, K₀),
          auxCoreRadius f σ₀ σHat σBar p.1 p.2 = φ₀ p :=
        nhdsWithin_le_of_mem h_sub hφ₀_eq
      rw [eventually_nhdsWithin_iff] at hev1
      exact hev1
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h_ev_all
  have hdist : ∀ R ∈ Ioo (R₀ - δ) (R₀ + δ), ∀ K ∈ Ioo (K₀ - δ) (K₀ + δ),
      dist (R, K) (R₀, K₀) < δ := fun R hR K hK ↦ by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt.mpr ⟨by linarith [hR.1], by linarith [hR.2]⟩)
      (abs_lt.mpr ⟨by linarith [hK.1], by linarith [hK.2]⟩)
  have hR_in : R₀ ∈ Ioo (R₀ - δ) (R₀ + δ) := ⟨by linarith, by linarith⟩
  have hK_in : K₀ ∈ Ioo (K₀ - δ) (K₀ + δ) := ⟨by linarith, by linarith⟩
  have hR_sub : Ioo (R₀ - δ) (R₀ + δ) ⊆ Ioi Rc := fun R hR ↦
    (hball (hdist R hR K₀ hK_in)).2.1
  have hφ_c1 : ContDiffOn ℝ 1 φ.uncurry (Ioo (R₀ - δ) (R₀ + δ) ×ˢ Ioo (K₀ - δ) (K₀ + δ)) :=
    hW_c1.mono fun ⟨R, K⟩ hRK ↦ (hball (hdist R hRK.1 K hRK.2)).1
  have hη_c1 : ContDiffOn ℝ 1 η_ext.uncurry (Ioo (R₀ - δ) (R₀ + δ) ×ˢ Ioo (K₀ - δ) (K₀ + δ)) :=
    hφ_c1.div contDiffOn_fst fun ⟨R, _⟩ hRK ↦ (hRc_pos.trans (hR_sub hRK.1)).ne'
  have hU_c1 : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ U_ext q.2.2 q.1 q.2.1)
      (Ioo (R₀ - δ) (R₀ + δ) ×ˢ Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi 0) := by
    let D := Ioo (R₀ - δ) (R₀ + δ) ×ˢ Ioo (K₀ - δ) (K₀ + δ) ×ˢ Ioi (0 : ℝ)
    have hφq : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦ φ q.1 q.2.1) D :=
      hφ_c1.comp (contDiffOn_fst.prodMk contDiffOn_snd.fst) fun q hq ↦ ⟨hq.1, hq.2.1⟩
    have hmap : ContDiffOn ℝ 1 (fun q : ℝ × ℝ × ℝ ↦
        (σHat, φ q.1 q.2.1, q.2.1 * φ q.1 q.2.1, q.2.2 * q.1)) D :=
      contDiffOn_const.prodMk (hφq.prodMk ((contDiffOn_snd.fst.mul hφq).prodMk
        (contDiffOn_snd.snd.mul contDiffOn_fst)))
    exact (contDiffOn_shellFlow_params hf).comp hmap fun q hq ↦
      ⟨mem_univ _, (hball (hdist q.1 hq.1 q.2.1 hq.2.1)).2.2.1, mem_univ _,
        mul_pos hq.2.2 (hRc_pos.trans (hR_sub hq.1))⟩
  refine ⟨φ, η_ext, U_ext, δ, hδ, hR_sub, hφ_c1, hη_c1, hU_c1, fun R hR K hK ↦ ?_⟩
  have hρ_eq := (hball (hdist R hR K hK.1)).2.2.2 hK.2
  have hρ_pos := (hball (hdist R hR K hK.1)).2.2.1
  refine ⟨hρ_eq, ?_, fun s _ ↦ ?_⟩
  · rw [auxEta_def, shootEta_def, ← auxCoreRadius_def, hρ_eq]
  · rw [auxScaledProfile_eq_auxProfile, auxProfile_def, hρ_eq,
      shellIVP_of_pos f σ₀ σHat (hρ_eq ▸ hρ_pos)]

/-! ### 3. `R`-Derivative `(4.18)`, Joint Continuity of `F` and `∂_R F`, and `StrictAntiOn` -/

private lemma auxGrowthFunc_deriv_R_aux {f : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σHat σTilde σBar ν K : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde) (h0Hat : σ₀ < σHat)
    (hHatBar : σHat < σBar) (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    (∀ R₀ > criticalRadius f σ₀ σHat σBar,
      HasDerivAt (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K)
        ((∫ s in (auxEta f σ₀ σHat σBar R₀ K)..1,
            derivWithin g (Ici σ₀) (auxScaledProfile f σ₀ σHat σBar R₀ K s) *
              deriv (fun R ↦ auxScaledProfile f σ₀ σHat σBar R K s) R₀ * s ^ 2) -
          (g σHat + ν) * (auxEta f σ₀ σHat σBar R₀ K) ^ 2 *
            deriv (fun R ↦ auxEta f σ₀ σHat σBar R K) R₀) R₀) ∧
      ContDiffOn ℝ 1 (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K)
        (Ioi (criticalRadius f σ₀ σHat σBar)) := by
  set Rc := criticalRadius f σ₀ σHat σBar
  set η : ℝ → ℝ := fun R ↦ auxEta f σ₀ σHat σBar R K
  set u : ℝ → ℝ → ℝ := fun R s ↦ auxScaledProfile f σ₀ σHat σBar R K s
  have h_var := aux_R_variation (σBar := σBar) hf h0Hat hHatBar hK0 hK_lt
  have hη_c1 : ContDiffOn ℝ 1 η (Ioi Rc) := h_var.2.2.1
  have hu_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2) (Ioi Rc ×ˢ Ioi 0) := h_var.2.2.2.1
  have h_loc : ∀ R₀ > Rc, ∃ A δ : ℝ, 0 < A ∧ A < η R₀ ∧ 0 < δ ∧
      Icc (R₀ - δ) (R₀ + δ) ⊆ Ioi Rc ∧ MapsTo η (Icc (R₀ - δ) (R₀ + δ)) (Icc A 1) ∧
      (∀ p ∈ Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ), σ₀ < u p.2 p.1) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1) (Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun R' ↦ u R' p.1) p.2)
        (Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ)) := by
    intro R₀ hR₀
    obtain ⟨A, δ, hA_pos, hA_lt, hδ, hR_sub, hbox⟩ :=
      local_RK_integral_box hf h0Hat hHatBar hR₀ ⟨hK0, hK_lt⟩
    have hK_dist : |K - K| ≤ δ := by simp [hδ.le]
    have hsub : ∀ p ∈ Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ), (p.2, p.1) ∈ Ioi Rc ×ˢ Ioi 0 :=
      fun p hp ↦ ⟨hR_sub hp.2, hA_pos.trans_le hp.1.1⟩
    have hdu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun R' ↦ u R' p.1) p.2)
        (Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ)) := by
      refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        ((hu_c1.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_Ioi) le_rfl).comp
          (continuousOn_snd.prodMk continuousOn_fst) hsub)).congr fun p hp ↦ ?_
      have hd := (hu_c1.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds (hsub p hp))
        ).differentiableAt one_ne_zero
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using (hd.hasFDerivAt.comp p.2
        ((hasFDerivAt_id p.2).prodMk (hasFDerivAt_const p.1 p.2))).hasDerivAt.deriv
    refine ⟨A, δ, hA_pos, hA_lt, hδ, hR_sub, fun R hR ↦ (hbox R hR K ⟨hK0, hK_lt⟩ hK_dist).1,
      fun p hp ↦ (hbox p.2 hp.2 K ⟨hK0, hK_lt⟩ hK_dist).2 p.1 hp.1,
      hu_c1.continuousOn.comp (continuousOn_snd.prodMk continuousOn_fst) hsub, hdu_cont⟩
  have h_deriv : ∀ R₀ > Rc, HasDerivAt (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K)
      ((∫ s in (η R₀)..1, derivWithin g (Ici σ₀) (u R₀ s) * deriv (fun R ↦ u R s) R₀ * s ^ 2) -
        (g σHat + ν) * (η R₀) ^ 2 * deriv η R₀) R₀ := by
    intro R₀ hR₀
    obtain ⟨A, δ, hA_pos, hA_lt, hδ, hR_sub, h_maps, hu_gt, hu_cont, hdu_cont⟩ := h_loc R₀ hR₀
    have hη₀ := auxEta_mem_Ioo hf h0Hat hHatBar hK0 hK_lt hR₀
    have hg_da : ∀ s ∈ Icc A 1, ∀ R ∈ Icc (R₀ - δ) (R₀ + δ),
        HasDerivAt (fun τ ↦ g (u τ s) * s ^ 2)
          (derivWithin g (Ici σ₀) (u R s) * deriv (fun R' ↦ u R' s) R * s ^ 2) R := by
      intro s hs R hR
      have hmem : Ici σ₀ ∈ 𝓝 (u R s) :=
        mem_nhds_iff.mpr ⟨Ioi σ₀, Ioi_subset_Ici_self, isOpen_Ioi, hu_gt (s, R) ⟨hs, hR⟩⟩
      have hdg := ((hA2.contDiffOn_g.differentiableOn one_ne_zero).differentiableAt
        hmem).hasDerivAt.congr_deriv (derivWithin_of_mem_nhds hmem).symm
      have hdu : HasDerivAt (fun τ ↦ u τ s) (deriv (fun R' ↦ u R' s) R) R := by
        have hd := partial_fst_at hu_c1 (isOpen_Ioi.prod isOpen_Ioi)
          (show (R, s) ∈ Ioi Rc ×ˢ Ioi 0 from ⟨hR_sub hR, hA_pos.trans_le hs.1⟩)
        exact hd.deriv ▸ hd
      exact (hdg.comp R hdu).mul_const (s ^ 2)
    have hF_cont : ContinuousOn (uncurry fun s R ↦ g (u R s) * s ^ 2)
        (Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ)) :=
      ((hA2.contDiffOn_g.continuousOn.comp hu_cont fun p hp ↦ (hu_gt p hp).le).mul
        (continuousOn_fst.pow 2))
    have hFt_cont : ContinuousOn (uncurry fun s R ↦
        derivWithin g (Ici σ₀) (u R s) * deriv (fun R' ↦ u R' s) R * s ^ 2)
        (Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ)) :=
      (((hA2.contDiffOn_g.continuousOn_derivWithin (uniqueDiffOn_Ici σ₀) le_rfl).comp hu_cont
        fun p hp ↦ (hu_gt p hp).le).mul hdu_cont).mul (continuousOn_fst.pow 2)
    have hη_da := ((hη_c1.contDiffAt (isOpen_Ioi.mem_nhds hR₀)).differentiableAt
      one_ne_zero).hasDerivAt
    have h_int_da := intervalIntegral.hasDerivAt_integral_lower_of_continuousOn hδ hF_cont hFt_cont
      hg_da ⟨hA_lt.le.trans hη₀.2.le, le_rfl⟩
      (Filter.eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) h_maps) hη_da
    have h_cube_da : HasDerivAt (fun R ↦ ν / 3 * (η R) ^ 3) (ν * (η R₀) ^ 2 * deriv η R₀) R₀ :=
      ((hη_da.pow 3).const_mul (ν / 3)).congr_deriv (by simp; ring)
    have hev : (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K) =ᶠ[𝓝 R₀]
        fun R ↦ (∫ s in (η R)..1, g (u R s) * s ^ 2) - ν / 3 * (η R) ^ 3 :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR₀) fun R (hR : Rc < R) ↦
        auxGrowthFunc_eq_unit g ν hf h0Hat hHatBar hR.le
    have hval : (-(g (u R₀ (η R₀)) * (η R₀) ^ 2) * deriv η R₀ +
        ∫ s in (η R₀)..1, derivWithin g (Ici σ₀) (u R₀ s) * deriv (fun R ↦ u R s) R₀ * s ^ 2) -
        ν * (η R₀) ^ 2 * deriv η R₀ =
        (∫ s in (η R₀)..1, derivWithin g (Ici σ₀) (u R₀ s) * deriv (fun R ↦ u R s) R₀ * s ^ 2) -
          (g σHat + ν) * (η R₀) ^ 2 * deriv η R₀ := by
      rw [show u R₀ (η R₀) = σHat from auxScaledProfile_at_eta hf h0Hat hHatBar hK0 hK_lt hR₀.le]
      ring
    exact ((h_int_da.sub h_cube_da).congr_of_eventuallyEq hev).congr_deriv hval
  refine ⟨h_deriv, (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi (n := 0)).mpr ⟨fun R hR ↦
    (h_deriv R hR).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h,
    contDiffOn_zero.mpr fun R₀ hR₀ ↦ ?_⟩⟩
  obtain ⟨A, δ, _, hA_lt, _, hR_sub, h_maps, hu_gt, hu_cont, hdu_cont⟩ := h_loc R₀ hR₀
  have hη₀ := auxEta_mem_Ioo hf h0Hat hHatBar hK0 hK_lt hR₀
  have hF_c : ContinuousOn (uncurry fun s R ↦
      derivWithin g (Ici σ₀) (u R s) * deriv (fun R' ↦ u R' s) R * s ^ 2)
      (Icc A 1 ×ˢ Icc (R₀ - δ) (R₀ + δ)) :=
    (((hA2.contDiffOn_g.continuousOn_derivWithin (uniqueDiffOn_Ici σ₀) le_rfl).comp hu_cont
      fun p hp ↦ (hu_gt p hp).le).mul hdu_cont).mul (continuousOn_fst.pow 2)
  have h_int_cont : ContinuousAt (fun R ↦ ∫ s in (η R)..1,
      derivWithin g (Ici σ₀) (u R s) * deriv (fun R' ↦ u R' s) R * s ^ 2) R₀ :=
    (intervalIntegral.continuousOn_integral_of_continuousOn hF_c (hη_c1.continuousOn.mono hR_sub)
      continuousOn_const h_maps fun _ _ ↦ ⟨hA_lt.le.trans hη₀.2.le, le_rfl⟩).continuousAt
      (Icc_mem_nhds (by linarith) (by linarith))
  have h_tot_cont : ContinuousAt (fun R ↦
      (∫ s in (η R)..1, derivWithin g (Ici σ₀) (u R s) * deriv (fun R' ↦ u R' s) R * s ^ 2) -
        (g σHat + ν) * (η R) ^ 2 * deriv η R) R₀ :=
    h_int_cont.sub ((continuousAt_const.mul ((hη_c1.continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds hR₀)).pow 2)).mul ((hη_c1.continuousOn_deriv_of_isOpen
        isOpen_Ioi le_rfl).continuousAt (isOpen_Ioi.mem_nhds hR₀)))
  have hev : (fun R ↦ (∫ s in (η R)..1,
      derivWithin g (Ici σ₀) (u R s) * deriv (fun R' ↦ u R' s) R * s ^ 2) -
      (g σHat + ν) * (η R) ^ 2 * deriv η R) =ᶠ[𝓝 R₀]
      deriv (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K) :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR₀) fun R hR ↦ (h_deriv R hR).deriv.symm
  exact (h_tot_cont.congr hev).continuousWithinAt

/-- Explicit `R`-derivative `(4.18)` of `auxGrowthFunc` for `R₀ > R_c` and `K ∈ [0, f(σ̂) / 3)`. -/
theorem hasDerivAt_auxGrowthFunc_R {f : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σHat σTilde σBar ν R₀ K : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde) (h0Hat : σ₀ < σHat)
    (hHatBar : σHat < σBar) (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat)
    (hR₀ : criticalRadius f σ₀ σHat σBar < R₀) :
    HasDerivAt (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K)
      ((∫ s in (auxEta f σ₀ σHat σBar R₀ K)..1,
          derivWithin g (Ici σ₀) (auxScaledProfile f σ₀ σHat σBar R₀ K s) *
            deriv (fun R ↦ auxScaledProfile f σ₀ σHat σBar R K s) R₀ * s ^ 2) -
        (g σHat + ν) * (auxEta f σ₀ σHat σBar R₀ K) ^ 2 *
          deriv (fun R ↦ auxEta f σ₀ σHat σBar R K) R₀) R₀ :=
  (auxGrowthFunc_deriv_R_aux g hf hA2 h0Hat hHatBar hK0 hK_lt).1 R₀ hR₀

/-- `C¹` regularity of `R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K` on `(R_c, +∞)`. -/
theorem contDiffOn_auxGrowthFunc_R {f : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σHat σTilde σBar ν K : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde) (h0Hat : σ₀ < σHat)
    (hHatBar : σHat < σBar) (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    ContDiffOn ℝ 1 (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K)
      (Ioi (criticalRadius f σ₀ σHat σBar)) :=
  (auxGrowthFunc_deriv_R_aux g hf hA2 h0Hat hHatBar hK0 hK_lt).2

/-- Joint `(R, K)` continuity of `auxGrowthFunc` and `∂_R auxGrowthFunc` on
`(R_c, +∞) × [0, f(σ̂) / 3)`. -/
theorem continuousOn_auxGrowthFunc_and_deriv_R_prod {f : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σHat σTilde σBar ν : ℝ} (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde)
    (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar) :
    let D := Ioi (criticalRadius f σ₀ σHat σBar) ×ˢ Ico (0 : ℝ) ((1 / 3 : ℝ) * f σHat)
    ContinuousOn (fun p : ℝ × ℝ ↦ auxGrowthFunc f g σ₀ σHat σBar ν p.1 p.2) D ∧
    ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R p.2) p.1) D := by
  set Rc := criticalRadius f σ₀ σHat σBar
  set D := Ioi Rc ×ˢ Ico (0 : ℝ) ((1 / 3 : ℝ) * f σHat)
  have hcont_F : ContinuousOn (fun p : ℝ × ℝ ↦ auxGrowthFunc f g σ₀ σHat σBar ν p.1 p.2) D := by
    intro ⟨R₀, K₀⟩ ⟨hR₀, hK₀⟩
    dsimp only at hR₀ hK₀
    obtain ⟨A, δ, hA_pos, hA_lt, hδ, hR_sub, hbox⟩ :=
      local_RK_integral_box hf h0Hat hHatBar hR₀ hK₀
    let t₁ := max 0 (K₀ - δ / 2)
    let t₂ := min (K₀ + δ / 2) ((K₀ + (1 / 3 : ℝ) * f σHat) / 2)
    have ht₁_nn : 0 ≤ t₁ := le_max_left _ _
    have ht₂_lt : t₂ < (1 / 3 : ℝ) * f σHat :=
      (min_le_right _ _).trans_lt (by linarith [hK₀.2])
    have ht₁_K₀ : t₁ ≤ K₀ := max_le hK₀.1 (by linarith)
    have hK₀_t₂ : K₀ < t₂ := lt_min (by linarith) (by linarith [hK₀.2])
    let V₀ := Icc (R₀ - δ / 2) (R₀ + δ / 2) ×ˢ Icc t₁ t₂
    have hV₀_sub : V₀ ⊆ D := fun ⟨R, K⟩ ⟨hR, hK⟩ ↦
      ⟨hR_sub ⟨by linarith [hR.1], by linarith [hR.2]⟩, ht₁_nn.trans hK.1, hK.2.trans_lt ht₂_lt⟩
    have hV₀_box : ∀ p ∈ V₀, auxEta f σ₀ σHat σBar p.1 p.2 ∈ Icc A 1 ∧
        ∀ s ∈ Icc A 1, σ₀ < auxScaledProfile f σ₀ σHat σBar p.1 p.2 s := fun ⟨R, K⟩ hp ↦ by
      have hK_ub : K - K₀ ≤ δ := by
        linarith [hp.2.2, min_le_left (K₀ + δ / 2) ((K₀ + (1 / 3 : ℝ) * f σHat) / 2)]
      have hK_lb : K₀ - K ≤ δ := by linarith [hp.2.1, le_max_right (0 : ℝ) (K₀ - δ / 2)]
      exact hbox R ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ K (hV₀_sub hp).2
        (abs_sub_le_iff.mpr ⟨hK_ub, hK_lb⟩)
    have hV₀_comp : IsCompact V₀ := isCompact_Icc.prod isCompact_Icc
    let Φ : ℝ → ℝ × ℝ → ℝ := fun s p ↦ g (auxScaledProfile f σ₀ σHat σBar p.1 p.2 s) * s ^ 2
    have hΦ_cont : ContinuousOn (uncurry Φ) (Icc A 1 ×ˢ V₀) := by
      have hu := (contDiffOn_auxScaledProfile_prod (σBar := σBar) hf h0Hat hHatBar).continuousOn
      have hu_comp : ContinuousOn
          (fun q : ℝ × ℝ × ℝ ↦ auxScaledProfile f σ₀ σHat σBar q.2.1 q.2.2 q.1)
          (Icc A 1 ×ˢ V₀) :=
        hu.comp (continuousOn_snd.fst.prodMk (continuousOn_snd.snd.prodMk continuousOn_fst))
          fun q hq ↦ ⟨(hV₀_sub hq.2).1, (hV₀_sub hq.2).2, hA_pos.trans_le hq.1.1⟩
      exact (hA2.contDiffOn_g.continuousOn.comp hu_comp fun q hq ↦
        ((hV₀_box q.2 hq.2).2 q.1 hq.1).le).mul (continuousOn_fst.pow 2)
    obtain ⟨m₀, _, hm₀⟩ := (isCompact_Icc.prod hV₀_comp).exists_isMaxOn
      ⟨(1, (R₀, K₀)), ⟨hA_lt.le.trans (auxEta_mem_Ioo hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀).2.le,
        le_rfl⟩, ⟨by linarith, by linarith⟩, ⟨ht₁_K₀, hK₀_t₂.le⟩⟩ hΦ_cont.norm
    have hΦ_unif : ∀ ε > 0, ∃ V ∈ 𝓝[V₀] (R₀, K₀), ∀ p ∈ V, ∀ s ∈ Icc A 1,
        |Φ s p - Φ s (R₀, K₀)| < ε := fun ε hε ↦ by
      have hunif := Metric.uniformContinuousOn_iff.mp
        ((isCompact_Icc.prod hV₀_comp).uniformContinuousOn_of_continuous hΦ_cont) ε hε
      obtain ⟨γ, hγ, hγ_bd⟩ := hunif
      refine ⟨V₀ ∩ Metric.ball (R₀, K₀) γ, inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hγ)), fun p hp s hs ↦ ?_⟩
      rw [← Real.dist_eq]
      exact hγ_bd (s, p) ⟨hs, hp.1⟩ (s, (R₀, K₀))
        ⟨hs, ⟨by linarith, by linarith⟩, ⟨ht₁_K₀, hK₀_t₂.le⟩⟩
        (by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hp.2)
    have h_int_c : ContinuousWithinAt
        (fun p : ℝ × ℝ ↦ ∫ s in (auxEta f σ₀ σHat σBar p.1 p.2)..1, Φ s p) V₀ (R₀, K₀) :=
      continuousWithinAt_integral_lower_prod hA_lt (fun p hp ↦ (hV₀_box p hp).1)
        ⟨⟨by linarith, by linarith⟩, ⟨ht₁_K₀, hK₀_t₂.le⟩⟩
        ((continuousOn_auxEta_prod (σBar := σBar) hf h0Hat hHatBar).mono hV₀_sub _
          ⟨⟨by linarith, by linarith⟩, ⟨ht₁_K₀, hK₀_t₂.le⟩⟩)
        hΦ_cont hΦ_unif ⟨|uncurry Φ m₀| + 1, by positivity, fun p hp s hs ↦
          (hm₀ (a := (s, p)) ⟨hs, hp⟩).trans (by dsimp [uncurry]; linarith)⟩
    have h_sub_c : ContinuousWithinAt
        (fun p : ℝ × ℝ ↦ (∫ s in (auxEta f σ₀ σHat σBar p.1 p.2)..1, Φ s p) -
          ν / 3 * (auxEta f σ₀ σHat σBar p.1 p.2) ^ 3) V₀ (R₀, K₀) :=
      h_int_c.sub (continuousWithinAt_const.mul
        (((continuousOn_auxEta_prod (σBar := σBar) hf h0Hat hHatBar).mono hV₀_sub _
          ⟨⟨by linarith, by linarith⟩, ⟨ht₁_K₀, hK₀_t₂.le⟩⟩).pow 3))
    have hV₀_nh : V₀ ∈ 𝓝[D] (R₀, K₀) := by
      have hsub2 : (Ioo (R₀ - δ / 2) (R₀ + δ / 2) ×ˢ Ioo t₁ t₂) ∩ D ⊆ V₀ := by
        rintro ⟨R, K⟩ ⟨⟨hR, hK⟩, _⟩
        exact ⟨⟨hR.1.le, hR.2.le⟩, ⟨hK.1.le, hK.2.le⟩⟩
      rcases eq_or_lt_of_le ht₁_K₀ with ht₁_eq | ht₁_lt
      · have h0_t1 : t₁ = 0 := by
          rcases max_cases (0 : ℝ) (K₀ - δ / 2) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · linarith
        refine mem_nhdsWithin.mpr ⟨Ioo (R₀ - δ / 2) (R₀ + δ / 2) ×ˢ Iio t₂,
          isOpen_Ioo.prod isOpen_Iio, ⟨⟨by linarith, by linarith⟩, hK₀_t₂⟩, ?_⟩
        rintro ⟨R, K⟩ ⟨⟨hR, hK2⟩, _, hK0, _⟩
        exact ⟨⟨hR.1.le, hR.2.le⟩, ⟨by linarith [hK0, h0_t1], hK2.le⟩⟩
      · refine mem_nhdsWithin.mpr ⟨Ioo (R₀ - δ / 2) (R₀ + δ / 2) ×ˢ Ioo t₁ t₂,
          isOpen_Ioo.prod isOpen_Ioo, ⟨⟨by linarith, by linarith⟩, ⟨ht₁_lt, hK₀_t₂⟩⟩, hsub2⟩
    have h_eq_V₀ : EqOn (fun p : ℝ × ℝ ↦ auxGrowthFunc f g σ₀ σHat σBar ν p.1 p.2)
        (fun p : ℝ × ℝ ↦ (∫ s in (auxEta f σ₀ σHat σBar p.1 p.2)..1, Φ s p) -
          ν / 3 * (auxEta f σ₀ σHat σBar p.1 p.2) ^ 3) V₀ := fun p hp ↦
      auxGrowthFunc_eq_unit g ν hf h0Hat hHatBar (hV₀_sub hp).1.le
    exact (h_sub_c.congr h_eq_V₀ (h_eq_V₀ ⟨⟨by linarith, by linarith⟩, ⟨ht₁_K₀, hK₀_t₂.le⟩⟩)
      ).mono_of_mem_nhdsWithin hV₀_nh
  have hcont_dR : ContinuousOn
      (fun p : ℝ × ℝ ↦ deriv (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R p.2) p.1) D := by
    intro ⟨R₀, K₀⟩ ⟨hR₀, hK₀⟩
    dsimp only at hR₀ hK₀
    obtain ⟨A, δ₀, hA_pos, hA_lt, hδ₀, hR_sub₀, hbox⟩ :=
      local_RK_integral_box hf h0Hat hHatBar hR₀ hK₀
    obtain ⟨φ, η_ext, U_ext, δ₁, hδ₁, hR_sub₁, _, hη_c1, hU_c1, h_ext⟩ :=
      exists_contDiffAt_auxEta_and_U (σBar := σBar) hf h0Hat hHatBar hR₀ hK₀
    set δ := min δ₀ δ₁
    have hδ : 0 < δ := lt_min hδ₀ hδ₁
    let t₁ := max 0 (K₀ - δ / 2)
    let t₂ := min (K₀ + δ / 2) ((K₀ + (1 / 3 : ℝ) * f σHat) / 2)
    have ht₁_nn : 0 ≤ t₁ := le_max_left _ _
    have ht₂_lt : t₂ < (1 / 3 : ℝ) * f σHat :=
      (min_le_right _ _).trans_lt (by linarith [hK₀.2])
    have ht₁_K₀ : t₁ ≤ K₀ := max_le hK₀.1 (by linarith)
    have hK₀_t₂ : K₀ < t₂ := lt_min (by linarith) (by linarith [hK₀.2])
    let V₀ := Icc (R₀ - δ / 2) (R₀ + δ / 2) ×ˢ Icc t₁ t₂
    have hV₀_sub : V₀ ⊆ D := fun ⟨R, K⟩ ⟨hR, hK⟩ ↦
      ⟨hR_sub₀ ⟨by linarith [hR.1, min_le_left δ₀ δ₁],
          by linarith [hR.2, min_le_left δ₀ δ₁]⟩,
        ht₁_nn.trans hK.1, hK.2.trans_lt ht₂_lt⟩
    have hV₀_open1 : ∀ p ∈ V₀, p ∈ Ioo (R₀ - δ₁) (R₀ + δ₁) ×ˢ Ioo (K₀ - δ₁) (K₀ + δ₁) :=
      fun ⟨R, K⟩ ⟨hR, hK⟩ ↦
      ⟨⟨by linarith [hR.1, min_le_right δ₀ δ₁], by linarith [hR.2, min_le_right δ₀ δ₁]⟩,
        ⟨by linarith [hK.1, le_max_right (0 : ℝ) (K₀ - δ / 2), min_le_right δ₀ δ₁],
         by linarith [hK.2, min_le_left (K₀ + δ / 2) ((K₀ + (1 / 3 : ℝ) * f σHat) / 2),
           min_le_right δ₀ δ₁]⟩⟩
    have hV₀_box : ∀ p ∈ V₀, auxEta f σ₀ σHat σBar p.1 p.2 ∈ Icc A 1 ∧
        ∀ s ∈ Icc A 1, σ₀ < auxScaledProfile f σ₀ σHat σBar p.1 p.2 s := fun ⟨R, K⟩ hp ↦ by
      have hK_ub : K - K₀ ≤ δ₀ := by
        linarith [hp.2.2, min_le_left (K₀ + δ / 2) ((K₀ + (1 / 3 : ℝ) * f σHat) / 2),
          min_le_left δ₀ δ₁]
      have hK_lb : K₀ - K ≤ δ₀ := by
        linarith [hp.2.1, le_max_right (0 : ℝ) (K₀ - δ / 2), min_le_left δ₀ δ₁]
      exact hbox R ⟨by linarith [hp.1.1, min_le_left δ₀ δ₁],
          by linarith [hp.1.2, min_le_left δ₀ δ₁]⟩ K (hV₀_sub hp).2
        (abs_sub_le_iff.mpr ⟨hK_ub, hK_lb⟩)
    have hV₀_comp : IsCompact V₀ := isCompact_Icc.prod isCompact_Icc
    let dη_ext : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ η_ext.uncurry p ((1 : ℝ), (0 : ℝ))
    let dU_ext : ℝ → ℝ × ℝ → ℝ := fun s p ↦
      fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ U_ext q.2.2 q.1 q.2.1) (p.1, p.2, s)
        ((1 : ℝ), (0 : ℝ), (0 : ℝ))
    have hdη_eq : ∀ p ∈ V₀,
        deriv (fun R ↦ auxEta f σ₀ σHat σBar R p.2) p.1 = dη_ext p := fun ⟨R, K⟩ hp ↦ by
      have hp1 := hV₀_open1 (R, K) hp
      have hev : (fun R' ↦ auxEta f σ₀ σHat σBar R' K) =ᶠ[𝓝 R] fun R' ↦ η_ext R' K := by
        filter_upwards [isOpen_Ioo.mem_nhds hp1.1] with R' hR'
        exact (h_ext R' hR' K ⟨hp1.2, (hV₀_sub hp).2.1⟩).2.1
      have hd := partial_fst_at hη_c1 (isOpen_Ioo.prod isOpen_Ioo) hp1
      exact (hd.congr_of_eventuallyEq hev).deriv
    have hdU_eq : ∀ p ∈ V₀, ∀ s ∈ Icc A 1,
        deriv (fun R ↦ auxScaledProfile f σ₀ σHat σBar R p.2 s) p.1 = dU_ext s p :=
      fun ⟨R, K⟩ hp s hs ↦ by
        have hp1 := hV₀_open1 (R, K) hp
        have hs0 : 0 < s := hA_pos.trans_le hs.1
        have hev : (fun R' ↦ auxScaledProfile f σ₀ σHat σBar R' K s) =ᶠ[𝓝 R]
            fun R' ↦ U_ext s R' K := by
          filter_upwards [isOpen_Ioo.mem_nhds hp1.1] with R' hR'
          exact (h_ext R' hR' K ⟨hp1.2, (hV₀_sub hp).2.1⟩).2.2 s hs0
        have hd := partial_fst3_at hU_c1 (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioi))
          ⟨hp1.1, hp1.2, hs0⟩
        exact (hd.congr_of_eventuallyEq hev).deriv
    have hdη_cont : ContinuousOn dη_ext V₀ :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        (hη_c1.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod isOpen_Ioo) le_rfl)).mono
        hV₀_open1
    have hdU_cont : ContinuousOn (uncurry dU_ext) (Icc A 1 ×ˢ V₀) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
        (hU_c1.continuousOn_fderiv_of_isOpen (isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioi))
          le_rfl)).comp
        (continuousOn_snd.fst.prodMk (continuousOn_snd.snd.prodMk continuousOn_fst))
        fun q hq ↦ ⟨(hV₀_open1 q.2 hq.2).1, (hV₀_open1 q.2 hq.2).2, hA_pos.trans_le hq.1.1⟩
    let Φ : ℝ → ℝ × ℝ → ℝ := fun s p ↦
      derivWithin g (Ici σ₀) (auxScaledProfile f σ₀ σHat σBar p.1 p.2 s) * dU_ext s p * s ^ 2
    have hΦ_cont : ContinuousOn (uncurry Φ) (Icc A 1 ×ˢ V₀) := by
      have hu := (contDiffOn_auxScaledProfile_prod (σBar := σBar) hf h0Hat hHatBar).continuousOn
      have hu_comp : ContinuousOn
          (fun q : ℝ × ℝ × ℝ ↦ auxScaledProfile f σ₀ σHat σBar q.2.1 q.2.2 q.1)
          (Icc A 1 ×ˢ V₀) :=
        hu.comp (continuousOn_snd.fst.prodMk (continuousOn_snd.snd.prodMk continuousOn_fst))
          fun q hq ↦ ⟨(hV₀_sub hq.2).1, (hV₀_sub hq.2).2, hA_pos.trans_le hq.1.1⟩
      exact (((hA2.contDiffOn_g.continuousOn_derivWithin (uniqueDiffOn_Ici σ₀) le_rfl).comp
        hu_comp fun q hq ↦ ((hV₀_box q.2 hq.2).2 q.1 hq.1).le).mul hdU_cont).mul
        (continuousOn_fst.pow 2)
    obtain ⟨m₀, _, hm₀⟩ := (isCompact_Icc.prod hV₀_comp).exists_isMaxOn
      ⟨(1, (R₀, K₀)), ⟨hA_lt.le.trans (auxEta_mem_Ioo hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀).2.le,
        le_rfl⟩, ⟨by linarith, by linarith⟩, ⟨ht₁_K₀, hK₀_t₂.le⟩⟩ hΦ_cont.norm
    have hΦ_unif : ∀ ε > 0, ∃ V ∈ 𝓝[V₀] (R₀, K₀), ∀ p ∈ V, ∀ s ∈ Icc A 1,
        |Φ s p - Φ s (R₀, K₀)| < ε := fun ε hε ↦ by
      have hunif := Metric.uniformContinuousOn_iff.mp
        ((isCompact_Icc.prod hV₀_comp).uniformContinuousOn_of_continuous hΦ_cont) ε hε
      obtain ⟨γ, hγ, hγ_bd⟩ := hunif
      refine ⟨V₀ ∩ Metric.ball (R₀, K₀) γ, inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hγ)), fun p hp s hs ↦ ?_⟩
      rw [← Real.dist_eq]
      exact hγ_bd (s, p) ⟨hs, hp.1⟩ (s, (R₀, K₀))
        ⟨hs, ⟨by linarith, by linarith⟩, ⟨ht₁_K₀, hK₀_t₂.le⟩⟩
        (by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hp.2)
    have h_int_c : ContinuousWithinAt
        (fun p : ℝ × ℝ ↦ ∫ s in (auxEta f σ₀ σHat σBar p.1 p.2)..1, Φ s p) V₀ (R₀, K₀) :=
      continuousWithinAt_integral_lower_prod hA_lt (fun p hp ↦ (hV₀_box p hp).1)
        ⟨⟨by linarith, by linarith⟩, ⟨ht₁_K₀, hK₀_t₂.le⟩⟩
        ((continuousOn_auxEta_prod (σBar := σBar) hf h0Hat hHatBar).mono hV₀_sub _
          ⟨⟨by linarith, by linarith⟩, ⟨ht₁_K₀, hK₀_t₂.le⟩⟩)
        hΦ_cont hΦ_unif ⟨|uncurry Φ m₀| + 1, by positivity, fun p hp s hs ↦
          (hm₀ (a := (s, p)) ⟨hs, hp⟩).trans (by dsimp [uncurry]; linarith)⟩
    have h_tot_c : ContinuousWithinAt
        (fun p : ℝ × ℝ ↦ (∫ s in (auxEta f σ₀ σHat σBar p.1 p.2)..1, Φ s p) -
          (g σHat + ν) * (auxEta f σ₀ σHat σBar p.1 p.2) ^ 2 * dη_ext p) V₀ (R₀, K₀) :=
      h_int_c.sub ((continuousWithinAt_const.mul
        (((continuousOn_auxEta_prod (σBar := σBar) hf h0Hat hHatBar).mono hV₀_sub _
          ⟨⟨by linarith, by linarith⟩, ⟨ht₁_K₀, hK₀_t₂.le⟩⟩).pow 2)).mul
        (hdη_cont _ ⟨⟨by linarith, by linarith⟩, ⟨ht₁_K₀, hK₀_t₂.le⟩⟩))
    have h_eq_V₀ : EqOn
        (fun p : ℝ × ℝ ↦ deriv (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R p.2) p.1)
        (fun p : ℝ × ℝ ↦ (∫ s in (auxEta f σ₀ σHat σBar p.1 p.2)..1, Φ s p) -
          (g σHat + ν) * (auxEta f σ₀ σHat σBar p.1 p.2) ^ 2 * dη_ext p) V₀ := fun p hp ↦ by
      have hpD := hV₀_sub hp
      dsimp only
      rw [(hasDerivAt_auxGrowthFunc_R g (ν := ν) hf hA2 h0Hat hHatBar hpD.2.1 hpD.2.2 hpD.1).deriv,
        hdη_eq p hp]
      congr 1
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (auxEta_mem_Ioo hf h0Hat hHatBar hpD.2.1 hpD.2.2 hpD.1).2.le] at hs
      rw [hdU_eq p hp s ⟨(hV₀_box p hp).1.1.trans hs.1, hs.2⟩]
    have hV₀_nh : V₀ ∈ 𝓝[D] (R₀, K₀) := by
      rcases eq_or_lt_of_le ht₁_K₀ with ht₁_eq | ht₁_lt
      · have h0_t1 : t₁ = 0 := by
          rcases max_cases (0 : ℝ) (K₀ - δ / 2) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h1
          · linarith
        refine mem_nhdsWithin.mpr ⟨Ioo (R₀ - δ / 2) (R₀ + δ / 2) ×ˢ Iio t₂,
          isOpen_Ioo.prod isOpen_Iio, ⟨⟨by linarith, by linarith⟩, hK₀_t₂⟩, ?_⟩
        rintro ⟨R, K⟩ ⟨⟨hR, hK2⟩, _, hK0, _⟩
        exact ⟨⟨hR.1.le, hR.2.le⟩, ⟨by linarith [hK0, h0_t1], hK2.le⟩⟩
      · refine mem_nhdsWithin.mpr ⟨Ioo (R₀ - δ / 2) (R₀ + δ / 2) ×ˢ Ioo t₁ t₂,
          isOpen_Ioo.prod isOpen_Ioo, ⟨⟨by linarith, by linarith⟩, ⟨ht₁_lt, hK₀_t₂⟩⟩, ?_⟩
        rintro ⟨R, K⟩ ⟨⟨hR, hK⟩, _⟩
        exact ⟨⟨hR.1.le, hR.2.le⟩, ⟨hK.1.le, hK.2.le⟩⟩
    exact (h_tot_c.congr h_eq_V₀ (h_eq_V₀ ⟨⟨by linarith, by linarith⟩,
      ⟨ht₁_K₀, hK₀_t₂.le⟩⟩)).mono_of_mem_nhdsWithin hV₀_nh
  exact ⟨hcont_F, hcont_dR⟩

/-- Negativity `∂_R F(R, K) < 0` (`(4.12)` second part and `(4.18)`) for all `R > R_c` and
`K ∈ [0, f(σ̂) / 3)` whenever `0 ≤ g(σ̂) + ν` (automatically satisfied under `(A3)`). -/
theorem deriv_auxGrowthFunc_R_neg {f : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σHat σTilde σBar ν R K : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde) (h0Hat : σ₀ < σHat)
    (hHatBar : σHat < σBar) (hgn : 0 ≤ g σHat + ν) (hK0 : 0 ≤ K)
    (hK_lt : K < (1 / 3 : ℝ) * f σHat) (hR : criticalRadius f σ₀ σHat σBar < R) :
    deriv (fun R' ↦ auxGrowthFunc f g σ₀ σHat σBar ν R' K) R < 0 := by
  rw [(hasDerivAt_auxGrowthFunc_R g hf hA2 h0Hat hHatBar hK0 hK_lt hR).deriv]
  set η := auxEta f σ₀ σHat σBar R K
  set u := auxScaledProfile f σ₀ σHat σBar R K
  have hη := auxEta_mem_Ioo hf h0Hat hHatBar hK0 hK_lt hR
  have h_var := aux_R_variation (σBar := σBar) hf h0Hat hHatBar hK0 hK_lt
  have hu_c1 := h_var.2.2.2.1
  have hu_cont : ContinuousOn u (Icc η 1) :=
    (auxScaledProfile_ode_and_bc hf h0Hat hHatBar hR hK0 hK_lt).2.1.continuousOn.mono
      Icc_subset_Ici_self
  have hdu_cont :
      ContinuousOn (fun s ↦ deriv (fun R' ↦ auxScaledProfile f σ₀ σHat σBar R' K s) R)
      (Icc η 1) := by
    refine ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp_continuousOn
      ((hu_c1.continuousOn_fderiv_of_isOpen (isOpen_Ioi.prod isOpen_Ioi) le_rfl).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun s (hs : s ∈ Icc η 1) ↦ ⟨hR, hη.1.trans_le hs.1⟩)).congr fun s hs ↦ ?_
    have hd := partial_fst_at hu_c1 (isOpen_Ioi.prod isOpen_Ioi)
      (show (R, s) ∈ Ioi (criticalRadius f σ₀ σHat σBar) ×ˢ Ioi 0 from
        ⟨hR, hη.1.trans_le hs.1⟩)
    exact hd.deriv
  have hd_neg := h_var.2.2.2.2.2.2 R hR
  have hu_eta := auxScaledProfile_at_eta hf h0Hat hHatBar hK0 hK_lt hR.le
  have hu01 : u η < u 1 := by
    change auxScaledProfile f σ₀ σHat σBar R K (auxEta f σ₀ σHat σBar R K) <
      auxScaledProfile f σ₀ σHat σBar R K 1
    rw [hu_eta, auxScaledProfile_at_one hf h0Hat hHatBar hK0 hK_lt hR.le]; exact hHatBar
  have h_pos_int : 0 < ∫ s in η..1,
      derivWithin g (Ici σ₀) (u s) *
        (-deriv (fun R' ↦ auxScaledProfile f σ₀ σHat σBar R' K s) R) * s ^ 2 := by
    obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope g hu01
      (hA2.contDiffOn_g.continuousOn.mono fun _ hx ↦ h0Hat.le.trans (hu_eta ▸ hx.1))
      fun x hx ↦ ((hA2.contDiffOn_g.differentiableOn one_ne_zero).differentiableAt
        (mem_nhds_iff.mpr ⟨Ioi σ₀, Ioi_subset_Ici_self, isOpen_Ioi,
          h0Hat.trans (hu_eta ▸ hx.1)⟩)).differentiableWithinAt
    have hmem_c : Ici σ₀ ∈ 𝓝 c :=
      mem_nhds_iff.mpr ⟨Ioi σ₀, Ioi_subset_Ici_self, isOpen_Ioi, h0Hat.trans (hu_eta ▸ hc.1)⟩
    have hc_pos : 0 < derivWithin g (Ici σ₀) c := by
      have hdg := ((hA2.contDiffOn_g.differentiableOn one_ne_zero).differentiableAt
        hmem_c).hasDerivAt
      rw [← derivWithin_of_mem_nhds hmem_c] at hdg
      rw [hdg.deriv] at hsl; rw [hsl]
      exact div_pos (sub_pos.mpr (hA2.strictMonoOn_g (h0Hat.le.trans hu_eta.ge)
        (h0Hat.le.trans (hu_eta.ge.trans hu01.le)) hu01)) (sub_pos.mpr hu01)
    obtain ⟨s₀, hs₀, hus₀⟩ := intermediate_value_Icc hη.2.le hu_cont (Ioo_subset_Icc_self hc)
    have hs₀_gt : η < s₀ := lt_of_le_of_ne hs₀.1 fun h0 ↦ by rw [← h0] at hus₀; linarith [hc.1]
    have hs₀_lt : s₀ < 1 := lt_of_le_of_ne hs₀.2 fun h1 ↦ by rw [h1] at hus₀; linarith [hc.2]
    refine intervalIntegral.integral_pos hη.2 ?_ (fun s hs ↦ ?_)
      ⟨s₀, hs₀, by
        have hus₀' : u s₀ = c := hus₀
        rw [hus₀']
        exact mul_pos (mul_pos hc_pos (neg_pos.mpr (hd_neg s₀ ⟨hs₀_gt, hs₀_lt⟩)))
          (sq_pos_of_pos (hη.1.trans hs₀_gt))⟩
    · exact (((hA2.contDiffOn_g.continuousOn_derivWithin (uniqueDiffOn_Ici σ₀) le_rfl).comp hu_cont
        fun s hs ↦ h0Hat.le.trans (auxScaledProfile_ge_sigmaHat hf h0Hat hHatBar hK0 hK_lt hR.le
          hs.1)).mul hdu_cont.neg).mul (continuousOn_id.pow 2)
    · have hdv_nn : 0 ≤ -deriv (fun R' ↦ auxScaledProfile f σ₀ σHat σBar R' K s) R := by
        rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
        · have hev : (fun R' ↦ auxScaledProfile f σ₀ σHat σBar R' K 1) =ᶠ[𝓝 R] fun _ ↦ σBar :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hR) fun R'
              (hR' : criticalRadius f σ₀ σHat σBar < R') ↦
              auxScaledProfile_at_one hf h0Hat hHatBar hK0 hK_lt hR'.le
          rw [(hasDerivAt_const R σBar |>.congr_of_eventuallyEq hev).deriv, neg_zero]
        · exact (neg_pos.mpr (hd_neg s ⟨hs.1, hs_lt⟩)).le
      exact mul_nonneg (mul_nonneg (hA2.strictMonoOn_g.monotoneOn.derivWithin_nonneg) hdv_nn)
        (sq_nonneg s)
  have h_neg_int : ∫ s in η..1, derivWithin g (Ici σ₀) (u s) *
      deriv (fun R' ↦ auxScaledProfile f σ₀ σHat σBar R' K s) R * s ^ 2 < 0 := by
    have heq : (fun s ↦ derivWithin g (Ici σ₀) (u s) *
        (-deriv (fun R' ↦ auxScaledProfile f σ₀ σHat σBar R' K s) R) * s ^ 2) =
        fun s ↦ -(derivWithin g (Ici σ₀) (u s) *
          deriv (fun R' ↦ auxScaledProfile f σ₀ σHat σBar R' K s) R * s ^ 2) := by
      ext s; ring
    rw [heq, intervalIntegral.integral_neg] at h_pos_int; linarith
  have h_bnd : 0 ≤ (g σHat + ν) * η ^ 2 * deriv (fun R' ↦ auxEta f σ₀ σHat σBar R' K) R :=
    mul_nonneg (mul_nonneg hgn (sq_nonneg η)) (h_var.2.2.2.2.1 R hR).2.le
  linarith

private lemma auxGrowthFunc_sub_Rc_bound {f : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σHat σTilde σBar : ℝ} (ν K b : ℝ) (hf : IsConsumptionRate f σ₀)
    (hA2 : ConditionA2 g σ₀ σTilde) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat)
    (hb : criticalRadius f σ₀ σHat σBar ≤ b) :
    ∃ K0 ≥ 0, ∀ R ∈ Icc (criticalRadius f σ₀ σHat σBar) b,
      auxCoreRadius f σ₀ σHat σBar R K ≤ 1 →
      |auxGrowthFunc f g σ₀ σHat σBar ν R K -
        auxGrowthFunc f g σ₀ σHat σBar ν (criticalRadius f σ₀ σHat σBar) K| ≤
        K0 * ((auxCoreRadius f σ₀ σHat σBar R K) ^ 2 +
          (auxEta f σ₀ σHat σBar R K) ^ 2 + |R - criticalRadius f σ₀ σHat σBar|) := by
  set Rc := criticalRadius f σ₀ σHat σBar
  have hRc_pos := criticalRadius_pos hf h0Hat hHatBar
  set T := max b 1; have hT0 : 0 ≤ T := by positivity
  set M := (1 / 3 : ℝ) * f σHat + 1
  have hM : 0 < M := by dsimp [M]; linarith [hf.pos h0Hat]
  obtain ⟨C₀, hC₀, hbound⟩ := shellIVP_sub_shellSolZero_le_mul_sq hf h0Hat.le hT0 hM.le
  set v₀ := shellSolZero f σ₀ σHat
  have hv₀_c2 := contDiff_evenShellSolZero hf σHat
  obtain ⟨Lv, hLv0, hLv⟩ := shellSolZero_lipschitz_Icc (σQ := σHat) hf le_rfl hT0
  set Vmax := v₀ T
  obtain ⟨Lg, hLg0, hLg⟩ := lipschitzOn_of_contDiffOn_Icc (a := σHat) (b := Vmax) h0Hat
    (lt_add_one Vmax) (hA2.contDiffOn_g.mono Ioi_subset_Ici_self)
  set Ug := max (g Vmax) (-g σHat) + 1
  have hUg0 : 0 ≤ Ug := by
    have h1 := le_max_right (g Vmax) (-g σHat); have h2 := le_max_left (g Vmax) (-g σHat)
    have h3 : g σHat ≤ g Vmax := hA2.strictMonoOn_g.monotoneOn h0Hat.le
      (h0Hat.le.trans (shellSolZero_ge_sigmaHat hf h0Hat.le hT0))
      (shellSolZero_ge_sigmaHat hf h0Hat.le hT0)
    dsimp [Ug]; linarith
  refine ⟨Lg * (C₀ + Lv) + Ug + |ν| / 3, by positivity, fun R hR hρ1 ↦ ?_⟩
  set ρ := auxCoreRadius f σ₀ σHat σBar R K; set η := auxEta f σ₀ σHat σBar R K
  have hR_pos := hRc_pos.trans_le hR.1
  have hρ0 := (auxRadius_auxCoreRadius hf h0Hat hHatBar hK0 hK_lt hR.1).1
  have hη0 := auxEta_nonneg hf h0Hat hHatBar hK0 hK_lt hR.1
  have hη1 := (auxEta_lt_one_of_le hf h0Hat hHatBar hK0 hK_lt hR.1).le
  have hRc_T : Rc ≤ T := hb.trans (le_max_left b 1)
  have h_ub_v₀ : ∀ r ∈ Icc 0 T, v₀ r ∈ Icc σHat Vmax := fun r hr ↦
    ⟨shellSolZero_ge_sigmaHat hf h0Hat.le hr.1,
      (strictMonoOn_shellSolZero hf h0Hat).monotoneOn hr.1 hT0 hr.2⟩
  have h_ub_u : ∀ s ∈ Icc η 1, auxScaledProfile f σ₀ σHat σBar R K s ∈ Icc σHat Vmax :=
    fun s hs ↦ ⟨auxScaledProfile_ge_sigmaHat hf h0Hat hHatBar hK0 hK_lt hR.1 hs.1, by
      calc auxScaledProfile f σ₀ σHat σBar R K s
          ≤ auxScaledProfile f σ₀ σHat σBar R K 1 :=
            (strictMonoOn_auxScaledProfile_s hf h0Hat hHatBar hK0 hK_lt hR.1).monotoneOn
              hs (right_mem_Icc.mpr hη1) hs.2
        _ = σBar := auxScaledProfile_at_one hf h0Hat hHatBar hK0 hK_lt hR.1
        _ = v₀ Rc := (shellSolZero_criticalRadius hf h0Hat hHatBar).symm
        _ ≤ Vmax := (strictMonoOn_shellSolZero hf h0Hat).monotoneOn hRc_pos.le hT0 hRc_T⟩
  have h_diff_u : ∀ s ∈ Icc η 1,
      |auxScaledProfile f σ₀ σHat σBar R K s - v₀ (s * Rc)| ≤ C₀ * ρ ^ 2 + Lv * |R - Rc| := by
    intro s hs
    have hsr : s * R ∈ Icc ρ (max T 1) := by
      refine ⟨?_, ((mul_le_of_le_one_left hR_pos.le hs.2).trans
        (hR.2.trans (le_max_left b 1))).trans (le_max_left T 1)⟩
      change auxCoreRadius f σ₀ σHat σBar R K ≤ s * R
      rw [← auxEta_mul_radius hf h0Hat hHatBar hR.1]
      exact mul_le_mul_of_nonneg_right hs.1 hR_pos.le
    have hS0 : 0 ≤ K * ρ := mul_nonneg hK0 hρ0
    have hS_le : K * ρ ≤ M * ρ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) hρ0
    have h1 := hbound ρ ⟨hρ0, hρ1⟩ (K * ρ) ⟨hS0, hS_le⟩ (s * R) hsr
    have h2 := hLv (s * R) ⟨mul_nonneg (hη0.trans hs.1) hR_pos.le,
        (mul_le_of_le_one_left hR_pos.le hs.2).trans (hR.2.trans (le_max_left b 1))⟩
      (s * Rc) ⟨mul_nonneg (hη0.trans hs.1) hRc_pos.le,
        (mul_le_of_le_one_left hRc_pos.le hs.2).trans hRc_T⟩
    have hmul : |s * R - s * Rc| ≤ |R - Rc| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (hη0.trans hs.1)]
      exact mul_le_of_le_one_left (abs_nonneg _) hs.2
    rw [auxScaledProfile_eq_auxProfile, auxProfile_def]
    exact (abs_sub_le _ (v₀ (s * R)) _).trans (add_le_add h1 (h2.trans
      (mul_le_mul_of_nonneg_left hmul hLv0)))
  have hu_cont : ContinuousOn (auxScaledProfile f σ₀ σHat σBar R K) (Icc η 1) := by
    have h_fn : auxScaledProfile f σ₀ σHat σBar R K =
        fun s ↦ shellIVP f σ₀ σHat ρ (K * ρ) (s * R) := funext fun s ↦ by
      rw [auxScaledProfile_eq_auxProfile, auxProfile_def]
    rw [h_fn]
    exact (contDiffOn_shellIVP_Ici hf σHat hρ0 (K * ρ)).continuousOn.comp
      (continuousOn_id.mul continuousOn_const) fun s hs ↦ by
        change auxCoreRadius f σ₀ σHat σBar R K ≤ s * R
        rw [← auxEta_mul_radius hf h0Hat hHatBar hR.1 (K := K)]
        exact mul_le_mul_of_nonneg_right hs.1 hR_pos.le
  have hc_F : ContinuousOn (fun s ↦ g (auxScaledProfile f σ₀ σHat σBar R K s) * s ^ 2) (Icc η 1) :=
    (hA2.contDiffOn_g.continuousOn.comp hu_cont
      fun s hs ↦ h0Hat.le.trans (h_ub_u s hs).1).mul (continuousOn_id.pow 2)
  have hc_F0 : ContinuousOn (fun s ↦ g (v₀ (s * Rc)) * s ^ 2) (Icc 0 1) :=
    (hA2.contDiffOn_g.continuousOn.comp ((hv₀_c2.continuous.comp_continuousOn
      (continuousOn_id.mul continuousOn_const)).congr fun s (hs : s ∈ Icc 0 1) ↦
        (evenShellSolZero_eq_of_nonneg f σ₀ σHat (mul_nonneg hs.1 hRc_pos.le)).symm)
      fun s (hs : s ∈ Icc 0 1) ↦ h0Hat.le.trans (h_ub_v₀ (s * Rc) ⟨mul_nonneg hs.1 hRc_pos.le,
        (mul_le_of_le_one_left hRc_pos.le hs.2).trans hRc_T⟩).1).mul (continuousOn_id.pow 2)
  have h_split : auxGrowthFunc f g σ₀ σHat σBar ν R K -
      auxGrowthFunc f g σ₀ σHat σBar ν Rc K =
      ((∫ s in η..1, (g (auxScaledProfile f σ₀ σHat σBar R K s) - g (v₀ (s * Rc))) * s ^ 2) -
        (∫ s in (0 : ℝ)..η, g (v₀ (s * Rc)) * s ^ 2)) - ν / 3 * η ^ 3 := by
    rw [auxGrowthFunc_eq_unit g ν hf h0Hat hHatBar hR.1,
      auxGrowthFunc_eq_unit g ν hf h0Hat hHatBar le_rfl,
      auxEta_at_criticalRadius, zero_pow (by decide), mul_zero, sub_zero]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((hc_F0.mono (Icc_subset_Icc_right hη1)).intervalIntegrable_of_Icc (μ := volume) hη0)
      ((hc_F0.mono (Icc_subset_Icc_left hη0)).intervalIntegrable_of_Icc (μ := volume) hη1)
    have hsub := intervalIntegral.integral_sub (hc_F.intervalIntegrable_of_Icc (μ := volume) hη1)
      ((hc_F0.mono (Icc_subset_Icc_left hη0)).intervalIntegrable_of_Icc (μ := volume) hη1)
    have hcongr : ∫ s in (0 : ℝ)..1, g (auxScaledProfile f σ₀ σHat σBar Rc K s) * s ^ 2 =
        ∫ s in (0 : ℝ)..1, g (v₀ (s * Rc)) * s ^ 2 :=
      intervalIntegral.integral_congr fun s _ ↦ by
        rw [auxScaledProfile_eq_auxProfile, auxCoreRadius_at_criticalRadius, auxProfile_def,
          shellIVP_of_nonpos f σ₀ σHat le_rfl]
    rw [hcongr, ← hadd]
    have hsub' : ∫ s in η..1,
          (g (auxScaledProfile f σ₀ σHat σBar R K s) - g (v₀ (s * Rc))) * s ^ 2 =
        (∫ s in η..1, g (auxScaledProfile f σ₀ σHat σBar R K s) * s ^ 2) -
        ∫ s in η..1, g (v₀ (s * Rc)) * s ^ 2 := by
      rw [← hsub]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    linarith
  have h_e1 :
      |∫ s in η..1, (g (auxScaledProfile f σ₀ σHat σBar R K s) - g (v₀ (s * Rc))) * s ^ 2| ≤
      Lg * (C₀ * ρ ^ 2 + Lv * |R - Rc|) := by
    have hcont_sub : ContinuousOn
        (fun s ↦ |(g (auxScaledProfile f σ₀ σHat σBar R K s) - g (v₀ (s * Rc))) * s ^ 2|)
        (Icc η 1) :=
      ((hc_F.fun_sub (hc_F0.mono (Icc_subset_Icc_left hη0))).abs).congr fun s _ ↦ by
        dsimp only; rw [sub_mul]
    refine (intervalIntegral.abs_integral_le_integral_abs hη1).trans ?_
    have hm := intervalIntegral.integral_mono_on (μ := volume) hη1
      (hcont_sub.intervalIntegrable_of_Icc hη1)
      intervalIntegrable_const fun s hs ↦ by
        have hv_mem := h_ub_v₀ (s * Rc) ⟨mul_nonneg (hη0.trans hs.1) hRc_pos.le,
          (mul_le_of_le_one_left hRc_pos.le hs.2).trans hRc_T⟩
        have hs2 : s ^ 2 ≤ 1 := by nlinarith [hη0.trans hs.1, hs.2]
        rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
        exact (mul_le_mul ((hLg _ (h_ub_u s hs) _ hv_mem).trans
          (mul_le_mul_of_nonneg_left (h_diff_u s hs) hLg0)) hs2
          (sq_nonneg s) (mul_nonneg hLg0 (add_nonneg (mul_nonneg hC₀.le (sq_nonneg ρ))
            (mul_nonneg hLv0 (abs_nonneg _))))).trans_eq (mul_one _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    exact hm.trans (mul_le_of_le_one_left (mul_nonneg hLg0 (add_nonneg (mul_nonneg hC₀.le
      (sq_nonneg ρ)) (mul_nonneg hLv0 (abs_nonneg _)))) (by linarith))
  have h_e2 : |∫ s in (0 : ℝ)..η, g (v₀ (s * Rc)) * s ^ 2| ≤ Ug * η ^ 3 := by
    refine (intervalIntegral.abs_integral_le_integral_abs hη0).trans ?_
    have hm := intervalIntegral.integral_mono_on (μ := volume) hη0
      ((hc_F0.mono (Icc_subset_Icc_right hη1)).abs.intervalIntegrable_of_Icc hη0)
      (intervalIntegrable_const (c := Ug * η ^ 2)) fun s hs ↦ by
        have hv_mem := h_ub_v₀ (s * Rc) ⟨mul_nonneg hs.1 hRc_pos.le,
          (mul_le_of_le_one_left hRc_pos.le (hs.2.trans hη1)).trans hRc_T⟩
        have hg1 := hA2.strictMonoOn_g.monotoneOn h0Hat.le (h0Hat.le.trans hv_mem.1) hv_mem.1
        have hg2 := hA2.strictMonoOn_g.monotoneOn (h0Hat.le.trans hv_mem.1)
          (h0Hat.le.trans (h_ub_v₀ T ⟨hT0, le_rfl⟩).1) hv_mem.2
        have hg_abs : |g (v₀ (s * Rc))| ≤ Ug := abs_le.mpr
          ⟨by linarith [le_max_right (g Vmax) (-g σHat)],
           by linarith [le_max_left (g Vmax) (-g σHat)]⟩
        have hs2 : s ^ 2 ≤ η ^ 2 := by nlinarith [hs.1, hs.2]
        rw [abs_mul, abs_of_nonneg (sq_nonneg s)]
        exact mul_le_mul hg_abs hs2 (sq_nonneg s) hUg0
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm
    exact hm.trans_eq (by dsimp [η]; ring)
  have hη3_le : η ^ 3 ≤ η ^ 2 := by nlinarith [hη0, hη1, sq_nonneg η]
  have h_tot : |auxGrowthFunc f g σ₀ σHat σBar ν R K -
      auxGrowthFunc f g σ₀ σHat σBar ν Rc K| ≤
      Lg * (C₀ * ρ ^ 2 + Lv * |R - Rc|) + (Ug + |ν| / 3) * η ^ 2 := by
    calc |auxGrowthFunc f g σ₀ σHat σBar ν R K - auxGrowthFunc f g σ₀ σHat σBar ν Rc K|
        ≤ |∫ s in η..1, (g (auxScaledProfile f σ₀ σHat σBar R K s) - g (v₀ (s * Rc))) * s ^ 2| +
          |∫ s in (0 : ℝ)..η, g (v₀ (s * Rc)) * s ^ 2| + |ν / 3 * η ^ 3| := by
          rw [h_split]; exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ Lg * (C₀ * ρ ^ 2 + Lv * |R - Rc|) + Ug * η ^ 3 + |ν| / 3 * η ^ 3 := by
          refine add_le_add (add_le_add h_e1 h_e2) ?_
          rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3),
            abs_of_nonneg (pow_nonneg hη0 3)]
      _ ≤ Lg * (C₀ * ρ ^ 2 + Lv * |R - Rc|) + (Ug + |ν| / 3) * η ^ 2 := by
          nlinarith [hη3_le, hUg0, abs_nonneg ν]
  have hρ2_nn : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hη2_nn : 0 ≤ η ^ 2 := sq_nonneg η
  have hR_nn : 0 ≤ |R - Rc| := abs_nonneg _
  nlinarith [mul_nonneg hLg0 hLv0, mul_nonneg hLg0 hC₀.le, hUg0, abs_nonneg ν]

/-- Continuity of `R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K` on `[R_c, +∞)` for fixed
`K ∈ [0, f(σ̂) / 3)`. -/
theorem continuousOn_auxGrowthFunc_R {f : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σHat σTilde σBar ν K : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde) (h0Hat : σ₀ < σHat)
    (hHatBar : σHat < σBar) (hK0 : 0 ≤ K) (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    ContinuousOn (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K)
      (Ici (criticalRadius f σ₀ σHat σBar)) := by
  intro R₀ hR₀
  rcases eq_or_lt_of_le hR₀ with rfl | hgt
  · refine continuousWithinAt_Ioi_iff_Ici.mp ?_
    set Rc := criticalRadius f σ₀ σHat σBar
    obtain ⟨K0, _, hbd⟩ := auxGrowthFunc_sub_Rc_bound g ν K (Rc + 1) hf hA2 h0Hat hHatBar hK0 hK_lt
      (by linarith)
    have hρ_lim : Tendsto (fun R ↦ auxCoreRadius f σ₀ σHat σBar R K) (𝓝[>] Rc) (𝓝 0) := by
      have h1 := ((continuousOn_auxCoreRadius_R (σBar := σBar) hf h0Hat hHatBar hK0 hK_lt Rc
        self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
      rwa [auxCoreRadius_at_criticalRadius] at h1
    have hη_lim : Tendsto (fun R ↦ auxEta f σ₀ σHat σBar R K) (𝓝[>] Rc) (𝓝 0) := by
      have h1 := ((continuousOn_auxEta_R (σBar := σBar) hf h0Hat hHatBar hK0 hK_lt Rc
        self_mem_Ici).mono Ioi_subset_Ici_self).tendsto
      rwa [auxEta_at_criticalRadius] at h1
    have h_zero : Tendsto (fun R ↦ K0 * ((auxCoreRadius f σ₀ σHat σBar R K) ^ 2 +
        (auxEta f σ₀ σHat σBar R K) ^ 2 + |R - Rc|)) (𝓝[>] Rc) (𝓝 0) := by
      have h1 : Tendsto (fun R ↦ (auxCoreRadius f σ₀ σHat σBar R K) ^ 2) (𝓝[>] Rc) (𝓝 0) := by
        simpa [Function.comp_def] using ((continuous_pow 2).tendsto 0).comp hρ_lim
      have h2 : Tendsto (fun R ↦ (auxEta f σ₀ σHat σBar R K) ^ 2) (𝓝[>] Rc) (𝓝 0) := by
        simpa [Function.comp_def] using ((continuous_pow 2).tendsto 0).comp hη_lim
      have h3 : Tendsto (fun R ↦ |R - Rc|) (𝓝[>] Rc) (𝓝 0) := by
        have hc : Continuous (fun R : ℝ ↦ |R - Rc|) := (continuous_id.sub continuous_const).abs
        simpa using (hc.tendsto Rc).mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds.mul ((h1.add h2).add h3))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by
        filter_upwards [self_mem_nhdsWithin,
          eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by linarith : Rc < Rc + 1)),
          hρ_lim (gt_mem_nhds one_pos)] with R hR hR1 hρ1
        simpa [Real.norm_eq_abs] using hbd R ⟨hR.le, hR1.le⟩ hρ1.le) h_zero)
  · exact ((contDiffOn_auxGrowthFunc_R g hf hA2 h0Hat hHatBar hK0 hK_lt).continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds hgt)).continuousWithinAt

/-- Strict anti-monotonicity of `R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K` on `[R_c, +∞)` for
fixed `K ∈ [0, f(σ̂) / 3)` whenever `0 ≤ g(σ̂) + ν`. -/
theorem strictAntiOn_auxGrowthFunc_R {f : ℝ → ℝ} (g : ℝ → ℝ) {σ₀ σHat σTilde σBar ν K : ℝ}
    (hf : IsConsumptionRate f σ₀) (hA2 : ConditionA2 g σ₀ σTilde) (h0Hat : σ₀ < σHat)
    (hHatBar : σHat < σBar) (hgn : 0 ≤ g σHat + ν) (hK0 : 0 ≤ K)
    (hK_lt : K < (1 / 3 : ℝ) * f σHat) :
    StrictAntiOn (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K)
      (Ici (criticalRadius f σ₀ σHat σBar)) :=
  strictAntiOn_of_deriv_neg (convex_Ici _)
    (continuousOn_auxGrowthFunc_R g hf hA2 h0Hat hHatBar hK0 hK_lt) fun _ hR ↦
      deriv_auxGrowthFunc_R_neg g hf hA2 h0Hat hHatBar hgn hK0 hK_lt (by rwa [interior_Ici] at hR)

/-! ### 4. `K`-Derivative `(4.16)`, Lemma 4.2, and Erratum 5 -/

/-- Relative (`Ici 0`) and interior (`0 < K₀`) `K`-derivative `(4.16)` of `auxGrowthFunc` at fixed
`R₀ > R_c` for `K₀ ∈ [0, f(σ̂) / 3)`. -/
theorem hasDerivWithinAt_auxGrowthFunc_K {f : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σHat σTilde σBar ν R₀ K₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (hA2 : ConditionA2 g σ₀ σTilde) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR₀ : criticalRadius f σ₀ σHat σBar < R₀) (hK₀ : K₀ ∈ Ico 0 ((1 / 3 : ℝ) * f σHat)) :
    let dK := (∫ s in (auxEta f σ₀ σHat σBar R₀ K₀)..1,
        derivWithin g (Ici σ₀) (auxScaledProfile f σ₀ σHat σBar R₀ K₀ s) *
          derivWithin (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K s) (Ici 0) K₀ * s ^ 2) -
      (g σHat + ν) * (auxEta f σ₀ σHat σBar R₀ K₀) ^ 2 *
        derivWithin (fun K ↦ auxEta f σ₀ σHat σBar R₀ K) (Ici 0) K₀
    HasDerivWithinAt (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K) dK (Ici 0) K₀ ∧
    derivWithin (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K) (Ici 0) K₀ = dK ∧
    (0 < K₀ →
      HasDerivAt (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K)
        ((∫ s in (auxEta f σ₀ σHat σBar R₀ K₀)..1,
            derivWithin g (Ici σ₀) (auxScaledProfile f σ₀ σHat σBar R₀ K₀ s) *
              deriv (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K s) K₀ * s ^ 2) -
          (g σHat + ν) * (auxEta f σ₀ σHat σBar R₀ K₀) ^ 2 *
            deriv (fun K ↦ auxEta f σ₀ σHat σBar R₀ K) K₀) K₀) := by
  dsimp only
  obtain ⟨A, δ, hA_pos, hA_lt, hδ, _, hbox⟩ :=
    local_RK_integral_box hf h0Hat hHatBar hR₀ hK₀
  set η : ℝ → ℝ := fun K ↦ auxEta f σ₀ σHat σBar R₀ K
  set u : ℝ → ℝ → ℝ := fun s K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K s
  set t₁ := max 0 (K₀ - δ / 2)
  set t₂ := min (K₀ + δ / 2) ((K₀ + (1 / 3 : ℝ) * f σHat) / 2)
  have ht₁_nn : 0 ≤ t₁ := le_max_left _ _
  have ht₂_lt : t₂ < (1 / 3 : ℝ) * f σHat := (min_le_right _ _).trans_lt (by linarith [hK₀.2])
  have ht₁_K₀ : t₁ ≤ K₀ := max_le hK₀.1 (by linarith)
  have hK₀_t₂ : K₀ < t₂ := lt_min (by linarith) (by linarith [hK₀.2])
  have h_sub_K : ∀ K ∈ Icc t₁ t₂, K ∈ Ico (0 : ℝ) ((1 / 3 : ℝ) * f σHat) := fun K hK ↦
    ⟨ht₁_nn.trans hK.1, hK.2.trans_lt ht₂_lt⟩
  have h_box_mem : ∀ K ∈ Icc t₁ t₂,
      η K ∈ Icc A 1 ∧ ∀ s ∈ Icc A 1, σ₀ < u s K := fun K hK ↦ by
    have hK_ub : K - K₀ ≤ δ := by
      linarith [hK.2, min_le_left (K₀ + δ / 2) ((K₀ + (1 / 3 : ℝ) * f σHat) / 2)]
    have hK_lb : K₀ - K ≤ δ := by linarith [hK.1, le_max_right (0 : ℝ) (K₀ - δ / 2)]
    exact hbox R₀ ⟨by linarith [hδ], by linarith [hδ]⟩ K (h_sub_K K hK)
      (abs_sub_le_iff.mpr ⟨hK_ub, hK_lb⟩)
  have hη₀ := auxEta_mem_Ioo hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀
  have hF_cont : ContinuousOn (uncurry fun s K ↦ g (u s K) * s ^ 2) (Icc A 1 ×ˢ Icc t₁ t₂) := by
    have hu_cont : ContinuousOn (uncurry u) (Icc A 1 ×ˢ Icc t₁ t₂) :=
      (contDiffOn_auxScaledProfile_prod (σBar := σBar) hf h0Hat hHatBar).continuousOn.comp
        (continuousOn_const.prodMk (continuousOn_snd.prodMk continuousOn_fst))
        fun p hp ↦ ⟨hR₀, h_sub_K p.2 hp.2, hA_pos.trans_le hp.1.1⟩
    exact (hA2.contDiffOn_g.continuousOn.comp hu_cont
      fun p hp ↦ ((h_box_mem p.2 hp.2).2 p.1 hp.1).le).mul (continuousOn_fst.pow 2)
  have hdu_cont : ContinuousOn
      (uncurry fun s K ↦ derivWithin (fun τ ↦ u s τ) (Ici 0) K) (Icc A 1 ×ˢ Icc t₁ t₂) :=
    (continuousOn_derivWithin_auxScaledProfile_K hf h0Hat hHatBar hR₀).comp
      (continuousOn_snd.prodMk continuousOn_fst)
      fun p hp ↦ ⟨h_sub_K p.2 hp.2, hA_pos.trans_le hp.1.1⟩
  have hFt_cont : ContinuousOn (uncurry fun s K ↦
      derivWithin g (Ici σ₀) (u s K) * derivWithin (fun τ ↦ u s τ) (Ici 0) K * s ^ 2)
      (Icc A 1 ×ˢ Icc t₁ t₂) := by
    have hu_cont : ContinuousOn (uncurry u) (Icc A 1 ×ˢ Icc t₁ t₂) :=
      (contDiffOn_auxScaledProfile_prod (σBar := σBar) hf h0Hat hHatBar).continuousOn.comp
        (continuousOn_const.prodMk (continuousOn_snd.prodMk continuousOn_fst))
        fun p hp ↦ ⟨hR₀, h_sub_K p.2 hp.2, hA_pos.trans_le hp.1.1⟩
    exact (((hA2.contDiffOn_g.continuousOn_derivWithin (uniqueDiffOn_Ici σ₀) le_rfl).comp hu_cont
      fun p hp ↦ ((h_box_mem p.2 hp.2).2 p.1 hp.1).le).mul hdu_cont).mul
      (continuousOn_fst.pow 2)
  have h_deriv_K : ∀ s ∈ Icc A 1, ∀ K ∈ Icc t₁ t₂,
      HasDerivWithinAt (fun τ ↦ g (u s τ) * s ^ 2)
        (derivWithin g (Ici σ₀) (u s K) * derivWithin (fun τ ↦ u s τ) (Ici 0) K * s ^ 2)
        (Icc t₁ t₂) K := by
    intro s hs K hK
    have hmem : Ici σ₀ ∈ 𝓝 (u s K) :=
      mem_nhds_iff.mpr ⟨Ioi σ₀, Ioi_subset_Ici_self, isOpen_Ioi, (h_box_mem K hK).2 s hs⟩
    have hdg := ((hA2.contDiffOn_g.differentiableOn one_ne_zero).differentiableAt
      hmem).hasDerivAt.congr_deriv (derivWithin_of_mem_nhds hmem).symm
    have hdu := ((hasDerivWithinAt_auxScaledProfile_K hf h0Hat hHatBar hR₀ (h_sub_K K hK)
      (hA_pos.trans_le hs.1)).1).mono fun _ (h : _ ∈ Icc t₁ t₂) ↦ ht₁_nn.trans h.1
    exact (hdg.comp_hasDerivWithinAt K hdu).mul_const (s ^ 2)
  have hη_dw : HasDerivWithinAt η (derivWithin η (Ici 0) K₀) (Icc t₁ t₂) K₀ :=
    ((hasDerivWithinAt_auxEta_K hf h0Hat hHatBar hR₀ hK₀).1).mono
      fun _ (h : _ ∈ Icc t₁ t₂) ↦ ht₁_nn.trans h.1
  have h_int_dw := intervalIntegral.hasDerivWithinAt_integral_lower_of_continuousOn hF_cont hFt_cont
    h_deriv_K ⟨hA_lt.le.trans hη₀.2.le, le_rfl⟩ ⟨ht₁_K₀, hK₀_t₂.le⟩
    (eventually_nhdsWithin_of_forall fun K hK ↦ (h_box_mem K hK).1) hη_dw
  have h_cube_dw : HasDerivWithinAt (fun K ↦ ν / 3 * (η K) ^ 3)
      (ν * (η K₀) ^ 2 * derivWithin η (Ici 0) K₀) (Icc t₁ t₂) K₀ :=
    ((hη_dw.pow 3).const_mul (ν / 3)).congr_deriv (by simp; ring)
  have h_sub_dw := h_int_dw.sub h_cube_dw
  have h_Icc_mem : Icc t₁ t₂ ∈ 𝓝[Ici (0 : ℝ)] K₀ := by
    rcases eq_or_lt_of_le ht₁_K₀ with ht₁_eq | ht₁_lt
    · have h0_t1 : t₁ = 0 := by
        rcases max_cases (0 : ℝ) (K₀ - δ / 2) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · linarith
      refine mem_nhdsWithin.mpr ⟨Iio t₂, isOpen_Iio, hK₀_t₂,
        fun K ⟨hK2, hK0⟩ ↦ ⟨by linarith [mem_Ici.mp hK0, h0_t1], hK2.le⟩⟩
    · refine mem_nhdsWithin.mpr ⟨Ioo t₁ t₂, isOpen_Ioo, ⟨ht₁_lt, hK₀_t₂⟩,
        fun K ⟨hK, _⟩ ↦ ⟨hK.1.le, hK.2.le⟩⟩
  have hev_eq : (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K) =ᶠ[𝓝[Icc t₁ t₂] K₀]
      fun K ↦ (∫ s in (η K)..1, g (u s K) * s ^ 2) - ν / 3 * (η K) ^ 3 :=
    eventually_nhdsWithin_of_forall fun K _ ↦
      auxGrowthFunc_eq_unit g ν hf h0Hat hHatBar hR₀.le
  have hval : (-(g (u (η K₀) K₀) * (η K₀) ^ 2) * derivWithin η (Ici 0) K₀ +
      ∫ s in (η K₀)..1,
        derivWithin g (Ici σ₀) (u s K₀) * derivWithin (fun τ ↦ u s τ) (Ici 0) K₀ * s ^ 2) -
      ν * (η K₀) ^ 2 * derivWithin η (Ici 0) K₀ =
      (∫ s in (η K₀)..1,
        derivWithin g (Ici σ₀) (u s K₀) * derivWithin (fun τ ↦ u s τ) (Ici 0) K₀ * s ^ 2) -
        (g σHat + ν) * (η K₀) ^ 2 * derivWithin η (Ici 0) K₀ := by
    rw [show u (η K₀) K₀ = σHat from auxScaledProfile_at_eta hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀.le]
    ring
  have hdw_Ici : HasDerivWithinAt (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K)
      ((∫ s in (η K₀)..1,
        derivWithin g (Ici σ₀) (u s K₀) * derivWithin (fun τ ↦ u s τ) (Ici 0) K₀ * s ^ 2) -
        (g σHat + ν) * (η K₀) ^ 2 * derivWithin η (Ici 0) K₀) (Ici 0) K₀ :=
    ((h_sub_dw.congr_of_eventuallyEq hev_eq
      (auxGrowthFunc_eq_unit g ν hf h0Hat hHatBar hR₀.le)).congr_deriv
      hval).mono_of_mem_nhdsWithin h_Icc_mem
  refine ⟨hdw_Ici, hdw_Ici.derivWithin (uniqueDiffOn_Ici 0 K₀ hK₀.1), fun hK₀_pos ↦ ?_⟩
  have hda := hdw_Ici.hasDerivAt (Ici_mem_nhds hK₀_pos)
  refine hda.congr_deriv ?_
  have hη_da : derivWithin η (Ici 0) K₀ = deriv η K₀ :=
    derivWithin_of_mem_nhds (Ici_mem_nhds hK₀_pos)
  rw [hη_da]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hK₀_pos)]

/-- Continuity of `K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K` on `[0, f(σ̂) / 3)` at fixed
`R₀ > R_c`. -/
theorem continuousOn_auxGrowthFunc_K {f : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σHat σTilde σBar ν R₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (hA2 : ConditionA2 g σ₀ σTilde) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR₀ : criticalRadius f σ₀ σHat σBar < R₀) :
    ContinuousOn (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K)
      (Ico 0 ((1 / 3 : ℝ) * f σHat)) := by
  intro K₀ hK₀
  exact (hasDerivWithinAt_auxGrowthFunc_K g hf hA2 h0Hat hHatBar hR₀ hK₀).1.continuousWithinAt.mono
    fun _ h ↦ h.1

/-- Sharp negativity `∂_K F(R₀, K₀) < 0` on the open interval `K₀ ∈ (0, f(σ̂) / 3)` whenever
`0 ≤ g(σ̂) + ν` (automatically satisfied under `(A3)`). -/
theorem derivWithin_auxGrowthFunc_K_neg_of_pos {f : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σHat σTilde σBar ν R₀ K₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (hA2 : ConditionA2 g σ₀ σTilde) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hgn : 0 ≤ g σHat + ν) (hR₀ : criticalRadius f σ₀ σHat σBar < R₀)
    (hK₀ : K₀ ∈ Ioo 0 ((1 / 3 : ℝ) * f σHat)) :
    derivWithin (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K) (Ici 0) K₀ < 0 ∧
      deriv (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K) K₀ < 0 := by
  have hK_mem : K₀ ∈ Ico 0 ((1 / 3 : ℝ) * f σHat) := ⟨hK₀.1.le, hK₀.2⟩
  obtain ⟨_, hdw_eq, hda⟩ :=
    hasDerivWithinAt_auxGrowthFunc_K g (ν := ν) hf hA2 h0Hat hHatBar hR₀ hK_mem
  have hda' := hda hK₀.1
  have hvar := aux_K_variation (σBar := σBar) hf h0Hat hHatBar hR₀ hK_mem
  set η := auxEta f σ₀ σHat σBar R₀ K₀
  set u := auxScaledProfile f σ₀ σHat σBar R₀ K₀
  set v : ℝ → ℝ := fun s ↦ derivWithin (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K s) (Ici 0) K₀
  set ζ := derivWithin (fun K ↦ auxEta f σ₀ σHat σBar R₀ K) (Ici 0) K₀
  have hη_mem := auxEta_mem_Ioo hf h0Hat hHatBar hK_mem.1 hK_mem.2 hR₀
  have hu_cont : ContinuousOn u (Icc η 1) :=
    (auxScaledProfile_ode_and_bc hf h0Hat hHatBar hR₀ hK_mem.1 hK_mem.2).2.1.continuousOn.mono
      Icc_subset_Ici_self
  have hv_cont : ContinuousOn v (Icc η 1) := hvar.2.1.continuousOn.mono Icc_subset_Ici_self
  have hv_neg : ∀ s ∈ Ioo η 1, v s < 0 := hvar.2.2.2.2.2.2.2.2 hK₀.1
  have hu_eta := auxScaledProfile_at_eta hf h0Hat hHatBar hK_mem.1 hK_mem.2 hR₀.le
  have hu01 : u η < u 1 := by
    change auxScaledProfile f σ₀ σHat σBar R₀ K₀ (auxEta f σ₀ σHat σBar R₀ K₀) <
      auxScaledProfile f σ₀ σHat σBar R₀ K₀ 1
    rw [hu_eta, auxScaledProfile_at_one hf h0Hat hHatBar hK_mem.1 hK_mem.2 hR₀.le]; exact hHatBar
  have h_pos_int : 0 < ∫ s in η..1, derivWithin g (Ici σ₀) (u s) * (-v s) * s ^ 2 := by
    obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope g hu01
      (hA2.contDiffOn_g.continuousOn.mono fun _ hx ↦ h0Hat.le.trans (hu_eta ▸ hx.1))
      fun x hx ↦ ((hA2.contDiffOn_g.differentiableOn one_ne_zero).differentiableAt
        (mem_nhds_iff.mpr ⟨Ioi σ₀, Ioi_subset_Ici_self, isOpen_Ioi,
          h0Hat.trans (hu_eta ▸ hx.1)⟩)).differentiableWithinAt
    have hmem_c : Ici σ₀ ∈ 𝓝 c :=
      mem_nhds_iff.mpr ⟨Ioi σ₀, Ioi_subset_Ici_self, isOpen_Ioi, h0Hat.trans (hu_eta ▸ hc.1)⟩
    have hc_pos : 0 < derivWithin g (Ici σ₀) c := by
      have hdg := ((hA2.contDiffOn_g.differentiableOn one_ne_zero).differentiableAt
        hmem_c).hasDerivAt
      rw [← derivWithin_of_mem_nhds hmem_c] at hdg
      rw [hdg.deriv] at hsl; rw [hsl]
      exact div_pos (sub_pos.mpr (hA2.strictMonoOn_g (h0Hat.le.trans hu_eta.ge)
        (h0Hat.le.trans (hu_eta.ge.trans hu01.le)) hu01)) (sub_pos.mpr hu01)
    obtain ⟨s₀, hs₀, hus₀⟩ := intermediate_value_Icc hη_mem.2.le hu_cont (Ioo_subset_Icc_self hc)
    have hs₀_gt : η < s₀ := lt_of_le_of_ne hs₀.1 fun h0 ↦ by rw [← h0] at hus₀; linarith [hc.1]
    have hs₀_lt : s₀ < 1 := lt_of_le_of_ne hs₀.2 fun h1 ↦ by rw [h1] at hus₀; linarith [hc.2]
    refine intervalIntegral.integral_pos hη_mem.2 ?_ (fun s hs ↦ ?_)
      ⟨s₀, hs₀, by
        have hus₀' : u s₀ = c := hus₀
        rw [hus₀']
        exact mul_pos (mul_pos hc_pos (neg_pos.mpr (hv_neg s₀ ⟨hs₀_gt, hs₀_lt⟩)))
          (sq_pos_of_pos (hη_mem.1.trans hs₀_gt))⟩
    · exact (((hA2.contDiffOn_g.continuousOn_derivWithin (uniqueDiffOn_Ici σ₀) le_rfl).comp hu_cont
        fun s hs ↦ h0Hat.le.trans (auxScaledProfile_ge_sigmaHat hf h0Hat hHatBar hK_mem.1
          hK_mem.2 hR₀.le hs.1)).mul hv_cont.neg).mul (continuousOn_id.pow 2)
    · have hv_nn : 0 ≤ -v s := by
        rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
        · rw [show v 1 = 0 from hvar.2.2.1, neg_zero]
        · exact (neg_pos.mpr (hv_neg s ⟨hs.1, hs_lt⟩)).le
      exact mul_nonneg (mul_nonneg (hA2.strictMonoOn_g.monotoneOn.derivWithin_nonneg) hv_nn)
        (sq_nonneg s)
  have h_neg_int : ∫ s in η..1, derivWithin g (Ici σ₀) (u s) * v s * s ^ 2 < 0 := by
    have heq : (fun s ↦ derivWithin g (Ici σ₀) (u s) * (-v s) * s ^ 2) =
        fun s ↦ -(derivWithin g (Ici σ₀) (u s) * v s * s ^ 2) := by ext s; ring
    rw [heq, intervalIntegral.integral_neg] at h_pos_int; linarith
  have h_bnd : 0 ≤ (g σHat + ν) * η ^ 2 * ζ :=
    mul_nonneg (mul_nonneg hgn (sq_nonneg η)) hvar.1.le
  have hdw_neg : derivWithin (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K) (Ici 0) K₀ < 0 := by
    rw [hdw_eq]; linarith
  have hda_eq : deriv (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K) K₀ =
      derivWithin (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K) (Ici 0) K₀ :=
    (derivWithin_of_mem_nhds (Ici_mem_nhds hK₀.1)).symm
  exact ⟨hdw_neg, hda_eq ▸ hdw_neg⟩

/-- Exact value of the right derivative at `K = 0`:
`∂_K⁺ F(R₀, 0) = -(g(σ̂) + ν) η(R₀, 0)³ / f(σ̂)` (Erratum 5). In particular, `∂_K⁺ F(R₀, 0) < 0`
when `0 < g(σ̂) + ν` and `∂_K⁺ F(R₀, 0) = 0` when `g(σ̂) + ν = 0`. -/
theorem derivWithin_auxGrowthFunc_K_zero {f : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σHat σTilde σBar ν R₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (hA2 : ConditionA2 g σ₀ σTilde) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hR₀ : criticalRadius f σ₀ σHat σBar < R₀) :
    derivWithin (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K) (Ici 0) 0 =
      -((g σHat + ν) * (auxEta f σ₀ σHat σBar R₀ 0) ^ 3 / f σHat) := by
  have hf_pos := hf.pos h0Hat
  have hK₀ : (0 : ℝ) ∈ Ico 0 ((1 / 3 : ℝ) * f σHat) := ⟨le_rfl, by positivity⟩
  obtain ⟨_, hdw_eq, _⟩ :=
    hasDerivWithinAt_auxGrowthFunc_K g (ν := ν) hf hA2 h0Hat hHatBar hR₀ hK₀
  have hvar := aux_K_variation (σBar := σBar) hf h0Hat hHatBar hR₀ hK₀
  obtain ⟨hv_zero, hζ_eq⟩ := hvar.2.2.2.2.2.2.2.1 rfl
  have hη_mem := auxEta_mem_Ioo hf h0Hat hHatBar hK₀.1 hK₀.2 hR₀
  have hint_zero : ∫ s in (auxEta f σ₀ σHat σBar R₀ 0)..1,
      derivWithin g (Ici σ₀) (auxScaledProfile f σ₀ σHat σBar R₀ 0 s) *
        derivWithin (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K s) (Ici 0) 0 * s ^ 2 = 0 := by
    have heq : ∫ s in (auxEta f σ₀ σHat σBar R₀ 0)..1,
          derivWithin g (Ici σ₀) (auxScaledProfile f σ₀ σHat σBar R₀ 0 s) *
            derivWithin (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K s) (Ici 0) 0 * s ^ 2 =
        ∫ _ in (auxEta f σ₀ σHat σBar R₀ 0)..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hη_mem.2.le] at hs
      have hvs : derivWithin (fun K ↦ auxScaledProfile f σ₀ σHat σBar R₀ K s) (Ici 0) 0 = 0 :=
        hv_zero s hs
      rw [hvs, mul_zero, zero_mul]
    rw [heq, intervalIntegral.integral_zero]
  rw [hdw_eq, hint_zero, hζ_eq, zero_sub]
  ring

/-- Unconditional strict decrease of `K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K` on
`[0, f(σ̂) / 3)` whenever `0 ≤ g(σ̂) + ν`. -/
theorem strictAntiOn_auxGrowthFunc_K {f : ℝ → ℝ} (g : ℝ → ℝ)
    {σ₀ σHat σTilde σBar ν R₀ : ℝ} (hf : IsConsumptionRate f σ₀)
    (hA2 : ConditionA2 g σ₀ σTilde) (h0Hat : σ₀ < σHat) (hHatBar : σHat < σBar)
    (hgn : 0 ≤ g σHat + ν) (hR₀ : criticalRadius f σ₀ σHat σBar < R₀) :
    StrictAntiOn (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R₀ K)
      (Ico 0 ((1 / 3 : ℝ) * f σHat)) :=
  strictAntiOn_of_deriv_neg (convex_Ico 0 ((1 / 3 : ℝ) * f σHat))
    (continuousOn_auxGrowthFunc_K g hf hA2 h0Hat hHatBar hR₀) fun K hK ↦ by
      rw [interior_Ico] at hK
      exact (derivWithin_auxGrowthFunc_K_neg_of_pos g hf hA2 h0Hat hHatBar hgn hR₀ hK).2

/-- Sharp Lemma 4.2: under `(A1)`–`(A3)` and `σ^* < σ̄`, for every `R > R_c`:
- `K ↦ F(R, K)` is strictly decreasing on `[0, f(σ̂) / 3)`, with `∂_K F(R, K) < 0` on
  `(0, f(σ̂) / 3)`, and `∂_K⁺ F(R, 0) = -(g(σ̂) + ν) η(R, 0)³ / f(σ̂)` (which is `< 0` iff
  `0 < g(σ̂) + ν`, and `= 0` when `g(σ̂) + ν = 0`);
- `R ↦ F(R, K)` is strictly decreasing on `[R_c, +∞)` with `∂_R F(R, K) < 0` for all `R > R_c`
  and `K ∈ [0, f(σ̂) / 3)`. -/
theorem lem4_2 {f h g : ℝ → ℝ} {σ₀ σHat σTilde σBar ν : ℝ}
    (hA1 : ConditionA1 f h σ₀ σHat) (hA2 : ConditionA2 g σ₀ σTilde)
    (hA3 : ConditionA3 g σ₀ σHat σTilde ν) (h_star : criticalNutrient f g σ₀ σHat < σBar) :
    let Rc := criticalRadius f σ₀ σHat σBar
    (∀ R > Rc,
      StrictAntiOn (fun K ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K)
        (Ico 0 ((1 / 3 : ℝ) * f σHat)) ∧
      (∀ K ∈ Ioo 0 ((1 / 3 : ℝ) * f σHat),
        deriv (fun K' ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K') K < 0) ∧
      derivWithin (fun K' ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K') (Ici 0) 0 =
        -((g σHat + ν) * (auxEta f σ₀ σHat σBar R 0) ^ 3 / f σHat) ∧
      (0 < g σHat + ν →
        derivWithin (fun K' ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K') (Ici 0) 0 < 0)) ∧
    (∀ K ∈ Ico 0 ((1 / 3 : ℝ) * f σHat),
      StrictAntiOn (fun R ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K) (Ici Rc) ∧
      ∀ R > Rc, deriv (fun R' ↦ auxGrowthFunc f g σ₀ σHat σBar ν R' K) R < 0) := by
  have hf := hA1.isConsumptionRate_f
  have h0Hat := hA3.sigma0_lt_sigmaQ
  have hHatTilde := hA3.sigmaQ_lt_sigmaTilde
  have hHatBar : σHat < σBar :=
    hHatTilde.trans ((sigmaTilde_lt_criticalNutrient hf hA2 h0Hat hHatTilde).trans h_star)
  refine ⟨fun R hR ↦ ⟨strictAntiOn_auxGrowthFunc_K g hf hA2 h0Hat hHatBar
      hA3.g_sigmaQ_add_nu_nonneg hR,
    fun K hK ↦ (derivWithin_auxGrowthFunc_K_neg_of_pos g hf hA2 h0Hat hHatBar
      hA3.g_sigmaQ_add_nu_nonneg hR hK).2,
    derivWithin_auxGrowthFunc_K_zero g hf hA2 h0Hat hHatBar hR,
    fun hpos ↦ by
      rw [derivWithin_auxGrowthFunc_K_zero g hf hA2 h0Hat hHatBar hR]
      have hη_pos := (auxEta_mem_Ioo hf h0Hat hHatBar le_rfl (by have := hf.pos h0Hat; positivity)
        hR).1
      have hf_pos := hf.pos h0Hat
      have hnum : 0 < (g σHat + ν) * (auxEta f σ₀ σHat σBar R 0) ^ 3 / f σHat := by positivity
      linarith⟩,
    fun K hK ↦ ⟨strictAntiOn_auxGrowthFunc_R g hf hA2 h0Hat hHatBar
        hA3.g_sigmaQ_add_nu_nonneg hK.1 hK.2,
      fun R hR ↦ deriv_auxGrowthFunc_R_neg g hf hA2 h0Hat hHatBar
        hA3.g_sigmaQ_add_nu_nonneg hK.1 hK.2 hR⟩⟩

/-- Concrete non-vacuous counterexample for Erratum 5 (`(4.12)` and `(4.20)` at `K = 0` when
`g(σ̂) + ν = 0`): under `(A1)`–`(A3)` and `σ^* < σ̄`, taking `f(s) = s`, `h(s) = s / 2`,
`g(s) = s - 2`, `σ₀ = 0`, `σ̂ = 1`, `σ̃ = 2`, `ν = 1`, `σ̄ = shellSolZero f 0 1 8`, and
`R = 9 > R_c = 8`, we have `g(σ̂) + ν = 0` and `∂_K⁺ F(R, 0) = 0`, contradicting strict
negativity `∂_K F(R, 0) < 0` claimed in `(4.12)`. -/
theorem errata_lem4_2_counterexample :
    let f := linearConsumption 1 0; let h := linearConsumption (1 / 2) 0
    let g := linearProliferation 1 2; let σ₀ : ℝ := 0; let σHat : ℝ := 1
    let σTilde : ℝ := 2; let ν : ℝ := 1; let σBar := shellSolZero f σ₀ σHat 8
    let R : ℝ := 9
    ConditionA1 f h σ₀ σHat ∧ ConditionA2 g σ₀ σTilde ∧ ConditionA3 g σ₀ σHat σTilde ν ∧
      criticalNutrient f g σ₀ σHat < σBar ∧
      criticalRadius f σ₀ σHat σBar < R ∧ (0 : ℝ) ∈ Ico 0 ((1 / 3 : ℝ) * f σHat) ∧
      derivWithin (fun K' ↦ auxGrowthFunc f g σ₀ σHat σBar ν R K') (Ici 0) 0 = 0 := by
  dsimp only
  let f := linearConsumption 1 0; let h := linearConsumption (1 / 2) 0
  let g := linearProliferation 1 2; let σBar := shellSolZero f 0 1 8
  have hA1 : ConditionA1 f h 0 1 := conditionA1_linear (by norm_num) (by norm_num) (by norm_num)
  have hA2 : ConditionA2 g 0 2 := conditionA2_linear (by norm_num) (by norm_num)
  have hA3 : ConditionA3 g 0 1 2 1 :=
    conditionA3_linear (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h_star : criticalNutrient f g 0 1 < σBar := linear_eight_gt_criticalNutrient
  have hBar0 : (1 : ℝ) < σBar :=
    one_lt_two.trans ((sigmaTilde_lt_criticalNutrient hA1.isConsumptionRate_f hA2 zero_lt_one
      one_lt_two).trans h_star)
  have hRc_eq : criticalRadius f 0 1 σBar = 8 :=
    (eq_criticalRadius_of_eq hA1.isConsumptionRate_f zero_lt_one hBar0 (by norm_num) rfl).symm
  have hR_gt : criticalRadius f 0 1 σBar < 9 := by rw [hRc_eq]; norm_num
  have h0_mem : (0 : ℝ) ∈ Ico 0 ((1 / 3 : ℝ) * f 1) :=
    ⟨le_rfl, by have := hA1.isConsumptionRate_f.pos zero_lt_one; positivity⟩
  have hderiv0 := derivWithin_auxGrowthFunc_K_zero g hA1.isConsumptionRate_f hA2 zero_lt_one hBar0
    hR_gt (ν := 1)
  have hgn0 : g 1 + 1 = 0 := by simp [g, linearProliferation_apply]; norm_num
  rw [hgn0, zero_mul, zero_div, neg_zero] at hderiv0
  exact ⟨hA1, hA2, hA3, h_star, hR_gt, h0_mem, hderiv0⟩

end Papers.arxiv_2501_04212
