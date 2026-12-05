module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.CharacteristicNullBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Maximal Solutions and Blow-Up Alternative for the Free-Endpoint Rod IBVP

Local existence, continuation from `L^∞` bounds, maximal `C^1` characteristic existence,
uniqueness, and `L^∞` blow-up alternative (`Theorem \ref{GWPBA}`, Appendix B) for the
free-endpoint rigid rod IBVP (`\label{IBVP}`), formalized from Simão Correia, José Natário, and
Jorge Drumond Silva, *"Elastic rigid rod in an expanding universe"*, `arXiv:2507.21227v1`.

## Main declarations

- `Papers.«arxiv-2507.21227».exists_isMaximalSolutionIBVP`: maximal `C^1` characteristic solution
  `(T, u)` of `\eqref{IBVP}` for continuous `K` on `[0, ∞) × [0, 1]`.
- `Papers.«arxiv-2507.21227».isMaximalSolutionIBVP_blowup_alternative`: either `T = ⊤` or
  `BlowsUpAt u T.toReal`.
- `Papers.«arxiv-2507.21227».isMaximalSolutionIBVP_global_of_bdd`: global existence `T = ⊤` from
  a uniform bound on `spatialSupNorm u τ`.
- `Papers.«arxiv-2507.21227».isMaximalSolutionIBVP_unique`: uniqueness of maximal solutions.

## Source correspondence

- `Expanding_rod.tex`, Appendix B (`\label{appendixB}`, lines 851–1044): Theorem `\ref{GWPBA}`
  for `\eqref{IBVP}` (`C^1` characteristic form; see `MaximalSolution.lean` for `C^2` corner
  compatibility and the `K ≡ 1` erratum).

## Formalization notes

- Appendix B Theorem `\ref{GWPBA}` (`Expanding_rod.tex:855-857`) asserts `C^2` regularity for
  `\eqref{IBVP}` without corner compatibility `K(0, 0) = K(0, 1) = 0`; maximal existence and the
  blow-up alternative hold unconditionally in the `C^1` characteristic sense formalized here.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval Topology

private theorem exists_local_isSolutionIBVP {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K nonnegHalfPlaneStrip) :
    ∃ T : ℝ≥0∞, 0 < T ∧ ∃ u : ℝ × ℝ → ℝ, IsSolutionIBVP K T u := by
  have hK1 : ContinuousOn K (compactStrip 0 1) :=
    hK.mono fun p hp ↦ mem_nonnegHalfPlaneStrip_iff.mpr
      ⟨(mem_compactStrip_iff.mp hp).1.1, (mem_compactStrip_iff.mp hp).2⟩
  have hz : ∀ y ∈ rodInterval, derivWithin (fun _ : ℝ ↦ (0 : ℝ)) rodInterval y = 0 := fun y hy ↦
    (hasDerivWithinAt_const y rodInterval (0 : ℝ)).derivWithin (uniqueDiffOn_rodInterval y hy)
  have htri : CompatibleInitTriple .dirichlet (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨continuousOn_const, continuousOn_const, continuousOn_const, by simp⟩
  let R : ℝ := rawBallRadius (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
  let Kmax : ℝ := stripSupNorm 0 1 K
  let C₁ : ℝ := R + 4 * Kmax * Real.exp (2 * R) + 1
  let M₁ : ℝ := max (8 * Kmax * Real.exp (2 * R)) 1
  let τ₁ : ℝ := min (1 / 4) (min (1 / C₁) (1 / (2 * M₁)))
  have hR : 1 ≤ R := one_le_rawBallRadius _ _ _
  have hKmax : 0 ≤ Kmax := stripSupNorm_nonneg 0 1 K
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hM₁ : 1 ≤ M₁ := le_max_right _ _
  have hτ₁_pos : 0 < τ₁ := lt_min (by norm_num) (lt_min (one_div_pos.mpr hC₁)
    (one_div_pos.mpr (by linarith)))
  have hτ₁_14 : τ₁ ≤ 1 / 4 := min_le_left _ _
  have hτ₁_1 : τ₁ ≤ 1 := hτ₁_14.trans (by norm_num)
  have hK01 : ContinuousOn K (compactStrip 0 τ₁) := hK1.mono (compactStrip_subset le_rfl hτ₁_1)
  have hK_mono : stripSupNorm 0 τ₁ K ≤ Kmax := stripSupNorm_mono le_rfl hτ₁_pos.le hτ₁_1 hK1
  have hst : (R + 4 * stripSupNorm 0 τ₁ K * Real.exp (2 * R)) * (τ₁ - 0) ≤ 1 := by
    have h1 : τ₁ ≤ 1 / C₁ := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : C₁ * τ₁ ≤ 1 := (le_div_iff₀' hC₁).mp h1 |>.trans_eq (by ring)
    have hm_exp : 4 * stripSupNorm 0 τ₁ K * Real.exp (2 * R) ≤ 4 * Kmax * Real.exp (2 * R) := by
      gcongr
    have hle : R + 4 * stripSupNorm 0 τ₁ K * Real.exp (2 * R) ≤ C₁ := by dsimp [C₁]; linarith
    calc (R + 4 * stripSupNorm 0 τ₁ K * Real.exp (2 * R)) * (τ₁ - 0)
        ≤ C₁ * τ₁ := by rw [sub_zero]; exact mul_le_mul_of_nonneg_right hle hτ₁_pos.le
      _ ≤ 1 := h2
  have hm : contractionConst .dirichlet K R 0 τ₁ * (τ₁ - 0) < 1 := by
    have h1 : τ₁ ≤ 1 / (2 * M₁) := (min_le_right _ _).trans (min_le_right _ _)
    have hM_le : contractionConst .dirichlet K R 0 τ₁ ≤ M₁ := by
      rw [contractionConst_def, bcoeff_dirichlet, mul_zero, zero_mul, add_zero]
      exact max_le_max
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_mono (by norm_num))
          (Real.exp_pos _).le)
        le_rfl
    have hprod := mul_le_mul hM_le h1 hτ₁_pos.le (by linarith)
    have hhalf : M₁ * (1 / (2 * M₁)) = 1 / 2 := by field_simp [show M₁ ≠ 0 by linarith]
    rw [sub_zero]; linarith
  obtain ⟨u, hu_c1, hw, hinit, hbdry⟩ := rawContraction_exists_c1 htri contDiffOn_const
    (fun y hy ↦ by rw [hz y hy]; ring) hτ₁_pos (by linarith) hK01 hst hm
  let T : ℝ≥0∞ := ENNReal.ofReal τ₁
  have hT : 0 < T := ENNReal.ofReal_pos.mpr hτ₁_pos
  have hsubT : timeInterval T ⊆ Set.Icc 0 τ₁ := fun τ hτ ↦ by
    rw [timeInterval_ofReal] at hτ; exact Set.Ico_subset_Icc_self hτ
  have hJ_T := uniqueDiffOn_timeInterval hT; have hJ_Icc := uniqueDiffOn_Icc hτ₁_pos
  have hu_c1p : ContDiffOn ℝ 1 u (Set.Icc 0 τ₁ ×ˢ rodInterval) := by rwa [← compactStrip_def]
  have hw_T : SatisfiesCharacteristicWaveOn (timeInterval T) K u := by
    refine ⟨fun s₁ s₂ ξ hs hs₁ hs₂ hy₁ hy₂ ↦ ?_, fun s₁ s₂ η hs hs₁ hs₂ hy₁ hy₂ ↦ ?_⟩
    · rw [nullPlusOn_mono hJ_T hJ_Icc hsubT hu_c1p ⟨hs₂, hy₂⟩,
        nullPlusOn_mono hJ_T hJ_Icc hsubT hu_c1p ⟨hs₁, hy₁⟩]
      exact hw.nullPlus_along_minus hs (hsubT hs₁) (hsubT hs₂) hy₁ hy₂
    · rw [nullMinusOn_mono hJ_T hJ_Icc hsubT hu_c1p ⟨hs₂, hy₂⟩,
        nullMinusOn_mono hJ_T hJ_Icc hsubT hu_c1p ⟨hs₁, hy₁⟩]
      exact hw.nullMinus_along_plus hs (hsubT hs₁) (hsubT hs₂) hy₁ hy₂
  have hsub_strip : stripDomain T ⊆ compactStrip 0 τ₁ := by
    rw [stripDomain_def, compactStrip_def]; exact Set.prod_mono hsubT Subset.rfl
  refine ⟨T, hT, u, ⟨hT, hu_c1.mono hsub_strip, hw_T, fun y hy ↦ (hinit y hy).1, fun y hy ↦ by
      rw [partialTauOn_mono hJ_T hJ_Icc hsubT hu_c1p ⟨zero_mem_timeInterval_iff.mpr hT, hy⟩,
        (hinit y hy).2]; ring,
    fun τ hτ ↦ (hbdry τ (hsubT hτ)).1, fun τ hτ ↦ (hbdry τ (hsubT hτ)).2⟩⟩

private theorem extend_isSolutionIBVP_of_bdd {K u : ℝ × ℝ → ℝ} {T₀ M : ℝ} (hT₀ : 0 < T₀)
    (hK : ContinuousOn K nonnegHalfPlaneStrip)
    (hu : IsSolutionIBVP K (ENNReal.ofReal T₀) u)
    (hbdd : ∀ τ ∈ Set.Ico 0 T₀, spatialSupNorm u τ ≤ M) :
    ∃ T' : ℝ≥0∞, ENNReal.ofReal T₀ < T' ∧ ∃ u' : ℝ × ℝ → ℝ, IsSolutionIBVP K T' u' := by
  have hM : 0 ≤ M := (spatialSupNorm_nonneg u 0).trans (hbdd 0 ⟨le_rfl, hT₀⟩)
  have hK_top : ContinuousOn K (compactStrip 0 (T₀ + 1)) :=
    hK.mono fun p hp ↦ mem_nonnegHalfPlaneStrip_iff.mpr
      ⟨(mem_compactStrip_iff.mp hp).1.1, (mem_compactStrip_iff.mp hp).2⟩
  let Kmax : ℝ := stripSupNorm 0 (T₀ + 1) K
  have hKmax : 0 ≤ Kmax := stripSupNorm_nonneg 0 (T₀ + 1) K
  let V : ℝ := (Nat.ceil T₀ : ℝ) * (2 * Kmax * Real.exp (2 * M))
  have hV : 0 ≤ V := mul_nonneg (Nat.cast_nonneg _) (by positivity)
  let R : ℝ := M + 2 * V + 1
  have hR1 : 1 ≤ R := by dsimp [R]; linarith
  let C₁ : ℝ := R + 4 * Kmax * Real.exp (2 * R) + 1
  let M₁ : ℝ := max (8 * Kmax * Real.exp (2 * R)) 1
  let δ : ℝ := min (1 / 4) (min (1 / C₁) (1 / (2 * M₁)))
  have hC₁ : 0 < C₁ := by dsimp [C₁]; positivity
  have hM₁ : 1 ≤ M₁ := le_max_right _ _
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (one_div_pos.mpr hC₁)
    (one_div_pos.mpr (by linarith)))
  have hδ_14 : δ ≤ 1 / 4 := min_le_left _ _
  let τ₀ : ℝ := max (T₀ / 2) (T₀ - δ / 2)
  have h0τ₀ : 0 < τ₀ := lt_of_lt_of_le (half_pos hT₀) (le_max_left _ _)
  have hτ₀_lt : τ₀ < T₀ := max_lt (half_lt_self hT₀) (sub_lt_self T₀ (half_pos hδ_pos))
  let τ₂ : ℝ := τ₀ + δ
  have hτ₀τ₂ : τ₀ < τ₂ := lt_add_of_pos_right τ₀ hδ_pos
  have hT₀_lt_τ₂ : T₀ < τ₂ := by dsimp [τ₂, τ₀]; linarith [le_max_right (T₀ / 2) (T₀ - δ / 2)]
  have hτ₂_le : τ₂ ≤ T₀ + 1 := by dsimp [τ₂]; linarith
  have hsub_0τ₀ : Set.Icc 0 τ₀ ⊆ timeInterval (ENNReal.ofReal T₀) := by
    rw [timeInterval_ofReal]; exact Set.Icc_subset_Ico_right hτ₀_lt
  have hJT₀ := uniqueDiffOn_timeInterval hu.pos_T; have hJ0 := uniqueDiffOn_Icc h0τ₀
  have hup_T₀ : ContDiffOn ℝ 1 u (timeInterval (ENNReal.ofReal T₀) ×ˢ rodInterval) := by
    rw [← stripDomain_def]; exact hu.contDiffOn
  have hu_0τ₀ : ContDiffOn ℝ 1 u (compactStrip 0 τ₀) := by
    rw [compactStrip_def]; exact hup_T₀.mono (Set.prod_mono hsub_0τ₀ Subset.rfl)
  have hK_0τ₀ : ContinuousOn K (compactStrip 0 τ₀) :=
    hK_top.mono (compactStrip_subset le_rfl (hτ₀_lt.le.trans (by linarith)))
  have hw_0τ₀ : SatisfiesCharacteristicWaveOn (Set.Icc 0 τ₀) K u :=
    hu.wave.mono_Icc hJT₀ hup_T₀ h0τ₀.le hsub_0τ₀
  have hu_bd : ∀ p ∈ compactStrip 0 τ₀, |u p| ≤ M := fun p hp ↦ by
    have hpm := mem_compactStrip_iff.mp hp
    have hτm : p.1 ∈ Set.Ico 0 T₀ := ⟨hpm.1.1, hpm.1.2.trans_lt hτ₀_lt⟩
    have hsc : ContinuousOn (fun y ↦ u (p.1, y)) rodInterval :=
      hu_0τ₀.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hy ↦ mem_compactStrip_iff.mpr ⟨hpm.1, hy⟩
    exact (abs_le_spatialSupNorm hsc hpm.2).trans (hbdd p.1 hτm)
  have hnull_bd := null_bdd_on_compactStrip .dirichlet h0τ₀ hM hK_0τ₀ hw_0τ₀
    hu.init_pos (fun y hy ↦ by
      rw [partialTauOn_mono hJ0 hJT₀ hsub_0τ₀ hup_T₀
        ⟨⟨le_rfl, h0τ₀.le⟩, hy⟩]; exact hu.init_vel y hy)
    (fun r hr ↦ ⟨hu.bdry_left r (hsub_0τ₀ hr), hu.bdry_right r (hsub_0τ₀ hr)⟩) hu_bd
  have hKmax_0 : stripSupNorm 0 τ₀ K ≤ Kmax :=
    stripSupNorm_mono le_rfl h0τ₀.le (hτ₀_lt.le.trans (by linarith)) hK_top
  have hceil_le : (Nat.ceil τ₀ : ℝ) ≤ (Nat.ceil T₀ : ℝ) :=
    Nat.cast_le.mpr (Nat.ceil_mono hτ₀_lt.le)
  let u₀ : ℝ → ℝ := fun y ↦ u (τ₀, y)
  let v₀ : ℝ → ℝ := fun y ↦ nullPlusOn (Set.Icc 0 τ₀) u (τ₀, y)
  let w₀ : ℝ → ℝ := fun y ↦ nullMinusOn (Set.Icc 0 τ₀) u (τ₀, y)
  have hu₀_c1 : ContDiffOn ℝ 1 u₀ rodInterval := by
    have hu0p : ContDiffOn ℝ 1 u (Set.Icc 0 τ₀ ×ˢ rodInterval) := by rwa [← compactStrip_def]
    exact hu0p.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hy ↦ ⟨⟨h0τ₀.le, le_rfl⟩, hy⟩
  have hvu₀ : ∀ y ∈ rodInterval, |v₀ y| ≤ V ∧ |w₀ y| ≤ V := fun y hy ↦ by
    have hnb := hnull_bd (τ₀, y) (mem_compactStrip_iff.mpr ⟨⟨h0τ₀.le, le_rfl⟩, hy⟩)
    simp only [bcoeff_dirichlet, mul_zero, zero_mul, zero_add] at hnb
    have hc_le : 2 * stripSupNorm 0 τ₀ K * Real.exp (2 * M) ≤ 2 * Kmax * Real.exp (2 * M) := by
      gcongr
    have hc_nn : 0 ≤ 2 * stripSupNorm 0 τ₀ K * Real.exp (2 * M) :=
      mul_nonneg (mul_nonneg zero_le_two (stripSupNorm_nonneg 0 τ₀ K)) (Real.exp_pos _).le
    have hV_le : (Nat.ceil τ₀ : ℝ) * (2 * stripSupNorm 0 τ₀ K * Real.exp (2 * M)) ≤ V :=
      mul_le_mul hceil_le hc_le hc_nn (Nat.cast_nonneg _)
    exact ⟨hnb.1.trans hV_le, hnb.2.trans hV_le⟩
  have htri : CompatibleInitTriple .dirichlet u₀ v₀ w₀ := by
    refine ⟨hu₀_c1.continuousOn,
      ((continuousOn_nullPlusOn_compactStrip h0τ₀ hu_0τ₀).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun _ hy ↦ mem_compactStrip_iff.mpr ⟨⟨h0τ₀.le, le_rfl⟩, hy⟩),
      ((continuousOn_nullMinusOn_compactStrip h0τ₀ hu_0τ₀).comp
        (continuousOn_const.prodMk continuousOn_id)
        fun _ hy ↦ mem_compactStrip_iff.mpr ⟨⟨h0τ₀.le, le_rfl⟩, hy⟩), ?_⟩
    have h00 := hu.bdry_left τ₀ (hsub_0τ₀ ⟨h0τ₀.le, le_rfl⟩)
    have h01 := hu.bdry_right τ₀ (hsub_0τ₀ ⟨h0τ₀.le, le_rfl⟩)
    have ht0 : partialTauOn (Set.Icc 0 τ₀) u (τ₀, 0) = 0 :=
      partialTauOn_bdry_zero_on hJ0 (fun r hr ↦ hu.bdry_left r (hsub_0τ₀ hr)) ⟨h0τ₀.le, le_rfl⟩
    have ht1 : partialTauOn (Set.Icc 0 τ₀) u (τ₀, 1) = 0 :=
      partialTauOn_bdry_zero_on hJ0 (fun r hr ↦ hu.bdry_right r (hsub_0τ₀ hr)) ⟨h0τ₀.le, le_rfl⟩
    refine ⟨h00, h01, ?_, ?_⟩
    · dsimp [v₀, w₀]; rw [add_nullPlusOn_nullMinusOn, ht0, mul_zero]
    · dsimp [v₀, w₀]; rw [add_nullPlusOn_nullMinusOn, ht1, mul_zero]
  have hderiv : ∀ y ∈ rodInterval, 2 * derivWithin u₀ rodInterval y = v₀ y - w₀ y := fun y hy ↦ by
    have hu0p : ContDiffOn ℝ 1 u (Set.Icc 0 τ₀ ×ˢ rodInterval) := by rwa [← compactStrip_def]
    have hd := (hasDerivWithinAt_partialLambda hu0p (p := (τ₀, y))
      ⟨⟨h0τ₀.le, le_rfl⟩, hy⟩).derivWithin (uniqueDiffOn_rodInterval y hy)
    have hlam : derivWithin u₀ rodInterval y = partialLambda u (τ₀, y) := by
      dsimp only [u₀]; exact hd
    rw [hlam]
    exact (sub_nullPlusOn_nullMinusOn (Set.Icc 0 τ₀) u (τ₀, y)).symm
  have hR_le : rawBallRadius u₀ v₀ w₀ ≤ R := by
    have hsu : rodSupNorm u₀ ≤ M := (rodSupNorm_le_iff htri.cont_u).mpr fun y hy ↦
      hu_bd (τ₀, y) (mem_compactStrip_iff.mpr ⟨⟨h0τ₀.le, le_rfl⟩, hy⟩)
    have hsv : rodSupNorm v₀ ≤ V := (rodSupNorm_le_iff htri.cont_v).mpr fun y hy ↦ (hvu₀ y hy).1
    have hsw : rodSupNorm w₀ ≤ V := (rodSupNorm_le_iff htri.cont_w).mpr fun y hy ↦ (hvu₀ y hy).2
    rw [rawBallRadius_def]; dsimp [R]; linarith [max_le hsv hsw]
  have hK_0τ₂ : ContinuousOn K (compactStrip 0 τ₂) :=
    hK_top.mono (compactStrip_subset le_rfl hτ₂_le)
  have hK_τ₀τ₂ : ContinuousOn K (compactStrip τ₀ τ₂) :=
    hK_0τ₂.mono (compactStrip_subset h0τ₀.le le_rfl)
  have hK_mono2 : stripSupNorm τ₀ τ₂ K ≤ Kmax :=
    stripSupNorm_mono h0τ₀.le hτ₀τ₂.le hτ₂_le hK_top
  have hst : (rawBallRadius u₀ v₀ w₀ +
      4 * stripSupNorm τ₀ τ₂ K * Real.exp (2 * rawBallRadius u₀ v₀ w₀)) * (τ₂ - τ₀) ≤ 1 := by
    have h1 : δ ≤ 1 / C₁ := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : C₁ * δ ≤ 1 := (le_div_iff₀' hC₁).mp h1 |>.trans_eq (by ring)
    have hexp := Real.exp_le_exp.mpr (by linarith : 2 * rawBallRadius u₀ v₀ w₀ ≤ 2 * R)
    have hle : rawBallRadius u₀ v₀ w₀ +
        4 * stripSupNorm τ₀ τ₂ K * Real.exp (2 * rawBallRadius u₀ v₀ w₀) ≤ C₁ := by
      have hm1 := mul_le_mul hK_mono2 hexp (Real.exp_pos _).le hKmax
      dsimp [C₁]; linarith
    calc (rawBallRadius u₀ v₀ w₀ +
          4 * stripSupNorm τ₀ τ₂ K * Real.exp (2 * rawBallRadius u₀ v₀ w₀)) * (τ₂ - τ₀)
        ≤ C₁ * δ := by
          rw [show τ₂ - τ₀ = δ by dsimp [τ₂]; ring]
          exact mul_le_mul_of_nonneg_right hle hδ_pos.le
      _ ≤ 1 := h2
  have hm : contractionConst .dirichlet K (rawBallRadius u₀ v₀ w₀) τ₀ τ₂ * (τ₂ - τ₀) < 1 := by
    have h1 : δ ≤ 1 / (2 * M₁) := (min_le_right _ _).trans (min_le_right _ _)
    have hexp := Real.exp_le_exp.mpr (by linarith : 2 * rawBallRadius u₀ v₀ w₀ ≤ 2 * R)
    have hM_le : contractionConst .dirichlet K (rawBallRadius u₀ v₀ w₀) τ₀ τ₂ ≤ M₁ := by
      rw [contractionConst_def, bcoeff_dirichlet, mul_zero, zero_mul, add_zero]
      exact max_le_max (mul_le_mul (mul_le_mul_of_nonneg_left hK_mono2 (by norm_num)) hexp
        (Real.exp_pos _).le (by positivity)) le_rfl
    have hprod := mul_le_mul hM_le h1 hδ_pos.le (by linarith)
    have hhalf : M₁ * (1 / (2 * M₁)) = 1 / 2 := by field_simp [show M₁ ≠ 0 by linarith]
    rw [show τ₂ - τ₀ = δ by dsimp [τ₂]; ring]; linarith
  obtain ⟨u₂, hu₂_c1, hw₂, hinit₂, hbdry₂⟩ := rawContraction_exists_c1 htri hu₀_c1 hderiv
    hτ₀τ₂ (by dsimp [τ₂]; linarith) hK_τ₀τ₂ hst hm
  have hmatch_u : ∀ y ∈ rodInterval, u (τ₀, y) = u₂ (τ₀, y) := fun y hy ↦
    (hinit₂ y hy).1.symm
  have hmatch_ut : ∀ y ∈ rodInterval,
      partialTauOn (Set.Icc 0 τ₀) u (τ₀, y) = partialTauOn (Set.Icc τ₀ τ₂) u₂ (τ₀, y) :=
    fun y hy ↦ by
      rw [(hinit₂ y hy).2]; dsimp [v₀, w₀]; rw [add_nullPlusOn_nullMinusOn]; ring
  obtain ⟨hglue_c1, hglue_w, _, _⟩ := glue_char_c1 h0τ₀ hτ₀τ₂ hK_0τ₂ hu_0τ₀ hu₂_c1
    hw_0τ₀ hw₂ hmatch_u hmatch_ut
  let u' := glueTime τ₀ u u₂
  let T' : ℝ≥0∞ := ENNReal.ofReal τ₂
  have hT' : 0 < T' := ENNReal.ofReal_pos.mpr (h0τ₀.trans hτ₀τ₂)
  have hsubT' : timeInterval T' ⊆ Set.Icc 0 τ₂ := fun τ hτ ↦ by
    rw [timeInterval_ofReal] at hτ; exact Set.Ico_subset_Icc_self hτ
  have hJ_T' := uniqueDiffOn_timeInterval hT'; have hJ_Icc := uniqueDiffOn_Icc (h0τ₀.trans hτ₀τ₂)
  have hglue_c1p : ContDiffOn ℝ 1 u' (Set.Icc 0 τ₂ ×ˢ rodInterval) := by rwa [← compactStrip_def]
  have hw_T' : SatisfiesCharacteristicWaveOn (timeInterval T') K u' := by
    refine ⟨fun s₁ s₂ ξ hs hs₁ hs₂ hy₁ hy₂ ↦ ?_, fun s₁ s₂ η hs hs₁ hs₂ hy₁ hy₂ ↦ ?_⟩
    · rw [nullPlusOn_mono hJ_T' hJ_Icc hsubT' hglue_c1p ⟨hs₂, hy₂⟩,
        nullPlusOn_mono hJ_T' hJ_Icc hsubT' hglue_c1p ⟨hs₁, hy₁⟩]
      exact hglue_w.nullPlus_along_minus hs (hsubT' hs₁) (hsubT' hs₂) hy₁ hy₂
    · rw [nullMinusOn_mono hJ_T' hJ_Icc hsubT' hglue_c1p ⟨hs₂, hy₂⟩,
        nullMinusOn_mono hJ_T' hJ_Icc hsubT' hglue_c1p ⟨hs₁, hy₁⟩]
      exact hglue_w.nullMinus_along_plus hs (hsubT' hs₁) (hsubT' hs₂) hy₁ hy₂
  refine ⟨T', (ENNReal.ofReal_lt_ofReal_iff (h0τ₀.trans hτ₀τ₂)).mpr hT₀_lt_τ₂, u', ?_⟩
  have hglue_sub : stripDomain T' ⊆ compactStrip 0 τ₂ := by
    rw [stripDomain_def, compactStrip_def]; exact Set.prod_mono hsubT' Subset.rfl
  refine ⟨hT', hglue_c1.mono hglue_sub, hw_T',
    fun y hy ↦ by dsimp [u']; rw [glueTime_left _ _ h0τ₀.le, hu.init_pos y hy],
    fun y hy ↦ ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have h0_eq :
        partialTauOn (Set.Icc 0 τ₀) u' (0, y) = partialTauOn (Set.Icc 0 τ₀) u (0, y) := by
      rw [partialTauOn_def, partialTauOn_def]
      exact derivWithin_congr (fun s hs ↦ glueTime_left _ _ hs.2) (glueTime_left _ _ h0τ₀.le)
    rw [partialTauOn_mono hJ_T' hJ_Icc hsubT' hglue_c1p ⟨zero_mem_timeInterval_iff.mpr hT', hy⟩,
      ← partialTauOn_mono hJ0 hJ_Icc (Set.Icc_subset_Icc_right hτ₀τ₂.le) hglue_c1p
        ⟨⟨le_rfl, h0τ₀.le⟩, hy⟩,
      h0_eq, partialTauOn_mono hJ0 hJT₀ hsub_0τ₀ hup_T₀ ⟨⟨le_rfl, h0τ₀.le⟩, hy⟩]
    exact hu.init_vel y hy
  · rcases le_or_gt τ τ₀ with hle | hlt
    · dsimp [u']; rw [glueTime_left _ _ hle]; exact hu.bdry_left τ (hsub_0τ₀ ⟨(hsubT' hτ).1, hle⟩)
    · dsimp [u']
      rw [glueTime_right _ _ hmatch_u hlt.le zero_mem_rodInterval]
      exact (hbdry₂ τ ⟨hlt.le, (hsubT' hτ).2⟩).1
  · rcases le_or_gt τ τ₀ with hle | hlt
    · dsimp [u']; rw [glueTime_left _ _ hle]
      exact hu.bdry_right τ (hsub_0τ₀ ⟨(hsubT' hτ).1, hle⟩)
    · dsimp [u']
      rw [glueTime_right _ _ hmatch_u hlt.le one_mem_rodInterval]
      exact (hbdry₂ τ ⟨hlt.le, (hsubT' hτ).2⟩).2

/-- **Maximal existence and uniqueness for `\eqref{IBVP}` (Appendix B, Theorem `\ref{GWPBA}`)**:
for every continuous curvature `K` on `[0, ∞) × [0, 1]`, there exists a unique maximal `C^1`
characteristic solution `(T, u)` on `[0, T) × [0, 1]`. -/
theorem exists_isMaximalSolutionIBVP {K : ℝ × ℝ → ℝ} (hK : ContinuousOn K nonnegHalfPlaneStrip) :
    ∃ (T : ℝ≥0∞) (u : ℝ × ℝ → ℝ), IsMaximalSolutionIBVP K T u := by
  classical
  let S : Set ℝ≥0∞ := {T' : ℝ≥0∞ | ∃ u' : ℝ × ℝ → ℝ, IsSolutionIBVP K T' u'}
  obtain ⟨T₁, hT₁, u₁, hu₁⟩ := exists_local_isSolutionIBVP hK
  let T : ℝ≥0∞ := sSup S
  have hT_pos : 0 < T := lt_of_lt_of_le hT₁ (le_csSup (OrderTop.bddAbove S) ⟨u₁, hu₁⟩)
  have hex : ∀ {τ : ℝ}, τ ∈ timeInterval T →
      ∃ p_sol : ℝ≥0∞ × (ℝ × ℝ → ℝ), IsSolutionIBVP K p_sol.1 p_sol.2 ∧ τ ∈ timeInterval p_sol.1 :=
    fun {τ} hτ ↦ by
      obtain ⟨T', hT'S, hτT'⟩ := lt_sSup_iff.mp (mem_timeInterval_iff.mp hτ).2
      obtain ⟨u', hu'⟩ := hT'S
      exact ⟨(T', u'), hu', mem_timeInterval_iff.mpr ⟨(mem_timeInterval_iff.mp hτ).1, hτT'⟩⟩
  let u : ℝ × ℝ → ℝ := fun p ↦ if hp : p.1 ∈ timeInterval T then (Classical.choose (hex hp)).2 p
    else 0
  have heq_all : ∀ ⦃T' : ℝ≥0∞⦄ ⦃u' : ℝ × ℝ → ℝ⦄, IsSolutionIBVP K T' u' →
      Set.EqOn u u' (stripDomain T') := by
    intro T' u' hu' p hp
    have hT'T : T' ≤ T := le_csSup (OrderTop.bddAbove S) ⟨u', hu'⟩
    have hpT : p.1 ∈ timeInterval T := timeInterval_mono hT'T (mem_stripDomain_iff.mp hp).1
    simp only [u, hpT, ↓reduceDIte]
    let w := Classical.choose (hex hpT)
    obtain ⟨hw_sol, hw_mem⟩ := Classical.choose_spec (hex hpT)
    have hKm : ContinuousOn K (stripDomain (min w.1 T')) := hK.mono fun q hq ↦
      mem_nonnegHalfPlaneStrip_iff.mpr
        ⟨(mem_timeInterval_iff.mp (mem_stripDomain_iff.mp hq).1).1, (mem_stripDomain_iff.mp hq).2⟩
    exact eqOn_of_isSolutionIBVP hKm hw_sol hu'
      (mem_stripDomain_iff.mpr ⟨mem_timeInterval_iff.mpr ⟨(mem_timeInterval_iff.mp hw_mem).1,
        lt_min (mem_timeInterval_iff.mp hw_mem).2
          (mem_timeInterval_iff.mp (mem_stripDomain_iff.mp hp).1).2⟩,
        (mem_stripDomain_iff.mp hp).2⟩)
  have hJ_T := uniqueDiffOn_timeInterval hT_pos
  have hu_c1 : ContDiffOn ℝ 1 u (stripDomain T) := by
    intro p hp
    obtain ⟨T', hT'S, hτT'⟩ := lt_sSup_iff.mp (mem_timeInterval_iff.mp
      (mem_stripDomain_iff.mp hp).1).2
    obtain ⟨u', hu'⟩ := hT'S
    have hpT' : p.1 ∈ timeInterval T' :=
      mem_timeInterval_iff.mpr ⟨(mem_timeInterval_iff.mp (mem_stripDomain_iff.mp hp).1).1, hτT'⟩
    have hnhds := stripDomain_mem_nhdsWithin_stripDomain (T := T) hpT'
    have hcd := hu'.contDiffOn p (mem_stripDomain_iff.mpr ⟨hpT', (mem_stripDomain_iff.mp hp).2⟩)
    have hev_eq : u =ᶠ[𝓝[stripDomain T] p] u' :=
      eventuallyEq_iff_exists_mem.mpr ⟨stripDomain T', hnhds, heq_all hu'⟩
    exact (hcd.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq hev_eq
      (heq_all hu' (mem_stripDomain_iff.mpr ⟨hpT', (mem_stripDomain_iff.mp hp).2⟩))
  have hu_c1p : ContDiffOn ℝ 1 u (timeInterval T ×ˢ rodInterval) := by rwa [← stripDomain_def]
  have hw_T : SatisfiesCharacteristicWaveOn (timeInterval T) K u := by
    refine ⟨fun s₁ s₂ ξ hs hs₁ hs₂ hy₁ hy₂ ↦ ?_, fun s₁ s₂ η hs hs₁ hs₂ hy₁ hy₂ ↦ ?_⟩
    · obtain ⟨T', hT'S, hs₂T'⟩ := lt_sSup_iff.mp (mem_timeInterval_iff.mp hs₂).2
      obtain ⟨u', hu'⟩ := hT'S
      have hT'T : T' ≤ T := le_csSup (OrderTop.bddAbove S) ⟨u', hu'⟩
      have hsub := timeInterval_mono hT'T; have hJ' := uniqueDiffOn_timeInterval hu'.pos_T
      have hs₂' : s₂ ∈ timeInterval T' :=
        mem_timeInterval_iff.mpr ⟨(mem_timeInterval_iff.mp hs₂).1, hs₂T'⟩
      have hs₁' : s₁ ∈ timeInterval T' :=
        Icc_subset_timeInterval hs₂' ⟨(mem_timeInterval_iff.mp hs₁).1, hs⟩
      have heq_p : Set.EqOn u' u (timeInterval T' ×ˢ rodInterval) := fun q hq ↦
        (heq_all hu' (mem_stripDomain_iff.mpr hq)).symm
      have hnp {s y : ℝ} (hs' : s ∈ timeInterval T') (hy' : y ∈ rodInterval) :
          nullPlusOn (timeInterval T) u (s, y) = nullPlusOn (timeInterval T') u' (s, y) := by
        rw [← nullPlusOn_mono hJ' hJ_T hsub hu_c1p ⟨hs', hy'⟩, nullPlusOn_def, nullPlusOn_def,
          ← partialTauOn_strip_eq hJ' hJ' Subset.rfl
            (hu_c1p.mono (Set.prod_mono hsub Subset.rfl)) heq_p ⟨hs', hy'⟩,
          partialLambda_strip_eq heq_p ⟨hs', hy'⟩]
      rw [hnp hs₁' hy₁, hnp hs₂' hy₂, hu'.wave.nullPlus_along_minus hs hs₁' hs₂' hy₁ hy₂]
      congr 1; refine intervalIntegral.integral_congr fun s hsm ↦ ?_
      have hsI := Set.uIcc_of_le hs ▸ hsm
      have hsm' : s ∈ timeInterval T' := Icc_subset_timeInterval hs₂'
        ⟨(mem_timeInterval_iff.mp hs₁').1.trans hsI.1, hsI.2⟩
      have hym' : ξ - s ∈ rodInterval := mem_rodInterval_iff.mpr
        ⟨by linarith [(mem_rodInterval_iff.mp hy₂).1, hsI.2],
         by linarith [(mem_rodInterval_iff.mp hy₁).2, hsI.1]⟩
      rw [heq_all hu' (mem_stripDomain_iff.mpr ⟨hsm', hym'⟩)]
    · obtain ⟨T', hT'S, hs₂T'⟩ := lt_sSup_iff.mp (mem_timeInterval_iff.mp hs₂).2
      obtain ⟨u', hu'⟩ := hT'S
      have hT'T : T' ≤ T := le_csSup (OrderTop.bddAbove S) ⟨u', hu'⟩
      have hsub := timeInterval_mono hT'T; have hJ' := uniqueDiffOn_timeInterval hu'.pos_T
      have hs₂' : s₂ ∈ timeInterval T' :=
        mem_timeInterval_iff.mpr ⟨(mem_timeInterval_iff.mp hs₂).1, hs₂T'⟩
      have hs₁' : s₁ ∈ timeInterval T' :=
        Icc_subset_timeInterval hs₂' ⟨(mem_timeInterval_iff.mp hs₁).1, hs⟩
      have heq_p : Set.EqOn u' u (timeInterval T' ×ˢ rodInterval) := fun q hq ↦
        (heq_all hu' (mem_stripDomain_iff.mpr hq)).symm
      have hnm {s y : ℝ} (hs' : s ∈ timeInterval T') (hy' : y ∈ rodInterval) :
          nullMinusOn (timeInterval T) u (s, y) = nullMinusOn (timeInterval T') u' (s, y) := by
        rw [← nullMinusOn_mono hJ' hJ_T hsub hu_c1p ⟨hs', hy'⟩, nullMinusOn_def, nullMinusOn_def,
          ← partialTauOn_strip_eq hJ' hJ' Subset.rfl
            (hu_c1p.mono (Set.prod_mono hsub Subset.rfl)) heq_p ⟨hs', hy'⟩,
          partialLambda_strip_eq heq_p ⟨hs', hy'⟩]
      rw [hnm hs₁' hy₁, hnm hs₂' hy₂, hu'.wave.nullMinus_along_plus hs hs₁' hs₂' hy₁ hy₂]
      congr 1; refine intervalIntegral.integral_congr fun s hsm ↦ ?_
      have hsI := Set.uIcc_of_le hs ▸ hsm
      have hsm' : s ∈ timeInterval T' := Icc_subset_timeInterval hs₂'
        ⟨(mem_timeInterval_iff.mp hs₁').1.trans hsI.1, hsI.2⟩
      have hym' : η + s ∈ rodInterval := mem_rodInterval_iff.mpr
        ⟨by linarith [(mem_rodInterval_iff.mp hy₁).1, hsI.1],
         by linarith [(mem_rodInterval_iff.mp hy₂).2, hsI.2]⟩
      rw [heq_all hu' (mem_stripDomain_iff.mpr ⟨hsm', hym'⟩)]
  have hu_sol : IsSolutionIBVP K T u := by
    refine ⟨hT_pos, hu_c1, hw_T, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rw [heq_all hu₁ (mem_stripDomain_iff.mpr ⟨zero_mem_timeInterval_iff.mpr hT₁, hy⟩)]
      exact hu₁.init_pos y hy
    · intro y hy
      have h0₁ : (0 : ℝ) ∈ timeInterval T₁ := zero_mem_timeInterval_iff.mpr hT₁
      have heq_p : Set.EqOn u₁ u (timeInterval T₁ ×ˢ rodInterval) := fun q hq ↦
        (heq_all hu₁ (mem_stripDomain_iff.mpr hq)).symm
      have hsub := timeInterval_mono (le_csSup (OrderTop.bddAbove S) ⟨u₁, hu₁⟩)
      rw [← partialTauOn_strip_eq (uniqueDiffOn_timeInterval hT₁) hJ_T hsub hu_c1p heq_p
        ⟨h0₁, hy⟩]
      exact hu₁.init_vel y hy
    · intro τ hτ
      obtain ⟨T', hT'S, hτT'⟩ := lt_sSup_iff.mp (mem_timeInterval_iff.mp hτ).2
      obtain ⟨u', hu'⟩ := hT'S
      have hτ' : τ ∈ timeInterval T' :=
        mem_timeInterval_iff.mpr ⟨(mem_timeInterval_iff.mp hτ).1, hτT'⟩
      rw [heq_all hu' (mem_stripDomain_iff.mpr ⟨hτ', zero_mem_rodInterval⟩)]
      exact hu'.bdry_left τ hτ'
    · intro τ hτ
      obtain ⟨T', hT'S, hτT'⟩ := lt_sSup_iff.mp (mem_timeInterval_iff.mp hτ).2
      obtain ⟨u', hu'⟩ := hT'S
      have hτ' : τ ∈ timeInterval T' :=
        mem_timeInterval_iff.mpr ⟨(mem_timeInterval_iff.mp hτ).1, hτT'⟩
      rw [heq_all hu' (mem_stripDomain_iff.mpr ⟨hτ', one_mem_rodInterval⟩)]
      exact hu'.bdry_right τ hτ'
  exact ⟨T, u, ⟨hu_sol, fun T' u' hu' ↦
    ⟨le_csSup (OrderTop.bddAbove S) ⟨u', hu'⟩, fun p hp ↦ (heq_all hu' hp).symm⟩⟩⟩

/-- **Blow-up alternative for maximal solutions of `\eqref{IBVP}` (Theorem `\ref{GWPBA}`)**:
either `T = ⊤` (global in time) or `BlowsUpAt u T.toReal` (`limsup_{τ ↗ T} ‖u(τ, ·)‖_{L^∞} = +∞`).
-/
theorem isMaximalSolutionIBVP_blowup_alternative {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K nonnegHalfPlaneStrip) {T : ℝ≥0∞} {u : ℝ × ℝ → ℝ}
    (hmax : IsMaximalSolutionIBVP K T u) :
    T = ⊤ ∨ BlowsUpAt u T.toReal := by
  by_contra! hnot
  obtain ⟨hTne, hnob⟩ := hnot
  have hT₀ : 0 < T.toReal := ENNReal.toReal_pos hmax.toIsSolution.pos_T.ne' hTne
  have hTeq : T = ENNReal.ofReal T.toReal := (ENNReal.ofReal_toReal hTne).symm
  have hu' : IsSolutionIBVP K (ENNReal.ofReal T.toReal) u := hTeq ▸ hmax.toIsSolution
  obtain ⟨M, _, hbdd⟩ := bdd_of_not_blowsUpAt hT₀ hu'.contDiffOn.continuousOn hnob
  obtain ⟨T', hT_lt, u', hu''⟩ := extend_isSolutionIBVP_of_bdd hT₀ hK hu' hbdd
  exact (hT_lt.trans_le (hTeq ▸ (hmax.maximal hu'').1)).false

/-- If a maximal solution `(T, u)` of `\eqref{IBVP}` satisfies `‖u(τ, ·)‖_{L^∞} ≤ M` on
`timeInterval T`, then `T = ⊤` (global existence in time). -/
theorem isMaximalSolutionIBVP_global_of_bdd {K : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K nonnegHalfPlaneStrip) {T : ℝ≥0∞} {u : ℝ × ℝ → ℝ}
    (hmax : IsMaximalSolutionIBVP K T u) {M : ℝ}
    (hbdd : ∀ τ ∈ timeInterval T, spatialSupNorm u τ ≤ M) : T = ⊤ := by
  rcases isMaximalSolutionIBVP_blowup_alternative hK hmax with rfl | hblow
  · rfl
  · exfalso
    have hne : T ≠ ⊤ := fun h ↦ by
      subst h; rw [ENNReal.toReal_top, blowsUpAt_def] at hblow; exact lt_irrefl _ hblow.1
    have hTeq : T = ENNReal.ofReal T.toReal := (ENNReal.ofReal_toReal hne).symm
    have hT₀ : 0 < T.toReal := ENNReal.toReal_pos hmax.toIsSolution.pos_T.ne' hne
    exact not_blowsUpAt_of_bdd hT₀ (fun τ hτ ↦ hbdd τ (by rwa [hTeq, timeInterval_ofReal])) hblow

/-- Uniqueness of maximal solutions of `\eqref{IBVP}`. -/
theorem isMaximalSolutionIBVP_unique {K : ℝ × ℝ → ℝ} {T₁ T₂ : ℝ≥0∞} {u₁ u₂ : ℝ × ℝ → ℝ}
    (h₁ : IsMaximalSolutionIBVP K T₁ u₁) (h₂ : IsMaximalSolutionIBVP K T₂ u₂) :
    T₁ = T₂ ∧ Set.EqOn u₁ u₂ (stripDomain T₁) :=
  ⟨le_antisymm (h₂.maximal h₁.toIsSolution).1 (h₁.maximal h₂.toIsSolution).1,
   (h₂.maximal h₁.toIsSolution).2⟩

end Papers.arxiv_2507_21227
