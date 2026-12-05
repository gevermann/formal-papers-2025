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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Maximal Solutions and Blow-Up Alternative for the Tethered Galaxy IBVP

Local `C^2` existence, continuation from `L^∞` bounds, maximal `C^2` classical existence,
uniqueness, and `L^∞` blow-up alternative (`Theorem \ref{GWPBA}`, Appendix B) for the tethered
galaxy IBVP (`\label{IBVP2}`) with nonlinear Robin boundary conditions, formalized from Simão
Correia, José Natário, and Jorge Drumond Silva, *"Elastic rigid rod in an expanding universe"*,
`arXiv:2507.21227v1`.

## Main declarations

- `Papers.«arxiv-2507.21227».exists_isMaximalSolutionIBVP2`: maximal `C^2` classical solution
  `(T, u)` of `\eqref{IBVP2}` for `C^1` curvature `K` on `[0, ∞) × [0, 1]`.
- `Papers.«arxiv-2507.21227».isMaximalSolutionIBVP2_blowup_alternative`: either `T = ⊤` or
  `BlowsUpAt u T.toReal`.
- `Papers.«arxiv-2507.21227».isMaximalSolutionIBVP2_global_of_bdd`: global existence `T = ⊤` from
  a uniform bound on `spatialSupNorm u τ`.
- `Papers.«arxiv-2507.21227».isMaximalSolutionIBVP2_unique`: uniqueness of maximal solutions.

## Source correspondence

- `Expanding_rod.tex`, Appendix B (`\label{appendixB}`, lines 851–1044): Theorem `\ref{GWPBA}`
  for `\eqref{IBVP2}`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval Topology

private theorem exists_local_isSolutionIBVP2 (σ : ℝ) {K : ℝ × ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 K nonnegHalfPlaneStrip) :
    ∃ T : ℝ≥0∞, 0 < T ∧ ∃ u : ℝ × ℝ → ℝ, IsSolutionIBVP2 σ K T u := by
  have hK1 : ContDiffOn ℝ 1 K (compactStrip 0 1) :=
    hK.mono fun p hp ↦ mem_nonnegHalfPlaneStrip_iff.mpr
      ⟨(mem_compactStrip_iff.mp hp).1.1, (mem_compactStrip_iff.mp hp).2⟩
  have hinit : CompatibleInitData (.robin σ) (fun _ ↦ 0) (fun _ ↦ 0) :=
    compatibleInitData_robin_iff.mpr ⟨contDiffOn_const, contDiffOn_const,
      by simp [(hasDerivWithinAt_const 0 rodInterval (0 : ℝ)).derivWithin
        (uniqueDiffOn_rodInterval 0 zero_mem_rodInterval)],
      by simp [(hasDerivWithinAt_const 1 rodInterval (0 : ℝ)).derivWithin
        (uniqueDiffOn_rodInterval 1 one_mem_rodInterval)]⟩
  obtain ⟨τ₁, h0τ₁, hτ₁_le, hsmall, hst, hm⟩ :=
    exists_local_window (.robin σ) (fun _ ↦ 0) (fun _ ↦ 0) zero_lt_one hK1.continuousOn
  have hK01 : ContinuousOn K (compactStrip 0 τ₁) :=
    hK1.continuousOn.mono (compactStrip_subset le_rfl hτ₁_le)
  have hK01_c1 : ContDiffOn ℝ 1 K (compactStrip 0 τ₁) :=
    hK1.mono (compactStrip_subset le_rfl hτ₁_le)
  have hst' : smallTimeCond (.robin σ) (fun _ ↦ 0) (fun _ ↦ 0) K 0 τ₁ := hst
  have hm' : contractionConst (.robin σ) K
      (ballRadius (.robin σ) (fun _ ↦ 0) (fun _ ↦ 0)) 0 τ₁ * (τ₁ - 0) < 1 := hm
  let z := localFixedPoint (.robin σ) (fun _ ↦ 0) (fun _ ↦ 0) h0τ₁.le hsmall hK01 hinit hst' hm'
  have hz := isFixedPt_localFixedPoint (.robin σ) (fun _ ↦ 0) (fun _ ↦ 0) h0τ₁.le hsmall hK01
    hinit hst' hm'
  let u := stripExt h0τ₁.le (z 0)
  have hc2 := contDiffOn_two_of_isFixedPt (.robin σ) _ _ h0τ₁ hsmall hK01 hK01_c1 hinit
    (compatSecondOrder_robin_zero σ K 0) hz
  have hpde := wavePDE_of_isFixedPt (.robin σ) _ _ h0τ₁ hsmall hK01 hK01_c1 hinit
    (compatSecondOrder_robin_zero σ K 0) hz
  let T : ℝ≥0∞ := ENNReal.ofReal τ₁
  have hT : 0 < T := ENNReal.ofReal_pos.mpr h0τ₁
  have hsubT : timeInterval T ⊆ Set.Icc 0 τ₁ := fun τ hτ ↦ by
    rw [timeInterval_ofReal] at hτ; exact Set.Ico_subset_Icc_self hτ
  have hJ_T := uniqueDiffOn_timeInterval hT; have hJ_Icc := uniqueDiffOn_Icc h0τ₁
  have hc2p : ContDiffOn ℝ 2 u (Set.Icc 0 τ₁ ×ˢ rodInterval) := by rwa [← compactStrip_def]
  have hc1p := hc2p.of_le one_le_two
  have hpde_T : SatisfiesWavePDEOn (timeInterval T) K u := by
    rw [satisfiesWavePDEOn_def]; intro p hp
    have hpI : p ∈ Set.Icc 0 τ₁ ×ˢ rodInterval := ⟨hsubT hp.1, hp.2⟩
    rw [partialTauSqOn_strip_eq hJ_T hJ_Icc hsubT hc2p (fun _ _ ↦ rfl) hp]
    exact (satisfiesWavePDEOn_def _ _ _).mp hpde p hpI
  have hsub_strip : stripDomain T ⊆ compactStrip 0 τ₁ := by
    rw [stripDomain_def, compactStrip_def]; exact Set.prod_mono hsubT Subset.rfl
  refine ⟨T, hT, u, ⟨hT, hc2.mono hsub_strip, hpde_T,
    fun y hy ↦ (init_of_isFixedPt (.robin σ) _ _ h0τ₁ hsmall hK01 hinit hz hy).1,
    fun y hy ↦ by
      rw [partialTauOn_mono hJ_T hJ_Icc hsubT hc1p ⟨zero_mem_timeInterval_iff.mpr hT, hy⟩]
      exact (init_of_isFixedPt (.robin σ) _ _ h0τ₁ hsmall hK01 hinit hz hy).2,
    fun τ hτ ↦ (bdry_robin_of_isFixedPt σ _ _ h0τ₁ hsmall hK01 hinit hz (hsubT hτ)).1,
    fun τ hτ ↦ (bdry_robin_of_isFixedPt σ _ _ h0τ₁ hsmall hK01 hinit hz (hsubT hτ)).2⟩⟩

private theorem extend_isSolutionIBVP2_of_bdd {σ : ℝ} {K u : ℝ × ℝ → ℝ} {T₀ M : ℝ} (hT₀ : 0 < T₀)
    (hK : ContDiffOn ℝ 1 K nonnegHalfPlaneStrip)
    (hu : IsSolutionIBVP2 σ K (ENNReal.ofReal T₀) u)
    (hbdd : ∀ τ ∈ Set.Ico 0 T₀, spatialSupNorm u τ ≤ M) :
    ∃ T' : ℝ≥0∞, ENNReal.ofReal T₀ < T' ∧ ∃ u' : ℝ × ℝ → ℝ, IsSolutionIBVP2 σ K T' u' := by
  have hM : 0 ≤ M := (spatialSupNorm_nonneg u 0).trans (hbdd 0 ⟨le_rfl, hT₀⟩)
  have hK_top : ContDiffOn ℝ 1 K (compactStrip 0 (T₀ + 1)) :=
    hK.mono fun p hp ↦ mem_nonnegHalfPlaneStrip_iff.mpr
      ⟨(mem_compactStrip_iff.mp hp).1.1, (mem_compactStrip_iff.mp hp).2⟩
  let Kmax : ℝ := stripSupNorm 0 (T₀ + 1) K
  have hKmax : 0 ≤ Kmax := stripSupNorm_nonneg 0 (T₀ + 1) K
  let V : ℝ := (Nat.ceil T₀ : ℝ) * (2 * |σ| * Real.sinh M + 2 * Kmax * Real.exp (2 * M))
  have hV : 0 ≤ V := mul_nonneg (Nat.cast_nonneg _) (add_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg σ)) (Real.sinh_nonneg_iff.mpr hM))
    (by positivity))
  let R : ℝ := M + 2 * V + 2 * V + 4 * |σ| * Real.sinh M + 1
  have hR1 : 1 ≤ R := by
    have := Real.sinh_nonneg_iff.mpr hM; dsimp [R]; nlinarith [abs_nonneg σ]
  let C₁ : ℝ := R + 4 * Kmax * Real.exp (2 * R) + 4 * |σ| * Real.cosh (M + 1) * R + 1
  let M₁ : ℝ := max (8 * Kmax * Real.exp (2 * R)) (1 + 4 * |σ| * Real.cosh R)
  let δ : ℝ := min (1 / 4) (min (1 / C₁) (min (1 / R) (1 / (2 * M₁))))
  have hC₁ : 0 < C₁ := by
    have := Real.cosh_pos (M + 1); dsimp [C₁]; positivity
  have hM₁ : 1 ≤ M₁ :=
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg σ))
      (Real.cosh_pos R).le)).trans (le_max_right _ _)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (lt_min (one_div_pos.mpr hC₁)
    (lt_min (one_div_pos.mpr (by linarith)) (one_div_pos.mpr (by linarith))))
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
  have hup_T₀ : ContDiffOn ℝ 2 u (timeInterval (ENNReal.ofReal T₀) ×ˢ rodInterval) := by
    rw [← stripDomain_def]; exact hu.contDiffOn
  have hu_0τ₀ : ContDiffOn ℝ 2 u (compactStrip 0 τ₀) := by
    rw [compactStrip_def]; exact hup_T₀.mono (Set.prod_mono hsub_0τ₀ Subset.rfl)
  have hpde_0τ₀ : SatisfiesWavePDEOn (Set.Icc 0 τ₀) K u := by
    rw [satisfiesWavePDEOn_def]; intro p hp
    rw [partialTauSqOn_strip_eq hJ0 hJT₀ hsub_0τ₀ hup_T₀ (fun _ _ ↦ rfl) hp]
    exact (satisfiesWavePDEOn_def _ _ _).mp hu.pde p ⟨hsub_0τ₀ hp.1, hp.2⟩
  have hK_0τ₀ : ContinuousOn K (compactStrip 0 τ₀) :=
    hK_top.continuousOn.mono (compactStrip_subset le_rfl (hτ₀_lt.le.trans (by linarith)))
  have hw_T₀ := hu.satisfiesCharacteristicWaveOn (hK_top.continuousOn.mono fun p hp ↦ by
    have hpm := mem_stripDomain_iff.mp hp
    have hp1 := hpm.1
    rw [timeInterval_ofReal] at hp1
    exact mem_compactStrip_iff.mpr ⟨⟨hp1.1, hp1.2.le.trans (by linarith)⟩, hpm.2⟩)
  have hw_0τ₀ : SatisfiesCharacteristicWaveOn (Set.Icc 0 τ₀) K u :=
    hw_T₀.mono_Icc hJT₀ (hup_T₀.of_le one_le_two) h0τ₀.le hsub_0τ₀
  have hu_bd : ∀ p ∈ compactStrip 0 τ₀, |u p| ≤ M := fun p hp ↦ by
    have hpm := mem_compactStrip_iff.mp hp
    have hτm : p.1 ∈ Set.Ico 0 T₀ := ⟨hpm.1.1, hpm.1.2.trans_lt hτ₀_lt⟩
    have hsc : ContinuousOn (fun y ↦ u (p.1, y)) rodInterval :=
      hu_0τ₀.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hy ↦ mem_compactStrip_iff.mpr ⟨hpm.1, hy⟩
    exact (abs_le_spatialSupNorm hsc hpm.2).trans (hbdd p.1 hτm)
  have hnull_bd := null_bdd_on_compactStrip (.robin σ) h0τ₀ hM hK_0τ₀ hw_0τ₀ hu.init_pos
    (fun y hy ↦ by
      rw [partialTauOn_mono hJ0 hJT₀ hsub_0τ₀ (hup_T₀.of_le one_le_two)
        ⟨⟨le_rfl, h0τ₀.le⟩, hy⟩]; exact hu.init_vel y hy)
    (fun r hr ↦ ⟨hu.bdry_left r (hsub_0τ₀ hr), hu.bdry_right r (hsub_0τ₀ hr)⟩) hu_bd
  have hceil_le : (Nat.ceil τ₀ : ℝ) ≤ (Nat.ceil T₀ : ℝ) :=
    Nat.cast_le.mpr (Nat.ceil_mono hτ₀_lt.le)
  have hKmax_0 : stripSupNorm 0 τ₀ K ≤ Kmax :=
    stripSupNorm_mono le_rfl h0τ₀.le (hτ₀_lt.le.trans (by linarith)) hK_top.continuousOn
  let f : ℝ → ℝ := fun y ↦ u (τ₀, y)
  let g : ℝ → ℝ := fun y ↦ partialTauOn (Set.Icc 0 τ₀) u (τ₀, y)
  obtain ⟨hinit, hcompat2⟩ := compat_slice_of_c2 (.robin σ) h0τ₀ hu_0τ₀ hpde_0τ₀
    (fun r hr ↦ ⟨hu.bdry_left r (hsub_0τ₀ hr), hu.bdry_right r (hsub_0τ₀ hr)⟩)
    (τ := τ₀) ⟨h0τ₀.le, le_rfl⟩
  have hfg_bd : ∀ y ∈ rodInterval, |g y| ≤ V ∧ |derivWithin f rodInterval y| ≤ V := fun y hy ↦ by
    have hnb := hnull_bd (τ₀, y) (mem_compactStrip_iff.mpr ⟨⟨h0τ₀.le, le_rfl⟩, hy⟩)
    simp only [bcoeff_robin] at hnb
    have hc_le : 2 * |σ| * Real.sinh M + 2 * stripSupNorm 0 τ₀ K * Real.exp (2 * M) ≤
        2 * |σ| * Real.sinh M + 2 * Kmax * Real.exp (2 * M) := by gcongr
    have hV_le : (Nat.ceil τ₀ : ℝ) *
        (2 * |σ| * Real.sinh M + 2 * stripSupNorm 0 τ₀ K * Real.exp (2 * M)) ≤ V :=
      mul_le_mul hceil_le hc_le (add_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg σ))
        (Real.sinh_nonneg_iff.mpr hM))
        (mul_nonneg (mul_nonneg zero_le_two (stripSupNorm_nonneg 0 τ₀ K)) (Real.exp_pos _).le))
        (Nat.cast_nonneg _)
    have hadd := add_nullPlusOn_nullMinusOn (Set.Icc 0 τ₀) u (τ₀, y)
    have hsub := sub_nullPlusOn_nullMinusOn (Set.Icc 0 τ₀) u (τ₀, y)
    have hu0p : ContDiffOn ℝ 1 u (Set.Icc 0 τ₀ ×ˢ rodInterval) := by
      rw [← compactStrip_def]; exact hu_0τ₀.of_le one_le_two
    have hdf : derivWithin f rodInterval y = partialLambda u (τ₀, y) :=
      (hasDerivWithinAt_partialLambda hu0p (p := (τ₀, y))
        ⟨⟨h0τ₀.le, le_rfl⟩, hy⟩).derivWithin (uniqueDiffOn_rodInterval y hy)
    have hvp := hnb.1.trans hV_le; have hwp := hnb.2.trans hV_le
    refine ⟨?_, ?_⟩
    · dsimp only [g]; rw [abs_le]
      constructor <;>
        linarith [(abs_le.mp hvp).1, (abs_le.mp hvp).2, (abs_le.mp hwp).1, (abs_le.mp hwp).2]
    · rw [hdf, abs_le]
      constructor <;>
        linarith [(abs_le.mp hvp).1, (abs_le.mp hvp).2, (abs_le.mp hwp).1, (abs_le.mp hwp).2]
  have hf_bd : rodSupNorm f ≤ M := (rodSupNorm_le_iff hinit.continuousOn_f).mpr fun y hy ↦
    hu_bd (τ₀, y) (mem_compactStrip_iff.mpr ⟨⟨h0τ₀.le, le_rfl⟩, hy⟩)
  have hg_bd : rodSupNorm g ≤ V := (rodSupNorm_le_iff hinit.continuousOn_g).mpr fun y hy ↦
    (hfg_bd y hy).1
  have hdf_bd : rodSupNorm (derivWithin f rodInterval) ≤ V :=
    (rodSupNorm_le_iff hinit.continuousOn_deriv_f).mpr fun y hy ↦ (hfg_bd y hy).2
  let Rloc : ℝ := ballRadius (.robin σ) f g
  have hRloc_pos : 0 < Rloc := ballRadius_pos (.robin σ) f g
  have hRloc_le : Rloc ≤ R := by
    rw [show Rloc = ballRadius (.robin σ) f g from rfl, ballRadius_def, bcoeff_robin]
    have hsh := Real.sinh_le_sinh.mpr hf_bd
    dsimp [R]; nlinarith [abs_nonneg σ]
  have hK_0τ₂ : ContDiffOn ℝ 1 K (compactStrip 0 τ₂) :=
    hK_top.mono (compactStrip_subset le_rfl hτ₂_le)
  have hK_τ₀τ₂ : ContDiffOn ℝ 1 K (compactStrip τ₀ τ₂) :=
    hK_0τ₂.mono (compactStrip_subset h0τ₀.le le_rfl)
  have hK_mono2 : stripSupNorm τ₀ τ₂ K ≤ Kmax :=
    stripSupNorm_mono h0τ₀.le hτ₀τ₂.le hτ₂_le hK_top.continuousOn
  have hRδ_le : Rloc * δ ≤ 1 := by
    have h1 : δ ≤ 1 / R := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : R * δ ≤ 1 := (le_div_iff₀' (by linarith)).mp h1 |>.trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right hRloc_le hδ_pos.le).trans h2
  have hsinh_mvt : Real.sinh (rodSupNorm f + Rloc * δ) - Real.sinh (rodSupNorm f) ≤
      Real.cosh (M + 1) * (R * δ) := by
    let a := rodSupNorm f; let b := rodSupNorm f + Rloc * δ
    have ha_nn : 0 ≤ a := rodSupNorm_nonneg f
    have hab : a ≤ b := by dsimp [a, b]; nlinarith [hRloc_pos, hδ_pos]
    have hb_hi : b ≤ M + 1 := by dsimp [b]; linarith
    have hmvt := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
      Real.continuous_sinh.continuousOn
      (fun x _ ↦ Real.differentiableAt_sinh.differentiableWithinAt)
      (fun x hx ↦ by
        have hx' := interior_subset hx
        rw [Real.deriv_sinh]
        exact Real.cosh_le_cosh.mpr ((abs_le.mpr ⟨by linarith [ha_nn, hx'.1],
          hx'.2.trans hb_hi⟩).trans (le_abs_self (M + 1))))
      a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
    have hba : b - a = Rloc * δ := by dsimp [a, b]; ring
    rw [hba] at hmvt
    exact hmvt.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRloc_le hδ_pos.le)
      (Real.cosh_pos _).le)
  have hst : smallTimeCond (.robin σ) f g K τ₀ τ₂ := by
    rw [smallTimeCond_def, bcoeff_robin, show τ₂ - τ₀ = δ by dsimp [τ₂]; ring]
    have h1 : δ ≤ 1 / C₁ := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : C₁ * δ ≤ 1 := (le_div_iff₀' hC₁).mp h1 |>.trans_eq (by ring)
    have hexp := Real.exp_le_exp.mpr (by linarith : 2 * ballRadius (.robin σ) f g ≤ 2 * R)
    have h_t1 : ballRadius (.robin σ) f g * δ ≤ R * δ :=
      mul_le_mul_of_nonneg_right hRloc_le hδ_pos.le
    have h_t2 : 4 * stripSupNorm τ₀ τ₂ K * Real.exp (2 * ballRadius (.robin σ) f g) * δ ≤
        4 * Kmax * Real.exp (2 * R) * δ :=
      mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hK_mono2 (by norm_num))
        hexp (Real.exp_pos _).le (by positivity)) hδ_pos.le
    have h_t3 : 4 * |σ| * Real.sinh (rodSupNorm f + ballRadius (.robin σ) f g * δ) -
          4 * |σ| * Real.sinh (rodSupNorm f) ≤ 4 * |σ| * Real.cosh (M + 1) * R * δ := by
      have hm := mul_le_mul_of_nonneg_left hsinh_mvt (by positivity : 0 ≤ 4 * |σ|)
      linarith
    have hsum : R * δ + 4 * Kmax * Real.exp (2 * R) * δ +
        4 * |σ| * Real.cosh (M + 1) * R * δ ≤ C₁ * δ := by
      have : C₁ * δ = R * δ + 4 * Kmax * Real.exp (2 * R) * δ +
          4 * |σ| * Real.cosh (M + 1) * R * δ + δ := by dsimp [C₁]; ring
      linarith [hδ_pos]
    linarith
  have hm : contractionConst (.robin σ) K Rloc τ₀ τ₂ * (τ₂ - τ₀) < 1 := by
    have h1 : δ ≤ 1 / (2 * M₁) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hexp := Real.exp_le_exp.mpr (by linarith : 2 * Rloc ≤ 2 * R)
    have hcosh := Real.cosh_le_cosh.mpr
      ((abs_le.mpr ⟨by linarith [hRloc_pos], hRloc_le⟩).trans (le_abs_self R))
    have hM_le : contractionConst (.robin σ) K Rloc τ₀ τ₂ ≤ M₁ := by
      rw [contractionConst_def, bcoeff_robin]
      exact max_le_max (mul_le_mul (mul_le_mul_of_nonneg_left hK_mono2 (by norm_num)) hexp
        (Real.exp_pos _).le (by positivity))
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcosh (by positivity)))
    have hprod := mul_le_mul hM_le h1 hδ_pos.le (by linarith)
    have hhalf : M₁ * (1 / (2 * M₁)) = 1 / 2 := by field_simp [show M₁ ≠ 0 by linarith]
    rw [show τ₂ - τ₀ = δ by dsimp [τ₂]; ring]; linarith
  let z := localFixedPoint (.robin σ) f g hτ₀τ₂.le (by dsimp [τ₂]; linarith)
    hK_τ₀τ₂.continuousOn hinit hst hm
  have hz := isFixedPt_localFixedPoint (.robin σ) f g hτ₀τ₂.le (by dsimp [τ₂]; linarith)
    hK_τ₀τ₂.continuousOn hinit hst hm
  let u₂ := stripExt hτ₀τ₂.le (z 0)
  have hu₂_c2 := contDiffOn_two_of_isFixedPt (.robin σ) f g hτ₀τ₂ (by dsimp [τ₂]; linarith)
    hK_τ₀τ₂.continuousOn hK_τ₀τ₂ hinit hcompat2 hz
  have hpde₂ := wavePDE_of_isFixedPt (.robin σ) f g hτ₀τ₂ (by dsimp [τ₂]; linarith)
    hK_τ₀τ₂.continuousOn hK_τ₀τ₂ hinit hcompat2 hz
  have hmatch_u : ∀ y ∈ rodInterval, u (τ₀, y) = u₂ (τ₀, y) := fun y hy ↦
    (init_of_isFixedPt (.robin σ) f g hτ₀τ₂ (by dsimp [τ₂]; linarith)
      hK_τ₀τ₂.continuousOn hinit hz hy).1.symm
  have hmatch_ut : ∀ y ∈ rodInterval,
      partialTauOn (Set.Icc 0 τ₀) u (τ₀, y) = partialTauOn (Set.Icc τ₀ τ₂) u₂ (τ₀, y) :=
    fun y hy ↦ (init_of_isFixedPt (.robin σ) f g hτ₀τ₂ (by dsimp [τ₂]; linarith)
      hK_τ₀τ₂.continuousOn hinit hz hy).2.symm
  obtain ⟨hglue_c2, hglue_pde, hglue_l, hglue_r⟩ := glue_c2_pde h0τ₀ hτ₀τ₂ hu_0τ₀ hu₂_c2
    hpde_0τ₀ hpde₂ hmatch_u hmatch_ut
  let u' := glueTime τ₀ u u₂
  let T' : ℝ≥0∞ := ENNReal.ofReal τ₂
  have hT' : 0 < T' := ENNReal.ofReal_pos.mpr (h0τ₀.trans hτ₀τ₂)
  have hsubT' : timeInterval T' ⊆ Set.Icc 0 τ₂ := fun τ hτ ↦ by
    rw [timeInterval_ofReal] at hτ; exact Set.Ico_subset_Icc_self hτ
  have hJ_T' := uniqueDiffOn_timeInterval hT'; have hJ_Icc := uniqueDiffOn_Icc (h0τ₀.trans hτ₀τ₂)
  have hglue_c2p : ContDiffOn ℝ 2 u' (Set.Icc 0 τ₂ ×ˢ rodInterval) := by rwa [← compactStrip_def]
  have hglue_c1p := hglue_c2p.of_le one_le_two
  have hpde_T' : SatisfiesWavePDEOn (timeInterval T') K u' := by
    rw [satisfiesWavePDEOn_def]; intro p hp
    have hpI : p ∈ Set.Icc 0 τ₂ ×ˢ rodInterval := ⟨hsubT' hp.1, hp.2⟩
    rw [partialTauSqOn_strip_eq hJ_T' hJ_Icc hsubT' hglue_c2p (fun _ _ ↦ rfl) hp]
    exact (satisfiesWavePDEOn_def _ _ _).mp hglue_pde p hpI
  refine ⟨T', (ENNReal.ofReal_lt_ofReal_iff (h0τ₀.trans hτ₀τ₂)).mpr hT₀_lt_τ₂, u', ?_⟩
  have hglue_sub : stripDomain T' ⊆ compactStrip 0 τ₂ := by
    rw [stripDomain_def, compactStrip_def]; exact Set.prod_mono hsubT' Subset.rfl
  refine ⟨hT', hglue_c2.mono hglue_sub, hpde_T',
    fun y hy ↦ by dsimp [u']; rw [glueTime_left _ _ h0τ₀.le, hu.init_pos y hy],
    fun y hy ↦ ?_, fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have h0_eq :
        partialTauOn (Set.Icc 0 τ₀) u' (0, y) = partialTauOn (Set.Icc 0 τ₀) u (0, y) := by
      rw [partialTauOn_def, partialTauOn_def]
      exact derivWithin_congr (fun s hs ↦ glueTime_left _ _ hs.2) (glueTime_left _ _ h0τ₀.le)
    rw [partialTauOn_mono hJ_T' hJ_Icc hsubT' hglue_c1p ⟨zero_mem_timeInterval_iff.mpr hT', hy⟩,
      ← partialTauOn_mono hJ0 hJ_Icc (Set.Icc_subset_Icc_right hτ₀τ₂.le) hglue_c1p
        ⟨⟨le_rfl, h0τ₀.le⟩, hy⟩,
      h0_eq, partialTauOn_mono hJ0 hJT₀ hsub_0τ₀ (hup_T₀.of_le one_le_two)
        ⟨⟨le_rfl, h0τ₀.le⟩, hy⟩]
    exact hu.init_vel y hy
  · rcases le_or_gt τ τ₀ with hle | hlt
    · have hτm := mem_compactStrip_const_zero ⟨(hsubT' hτ).1, hle⟩
      dsimp [u']; rw [glueTime_left _ _ hle, (hglue_l _ hτm).2]
      exact hu.bdry_left τ (hsub_0τ₀ ⟨(hsubT' hτ).1, hle⟩)
    · have hτm := mem_compactStrip_const_zero ⟨hlt.le, (hsubT' hτ).2⟩
      dsimp [u']; rw [glueTime_right _ _ hmatch_u hlt.le zero_mem_rodInterval, (hglue_r _ hτm).2]
      exact (bdry_robin_of_isFixedPt σ f g hτ₀τ₂ (by dsimp [τ₂]; linarith) hK_τ₀τ₂.continuousOn
        hinit hz ⟨hlt.le, (hsubT' hτ).2⟩).1
  · rcases le_or_gt τ τ₀ with hle | hlt
    · have hτm := mem_compactStrip_const_one ⟨(hsubT' hτ).1, hle⟩
      dsimp [u']; rw [glueTime_left _ _ hle, (hglue_l _ hτm).2]
      exact hu.bdry_right τ (hsub_0τ₀ ⟨(hsubT' hτ).1, hle⟩)
    · have hτm := mem_compactStrip_const_one ⟨hlt.le, (hsubT' hτ).2⟩
      dsimp [u']; rw [glueTime_right _ _ hmatch_u hlt.le one_mem_rodInterval, (hglue_r _ hτm).2]
      exact (bdry_robin_of_isFixedPt σ f g hτ₀τ₂ (by dsimp [τ₂]; linarith) hK_τ₀τ₂.continuousOn
        hinit hz ⟨hlt.le, (hsubT' hτ).2⟩).2

/-- **Maximal existence and uniqueness for the tethered galaxy IBVP `\eqref{IBVP2}` (Theorem
`\ref{GWPBA}`)**: for every `σ : ℝ` and `C^1` curvature `K` on `[0, ∞) × [0, 1]`, there exists a
unique maximal `C^2` classical solution `(T, u)` on `[0, T) × [0, 1]`. -/
theorem exists_isMaximalSolutionIBVP2 (σ : ℝ) {K : ℝ × ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 K nonnegHalfPlaneStrip) :
    ∃ (T : ℝ≥0∞) (u : ℝ × ℝ → ℝ), IsMaximalSolutionIBVP2 σ K T u := by
  classical
  let S : Set ℝ≥0∞ := {T' : ℝ≥0∞ | ∃ u' : ℝ × ℝ → ℝ, IsSolutionIBVP2 σ K T' u'}
  obtain ⟨T₁, hT₁, u₁, hu₁⟩ := exists_local_isSolutionIBVP2 σ hK
  let T : ℝ≥0∞ := sSup S
  have hT_pos : 0 < T := lt_of_lt_of_le hT₁ (le_csSup (OrderTop.bddAbove S) ⟨u₁, hu₁⟩)
  have hex : ∀ {τ : ℝ}, τ ∈ timeInterval T →
      ∃ p_sol : ℝ≥0∞ × (ℝ × ℝ → ℝ),
        IsSolutionIBVP2 σ K p_sol.1 p_sol.2 ∧ τ ∈ timeInterval p_sol.1 :=
    fun {τ} hτ ↦ by
      obtain ⟨T', hT'S, hτT'⟩ := lt_sSup_iff.mp (mem_timeInterval_iff.mp hτ).2
      obtain ⟨u', hu'⟩ := hT'S
      exact ⟨(T', u'), hu', mem_timeInterval_iff.mpr ⟨(mem_timeInterval_iff.mp hτ).1, hτT'⟩⟩
  let u : ℝ × ℝ → ℝ := fun p ↦ if hp : p.1 ∈ timeInterval T then (Classical.choose (hex hp)).2 p
    else 0
  have heq_all : ∀ ⦃T' : ℝ≥0∞⦄ ⦃u' : ℝ × ℝ → ℝ⦄, IsSolutionIBVP2 σ K T' u' →
      Set.EqOn u u' (stripDomain T') := by
    intro T' u' hu' p hp
    have hT'T : T' ≤ T := le_csSup (OrderTop.bddAbove S) ⟨u', hu'⟩
    have hpT : p.1 ∈ timeInterval T := timeInterval_mono hT'T (mem_stripDomain_iff.mp hp).1
    simp only [u, hpT, ↓reduceDIte]
    let w := Classical.choose (hex hpT)
    obtain ⟨hw_sol, hw_mem⟩ := Classical.choose_spec (hex hpT)
    have hKm : ContinuousOn K (stripDomain (min w.1 T')) := hK.continuousOn.mono fun q hq ↦
      mem_nonnegHalfPlaneStrip_iff.mpr
        ⟨(mem_timeInterval_iff.mp (mem_stripDomain_iff.mp hq).1).1, (mem_stripDomain_iff.mp hq).2⟩
    exact eqOn_of_isSolutionIBVP2 hKm hw_sol hu'
      (mem_stripDomain_iff.mpr ⟨mem_timeInterval_iff.mpr ⟨(mem_timeInterval_iff.mp hw_mem).1,
        lt_min (mem_timeInterval_iff.mp hw_mem).2
          (mem_timeInterval_iff.mp (mem_stripDomain_iff.mp hp).1).2⟩,
        (mem_stripDomain_iff.mp hp).2⟩)
  have hJ_T := uniqueDiffOn_timeInterval hT_pos
  have hu_c2 : ContDiffOn ℝ 2 u (stripDomain T) := by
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
  have hu_c2p : ContDiffOn ℝ 2 u (timeInterval T ×ˢ rodInterval) := by rwa [← stripDomain_def]
  have hpde_T : SatisfiesWavePDEOn (timeInterval T) K u := by
    rw [satisfiesWavePDEOn_def]; intro p hp
    obtain ⟨T', hT'S, hpT'⟩ := lt_sSup_iff.mp (mem_timeInterval_iff.mp hp.1).2
    obtain ⟨u', hu'⟩ := hT'S
    have hT'T : T' ≤ T := le_csSup (OrderTop.bddAbove S) ⟨u', hu'⟩
    have hsub := timeInterval_mono hT'T; have hJ' := uniqueDiffOn_timeInterval hu'.pos_T
    have hp1' : p.1 ∈ timeInterval T' :=
      mem_timeInterval_iff.mpr ⟨(mem_timeInterval_iff.mp hp.1).1, hpT'⟩
    have heq_p : Set.EqOn u' u (timeInterval T' ×ˢ rodInterval) := fun q hq ↦
      (heq_all hu' (mem_stripDomain_iff.mpr hq)).symm
    have htsq : partialTauSqOn (timeInterval T') u' p = partialTauSqOn (timeInterval T) u p :=
      partialTauSqOn_strip_eq hJ' hJ_T hsub hu_c2p heq_p ⟨hp1', hp.2⟩
    have hlsq : partialLambdaSq u' p = partialLambdaSq u p := by
      have hcongr :
          Set.EqOn (partialLambda u') (partialLambda u) (timeInterval T' ×ˢ rodInterval) :=
        fun q hq ↦ partialLambda_strip_eq heq_p hq
      rw [partialLambdaSq_def, partialLambdaSq_def, partialLambda_def, partialLambda_def]
      exact derivWithin_congr (fun y hy ↦ hcongr ⟨hp1', hy⟩) (hcongr ⟨hp1', hp.2⟩)
    have hpde' := (satisfiesWavePDEOn_def _ _ _).mp hu'.pde p ⟨hp1', hp.2⟩
    rw [heq_p ⟨hp1', hp.2⟩, htsq, hlsq] at hpde'; exact hpde'
  have hu_sol : IsSolutionIBVP2 σ K T u := by
    refine ⟨hT_pos, hu_c2, hpde_T, ?_, ?_, ?_, ?_⟩
    · intro y hy
      rw [heq_all hu₁ (mem_stripDomain_iff.mpr ⟨zero_mem_timeInterval_iff.mpr hT₁, hy⟩)]
      exact hu₁.init_pos y hy
    · intro y hy
      have h0₁ : (0 : ℝ) ∈ timeInterval T₁ := zero_mem_timeInterval_iff.mpr hT₁
      have heq_p : Set.EqOn u₁ u (timeInterval T₁ ×ˢ rodInterval) := fun q hq ↦
        (heq_all hu₁ (mem_stripDomain_iff.mpr hq)).symm
      have hsub := timeInterval_mono (le_csSup (OrderTop.bddAbove S) ⟨u₁, hu₁⟩)
      rw [← partialTauOn_strip_eq (uniqueDiffOn_timeInterval hT₁) hJ_T hsub
        (hu_c2p.of_le one_le_two) heq_p ⟨h0₁, hy⟩]
      exact hu₁.init_vel y hy
    · intro τ hτ
      obtain ⟨T', hT'S, hτT'⟩ := lt_sSup_iff.mp (mem_timeInterval_iff.mp hτ).2
      obtain ⟨u', hu'⟩ := hT'S
      have hτ' : τ ∈ timeInterval T' :=
        mem_timeInterval_iff.mpr ⟨(mem_timeInterval_iff.mp hτ).1, hτT'⟩
      have heq_p : Set.EqOn u u' (timeInterval T' ×ˢ rodInterval) := fun q hq ↦
        heq_all hu' (mem_stripDomain_iff.mpr hq)
      rw [partialLambda_strip_eq heq_p ⟨hτ', zero_mem_rodInterval⟩,
        heq_all hu' (mem_stripDomain_iff.mpr ⟨hτ', zero_mem_rodInterval⟩)]
      exact hu'.bdry_left τ hτ'
    · intro τ hτ
      obtain ⟨T', hT'S, hτT'⟩ := lt_sSup_iff.mp (mem_timeInterval_iff.mp hτ).2
      obtain ⟨u', hu'⟩ := hT'S
      have hτ' : τ ∈ timeInterval T' :=
        mem_timeInterval_iff.mpr ⟨(mem_timeInterval_iff.mp hτ).1, hτT'⟩
      have heq_p : Set.EqOn u u' (timeInterval T' ×ˢ rodInterval) := fun q hq ↦
        heq_all hu' (mem_stripDomain_iff.mpr hq)
      rw [partialLambda_strip_eq heq_p ⟨hτ', one_mem_rodInterval⟩,
        heq_all hu' (mem_stripDomain_iff.mpr ⟨hτ', one_mem_rodInterval⟩)]
      exact hu'.bdry_right τ hτ'
  exact ⟨T, u, ⟨hu_sol, fun T' u' hu' ↦
    ⟨le_csSup (OrderTop.bddAbove S) ⟨u', hu'⟩, fun p hp ↦ (heq_all hu' hp).symm⟩⟩⟩

/-- **Blow-up alternative for maximal solutions of `\eqref{IBVP2}` (Theorem `\ref{GWPBA}`)**:
either `T = ⊤` or `BlowsUpAt u T.toReal`. -/
theorem isMaximalSolutionIBVP2_blowup_alternative {σ : ℝ} {K : ℝ × ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 K nonnegHalfPlaneStrip) {T : ℝ≥0∞} {u : ℝ × ℝ → ℝ}
    (hmax : IsMaximalSolutionIBVP2 σ K T u) :
    T = ⊤ ∨ BlowsUpAt u T.toReal := by
  by_contra! hnot
  obtain ⟨hTne, hnob⟩ := hnot
  have hT₀ : 0 < T.toReal := ENNReal.toReal_pos hmax.toIsSolution.pos_T.ne' hTne
  have hTeq : T = ENNReal.ofReal T.toReal := (ENNReal.ofReal_toReal hTne).symm
  have hu' : IsSolutionIBVP2 σ K (ENNReal.ofReal T.toReal) u := hTeq ▸ hmax.toIsSolution
  obtain ⟨M, _, hbdd⟩ := bdd_of_not_blowsUpAt hT₀ hu'.contDiffOn.continuousOn hnob
  obtain ⟨T', hT_lt, u', hu''⟩ := extend_isSolutionIBVP2_of_bdd hT₀ hK hu' hbdd
  exact (hT_lt.trans_le (hTeq ▸ (hmax.maximal hu'').1)).false

/-- If a maximal solution `(T, u)` of `\eqref{IBVP2}` satisfies `‖u(τ, ·)‖_{L^∞} ≤ M` on
`timeInterval T`, then `T = ⊤`. -/
theorem isMaximalSolutionIBVP2_global_of_bdd {σ : ℝ} {K : ℝ × ℝ → ℝ}
    (hK : ContDiffOn ℝ 1 K nonnegHalfPlaneStrip) {T : ℝ≥0∞} {u : ℝ × ℝ → ℝ}
    (hmax : IsMaximalSolutionIBVP2 σ K T u) {M : ℝ}
    (hbdd : ∀ τ ∈ timeInterval T, spatialSupNorm u τ ≤ M) : T = ⊤ := by
  rcases isMaximalSolutionIBVP2_blowup_alternative hK hmax with rfl | hblow
  · rfl
  · exfalso
    have hne : T ≠ ⊤ := fun h ↦ by
      subst h; rw [ENNReal.toReal_top, blowsUpAt_def] at hblow; exact lt_irrefl _ hblow.1
    have hTeq : T = ENNReal.ofReal T.toReal := (ENNReal.ofReal_toReal hne).symm
    have hT₀ : 0 < T.toReal := ENNReal.toReal_pos hmax.toIsSolution.pos_T.ne' hne
    exact not_blowsUpAt_of_bdd hT₀ (fun τ hτ ↦ hbdd τ (by rwa [hTeq, timeInterval_ofReal])) hblow

/-- Uniqueness of maximal solutions of `\eqref{IBVP2}`. -/
theorem isMaximalSolutionIBVP2_unique {σ : ℝ} {K : ℝ × ℝ → ℝ} {T₁ T₂ : ℝ≥0∞} {u₁ u₂ : ℝ × ℝ → ℝ}
    (h₁ : IsMaximalSolutionIBVP2 σ K T₁ u₁) (h₂ : IsMaximalSolutionIBVP2 σ K T₂ u₂) :
    T₁ = T₂ ∧ Set.EqOn u₁ u₂ (stripDomain T₁) :=
  ⟨le_antisymm (h₂.maximal h₁.toIsSolution).1 (h₁.maximal h₂.toIsSolution).1,
   (h₂.maximal h₁.toIsSolution).2⟩

end Papers.arxiv_2507_21227
