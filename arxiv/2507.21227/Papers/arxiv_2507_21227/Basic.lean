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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2507_21227.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Topology

/-!
# Spatial Supremum Norm, Wave IBVPs, and Energy Functionals

Spatial `L^∞([0, 1])` norm, finite-time blow-up predicate, characteristic and classical wave
equations, initial boundary value problem formulations for the free-endpoint rigid rod and the
tethered galaxy system, and energy functionals, formalized from Simão Correia, José Natário, and
Jorge Drumond Silva, *"Elastic rigid rod in an expanding universe"*, `arXiv:2507.21227v1`.

## Main declarations

- `Papers.«arxiv-2507.21227».spatialSupNorm`, `BlowsUpAt`: spatial `L^∞([0, 1])` norm and
  finite-time blow-up predicate `limsup_{τ ↗ T₀} ‖u(τ, ·)‖_{L^∞} = +∞`.
- `Papers.«arxiv-2507.21227».SatisfiesCharacteristicWaveOn`, `SatisfiesWavePDEOn`,
  `IsSolutionIBVP`, `IsC2SolutionIBVP`, `IsMaximalSolutionIBVP`, `IsSolutionIBVP2`,
  `IsMaximalSolutionIBVP2`: classical and characteristic solution predicates for the free-endpoint
  rod IBVP and the nonlinear-boundary tethered galaxy IBVP.
- `Papers.«arxiv-2507.21227».rodEnergy`, `tetheredEnergy`, `IsTimeMonotoneCurvature`: energy
  functionals `H(τ)` and curvature monotonicity `K̇ ≥ 0`.

## Source correspondence

- `Expanding_rod.tex`, Section 3 (`\label{section3}`): IBVP `\label{IBVP}` and energy `H(τ)`.
- `Expanding_rod.tex`, Section 5 (`\label{section5}`): tethered galaxy IBVP `\label{IBVP2}` and
  modified energy functional.
- `Expanding_rod.tex`, Appendix B (`\label{appendixB}`): maximal existence interval `[0, T)` and
  blow-up alternative (`\label{GWPBA}`).

## Formalization notes

For the Dirichlet IBVP (`\label{IBVP}`), a globally `C^2` solution on `[0, T) × [0, 1]` exists
only when the corner compatibility condition `K(0, 0) = K(0, 1) = 0` holds; for general continuous
or smooth `K` (including constant `K > 0` in Section 4), the unique solution produced by the
integral system in Appendix B is globally `C^1` on `[0, T) × [0, 1]` and satisfies the
characteristic wave equations `L⁻ L⁺ u = L⁺ L⁻ u = -K e^{-2u}` everywhere. Both `IsSolutionIBVP`
(`C^1` characteristic solution) and `IsC2SolutionIBVP` (`C^2` classical solution) are defined here
and related in `MaximalSolution.lean`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Topology

/-! ### 1. Spatial Supremum Norm and Finite-Time Blow-Up -/

/-- Spatial `L^∞([0, 1])` norm `‖u(τ, ·)‖_{L^∞} = sup_{λ ∈ [0, 1]} |u(τ, λ)|` at time `τ`. -/
def spatialSupNorm (u : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ :=
  sSup ((fun y ↦ |u (τ, y)|) '' rodInterval)

theorem spatialSupNorm_def (u : ℝ × ℝ → ℝ) (τ : ℝ) :
    spatialSupNorm u τ = sSup ((fun y ↦ |u (τ, y)|) '' rodInterval) := by rfl

theorem bddAbove_abs_image_rodInterval {u : ℝ × ℝ → ℝ} {τ : ℝ}
    (hu : ContinuousOn (fun y ↦ u (τ, y)) rodInterval) :
    BddAbove ((fun y ↦ |u (τ, y)|) '' rodInterval) :=
  (isCompact_rodInterval.image_of_continuousOn hu.abs).bddAbove

theorem abs_le_spatialSupNorm {u : ℝ × ℝ → ℝ} {τ y : ℝ}
    (hu : ContinuousOn (fun y ↦ u (τ, y)) rodInterval) (hy : y ∈ rodInterval) :
    |u (τ, y)| ≤ spatialSupNorm u τ := by
  rw [spatialSupNorm_def]
  exact le_csSup (bddAbove_abs_image_rodInterval hu) ⟨y, hy, rfl⟩

theorem spatialSupNorm_nonneg (u : ℝ × ℝ → ℝ) (τ : ℝ) :
    0 ≤ spatialSupNorm u τ := by
  rw [spatialSupNorm_def]
  by_cases h : BddAbove ((fun y ↦ |u (τ, y)|) '' rodInterval)
  · exact le_trans (abs_nonneg (u (τ, 0))) (le_csSup h ⟨0, zero_mem_rodInterval, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove h]

theorem spatialSupNorm_le_iff {u : ℝ × ℝ → ℝ} {τ M : ℝ}
    (hu : ContinuousOn (fun y ↦ u (τ, y)) rodInterval) :
    spatialSupNorm u τ ≤ M ↔ ∀ y ∈ rodInterval, |u (τ, y)| ≤ M := by
  rw [spatialSupNorm_def, csSup_le_iff (bddAbove_abs_image_rodInterval hu)
    (rodInterval_nonempty.image _)]
  constructor
  · exact fun h y hy ↦ h |u (τ, y)| ⟨y, hy, rfl⟩
  · rintro h _ ⟨y, hy, rfl⟩
    exact h y hy

@[simp]
theorem spatialSupNorm_eq_zero_of_forall_zero {u : ℝ × ℝ → ℝ} {τ : ℝ}
    (h : ∀ y ∈ rodInterval, u (τ, y) = 0) :
    spatialSupNorm u τ = 0 := by
  have himg : ((fun y ↦ |u (τ, y)|) '' rodInterval) = {0} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ ⟨0, zero_mem_rodInterval, by simp [h 0 zero_mem_rodInterval, hr]⟩⟩
    rintro ⟨y, hy, rfl⟩
    simp [h y hy]
  rw [spatialSupNorm_def, himg, csSup_singleton]

/-- Continuity of `τ ↦ ‖u(τ, ·)‖_{L^∞([0, 1])}` on `J` for `u` continuous on `J × [0, 1]`. -/
theorem continuousOn_spatialSupNorm {J : Set ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContinuousOn u (J ×ˢ rodInterval)) :
    ContinuousOn (spatialSupNorm u) J := by
  rw [Metric.continuousOn_iff]
  intro τ₀ hτ₀ ε hε
  have hpoint : ∀ y : ℝ, ∃ δ > 0, y ∈ rodInterval → ∀ τ ∈ J, |τ - τ₀| < δ →
      ∀ z ∈ rodInterval, |z - y| < δ → |u (τ, z) - u (τ₀, y)| < ε / 4 := by
    intro y
    by_cases hy : y ∈ rodInterval
    · have hcont := Metric.continuousWithinAt_iff.mp (hu (τ₀, y) ⟨hτ₀, hy⟩) (ε / 4) (by linarith)
      rcases hcont with ⟨δ, hδ, hball⟩
      refine ⟨δ, hδ, fun _ τ hτ hτd z hz hzd ↦ ?_⟩
      have hdist : dist (τ, z) (τ₀, y) < δ :=
        Prod.dist_eq.trans_lt (max_lt hτd hzd)
      exact hball ⟨hτ, hz⟩ hdist
    · exact ⟨1, zero_lt_one, fun hy' ↦ False.elim (hy hy')⟩
  choose δ hδpos hδbound using hpoint
  rcases isCompact_rodInterval.elim_nhds_subcover
      (fun y ↦ Metric.ball y (δ y))
      (fun y _ ↦ Metric.ball_mem_nhds y (hδpos y)) with ⟨F, hFsub, hFcov⟩
  have hFne : F.Nonempty := by
    rcases Set.mem_iUnion₂.mp (hFcov zero_mem_rodInterval) with ⟨y, hyF, _⟩
    exact ⟨y, hyF⟩
  let δ₀ : ℝ := F.inf' hFne δ
  have hδ₀pos : 0 < δ₀ := (Finset.lt_inf'_iff hFne).mpr fun y _ ↦ hδpos y
  refine ⟨δ₀, hδ₀pos, fun τ hτ hτdist ↦ ?_⟩
  have hslice_τ : ContinuousOn (fun y ↦ u (τ, y)) rodInterval :=
    hu.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy ↦ ⟨hτ, hy⟩)
  have hslice_0 : ContinuousOn (fun y ↦ u (τ₀, y)) rodInterval :=
    hu.comp (continuousOn_const.prodMk continuousOn_id) (fun y hy ↦ ⟨hτ₀, hy⟩)
  have hpointwise : ∀ z ∈ rodInterval, |u (τ, z) - u (τ₀, z)| ≤ ε / 2 := by
    intro z hz
    rcases Set.mem_iUnion₂.mp (hFcov hz) with ⟨y, hyF, hzy⟩
    have hy_rod : y ∈ rodInterval := hFsub y hyF
    have hτy : |τ - τ₀| < δ y := lt_of_lt_of_le hτdist (Finset.inf'_le δ hyF)
    have h1 := hδbound y hy_rod τ hτ hτy z hz (Metric.mem_ball.mp hzy)
    have h2 := hδbound y hy_rod τ₀ hτ₀ (by simp [hδpos y]) z hz (Metric.mem_ball.mp hzy)
    have hlt : |u (τ, z) - u (τ₀, z)| < ε / 2 := by
      calc |u (τ, z) - u (τ₀, z)|
          = |(u (τ, z) - u (τ₀, y)) - (u (τ₀, z) - u (τ₀, y))| := by ring_nf
        _ ≤ |u (τ, z) - u (τ₀, y)| + |u (τ₀, z) - u (τ₀, y)| := abs_sub _ _
        _ < ε / 4 + ε / 4 := add_lt_add h1 h2
        _ = ε / 2 := by ring
    exact hlt.le
  have hle1 : spatialSupNorm u τ ≤ spatialSupNorm u τ₀ + ε / 2 := by
    rw [spatialSupNorm_le_iff hslice_τ]
    intro z hz
    calc |u (τ, z)| ≤ |u (τ₀, z)| + |u (τ, z) - u (τ₀, z)| := by
          simpa [sub_eq_add_neg, add_comm] using abs_add_le (u (τ₀, z)) (u (τ, z) - u (τ₀, z))
      _ ≤ spatialSupNorm u τ₀ + ε / 2 :=
          add_le_add (abs_le_spatialSupNorm hslice_0 hz) (hpointwise z hz)
  have hle2 : spatialSupNorm u τ₀ ≤ spatialSupNorm u τ + ε / 2 := by
    rw [spatialSupNorm_le_iff hslice_0]
    intro z hz
    calc |u (τ₀, z)| ≤ |u (τ, z)| + |u (τ, z) - u (τ₀, z)| := by
          have := abs_add_le (u (τ, z)) (u (τ₀, z) - u (τ, z))
          rw [abs_sub_comm] at this
          simpa using this
      _ ≤ spatialSupNorm u τ + ε / 2 :=
          add_le_add (abs_le_spatialSupNorm hslice_τ hz) (hpointwise z hz)
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith, by linarith⟩) (half_lt_self hε)

/-- Finite-time blow-up of `u` at `T₀ > 0`:
`limsup_{τ ↗ T₀} ‖u(τ, ·)‖_{L^∞([0, 1])} = +∞` in `ℝ≥0∞`. -/
def BlowsUpAt (u : ℝ × ℝ → ℝ) (T₀ : ℝ) : Prop :=
  0 < T₀ ∧ Filter.limsup (fun τ ↦ ENNReal.ofReal (spatialSupNorm u τ)) (𝓝[<] T₀) = ⊤

theorem blowsUpAt_def (u : ℝ × ℝ → ℝ) (T₀ : ℝ) :
    BlowsUpAt u T₀ ↔
      0 < T₀ ∧ Filter.limsup (fun τ ↦ ENNReal.ofReal (spatialSupNorm u τ)) (𝓝[<] T₀) = ⊤ := by
  exact Iff.rfl

/-- If `‖u(τ, ·)‖_{L^∞} ≤ M` on `[0, T₀)` for `0 < T₀`, then `u` cannot blow up at `T₀`. -/
theorem not_blowsUpAt_of_bdd {u : ℝ × ℝ → ℝ} {T₀ M : ℝ} (hT₀ : 0 < T₀)
    (hbdd : ∀ τ ∈ Set.Ico 0 T₀, spatialSupNorm u τ ≤ M) :
    ¬ BlowsUpAt u T₀ := by
  rw [blowsUpAt_def]
  rintro ⟨_, hlim⟩
  have hev : ∀ᶠ τ in 𝓝[<] T₀,
      ENNReal.ofReal (spatialSupNorm u τ) ≤ ENNReal.ofReal (max M 0) := by
    have hmem : Set.Ioo 0 T₀ ∈ 𝓝[<] T₀ := Ioo_mem_nhdsLT hT₀
    filter_upwards [hmem] with τ hτ
    exact ENNReal.ofReal_le_ofReal
      ((hbdd τ ⟨hτ.1.le, hτ.2⟩).trans (le_max_left M 0))
  have hle : Filter.limsup (fun τ ↦ ENNReal.ofReal (spatialSupNorm u τ)) (𝓝[<] T₀) ≤
      ENNReal.ofReal (max M 0) :=
    Filter.limsup_le_of_le (by isBoundedDefault) hev
  rw [hlim] at hle
  exact ENNReal.ofReal_lt_top.not_ge hle

/-! ### 2. Characteristic and Classical Wave Equations and IBVPs -/

/-- Characteristic integral form of `-ü + u'' = K e^{-2u}` on `J ×ˢ rodInterval`, expressing
`L⁻ (L⁺ u) = -K e^{-2u}` along leftward characteristics and `L⁺ (L⁻ u) = -K e^{-2u}` along
rightward characteristics. -/
structure SatisfiesCharacteristicWaveOn (J : Set ℝ) (K u : ℝ × ℝ → ℝ) : Prop where
  /-- Along every leftward characteristic segment `s ↦ (s, ξ - s)` in `J × [0, 1]`, `L⁺ u` changes
  by `-∫_{s₁}^{s₂} K(s, ξ - s) e^{-2u(s, ξ - s)} ds`. -/
  nullPlus_along_minus :
    ∀ ⦃s₁ s₂ ξ : ℝ⦄, s₁ ≤ s₂ → s₁ ∈ J → s₂ ∈ J →
      ξ - s₁ ∈ rodInterval → ξ - s₂ ∈ rodInterval →
      nullPlusOn J u (s₂, ξ - s₂) - nullPlusOn J u (s₁, ξ - s₁) =
        -∫ s in s₁..s₂, K (s, ξ - s) * Real.exp (-2 * u (s, ξ - s))
  /-- Along every rightward characteristic segment `s ↦ (s, η + s)` in `J × [0, 1]`, `L⁻ u` changes
  by `-∫_{s₁}^{s₂} K(s, η + s) e^{-2u(s, η + s)} ds`. -/
  nullMinus_along_plus :
    ∀ ⦃s₁ s₂ η : ℝ⦄, s₁ ≤ s₂ → s₁ ∈ J → s₂ ∈ J →
      η + s₁ ∈ rodInterval → η + s₂ ∈ rodInterval →
      nullMinusOn J u (s₂, η + s₂) - nullMinusOn J u (s₁, η + s₁) =
        -∫ s in s₁..s₂, K (s, η + s) * Real.exp (-2 * u (s, η + s))

/-- Pointwise classical nonlinear wave equation `-ü + u'' = K e^{-2u}` on `J ×ˢ rodInterval`. -/
def SatisfiesWavePDEOn (J : Set ℝ) (K u : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ J ×ˢ rodInterval,
    -partialTauSqOn J u p + partialLambdaSq u p = K p * Real.exp (-2 * u p)

theorem satisfiesWavePDEOn_def (J : Set ℝ) (K u : ℝ × ℝ → ℝ) :
    SatisfiesWavePDEOn J K u ↔
      ∀ p ∈ J ×ˢ rodInterval,
        -partialTauSqOn J u p + partialLambdaSq u p = K p * Real.exp (-2 * u p) := by
  exact Iff.rfl

/-- Every `C^2` classical solution of `-ü + u'' = K e^{-2u}` on a convex interval `J` with
nonempty interior satisfies the characteristic wave equations `L⁻ L⁺ u = L⁺ L⁻ u = -K e^{-2u}`. -/
theorem SatisfiesWavePDEOn.satisfiesCharacteristicWaveOn {J : Set ℝ} (hJconv : Convex ℝ J)
    (hJint : (interior J).Nonempty) {K u : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (J ×ˢ rodInterval))
    (hu : ContDiffOn ℝ 2 u (J ×ˢ rodInterval))
    (hpde : SatisfiesWavePDEOn J K u) :
    SatisfiesCharacteristicWaveOn J K u := by
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_convex hJconv hJint
  let S : Set (ℝ × ℝ) := J ×ˢ rodInterval
  have hS : UniqueDiffOn ℝ S := hJ.prod uniqueDiffOn_rodInterval
  have hSconv : Convex ℝ S := hJconv.prod convex_rodInterval
  have hrod_int : (interior rodInterval).Nonempty := by
    rw [rodInterval_def, interior_Icc]
    exact ⟨1 / 2, by norm_num, by norm_num⟩
  have hSint : (interior S).Nonempty := by
    rw [interior_prod_eq]
    exact hJint.prod hrod_int
  have hScl : S ⊆ closure (interior S) := by
    rw [hSconv.closure_interior_eq_closure_of_nonempty_interior hSint]
    exact subset_closure
  have hu1 : ContDiffOn ℝ 1 u S := hu.of_le one_le_two
  have hdf1 : ContDiffOn ℝ 1 (fderivWithin ℝ u S) S :=
    hu.fderivWithin hS (m := 1) (by norm_num)
  have htau_c1 : ContDiffOn ℝ 1 (partialTauOn J u) S :=
    (hdf1.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr
      fun _ hp ↦ partialTauOn_eq_fderivWithin hJ hu1 hp
  have hlam_c1 : ContDiffOn ℝ 1 (partialLambda u) S :=
    (hdf1.clm_apply (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr
      fun _ hp ↦ partialLambda_eq_fderivWithin hu1 hp
  have hplus_c1 : ContDiffOn ℝ 1 (nullPlusOn J u) S := by
    rw [nullPlusOn_eq]
    exact htau_c1.add hlam_c1
  have hminus_c1 : ContDiffOn ℝ 1 (nullMinusOn J u) S := by
    rw [nullMinusOn_eq]
    exact htau_c1.sub hlam_c1
  have hmixed : ∀ p ∈ S,
      partialLambda (partialTauOn J u) p = partialTauOn J (partialLambda u) p := by
    intro p hp
    have hsymm : IsSymmSndFDerivWithinAt ℝ u S p :=
      (hu p hp).isSymmSndFDerivWithinAt (by simp) hS (hScl hp) hp
    have h1 : partialLambda (partialTauOn J u) p =
        fderivWithin ℝ (fderivWithin ℝ u S) S p (0, 1) (1, 0) := by
      rw [partialLambda_eq_fderivWithin htau_c1 hp]
      have hfeq : Set.EqOn (partialTauOn J u) (fun q ↦ fderivWithin ℝ u S q (1, 0)) S :=
        fun q hq ↦ partialTauOn_eq_fderivWithin hJ hu1 hq
      have hfd := (hdf1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
      have happ : HasFDerivWithinAt (fun q ↦ fderivWithin ℝ u S q (1, 0))
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
            (fderivWithin ℝ (fderivWithin ℝ u S) S p)) S p :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasFDerivWithinAt p hfd
      rw [(happ.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨S, self_mem_nhdsWithin, hfeq⟩) (hfeq hp)).fderivWithin (hS p hp)]
      rfl
    have h2 : partialTauOn J (partialLambda u) p =
        fderivWithin ℝ (fderivWithin ℝ u S) S p (1, 0) (0, 1) := by
      rw [partialTauOn_eq_fderivWithin hJ hlam_c1 hp]
      have hfeq : Set.EqOn (partialLambda u) (fun q ↦ fderivWithin ℝ u S q (0, 1)) S :=
        fun q hq ↦ partialLambda_eq_fderivWithin hu1 hq
      have hfd := (hdf1.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
      have happ : HasFDerivWithinAt (fun q ↦ fderivWithin ℝ u S q (0, 1))
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
            (fderivWithin ℝ (fderivWithin ℝ u S) S p)) S p :=
        (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasFDerivWithinAt p hfd
      rw [(happ.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨S, self_mem_nhdsWithin, hfeq⟩) (hfeq hp)).fderivWithin (hS p hp)]
      rfl
    rw [h1, h2]
    exact hsymm.eq (0, 1) (1, 0)
  have hnull_minus_plus : ∀ p ∈ S,
      nullMinusOn J (nullPlusOn J u) p = -K p * Real.exp (-2 * u p) := by
    intro p hp
    have hptau : partialTauOn J (nullPlusOn J u) p =
        partialTauSqOn J u p + partialTauOn J (partialLambda u) p := by
      have hd1 := hasDerivWithinAt_partialTauOn hJ htau_c1 hp
      have hd2 := hasDerivWithinAt_partialTauOn hJ hlam_c1 hp
      rw [partialTauOn_def, partialTauSqOn_def, nullPlusOn_eq]
      exact (hd1.add hd2).derivWithin (hJ p.1 hp.1)
    have hplam : partialLambda (nullPlusOn J u) p =
        partialLambda (partialTauOn J u) p + partialLambdaSq u p := by
      have hd1 := hasDerivWithinAt_partialLambda htau_c1 hp
      have hd2 := hasDerivWithinAt_partialLambda hlam_c1 hp
      rw [partialLambda_def, partialLambdaSq_def, nullPlusOn_eq]
      exact (hd1.add hd2).derivWithin (uniqueDiffOn_rodInterval p.2 hp.2)
    rw [nullMinusOn_def, hptau, hplam, hmixed p hp, partialTauSqOn_def, partialLambdaSq_def]
    have hpde_p := hpde p hp
    rw [partialTauSqOn_def, partialLambdaSq_def] at hpde_p
    linarith
  have hnull_plus_minus : ∀ p ∈ S,
      nullPlusOn J (nullMinusOn J u) p = -K p * Real.exp (-2 * u p) := by
    intro p hp
    have hptau : partialTauOn J (nullMinusOn J u) p =
        partialTauSqOn J u p - partialTauOn J (partialLambda u) p := by
      have hd1 := hasDerivWithinAt_partialTauOn hJ htau_c1 hp
      have hd2 := hasDerivWithinAt_partialTauOn hJ hlam_c1 hp
      rw [partialTauOn_def, partialTauSqOn_def, nullMinusOn_eq]
      exact (hd1.sub hd2).derivWithin (hJ p.1 hp.1)
    have hplam : partialLambda (nullMinusOn J u) p =
        partialLambda (partialTauOn J u) p - partialLambdaSq u p := by
      have hd1 := hasDerivWithinAt_partialLambda htau_c1 hp
      have hd2 := hasDerivWithinAt_partialLambda hlam_c1 hp
      rw [partialLambda_def, partialLambdaSq_def, nullMinusOn_eq]
      exact (hd1.sub hd2).derivWithin (uniqueDiffOn_rodInterval p.2 hp.2)
    rw [nullPlusOn_def, hptau, hplam, hmixed p hp, partialTauSqOn_def, partialLambdaSq_def]
    have hpde_p := hpde p hp
    rw [partialTauSqOn_def, partialLambdaSq_def] at hpde_p
    linarith
  constructor
  · intro s₁ s₂ ξ hs hs₁ hs₂ hy₁ hy₂
    have hmaps : MapsTo (fun r ↦ (r, ξ - r)) (Set.Icc s₁ s₂) S := by
      intro r ⟨hr1, hr2⟩
      refine ⟨hJconv.ordConnected.out hs₁ hs₂ ⟨hr1, hr2⟩, ?_⟩
      rw [mem_rodInterval_iff] at hy₁ hy₂ ⊢
      exact ⟨by linarith [hy₂.1], by linarith [hy₁.2]⟩
    have hderiv : ∀ s ∈ Set.Ioo s₁ s₂,
        HasDerivAt (fun r ↦ nullPlusOn J u (r, ξ - r))
          (-K (s, ξ - s) * Real.exp (-2 * u (s, ξ - s))) s := by
      intro s hsI
      have hd := hasDerivWithinAt_along_nullMinus hJ hplus_c1 hmaps (Set.Ioo_subset_Icc_self hsI)
      rw [hnull_minus_plus (s, ξ - s) (hmaps (Set.Ioo_subset_Icc_self hsI))] at hd
      exact hd.hasDerivAt (Icc_mem_nhds hsI.1 hsI.2)
    have hcurve_cont : ContinuousOn (fun r : ℝ ↦ (r, ξ - r)) (Set.Icc s₁ s₂) :=
      continuousOn_id.prodMk (continuousOn_const.sub continuousOn_id)
    have hcont_int : ContinuousOn (fun s ↦ -K (s, ξ - s) * Real.exp (-2 * u (s, ξ - s)))
        (Set.uIcc s₁ s₂) := by
      rw [Set.uIcc_of_le hs]
      exact (hK.comp hcurve_cont hmaps).neg.mul
        (Real.continuous_exp.comp_continuousOn ((hu1.continuousOn.comp hcurve_cont hmaps).const_smul
          (-2 : ℝ)))
    have hcont_f : ContinuousOn (fun r ↦ nullPlusOn J u (r, ξ - r)) (Set.Icc s₁ s₂) :=
      hplus_c1.continuousOn.comp hcurve_cont hmaps
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hcont_f hderiv
      hcont_int.intervalIntegrable
    rw [← hint]
    simp [neg_mul]
  · intro s₁ s₂ η hs hs₁ hs₂ hy₁ hy₂
    have hmaps : MapsTo (fun r ↦ (r, η + r)) (Set.Icc s₁ s₂) S := by
      intro r ⟨hr1, hr2⟩
      refine ⟨hJconv.ordConnected.out hs₁ hs₂ ⟨hr1, hr2⟩, ?_⟩
      rw [mem_rodInterval_iff] at hy₁ hy₂ ⊢
      exact ⟨by linarith [hy₁.1], by linarith [hy₂.2]⟩
    have hderiv : ∀ s ∈ Set.Ioo s₁ s₂,
        HasDerivAt (fun r ↦ nullMinusOn J u (r, η + r))
          (-K (s, η + s) * Real.exp (-2 * u (s, η + s))) s := by
      intro s hsI
      have hd := hasDerivWithinAt_along_nullPlus hJ hminus_c1 hmaps (Set.Ioo_subset_Icc_self hsI)
      rw [hnull_plus_minus (s, η + s) (hmaps (Set.Ioo_subset_Icc_self hsI))] at hd
      exact hd.hasDerivAt (Icc_mem_nhds hsI.1 hsI.2)
    have hcurve_cont : ContinuousOn (fun r : ℝ ↦ (r, η + r)) (Set.Icc s₁ s₂) :=
      continuousOn_id.prodMk (continuousOn_const.add continuousOn_id)
    have hcont_int : ContinuousOn (fun s ↦ -K (s, η + s) * Real.exp (-2 * u (s, η + s)))
        (Set.uIcc s₁ s₂) := by
      rw [Set.uIcc_of_le hs]
      exact (hK.comp hcurve_cont hmaps).neg.mul
        (Real.continuous_exp.comp_continuousOn ((hu1.continuousOn.comp hcurve_cont hmaps).const_smul
          (-2 : ℝ)))
    have hcont_f : ContinuousOn (fun r ↦ nullMinusOn J u (r, η + r)) (Set.Icc s₁ s₂) :=
      hminus_c1.continuousOn.comp hcurve_cont hmaps
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hcont_f hderiv
      hcont_int.intervalIntegrable
    rw [← hint]
    simp [neg_mul]

/-- Solution of the fixed-endpoint relaxed rod IBVP (`\label{IBVP}`) on `[0, T) × [0, 1]`:
`u ∈ C^1([0, T) × [0, 1])` satisfying the characteristic wave equation `-ü + u'' = K e^{-2u}`
with `u(0, λ) = u̇(0, λ) = 0` and `u(τ, 0) = u(τ, 1) = 0`. -/
structure IsSolutionIBVP (K : ℝ × ℝ → ℝ) (T : ℝ≥0∞) (u : ℝ × ℝ → ℝ) : Prop where
  /-- Positivity of the lifespan `T > 0`. -/
  pos_T : 0 < T
  /-- Global `C^1` regularity on `[0, T) × [0, 1]`. -/
  contDiffOn : ContDiffOn ℝ 1 u (stripDomain T)
  /-- Characteristic wave equation `L⁻ L⁺ u = L⁺ L⁻ u = -K e^{-2u}` on `[0, T) × [0, 1]`. -/
  wave : SatisfiesCharacteristicWaveOn (timeInterval T) K u
  /-- Initially relaxed and stationary rod `u(0, λ) = 0` for `λ ∈ [0, 1]`. -/
  init_pos : ∀ y ∈ rodInterval, u (0, y) = 0
  /-- Initially zero velocity `u̇(0, λ) = 0` for `λ ∈ [0, 1]`. -/
  init_vel : ∀ y ∈ rodInterval, partialTauOn (timeInterval T) u (0, y) = 0
  /-- Zero-stress left boundary `u(τ, 0) = 0` for `τ ∈ [0, T)`. -/
  bdry_left : ∀ τ ∈ timeInterval T, u (τ, 0) = 0
  /-- Zero-stress right boundary `u(τ, 1) = 0` for `τ ∈ [0, T)`. -/
  bdry_right : ∀ τ ∈ timeInterval T, u (τ, 1) = 0

/-- Classical `C^2` solution of the fixed-endpoint rod IBVP (`\label{IBVP}`) on `[0, T) × [0, 1]`.
Exists when `K(0, 0) = K(0, 1) = 0`; see `MaximalSolution.lean` and
`README.md#formalization-notes`. -/
structure IsC2SolutionIBVP (K : ℝ × ℝ → ℝ) (T : ℝ≥0∞) (u : ℝ × ℝ → ℝ) : Prop where
  /-- Positivity of the lifespan `T > 0`. -/
  pos_T : 0 < T
  /-- Global `C^2` regularity up to the boundary on `[0, T) × [0, 1]`. -/
  contDiffOn : ContDiffOn ℝ 2 u (stripDomain T)
  /-- Pointwise nonlinear wave equation `-ü + u'' = K e^{-2u}` on `[0, T) × [0, 1]`. -/
  pde : SatisfiesWavePDEOn (timeInterval T) K u
  /-- Initial displacement `u(0, λ) = 0` on `[0, 1]`. -/
  init_pos : ∀ y ∈ rodInterval, u (0, y) = 0
  /-- Initial velocity `u̇(0, λ) = 0` on `[0, 1]`. -/
  init_vel : ∀ y ∈ rodInterval, partialTauOn (timeInterval T) u (0, y) = 0
  /-- Left Dirichlet condition `u(τ, 0) = 0` on `[0, T)`. -/
  bdry_left : ∀ τ ∈ timeInterval T, u (τ, 0) = 0
  /-- Right Dirichlet condition `u(τ, 1) = 0` on `[0, T)`. -/
  bdry_right : ∀ τ ∈ timeInterval T, u (τ, 1) = 0

theorem interior_timeInterval_nonempty {T : ℝ≥0∞} (hT : 0 < T) :
    (interior (timeInterval T)).Nonempty := by
  rcases eq_or_ne T ⊤ with rfl | hne
  · rw [timeInterval_top, interior_Ici]
    exact ⟨1, by norm_num⟩
  · have hpos : 0 < T.toReal := ENNReal.toReal_pos hT.ne' hne
    have hTeq : T = ENNReal.ofReal T.toReal := (ENNReal.ofReal_toReal hne).symm
    rw [hTeq, timeInterval_ofReal, interior_Ico]
    exact ⟨T.toReal / 2, by linarith, by linarith⟩

/-- Every `C^2` classical solution of IBVP (`\label{IBVP}`) is a `C^1` characteristic solution. -/
theorem IsC2SolutionIBVP.isSolutionIBVP {K : ℝ × ℝ → ℝ} {T : ℝ≥0∞} {u : ℝ × ℝ → ℝ}
    (hK : ContinuousOn K (stripDomain T)) (hu : IsC2SolutionIBVP K T u) :
    IsSolutionIBVP K T u where
  pos_T := hu.pos_T
  contDiffOn := hu.contDiffOn.of_le one_le_two
  wave := hu.pde.satisfiesCharacteristicWaveOn (convex_timeInterval T)
    (interior_timeInterval_nonempty hu.pos_T) (by rwa [← stripDomain_def])
    (by rw [← stripDomain_def]; exact hu.contDiffOn)
  init_pos := hu.init_pos
  init_vel := hu.init_vel
  bdry_left := hu.bdry_left
  bdry_right := hu.bdry_right

/-- Maximal solution `(T, u)` of IBVP (`\label{IBVP}`) on `[0, T) × [0, 1]`. -/
structure IsMaximalSolutionIBVP (K : ℝ × ℝ → ℝ) (T : ℝ≥0∞) (u : ℝ × ℝ → ℝ) : Prop where
  /-- `u` solves IBVP (`\label{IBVP}`) on `[0, T) × [0, 1]`. -/
  toIsSolution : IsSolutionIBVP K T u
  /-- Every solution `(T', u')` satisfies `T' ≤ T` and agrees with `u` on `[0, T') × [0, 1]`. -/
  maximal : ∀ ⦃T' : ℝ≥0∞⦄ ⦃u' : ℝ × ℝ → ℝ⦄,
    IsSolutionIBVP K T' u' → T' ≤ T ∧ Set.EqOn u' u (stripDomain T')

/-- Classical `C^2` solution of the tethered galaxy IBVP (`\label{IBVP2}`) with parameter `σ` on
`[0, T) × [0, 1]`: `-ü + u'' = K e^{-2u}`, `u(0, λ) = u̇(0, λ) = 0`,
`u'(τ, 0) = σ sinh u(τ, 0)`, and `u'(τ, 1) = -σ sinh u(τ, 1)`. -/
structure IsSolutionIBVP2 (σ : ℝ) (K : ℝ × ℝ → ℝ) (T : ℝ≥0∞) (u : ℝ × ℝ → ℝ) : Prop where
  /-- Positivity of the lifespan `T > 0`. -/
  pos_T : 0 < T
  /-- Global `C^2` regularity up to the boundary on `[0, T) × [0, 1]`. -/
  contDiffOn : ContDiffOn ℝ 2 u (stripDomain T)
  /-- Pointwise nonlinear wave equation `-ü + u'' = K e^{-2u}` on `[0, T) × [0, 1]`. -/
  pde : SatisfiesWavePDEOn (timeInterval T) K u
  /-- Initial displacement `u(0, λ) = 0` on `[0, 1]`. -/
  init_pos : ∀ y ∈ rodInterval, u (0, y) = 0
  /-- Initial velocity `u̇(0, λ) = 0` on `[0, 1]`. -/
  init_vel : ∀ y ∈ rodInterval, partialTauOn (timeInterval T) u (0, y) = 0
  /-- Nonlinear Robin condition `u'(τ, 0) = σ sinh u(τ, 0)` at the left galaxy `λ = 0`. -/
  bdry_left : ∀ τ ∈ timeInterval T, partialLambda u (τ, 0) = σ * Real.sinh (u (τ, 0))
  /-- Nonlinear Robin condition `u'(τ, 1) = -σ sinh u(τ, 1)` at the right galaxy `λ = 1`. -/
  bdry_right : ∀ τ ∈ timeInterval T, partialLambda u (τ, 1) = -σ * Real.sinh (u (τ, 1))

theorem IsSolutionIBVP2.satisfiesCharacteristicWaveOn {σ : ℝ} {K : ℝ × ℝ → ℝ} {T : ℝ≥0∞}
    {u : ℝ × ℝ → ℝ} (hK : ContinuousOn K (stripDomain T)) (hu : IsSolutionIBVP2 σ K T u) :
    SatisfiesCharacteristicWaveOn (timeInterval T) K u :=
  hu.pde.satisfiesCharacteristicWaveOn (convex_timeInterval T)
    (interior_timeInterval_nonempty hu.pos_T) (by rwa [← stripDomain_def])
    (by rw [← stripDomain_def]; exact hu.contDiffOn)

/-- Maximal `C^2` classical solution `(T, u)` of the tethered galaxy IBVP (`\label{IBVP2}`). -/
structure IsMaximalSolutionIBVP2 (σ : ℝ) (K : ℝ × ℝ → ℝ) (T : ℝ≥0∞)
    (u : ℝ × ℝ → ℝ) : Prop where
  /-- `u` solves IBVP (`\label{IBVP2}`) on `[0, T) × [0, 1]`. -/
  toIsSolution : IsSolutionIBVP2 σ K T u
  /-- Every `C^2` solution `(T', u')` satisfies `T' ≤ T` and agrees on `[0, T') × [0, 1]`. -/
  maximal : ∀ ⦃T' : ℝ≥0∞⦄ ⦃u' : ℝ × ℝ → ℝ⦄,
    IsSolutionIBVP2 σ K T' u' → T' ≤ T ∧ Set.EqOn u' u (stripDomain T')

/-! ### 3. Energy Functionals and Curvature Monotonicity -/

/-- Energy functional `H(τ) = ∫_0^1 (u̇² + u'² - K e^{-2u}) dλ` for the free-endpoint rod IBVP. -/
def rodEnergy (J : Set ℝ) (K u : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1,
    (partialTauOn J u (τ, y) ^ 2 + partialLambda u (τ, y) ^ 2 -
      K (τ, y) * Real.exp (-2 * u (τ, y)))

theorem rodEnergy_def (J : Set ℝ) (K u : ℝ × ℝ → ℝ) (τ : ℝ) :
    rodEnergy J K u τ =
      ∫ y in (0 : ℝ)..1,
        (partialTauOn J u (τ, y) ^ 2 + partialLambda u (τ, y) ^ 2 -
          K (τ, y) * Real.exp (-2 * u (τ, y))) := by rfl

/-- Modified energy functional
`H_σ(τ) = ∫_0^1 (u̇² + u'² - K e^{-2u}) dλ + 2σ (cosh u(τ, 0) + cosh u(τ, 1))`
for the tethered galaxy IBVP. -/
def tetheredEnergy (σ : ℝ) (J : Set ℝ) (K u : ℝ × ℝ → ℝ) (τ : ℝ) : ℝ :=
  rodEnergy J K u τ + 2 * σ * (Real.cosh (u (τ, 0)) + Real.cosh (u (τ, 1)))

theorem tetheredEnergy_def (σ : ℝ) (J : Set ℝ) (K u : ℝ × ℝ → ℝ) (τ : ℝ) :
    tetheredEnergy σ J K u τ =
      rodEnergy J K u τ + 2 * σ * (Real.cosh (u (τ, 0)) + Real.cosh (u (τ, 1))) := by rfl

/-- Monotonicity condition `K̇ ≥ 0` on `[0, ∞) × [0, 1]` for a `C^1` curvature field `K`. -/
def IsTimeMonotoneCurvature (K : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 K nonnegHalfPlaneStrip ∧
    ∀ p ∈ nonnegHalfPlaneStrip, 0 ≤ partialTauOn (Set.Ici 0) K p

theorem isTimeMonotoneCurvature_def (K : ℝ × ℝ → ℝ) :
    IsTimeMonotoneCurvature K ↔
      ContDiffOn ℝ 1 K nonnegHalfPlaneStrip ∧
        ∀ p ∈ nonnegHalfPlaneStrip, 0 ≤ partialTauOn (Set.Ici 0) K p := by
  exact Iff.rfl

@[simp]
theorem isTimeMonotoneCurvature_iff {K : ℝ × ℝ → ℝ} :
    IsTimeMonotoneCurvature K ↔
      ContDiffOn ℝ 1 K nonnegHalfPlaneStrip ∧
        ∀ p ∈ nonnegHalfPlaneStrip, 0 ≤ partialTauOn (Set.Ici 0) K p := by
  exact Iff.rfl

end Papers.arxiv_2507_21227
