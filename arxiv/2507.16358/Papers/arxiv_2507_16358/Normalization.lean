module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Argyrios Christodoulou, "A note on the
   boundary dynamics of holomorphic iterated function systems", arXiv:2507.16358,
   https://arxiv.org/abs/2507.16358, DOI: https://doi.org/10.1017/s0305004126102084. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.BMOA
public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import PaperLib.Analysis.Complex.WolffDenjoyStability
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

import PaperLib.Analysis.Complex.AngularDerivative
import Mathlib.Analysis.Complex.OpenMapping
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Distance
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.Vitali
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Normalization and Stability Reductions for Holomorphic Left Iterated Function Systems

Formalizes the preliminary definitions, the interior stability theorem
(`Theorem \ref{thm: stability}`), the Vitali–Porter tail-convergence reduction, the subsequence
extraction (`\eqref{dk}`), and the recursive involutive Möbius normalization scheme
(`\eqref{assumption 1}`–`\eqref{measure}`, `\eqref{Fm}`) from Sections 1–3 of Argyrios
Christodoulou, *"A note on the boundary dynamics of holomorphic iterated function systems"*.

## Main declarations

* `Papers.arxiv_2507_16358.isHolomorphicSelfMap`: holomorphic self-maps of the open unit disc
  `Metric.ball (0 : ℂ) 1`.
* `Papers.arxiv_2507_16358.isInnerSelfMap`: inner holomorphic self-maps (`|f*(ζ)| = 1`
  almost everywhere on `Complex.unitCircleSet`).
* `Papers.arxiv_2507_16358.stability_leftIFS`: interior stability theorem
  (`Theorem \ref{thm: stability}`).
* `Papers.arxiv_2507_16358.tendstoLocallyUniformlyOn_tailLeftIFS_zero`: Vitali–Porter tail
  convergence for left iterated function systems of non-constant self-maps.
* `Papers.arxiv_2507_16358.NormalizedIFS` and
  `Papers.arxiv_2507_16358.exists_normalizedIFS`: complete sparse-subsequence and involutive
  Möbius normalization data (`\eqref{assumption 1}`–`\eqref{measure}`, `\eqref{Fm}`).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2507_16358

/-! ### 1. Holomorphic and Inner Self-Maps of the Unit Disc -/

/-- A map `f : ℂ → ℂ` is a holomorphic self-map of the open unit disc `Metric.ball (0 : ℂ) 1`. -/
def isHolomorphicSelfMap (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)

/-- Definitional unfolding of `isHolomorphicSelfMap`. -/
theorem isHolomorphicSelfMap_def (f : ℂ → ℂ) :
    isHolomorphicSelfMap f ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ MapsTo f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
  Iff.rfl

/-- Characterization of `isHolomorphicSelfMap` via norm bound `< 1` on `ball (0 : ℂ) 1`. -/
theorem isHolomorphicSelfMap_iff {f : ℂ → ℂ} :
    isHolomorphicSelfMap f ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < 1 := by
  simp [isHolomorphicSelfMap_def, MapsTo]

/-- A map `f : ℂ → ℂ` is an inner self-map of the open unit disc (`|f*(ζ)| = 1` for
`Complex.unitCircleMeasure`-almost every `ζ`). -/
def isInnerSelfMap (f : ℂ → ℂ) : Prop :=
  Complex.IsInnerFunction f

/-- Definitional unfolding of `isInnerSelfMap`. -/
theorem isInnerSelfMap_def (f : ℂ → ℂ) :
    isInnerSelfMap f ↔ Complex.IsInnerFunction f :=
  Iff.rfl

/-- Characterization of `isInnerSelfMap` in terms of `isHolomorphicSelfMap` and unit-modulus
radial boundary limits `Complex.unitCircleMeasure`-almost everywhere. -/
theorem isInnerSelfMap_iff {f : ℂ → ℂ} :
    isInnerSelfMap f ↔
      isHolomorphicSelfMap f ∧
        ∀ᵐ ζ ∂unitCircleMeasure, ‖innerRadialMap f ζ‖ = 1 := by
  rw [isInnerSelfMap_def, isHolomorphicSelfMap_def, isInnerFunction_iff]
  refine ⟨fun ⟨hd, hm, hae⟩ ↦ ⟨⟨hd, hm⟩, ?_⟩, fun ⟨⟨hd, hm⟩, hae⟩ ↦ ⟨hd, hm, ?_⟩⟩
  · filter_upwards [ae_mem_unitCircleSet, hae] with ζ hζ ⟨w, hw, htend⟩
    rw [innerRadialMap_eq_of_tendsto hζ htend]
    exact mem_unitCircleSet_iff.mp hw
  · filter_upwards [ae_mem_unitCircleSet,
      ae_exists_radial_limit_of_isBoundedHolomorphicOn
        ⟨hd, 1, zero_le_one, fun _ hz ↦ (mem_ball_zero_iff.mp (hm hz)).le⟩, hae]
      with ζ _ htend hnorm
    exact ⟨innerRadialMap f ζ, mem_unitCircleSet_iff.mpr hnorm, htend⟩

/-! ### 2. Interior Stability Theorem and Vitali–Porter Tail Convergence -/

/-- **Theorem (`\label{thm: stability}`, Christodoulou–Short 2021)**:
if `f` and every `f_n` are holomorphic self-maps of `Metric.ball (0 : ℂ) 1`, `f` fixes
`z₀ ∈ ball 0 1`, `f` is not an automorphism of `ball 0 1`, and `f_n → f` locally uniformly on
`ball 0 1`, then `Complex.leftIFS f` converges locally uniformly on `ball 0 1` to `z₀`. -/
theorem stability_leftIFS {f : ℂ → ℂ} (hf : isHolomorphicSelfMap f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hfz₀ : f z₀ = z₀)
    (hnot_aut : ¬ BijOn f (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {seq : ℕ → ℂ → ℂ} (hseq : ∀ n, isHolomorphicSelfMap (seq n))
    (hconv : TendstoLocallyUniformlyOn seq f atTop (ball (0 : ℂ) 1)) :
    TendstoLocallyUniformlyOn (leftIFS seq) (fun _ ↦ z₀) atTop (ball (0 : ℂ) 1) := by
  have hnot_ell : ¬ IsEllipticAut f := fun hell ↦ hnot_aut (isEllipticAut_iff.mp hell).2.1
  exact tendstoLocallyUniformlyOn_leftIFS_of_fixedPt_of_not_isEllipticAut
    hf.1 hf.2 hz₀ hfz₀ hnot_ell (fun n ↦ (hseq n).1) (fun n ↦ (hseq n).2) hconv

private lemma isPreconnected_ball_zero_one : IsPreconnected (ball (0 : ℂ) 1) :=
  (convex_ball (0 : ℂ) 1).isPreconnected

private lemma isLocallyBoundedOn_of_mapsTo_ball {seq : ℕ → ℂ → ℂ}
    (hmaps : ∀ n, MapsTo (seq n) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    TauCeti.IsLocallyBoundedOn seq (ball (0 : ℂ) 1) :=
  TauCeti.isLocallyBoundedOn_of_forall_norm_le fun n _ hw ↦
    (mem_ball_zero_iff.mp (hmaps n hw)).le

private lemma nhds_image_mem_of_not_const_ball {g : ℂ → ℂ} (hg : isHolomorphicSelfMap g)
    (hnc : ¬ ∀ z ∈ ball (0 : ℂ) 1, g z = g 0) {r : ℝ} (hr0 : 0 < r) :
    g '' ball (0 : ℂ) r ∈ 𝓝 (g 0) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have han_ball : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) := hg.1.analyticOnNhd isOpen_ball
  have han0 : AnalyticAt ℂ g 0 := han_ball 0 h0
  have hnot_ev : ¬ (g =ᶠ[𝓝 0] fun _ ↦ g 0) := fun hev ↦
    hnc fun z hz ↦ han_ball.eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const isPreconnected_ball_zero_one h0 hev hz
  have hopen := (han0.eventually_constant_or_nhds_le_map_nhds).resolve_left hnot_ev
  exact hopen (Filter.image_mem_map (Metric.ball_mem_nhds 0 hr0))

private lemma leftIFS_not_const_of_not_const {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, isHolomorphicSelfMap (f n))
    (hnc : ∀ n, ¬ ∀ z ∈ ball (0 : ℂ) 1, f n z = f n 0) (k : ℕ) :
    ¬ ∀ z ∈ ball (0 : ℂ) 1, leftIFS f k z = leftIFS f k 0 := by
  induction k with
  | zero => exact hnc 0
  | succ k ih =>
      intro hconst
      have hk_hol : isHolomorphicSelfMap (leftIFS f k) :=
        ⟨leftIFS_differentiableOn (fun n ↦ (hf n).1) (fun n ↦ (hf n).2) k,
         leftIFS_mapsTo (fun n ↦ (hf n).2) k⟩
      have himg_nhds := nhds_image_mem_of_not_const_ball hk_hol ih zero_lt_one
      obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.mem_nhds_iff.mp himg_nhds
      have h0_mem : leftIFS f k 0 ∈ ball (0 : ℂ) 1 :=
        leftIFS_mapsTo (fun n ↦ (hf n).2) k (mem_ball_self zero_lt_one)
      have han_next : AnalyticOnNhd ℂ (f (k + 1)) (ball (0 : ℂ) 1) :=
        (hf (k + 1)).1.analyticOnNhd isOpen_ball
      have hev : (f (k + 1)) =ᶠ[𝓝 (leftIFS f k 0)] fun _ ↦ f (k + 1) (leftIFS f k 0) := by
        filter_upwards [Metric.ball_mem_nhds (leftIFS f k 0) hδ0] with w hw
        obtain ⟨z, hzB, rfl⟩ := hδ_sub hw
        exact hconst z hzB
      exact hnc (k + 1) fun w hw ↦
        (han_next.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
          isPreconnected_ball_zero_one h0_mem hev hw).trans
          (han_next.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
            isPreconnected_ball_zero_one h0_mem hev (mem_ball_self zero_lt_one)).symm

/-- **Vitali–Porter tail convergence**: if `(f_n)` are non-constant holomorphic self-maps of
`ball (0 : ℂ) 1` and `Complex.leftIFS f` converges locally uniformly to `0` on `ball 0 1`, then
for every shift `n₀ : ℕ`, `Complex.leftIFS (fun j ↦ f (j + n₀))` converges locally uniformly to
`0` on `ball 0 1`. -/
theorem tendstoLocallyUniformlyOn_tailLeftIFS_zero {f : ℕ → ℂ → ℂ}
    (hf : ∀ n, isHolomorphicSelfMap (f n))
    (hnc : ∀ n, ¬ ∀ z ∈ ball (0 : ℂ) 1, f n z = f n 0)
    (hconv : TendstoLocallyUniformlyOn (leftIFS f) (fun _ ↦ (0 : ℂ)) atTop (ball (0 : ℂ) 1))
    (n₀ : ℕ) :
    TendstoLocallyUniformlyOn (leftIFS (fun j ↦ f (j + n₀))) (fun _ ↦ (0 : ℂ))
      atTop (ball (0 : ℂ) 1) := by
  cases n₀ with
  | zero => simpa using hconv
  | succ k₀ =>
      let tail : ℕ → ℂ → ℂ := leftIFS (fun j ↦ f (j + (k₀ + 1)))
      have htail_diff : ∀ r, DifferentiableOn ℂ (tail r) (ball (0 : ℂ) 1) := fun r ↦
        leftIFS_differentiableOn (fun j ↦ (hf (j + (k₀ + 1))).1)
          (fun j ↦ (hf (j + (k₀ + 1))).2) r
      have htail_maps : ∀ r, MapsTo (tail r) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun r ↦
        leftIFS_mapsTo (fun j ↦ (hf (j + (k₀ + 1))).2) r
      let init : ℂ → ℂ := leftIFS f k₀
      have hinit_hol : isHolomorphicSelfMap init :=
        ⟨leftIFS_differentiableOn (fun n ↦ (hf n).1) (fun n ↦ (hf n).2) k₀,
         leftIFS_mapsTo (fun n ↦ (hf n).2) k₀⟩
      have hinit_nc : ¬ ∀ z ∈ ball (0 : ℂ) 1, init z = init 0 :=
        leftIFS_not_const_of_not_const hf hnc k₀
      let A : Set ℂ := init '' ball (0 : ℂ) (1 / 2)
      have hA_sub : A ⊆ ball (0 : ℂ) 1 := by
        rintro _ ⟨z, hz, rfl⟩
        exact hinit_hol.2 (ball_subset_ball (by norm_num) hz)
      have hA_nhds : A ∈ 𝓝 (init 0) :=
        nhds_image_mem_of_not_const_ball hinit_hol hinit_nc (by norm_num)
      have hz₀_ball : init 0 ∈ ball (0 : ℂ) 1 := hinit_hol.2 (mem_ball_self zero_lt_one)
      have hacc : AccPt (init 0) (𝓟 A) := by
        rw [accPt_iff_frequently_nhdsNE]
        obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.mem_nhds_iff.mp hA_nhds
        rw [Filter.frequently_iff]
        intro U hU
        obtain ⟨ε, hε0, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU
        let ρ : ℝ := min (δ / 2) (ε / 2)
        have hρ0 : 0 < ρ := lt_min (half_pos hδ0) (half_pos hε0)
        refine ⟨init 0 + (ρ : ℂ), ?_, hδ_sub ?_⟩
        · refine hε_sub ⟨?_, ?_⟩
          · rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real,
              Real.norm_of_nonneg hρ0.le]
            exact (min_le_right _ _).trans_lt (half_lt_self hε0)
          · simp [hρ0.ne']
        · rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real,
            Real.norm_of_nonneg hρ0.le]
          exact (min_le_left _ _).trans_lt (half_lt_self hδ0)
      have hpoint : ∀ w ∈ A, Tendsto (fun r ↦ tail r w) atTop (𝓝 (0 : ℂ)) := by
        rintro _ ⟨z, hz, rfl⟩
        have hz_ball : z ∈ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num) hz
        have hshift : Tendsto (fun r ↦ leftIFS f (r + (k₀ + 1)) z) atTop (𝓝 (0 : ℂ)) :=
          (hconv.tendsto_at hz_ball).comp (tendsto_add_atTop_nat (k₀ + 1))
        refine hshift.congr fun r ↦ ?_
        have h1 := leftIFS_add f k₀ r z
        rw [show k₀ + 1 + r = r + (k₀ + 1) by omega] at h1
        exact h1
      obtain ⟨q, hq_diff, hqA, hq_conv⟩ := TauCeti.vitali_of_tendsto isOpen_ball
        isPreconnected_ball_zero_one htail_diff (isLocallyBoundedOn_of_mapsTo_ball htail_maps)
        hA_sub hz₀_ball hacc hpoint
      have hq_zero : EqOn q (fun _ ↦ (0 : ℂ)) (ball (0 : ℂ) 1) :=
        (hq_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
          analyticOnNhd_const isPreconnected_ball_zero_one hz₀_ball
          ((accPt_iff_frequently_nhdsNE.mp hacc).mono fun w hw ↦ hqA hw)
      exact hq_conv.congr_right hq_zero

/-! ### 3. Subsequence Extraction, Möbius Bounds, and Normalization Scheme -/

/-- **Subsequence shrinking (`\eqref{dk}`)**: if `limsup_k unitCircleMeasure (E k) > c > 0` and
`‖innerRadialMap (f (n k)) ζ‖ < 1` on `E k`, then along a strictly increasing subsequence `idx`,
there exist measurable subsets `E' k ⊆ E (idx k)` of measure `> c` and radii `δ k ∈ (0, 1)` such
that `‖innerRadialMap (f (n (idx k))) ζ‖ < δ k` for all `ζ ∈ E' k`. -/
theorem exists_shrunk_subseq_bound {f : ℕ → ℂ → ℂ} (hf : ∀ m, isHolomorphicSelfMap (f m))
    {n : ℕ → ℕ} {E : ℕ → Set ℂ} (hE_meas : ∀ k, MeasurableSet (E k))
    (hE_lt : ∀ k, ∀ ζ ∈ E k, ‖innerRadialMap (f (n k)) ζ‖ < 1)
    {c : ℝ}
    (hlim : ENNReal.ofReal c < Filter.limsup (fun k ↦ unitCircleMeasure (E k)) atTop) :
    ∃ (idx : ℕ → ℕ) (E' : ℕ → Set ℂ) (δ : ℕ → ℝ),
      StrictMono idx ∧
      (∀ k, MeasurableSet (E' k)) ∧
      (∀ k, E' k ⊆ E (idx k)) ∧
      (∀ k, ENNReal.ofReal c < unitCircleMeasure (E' k)) ∧
      (∀ k, δ k ∈ Set.Ioo (0 : ℝ) 1) ∧
      (∀ k, ∀ ζ ∈ E' k, ‖innerRadialMap (f (n (idx k))) ζ‖ < δ k) := by
  have _ : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hfreq : ∃ᶠ k in atTop, ENNReal.ofReal c < unitCircleMeasure (E k) :=
    frequently_lt_of_lt_limsup (by isBoundedDefault) hlim
  obtain ⟨idx, hidx_mono, hidx_gt⟩ := extraction_of_frequently_atTop hfreq
  have hstep : ∀ k : ℕ, ∃ (S : Set ℂ) (d : ℝ),
      MeasurableSet S ∧ S ⊆ E (idx k) ∧ ENNReal.ofReal c < unitCircleMeasure S ∧
      d ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ ζ ∈ S, ‖innerRadialMap (f (n (idx k))) ζ‖ < d := by
    intro k
    let rad : ℕ → ℝ := fun j ↦ 1 - 1 / ((j : ℝ) + 2)
    let U : ℕ → Set ℂ := fun j ↦ {ζ ∈ E (idx k) | ‖innerRadialMap (f (n (idx k))) ζ‖ < rad j}
    have hU_meas : ∀ j, MeasurableSet (U j) := fun j ↦ by
      have hm := (measurable_innerRadialMap (hf (n (idx k))).1.continuousOn).norm
      exact (hE_meas (idx k)).inter (hm measurableSet_Iio)
    have hU_mono : Monotone U := fun i j hij ζ hζ ↦ by
      refine ⟨hζ.1, hζ.2.trans_le ?_⟩
      have hle : (1 : ℝ) / ((j : ℝ) + 2) ≤ 1 / ((i : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
      dsimp only [rad]; linarith
    have hU_union : (⋃ j : ℕ, U j) = E (idx k) := by
      ext ζ
      simp only [mem_iUnion, U, mem_ofPred_eq]
      refine ⟨fun ⟨_, hζ, _⟩ ↦ hζ, fun hζ ↦ ?_⟩
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr (hE_lt (idx k) ζ hζ))
      refine ⟨j, hζ, ?_⟩
      have hle : (1 : ℝ) / ((j : ℝ) + 2) ≤ 1 / ((j : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      dsimp only [rad]; linarith
    have htend : Tendsto (fun j ↦ unitCircleMeasure (U j)) atTop
        (𝓝 (unitCircleMeasure (E (idx k)))) := by
      rw [← hU_union]
      exact tendsto_measure_iUnion_atTop hU_mono
    obtain ⟨j, hj⟩ := (htend.eventually (Ioi_mem_nhds (hidx_gt k))).exists
    refine ⟨U j, rad j, hU_meas j, fun _ hζ ↦ hζ.1, hj, ⟨?_, sub_lt_self 1 (by positivity)⟩,
      fun _ hζ ↦ hζ.2⟩
    have hle : (1 : ℝ) / ((j : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    dsimp only [rad]; linarith
  choose E' δ hE'_meas hE'_sub hE'_gt hδ_mem hE'_bd using hstep
  exact ⟨idx, E', δ, hidx_mono, hE'_meas, hE'_sub, hE'_gt, hδ_mem, hE'_bd⟩

/-- **Universal interior distortion bound** (`\eqref{eq: fixed points of ek}` / `\eqref{innerset}`):
for `‖a‖ ≤ 1 / 2` and `‖z‖ ≤ 1 / 2`, the involutive disc Möbius automorphism
`Complex.mobiusInvolution a` satisfies `‖mobiusInvolution a z‖ ≤ 4 / 5`. -/
theorem mobiusInvolution_norm_le_four_fifths {a z : ℂ} (ha : ‖a‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2) :
    ‖mobiusInvolution a z‖ ≤ 4 / 5 := by
  have ha1 : ‖a‖ < 1 := ha.trans_lt (by norm_num)
  have hden_pos : 0 < ‖1 - star a * z‖ :=
    norm_pos_iff.mpr (one_sub_star_mul_ne_zero ha1 (hz.trans (by norm_num)))
  rw [mobiusInvolution_def, norm_div, div_le_iff₀ hden_pos]
  have hid := norm_sq_one_sub_star_mul_sub_norm_sq_sub a z
  have ha2 : ‖a‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg a]
  have hz2 : ‖z‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg z]
  have h1 : (9 / 16 : ℝ) ≤ (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by nlinarith
  have hden_le : ‖1 - star a * z‖ ≤ 5 / 4 := by
    calc ‖1 - star a * z‖ ≤ ‖(1 : ℂ)‖ + ‖star a * z‖ := norm_sub_le _ _
      _ = 1 + ‖a‖ * ‖z‖ := by simp
      _ ≤ 5 / 4 := by nlinarith [norm_nonneg a, norm_nonneg z]
  have hsq : ‖a - z‖ ^ 2 ≤ (4 / 5 * ‖1 - star a * z‖) ^ 2 := by
    nlinarith [norm_nonneg (a - z), hden_pos]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma isInnerFunction_mobiusInvolution {a : ℂ} (ha : ‖a‖ < 1) :
    IsInnerFunction (mobiusInvolution a) :=
  isInnerFunction_of_continuousOn_closedBall (differentiableOn_mobiusInvolution ha)
    (mapsTo_mobiusInvolution_ball (mem_ball_zero_iff.mpr ha))
    (continuousOn_mobiusInvolution_closedBall ha)
    fun _ζ hζ ↦ mem_unitCircleSet_iff.mpr
      (norm_mobiusInvolution_eq_one ha (mem_unitCircleSet_iff.mp hζ))

private lemma innerRadialMap_mobiusInvolution_eq {a ζ : ℂ} (ha : ‖a‖ < 1)
    (hζ : ζ ∈ unitCircleSet) :
    innerRadialMap (mobiusInvolution a) ζ = mobiusInvolution a ζ :=
  innerRadialMap_of_continuousAt hζ
    (hasDerivAt_mobiusInvolution
      (one_sub_star_mul_ne_zero ha (mem_unitCircleSet_iff.mp hζ).le)).continuousAt

/-- **Circle measure distortion lower bound**
(`\eqref{eq: derivative estimate}` & `\eqref{measure}`): for `‖a‖ ≤ 1 / 2` and any measurable
subset `E ⊆ Complex.unitCircleSet`,
`ENNReal.ofReal (3 / 16) * unitCircleMeasure E ≤ unitCircleMeasure (mobiusInvolution a '' E)`. -/
theorem mobiusInvolution_unitCircleMeasure_ge {a : ℂ} (ha : ‖a‖ ≤ 1 / 2)
    {E : Set ℂ} (hE_meas : MeasurableSet E) (hE_sub : E ⊆ unitCircleSet) :
    ENNReal.ofReal (3 / 16) * unitCircleMeasure E ≤
      unitCircleMeasure (mobiusInvolution a '' E) := by
  have ha1 : ‖a‖ < 1 := ha.trans_lt (by norm_num)
  have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha1
  have hinner : IsInnerFunction (mobiusInvolution a) := isInnerFunction_mobiusInvolution ha1
  have himg_eq : mobiusInvolution a '' E =
      unitCircleSet ∩ (innerRadialMap (mobiusInvolution a)) ⁻¹' E := by
    ext w
    simp only [mem_image, mem_inter_iff, mem_preimage]
    refine ⟨?_, ?_⟩
    · rintro ⟨ζ, hζE, rfl⟩
      have hζU : ζ ∈ unitCircleSet := hE_sub hζE
      have hwU : mobiusInvolution a ζ ∈ unitCircleSet :=
        mem_unitCircleSet_iff.mpr
          (norm_mobiusInvolution_eq_one ha1 (mem_unitCircleSet_iff.mp hζU))
      rw [innerRadialMap_mobiusInvolution_eq ha1 hwU,
        mobiusInvolution_involutive ha1 (mem_unitCircleSet_iff.mp hζU).le]
      exact ⟨hwU, hζE⟩
    · rintro ⟨hwU, hpre⟩
      rw [innerRadialMap_mobiusInvolution_eq ha1 hwU] at hpre
      exact ⟨mobiusInvolution a w, hpre,
        mobiusInvolution_involutive ha1 (mem_unitCircleSet_iff.mp hwU).le⟩
  rw [himg_eq]
  have hae_eq : unitCircleMeasure (unitCircleSet ∩ (innerRadialMap (mobiusInvolution a)) ⁻¹' E) =
      unitCircleMeasure ((innerRadialMap (mobiusInvolution a)) ⁻¹' E) := by
    have hdiff0 :
        unitCircleMeasure ((innerRadialMap (mobiusInvolution a)) ⁻¹' E \ unitCircleSet) = 0 :=
      measure_mono_null (fun _ hx ↦ hx.2) (ae_iff.mp ae_mem_unitCircleSet)
    have hadd := measure_inter_add_sdiff
      (s := (innerRadialMap (mobiusInvolution a)) ⁻¹' E) (t := unitCircleSet)
      (μ := unitCircleMeasure) measurableSet_unitCircleSet
    rw [hdiff0, add_zero, inter_comm] at hadd
    exact hadd
  rw [hae_eq, ← Measure.map_apply hinner.measurable_innerRadialMap hE_meas,
    hinner.map_innerRadialMap_unitCircleMeasure, mobiusInvolution_zero_right]
  have hle_ratio : (3 / 16 : ℝ) ≤ (1 - ‖a‖) / (1 + ‖a‖) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [norm_nonneg a]
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle_ratio) _).trans
    (mul_unitCircleMeasure_le_diskHarmonicMeasure ha_ball hE_meas)

/-- Complete sparse-subsequence and involutive Möbius normalization data for a left iterated
function system `(f_n)` converging locally uniformly to `0` on `ball (0 : ℂ) 1`. -/
structure NormalizedIFS (f : ℕ → ℂ → ℂ) (c : ℝ) where
  /-- Strictly increasing sparse index subsequence $(m_k)_{k \ge 0}$. -/
  m : ℕ → ℕ
  m_strictMono : StrictMono m
  /-- Shrunk boundary sets $E'_k \subseteq \mathbb{T}$ with $\ell(E'_k) > c$. -/
  E' : ℕ → Set ℂ
  E'_meas : ∀ k, MeasurableSet (E' k)
  E'_sub_circle : ∀ k, E' k ⊆ unitCircleSet
  E'_measure_gt : ∀ k, ENNReal.ofReal c < unitCircleMeasure (E' k)
  /-- Block compositions $\varphi_k = f_{m_{k+1}-1} \circ \dots \circ f_{m_k}$. -/
  φ : ℕ → ℂ → ℂ
  φ_def : ∀ k, φ k = leftIFS (fun j ↦ f (j + m k)) (m (k + 1) - m k - 1)
  φ_diff : ∀ k, DifferentiableOn ℂ (φ k) (ball (0 : ℂ) 1)
  φ_maps : ∀ k, MapsTo (φ k) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
  φ_half_ball : ∀ k, MapsTo (φ k) (closedBall (0 : ℂ) (1 / 2)) (ball (0 : ℂ) (1 / 2))
  φ_tendsto_zero : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k ↦ φ k z) atTop (𝓝 (0 : ℂ))
  φ_radial_lt_half : ∀ k, ∀ ζ ∈ E' k, ‖innerRadialMap (φ k) ζ‖ < 1 / 2
  /-- Recursive involutive Möbius automorphisms $e_k(z) = (a_k - z)/(1 - \overline{a_k}z)$. -/
  e : ℕ → ℂ → ℂ
  e_zero : e 0 = mobiusInvolution (φ 0 0)
  e_succ : ∀ k, e (k + 1) = mobiusInvolution (φ (k + 1) (e k 0))
  e_zero_mem_half : ∀ k, e k 0 ∈ ball (0 : ℂ) (1 / 2)
  e_zero_tendsto : Tendsto (fun k ↦ e k 0) atTop (𝓝 (0 : ℂ))
  /-- Origin-fixing normalized block maps $\widetilde{\varphi}_k$. -/
  φTilde : ℕ → ℂ → ℂ
  φTilde_zero : φTilde 0 = e 0 ∘ φ 0
  φTilde_succ : ∀ k, φTilde (k + 1) = e (k + 1) ∘ φ (k + 1) ∘ e k
  φTilde_diff : ∀ k, DifferentiableOn ℂ (φTilde k) (ball (0 : ℂ) 1)
  φTilde_maps : ∀ k, MapsTo (φTilde k) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
  φTilde_apply_zero : ∀ k, φTilde k 0 = 0
  /-- Möbius-pulled-back boundary sets $F_0 = E'_0$ and $F_{k+1} = e_k(E'_{k+1})$. -/
  F : ℕ → Set ℂ
  F_zero : F 0 = E' 0
  F_succ : ∀ k, F (k + 1) = mobiusInvolution (e k 0) '' E' (k + 1)
  F_meas : ∀ k, MeasurableSet (F k)
  F_sub_circle : ∀ k, F k ⊆ unitCircleSet
  F_measure_ge : ∀ k, ENNReal.ofReal (3 * c / 16) ≤ unitCircleMeasure (F k)
  φTilde_radial_le : ∀ k, ∀ ζ ∈ F k, ‖innerRadialMap (φTilde k) ζ‖ ≤ 4 / 5
  telescoping_block : ∀ k, EqOn (e k ∘ leftIFS f (m (k + 1) - 1))
    (leftIFS φTilde k ∘ (if _h : m 0 = 0 then id else leftIFS f (m 0 - 1))) (ball (0 : ℂ) 1)

private lemma innerRadialMap_mobiusInvolution_comp_eq {g : ℂ → ℂ}
    (hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ζ ∈ unitCircleSet)
    (htend : Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 (innerRadialMap g ζ))) :
    innerRadialMap (mobiusInvolution a ∘ g) ζ = mobiusInvolution a (innerRadialMap g ζ) := by
  have hnorm_le : ‖innerRadialMap g ζ‖ ≤ 1 :=
    norm_innerRadialMap_le zero_le_one (fun z hz ↦ (mem_ball_zero_iff.mp (hg_maps hz)).le) ζ
  have hcont : ContinuousWithinAt (mobiusInvolution a) (closedBall (0 : ℂ) 1)
      (innerRadialMap g ζ) :=
    (continuousOn_mobiusInvolution_closedBall ha) _ (mem_closedBall_zero_iff.mpr hnorm_le)
  have hwithin : Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ))
      (𝓝[closedBall (0 : ℂ) 1] (innerRadialMap g ζ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [mem_closedBall_zero_iff]
    refine (mem_ball_zero_iff.mp (hg_maps ?_)).le
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
      mem_unitCircleSet_iff.mp hζ, mul_one]
    exact hr.2
  exact innerRadialMap_eq_of_tendsto hζ (hcont.tendsto.comp hwithin)

private structure SparseStepState where
  idx_k : ℕ
  m_k : ℕ
  E_k : Set ℂ
  δ_k : ℝ

private def ValidSparseStep (f : ℕ → ℂ → ℂ) (n idx : ℕ → ℕ) (c : ℝ)
    (k : ℕ) (s : SparseStepState) : Prop :=
  s.m_k = n (idx s.idx_k) ∧
  k ≤ s.idx_k ∧
  MeasurableSet s.E_k ∧
  s.E_k ⊆ unitCircleSet ∧
  ENNReal.ofReal c < unitCircleMeasure s.E_k ∧
  s.δ_k ∈ Set.Ioo (0 : ℝ) 1 ∧
  ∀ ζ ∈ s.E_k, ‖innerRadialMap (f s.m_k) ζ‖ < s.δ_k

/-- **Existence of the normalized left iterated function system** (`\eqref{assumption 1}`–
`\eqref{measure}`, `\eqref{Fm}`): under the hypotheses of Theorem `\ref{mainprop}` at `z₀ = 0`
with all `f_n` non-constant, produces `NormalizedIFS f c` for a positive threshold `c > 0`. -/
theorem exists_normalizedIFS {f : ℕ → ℂ → ℂ}
    (hf : ∀ m, isHolomorphicSelfMap (f m))
    (hnc : ∀ m, ¬ ∀ z ∈ ball (0 : ℂ) 1, f m z = f m 0)
    (hconv : TendstoLocallyUniformlyOn (leftIFS f) (fun _ ↦ (0 : ℂ)) atTop (ball (0 : ℂ) 1))
    {n : ℕ → ℕ} (hn_mono : StrictMono n)
    {E : ℕ → Set ℂ} (hE_meas : ∀ k, MeasurableSet (E k))
    (hE_sub_circ : ∀ k, E k ⊆ unitCircleSet)
    (hE_lt : ∀ k, ∀ ζ ∈ E k, ‖innerRadialMap (f (n k)) ζ‖ < 1)
    (hE_pos : (0 : ℝ≥0∞) < Filter.limsup (fun k ↦ unitCircleMeasure (E k)) atTop) :
    ∃ c : ℝ, 0 < c ∧ Nonempty (NormalizedIFS f c) := by
  have _ : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  have hlim_ne_top : Filter.limsup (fun k ↦ unitCircleMeasure (E k)) atTop ≠ ⊤ := by
    have hle : Filter.limsup (fun k ↦ unitCircleMeasure (E k)) atTop ≤ 1 :=
      Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦ prob_le_one)
    exact (hle.trans_lt ENNReal.one_lt_top).ne
  let L : ℝ := (Filter.limsup (fun k ↦ unitCircleMeasure (E k)) atTop).toReal
  have hL_pos : 0 < L := ENNReal.toReal_pos hE_pos.ne' hlim_ne_top
  let c : ℝ := L / 2
  have hc0 : 0 < c := half_pos hL_pos
  have hc_lt : ENNReal.ofReal c < Filter.limsup (fun k ↦ unitCircleMeasure (E k)) atTop := by
    rw [← ENNReal.ofReal_toReal hlim_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (half_lt_self hL_pos)
  obtain ⟨idx, E₀, δ, hidx_mono, hE₀_meas, hE₀_sub, hE₀_gt, hδ_mem, hE₀_bd⟩ :=
    exists_shrunk_subseq_bound hf hE_meas hE_lt hc_lt
  have hstep_succ : ∀ (k : ℕ) (s : SparseStepState), ValidSparseStep f n idx c k s →
      ∃ (s' : SparseStepState) (S_good : Set ℂ),
        ValidSparseStep f n idx c (k + 1) s' ∧
        s.m_k < s'.m_k ∧
        MeasurableSet S_good ∧ S_good ⊆ s.E_k ∧ ENNReal.ofReal c < unitCircleMeasure S_good ∧
        MapsTo (leftIFS (fun j ↦ f (j + s.m_k)) (s'.m_k - s.m_k - 1))
          (closedBall (0 : ℂ) (1 / 2)) (ball (0 : ℂ) (1 / 2)) ∧
        (∀ z ∈ closedBall (0 : ℂ) (1 - 1 / ((k : ℝ) + 2)),
          ‖leftIFS (fun j ↦ f (j + s.m_k)) (s'.m_k - s.m_k - 1) z‖ < 1 / ((k : ℝ) + 2)) ∧
        (∀ ζ ∈ S_good,
          ‖innerRadialMap (leftIFS (fun j ↦ f (j + s.m_k)) (s'.m_k - s.m_k - 1)) ζ‖ < 1 / 2) := by
    intro k s hs
    rcases hs with ⟨hsm, hk_le, hSE_meas, hSE_circ, hSE_gt, hsδ_mem, hsδ_bd⟩
    let Bad : Set ℂ := {ζ | ¬ Tendsto (fun r : ℝ ↦ f s.m_k ((r : ℂ) * ζ))
      (𝓝[<] (1 : ℝ)) (𝓝 (innerRadialMap (f s.m_k) ζ))}
    have hbh_prev : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (f s.m_k) :=
      ⟨(hf s.m_k).1, 1, zero_le_one, fun _ hz ↦ (mem_ball_zero_iff.mp ((hf s.m_k).2 hz)).le⟩
    have hBad_null : unitCircleMeasure Bad = 0 :=
      ae_iff.mp (ae_exists_radial_limit_of_isBoundedHolomorphicOn hbh_prev)
    let S_good : Set ℂ := s.E_k \ toMeasurable unitCircleMeasure Bad
    have hS_good_meas : MeasurableSet S_good :=
      hSE_meas.diff (measurableSet_toMeasurable unitCircleMeasure Bad)
    have hS_good_sub : S_good ⊆ s.E_k := sdiff_subset
    have hS_good_eq : unitCircleMeasure S_good = unitCircleMeasure s.E_k := by
      have hdiff0 : unitCircleMeasure (s.E_k \ S_good) = 0 := by
        refine measure_mono_null (fun ζ hζ ↦ ?_)
          ((measure_toMeasurable Bad).trans hBad_null)
        simp only [S_good, Set.mem_sdiff, not_and, not_not] at hζ
        exact hζ.2 hζ.1
      have hadd := measure_inter_add_sdiff (s := s.E_k) (t := S_good)
        (μ := unitCircleMeasure) hS_good_meas
      rw [inter_eq_right.mpr hS_good_sub, hdiff0, add_zero] at hadd
      exact hadd
    let rk : ℝ := 1 - 1 / ((k : ℝ) + 2)
    have hrk_lt : rk < 1 := sub_lt_self 1 (by positivity)
    let K : Set ℂ := closedBall (0 : ℂ) s.δ_k ∪
      (f s.m_k '' closedBall (0 : ℂ) (1 / 2)) ∪
      (f s.m_k '' closedBall (0 : ℂ) rk)
    have hK_cpt : IsCompact K :=
      ((isCompact_closedBall (0 : ℂ) s.δ_k).union
        ((isCompact_closedBall (0 : ℂ) (1 / 2)).image_of_continuousOn
          ((hf s.m_k).1.continuousOn.mono (closedBall_subset_ball (by norm_num))))).union
        ((isCompact_closedBall (0 : ℂ) rk).image_of_continuousOn
          ((hf s.m_k).1.continuousOn.mono (closedBall_subset_ball hrk_lt)))
    have hK_sub : K ⊆ ball (0 : ℂ) 1 := by
      rintro w ((hw | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
      · exact closedBall_subset_ball hsδ_mem.2 hw
      · exact (hf s.m_k).2 (closedBall_subset_ball (by norm_num) hz)
      · exact (hf s.m_k).2 (closedBall_subset_ball hrk_lt hz)
    let tail : ℕ → ℂ → ℂ := leftIFS (fun j ↦ f (j + (s.m_k + 1)))
    have htail_conv := tendstoLocallyUniformlyOn_tailLeftIFS_zero hf hnc hconv (s.m_k + 1)
    have htail_unif : TendstoUniformlyOn tail (fun _ ↦ (0 : ℂ)) atTop K :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp htail_conv K hK_sub hK_cpt
    let ε₀ : ℝ := min (1 / 2) (1 / ((k : ℝ) + 2))
    have hε₀ : 0 < ε₀ := lt_min (by norm_num) (by positivity)
    obtain ⟨R, hR⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp htail_unif ε₀ hε₀)
    have hcomp_mono : StrictMono (n ∘ idx) := hn_mono.comp hidx_mono
    obtain ⟨j', hj'⟩ := (hcomp_mono.tendsto_atTop.eventually
      (Filter.eventually_gt_atTop (s.m_k + R + 2))).exists
    let idx' : ℕ := max (s.idx_k + 1) j'
    have hidx'_gt : s.idx_k < idx' := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hm'_gt : s.m_k + R + 2 < n (idx idx') :=
      hj'.trans_le (hcomp_mono.monotone (le_max_right _ _))
    let s' : SparseStepState :=
      { idx_k := idx', m_k := n (idx idx'), E_k := E₀ idx', δ_k := δ idx' }
    have hs'_valid : ValidSparseStep f n idx c (k + 1) s' :=
      ⟨rfl, by dsimp only [s']; omega, hE₀_meas idx', (hE₀_sub idx').trans (hE_sub_circ (idx idx')),
       hE₀_gt idx', hδ_mem idx', hE₀_bd idx'⟩
    have hm_lt : s.m_k < s'.m_k := by dsimp only [s']; omega
    let step_idx : ℕ := s'.m_k - s.m_k - 1
    have hstep_ge : R + 1 ≤ step_idx := by dsimp only [step_idx, s']; omega
    have hφ_eq : ∀ z : ℂ,
        leftIFS (fun j ↦ f (j + s.m_k)) step_idx z = tail (step_idx - 1) (f s.m_k z) := fun z ↦ by
      have hsp := leftIFS_split (fun j ↦ f (j + s.m_k)) (k := 0) (m := step_idx)
        (by omega) z
      have hshift : (fun j ↦ f (j + 1 + s.m_k)) = fun j ↦ f (j + (s.m_k + 1)) := by
        ext j; congr 1; omega
      simpa only [leftIFS_zero, zero_add, hshift] using hsp
    have htail_bd : ∀ w ∈ K, ‖tail (step_idx - 1) w‖ < ε₀ := fun w hw ↦ by
      simpa [dist_zero_left] using hR (step_idx - 1) (by omega) w hw
    refine ⟨s', S_good, hs'_valid, hm_lt, hS_good_meas, hS_good_sub,
      hS_good_eq ▸ hSE_gt, ?_, ?_, ?_⟩
    · intro z hz
      rw [mem_ball_zero_iff, hφ_eq z]
      exact (htail_bd (f s.m_k z) (Or.inl (Or.inr ⟨z, hz, rfl⟩))).trans_le (min_le_left _ _)
    · intro z hz
      rw [hφ_eq z]
      exact (htail_bd (f s.m_k z) (Or.inr ⟨z, hz, rfl⟩)).trans_le (min_le_right _ _)
    · intro ζ hζ
      have hζ_lim : Tendsto (fun r : ℝ ↦ f s.m_k ((r : ℂ) * ζ))
          (𝓝[<] (1 : ℝ)) (𝓝 (innerRadialMap (f s.m_k) ζ)) := by
        by_contra hnot
        exact hζ.2 (subset_toMeasurable unitCircleMeasure Bad hnot)
      have hw_mem : innerRadialMap (f s.m_k) ζ ∈ closedBall (0 : ℂ) s.δ_k :=
        mem_closedBall_zero_iff.mpr (hsδ_bd ζ hζ.1).le
      have hw_ball : innerRadialMap (f s.m_k) ζ ∈ ball (0 : ℂ) 1 :=
        closedBall_subset_ball hsδ_mem.2 hw_mem
      have htail_diff : DifferentiableOn ℂ (tail (step_idx - 1)) (ball (0 : ℂ) 1) :=
        leftIFS_differentiableOn (fun j ↦ (hf (j + (s.m_k + 1))).1)
          (fun j ↦ (hf (j + (s.m_k + 1))).2) (step_idx - 1)
      have hcont_tail : ContinuousAt (tail (step_idx - 1)) (innerRadialMap (f s.m_k) ζ) :=
        (htail_diff.differentiableAt (isOpen_ball.mem_nhds hw_ball)).continuousAt
      have hcomp_lim : Tendsto (fun r : ℝ ↦ leftIFS (fun j ↦ f (j + s.m_k)) step_idx ((r : ℂ) * ζ))
          (𝓝[<] (1 : ℝ)) (𝓝 (tail (step_idx - 1) (innerRadialMap (f s.m_k) ζ))) := by
        simp_rw [hφ_eq]
        exact hcont_tail.tendsto.comp hζ_lim
      rw [innerRadialMap_eq_of_tendsto (hSE_circ hζ.1) hcomp_lim]
      exact (htail_bd _ (Or.inl (Or.inl hw_mem))).trans_le (min_le_left _ _)
  let s₀ : SparseStepState := { idx_k := 0, m_k := n (idx 0), E_k := E₀ 0, δ_k := δ 0 }
  have hs₀_valid : ValidSparseStep f n idx c 0 s₀ :=
    ⟨rfl, le_rfl, hE₀_meas 0, (hE₀_sub 0).trans (hE_sub_circ (idx 0)),
     hE₀_gt 0, hδ_mem 0, hE₀_bd 0⟩
  let seqRec : ∀ k : ℕ, { p : SparseStepState × Set ℂ // ValidSparseStep f n idx c k p.1 } :=
    Nat.rec ⟨⟨s₀, E₀ 0⟩, hs₀_valid⟩ fun k cur ↦
      let hex := hstep_succ k cur.1.1 cur.2
      ⟨⟨hex.choose, hex.choose_spec.choose⟩, hex.choose_spec.choose_spec.1⟩
  let m : ℕ → ℕ := fun k ↦ (seqRec k).1.1.m_k
  let E_raw : ℕ → Set ℂ := fun k ↦ (seqRec (k + 1)).1.2
  have hm_lt : ∀ k, m k < m (k + 1) := fun k ↦
    (hstep_succ k (seqRec k).1.1 (seqRec k).2).choose_spec.choose_spec.2.1
  have hm_strictMono : StrictMono m := strictMono_nat_of_lt_succ hm_lt
  have hEraw_meas : ∀ k, MeasurableSet (E_raw k) := fun k ↦
    (hstep_succ k (seqRec k).1.1 (seqRec k).2).choose_spec.choose_spec.2.2.1
  have hEraw_sub_step : ∀ k, E_raw k ⊆ (seqRec k).1.1.E_k := fun k ↦
    (hstep_succ k (seqRec k).1.1 (seqRec k).2).choose_spec.choose_spec.2.2.2.1
  have hEraw_sub_circ : ∀ k, E_raw k ⊆ unitCircleSet := fun k ↦
    (hEraw_sub_step k).trans (seqRec k).2.2.2.2.1
  have hEraw_measure_gt : ∀ k, ENNReal.ofReal c < unitCircleMeasure (E_raw k) := fun k ↦
    (hstep_succ k (seqRec k).1.1 (seqRec k).2).choose_spec.choose_spec.2.2.2.2.1
  let φ : ℕ → ℂ → ℂ := fun k ↦ leftIFS (fun j ↦ f (j + m k)) (m (k + 1) - m k - 1)
  have hφ_diff : ∀ k, DifferentiableOn ℂ (φ k) (ball (0 : ℂ) 1) := fun k ↦
    leftIFS_differentiableOn (fun j ↦ (hf (j + m k)).1) (fun j ↦ (hf (j + m k)).2) _
  have hφ_maps : ∀ k, MapsTo (φ k) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun k ↦
    leftIFS_mapsTo (fun j ↦ (hf (j + m k)).2) _
  have hφ_half_ball : ∀ k, MapsTo (φ k) (closedBall (0 : ℂ) (1 / 2)) (ball (0 : ℂ) (1 / 2)) :=
    fun k ↦
      (hstep_succ k (seqRec k).1.1 (seqRec k).2).choose_spec.choose_spec.2.2.2.2.2.1
  have hφ_rk_bd : ∀ k : ℕ, ∀ z ∈ closedBall (0 : ℂ) (1 - 1 / ((k : ℝ) + 2)),
      ‖φ k z‖ < 1 / ((k : ℝ) + 2) := fun k ↦
    (hstep_succ k (seqRec k).1.1 (seqRec k).2).choose_spec.choose_spec.2.2.2.2.2.2.1
  have hφraw_radial_lt_half : ∀ k, ∀ ζ ∈ E_raw k, ‖innerRadialMap (φ k) ζ‖ < 1 / 2 := fun k ↦
    (hstep_succ k (seqRec k).1.1 (seqRec k).2).choose_spec.choose_spec.2.2.2.2.2.2.2
  have hφ_tendsto_zero : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k ↦ φ k z) atTop (𝓝 (0 : ℂ)) := by
    intro z hz
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt (sub_pos.mpr (mem_ball_zero_iff.mp hz))
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt hε
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hk1 : N₁ ≤ k := (le_max_left _ _).trans hk
    have hk2 : N₂ ≤ k := (le_max_right _ _).trans hk
    have hz_mem : z ∈ closedBall (0 : ℂ) (1 - 1 / ((k : ℝ) + 2)) := by
      rw [mem_closedBall_zero_iff]
      have hle1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((N₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N₁ + 1 ≤ k + 2))
      linarith
    have hlt2 : (1 : ℝ) / ((k : ℝ) + 2) < ε := by
      have hle2 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / ((N₂ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : N₂ + 1 ≤ k + 2))
      exact hle2.trans_lt hN₂
    rw [dist_zero_right]
    exact (hφ_rk_bd k z hz_mem).trans hlt2
  let e : ℕ → ℂ → ℂ :=
    Nat.rec (mobiusInvolution (φ 0 0)) (fun k prev ↦ mobiusInvolution (φ (k + 1) (prev 0)))
  have he_zero_mem_half : ∀ k, e k 0 ∈ ball (0 : ℂ) (1 / 2) := by
    intro k
    induction k with
    | zero =>
        change mobiusInvolution (φ 0 0) 0 ∈ ball (0 : ℂ) (1 / 2)
        rw [mobiusInvolution_zero_right]
        exact hφ_half_ball 0 (mem_closedBall_self (by norm_num))
    | succ k ih =>
        change mobiusInvolution (φ (k + 1) (e k 0)) 0 ∈ ball (0 : ℂ) (1 / 2)
        rw [mobiusInvolution_zero_right]
        exact hφ_half_ball (k + 1) (ball_subset_closedBall ih)
  have he_eq_mobius : ∀ k, e k = mobiusInvolution (e k 0) := by
    intro k
    cases k with
    | zero =>
        change mobiusInvolution (φ 0 0) = mobiusInvolution (mobiusInvolution (φ 0 0) 0)
        rw [mobiusInvolution_zero_right]
    | succ k =>
        change mobiusInvolution (φ (k + 1) (e k 0)) =
          mobiusInvolution (mobiusInvolution (φ (k + 1) (e k 0)) 0)
        rw [mobiusInvolution_zero_right]
  have he_zero_ifs : ∀ k, e k 0 = leftIFS φ k 0 := by
    intro k
    induction k with
    | zero =>
        change mobiusInvolution (φ 0 0) 0 = φ 0 0
        rw [mobiusInvolution_zero_right]
    | succ k ih =>
        change mobiusInvolution (φ (k + 1) (e k 0)) 0 = φ (k + 1) (leftIFS φ k 0)
        rw [mobiusInvolution_zero_right, ih]
  have hφ_locUnif : TendstoLocallyUniformlyOn φ (fun _ ↦ (0 : ℂ)) atTop (ball (0 : ℂ) 1) :=
    TauCeti.tendstoLocallyUniformlyOn_of_isLocallyBoundedOn_of_forall_tendsto isOpen_ball
      hφ_diff (isLocallyBoundedOn_of_mapsTo_ball hφ_maps) hφ_tendsto_zero
  have hΦ_conv : TendstoLocallyUniformlyOn (leftIFS φ) (fun _ ↦ (0 : ℂ)) atTop (ball (0 : ℂ) 1) :=
    tendstoLocallyUniformlyOn_leftIFS_of_fixedPt_of_not_isEllipticAut
      (differentiableOn_const (0 : ℂ)) (fun _ _ ↦ mem_ball_self zero_lt_one)
      (mem_ball_self zero_lt_one) rfl not_isEllipticAut_zero hφ_diff hφ_maps hφ_locUnif
  have he_zero_tendsto : Tendsto (fun k ↦ e k 0) atTop (𝓝 (0 : ℂ)) :=
    (hΦ_conv.tendsto_at (mem_ball_self zero_lt_one)).congr fun k ↦ (he_zero_ifs k).symm
  let φTilde : ℕ → ℂ → ℂ := fun k ↦
    match k with
    | 0 => e 0 ∘ φ 0
    | k + 1 => e (k + 1) ∘ φ (k + 1) ∘ e k
  have he_diff : ∀ k, DifferentiableOn ℂ (e k) (ball (0 : ℂ) 1) := fun k ↦ by
    rw [he_eq_mobius k]
    exact differentiableOn_mobiusInvolution
      ((mem_ball_zero_iff.mp (he_zero_mem_half k)).trans (by norm_num))
  have he_maps : ∀ k, MapsTo (e k) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun k ↦ by
    rw [he_eq_mobius k]
    exact mapsTo_mobiusInvolution_ball
      (ball_subset_ball (by norm_num) (he_zero_mem_half k))
  have hφTilde_diff : ∀ k, DifferentiableOn ℂ (φTilde k) (ball (0 : ℂ) 1) := fun k ↦ by
    cases k with
    | zero => exact (he_diff 0).comp (hφ_diff 0) (hφ_maps 0)
    | succ k =>
        exact (he_diff (k + 1)).comp ((hφ_diff (k + 1)).comp (he_diff k) (he_maps k))
          ((hφ_maps (k + 1)).comp (he_maps k))
  have hφTilde_maps : ∀ k, MapsTo (φTilde k) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun k ↦ by
    cases k with
    | zero => exact (he_maps 0).comp (hφ_maps 0)
    | succ k => exact (he_maps (k + 1)).comp ((hφ_maps (k + 1)).comp (he_maps k))
  have hφTilde_apply_zero : ∀ k, φTilde k 0 = 0 := fun k ↦ by
    cases k with
    | zero =>
        change mobiusInvolution (φ 0 0) (φ 0 0) = 0
        exact mobiusInvolution_self _
    | succ k =>
        change mobiusInvolution (φ (k + 1) (e k 0)) (φ (k + 1) (e k 0)) = 0
        exact mobiusInvolution_self _
  let Bad0 : Set ℂ := {ζ | ¬ Tendsto (fun r : ℝ ↦ φ 0 ((r : ℂ) * ζ))
    (𝓝[<] (1 : ℝ)) (𝓝 (innerRadialMap (φ 0) ζ))}
  have hBad0_null : unitCircleMeasure Bad0 = 0 := by
    have hbh0 : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (φ 0) :=
      ⟨hφ_diff 0, 1, zero_le_one, fun _ hz ↦ (mem_ball_zero_iff.mp (hφ_maps 0 hz)).le⟩
    exact ae_iff.mp (ae_exists_radial_limit_of_isBoundedHolomorphicOn hbh0)
  let BadSucc : ℕ → Set ℂ := fun k ↦
    let a := e k 0
    let g := φ (k + 1) ∘ mobiusInvolution a
    {ζ | innerRadialMap g ζ ≠ innerRadialMap (φ (k + 1)) (mobiusInvolution a ζ) ∨
      ¬ Tendsto (fun r : ℝ ↦ g ((r : ℂ) * ζ)) (𝓝[<] (1 : ℝ)) (𝓝 (innerRadialMap g ζ))}
  have hBadSucc_null : ∀ k, unitCircleMeasure (BadSucc k) = 0 := fun k ↦ by
    have ha1 : ‖e k 0‖ < 1 := (mem_ball_zero_iff.mp (he_zero_mem_half k)).trans (by norm_num)
    have hbh_k1 : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) (φ (k + 1)) :=
      ⟨hφ_diff (k + 1), 1, zero_le_one, fun _ hz ↦ (mem_ball_zero_iff.mp (hφ_maps (k + 1) hz)).le⟩
    have hbh_g : IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
        (φ (k + 1) ∘ mobiusInvolution (e k 0)) :=
      ⟨(hφ_diff (k + 1)).comp (differentiableOn_mobiusInvolution ha1)
        (mapsTo_mobiusInvolution_ball (mem_ball_zero_iff.mpr ha1)),
       1, zero_le_one, fun _ hz ↦ (mem_ball_zero_iff.mp
        ((hφ_maps (k + 1)) (mapsTo_mobiusInvolution_ball (mem_ball_zero_iff.mpr ha1) hz))).le⟩
    have hae1 := (isInnerFunction_mobiusInvolution ha1).ae_innerRadialMap_comp hbh_k1
    have hae2 := ae_exists_radial_limit_of_isBoundedHolomorphicOn hbh_g
    have hsub : BadSucc k ⊆ unitCircleSetᶜ ∪
        {ζ | innerRadialMap (φ (k + 1) ∘ mobiusInvolution (e k 0)) ζ ≠
          innerRadialMap (φ (k + 1)) (innerRadialMap (mobiusInvolution (e k 0)) ζ)} ∪
        {ζ | ¬ Tendsto (fun r : ℝ ↦ (φ (k + 1) ∘ mobiusInvolution (e k 0)) ((r : ℂ) * ζ))
          (𝓝[<] (1 : ℝ)) (𝓝 (innerRadialMap (φ (k + 1) ∘ mobiusInvolution (e k 0)) ζ))} := by
      intro ζ hbad
      by_cases hζ : ζ ∈ unitCircleSet
      · rcases hbad with h1 | h2
        · exact Or.inl (Or.inr fun heq ↦ h1 (heq.trans (by
            rw [innerRadialMap_mobiusInvolution_eq ha1 hζ])))
        · exact Or.inr h2
      · exact Or.inl (Or.inl hζ)
    exact measure_mono_null hsub (measure_union_null
      (measure_union_null (ae_iff.mp ae_mem_unitCircleSet) (ae_iff.mp hae1))
      (ae_iff.mp hae2))
  let NullSet : ℕ → Set ℂ := fun k ↦
    match k with
    | 0 => toMeasurable unitCircleMeasure Bad0
    | k + 1 => (innerRadialMap (mobiusInvolution (e k 0))) ⁻¹'
        toMeasurable unitCircleMeasure (BadSucc k)
  have hNull_meas : ∀ k, MeasurableSet (NullSet k) := fun k ↦ by
    cases k with
    | zero => exact measurableSet_toMeasurable unitCircleMeasure Bad0
    | succ k =>
        have ha1 : ‖e k 0‖ < 1 := (mem_ball_zero_iff.mp (he_zero_mem_half k)).trans (by norm_num)
        exact (isInnerFunction_mobiusInvolution ha1).measurable_innerRadialMap
          (measurableSet_toMeasurable unitCircleMeasure (BadSucc k))
  have hNull_zero : ∀ k, unitCircleMeasure (NullSet k) = 0 := fun k ↦ by
    cases k with
    | zero => exact (measure_toMeasurable Bad0).trans hBad0_null
    | succ k =>
        have ha1 : ‖e k 0‖ < 1 := (mem_ball_zero_iff.mp (he_zero_mem_half k)).trans (by norm_num)
        have ha_ball : e k 0 ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha1
        have hT_meas : MeasurableSet (toMeasurable unitCircleMeasure (BadSucc k)) :=
          measurableSet_toMeasurable unitCircleMeasure (BadSucc k)
        have hT_zero : unitCircleMeasure (toMeasurable unitCircleMeasure (BadSucc k)) = 0 :=
          (measure_toMeasurable (BadSucc k)).trans (hBadSucc_null k)
        dsimp only [NullSet]
        rw [← Measure.map_apply (isInnerFunction_mobiusInvolution ha1).measurable_innerRadialMap
          hT_meas, (isInnerFunction_mobiusInvolution ha1).map_innerRadialMap_unitCircleMeasure,
          mobiusInvolution_zero_right]
        exact (diskHarmonicMeasure_eq_zero_iff ha_ball hT_meas).mpr hT_zero
  let E' : ℕ → Set ℂ := fun k ↦ E_raw k \ NullSet k
  have hE'_meas : ∀ k, MeasurableSet (E' k) := fun k ↦ (hEraw_meas k).diff (hNull_meas k)
  have hE'_sub_circ : ∀ k, E' k ⊆ unitCircleSet := fun k ↦ sdiff_subset.trans (hEraw_sub_circ k)
  have hE'_measure_gt : ∀ k, ENNReal.ofReal c < unitCircleMeasure (E' k) := fun k ↦ by
    have hdiff0 : unitCircleMeasure (E_raw k \ E' k) = 0 := by
      refine measure_mono_null (fun ζ hζ ↦ ?_) (hNull_zero k)
      simp only [E', Set.mem_sdiff, not_and, not_not] at hζ
      exact hζ.2 hζ.1
    have hadd := measure_inter_add_sdiff (s := E_raw k) (t := E' k)
      (μ := unitCircleMeasure) (hE'_meas k)
    rw [inter_eq_self_of_subset_right sdiff_subset, hdiff0, add_zero] at hadd
    exact hadd.symm ▸ hEraw_measure_gt k
  let F : ℕ → Set ℂ := fun k ↦
    match k with
    | 0 => E' 0
    | k + 1 => mobiusInvolution (e k 0) '' E' (k + 1)
  have hF_meas : ∀ k, MeasurableSet (F k) := fun k ↦ by
    cases k with
    | zero => exact hE'_meas 0
    | succ k =>
        have ha1 : ‖e k 0‖ < 1 := (mem_ball_zero_iff.mp (he_zero_mem_half k)).trans (by norm_num)
        have himg_eq : mobiusInvolution (e k 0) '' E' (k + 1) =
            unitCircleSet ∩ (innerRadialMap (mobiusInvolution (e k 0))) ⁻¹' E' (k + 1) := by
          ext w
          simp only [mem_image, mem_inter_iff, mem_preimage]
          refine ⟨?_, ?_⟩
          · rintro ⟨ζ, hζE, rfl⟩
            have hζU := hE'_sub_circ (k + 1) hζE
            have hwU : mobiusInvolution (e k 0) ζ ∈ unitCircleSet :=
              mem_unitCircleSet_iff.mpr
                (norm_mobiusInvolution_eq_one ha1 (mem_unitCircleSet_iff.mp hζU))
            rw [innerRadialMap_mobiusInvolution_eq ha1 hwU,
              mobiusInvolution_involutive ha1 (mem_unitCircleSet_iff.mp hζU).le]
            exact ⟨hwU, hζE⟩
          · rintro ⟨hwU, hpre⟩
            rw [innerRadialMap_mobiusInvolution_eq ha1 hwU] at hpre
            exact ⟨mobiusInvolution (e k 0) w, hpre,
              mobiusInvolution_involutive ha1 (mem_unitCircleSet_iff.mp hwU).le⟩
        change mobiusInvolution (e k 0) '' E' (k + 1) = _ at himg_eq
        dsimp only [F]
        rw [himg_eq]
        exact measurableSet_unitCircleSet.inter
          ((isInnerFunction_mobiusInvolution ha1).measurable_innerRadialMap (hE'_meas (k + 1)))
  have hF_sub_circle : ∀ k, F k ⊆ unitCircleSet := fun k ↦ by
    cases k with
    | zero => exact hE'_sub_circ 0
    | succ k =>
        rintro _ ⟨ζ, hζE, rfl⟩
        have ha1 : ‖e k 0‖ < 1 := (mem_ball_zero_iff.mp (he_zero_mem_half k)).trans (by norm_num)
        exact mem_unitCircleSet_iff.mpr
          (norm_mobiusInvolution_eq_one ha1 (mem_unitCircleSet_iff.mp (hE'_sub_circ (k + 1) hζE)))
  have hF_measure_ge : ∀ k, ENNReal.ofReal (3 * c / 16) ≤ unitCircleMeasure (F k) := fun k ↦ by
    cases k with
    | zero =>
        have hle : (3 * c / 16 : ℝ) ≤ c := by linarith
        exact (ENNReal.ofReal_le_ofReal hle).trans (hE'_measure_gt 0).le
    | succ k =>
        have ha_half : ‖e k 0‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp (he_zero_mem_half k)).le
        have hstep_m := mobiusInvolution_unitCircleMeasure_ge ha_half
          (hE'_meas (k + 1)) (hE'_sub_circ (k + 1))
        have hmul : ENNReal.ofReal (3 * c / 16) ≤
            ENNReal.ofReal (3 / 16) * unitCircleMeasure (E' (k + 1)) := by
          rw [show (3 * c / 16 : ℝ) = 3 / 16 * c by ring,
            ENNReal.ofReal_mul (by norm_num)]
          exact mul_le_mul_right (hE'_measure_gt (k + 1)).le _
        exact hmul.trans hstep_m
  have hφTilde_radial_le : ∀ k, ∀ ζ ∈ F k, ‖innerRadialMap (φTilde k) ζ‖ ≤ 4 / 5 := by
    intro k ζ hζ
    cases k with
    | zero =>
        have ha_half : ‖e 0 0‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp (he_zero_mem_half 0)).le
        have ha1 : ‖e 0 0‖ < 1 := ha_half.trans_lt (by norm_num)
        have hζ_lim : Tendsto (fun r : ℝ ↦ φ 0 ((r : ℂ) * ζ))
            (𝓝[<] (1 : ℝ)) (𝓝 (innerRadialMap (φ 0) ζ)) := by
          by_contra hnot
          exact hζ.2 (subset_toMeasurable unitCircleMeasure Bad0 hnot)
        have hcomp : innerRadialMap (e 0 ∘ φ 0) ζ = e 0 (innerRadialMap (φ 0) ζ) := by
          rw [he_eq_mobius 0]
          exact innerRadialMap_mobiusInvolution_comp_eq (hφ_maps 0)
            ha1 (hE'_sub_circ 0 hζ) hζ_lim
        change ‖innerRadialMap (e 0 ∘ φ 0) ζ‖ ≤ 4 / 5
        rw [hcomp, he_eq_mobius 0]
        exact mobiusInvolution_norm_le_four_fifths ha_half
          (hφraw_radial_lt_half 0 ζ hζ.1).le
    | succ k =>
        rcases hζ with ⟨ξ, hξE, rfl⟩
        have hak_half : ‖e k 0‖ ≤ 1 / 2 := (mem_ball_zero_iff.mp (he_zero_mem_half k)).le
        have hak1 : ‖e k 0‖ < 1 := hak_half.trans_lt (by norm_num)
        have hak1_half : ‖e (k + 1) 0‖ ≤ 1 / 2 :=
          (mem_ball_zero_iff.mp (he_zero_mem_half (k + 1))).le
        have hak1_1 : ‖e (k + 1) 0‖ < 1 := hak1_half.trans_lt (by norm_num)
        have hξU : ξ ∈ unitCircleSet := hE'_sub_circ (k + 1) hξE
        have hζU : mobiusInvolution (e k 0) ξ ∈ unitCircleSet :=
          mem_unitCircleSet_iff.mpr
            (norm_mobiusInvolution_eq_one hak1 (mem_unitCircleSet_iff.mp hξU))
        have hnotBad : mobiusInvolution (e k 0) ξ ∉ BadSucc k := fun hbad ↦ by
          have hmem : ξ ∈ NullSet (k + 1) := by
            dsimp only [NullSet]
            rw [mem_preimage, innerRadialMap_mobiusInvolution_eq hak1 hξU]
            exact subset_toMeasurable unitCircleMeasure (BadSucc k) hbad
          exact hξE.2 hmem
        simp only [BadSucc, mem_ofPred_eq, not_or, not_not] at hnotBad
        let g := φ (k + 1) ∘ mobiusInvolution (e k 0)
        have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
          (hφ_maps (k + 1)).comp (mapsTo_mobiusInvolution_ball (mem_ball_zero_iff.mpr hak1))
        have hcomp : innerRadialMap (e (k + 1) ∘ g) (mobiusInvolution (e k 0) ξ) =
            e (k + 1) (innerRadialMap g (mobiusInvolution (e k 0) ξ)) := by
          rw [he_eq_mobius (k + 1)]
          exact innerRadialMap_mobiusInvolution_comp_eq hg_maps hak1_1 hζU hnotBad.2
        have hφT_eq : φTilde (k + 1) = e (k + 1) ∘ g := by
          dsimp only [φTilde, g]
          congr 2
          exact he_eq_mobius k
        rw [hφT_eq, hcomp, hnotBad.1,
          mobiusInvolution_involutive hak1 (mem_unitCircleSet_iff.mp hξU).le,
          he_eq_mobius (k + 1)]
        exact mobiusInvolution_norm_le_four_fifths hak1_half
          (hφraw_radial_lt_half (k + 1) ξ hξE.1).le
  have htelescoping : ∀ k, EqOn (e k ∘ leftIFS f (m (k + 1) - 1))
      (leftIFS φTilde k ∘ (if _h : m 0 = 0 then id else leftIFS f (m 0 - 1)))
      (ball (0 : ℂ) 1) := by
    intro k z hz
    induction k with
    | zero =>
        change e 0 (leftIFS f (m 1 - 1) z) =
          e 0 (φ 0 ((if _h : m 0 = 0 then id else leftIFS f (m 0 - 1)) z))
        dsimp only [φ]
        rw [show (0 + 1 : ℕ) = 1 by rfl]
        have hlt0 : m 0 < m 1 := hm_lt 0
        split_ifs with hm0
        · simp [hm0]
        · have hle : m 0 - 1 + 1 ≤ m 1 - 1 := by omega
          have hsp := leftIFS_split f hle z
          have h1 : (fun j ↦ f (j + (m 0 - 1 + 1))) = fun j ↦ f (j + m 0) := by
            ext j; congr 1; omega
          have h2 : m 1 - 1 - (m 0 - 1 + 1) = m 1 - m 0 - 1 := by omega
          rw [hsp, h1, h2]
    | succ k ih =>
        have hlt1 : m k < m (k + 1) := hm_lt k
        have hlt2 : m (k + 1) < m (k + 2) := hm_lt (k + 1)
        have hle : m (k + 1) - 1 + 1 ≤ m (k + 2) - 1 := by omega
        have hsp := leftIFS_split f hle z
        have h1 : (fun j ↦ f (j + (m (k + 1) - 1 + 1))) = fun j ↦ f (j + m (k + 1)) := by
          ext j; congr 1; omega
        have h2 : m (k + 2) - 1 - (m (k + 1) - 1 + 1) = m (k + 2) - m (k + 1) - 1 := by omega
        rw [h1, h2] at hsp
        let y : ℂ := leftIFS f (m (k + 1) - 1) z
        have hy_ball : y ∈ ball (0 : ℂ) 1 := leftIFS_mapsTo (fun j ↦ (hf j).2) _ hz
        have hak1 : ‖e k 0‖ < 1 := (mem_ball_zero_iff.mp (he_zero_mem_half k)).trans (by norm_num)
        have he_inv : e k (e k y) = y := by
          rw [he_eq_mobius k]
          exact mobiusInvolution_involutive hak1 (mem_ball_zero_iff.mp hy_ball).le
        have hstep_eq : e (k + 1) (leftIFS f (m (k + 2) - 1) z) = φTilde (k + 1) (e k y) := by
          change e (k + 1) (leftIFS f (m (k + 2) - 1) z) =
            (e (k + 1) ∘ leftIFS (fun j ↦ f (j + m (k + 1)))
              (m (k + 2) - m (k + 1) - 1) ∘ e k) (e k y)
          simp only [Function.comp_apply, he_inv]
          exact congrArg (e (k + 1)) hsp
        change (e (k + 1) ∘ leftIFS f (m (k + 2) - 1)) z =
          (leftIFS φTilde (k + 1) ∘ (if h : m 0 = 0 then id else leftIFS f (m 0 - 1))) z
        simp only [Function.comp_apply] at ih ⊢
        rw [hstep_eq, leftIFS_succ, Function.comp_apply]
        exact congrArg (φTilde (k + 1)) ih
  exact ⟨c, hc0, ⟨{
    m := m, m_strictMono := hm_strictMono,
    E' := E', E'_meas := hE'_meas, E'_sub_circle := hE'_sub_circ,
    E'_measure_gt := hE'_measure_gt,
    φ := φ, φ_def := fun _ ↦ rfl, φ_diff := hφ_diff, φ_maps := hφ_maps,
    φ_half_ball := hφ_half_ball, φ_tendsto_zero := hφ_tendsto_zero,
    φ_radial_lt_half := fun k ζ hζ ↦ hφraw_radial_lt_half k ζ hζ.1,
    e := e, e_zero := rfl, e_succ := fun _ ↦ rfl,
    e_zero_mem_half := he_zero_mem_half, e_zero_tendsto := he_zero_tendsto,
    φTilde := φTilde, φTilde_zero := rfl, φTilde_succ := fun _ ↦ rfl,
    φTilde_diff := hφTilde_diff, φTilde_maps := hφTilde_maps,
    φTilde_apply_zero := hφTilde_apply_zero,
    F := F, F_zero := rfl, F_succ := fun _ ↦ rfl,
    F_meas := hF_meas, F_sub_circle := hF_sub_circle, F_measure_ge := hF_measure_ge,
    φTilde_radial_le := hφTilde_radial_le, telescoping_block := htelescoping }⟩⟩

end Papers.arxiv_2507_16358
