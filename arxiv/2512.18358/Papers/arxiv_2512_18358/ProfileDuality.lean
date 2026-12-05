module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Razvan C. Fetecau and Hansol Park,
   "Ground states and phase transitions for an aggregation model with fast diffusion on sphere",
   arXiv:2512.18358 (v1), https://arxiv.org/abs/2512.18358v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18358.HFunction

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pointwise Convex Duality and 1-D Energy Profile on `P(S^d)`

This module establishes the 1-D reduction of the fast-diffusion aggregation free energy on `P(S^d)`
via pointwise Young duality, together with the exact continuity and derivative formulas of the
reduced 1-D energy profile `profileEnergy d m κ` on `[0, 1]`.

## Main declarations

* `Papers.arxiv_2512_18358.sMax`, `Papers.arxiv_2512_18358.etaOfS`,
  `Papers.arxiv_2512_18358.alphaOfS`: upper AC barycenter threshold `sMax`, unique inverse
  `etaOfS` of `sFun` on `(0, sMax)` with strict antitonicity, derivative, and boundary limits,
  and singular-branch weight `alphaOfS`.
* `Papers.arxiv_2512_18358.acProfileDensity`, `Papers.arxiv_2512_18358.acProfileEntropy`,
  `Papers.arxiv_2512_18358.profileEntropy`, `Papers.arxiv_2512_18358.profileEnergy`:
  normalized AC profile densities, scalar profile entropy, 1-D energy profile, and exact energy
  matching for uniform, Dirac, AC, and mixed singular-regular states.
* `Papers.arxiv_2512_18358.young_fastDiffusion`,
  `Papers.arxiv_2512_18358.integral_one_sub_inner_mul_sphereAcDensity_le`,
  `Papers.arxiv_2512_18358.profileEnergy_le_sphereFastDiffusionEnergy`: pointwise Young
  inequality, barycenter-density inequality, and unconditional lower bound on all of `P(S^d)`.
* `Papers.arxiv_2512_18358.hasDerivAt_acProfileEntropy`,
  `Papers.arxiv_2512_18358.hasDerivAt_profileEnergy_Ioo_sMax`,
  `Papers.arxiv_2512_18358.hasDerivAt_profileEnergy_Ioo_sBar`,
  `Papers.arxiv_2512_18358.continuousOn_profileEnergy`: exact 1-D derivatives and continuity of
  `profileEnergy` on `[0, 1]`.

## Source correspondence

* `Sphere-fast_diffusion_Final.tex` (`arXiv:2512.18358v1`):
  - Section 2.2
    and Section 3.1:
    `acProfileDensity_eq_acEqDensity`, `profileEnergy_sFun`, `profileEnergy_mixed`,
    `hasDerivAt_profileEnergy_Ioo_sMax`, `hasDerivAt_profileEnergy_Ioo_sBar`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_18358

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

local notation3 "E(" d ")" => EuclideanSpace ℝ (Fin (d + 1))
local notation3 "S(" d ")" => sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation3 "dS(" d ")" => (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere

/-! ### Barycenter inversion `etaOfS` and singular-branch weight `alphaOfS` -/

section BarycenterInversion

/-- Maximum center-of-mass norm attained by absolutely continuous equilibrium profiles:
`sBar d m` when `m < 1 - 2 / d` and `1` otherwise. -/
def sMax (d : ℕ) (m : ℝ) : ℝ := if m < 1 - 2 / (d : ℝ) then sBar d m else 1

theorem sMax_def (d : ℕ) (m : ℝ) :
    sMax d m = if m < 1 - 2 / (d : ℝ) then sBar d m else 1 := by rfl

theorem sMax_of_lt {d : ℕ} {m : ℝ} (hm : m < 1 - 2 / (d : ℝ)) : sMax d m = sBar d m := by
  rw [sMax_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hm h

theorem sMax_of_ge {d : ℕ} {m : ℝ} (hm : 1 - 2 / (d : ℝ) ≤ m) : sMax d m = 1 := by
  rw [sMax_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hm)

theorem sMax_pos {d : ℕ} (hd : 1 ≤ d) (m : ℝ) : 0 < sMax d m := by
  rw [sMax_def]; split_ifs with h
  · exact sBar_pos hd h
  · exact one_pos

theorem sMax_le_one {d : ℕ} (hd : 1 ≤ d) (m : ℝ) : sMax d m ≤ 1 := by
  rw [sMax_def]; split_ifs with h
  · exact (sBar_lt_one hd h).le
  · exact le_rfl

/-- Strict upper bound `sFun d m η < sMax d m` for `d ≥ 1`, `η > 1`. -/
theorem sFun_lt_sMax {d : ℕ} (hd : 1 ≤ d) (m : ℝ) {η : ℝ} (hη : 1 < η) :
    sFun d m η < sMax d m := by
  rw [sMax_def]; split_ifs with h
  · rw [← sFun_one_eq_sBar hd h]
    exact sFun_strictAntiOn_Ici hd h self_mem_Ici hη.le hη
  · exact sFun_lt_one d m hη

/-- Right-hand limit `sFun d m η → sMax d m` as `η ↘ 1`. -/
theorem tendsto_sFun_nhdsGT_one_sMax {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₁ : m < 1) :
    Tendsto (sFun d m) (𝓝[>] 1) (𝓝 (sMax d m)) := by
  rw [sMax_def]; split_ifs with h
  · rw [← sFun_one_eq_sBar hd h]
    exact ((continuousOn_sFun_Ici hd h).continuousWithinAt self_mem_Ici).mono_left
      (nhdsWithin_mono 1 Ioi_subset_Ici_self)
  · exact tendsto_sFun_nhdsGT_one_one hd hm₁ (not_lt.mp h)

/-- Unique inversion of `sFun d m` on `(1, ∞)` for `0 < s < sMax d m`. -/
theorem existsUnique_sFun_eq {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm₁ : m < 1) (hs₀ : 0 < s)
    (hs : s < sMax d m) : ∃! η : ℝ, 1 < η ∧ sFun d m η = s := by
  have h1 := (tendsto_sFun_nhdsGT_one_sMax hd hm₁).eventually (Ioi_mem_nhds hs)
  obtain ⟨η₁, hη₁_s, hη₁_gt⟩ := (h1.and self_mem_nhdsWithin).exists
  have h2 := (tendsto_sFun_atTop hd hm₁).eventually (Iio_mem_nhds hs₀)
  obtain ⟨η₂, hη₂_s, hη₂_gt⟩ := (h2.and (eventually_gt_atTop η₁)).exists
  have hcont : ContinuousOn (sFun d m) (Icc η₁ η₂) := fun η hη ↦
    (hasDerivAt_sFun d m (hη₁_gt.trans_le hη.1)).differentiableAt.continuousAt.continuousWithinAt
  have hmem : s ∈ Icc (sFun d m η₂) (sFun d m η₁) := ⟨hη₂_s.le, hη₁_s.le⟩
  obtain ⟨η, hη_mem, hη_eq⟩ := intermediate_value_Icc' hη₂_gt.le hcont hmem
  refine ⟨η, ⟨hη₁_gt.trans_le hη_mem.1, hη_eq⟩, fun η' ⟨hη'_gt, hη'_eq⟩ ↦ ?_⟩
  exact (sFun_strictAntiOn_Ioi d hm₁).injOn hη'_gt (hη₁_gt.trans_le hη_mem.1)
    (hη'_eq.trans hη_eq.symm)

/-- Inverse function `s ↦ η(s)` solving `sFun d m η = s` on `(0, sMax d m)`. -/
def etaOfS (d : ℕ) (m s : ℝ) : ℝ := Classical.epsilon fun η ↦ 1 < η ∧ sFun d m η = s

theorem etaOfS_def (d : ℕ) (m s : ℝ) :
    etaOfS d m s = Classical.epsilon fun η ↦ 1 < η ∧ sFun d m η = s := by rfl

private lemma etaOfS_spec {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm₁ : m < 1) (hs₀ : 0 < s)
    (hs : s < sMax d m) : 1 < etaOfS d m s ∧ sFun d m (etaOfS d m s) = s := by
  rw [etaOfS_def]
  exact Classical.epsilon_spec (existsUnique_sFun_eq hd hm₁ hs₀ hs).exists

theorem one_lt_etaOfS {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm₁ : m < 1) (hs₀ : 0 < s)
    (hs : s < sMax d m) : 1 < etaOfS d m s := (etaOfS_spec hd hm₁ hs₀ hs).1

theorem sFun_etaOfS {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm₁ : m < 1) (hs₀ : 0 < s)
    (hs : s < sMax d m) : sFun d m (etaOfS d m s) = s := (etaOfS_spec hd hm₁ hs₀ hs).2

theorem etaOfS_sFun {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm₁ : m < 1) (hη : 1 < η) :
    etaOfS d m (sFun d m η) = η := by
  have hs₀ := sFun_pos d hm₁ hη
  have hs := sFun_lt_sMax hd m hη
  exact (existsUnique_sFun_eq hd hm₁ hs₀ hs).unique (etaOfS_spec hd hm₁ hs₀ hs) ⟨hη, rfl⟩

/-- `etaOfS d m` is strictly antitone on `(0, sMax d m)`. -/
theorem etaOfS_strictAntiOn {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₁ : m < 1) :
    StrictAntiOn (etaOfS d m) (Ioo 0 (sMax d m)) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  by_contra hle; push Not at hle
  have hge := (sFun_strictAntiOn_Ioi d hm₁).antitoneOn
    (one_lt_etaOfS hd hm₁ hs₁.1 hs₁.2) (one_lt_etaOfS hd hm₁ hs₂.1 hs₂.2) hle
  rw [sFun_etaOfS hd hm₁ hs₁.1 hs₁.2, sFun_etaOfS hd hm₁ hs₂.1 hs₂.2] at hge
  linarith

/-- Continuity of `etaOfS d m` on `(0, sMax d m)`. -/
theorem continuousOn_etaOfS {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₁ : m < 1) :
    ContinuousOn (etaOfS d m) (Ioo 0 (sMax d m)) := by
  intro s hs
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  set η := etaOfS d m s
  have hη : 1 < η := one_lt_etaOfS hd hm₁ hs.1 hs.2
  have hs_eq : sFun d m η = s := sFun_etaOfS hd hm₁ hs.1 hs.2
  let η₁ := max ((1 + η) / 2) (η - ε / 2)
  let η₂ := η + ε / 2
  have hη₁_gt : 1 < η₁ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hη₁_lt : η₁ < η := max_lt (by linarith) (by linarith)
  have hη₂_gt : η < η₂ := by dsimp only [η₂]; linarith
  have hs₂_lt : sFun d m η₂ < s := hs_eq ▸ sFun_strictAntiOn_Ioi d hm₁ hη (hη.trans hη₂_gt) hη₂_gt
  have hs_lt₁ : s < sFun d m η₁ := hs_eq ▸ sFun_strictAntiOn_Ioi d hm₁ hη₁_gt hη hη₁_lt
  set δ := min (s - sFun d m η₂) (sFun d m η₁ - s)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hs₂_lt) (sub_pos.mpr hs_lt₁)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  rw [Real.dist_eq] at ht ⊢
  have ht_gt : sFun d m η₂ < t := by
    have h1 := (abs_lt.mp ht).1
    linarith [min_le_left (s - sFun d m η₂) (sFun d m η₁ - s)]
  have ht_lt : t < sFun d m η₁ := by
    have h2 := (abs_lt.mp ht).2
    linarith [min_le_right (s - sFun d m η₂) (sFun d m η₁ - s)]
  have ht_mem : t ∈ Ioo 0 (sMax d m) :=
    ⟨(sFun_pos d hm₁ (hη.trans hη₂_gt)).trans ht_gt,
      ht_lt.trans (sFun_lt_sMax hd m hη₁_gt)⟩
  have hlow : η₁ < etaOfS d m t := by
    rw [← etaOfS_sFun hd hm₁ hη₁_gt]
    exact etaOfS_strictAntiOn hd hm₁ ht_mem
      ⟨sFun_pos d hm₁ hη₁_gt, sFun_lt_sMax hd m hη₁_gt⟩ ht_lt
  have hhigh : etaOfS d m t < η₂ := by
    rw [← etaOfS_sFun hd hm₁ (hη.trans hη₂_gt)]
    exact etaOfS_strictAntiOn hd hm₁
      ⟨sFun_pos d hm₁ (hη.trans hη₂_gt), sFun_lt_sMax hd m (hη.trans hη₂_gt)⟩ ht_mem ht_gt
  have h1 : η - ε / 2 ≤ η₁ := le_max_right _ _
  dsimp only [η₂] at hhigh
  rw [abs_lt]; constructor <;> linarith

/-- Exact derivative `(etaOfS d m)'(s) = (deriv (sFun d m) (etaOfS d m s))⁻¹` on `(0, sMax d m)`. -/
theorem hasDerivAt_etaOfS {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm₁ : m < 1) (hs₀ : 0 < s)
    (hs : s < sMax d m) :
    HasDerivAt (etaOfS d m) (deriv (sFun d m) (etaOfS d m s))⁻¹ s := by
  have hη : 1 < etaOfS d m s := one_lt_etaOfS hd hm₁ hs₀ hs
  have hsf : HasDerivAt (sFun d m) (deriv (sFun d m) (etaOfS d m s)) (etaOfS d m s) :=
    (hasDerivAt_sFun d m hη).differentiableAt.hasDerivAt
  have hcont : ContinuousAt (etaOfS d m) s :=
    (continuousOn_etaOfS hd hm₁).continuousAt (Ioo_mem_nhds hs₀ hs)
  have hinv : ∀ᶠ t in 𝓝 s, sFun d m (etaOfS d m t) = t := by
    filter_upwards [Ioo_mem_nhds hs₀ hs] with t ht using sFun_etaOfS hd hm₁ ht.1 ht.2
  exact hsf.of_local_left_inverse hcont (deriv_sFun_neg d hm₁ hη).ne hinv

/-- Boundary divergence `etaOfS d m s → +∞` as `s ↘ 0`. -/
theorem tendsto_etaOfS_nhdsGT_zero {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₁ : m < 1) :
    Tendsto (etaOfS d m) (𝓝[>] 0) atTop := by
  rw [Filter.tendsto_atTop]; intro M
  set η₀ := max M 2
  have hη₀ : 1 < η₀ := lt_of_lt_of_le (by norm_num) (le_max_right M 2)
  have hs₀_pos : 0 < sFun d m η₀ := sFun_pos d hm₁ hη₀
  have hs₀_lt : sFun d m η₀ < sMax d m := sFun_lt_sMax hd m hη₀
  filter_upwards [Ioo_mem_nhdsGT hs₀_pos] with s hs
  have hle : η₀ < etaOfS d m s := by
    rw [← etaOfS_sFun hd hm₁ hη₀]
    exact etaOfS_strictAntiOn hd hm₁ ⟨hs.1, hs.2.trans hs₀_lt⟩ ⟨hs₀_pos, hs₀_lt⟩ hs.2
  exact (le_max_left M 2).trans hle.le

/-- Boundary limit `etaOfS d m s ↘ 1` as `s ↗ sMax d m`. -/
theorem tendsto_etaOfS_nhdsLT_sMax {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₁ : m < 1) :
    Tendsto (etaOfS d m) (𝓝[<] (sMax d m)) (𝓝[>] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · rw [Metric.tendsto_nhds]; intro ε hε
    set η₀ := 1 + ε
    have hη₀ : 1 < η₀ := by linarith
    have hs₀_pos : 0 < sFun d m η₀ := sFun_pos d hm₁ hη₀
    have hs₀_lt : sFun d m η₀ < sMax d m := sFun_lt_sMax hd m hη₀
    filter_upwards [Ioo_mem_nhdsLT hs₀_lt] with s hs
    have h1 := one_lt_etaOfS hd hm₁ (hs₀_pos.trans hs.1) hs.2
    have h2 : etaOfS d m s < η₀ := by
      rw [← etaOfS_sFun hd hm₁ hη₀]
      exact etaOfS_strictAntiOn hd hm₁ ⟨hs₀_pos, hs₀_lt⟩ ⟨hs₀_pos.trans hs.1, hs.2⟩ hs.1
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h1)]; linarith
  · filter_upwards [Ioo_mem_nhdsLT (sMax_pos hd m)] with s hs
    exact one_lt_etaOfS hd hm₁ hs.1 hs.2

/-- Singular Dirac weight `α(s) = (s - s̄) / (1 - s̄)` for the mixed branch `s ∈ [s̄, 1)`. -/
def alphaOfS (d : ℕ) (m s : ℝ) : ℝ := (s - sBar d m) / (1 - sBar d m)

theorem alphaOfS_def (d : ℕ) (m s : ℝ) :
    alphaOfS d m s = (s - sBar d m) / (1 - sBar d m) := by rfl

theorem alphaOfS_nonneg {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : m < 1 - 2 / (d : ℝ))
    (hs : sBar d m ≤ s) : 0 ≤ alphaOfS d m s :=
  div_nonneg (sub_nonneg.mpr hs) (sub_pos.mpr (sBar_lt_one hd hm)).le

theorem alphaOfS_lt_one {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : m < 1 - 2 / (d : ℝ))
    (hs : s < 1) : alphaOfS d m s < 1 :=
  (div_lt_one (sub_pos.mpr (sBar_lt_one hd hm))).mpr (by linarith)

theorem one_sub_alphaOfS {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    1 - alphaOfS d m s = (1 - s) / (1 - sBar d m) := by
  have h1 : 1 - sBar d m ≠ 0 := (sub_pos.mpr (sBar_lt_one hd hm)).ne'
  rw [alphaOfS_def]; field_simp [h1]; ring

theorem alphaOfS_convex_comb {d : ℕ} (hd : 1 ≤ d) {m s : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    alphaOfS d m s + (1 - alphaOfS d m s) * sBar d m = s := by
  have h1 : 1 - sBar d m ≠ 0 := (sub_pos.mpr (sBar_lt_one hd hm)).ne'
  rw [alphaOfS_def]; field_simp [h1]; ring

@[simp]
theorem alphaOfS_sBar (d : ℕ) (m : ℝ) : alphaOfS d m (sBar d m) = 0 := by
  rw [alphaOfS_def, sub_self, zero_div]

theorem alphaOfS_convex_comb_inv {d : ℕ} (hd : 1 ≤ d) {m α : ℝ} (hm : m < 1 - 2 / (d : ℝ)) :
    alphaOfS d m (α + (1 - α) * sBar d m) = α := by
  have h1 : 1 - sBar d m ≠ 0 := (sub_pos.mpr (sBar_lt_one hd hm)).ne'
  rw [alphaOfS_def]; field_simp [h1]; ring

end BarycenterInversion

/-! ### Profile density, profile entropy, and 1-D energy profile -/

section ProfileEnergy

private lemma abs_inner_le_one_sphere' {d : ℕ} (x z : S(d)) :
    |inner ℝ (x : E(d)) (z : E(d))| ≤ 1 := by
  simpa [norm_eq_of_mem_sphere] using abs_real_inner_le_norm (x : E(d)) (z : E(d))

private lemma eta_sub_inner_pos {d : ℕ} {η : ℝ} (hη : 1 < η) (x z : S(d)) :
    0 < η - inner ℝ (x : E(d)) (z : E(d)) := by
  linarith [(abs_le.mp (abs_inner_le_one_sphere' x z)).2]

private lemma one_sub_inner_nonneg {d : ℕ} (x z : S(d)) :
    0 ≤ 1 - inner ℝ (x : E(d)) (z : E(d)) := by
  linarith [(abs_le.mp (abs_inner_le_one_sphere' x z)).2]

private lemma one_sub_inner_pos_of_ne {d : ℕ} {x z : S(d)} (hxz : x ≠ z) :
    0 < 1 - inner ℝ (x : E(d)) (z : E(d)) := by
  have hsq := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxz)))
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere z] at hsq
  linarith

/-- Normalized absolutely continuous profile density for `η > 1` aligned with `z ∈ S^d`. -/
def acProfileDensity (d : ℕ) (m η : ℝ) (z x : S(d)) : ℝ :=
  (Metric.unitSphereArea d * thetaIntegral0 d (1 / (m - 1)) η)⁻¹ *
    (η - inner ℝ (x : E(d)) (z : E(d))) ^ (1 / (m - 1))

theorem acProfileDensity_def (d : ℕ) (m η : ℝ) (z x : S(d)) :
    acProfileDensity d m η z x =
      (Metric.unitSphereArea d * thetaIntegral0 d (1 / (m - 1)) η)⁻¹ *
        (η - inner ℝ (x : E(d)) (z : E(d))) ^ (1 / (m - 1)) := by rfl

theorem acProfileDensity_pos {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hη : 1 < η) (z x : S(d)) :
    0 < acProfileDensity d m η z x := by
  rw [acProfileDensity_def]
  exact mul_pos (inv_pos.mpr (mul_pos (Metric.unitSphereArea_pos hd) (thetaIntegral0_pos d _ hη)))
    (Real.rpow_pos_of_pos (eta_sub_inner_pos hη x z) _)

/-- For `d ≥ 1` and `η > 1`, `acProfileDensity d m η z` is a probability density on `S^d`. -/
theorem isSphereProbDensity_acProfileDensity {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hη : 1 < η)
    (z : S(d)) : IsSphereProbDensity d (acProfileDensity d m η z) := by
  set p := 1 / (m - 1)
  set Z := Metric.unitSphereArea d * thetaIntegral0 d p η
  have hZ : 0 < Z := mul_pos (Metric.unitSphereArea_pos hd) (thetaIntegral0_pos d p hη)
  let φ : ℝ → ℝ := fun t ↦ Z⁻¹ * (η - t) ^ p
  have hφ_cont : ContinuousOn φ (Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by linarith [ht.2] : η - t ≠ 0))
  have hφ_ii :
      IntervalIntegrable (fun θ ↦ φ (Real.cos θ) * Real.sin θ ^ (d - 1)) volume 0 Real.pi :=
    ((hφ_cont.comp Real.continuous_cos.continuousOn fun θ _ ↦
      ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).mul
      (by fun_prop : Continuous fun θ : ℝ ↦ Real.sin θ ^ (d - 1)).continuousOn
      ).intervalIntegrable_of_Icc Real.pi_pos.le
  have hrew : acProfileDensity d m η z = fun x : S(d) ↦ φ (inner ℝ (z : E(d)) (x : E(d))) := by
    ext x; rw [acProfileDensity_def, real_inner_comm]
  rw [isSphereProbDensity_iff, hrew]
  refine ⟨Eventually.of_forall fun x ↦ by
      rw [← hrew]; exact (acProfileDensity_pos hd hη z x).le,
    (integrable_comp_inner_toSphere_iff hd z).mpr hφ_ii, ?_⟩
  rw [integral_comp_inner_toSphere hd z hφ_ii]
  simp only [φ, mul_assoc, intervalIntegral.integral_const_mul]
  rw [← thetaIntegral0_def, ← mul_assoc, mul_comm (Metric.unitSphereArea d), mul_assoc]
  exact inv_mul_cancel₀ hZ.ne'

/-- Barycenter of `acProfileDensity d m η z` equals `sFun d m η • z`. -/
theorem densityBarycenter_acProfileDensity {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hη : 1 < η)
    (z : S(d)) : densityBarycenter d (acProfileDensity d m η z) = sFun d m η • (z : E(d)) := by
  set p := 1 / (m - 1)
  set Z := Metric.unitSphereArea d * thetaIntegral0 d p η
  have hS := Metric.unitSphereArea_pos hd
  have hI₀ := thetaIntegral0_pos d p hη
  let φ : ℝ → ℝ := fun t ↦ Z⁻¹ * (η - t) ^ p
  have hφ_cont : ContinuousOn φ (Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by linarith [ht.2] : η - t ≠ 0))
  have hφ_ii :
      IntervalIntegrable (fun θ ↦ φ (Real.cos θ) * Real.sin θ ^ (d - 1)) volume 0 Real.pi :=
    ((hφ_cont.comp Real.continuous_cos.continuousOn fun θ _ ↦
      ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).mul
      (by fun_prop : Continuous fun θ : ℝ ↦ Real.sin θ ^ (d - 1)).continuousOn
      ).intervalIntegrable_of_Icc Real.pi_pos.le
  have hrew : acProfileDensity d m η z = fun x : S(d) ↦ φ (inner ℝ (z : E(d)) (x : E(d))) := by
    ext x; rw [acProfileDensity_def, real_inner_comm]
  rw [hrew, densityBarycenter_of_radial hd z hφ_ii]
  congr 1
  simp only [φ, mul_assoc, intervalIntegral.integral_const_mul]
  simp only [← mul_assoc]
  rw [← thetaIntegral1_def, sFun_def]; dsimp only [Z, p] at hI₀ ⊢
  field_simp [hS.ne', hI₀.ne']

/-- Exact `m`-th power integral of `acProfileDensity d m η z` on `S^d`. -/
theorem integral_acProfileDensity_rpow {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm₁ : m < 1) (hη : 1 < η)
    (z : S(d)) :
    ∫ x, acProfileDensity d m η z x ^ m ∂dS(d) =
      Metric.unitSphereArea d ^ (1 - m) *
        thetaIntegral0 d (1 / (m - 1)) η ^ (1 - m) * (η - sFun d m η) := by
  set p := 1 / (m - 1)
  set A := Metric.unitSphereArea d
  set I₀ := thetaIntegral0 d p η
  have hA : 0 < A := Metric.unitSphereArea_pos hd
  have hI₀ : 0 < I₀ := thetaIntegral0_pos d p hη
  have hZ : 0 < A * I₀ := mul_pos hA hI₀
  have hm1 : m - 1 ≠ 0 := by linarith
  have hpm : p * m = p + 1 := by dsimp only [p]; field_simp [hm1]; ring
  let φ : ℝ → ℝ := fun t ↦ (A * I₀)⁻¹ ^ m * (η - t) ^ (p + 1)
  have hφ_cont : ContinuousOn φ (Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by linarith [ht.2] : η - t ≠ 0))
  have hrew : (fun x : S(d) ↦ acProfileDensity d m η z x ^ m) =
      fun x : S(d) ↦ φ (inner ℝ (z : E(d)) (x : E(d))) := by
    ext x
    have hpos : 0 < η - inner ℝ (x : E(d)) (z : E(d)) := eta_sub_inner_pos hη x z
    rw [acProfileDensity_def,
      Real.mul_rpow (inv_nonneg.mpr hZ.le) (Real.rpow_nonneg hpos.le _),
      ← Real.rpow_mul hpos.le, hpm, real_inner_comm]
  rw [hrew, integral_comp_inner_toSphere_of_continuousOn hd z hφ_cont]
  simp only [φ, mul_assoc, intervalIntegral.integral_const_mul]
  have hN : ∫ θ in (0 : ℝ)..Real.pi, (η - Real.cos θ) ^ (p + 1) * Real.sin θ ^ (d - 1) =
      η * I₀ - thetaIntegral1 d p η := by
    have hii0 : IntervalIntegrable
        (fun θ ↦ (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1)) volume 0 Real.pi :=
      (((continuous_const.sub Real.continuous_cos).rpow_const fun θ ↦
        Or.inl (by linarith [Real.cos_le_one θ] : η - Real.cos θ ≠ 0)).mul
        (by fun_prop)).intervalIntegrable 0 Real.pi
    have hii1 : IntervalIntegrable
        (fun θ ↦ (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ) volume 0 Real.pi :=
      ((((continuous_const.sub Real.continuous_cos).rpow_const fun θ ↦
        Or.inl (by linarith [Real.cos_le_one θ] : η - Real.cos θ ≠ 0)).mul
        (by fun_prop)).mul Real.continuous_cos).intervalIntegrable 0 Real.pi
    rw [show I₀ = thetaIntegral0 d p η from rfl, thetaIntegral0_def, thetaIntegral1_def,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hii0.const_mul η) hii1]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.rpow_add_one (by linarith [Real.cos_le_one θ] : η - Real.cos θ ≠ 0)]; ring
  have hsub : η * I₀ - thetaIntegral1 d p η = I₀ * (η - sFun d m η) := by
    rw [sFun_def]; dsimp only [I₀, p] at hI₀ ⊢; field_simp [hI₀.ne']
  have hApow : A * (A ^ m)⁻¹ = A ^ (1 - m) := by
    rw [← Real.rpow_neg hA.le, ← Real.rpow_one_add' hA.le (by linarith), sub_eq_add_neg]
  have hIpow : I₀ * (I₀ ^ m)⁻¹ = I₀ ^ (1 - m) := by
    rw [← Real.rpow_neg hI₀.le, ← Real.rpow_one_add' hI₀.le (by linarith), sub_eq_add_neg]
  rw [hN, hsub, Real.inv_rpow hZ.le, Real.mul_rpow hA.le hI₀.le, mul_inv]
  calc A * ((A ^ m)⁻¹ * (I₀ ^ m)⁻¹ * (I₀ * (η - sFun d m η)))
      = (A * (A ^ m)⁻¹) * (I₀ * (I₀ ^ m)⁻¹) * (η - sFun d m η) := by ring
    _ = A ^ (1 - m) * (I₀ ^ (1 - m) * (η - sFun d m η)) := by rw [hApow, hIpow]; ring

/-- Identification of `acProfileDensity` with `acEqDensity` along `H(η) = κ⁻¹`. -/
theorem acProfileDensity_eq_acEqDensity {d : ℕ} (hd : 1 ≤ d) {m κ η : ℝ} (hm₀ : 0 < m)
    (hm₁ : m < 1) (hη : 1 < η) (hH : HFun d m η = κ⁻¹) (z x : S(d)) :
    acProfileDensity d m η z x =
      acEqDensity d m κ (sFun d m η) (-(κ * sFun d m η * η)) z x := by
  set p := 1 / (m - 1)
  set A := Metric.unitSphereArea d
  set I₀ := thetaIntegral0 d p η
  set s := sFun d m η
  have hA : 0 < A := Metric.unitSphereArea_pos hd
  have hI₀ : 0 < I₀ := thetaIntegral0_pos d p hη
  have hs : 0 < s := sFun_pos d hm₁ hη
  have hm1 : m - 1 ≠ 0 := by linarith
  have h1m : 0 < 1 - m := by linarith
  have hκ_eq : κ = (HFun d m η)⁻¹ := by rw [hH, inv_inv]
  have hI₁ : thetaIntegral1 d p η = s * I₀ := by
    rw [show s = sFun d m η from rfl, sFun_def, div_mul_cancel₀ _ hI₀.ne']
  have hH_eq : HFun d m η = ((1 - m) / m) * (A * I₀) ^ (m - 1) * s := by
    have hpow : I₀ * I₀ ^ (m - 2) = I₀ ^ (m - 1) := by
      rw [mul_comm, ← Real.rpow_add_one hI₀.ne']; congr 1; ring
    rw [HFun_def, Real.mul_rpow hA.le hI₀.le]
    change (1 - m) / m * A ^ (m - 1) * thetaIntegral1 d p η * I₀ ^ (m - 2) = _
    rw [hI₁]
    calc (1 - m) / m * A ^ (m - 1) * (s * I₀) * I₀ ^ (m - 2)
        = (1 - m) / m * (A ^ (m - 1) * (I₀ * I₀ ^ (m - 2))) * s := by ring
      _ = (1 - m) / m * (A ^ (m - 1) * I₀ ^ (m - 1)) * s := by rw [hpow]
  have hκs : κ * s = (m / (1 - m)) * (A * I₀) ^ (1 - m) := by
    rw [hκ_eq, hH_eq, mul_inv, mul_inv, inv_div,
      show ((A * I₀) ^ (m - 1))⁻¹ = (A * I₀) ^ (1 - m) by
        rw [← Real.rpow_neg (mul_pos hA hI₀).le]; congr 1; ring]
    field_simp [hs.ne']
  have hκs_pos : 0 < κ * s := by rw [hκs]; positivity
  have hpos : 0 < η - inner ℝ (x : E(d)) (z : E(d)) := eta_sub_inner_pos hη x z
  rw [acProfileDensity_def, acEqDensity_def, real_inner_comm (x : E(d)) (z : E(d))]
  change (A * I₀)⁻¹ * (η - inner ℝ (x : E(d)) (z : E(d))) ^ p =
    (m / (1 - m)) ^ (1 / (1 - m)) *
      (- -(κ * s * η) - κ * s * inner ℝ (x : E(d)) (z : E(d))) ^ p
  rw [show - -(κ * s * η) - κ * s * inner ℝ (x : E(d)) (z : E(d)) =
      (κ * s) * (η - inner ℝ (x : E(d)) (z : E(d))) by ring,
    Real.mul_rpow hκs_pos.le hpos.le, hκs,
    Real.mul_rpow (div_pos hm₀ h1m).le (Real.rpow_nonneg (mul_pos hA hI₀).le _),
    ← Real.rpow_mul (mul_pos hA hI₀).le,
    show (1 - m) * p = -1 by dsimp only [p]; field_simp [hm1]; ring,
    Real.rpow_neg_one, ← mul_assoc, ← mul_assoc, ← Real.rpow_add (div_pos hm₀ h1m),
    show 1 / (1 - m) + p = 0 by dsimp only [p]; field_simp [hm1, h1m.ne']; ring,
    Real.rpow_zero, one_mul]

/-- Scalar profile entropy on the absolutely continuous branch `η > 1`. -/
def acProfileEntropy (d : ℕ) (m η : ℝ) : ℝ :=
  (1 / (m - 1)) * Metric.unitSphereArea d ^ (1 - m) *
    thetaIntegral0 d (1 / (m - 1)) η ^ (1 - m) * (η - sFun d m η)

theorem acProfileEntropy_def (d : ℕ) (m η : ℝ) :
    acProfileEntropy d m η =
      (1 / (m - 1)) * Metric.unitSphereArea d ^ (1 - m) *
        thetaIntegral0 d (1 / (m - 1)) η ^ (1 - m) * (η - sFun d m η) := by rfl

/-- Reduced 1-D entropy profile on `[0, 1]` indexed by center-of-mass norm `s = ‖c_μ‖`. -/
def profileEntropy (d : ℕ) (m s : ℝ) : ℝ :=
  if s ≤ 0 then
    (1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m)
  else if s < sMax d m then
    acProfileEntropy d m (etaOfS d m s)
  else if s < 1 then
    (1 / (m - 1)) * (1 - alphaOfS d m s) ^ m *
      (Metric.unitSphereArea d ^ (1 - m) *
        thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m) * (1 - sBar d m))
  else
    0

theorem profileEntropy_def (d : ℕ) (m s : ℝ) :
    profileEntropy d m s =
      if s ≤ 0 then
        (1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m)
      else if s < sMax d m then
        acProfileEntropy d m (etaOfS d m s)
      else if s < 1 then
        (1 / (m - 1)) * (1 - alphaOfS d m s) ^ m *
          (Metric.unitSphereArea d ^ (1 - m) *
            thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m) * (1 - sBar d m))
      else
        0 := by rfl

theorem profileEntropy_of_le_zero (d : ℕ) (m : ℝ) {s : ℝ} (hs : s ≤ 0) :
    profileEntropy d m s = (1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m) := by
  rw [profileEntropy_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h

theorem profileEntropy_of_Ioo_sMax (d : ℕ) (m : ℝ) {s : ℝ} (hs₀ : 0 < s) (hs : s < sMax d m) :
    profileEntropy d m s = acProfileEntropy d m (etaOfS d m s) := by
  rw [profileEntropy_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hs₀ h).elim,
    ite_eq_left_iff.mpr fun h ↦ absurd hs h]

theorem profileEntropy_of_Ico_sMax {d : ℕ} (hd : 1 ≤ d) (m : ℝ) {s : ℝ} (hs₀ : sMax d m ≤ s)
    (hs₁ : s < 1) :
    profileEntropy d m s =
      (1 / (m - 1)) * (1 - alphaOfS d m s) ^ m *
        (Metric.unitSphereArea d ^ (1 - m) *
          thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m) * (1 - sBar d m)) := by
  have hs_pos : 0 < s := (sMax_pos hd m).trans_le hs₀
  rw [profileEntropy_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hs_pos h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hs₀ h).elim,
    ite_eq_left_iff.mpr fun h ↦ absurd hs₁ h]

theorem profileEntropy_of_one_le {d : ℕ} (hd : 1 ≤ d) (m : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    profileEntropy d m s = 0 := by
  have hsm := sMax_le_one hd m
  rw [profileEntropy_def, ite_eq_right_iff.mpr fun h ↦ by linarith,
    ite_eq_right_iff.mpr fun h ↦ by linarith,
    ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hs h).elim]

/-- Reduced 1-D free energy profile `E_prof(s) = profileEntropy d m s + (κ / 2) * (1 - s²)`. -/
def profileEnergy (d : ℕ) (m κ s : ℝ) : ℝ :=
  profileEntropy d m s + (κ / 2) * (1 - s ^ 2)

theorem profileEnergy_def (d : ℕ) (m κ s : ℝ) :
    profileEnergy d m κ s = profileEntropy d m s + (κ / 2) * (1 - s ^ 2) := by rfl

/-- At `s = 0`, `profileEnergy` equals the free energy of the uniform sphere measure. -/
theorem profileEnergy_zero (d : ℕ) (m κ : ℝ) :
    profileEnergy d m κ 0 =
      sphereFastDiffusionEnergy d m κ (TauCeti.Probability.uniformSphereMeasure E(d)) := by
  rw [profileEnergy_def, profileEntropy_of_le_zero d m le_rfl,
    sphereFastDiffusionEnergy_uniformSphereMeasure]
  ring

/-- At `s = 1`, `profileEnergy` vanishes. -/
theorem profileEnergy_one {d : ℕ} (hd : 1 ≤ d) (m κ : ℝ) :
    profileEnergy d m κ 1 = 0 := by
  rw [profileEnergy_def, profileEntropy_of_one_le hd m le_rfl]; ring

/-- At `s = 1`, `profileEnergy` equals the free energy of any Dirac mass `δ_z` (`d ≥ 1`, `m > 0`).
-/
theorem profileEnergy_one_eq_dirac {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m) (κ : ℝ) (z : S(d)) :
    profileEnergy d m κ 1 = sphereFastDiffusionEnergy d m κ (Measure.dirac z) := by
  rw [profileEnergy_one hd m κ, sphereFastDiffusionEnergy_dirac hd hm₀ κ z]

/-- On the AC branch `s = sFun d m η` (`η > 1`), `profileEnergy` matches `acProfileDensity`. -/
theorem profileEnergy_sFun {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (κ : ℝ) {η : ℝ} (hm₁ : m < 1)
    (hη : 1 < η) (z : S(d)) :
    profileEnergy d m κ (sFun d m η) =
      sphereFastDiffusionEnergy d m κ (acSphereMeasure d (acProfileDensity d m η z)) := by
  have hs₀ := sFun_pos d hm₁ hη
  have hs := sFun_lt_sMax hd m hη
  rw [profileEnergy_def, profileEntropy_of_Ioo_sMax d m hs₀ hs, etaOfS_sFun hd hm₁ hη,
    acProfileEntropy_def,
    sphereFastDiffusionEnergy_acSphereMeasure d m κ (isSphereProbDensity_acProfileDensity hd hη z),
    integral_acProfileDensity_rpow hd hm₁ hη z, densityBarycenter_acProfileDensity hd hη z,
    norm_smul, norm_eq_of_mem_sphere z, mul_one, Real.norm_of_nonneg hs₀.le]
  ring

/-- On the mixed singular-regular branch `s = α + (1 - α) s̄`, `profileEnergy` matches
`mixedSphereMeasure d α z (singRegDensity d m z)`. -/
theorem profileEnergy_mixed {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (κ : ℝ) {α : ℝ}
    (hm : m < 1 - 2 / (d : ℝ)) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (z : S(d)) :
    profileEnergy d m κ (α + (1 - α) * sBar d m) =
      sphereFastDiffusionEnergy d m κ (mixedSphereMeasure d α z (singRegDensity d m z)) := by
  set s := α + (1 - α) * sBar d m
  have hsBar_lt : sBar d m < 1 := sBar_lt_one hd hm
  have hs_ge : sMax d m ≤ s := by
    rw [sMax_of_lt hm]; dsimp only [s]; nlinarith
  have hs_lt : s < 1 := by dsimp only [s]; nlinarith
  have halign : densityBarycenter d (singRegDensity d m z) =
      ‖densityBarycenter d (singRegDensity d m z)‖ • (z : E(d)) := by
    rw [norm_densityBarycenter_singRegDensity hd hm z, densityBarycenter_singRegDensity hd hm z]
  have hI₀_pos : 0 < thetaIntegral0 d (1 / (m - 1)) 1 :=
    thetaIntegral0_one_pos hd (by
      have hm1 : m - 1 < 0 := by linarith [div_pos two_pos (Nat.cast_pos.mpr hd : (0 : ℝ) < d)]
      rw [lt_div_iff_of_neg hm1]
      linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hd)).mp (by linarith : 2 / (d : ℝ) < 1 - m)])
  rw [profileEnergy_def, profileEntropy_of_Ico_sMax hd m hs_ge hs_lt,
    alphaOfS_convex_comb_inv hd hm,
    sphereFastDiffusionEnergy_mixedSphereMeasure_aligned hd m κ hα₀ hα₁.le z
      (isSphereProbDensity_singRegDensity hd hm z) halign,
    integral_const_mul, integral_singRegDensity_rpow hd hm z,
    norm_densityBarycenter_singRegDensity hd hm z,
    ← thetaIntegral0_def,
    Real.mul_rpow (Metric.unitSphereArea_pos hd).le hI₀_pos.le]
  dsimp only [s]; ring

end ProfileEnergy

/-! ### Universal pointwise Young duality lower bound on `P(S^d)` -/

section YoungDuality

/-- Pointwise Young inequality for fast diffusion (`0 < m < 1`, `r₀ > 0`, `r ≥ 0`):
`-(r₀ ^ m) ≤ (1 / (m - 1)) * r ^ m + (m / (1 - m)) * r₀ ^ (m - 1) * r`. -/
theorem young_fastDiffusion {m r₀ r : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) (hr₀ : 0 < r₀) (hr : 0 ≤ r) :
    -(r₀ ^ m) ≤ (1 / (m - 1)) * r ^ m + (m / (1 - m)) * r₀ ^ (m - 1) * r := by
  have h1m : 0 < 1 - m := sub_pos.mpr hm₁
  have hgm := Real.geom_mean_le_arith_mean2_weighted h1m.le hm₀.le zero_le_one
    (div_nonneg hr hr₀.le) (by ring)
  rw [Real.one_rpow, one_mul, mul_one, Real.div_rpow hr hr₀.le] at hgm
  have hmul := mul_le_mul_of_nonneg_right hgm (Real.rpow_pos_of_pos hr₀ m).le
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr₀ m).ne', add_mul,
    show m * (r / r₀) * r₀ ^ m = m * (r₀ ^ m / r₀) * r by ring,
    show r₀ ^ m / r₀ = r₀ ^ (m - 1) by
      rw [Real.rpow_sub hr₀, Real.rpow_one]] at hmul
  have hdiv := div_le_div_of_nonneg_right hmul h1m.le
  rw [add_div, mul_div_cancel_left₀ _ h1m.ne', mul_div_right_comm, mul_div_right_comm] at hdiv
  have hneg : 1 / (m - 1) * r ^ m = -(r ^ m / (1 - m)) := by
    field_simp [h1m.ne', (sub_neg.mpr hm₁).ne]; ring
  linarith

/-- Key barycenter-density inequality on `S^d`: for every probability measure `ν` on `S^d`
and every `z ∈ S^d`, `∫ (1 - ⟪x, z⟫) ρ(x) dS(x) ≤ 1 - ⟪c_ν, z⟫`. -/
theorem integral_one_sub_inner_mul_sphereAcDensity_le (d : ℕ) (ν : Measure S(d))
    [IsProbabilityMeasure ν] (z : S(d)) :
    ∫ x, (1 - inner ℝ (x : E(d)) (z : E(d))) * sphereAcDensity d ν x ∂dS(d) ≤
      1 - inner ℝ (sphereBarycenter d ν) (z : E(d)) := by
  let g : S(d) → ℝ := fun x ↦ 1 - inner ℝ (x : E(d)) (z : E(d))
  have hg_cont : Continuous g :=
    continuous_const.sub (continuous_subtype_val.inner continuous_const)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ one_sub_inner_nonneg x z
  have hg_int : ∀ μ : Measure S(d), IsFiniteMeasure μ → Integrable g μ := fun μ _ ↦
    Integrable.of_bound hg_cont.aestronglyMeasurable 2 (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (hg_nn x)]
      linarith [(abs_le.mp (abs_inner_le_one_sphere' x z)).1])
  have hsing_le : ν.singularPart dS(d) ≤ ν := Measure.singularPart_le ν dS(d)
  have hac_le : dS(d).withDensity (ν.rnDeriv dS(d)) ≤ ν :=
    Measure.withDensity_rnDeriv_le ν dS(d)
  have hfin_sing : IsFiniteMeasure (ν.singularPart dS(d)) := isFiniteMeasure_of_le ν hsing_le
  have hfin_ac : IsFiniteMeasure (dS(d).withDensity (ν.rnDeriv dS(d))) :=
    isFiniteMeasure_of_le ν hac_le
  have hdecomp : ν = ν.singularPart dS(d) + dS(d).withDensity (ν.rnDeriv dS(d)) :=
    @Measure.haveLebesgueDecomposition_add _ _ ν dS(d)
      (Measure.haveLebesgueDecomposition_of_sigmaFinite ν dS(d))
  have htot : ∫ x, g x ∂ν = 1 - inner ℝ (sphereBarycenter d ν) (z : E(d)) := by
    have hin : Integrable (fun x : S(d) ↦ inner ℝ (x : E(d)) (z : E(d))) ν :=
      ((innerSL ℝ (z : E(d))).integrable_comp (integrable_coe_sphere d ν)).congr
        (Eventually.of_forall fun x ↦ real_inner_comm (x : E(d)) (z : E(d)))
    have hcomm : ∫ x, inner ℝ (x : E(d)) (z : E(d)) ∂ν =
        inner ℝ (sphereBarycenter d ν) (z : E(d)) := by
      rw [sphereBarycenter_def, real_inner_comm]
      simpa [real_inner_comm] using
        (innerSL ℝ (z : E(d))).integral_comp_comm (integrable_coe_sphere d ν)
    change ∫ x, (1 - inner ℝ (x : E(d)) (z : E(d))) ∂ν = _
    rw [integral_sub (integrable_const (1 : ℝ)) hin, integral_const, probReal_univ, smul_eq_mul,
      mul_one, hcomm]
  have hsplit : ∫ x, g x ∂ν =
      (∫ x, g x ∂ν.singularPart dS(d)) +
        ∫ x, g x ∂(dS(d).withDensity (ν.rnDeriv dS(d))) := by
    conv_lhs => rw [hdecomp]
    exact integral_add_measure (hg_int _ hfin_sing) (hg_int _ hfin_ac)
  have hac_eq : ∫ x, g x ∂(dS(d).withDensity (ν.rnDeriv dS(d))) =
      ∫ x, g x * sphereAcDensity d ν x ∂dS(d) := by
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ν dS(d))
      (Measure.rnDeriv_lt_top ν dS(d))]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [sphereAcDensity_def, smul_eq_mul, mul_comm])
  have hsing_nn : 0 ≤ ∫ x, g x ∂ν.singularPart dS(d) := integral_nonneg hg_nn
  linarith

private lemma integrable_one_sub_inner_mul_sphereAcDensity (d : ℕ) (ν : Measure S(d))
    [IsFiniteMeasure ν] (z : S(d)) :
    Integrable
      (fun x : S(d) ↦ (1 - inner ℝ (x : E(d)) (z : E(d))) * sphereAcDensity d ν x) dS(d) := by
  have hg_m : AEStronglyMeasurable (fun x : S(d) ↦ 1 - inner ℝ (x : E(d)) (z : E(d))) dS(d) :=
    (continuous_const.sub (continuous_subtype_val.inner continuous_const)).aestronglyMeasurable
  refine ((integrable_sphereAcDensity d ν).const_mul 2).mono'
    (hg_m.mul (measurable_sphereAcDensity d ν).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  have hnn := one_sub_inner_nonneg x z
  have hρ := sphereAcDensity_nonneg d ν x
  rw [Real.norm_of_nonneg (mul_nonneg hnn hρ)]
  have hle : 1 - inner ℝ (x : E(d)) (z : E(d)) ≤ 2 := by
    linarith [(abs_le.mp (abs_inner_le_one_sphere' x z)).1]
  exact mul_le_mul_of_nonneg_right hle hρ

/-- Unconditional entropy lower bound `profileEntropy d m ‖c_ν‖ ≤ (1 / (m - 1)) ∫ ρ_ν^m dS`
for every probability measure `ν` on `S^d`. -/
theorem profileEntropy_le_entropy {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (ν : Measure S(d)) [IsProbabilityMeasure ν] :
    profileEntropy d m ‖sphereBarycenter d ν‖ ≤
      (1 / (m - 1)) * ∫ x, sphereAcDensity d ν x ^ m ∂dS(d) := by
  set s := ‖sphereBarycenter d ν‖
  have hs_nn : 0 ≤ s := norm_nonneg _
  have hs_le : s ≤ 1 := norm_sphereBarycenter_le_one d ν
  have h1m : 0 < 1 - m := sub_pos.mpr hm₁
  have hm1_neg : m - 1 < 0 := sub_neg.mpr hm₁
  have hcoeff : -(1 : ℝ) - m / (1 - m) = 1 / (m - 1) := by
    field_simp [h1m.ne', hm1_neg.ne]; ring
  rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
  · -- Case 1: s = 0
    rw [← hs0, profileEntropy_of_le_zero d m le_rfl]
    have h1 := integral_rpow_sphereAcDensity_le d ν hm₀ hm₁
    have h2 := Real.rpow_le_one (integral_nonneg (sphereAcDensity_nonneg d ν))
      (integral_sphereAcDensity_le_one d ν) hm₀.le
    have hV := Real.rpow_nonneg (TauCeti.roundSphereVolume_pos d).le (1 - m)
    have hint : ∫ x, sphereAcDensity d ν x ^ m ∂dS(d) ≤ TauCeti.roundSphereVolume d ^ (1 - m) :=
      h1.trans (by nlinarith)
    exact mul_le_mul_of_nonpos_left hint (div_nonpos_of_nonneg_of_nonpos zero_le_one hm1_neg.le)
  · rcases lt_or_ge s (sMax d m) with hs_lt | hs_ge
    · -- Case 2: 0 < s < sMax d m
      rw [profileEntropy_of_Ioo_sMax d m hs_pos hs_lt, acProfileEntropy_def]
      set η := etaOfS d m s
      have hη : 1 < η := one_lt_etaOfS hd hm₁ hs_pos hs_lt
      have hs_eq : sFun d m η = s := sFun_etaOfS hd hm₁ hs_pos hs_lt
      let z : S(d) := ⟨s⁻¹ • sphereBarycenter d ν, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
          inv_mul_cancel₀ hs_pos.ne']⟩
      have hcz : inner ℝ (sphereBarycenter d ν) (z : E(d)) = s := by
        change inner ℝ (sphereBarycenter d ν) (s⁻¹ • sphereBarycenter d ν) = s
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        change s⁻¹ * s ^ 2 = s; field_simp [hs_pos.ne']
      set A := Metric.unitSphereArea d
      set I₀ := thetaIntegral0 d (1 / (m - 1)) η
      have hA : 0 < A := Metric.unitSphereArea_pos hd
      have hI₀ : 0 < I₀ := thetaIntegral0_pos d (1 / (m - 1)) hη
      have hZ : 0 < A * I₀ := mul_pos hA hI₀
      let r₀ : S(d) → ℝ := acProfileDensity d m η z
      have hr₀_pow : ∀ x, r₀ x ^ (m - 1) =
          (A * I₀) ^ (1 - m) * ((η - 1) + (1 - inner ℝ (x : E(d)) (z : E(d)))) := fun x ↦ by
        have hpos := eta_sub_inner_pos hη x z
        rw [show r₀ x = (A * I₀)⁻¹ * (η - inner ℝ (x : E(d)) (z : E(d))) ^ (1 / (m - 1)) from rfl,
          Real.mul_rpow (inv_nonneg.mpr hZ.le) (Real.rpow_nonneg hpos.le _),
          Real.inv_rpow hZ.le, ← Real.rpow_neg hZ.le, ← Real.rpow_mul hpos.le,
          one_div_mul_cancel hm1_neg.ne, Real.rpow_one, show -(m - 1) = 1 - m by ring]
        ring
      have hpt : ∀ x : S(d), -(r₀ x ^ m) ≤
          (1 / (m - 1)) * sphereAcDensity d ν x ^ m +
            (m / (1 - m)) * (A * I₀) ^ (1 - m) *
              ((η - 1) * sphereAcDensity d ν x +
                (1 - inner ℝ (x : E(d)) (z : E(d))) * sphereAcDensity d ν x) := fun x ↦ by
        have hy := young_fastDiffusion hm₀ hm₁ (acProfileDensity_pos (m := m) hd hη z x)
          (sphereAcDensity_nonneg d ν x)
        change -(r₀ x ^ m) ≤
          (1 / (m - 1)) * sphereAcDensity d ν x ^ m +
            (m / (1 - m)) * r₀ x ^ (m - 1) * sphereAcDensity d ν x at hy
        rw [hr₀_pow x] at hy; linarith
      obtain ⟨hr₀_nn, hr₀_int1, _⟩ :=
        (isSphereProbDensity_iff d).mp (isSphereProbDensity_acProfileDensity (m := m) hd hη z)
      have hr₀_int : Integrable (fun x : S(d) ↦ r₀ x ^ m) dS(d) :=
        integrable_rpow_of_integrable_nonneg hr₀_nn hr₀_int1 hm₀ hm₁
      have hρm_int := integrable_rpow_sphereAcDensity d ν hm₀ hm₁
      have hlin_int : Integrable (fun x : S(d) ↦
          (η - 1) * sphereAcDensity d ν x +
            (1 - inner ℝ (x : E(d)) (z : E(d))) * sphereAcDensity d ν x) dS(d) :=
        ((integrable_sphereAcDensity d ν).const_mul (η - 1)).add
          (integrable_one_sub_inner_mul_sphereAcDensity d ν z)
      have hint := integral_mono hr₀_int.neg
        ((hρm_int.const_mul _).add (hlin_int.const_mul _)) hpt
      simp only [Pi.neg_apply, Pi.add_apply] at hint
      rw [integral_neg, integral_add (hρm_int.const_mul _) (hlin_int.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_add ((integrable_sphereAcDensity d ν).const_mul (η - 1))
          (integrable_one_sub_inner_mul_sphereAcDensity d ν z),
        integral_const_mul] at hint
      have hlin_le : (η - 1) * (∫ x, sphereAcDensity d ν x ∂dS(d)) +
          ∫ x, (1 - inner ℝ (x : E(d)) (z : E(d))) * sphereAcDensity d ν x ∂dS(d) ≤
          η - s := by
        have h1 := integral_sphereAcDensity_le_one d ν
        have h2 := integral_one_sub_inner_mul_sphereAcDensity_le d ν z
        rw [hcz] at h2
        nlinarith
      have hC_nn : 0 ≤ (m / (1 - m)) * (A * I₀) ^ (1 - m) := by positivity
      have hr₀_eval : ∫ x, r₀ x ^ m ∂dS(d) = (A * I₀) ^ (1 - m) * (η - s) := by
        rw [integral_acProfileDensity_rpow hd hm₁ hη z, hs_eq, Real.mul_rpow hA.le hI₀.le]
      rw [hr₀_eval] at hint
      have hstep : -((A * I₀) ^ (1 - m) * (η - s)) ≤
          1 / (m - 1) * (∫ x, sphereAcDensity d ν x ^ m ∂dS(d)) +
            (m / (1 - m)) * (A * I₀) ^ (1 - m) * (η - s) :=
        hint.trans (add_le_add_right (mul_le_mul_of_nonneg_left hlin_le hC_nn) _)
      rw [hs_eq, show (1 / (m - 1)) * A ^ (1 - m) * I₀ ^ (1 - m) * (η - s) =
          (-(1 : ℝ) - m / (1 - m)) * ((A * I₀) ^ (1 - m) * (η - s)) by
        rw [hcoeff, Real.mul_rpow hA.le hI₀.le]; ring]
      linarith
    · rcases lt_or_eq_of_le hs_le with hs_lt1 | hs1
      · -- Case 3: sMax d m ≤ s < 1 (forces m < 1 - 2 / d)
        have hm : m < 1 - 2 / (d : ℝ) := by
          by_contra hge; push Not at hge
          rw [sMax_of_ge hge] at hs_ge; linarith
        rw [profileEntropy_of_Ico_sMax hd m hs_ge hs_lt1]
        have hs_ge_sBar : sBar d m ≤ s := by rwa [sMax_of_lt hm] at hs_ge
        set α := alphaOfS d m s
        have h1α : 0 < 1 - α := sub_pos.mpr (alphaOfS_lt_one hd hm hs_lt1)
        have h1s : 1 - s = (1 - α) * (1 - sBar d m) := by
          have := one_sub_alphaOfS hd hm (s := s)
          have h1sb : 1 - sBar d m ≠ 0 := (sub_pos.mpr (sBar_lt_one hd hm)).ne'
          field_simp [h1sb] at this; linarith
        let z : S(d) := ⟨s⁻¹ • sphereBarycenter d ν, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
            inv_mul_cancel₀ hs_pos.ne']⟩
        have hcz : inner ℝ (sphereBarycenter d ν) (z : E(d)) = s := by
          change inner ℝ (sphereBarycenter d ν) (s⁻¹ • sphereBarycenter d ν) = s
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          change s⁻¹ * s ^ 2 = s; field_simp [hs_pos.ne']
        set A := Metric.unitSphereArea d
        set I₀ := thetaIntegral0 d (1 / (m - 1)) 1
        have hA : 0 < A := Metric.unitSphereArea_pos hd
        have hI₀ : 0 < I₀ := thetaIntegral0_one_pos hd (by
          rw [lt_div_iff_of_neg hm1_neg]
          linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hd)).mp (by linarith : 2 / (d : ℝ) < 1 - m)])
        have hZ : 0 < A * I₀ := mul_pos hA hI₀
        let r₀ : S(d) → ℝ := fun x ↦ (1 - α) * singRegDensity d m z x
        have hae_ne : ∀ᵐ x ∂dS(d), x ≠ z := by
          have h0 : dS(d) {z} = 0 := by
            have hms := mutuallySingular_dirac_toSphere hd z
            obtain ⟨S, hSm, hSd, hS_dS⟩ := hms
            have hzS : z ∉ S := fun hz ↦ by
              have := Measure.dirac_apply' z hSm
              rw [indicator_of_mem hz, Pi.one_apply] at this
              rw [hSd] at this; exact zero_ne_one this
            exact measure_mono_null (fun x hx ↦ by
              rw [mem_singleton_iff.mp hx]; exact hzS) hS_dS
          rw [ae_iff]
          have hset : {a : S(d) | ¬a ≠ z} = {z} := by ext a; simp
          rw [hset]; exact h0
        have hpt : ∀ᵐ x ∂dS(d), -(r₀ x ^ m) ≤
            (1 / (m - 1)) * sphereAcDensity d ν x ^ m +
              (m / (1 - m)) * (1 - α) ^ (m - 1) * (A * I₀) ^ (1 - m) *
                ((1 - inner ℝ (x : E(d)) (z : E(d))) * sphereAcDensity d ν x) := by
          filter_upwards [hae_ne] with x hxz
          have hsub := one_sub_inner_pos_of_ne hxz
          have hsing_pos : 0 < singRegDensity d m z x := by
            rw [singRegDensity_def, ← thetaIntegral0_def, real_inner_comm]
            exact div_pos (Real.rpow_pos_of_pos hsub _) hZ
          have hr₀_pos : 0 < r₀ x := mul_pos h1α hsing_pos
          have hy := young_fastDiffusion hm₀ hm₁ hr₀_pos (sphereAcDensity_nonneg d ν x)
          have hr₀_pow : r₀ x ^ (m - 1) =
              (1 - α) ^ (m - 1) * (A * I₀) ^ (1 - m) * (1 - inner ℝ (x : E(d)) (z : E(d))) := by
            dsimp only [r₀]
            rw [Real.mul_rpow h1α.le hsing_pos.le, singRegDensity_def, ← thetaIntegral0_def,
              real_inner_comm (x : E(d)) (z : E(d)),
              Real.div_rpow (Real.rpow_nonneg hsub.le _) hZ.le,
              ← Real.rpow_mul hsub.le, one_div_mul_cancel hm1_neg.ne, Real.rpow_one,
              div_eq_mul_inv, ← Real.rpow_neg hZ.le, show -(m - 1) = 1 - m by ring]
            ring
          rw [hr₀_pow] at hy; linarith
        obtain ⟨hsing_nn, hsing_int, _⟩ :=
          (isSphereProbDensity_iff d).mp (isSphereProbDensity_singRegDensity hd hm z)
        have hr₀_int : Integrable (fun x : S(d) ↦ r₀ x ^ m) dS(d) :=
          integrable_rpow_of_integrable_nonneg
            (hsing_nn.mono fun x hx ↦ mul_nonneg h1α.le hx)
            (hsing_int.const_mul (1 - α)) hm₀ hm₁
        have hρm_int := integrable_rpow_sphereAcDensity d ν hm₀ hm₁
        have hlin_int := integrable_one_sub_inner_mul_sphereAcDensity d ν z
        have hint := integral_mono_ae hr₀_int.neg
          ((hρm_int.const_mul _).add (hlin_int.const_mul _)) hpt
        simp only [Pi.neg_apply, Pi.add_apply] at hint
        rw [integral_neg, integral_add (hρm_int.const_mul _) (hlin_int.const_mul _),
          integral_const_mul, integral_const_mul] at hint
        have hr₀_eval : ∫ x, r₀ x ^ m ∂dS(d) =
            (1 - α) ^ m * (A * I₀) ^ (1 - m) * (1 - sBar d m) := by
          have hcon : (fun x : S(d) ↦ r₀ x ^ m) =ᵐ[dS(d)]
              fun x : S(d) ↦ (1 - α) ^ m * singRegDensity d m z x ^ m :=
            hsing_nn.mono fun x hx ↦ Real.mul_rpow h1α.le hx
          rw [integral_congr_ae hcon, integral_const_mul,
            integral_singRegDensity_rpow hd hm z, ← thetaIntegral0_def]; ring
        have hlin_le : ∫ x, (1 - inner ℝ (x : E(d)) (z : E(d))) *
            sphereAcDensity d ν x ∂dS(d) ≤ (1 - α) * (1 - sBar d m) := by
          have h := integral_one_sub_inner_mul_sphereAcDensity_le d ν z
          rw [hcz, h1s] at h; exact h
        have hC_nn : 0 ≤ (m / (1 - m)) * (1 - α) ^ (m - 1) * (A * I₀) ^ (1 - m) := by positivity
        rw [hr₀_eval] at hint
        have hstep : -((1 - α) ^ m * (A * I₀) ^ (1 - m) * (1 - sBar d m)) ≤
            1 / (m - 1) * (∫ x, sphereAcDensity d ν x ^ m ∂dS(d)) +
              (m / (1 - m)) * (1 - α) ^ (m - 1) * (A * I₀) ^ (1 - m) *
                ((1 - α) * (1 - sBar d m)) :=
          hint.trans (add_le_add_right (mul_le_mul_of_nonneg_left hlin_le hC_nn) _)
        have hαm : (1 - α) ^ (m - 1) * (1 - α) = (1 - α) ^ m := by
          rw [← Real.rpow_add_one h1α.ne', sub_add_cancel]
        rw [show (1 / (m - 1)) * (1 - α) ^ m * (A ^ (1 - m) * I₀ ^ (1 - m) * (1 - sBar d m)) =
            (-(1 : ℝ) - m / (1 - m)) * ((1 - α) ^ m * (A * I₀) ^ (1 - m) * (1 - sBar d m)) by
          rw [hcoeff, Real.mul_rpow hA.le hI₀.le]; ring]
        have hterm : (m / (1 - m)) * (1 - α) ^ (m - 1) * (A * I₀) ^ (1 - m) *
            ((1 - α) * (1 - sBar d m)) =
            (m / (1 - m)) * ((1 - α) ^ m * (A * I₀) ^ (1 - m) * (1 - sBar d m)) := by
          rw [← hαm]; ring
        rw [hterm] at hstep; linarith
      · -- Case 4: s = 1 (Dirac mass)
        rw [hs1, profileEntropy_of_one_le hd m le_rfl]
        obtain ⟨x₀, rfl⟩ := (norm_sphereBarycenter_eq_one_iff_exists_dirac d ν).mp hs1
        have hae : (fun x ↦ sphereAcDensity d (Measure.dirac x₀) x ^ m) =ᵐ[dS(d)] 0 :=
          (sphereAcDensity_dirac_ae_eq_zero hd x₀).mono fun _ hx ↦ by
            dsimp only; rw [hx, Pi.zero_apply, Real.zero_rpow hm₀.ne']
        rw [integral_congr_ae hae, Pi.zero_def, integral_zero, mul_zero]

/-- Unconditional lower bound `profileEnergy d m κ ‖c_ν‖ ≤ E[ν]` for every probability measure
`ν` on `S^d` (`d ≥ 1`, `0 < m < 1`, any `κ : ℝ`). -/
theorem profileEnergy_le_sphereFastDiffusionEnergy {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (κ : ℝ)
    (hm₀ : 0 < m) (hm₁ : m < 1) (ν : Measure S(d)) [IsProbabilityMeasure ν] :
    profileEnergy d m κ ‖sphereBarycenter d ν‖ ≤ sphereFastDiffusionEnergy d m κ ν := by
  rw [profileEnergy_def, sphereFastDiffusionEnergy_eq_barycenter_form]
  have h := profileEntropy_le_entropy hd hm₀ hm₁ ν
  linarith

end YoungDuality

/-! ### Exact 1-D derivatives and continuity of `profileEnergy` on `[0, 1]` -/

section ProfileCalculus

private lemma thetaIntegral0_add_one_eq (d : ℕ) (p : ℝ) {η : ℝ} (hη : 1 < η) :
    thetaIntegral0 d (p + 1) η = η * thetaIntegral0 d p η - thetaIntegral1 d p η := by
  have hii0 : IntervalIntegrable
      (fun θ ↦ (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1)) volume 0 Real.pi :=
    (((continuous_const.sub Real.continuous_cos).rpow_const fun θ ↦
      Or.inl (by linarith [Real.cos_le_one θ] : η - Real.cos θ ≠ 0)).mul
      (by fun_prop)).intervalIntegrable 0 Real.pi
  have hii1 : IntervalIntegrable
      (fun θ ↦ (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) * Real.cos θ) volume 0 Real.pi :=
    ((((continuous_const.sub Real.continuous_cos).rpow_const fun θ ↦
      Or.inl (by linarith [Real.cos_le_one θ] : η - Real.cos θ ≠ 0)).mul
      (by fun_prop)).mul Real.continuous_cos).intervalIntegrable 0 Real.pi
  rw [thetaIntegral0_def, thetaIntegral0_def, thetaIntegral1_def,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hii0.const_mul η) hii1]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [Real.rpow_add_one (by linarith [Real.cos_le_one θ] : η - Real.cos θ ≠ 0)]; ring

/-- Exact derivative of `η ↦ acProfileEntropy d m η` for `d ≥ 1`, `0 < m < 1`, `η > 1`. -/
theorem hasDerivAt_acProfileEntropy {d : ℕ} (hd : 1 ≤ d) {m η : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1)
    (hη : 1 < η) :
    HasDerivAt (acProfileEntropy d m) ((sFun d m η / HFun d m η) * deriv (sFun d m) η) η := by
  set p := 1 / (m - 1)
  set A := Metric.unitSphereArea d
  set I₀ := thetaIntegral0 d p η
  set I₁ := thetaIntegral1 d p η
  set I₀' := p * thetaIntegral0 d (p - 1) η
  set I₁' := p * thetaIntegral1 d (p - 1) η
  have hA : 0 < A := Metric.unitSphereArea_pos hd
  have hI₀ : 0 < I₀ := thetaIntegral0_pos d p hη
  have hm1 : m - 1 ≠ 0 := by linarith
  have h1m : 1 - m ≠ 0 := by linarith
  have hN1 : HasDerivAt (thetaIntegral0 d (p + 1)) ((p + 1) * I₀) η := by
    simpa only [add_sub_cancel_right] using hasDerivAt_thetaIntegral0 d (p + 1) hη
  have hN2 : HasDerivAt (fun t : ℝ ↦ t * thetaIntegral0 d p t - thetaIntegral1 d p t)
      (1 * I₀ + η * I₀' - I₁') η :=
    ((hasDerivAt_id η).mul (hasDerivAt_thetaIntegral0 d p hη)).sub
      (hasDerivAt_thetaIntegral1 d p hη)
  have hN_eq : thetaIntegral0 d (p + 1) =ᶠ[𝓝 η]
      fun t : ℝ ↦ t * thetaIntegral0 d p t - thetaIntegral1 d p t := by
    filter_upwards [Ioi_mem_nhds hη] with t ht using thetaIntegral0_add_one_eq d p ht
  have hid : 1 * I₀ + η * I₀' - I₁' = (p + 1) * I₀ :=
    hN2.unique (hN1.congr_of_eventuallyEq hN_eq.symm)
  have hI₀_pow : HasDerivAt (fun t : ℝ ↦ thetaIntegral0 d p t ^ (-m))
      ((-m) * I₀ ^ (-m - 1) * I₀') η :=
    (Real.hasDerivAt_rpow_const (p := -m) (Or.inl hI₀.ne')).comp η
      (hasDerivAt_thetaIntegral0 d p hη)
  have hprod : HasDerivAt
      (fun t : ℝ ↦ ((1 / (m - 1)) * A ^ (1 - m)) *
        (thetaIntegral0 d p t ^ (-m) * thetaIntegral0 d (p + 1) t))
      (((1 / (m - 1)) * A ^ (1 - m)) *
        ((-m) * I₀ ^ (-m - 1) * I₀' * thetaIntegral0 d (p + 1) η +
          I₀ ^ (-m) * ((p + 1) * I₀))) η :=
    (hI₀_pow.mul hN1).const_mul _
  have hcongr : acProfileEntropy d m =ᶠ[𝓝 η]
      fun t : ℝ ↦ ((1 / (m - 1)) * A ^ (1 - m)) *
        (thetaIntegral0 d p t ^ (-m) * thetaIntegral0 d (p + 1) t) := by
    filter_upwards [Ioi_mem_nhds hη] with t ht
    have hIt : 0 < thetaIntegral0 d p t := thetaIntegral0_pos d p ht
    rw [acProfileEntropy_def, thetaIntegral0_add_one_eq d p ht, sFun_def,
      show t * thetaIntegral0 d p t - thetaIntegral1 d p t =
        thetaIntegral0 d p t * (t - thetaIntegral1 d p t / thetaIntegral0 d p t) by
          field_simp [hIt.ne'],
      show thetaIntegral0 d p t ^ (-m) * (thetaIntegral0 d p t *
        (t - thetaIntegral1 d p t / thetaIntegral0 d p t)) =
        (thetaIntegral0 d p t ^ (-m) * thetaIntegral0 d p t) *
        (t - thetaIntegral1 d p t / thetaIntegral0 d p t) by ring,
      ← Real.rpow_add_one hIt.ne', show -m + 1 = 1 - m by ring]
    ring
  refine (hprod.congr_of_eventuallyEq hcongr).congr_deriv ?_
  rw [(hasDerivAt_sFun d m hη).deriv, thetaIntegral0_add_one_eq d p hη]
  have hpow1 : I₀ ^ (-m - 1) = I₀ ^ (1 - m) / I₀ ^ 2 := by
    rw [eq_div_iff (sq_pos_of_pos hI₀).ne', ← Real.rpow_natCast I₀ 2, ← Real.rpow_add hI₀]
    congr 1; push_cast; ring
  have hpow2 : I₀ ^ (-m) = I₀ ^ (1 - m) / I₀ := by
    rw [eq_div_iff hI₀.ne', ← Real.rpow_add_one hI₀.ne']; congr 1; ring
  have hratio : sFun d m η / HFun d m η = (m / (1 - m)) * A ^ (1 - m) * I₀ ^ (1 - m) := by
    have hI₁_pos : 0 < I₁ :=
      thetaIntegral1_pos d (div_neg_of_pos_of_neg one_pos (sub_neg.mpr hm₁)) hη
    rw [sFun_def, HFun_def]
    change I₁ / I₀ / ((1 - m) / m * A ^ (m - 1) * I₁ * I₀ ^ (m - 2)) = _
    rw [show A ^ (m - 1) = (A ^ (1 - m))⁻¹ by rw [← Real.rpow_neg hA.le]; congr 1; ring,
      show I₀ ^ (m - 2) = (I₀ ^ (1 - m))⁻¹ / I₀ by
        rw [← Real.rpow_neg hI₀.le, eq_div_iff hI₀.ne', ← Real.rpow_add_one hI₀.ne']; congr 1; ring]
    field_simp [hI₀.ne', hI₁_pos.ne', hm₀.ne', h1m,
      (Real.rpow_pos_of_pos hA (1 - m)).ne', (Real.rpow_pos_of_pos hI₀ (1 - m)).ne']
  rw [hratio, hpow1, hpow2]
  have hlin : η * I₀' - I₁' = p * I₀ := by linarith
  have hpm : p + 1 = m / (m - 1) := by dsimp only [p]; field_simp [hm1]; ring
  change (1 / (m - 1) * A ^ (1 - m)) *
      (-m * (I₀ ^ (1 - m) / I₀ ^ 2) * I₀' * (η * I₀ - I₁) +
        I₀ ^ (1 - m) / I₀ * ((p + 1) * I₀)) =
      (m / (1 - m) * A ^ (1 - m) * I₀ ^ (1 - m)) *
        ((I₁' * I₀ - I₁ * I₀') / I₀ ^ 2)
  have hnum : -m * I₀' * (η * I₀ - I₁) + (p + 1) * I₀ ^ 2 = -m * (I₁' * I₀ - I₁ * I₀') := by
    have h1 : (p + 1) * I₀ = m * (p * I₀) := by
      rw [hpm]; dsimp only [p]; field_simp [hm1]
    have h2 : (p + 1) * I₀ ^ 2 = m * (η * I₀' - I₁') * I₀ := by
      rw [sq, ← mul_assoc, h1, ← hlin]
    linarith
  field_simp [hI₀.ne', hm1, h1m]
  nlinarith [hnum]

/-- Exact 1-D derivative of `profileEnergy d m κ` on `(0, sMax d m)`. -/
theorem hasDerivAt_profileEnergy_Ioo_sMax {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (κ : ℝ) {s : ℝ}
    (hm₀ : 0 < m) (hm₁ : m < 1) (hs₀ : 0 < s) (hs : s < sMax d m) :
    HasDerivAt (profileEnergy d m κ) (s * ((HFun d m (etaOfS d m s))⁻¹ - κ)) s := by
  have hη : 1 < etaOfS d m s := one_lt_etaOfS hd hm₁ hs₀ hs
  have hcomp : HasDerivAt (fun t ↦ acProfileEntropy d m (etaOfS d m t))
      (((sFun d m (etaOfS d m s) / HFun d m (etaOfS d m s)) *
        deriv (sFun d m) (etaOfS d m s)) * (deriv (sFun d m) (etaOfS d m s))⁻¹) s :=
    (hasDerivAt_acProfileEntropy hd hm₀ hm₁ hη).comp s (hasDerivAt_etaOfS hd hm₁ hs₀ hs)
  have hquad : HasDerivAt (fun t : ℝ ↦ (κ / 2) * (1 - t ^ 2)) (-(κ * s)) s := by
    have h1 := (((hasDerivAt_id s).pow 2).const_sub (1 : ℝ)).const_mul (κ / 2)
    exact h1.congr_deriv (by simp; ring)
  have hsum := hcomp.add hquad
  have hcongr : profileEnergy d m κ =ᶠ[𝓝 s]
      fun t : ℝ ↦ acProfileEntropy d m (etaOfS d m t) + (κ / 2) * (1 - t ^ 2) := by
    filter_upwards [Ioo_mem_nhds hs₀ hs] with t ht
    rw [profileEnergy_def, profileEntropy_of_Ioo_sMax d m ht.1 ht.2]
  refine (hsum.congr_of_eventuallyEq hcongr).congr_deriv ?_
  rw [mul_assoc, mul_inv_cancel₀ (deriv_sFun_neg d hm₁ hη).ne, mul_one,
    sFun_etaOfS hd hm₁ hs₀ hs, div_eq_mul_inv]
  ring

/-- Exact 1-D derivative of `profileEnergy d m κ` on `(sBar d m, 1)` when `m < 1 - 2 / d`. -/
theorem hasDerivAt_profileEnergy_Ioo_sBar {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (κ : ℝ) {s : ℝ}
    (hm₀ : 0 < m) (hm : m < 1 - 2 / (d : ℝ)) (hs₀ : sBar d m < s) (hs₁ : s < 1) :
    HasDerivAt (profileEnergy d m κ)
      ((1 - alphaOfS d m s) ^ (m - 1) * kappa2 d m * sBar d m - κ * s) s := by
  have hm₁ : m < 1 := by
    linarith [div_pos two_pos (Nat.cast_pos.mpr hd : (0 : ℝ) < d)]
  have h1sb : 0 < 1 - sBar d m := sub_pos.mpr (sBar_lt_one hd hm)
  have h1α : 0 < 1 - alphaOfS d m s := sub_pos.mpr (alphaOfS_lt_one hd hm hs₁)
  set C := Metric.unitSphereArea d ^ (1 - m) *
    thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m) * (1 - sBar d m)
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - alphaOfS d m t) (-(1 / (1 - sBar d m))) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) / (1 - sBar d m)) (-(1 / (1 - sBar d m))) s := by
      have h := ((hasDerivAt_id s).const_sub (1 : ℝ)).div_const (1 - sBar d m)
      exact h.congr_deriv (by ring)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ one_sub_alphaOfS hd hm)
  have hpow : HasDerivAt (fun t : ℝ ↦ (1 - alphaOfS d m t) ^ m)
      (m * (1 - alphaOfS d m s) ^ (m - 1) * (-(1 / (1 - sBar d m)))) s :=
    (hlin.rpow_const (p := m) (Or.inl h1α.ne')).congr_deriv (by ring)
  have hent : HasDerivAt (fun t : ℝ ↦ (1 / (m - 1)) * (1 - alphaOfS d m t) ^ m * C)
      ((1 / (m - 1)) * (m * (1 - alphaOfS d m s) ^ (m - 1) * (-(1 / (1 - sBar d m)))) * C) s :=
    (hpow.const_mul (1 / (m - 1))).mul_const C
  have hquad : HasDerivAt (fun t : ℝ ↦ (κ / 2) * (1 - t ^ 2)) (-(κ * s)) s := by
    have h1 := (((hasDerivAt_id s).pow 2).const_sub (1 : ℝ)).const_mul (κ / 2)
    exact h1.congr_deriv (by simp; ring)
  have hcongr : profileEnergy d m κ =ᶠ[𝓝 s]
      fun t : ℝ ↦ (1 / (m - 1)) * (1 - alphaOfS d m t) ^ m * C + (κ / 2) * (1 - t ^ 2) := by
    filter_upwards [Ioo_mem_nhds hs₀ hs₁] with t ht
    rw [profileEnergy_def,
      profileEntropy_of_Ico_sMax hd m (by rw [sMax_of_lt hm]; exact ht.1.le) ht.2]
  refine ((hent.add hquad).congr_of_eventuallyEq hcongr).congr_deriv ?_
  have hk2 := kappa2_mul_sBar hd hm₀ hm
  have hm1 : m - 1 ≠ 0 := by linarith
  have h1m : 1 - m ≠ 0 := by linarith
  rw [mul_assoc ((1 - alphaOfS d m s) ^ (m - 1)), hk2]
  dsimp only [C]; field_simp [hm1, h1m, h1sb.ne']; ring

/-- Limit `acProfileEntropy d m η → (1 / (m - 1)) * |S^d|^{1 - m}` as `η → +∞`. -/
private lemma tendsto_acProfileEntropy_atTop {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm₁ : m < 1) :
    Tendsto (acProfileEntropy d m) atTop
      (𝓝 ((1 / (m - 1)) * TauCeti.roundSphereVolume d ^ (1 - m))) := by
  have hm1 : m - 1 ≠ 0 := by linarith
  have h1m : 1 - m ≠ 0 := by linarith
  have hrew : ∀ᶠ η : ℝ in atTop,
      acProfileEntropy d m η =
        (1 / m) * (-(HFun d m η)⁻¹ * sFun d m η * η) * (1 - sFun d m η / η) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with η hη
    have hη0 : 0 < η := by linarith
    have hA : 0 < Metric.unitSphereArea d := Metric.unitSphereArea_pos hd
    have hI₀ : 0 < thetaIntegral0 d (1 / (m - 1)) η := thetaIntegral0_pos d _ hη
    have hI₁ : 0 < thetaIntegral1 d (1 / (m - 1)) η :=
      thetaIntegral1_pos d (div_neg_of_pos_of_neg one_pos (sub_neg.mpr hm₁)) hη
    have hratio : sFun d m η / HFun d m η =
        (m / (1 - m)) * Metric.unitSphereArea d ^ (1 - m) *
          thetaIntegral0 d (1 / (m - 1)) η ^ (1 - m) := by
      rw [sFun_def, HFun_def,
        show Metric.unitSphereArea d ^ (m - 1) = (Metric.unitSphereArea d ^ (1 - m))⁻¹ by
          rw [← Real.rpow_neg hA.le]; congr 1; ring,
        show thetaIntegral0 d (1 / (m - 1)) η ^ (m - 2) =
            (thetaIntegral0 d (1 / (m - 1)) η ^ (1 - m))⁻¹ / thetaIntegral0 d (1 / (m - 1)) η by
          rw [← Real.rpow_neg hI₀.le, eq_div_iff hI₀.ne', ← Real.rpow_add_one hI₀.ne']
          congr 1; ring]
      field_simp [hI₀.ne', hI₁.ne', hm₀.ne', h1m,
        (Real.rpow_pos_of_pos hA (1 - m)).ne', (Real.rpow_pos_of_pos hI₀ (1 - m)).ne']
    rw [acProfileEntropy_def,
      show -(HFun d m η)⁻¹ * sFun d m η * η = -(sFun d m η / HFun d m η) * η by ring, hratio]
    field_simp [hη0.ne', hm₀.ne', hm1, h1m]; ring
  refine (tendsto_congr' hrew).mpr ?_
  have h1 : Tendsto (fun η : ℝ ↦ (1 / m) * (-(HFun d m η)⁻¹ * sFun d m η * η)) atTop
      (𝓝 ((1 / m) * lambdaUni d m)) :=
    (tendsto_lambda_atTop hd hm₀ hm₁).const_mul (1 / m)
  have h2 : Tendsto (fun η : ℝ ↦ 1 - sFun d m η / η) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub ((tendsto_sFun_atTop hd hm₁).div_atTop tendsto_id)
  have hmul := h1.mul h2
  rwa [sub_zero, mul_one, lambdaUni_def,
    show 1 / m * (m / (m - 1) * TauCeti.roundSphereVolume d ^ (1 - m)) =
      1 / (m - 1) * TauCeti.roundSphereVolume d ^ (1 - m) by field_simp [hm₀.ne']] at hmul

/-- Vanishing of `acProfileEntropy d m η → 0` as `η ↘ 1` in the singular regime `1 - 2 / d ≤ m`. -/
private lemma tendsto_acProfileEntropy_nhdsGT_one_zero {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m)
    (hm₁ : m < 1) (hm_ge : 1 - 2 / (d : ℝ) ≤ m) :
    Tendsto (acProfileEntropy d m) (𝓝[>] 1) (𝓝 0) := by
  set p := 1 / (m - 1)
  set A := Metric.unitSphereArea d
  have hA : 0 < A := Metric.unitSphereArea_pos hd
  have h1m : 0 < 1 - m := sub_pos.mpr hm₁
  have hm1_neg : m - 1 < 0 := sub_neg.mpr hm₁
  have hpm_neg : p + 1 < 0 := by
    rw [show p + 1 = m / (m - 1) by dsimp only [p]; field_simp [hm1_neg.ne]; ring]
    exact div_neg_of_pos_of_neg hm₀ hm1_neg
  have hrew : ∀ᶠ η : ℝ in 𝓝[>] 1,
      acProfileEntropy d m η =
        ((1 / (m - 1)) * A ^ (1 - m)) *
          (thetaIntegral0 d p η ^ (-m) * thetaIntegral0 d (p + 1) η) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hη1 : 1 < η := mem_Ioi.mp hη
    have hI₀ : 0 < thetaIntegral0 d p η := thetaIntegral0_pos d p hη1
    rw [acProfileEntropy_def, thetaIntegral0_add_one_eq d p hη1, sFun_def,
      show η * thetaIntegral0 d p η - thetaIntegral1 d p η =
        thetaIntegral0 d p η * (η - thetaIntegral1 d p η / thetaIntegral0 d p η) by
          field_simp [hI₀.ne'],
      show thetaIntegral0 d p η ^ (-m) * (thetaIntegral0 d p η *
        (η - thetaIntegral1 d p η / thetaIntegral0 d p η)) =
        (thetaIntegral0 d p η ^ (-m) * thetaIntegral0 d p η) *
        (η - thetaIntegral1 d p η / thetaIntegral0 d p η) by ring,
      ← Real.rpow_add_one hI₀.ne', show -m + 1 = 1 - m by ring]
    ring
  refine (tendsto_congr' hrew).mpr ?_
  suffices hcore : Tendsto (fun η : ℝ ↦ thetaIntegral0 d p η ^ (-m) * thetaIntegral0 d (p + 1) η)
      (𝓝[>] 1) (𝓝 0) by
    simpa only [mul_zero] using hcore.const_mul ((1 / (m - 1)) * A ^ (1 - m))
  rw [Metric.tendsto_nhds]; intro ε hε
  set δ := min (Real.pi / 2) ((ε / 2) ^ (1 / (1 - m)) / 2)
  have hδ0 : 0 < δ :=
    lt_min (half_pos Real.pi_pos) (half_pos (Real.rpow_pos_of_pos (half_pos hε) _))
  have hδpi : δ < Real.pi := (min_le_left _ _).trans_lt (half_lt_self Real.pi_pos)
  have hδ_pow : δ ^ (1 - m) < ε / 2 := by
    have hle : δ < (ε / 2) ^ (1 / (1 - m)) :=
      (min_le_right _ _).trans_lt (half_lt_self (Real.rpow_pos_of_pos (half_pos hε) _))
    calc δ ^ (1 - m) < ((ε / 2) ^ (1 / (1 - m))) ^ (1 - m) :=
          Real.rpow_lt_rpow hδ0.le hle h1m
      _ = ε / 2 := by
          rw [← Real.rpow_mul (half_pos hε).le, one_div_mul_cancel h1m.ne', Real.rpow_one]
  have h1c_δ : 0 < 1 - Real.cos δ := by
    have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 hδpi
    rcases (Real.cos_le_one δ).lt_or_eq with h | h
    · linarith
    · have := Real.sin_sq_add_cos_sq δ; rw [h, one_pow] at this
      exact absurd (sq_eq_zero_iff.mp (by linarith)) hsin.ne'
  set Cδ := (1 - Real.cos δ) ^ (p + 1) * Real.pi
  have hI₀_neg : Tendsto (fun η : ℝ ↦ thetaIntegral0 d p η ^ (-m)) (𝓝[>] 1) (𝓝 0) :=
    (tendsto_rpow_neg_atTop hm₀).comp (tendsto_thetaIntegral0_nhdsGT_one_atTop hd hm₁ hm_ge)
  have htail_ev : ∀ᶠ η : ℝ in 𝓝[>] 1, thetaIntegral0 d p η ^ (-m) * Cδ < ε / 2 := by
    have h := hI₀_neg.const_mul Cδ
    rw [mul_zero] at h
    exact (h.eventually (Iio_mem_nhds (half_pos hε))).mono fun η hη ↦ by linarith
  filter_upwards [self_mem_nhdsWithin, htail_ev] with η hη htail
  have hη1 : 1 < η := mem_Ioi.mp hη
  have hI₀ : 0 < thetaIntegral0 d p η := thetaIntegral0_pos d p hη1
  have hval_nn : 0 ≤ thetaIntegral0 d p η ^ (-m) * thetaIntegral0 d (p + 1) η :=
    mul_nonneg (Real.rpow_nonneg hI₀.le _) (thetaIntegral0_pos d (p + 1) hη1).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hval_nn]
  have hcont_p1 : Continuous fun θ : ℝ ↦ (η - Real.cos θ) ^ (p + 1) * Real.sin θ ^ (d - 1) :=
    ((continuous_const.sub Real.continuous_cos).rpow_const fun θ ↦
      Or.inl (by linarith [Real.cos_le_one θ] : η - Real.cos θ ≠ 0)).mul (by fun_prop)
  have hcont_p : Continuous fun θ : ℝ ↦ (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) :=
    ((continuous_const.sub Real.continuous_cos).rpow_const fun θ ↦
      Or.inl (by linarith [Real.cos_le_one θ] : η - Real.cos θ ≠ 0)).mul (by fun_prop)
  have hcont_s : Continuous fun θ : ℝ ↦ Real.sin θ ^ (d - 1) := by fun_prop
  rw [thetaIntegral0_def d (p + 1) η, ← intervalIntegral.integral_add_adjacent_intervals
    (hcont_p1.intervalIntegrable 0 δ) (hcont_p1.intervalIntegrable δ Real.pi), mul_add]
  -- Bound on [0, δ] via Young's inequality with t = δ⁻¹
  have hcap : thetaIntegral0 d p η ^ (-m) *
      ∫ θ in (0 : ℝ)..δ, (η - Real.cos θ) ^ (p + 1) * Real.sin θ ^ (d - 1) ≤ δ ^ (1 - m) := by
    have hpt : ∀ θ ∈ Icc (0 : ℝ) δ,
        thetaIntegral0 d p η ^ (-m) * ((η - Real.cos θ) ^ (p + 1) * Real.sin θ ^ (d - 1)) ≤
          m * δ ^ (1 - m) * ((thetaIntegral0 d p η)⁻¹ * ((η - Real.cos θ) ^ p *
            Real.sin θ ^ (d - 1))) + (1 - m) * δ ^ (-m) * Real.sin θ ^ (d - 1) := fun θ hθ ↦ by
      have hsin_nn : 0 ≤ Real.sin θ ^ (d - 1) :=
        pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans hδpi.le⟩) _
      have hηc : 0 < η - Real.cos θ := by linarith [Real.cos_le_one θ]
      set r := (thetaIntegral0 d p η)⁻¹ * (η - Real.cos θ) ^ p
      have hr : 0 ≤ r := mul_nonneg (inv_nonneg.mpr hI₀.le) (Real.rpow_nonneg hηc.le _)
      have hrm : r ^ m = thetaIntegral0 d p η ^ (-m) * (η - Real.cos θ) ^ (p + 1) := by
        dsimp only [r]
        rw [Real.mul_rpow (inv_nonneg.mpr hI₀.le) (Real.rpow_nonneg hηc.le _),
          Real.inv_rpow hI₀.le, ← Real.rpow_neg hI₀.le, ← Real.rpow_mul hηc.le,
          show p * m = p + 1 by dsimp only [p]; field_simp [hm1_neg.ne]; ring]
      have hmul := mul_le_mul_of_nonneg_right
        (Real.geom_mean_le_arith_mean2_weighted h1m.le hm₀.le zero_le_one
          (mul_nonneg hδ0.le hr) (by ring)) (Real.rpow_nonneg hδ0.le (-m))
      rw [Real.one_rpow, one_mul, mul_one, Real.mul_rpow hδ0.le hr,
        show δ ^ m * r ^ m * δ ^ (-m) = (δ ^ m * δ ^ (-m)) * r ^ m by ring,
        ← Real.rpow_add hδ0, add_neg_cancel, Real.rpow_zero, one_mul, add_mul,
        show m * (δ * r) * δ ^ (-m) = m * (δ * δ ^ (-m)) * r by ring,
        show δ * δ ^ (-m) = δ ^ (1 - m) by
          rw [mul_comm, ← Real.rpow_add_one hδ0.ne', show -m + 1 = 1 - m by ring], hrm] at hmul
      have hsin_mul := mul_le_mul_of_nonneg_right hmul hsin_nn
      calc thetaIntegral0 d p η ^ (-m) * ((η - Real.cos θ) ^ (p + 1) * Real.sin θ ^ (d - 1))
          = (thetaIntegral0 d p η ^ (-m) * (η - Real.cos θ) ^ (p + 1)) * Real.sin θ ^ (d - 1) := by
            ring
        _ ≤ ((1 - m) * δ ^ (-m) + m * δ ^ (1 - m) * r) * Real.sin θ ^ (d - 1) := hsin_mul
        _ = m * δ ^ (1 - m) * ((thetaIntegral0 d p η)⁻¹ * ((η - Real.cos θ) ^ p *
              Real.sin θ ^ (d - 1))) + (1 - m) * δ ^ (-m) * Real.sin θ ^ (d - 1) := by
            dsimp only [r]; ring
    have hmono := intervalIntegral.integral_mono_on hδ0.le
      ((hcont_p1.intervalIntegrable (μ := volume) 0 δ).const_mul _)
      ((((hcont_p.intervalIntegrable (μ := volume) 0 δ).const_mul _).const_mul _).add
        ((hcont_s.intervalIntegrable (μ := volume) 0 δ).const_mul _))
      hpt
    rw [intervalIntegral.integral_add
        (((hcont_p.intervalIntegrable (μ := volume) 0 δ).const_mul _).const_mul _)
        ((hcont_s.intervalIntegrable (μ := volume) 0 δ).const_mul _)] at hmono
    simp only [intervalIntegral.integral_const_mul] at hmono
    have hint_le1 : (thetaIntegral0 d p η)⁻¹ *
        ∫ θ in (0 : ℝ)..δ, (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) ≤ 1 := by
      have hsub_le : ∫ θ in (0 : ℝ)..δ, (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) ≤
          thetaIntegral0 d p η := by
        rw [thetaIntegral0_def, ← intervalIntegral.integral_add_adjacent_intervals
          (hcont_p.intervalIntegrable 0 δ) (hcont_p.intervalIntegrable δ Real.pi)]
        have hnn : 0 ≤ ∫ θ in δ..Real.pi, (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1) :=
          intervalIntegral.integral_nonneg hδpi.le fun θ hθ ↦
            mul_nonneg (Real.rpow_nonneg (by linarith [Real.cos_le_one θ]) _)
              (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hδ0.le.trans hθ.1, hθ.2⟩) _)
        linarith
      exact (mul_le_mul_of_nonneg_left hsub_le (inv_nonneg.mpr hI₀.le)).trans_eq
        (inv_mul_cancel₀ hI₀.ne')
    have hsin_le : ∫ θ in (0 : ℝ)..δ, Real.sin θ ^ (d - 1) ≤ δ := by
      calc ∫ θ in (0 : ℝ)..δ, Real.sin θ ^ (d - 1)
          ≤ ∫ _ in (0 : ℝ)..δ, (1 : ℝ) := intervalIntegral.integral_mono_on hδ0.le
              (hcont_s.intervalIntegrable 0 δ)
              intervalIntegrable_const fun θ hθ ↦ pow_le_one₀
                (Real.sin_nonneg_of_mem_Icc ⟨hθ.1, hθ.2.trans hδpi.le⟩) (Real.sin_le_one θ)
        _ = δ := by simp
    have hstep1 : m * δ ^ (1 - m) * ((thetaIntegral0 d p η)⁻¹ *
          ∫ θ in (0 : ℝ)..δ, (η - Real.cos θ) ^ p * Real.sin θ ^ (d - 1)) ≤ m * δ ^ (1 - m) :=
      (mul_le_mul_of_nonneg_left hint_le1
        (mul_nonneg hm₀.le (Real.rpow_nonneg hδ0.le _))).trans_eq (mul_one _)
    have hstep2 : (1 - m) * δ ^ (-m) * ∫ θ in (0 : ℝ)..δ, Real.sin θ ^ (d - 1) ≤
        (1 - m) * δ ^ (1 - m) := by
      have h := mul_le_mul_of_nonneg_left hsin_le (mul_nonneg h1m.le (Real.rpow_nonneg hδ0.le (-m)))
      exact h.trans_eq (by
        rw [mul_assoc, ← Real.rpow_add_one hδ0.ne', show -m + 1 = 1 - m by ring])
    linarith
  -- Bound on [δ, π] via uniform upper bound Cδ
  have htail_le : thetaIntegral0 d p η ^ (-m) *
      ∫ θ in δ..Real.pi, (η - Real.cos θ) ^ (p + 1) * Real.sin θ ^ (d - 1) ≤
      thetaIntegral0 d p η ^ (-m) * Cδ := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hI₀.le _)
    calc ∫ θ in δ..Real.pi, (η - Real.cos θ) ^ (p + 1) * Real.sin θ ^ (d - 1)
        ≤ ∫ _ in δ..Real.pi, (1 - Real.cos δ) ^ (p + 1) := by
          refine intervalIntegral.integral_mono_on hδpi.le (hcont_p1.intervalIntegrable δ Real.pi)
            intervalIntegrable_const fun θ hθ ↦ ?_
          have hcos := Real.strictAntiOn_cos.antitoneOn ⟨hδ0.le, hδpi.le⟩
            ⟨hδ0.le.trans hθ.1, hθ.2⟩ hθ.1
          have hsn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hδ0.le.trans hθ.1, hθ.2⟩
          exact (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos h1c_δ (by linarith) hpm_neg.le)
            (pow_nonneg hsn _)).trans ((mul_le_mul_of_nonneg_left
              (pow_le_one₀ hsn (Real.sin_le_one θ))
              (Real.rpow_nonneg h1c_δ.le _)).trans_eq (mul_one _))
      _ = (Real.pi - δ) * (1 - Real.cos δ) ^ (p + 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ Cδ := by dsimp only [Cδ]; nlinarith [Real.rpow_pos_of_pos h1c_δ (p + 1)]
  linarith

/-- Continuity of `profileEntropy d m` on `[0, 1]` for `d ≥ 1`, `0 < m < 1`. -/
theorem continuousOn_profileEntropy {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (hm₀ : 0 < m) (hm₁ : m < 1) :
    ContinuousOn (profileEntropy d m) (Icc 0 1) := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · -- s = 0
    have h0 : ContinuousWithinAt (profileEntropy d m) (Ioi 0) 0 := by
      rw [ContinuousWithinAt, profileEntropy_of_le_zero d m le_rfl]
      have hcomp := (tendsto_acProfileEntropy_atTop hd hm₀ hm₁).comp
        (tendsto_etaOfS_nhdsGT_zero hd hm₁)
      exact hcomp.congr' (by
        filter_upwards [Ioo_mem_nhdsGT (sMax_pos hd m)] with t ht
        exact (profileEntropy_of_Ioo_sMax d m ht.1 ht.2).symm)
    exact (continuousWithinAt_Ioi_iff_Ici.mp h0).mono (fun _ hx ↦ hx.1)
  · rcases lt_or_ge s (sMax d m) with hs_lt | hs_ge
    · -- 0 < s < sMax d m
      have hcont : ContinuousAt (fun t ↦ acProfileEntropy d m (etaOfS d m t)) s :=
        (hasDerivAt_acProfileEntropy hd hm₀ hm₁
          (one_lt_etaOfS hd hm₁ hs_pos hs_lt)).differentiableAt.continuousAt.comp
          ((continuousOn_etaOfS hd hm₁).continuousAt (Ioo_mem_nhds hs_pos hs_lt))
      have heq : profileEntropy d m =ᶠ[𝓝 s] fun t ↦ acProfileEntropy d m (etaOfS d m t) := by
        filter_upwards [Ioo_mem_nhds hs_pos hs_lt] with t ht
        exact profileEntropy_of_Ioo_sMax d m ht.1 ht.2
      exact (hcont.congr heq.symm).continuousWithinAt
    · rcases lt_or_eq_of_le hs.2 with hs_lt1 | rfl
      · -- sMax d m ≤ s < 1 (forces m < 1 - 2 / d)
        have hm : m < 1 - 2 / (d : ℝ) := by
          by_contra hge; push Not at hge
          rw [sMax_of_ge hge] at hs_ge; linarith
        set C := Metric.unitSphereArea d ^ (1 - m) *
          thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m) * (1 - sBar d m)
        have hright_cont : ContinuousAt
            (fun t : ℝ ↦ (1 / (m - 1)) * (1 - alphaOfS d m t) ^ m * C) s := by
          have hαc : Continuous fun t : ℝ ↦ 1 - alphaOfS d m t :=
            continuous_const.sub ((continuous_id.sub continuous_const).div_const _)
          exact ((continuous_const.mul (hαc.rpow_const fun _ ↦ Or.inr hm₀.le)).mul
            continuous_const).continuousAt
        rcases eq_or_lt_of_le hs_ge with rfl | hs_gt
        · -- s = sMax d m = sBar d m
          have hleft : ContinuousWithinAt (profileEntropy d m) (Iio (sMax d m)) (sMax d m) := by
            have hcont_ac : ContinuousOn (acProfileEntropy d m) (Ici 1) :=
              (continuousOn_const.mul
                ((continuousOn_thetaIntegral0_Ici hd hm).rpow_const
                  fun _ _ ↦ Or.inr (by linarith))).mul
                (continuousOn_id.sub (continuousOn_sFun_Ici hd hm))
            have hval : acProfileEntropy d m 1 = profileEntropy d m (sMax d m) := by
              rw [profileEntropy_of_Ico_sMax hd m le_rfl hs_lt1, acProfileEntropy_def,
                sMax_of_lt hm, alphaOfS_sBar, sub_zero, Real.one_rpow, mul_one,
                sFun_one_eq_sBar hd hm]
              ring
            have hlim := ((hcont_ac.continuousWithinAt self_mem_Ici).mono_left
              (nhdsWithin_mono 1 Ioi_subset_Ici_self)).comp (tendsto_etaOfS_nhdsLT_sMax hd hm₁)
            rw [hval] at hlim
            exact hlim.congr' (by
              filter_upwards [Ioo_mem_nhdsLT (sMax_pos hd m)] with t ht
              exact (profileEntropy_of_Ioo_sMax d m ht.1 ht.2).symm)
          have hright : ContinuousWithinAt (profileEntropy d m) (Ioi (sMax d m)) (sMax d m) := by
            have hlim : Tendsto (fun t : ℝ ↦ (1 / (m - 1)) * (1 - alphaOfS d m t) ^ m * C)
                (𝓝[>] (sMax d m)) (𝓝 (profileEntropy d m (sMax d m))) := by
              rw [profileEntropy_of_Ico_sMax hd m le_rfl hs_lt1]
              exact hright_cont.continuousWithinAt
            exact hlim.congr' (by
              filter_upwards [Ioo_mem_nhdsGT hs_lt1] with t ht
              exact (profileEntropy_of_Ico_sMax hd m ht.1.le ht.2).symm)
          exact (continuousAt_iff_continuous_left'_right'.mpr
            ⟨hleft, hright⟩).continuousWithinAt
        · -- sMax d m < s < 1
          have heq : profileEntropy d m =ᶠ[𝓝 s]
              fun t : ℝ ↦ (1 / (m - 1)) * (1 - alphaOfS d m t) ^ m * C := by
            filter_upwards [Ioo_mem_nhds hs_gt hs_lt1] with t ht
            exact profileEntropy_of_Ico_sMax hd m ht.1.le ht.2
          exact (hright_cont.congr heq.symm).continuousWithinAt
      · -- s = 1
        have h1 : ContinuousWithinAt (profileEntropy d m) (Iio 1) 1 := by
          rw [ContinuousWithinAt, profileEntropy_of_one_le hd m le_rfl]
          by_cases hm : m < 1 - 2 / (d : ℝ)
          · set C := Metric.unitSphereArea d ^ (1 - m) *
              thetaIntegral0 d (1 / (m - 1)) 1 ^ (1 - m) * (1 - sBar d m)
            have hαc : Tendsto (fun t : ℝ ↦ 1 - alphaOfS d m t) (𝓝[<] 1) (𝓝 0) := by
              have h : Tendsto (fun t : ℝ ↦ (1 - t) / (1 - sBar d m)) (𝓝[<] 1)
                  (𝓝 ((1 - 1) / (1 - sBar d m))) :=
                (((continuous_const.sub continuous_id).div_const _).continuousAt
                  (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
              simp only [sub_self, zero_div] at h
              exact h.congr fun t ↦ (one_sub_alphaOfS hd hm).symm
            have hlim : Tendsto (fun t : ℝ ↦ (1 / (m - 1)) * (1 - alphaOfS d m t) ^ m * C)
                (𝓝[<] 1) (𝓝 0) := by
              have h := ((hαc.rpow_const (p := m) (Or.inr hm₀.le)).const_mul
                (1 / (m - 1))).mul_const C
              simpa only [Real.zero_rpow hm₀.ne', mul_zero, zero_mul] using h
            exact hlim.congr' (by
              filter_upwards [Ioo_mem_nhdsLT (sBar_lt_one hd hm)] with t ht
              exact (profileEntropy_of_Ico_sMax hd m
                (by rw [sMax_of_lt hm]; exact ht.1.le) ht.2).symm)
          · have hm_ge : 1 - 2 / (d : ℝ) ≤ m := not_lt.mp hm
            have heta : Tendsto (etaOfS d m) (𝓝[<] 1) (𝓝[>] 1) := by
              have h := tendsto_etaOfS_nhdsLT_sMax hd hm₁
              rwa [sMax_of_ge hm_ge] at h
            have hcomp := (tendsto_acProfileEntropy_nhdsGT_one_zero hd hm₀ hm₁ hm_ge).comp heta
            exact hcomp.congr' (by
              filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
              exact (profileEntropy_of_Ioo_sMax d m ht.1
                (by rw [sMax_of_ge hm_ge]; exact ht.2)).symm)
        exact (continuousWithinAt_Iio_iff_Iic.mp h1).mono (fun _ hx ↦ hx.2)

/-- Continuity of `profileEnergy d m κ` on `[0, 1]` for `d ≥ 1`, `0 < m < 1`, any `κ : ℝ`. -/
theorem continuousOn_profileEnergy {d : ℕ} (hd : 1 ≤ d) {m : ℝ} (κ : ℝ) (hm₀ : 0 < m)
    (hm₁ : m < 1) : ContinuousOn (profileEnergy d m κ) (Icc 0 1) := by
  have hrew : profileEnergy d m κ =
      fun s ↦ profileEntropy d m s + (κ / 2) * (1 - s ^ 2) := by
    ext s; exact profileEnergy_def d m κ s
  rw [hrew]
  exact (continuousOn_profileEntropy hd hm₀ hm₁).add
    (continuous_const.mul (continuous_const.sub (continuous_pow 2))).continuousOn

end ProfileCalculus

end Papers.arxiv_2512_18358

end
