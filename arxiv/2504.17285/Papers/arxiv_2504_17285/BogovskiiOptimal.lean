module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yanyan Dong and Zhibing Zhang, "Some remarks on
Liouville type theorems for the 3D steady tropical climate model", arXiv:2504.17285 (v1),
https://arxiv.org/abs/2504.17285. Original paper copyright (c) 2025 Yanyan Dong and Zhibing Zhang,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.StokesOseenExterior.DomainGeometry
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Papers.arxiv_2504_17285.BogovskiiLipschitz
public import Papers.arxiv_2504_17285.BogovskiiStarLq

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Optimal Scale-Invariant Bogovskii Operator on Bounded Connected Lipschitz Domains

This module completes Lemma 2.1 (`\label{Lem2.1}`) of Dong–Zhang (`arXiv:2504.17285v1`) by
establishing the positive optimal Bogovskii constant $C_{\mathrm{Bog}}(E, q)$, optimal bounded
linear realization $\mathrm{Bog} : L^q_0(E) \to W^{1,q}_0(E; \mathbb{R}^3)$, and exact
positive-dilation invariance $C_{\mathrm{Bog}}(RE, q) = C_{\mathrm{Bog}}(E, q)$ for every bounded
connected Lipschitz domain $E \subset \mathbb{R}^3$, $1 < q < \infty$, and $R > 0$.

## Main declarations

* `Papers.«arxiv-2504.17285».bogovskiiConstSet`: set of valid nonnegative operator norms on
  bounded connected Lipschitz domains for $1 < q < \infty$.
* `Papers.«arxiv-2504.17285».bogovskiiOptimalConst`,
  `Papers.«arxiv-2504.17285».bogovskiiOptimalConst_pos`: strictly positive infimum-plus-one
  Bogovskii constant $C_{\mathrm{Bog}}(E, q) = \inf S(E, q) + 1 > 0$.
* `Papers.«arxiv-2504.17285».bogovskiiConstSet_nonempty_of_isBoundedLipschitzDomain`,
  `Papers.«arxiv-2504.17285».exists_bogovskii_isBoundedLipschitzDomain_optimal`: nonemptiness of
  `bogovskiiConstSet` and realization of $C_{\mathrm{Bog}}(E, q)$ by a continuous linear right
  inverse $\mathrm{Bog} : L^q_0(E) \to W^{1,q}_0(E; \mathbb{R}^3)$.
* `Papers.«arxiv-2504.17285».bogovskiiOptimalConst_smul_eq`,
  `Papers.«arxiv-2504.17285».exists_bogovskii_boundedLipschitz_scaleInvariant`: exact positive
  dilation invariance $C_{\mathrm{Bog}}(RE, q) = C_{\mathrm{Bog}}(E, q)$ and bundled Lemma 2.1.
* `Papers.«arxiv-2504.17285».lpNorm_comp_smul_eq`: $L^q$ rescaling law under spatial dilation.

## Source correspondence

* `main.tex` (`arXiv:2504.17285v1`), Lemma 2.1 (`\label{Lem2.1}`,
  lines 356–367).
-/

public section

noncomputable section

namespace Papers.arxiv_2504_17285

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise Real Topology

private abbrev Euc3 := EuclideanSpace ℝ (Fin 3)

section BogovskiiOptimalConst

/-- Set of valid nonnegative Bogovskii right-inverse $W^{1,q}_0(E)$ operator bounds for bounded
connected Lipschitz domains $E \subset \mathbb{R}^3$ and $1 < q < \infty$. -/
def bogovskiiConstSet (E : Set (EuclideanSpace ℝ (Fin 3))) (q : ℝ) : Set ℝ :=
  {C : ℝ | 0 ≤ C ∧ IsBoundedLipschitzDomain E ∧ IsConnected E ∧ 1 < q ∧
    ∀ (hopen : IsOpen E) [Fact (1 ≤ ENNReal.ofReal q)],
      let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨E, hopen⟩
      ∃ B : lpZeroMeanSubmodule Ω (ENNReal.ofReal q) →L[ℝ] W1p0Vec Ω (ENNReal.ofReal q),
        (∀ f : lpZeroMeanSubmodule Ω (ENNReal.ofReal q),
          sobolevDivW1p0L (B f) = (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E))) ∧
        (∀ f : lpZeroMeanSubmodule Ω (ENNReal.ofReal q),
          ‖sobolevGradLpL (w1p0VecInclL (B f))‖ ≤
            C * ‖(f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E))‖)}

private lemma bogovskiiBoundProp_congr {E : Set Euc3} {q C : ℝ}
    {hopen₁ hopen₂ : IsOpen E} {hq₁ hq₂ : Fact (1 ≤ ENNReal.ofReal q)}
    (h : let Ω₁ : Opens Euc3 := ⟨E, hopen₁⟩
         ∃ B : lpZeroMeanSubmodule Ω₁ (ENNReal.ofReal q) →L[ℝ] W1p0Vec Ω₁ (ENNReal.ofReal q),
           (∀ f, sobolevDivW1p0L (B f) = (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E))) ∧
           (∀ f, ‖sobolevGradLpL (w1p0VecInclL (B f))‖ ≤
             C * ‖(f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E))‖)) :
    let Ω₂ : Opens Euc3 := ⟨E, hopen₂⟩
    @Exists (lpZeroMeanSubmodule Ω₂ (ENNReal.ofReal q) →L[ℝ] W1p0Vec Ω₂ (ENNReal.ofReal q))
      fun B ↦
        (∀ f, @sobolevDivW1p0L Ω₂ (ENNReal.ofReal q) hq₂ (B f) =
          (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E))) ∧
        (∀ f, ‖@sobolevGradLpL Ω₂ (ENNReal.ofReal q) hq₂
            (@w1p0VecInclL Ω₂ (ENNReal.ofReal q) hq₂ (B f))‖ ≤
          C * ‖(f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E))‖) :=
  Subsingleton.elim hopen₁ hopen₂ ▸ Subsingleton.elim hq₁ hq₂ ▸ h

/-- Strictly positive optimal Bogovskii constant $C_{\mathrm{Bog}}(E, q) := \inf S(E, q) + 1$
on $E \subseteq \mathbb{R}^3$ for $1 < q < \infty$. -/
def bogovskiiOptimalConst (E : Set (EuclideanSpace ℝ (Fin 3))) (q : ℝ) : ℝ :=
  sInf (bogovskiiConstSet E q) + 1

/-- Definitional unfolding of `bogovskiiOptimalConst`. -/
theorem bogovskiiOptimalConst_def (E : Set (EuclideanSpace ℝ (Fin 3))) (q : ℝ) :
    bogovskiiOptimalConst E q = sInf (bogovskiiConstSet E q) + 1 := by
  rfl

/-- Unconditional strict positivity of `bogovskiiOptimalConst E q`. -/
theorem bogovskiiOptimalConst_pos (E : Set (EuclideanSpace ℝ (Fin 3))) (q : ℝ) :
    0 < bogovskiiOptimalConst E q := by
  rw [bogovskiiOptimalConst_def]
  linarith [Real.sInf_nonneg (s := bogovskiiConstSet E q) fun _ hC ↦ hC.1]

/-- For every bounded connected Lipschitz domain $E \subset \mathbb{R}^3$ and every $1 < q <
\infty$, `bogovskiiConstSet E q` is nonempty. -/
theorem bogovskiiConstSet_nonempty_of_isBoundedLipschitzDomain
    {E : Set (EuclideanSpace ℝ (Fin 3))} (hE : IsBoundedLipschitzDomain E)
    (hconn : IsConnected E) {q : ℝ} (hq : 1 < q) :
    (bogovskiiConstSet E q).Nonempty := by
  let hq_inst : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  obtain ⟨B, hdiv⟩ := exists_bogovskii_isBoundedLipschitzDomain_lq hE hconn hq
  let T := (sobolevGradLpL (Ω := ⟨E, hE.isOpen⟩) (p := ENNReal.ofReal q)).comp
    (w1p0VecInclL.comp B)
  have hmem : ∀ f : lpZeroMeanSubmodule ⟨E, hE.isOpen⟩ (ENNReal.ofReal q),
      ‖sobolevGradLpL (w1p0VecInclL (B f))‖ ≤
        ‖T‖ * ‖(f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E))‖ := fun f ↦ by
    simpa only [T, ContinuousLinearMap.comp_apply, Submodule.norm_coe] using T.le_opNorm f
  exact ⟨‖T‖, norm_nonneg T, hE, hconn, hq, fun hopen hq1 ↦
    bogovskiiBoundProp_congr (hopen₁ := hE.isOpen) (hopen₂ := hopen)
      (hq₁ := hq_inst) (hq₂ := hq1) ⟨B, hdiv, hmem⟩⟩

/-- **Optimal realization of Lemma 2.1:** for every bounded connected Lipschitz domain
$E \subset \mathbb{R}^3$ and every $1 < q < \infty$, there exists a continuous linear operator
$\mathrm{Bog} : L^q_0(E) \to W^{1,q}_0(E; \mathbb{R}^3)$ satisfying $\mathrm{div}(\mathrm{Bog}\,f)
= f$ and $\|\nabla(\mathrm{Bog}\,f)\|_{L^q(E)} \le C_{\mathrm{Bog}}(E, q)\|f\|_{L^q(E)}$. -/
theorem exists_bogovskii_isBoundedLipschitzDomain_optimal
    {E : Set (EuclideanSpace ℝ (Fin 3))} (hE : IsBoundedLipschitzDomain E)
    (hconn : IsConnected E) {q : ℝ} (hq : 1 < q) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨E, hE.isOpen⟩
    let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
    ∃ B : lpZeroMeanSubmodule Ω (ENNReal.ofReal q) →L[ℝ] W1p0Vec Ω (ENNReal.ofReal q),
      (∀ f : lpZeroMeanSubmodule Ω (ENNReal.ofReal q),
        sobolevDivW1p0L (B f) = (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E))) ∧
      (∀ f : lpZeroMeanSubmodule Ω (ENNReal.ofReal q),
        ‖sobolevGradLpL (w1p0VecInclL (B f))‖ ≤
          bogovskiiOptimalConst E q * ‖(f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E))‖) := by
  dsimp only
  have inst : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  have hne := bogovskiiConstSet_nonempty_of_isBoundedLipschitzDomain hE hconn hq
  have hlt : sInf (bogovskiiConstSet E q) < bogovskiiOptimalConst E q := by
    rw [bogovskiiOptimalConst_def]; exact lt_add_one _
  refine Exists.elim (exists_lt_of_csInf_lt hne hlt) fun C₁ hC₁ ↦ ?_
  have hexB := @hC₁.1.2.2.2.2 hE.isOpen inst
  dsimp only at hexB
  refine Exists.elim hexB fun B hB ↦ ?_
  exact ⟨B, hB.1, fun f ↦ (hB.2 f).trans (mul_le_mul_of_nonneg_right hC₁.2.le
    (norm_nonneg (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E))))⟩

/-- Spatial dilation change-of-variables formula for $L^q$ norms on $\mathbb{R}^3$:
`lpNorm (fun x ↦ h (R • x)) q E = R ^ (-3 / q) * lpNorm h q (R • E)`. -/
theorem lpNorm_comp_smul_eq {F : Type*} [NormedAddCommGroup F]
    {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (E : Set (EuclideanSpace ℝ (Fin 3)))
    (h : EuclideanSpace ℝ (Fin 3) → F) :
    lpNorm (fun x : EuclideanSpace ℝ (Fin 3) ↦ h (R • x))
        (ENNReal.ofReal q) (volume.restrict E) =
      R ^ (-(3 : ℝ) / q) * lpNorm h (ENNReal.ofReal q) (volume.restrict (R • E)) := by
  let Φ : Euc3 → Euc3 := fun x ↦ R • x
  have hpre : Φ ⁻¹' (R • E) = E := Set.ext fun x ↦
    ⟨fun ⟨y, hy, hyx⟩ ↦ smul_right_injective Euc3 hR.ne' hyx ▸ hy,
      fun hx ↦ Set.smul_mem_smul_set hx⟩
  have he : MeasurableEmbedding Φ := measurableEmbedding_const_smul₀ hR.ne'
  have hc_pos : 0 < R ^ (3 : ℕ) := pow_pos hR 3
  have hmap_rest : (volume.restrict E).map Φ =
      ENNReal.ofReal ((R ^ (3 : ℕ))⁻¹) • volume.restrict (R • E) := by
    nth_rw 1 [← hpre]
    rw [← he.restrict_map, Measure.map_addHaar_smul volume hR.ne',
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr hc_pos), Measure.restrict_smul]
  set p_enn : ℝ≥0∞ := ENNReal.ofReal q
  have hscale : (ENNReal.ofReal ((R ^ (3 : ℕ))⁻¹) ^ (1 / p_enn).toReal).toReal =
      R ^ (-(3 : ℝ) / q) := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq.le,
      ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hc_pos), ENNReal.toReal_ofReal (by positivity),
      Real.inv_rpow hc_pos.le, ← Real.rpow_natCast R 3, ← Real.rpow_mul hR.le,
      ← Real.rpow_neg hR.le]
    congr 1; ring
  rw [lpNorm, lpNorm]
  change (eLpNorm (h ∘ Φ) p_enn (volume.restrict E)).toReal = _
  rw [← he.eLpNorm_map_measure, hmap_rest,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc_pos)).ne',
    smul_eq_mul, ENNReal.toReal_mul, hscale]

private lemma isBoundedLipschitzDomain_smul {R : ℝ} (hR : 0 < R) {E : Set Euc3}
    (hE : IsBoundedLipschitzDomain E) :
    IsBoundedLipschitzDomain (R • E) := by
  rcases isBoundedLipschitzDomain_iff.mp hE with ⟨hbdd, r₀, M, hlip⟩
  rcases hasLipschitzBoundary_iff.mp hlip with ⟨hn, hr₀, hM, hopen, hcharts⟩
  have hfr_eq : frontier (R • E) = R • frontier E := by
    have h := ((Homeomorph.smulOfNeZero R hR.ne').image_frontier E).symm
    simpa only [Homeomorph.smulOfNeZero_apply, Set.image_smul] using h
  have hbdd_smul : Bornology.IsBounded (R • E) := by
    obtain ⟨r_b, hr_b⟩ := hbdd.subset_ball 0
    refine (isBounded_ball (x := (0 : Euc3)) (r := R * r_b)).subset fun x ⟨y, hy, hyx⟩ ↦ ?_
    rw [← hyx, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp (hr_b hy)) hR
  refine isBoundedLipschitzDomain_iff.mpr ⟨hbdd_smul, R * r₀, M, hasLipschitzBoundary_iff.mpr
    ⟨hn, mul_pos hR hr₀, hM, hopen.smul₀ hR.ne', fun z hz ↦ ?_⟩⟩
  have hz_fr : R⁻¹ • z ∈ frontier E := by
    rw [hfr_eq, Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne'] at hz
    exact hz
  obtain ⟨C, hcent, h0, hclip, hmatch⟩ := hcharts (R⁻¹ • z) hz_fr
  let C' : BoundaryGraphChart 3 :=
    { center := z
      rotation := C.rotation
      profile := fun y' ↦ R * C.profile (R⁻¹ • y') }
  have htan_smul (y : Euc3) : tangentialCoord (R⁻¹ • y) = R⁻¹ • tangentialCoord y := by
    ext i; simp [tangentialCoord_apply]
  have hvis_smul (y : Euc3) : verticalCoord (R⁻¹ • y) = R⁻¹ * verticalCoord y := by
    simp [verticalCoord_apply_of_pos, smul_eq_mul]
  have hcyl_iff (y : Euc3) :
      y ∈ boundaryCylinder 3 (R * r₀) M ↔ R⁻¹ • y ∈ boundaryCylinder 3 r₀ M := by
    simp only [mem_boundaryCylinder, htan_smul, hvis_smul, norm_smul, abs_mul,
      Real.norm_of_nonneg (inv_nonneg.mpr hR.le), abs_of_pos (inv_pos.mpr hR),
      inv_mul_lt_iff₀ hR]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨mul_comm R r₀ ▸ h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_comm r₀ R ▸ h1, by linarith⟩
  have htoCoord_smul (x : Euc3) : R⁻¹ • C'.toCoord x = C.toCoord (R⁻¹ • x) := by
    rw [BoundaryGraphChart.toCoord_apply, BoundaryGraphChart.toCoord_apply, hcent,
      ← map_smul, smul_sub]
  have hfromCoord_smul (y : Euc3) : R⁻¹ • C'.fromCoord y = C.fromCoord (R⁻¹ • y) := by
    rw [BoundaryGraphChart.fromCoord_apply, BoundaryGraphChart.fromCoord_apply, hcent,
      smul_add, ← map_smul]
  have hprof_lt (y : Euc3) :
      C'.profile (tangentialCoord y) < verticalCoord y ↔
        C.profile (tangentialCoord (R⁻¹ • y)) < verticalCoord (R⁻¹ • y) := by
    change R * C.profile (R⁻¹ • tangentialCoord y) < verticalCoord y ↔ _
    rw [← htan_smul, hvis_smul]
    exact ⟨fun h ↦ by
      have h' := mul_lt_mul_of_pos_left h (inv_pos.mpr hR)
      rwa [inv_mul_cancel_left₀ hR.ne'] at h',
      fun h ↦ by
      have h' := mul_lt_mul_of_pos_left h hR
      rwa [mul_inv_cancel_left₀ hR.ne'] at h'⟩
  have hprof_eq (y : Euc3) :
      verticalCoord y = C'.profile (tangentialCoord y) ↔
        verticalCoord (R⁻¹ • y) = C.profile (tangentialCoord (R⁻¹ • y)) := by
    change verticalCoord y = R * C.profile (R⁻¹ • tangentialCoord y) ↔ _
    rw [← htan_smul, hvis_smul, inv_mul_eq_iff_eq_mul₀ hR.ne']
  refine ⟨C', rfl, by simp [C', h0], fun a b ↦ ?_, BoundaryGraphChart.matchesCylinder_iff.mpr
    ⟨Set.ext fun y ↦ ?_, Set.ext fun y ↦ ?_⟩⟩
  · change |R * C.profile (R⁻¹ • a) - R * C.profile (R⁻¹ • b)| ≤ M * ‖a - b‖
    rw [← mul_sub, abs_mul, abs_of_pos hR]
    calc R * |C.profile (R⁻¹ • a) - C.profile (R⁻¹ • b)|
        ≤ R * (M * ‖R⁻¹ • a - R⁻¹ • b‖) := mul_le_mul_of_nonneg_left (hclip _ _) hR.le
      _ = R * (M * (R⁻¹ * ‖a - b‖)) := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
      _ = M * ‖a - b‖ := by field_simp [hR.ne']
  · simp only [mem_inter_iff, C'.mem_image_toCoord, mem_ofPred_eq, hcyl_iff, hprof_lt]
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne', hfromCoord_smul]
    have hy1 := Set.ext_iff.mp (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1 (R⁻¹ • y)
    simpa only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq] using hy1
  · simp only [mem_inter_iff, C'.mem_image_toCoord, mem_ofPred_eq, hcyl_iff, hprof_eq]
    rw [hfr_eq, Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne', hfromCoord_smul]
    have hy2 := Set.ext_iff.mp (BoundaryGraphChart.matchesCylinder_iff.mp hmatch).2 (R⁻¹ • y)
    simpa only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq] using hy2

private lemma isConnected_smul (R : ℝ) {E : Set Euc3} (hconn : IsConnected E) :
    IsConnected (R • E) :=
  hconn.image (fun x : Euc3 ↦ R • x) (continuous_const_smul R).continuousOn

private lemma lpPullbackSmul_eLpNorm_eq {R : ℝ} (hR : 0 < R) {E : Set Euc3}
    {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (R • E))) :
    eLpNorm (fun x : Euc3 ↦ R * (f : Euc3 → ℝ) (R • x))
        (ENNReal.ofReal q) (volume.restrict E) =
      ENNReal.ofReal (R * R ^ (-(3 : ℝ) / q)) * ‖f‖ₑ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let p_enn : ℝ≥0∞ := ENNReal.ofReal q
  let Φ : Euc3 → Euc3 := fun x ↦ R • x
  have hpre : Φ ⁻¹' (R • E) = E := Set.ext fun x ↦
    ⟨fun ⟨y, hy, hyx⟩ ↦ smul_right_injective Euc3 hR.ne' hyx ▸ hy,
      fun hx ↦ Set.smul_mem_smul_set hx⟩
  have he : MeasurableEmbedding Φ := measurableEmbedding_const_smul₀ hR.ne'
  have hc_pos : 0 < R ^ (3 : ℕ) := pow_pos hR 3
  have hmap_rest : (volume.restrict E).map Φ =
      ENNReal.ofReal ((R ^ (3 : ℕ))⁻¹) • volume.restrict (R • E) := by
    nth_rw 1 [← hpre]
    rw [← he.restrict_map, Measure.map_addHaar_smul volume hR.ne',
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr hc_pos), Measure.restrict_smul]
  rw [show (fun x : Euc3 ↦ R * (f : Euc3 → ℝ) (Φ x)) = R • ((f : Euc3 → ℝ) ∘ Φ) by rfl,
    eLpNorm_const_smul, Real.eNorm_of_nonneg hR.le, ← he.eLpNorm_map_measure, hmap_rest,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc_pos)).ne',
    smul_eq_mul, ← Lp.eNorm_def, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hc_pos),
    ← mul_assoc, ← ENNReal.ofReal_mul hR.le]
  congr 2
  rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hq0.le, Real.inv_rpow hc_pos.le,
    ← Real.rpow_natCast R 3, ← Real.rpow_mul hR.le, ← Real.rpow_neg hR.le]
  congr 2; ring

private lemma lpPullbackSmulMemLp {R : ℝ} (hR : 0 < R) {E : Set Euc3}
    {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (R • E))) :
    MemLp (fun x : Euc3 ↦ R * (f : Euc3 → ℝ) (R • x))
      (ENNReal.ofReal q) (volume.restrict E) :=
  memLp_iff.mpr ((lpPullbackSmul_eLpNorm_eq hR hq f).symm ▸
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top)

private def lpPullbackSmulL {R : ℝ} (hR : 0 < R) (E : Set Euc3) {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    Lp ℝ (ENNReal.ofReal q) (volume.restrict (R • E)) →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume.restrict E) :=
  let Φ : Euc3 → Euc3 := fun x ↦ R • x
  have hpre : Φ ⁻¹' (R • E) = E := Set.ext fun x ↦
    ⟨fun ⟨y, hy, hyx⟩ ↦ smul_right_injective Euc3 hR.ne' hyx ▸ hy,
      fun hx ↦ Set.smul_mem_smul_set hx⟩
  have he : MeasurableEmbedding Φ := measurableEmbedding_const_smul₀ hR.ne'
  have hc_pos : 0 < R ^ (3 : ℕ) := pow_pos hR 3
  have hmap_rest : (volume.restrict E).map Φ =
      ENNReal.ofReal ((R ^ (3 : ℕ))⁻¹) • volume.restrict (R • E) := by
    nth_rw 1 [← hpre]
    rw [← he.restrict_map, Measure.map_addHaar_smul volume hR.ne',
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr hc_pos), Measure.restrict_smul]
  have hac : (volume.restrict E).map Φ ≪ volume.restrict (R • E) :=
    hmap_rest ▸ Measure.smul_absolutelyContinuous
  LinearMap.mkContinuous
    { toFun := fun f ↦ (lpPullbackSmulMemLp hR hq f).toLp _
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(lpPullbackSmulMemLp hR hq (f + g)).coeFn_toLp,
          Lp.coeFn_add ((lpPullbackSmulMemLp hR hq f).toLp _)
            ((lpPullbackSmulMemLp hR hq g).toLp _),
          (lpPullbackSmulMemLp hR hq f).coeFn_toLp,
          (lpPullbackSmulMemLp hR hq g).coeFn_toLp,
          ae_comp_of_map_absolutelyContinuous he.measurable.aemeasurable hac
            (Lp.coeFn_add f g)] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(lpPullbackSmulMemLp hR hq (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((lpPullbackSmulMemLp hR hq f).toLp _),
          (lpPullbackSmulMemLp hR hq f).coeFn_toLp,
          ae_comp_of_map_absolutelyContinuous he.measurable.aemeasurable hac
            (Lp.coeFn_smul c f)] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
    (R * R ^ (-(3 : ℝ) / q)) fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, lpPullbackSmul_eLpNorm_eq hR hq f, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity), toReal_eNorm]

private lemma lpPullbackSmulL_ae {R : ℝ} (hR : 0 < R) {E : Set Euc3} {q : ℝ} (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (R • E))) :
    ∀ᵐ x ∂volume.restrict E,
      ((lpPullbackSmulL hR E hq f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E)) :
        Euc3 → ℝ) x = R * (f : Euc3 → ℝ) (R • x) :=
  (lpPullbackSmulMemLp hR hq f).coeFn_toLp

private def lpPullbackSmulZeroMeanL {R : ℝ} (hR : 0 < R) {E : Set Euc3} (hopen : IsOpen E)
    {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    lpZeroMeanSubmodule ⟨R • E, hopen.smul₀ hR.ne'⟩ (ENNReal.ofReal q) →L[ℝ]
      lpZeroMeanSubmodule ⟨E, hopen⟩ (ENNReal.ofReal q) := by
  let Φ : Euc3 → Euc3 := fun x ↦ R • x
  have hpre : Φ ⁻¹' (R • E) = E := Set.ext fun x ↦
    ⟨fun ⟨y, hy, hyx⟩ ↦ smul_right_injective Euc3 hR.ne' hyx ▸ hy,
      fun hx ↦ Set.smul_mem_smul_set hx⟩
  have he : MeasurableEmbedding Φ := measurableEmbedding_const_smul₀ hR.ne'
  have hc_pos : 0 < R ^ (3 : ℕ) := pow_pos hR 3
  have hmap_rest : (volume.restrict E).map Φ =
      ENNReal.ofReal ((R ^ (3 : ℕ))⁻¹) • volume.restrict (R • E) := by
    nth_rw 1 [← hpre]
    rw [← he.restrict_map, Measure.map_addHaar_smul volume hR.ne',
      finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr hc_pos), Measure.restrict_smul]
  let p_enn : ℝ≥0∞ := ENNReal.ofReal q
  refine ((lpPullbackSmulL hR E hq).comp
      (lpZeroMeanSubmodule ⟨R • E, hopen.smul₀ hR.ne'⟩ p_enn).subtypeL).codRestrict
    (lpZeroMeanSubmodule ⟨E, hopen⟩ p_enn) fun f ↦ ?_
  rw [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype]
  have hf_mem := (mem_lpZeroMeanSubmodule_iff (f : Lp ℝ p_enn (volume.restrict (R • E)))).mp f.2
  have hf_map : Integrable ((f : Lp ℝ p_enn (volume.restrict (R • E))) : Euc3 → ℝ)
      ((volume.restrict E).map Φ) := by
    rw [hmap_rest]
    exact hf_mem.1.smul_measure ENNReal.ofReal_ne_top
  have hf_compI : Integrable (fun x : Euc3 ↦
      ((f : Lp ℝ p_enn (volume.restrict (R • E))) : Euc3 → ℝ) (Φ x)) (volume.restrict E) :=
    he.integrable_map_iff.mp hf_map
  have htf_eq := lpPullbackSmulL_ae hR hq (f : Lp ℝ p_enn (volume.restrict (R • E)))
  refine (mem_lpZeroMeanSubmodule_iff _).mpr ⟨?_, ?_⟩
  · change Integrable (lpPullbackSmulL hR E hq (f : Lp ℝ p_enn _) : Euc3 → ℝ) (volume.restrict E)
    exact (hf_compI.const_mul R).congr (htf_eq.mono fun _ hx ↦ hx.symm)
  · change ∫ x in E, (lpPullbackSmulL hR E hq (f : Lp ℝ p_enn _) : Euc3 → ℝ) x = 0
    rw [integral_congr_ae htf_eq, integral_const_mul, ← he.integral_map, hmap_rest,
      integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hc_pos.le), smul_eq_mul]
    have hf0 : ∫ y in R • E,
        ((f : Lp ℝ p_enn (volume.restrict (R • E))) : Euc3 → ℝ) y = 0 := hf_mem.2
    rw [show ∫ y, ((f : Lp ℝ p_enn (volume.restrict (R • E))) : Euc3 → ℝ) y
          ∂volume.restrict (R • E) =
        ∫ y in R • E, ((f : Lp ℝ p_enn (volume.restrict (R • E))) : Euc3 → ℝ) y from rfl,
      hf0, mul_zero, mul_zero]

private lemma lpPullbackSmulZeroMeanL_ae {R : ℝ} (hR : 0 < R) {E : Set Euc3} (hopen : IsOpen E)
    {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (f : lpZeroMeanSubmodule ⟨R • E, hopen.smul₀ hR.ne'⟩ (ENNReal.ofReal q)) :
    ∀ᵐ x ∂volume.restrict E,
      ((lpPullbackSmulZeroMeanL hR hopen hq f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E)) :
        Euc3 → ℝ) x = R * ((f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (R • E))) :
          Euc3 → ℝ) (R • x) :=
  lpPullbackSmulL_ae hR hq (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (R • E)))

private lemma norm_lpPullbackSmulZeroMeanL {R : ℝ} (hR : 0 < R) {E : Set Euc3} (hopen : IsOpen E)
    {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (f : lpZeroMeanSubmodule ⟨R • E, hopen.smul₀ hR.ne'⟩ (ENNReal.ofReal q)) :
    ‖(lpPullbackSmulZeroMeanL hR hopen hq f :
        Lp ℝ (ENNReal.ofReal q) (volume.restrict E))‖ =
      R * R ^ (-(3 : ℝ) / q) *
        ‖(f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (R • E)))‖ := by
  rw [Lp.norm_def]
  change (eLpNorm _ (ENNReal.ofReal q) (volume.restrict E)).toReal = _
  rw [eLpNorm_congr_ae (lpPullbackSmulZeroMeanL_ae hR hopen hq f),
    lpPullbackSmul_eLpNorm_eq hR hq _, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), toReal_eNorm]

private def piLpMap3CompL {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    PiLp 2 (fun _ : Fin 3 ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin 3 ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ T (u i))
      map_add' := fun u v ↦ PiLp.ext fun i ↦ map_add T (u i) (v i)
      map_smul' := fun c u ↦ PiLp.ext fun i ↦ map_smul T c (u i) }
    ‖T‖ fun u ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u i)) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg T) (norm_nonneg u))

private def w1p0VecCompSmulL {R : ℝ} (hR : 0 < R) {E : Set Euc3} (hopen : IsOpen E)
    {q : ℝ} (_hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    W1p0Vec ⟨E, hopen⟩ (ENNReal.ofReal q) →L[ℝ]
      W1p0Vec ⟨R • E, hopen.smul₀ hR.ne'⟩ (ENNReal.ofReal q) := by
  let ΩE : Opens Euc3 := ⟨E, hopen⟩
  let ΩR : Opens Euc3 := ⟨R • E, hopen.smul₀ hR.ne'⟩
  let Ψ : Euc3 → Euc3 := fun y ↦ R⁻¹ • y
  let Φ : Euc3 → Euc3 := fun x ↦ R • x
  have hΨ_fderiv (y : Euc3) : fderiv ℝ Ψ y = R⁻¹ • ContinuousLinearMap.id ℝ Euc3 :=
    ((hasFDerivAt_id y).const_smul R⁻¹).fderiv
  have hΨ_diff : DifferentiableOn ℝ Ψ ΩR := (differentiable_id.const_smul R⁻¹).differentiableOn
  have hΨ_inj : InjOn Ψ ΩR := (smul_right_injective Euc3 (inv_ne_zero hR.ne')).injOn
  have hΨ_maps : MapsTo Ψ ΩR ΩE :=
    fun y hy ↦ (Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne' E y).mp hy
  have hΨ_norm : ∀ y ∈ (ΩR : Set Euc3), ‖fderiv ℝ Ψ y‖ ≤ R⁻¹ := fun y _ ↦ by
    rw [hΨ_fderiv y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hR.le) ContinuousLinearMap.norm_id_le
  have hc_pos : 0 < (R⁻¹) ^ (3 : ℕ) := pow_pos (inv_pos.mpr hR) 3
  have hΨ_det : ∀ y ∈ (ΩR : Set Euc3), (R⁻¹) ^ (3 : ℕ) ≤ |(fderiv ℝ Ψ y).det| := fun y _ ↦ by
    have hdet : (fderiv ℝ Ψ y).det = (R⁻¹) ^ (3 : ℕ) := by
      rw [hΨ_fderiv y]
      change LinearMap.det (R⁻¹ • (LinearMap.id : Euc3 →ₗ[ℝ] Euc3)) = (R⁻¹) ^ (3 : ℕ)
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    rw [hdet, abs_of_pos hc_pos]
  let T1 : W1p volume ΩE (ENNReal.ofReal q) →L[ℝ] W1p volume ΩR (ENNReal.ofReal q) :=
    W1p.compL Ψ ENNReal.ofReal_ne_top hΨ_diff hΨ_inj hΨ_maps hΨ_norm hc_pos hΨ_det
  have hΦ_cont : ContinuousOn Φ ΩE := (continuous_const_smul R).continuousOn
  have hΦ_maps : MapsTo Φ ΩE ΩR := fun _ hx ↦ Set.smul_mem_smul_set hx
  have hΦΨ : LeftInvOn Φ Ψ ΩR := fun y _ ↦ smul_inv_smul₀ hR.ne' y
  let T0 : W1p0 volume ΩE (ENNReal.ofReal q) →L[ℝ] W1p0 volume ΩR (ENNReal.ofReal q) :=
    (T1.comp (w1p0Submodule volume ΩE (ENNReal.ofReal q)).toSubmodule.subtypeL).codRestrict
      (w1p0Submodule volume ΩR (ENNReal.ofReal q)).toSubmodule
      fun v ↦ W1p.compL_mem_w1p0Submodule_of_leftInvOn Ψ ENNReal.ofReal_ne_top hΨ_diff hΨ_inj
        hΨ_maps hΨ_norm hc_pos hΨ_det hΦ_cont hΦ_maps hΦΨ v.2
  exact piLpMap3CompL T0

private lemma w1p0VecCompSmulL_gradient_ae {R : ℝ} (hR : 0 < R) {E : Set Euc3} (hopen : IsOpen E)
    {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (v : W1p0Vec ⟨E, hopen⟩ (ENNReal.ofReal q)) (j : Fin 3) :
    ∀ᵐ y ∂volume.restrict (R • E),
      W1p.gradient ((w1p0VecCompSmulL hR hopen hq v j : W1p volume ⟨R • E, hopen.smul₀ hR.ne'⟩
        (ENNReal.ofReal q))) y =
      R⁻¹ • W1p.gradient ((v j : W1p volume ⟨E, hopen⟩ (ENNReal.ofReal q))) (R⁻¹ • y) := by
  let ΩE : Opens Euc3 := ⟨E, hopen⟩
  let ΩR : Opens Euc3 := ⟨R • E, hopen.smul₀ hR.ne'⟩
  let Ψ : Euc3 → Euc3 := fun y ↦ R⁻¹ • y
  have hΨ_fderiv (y : Euc3) : fderiv ℝ Ψ y = R⁻¹ • ContinuousLinearMap.id ℝ Euc3 :=
    ((hasFDerivAt_id y).const_smul R⁻¹).fderiv
  have hΨ_diff : DifferentiableOn ℝ Ψ ΩR := (differentiable_id.const_smul R⁻¹).differentiableOn
  have hΨ_inj : InjOn Ψ ΩR := (smul_right_injective Euc3 (inv_ne_zero hR.ne')).injOn
  have hΨ_maps : MapsTo Ψ ΩR ΩE :=
    fun y hy ↦ (Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne' E y).mp hy
  have hΨ_norm : ∀ y ∈ (ΩR : Set Euc3), ‖fderiv ℝ Ψ y‖ ≤ R⁻¹ := fun y _ ↦ by
    rw [hΨ_fderiv y, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hR.le) ContinuousLinearMap.norm_id_le
  have hc_pos : 0 < (R⁻¹) ^ (3 : ℕ) := pow_pos (inv_pos.mpr hR) 3
  have hΨ_det : ∀ y ∈ (ΩR : Set Euc3), (R⁻¹) ^ (3 : ℕ) ≤ |(fderiv ℝ Ψ y).det| := fun y _ ↦ by
    have hdet : (fderiv ℝ Ψ y).det = (R⁻¹) ^ (3 : ℕ) := by
      rw [hΨ_fderiv y]
      change LinearMap.det (R⁻¹ • (LinearMap.id : Euc3 →ₗ[ℝ] Euc3)) = (R⁻¹) ^ (3 : ℕ)
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    rw [hdet, abs_of_pos hc_pos]
  have hgrad := W1p.gradient_compL_ae Ψ ENNReal.ofReal_ne_top hΨ_diff hΨ_inj hΨ_maps
    hΨ_norm hc_pos hΨ_det (v j : W1p volume ΩE (ENNReal.ofReal q))
  filter_upwards [hgrad] with y hy
  have hcoe : (w1p0VecCompSmulL hR hopen hq v j : W1p volume ΩR (ENNReal.ofReal q)) =
      W1p.compL Ψ ENNReal.ofReal_ne_top hΨ_diff hΨ_inj hΨ_maps hΨ_norm hc_pos hΨ_det
        (v j : W1p volume ΩE (ENNReal.ofReal q)) := rfl
  rw [hcoe, hy, hΨ_fderiv y, map_smul, ContinuousLinearMap.adjoint_id, smul_apply,
    ContinuousLinearMap.id_apply]

private lemma smul_map_measure_inv {R : ℝ} (hR : 0 < R) (E : Set Euc3) :
    (volume.restrict (R • E)).map (fun y : Euc3 ↦ R⁻¹ • y) =
      ENNReal.ofReal (((R⁻¹) ^ (3 : ℕ))⁻¹) • volume.restrict E := by
  let Ψ : Euc3 → Euc3 := fun y ↦ R⁻¹ • y
  have hpreΨ : Ψ ⁻¹' E = R • E := Set.ext fun y ↦
    ⟨fun hy ↦ ⟨Ψ y, hy, smul_inv_smul₀ hR.ne' y⟩,
      fun hy ↦ (Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne' E y).mp hy⟩
  have he_inv : MeasurableEmbedding Ψ := measurableEmbedding_const_smul₀ (inv_ne_zero hR.ne')
  have hc_pos : 0 < (R⁻¹) ^ (3 : ℕ) := pow_pos (inv_pos.mpr hR) 3
  change (volume.restrict (R • E)).map Ψ = _
  nth_rw 1 [← hpreΨ]
  rw [← he_inv.restrict_map, Measure.map_addHaar_smul volume (inv_ne_zero hR.ne'),
    finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr hc_pos), Measure.restrict_smul]

private lemma euc3_smul_apply (c : ℝ) (z : Euc3) (j : Fin 3) : (c • z) j = c * z j :=
  PiLp.smul_apply (fun _ : Fin 3 ↦ ℝ) c z j

private lemma piLp_smul_toLp {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) (f : Fin 3 → F) :
    c • WithLp.toLp 2 f = WithLp.toLp 2 (fun j ↦ c • f j) :=
  PiLp.ext fun j ↦ PiLp.smul_apply (fun _ : Fin 3 ↦ F) c (WithLp.toLp 2 f) j

private lemma sobolevDivW1p0L_coeFn_ae {E : Set Euc3} (hopen : IsOpen E)
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (u : W1p0Vec ⟨E, hopen⟩ (ENNReal.ofReal q)) :
    (sobolevDivW1p0L u : Euc3 → ℝ) =ᵐ[volume.restrict E]
      fun x ↦ ∑ j : Fin 3,
        (w1pPartialDerivLpL j (u j : W1p volume ⟨E, hopen⟩ (ENNReal.ofReal q)) : Euc3 → ℝ) x := by
  filter_upwards [sobolevDivW1pL_coeFn_ae (w1p0VecInclL u)] with x hx
  have h0 : (sobolevDivW1p0L u : Euc3 → ℝ) x = (sobolevDivW1pL (w1p0VecInclL u) : Euc3 → ℝ) x :=
    congrArg (fun f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E) ↦ (f : Euc3 → ℝ) x)
      (sobolevDivW1p0L_apply u)
  refine h0.trans (hx.trans (Finset.sum_congr rfl fun j _ ↦ ?_))
  exact congrArg (fun g ↦ (w1pPartialDerivLpL j g : Euc3 → ℝ) x) (w1p0VecInclL_apply u j)

private lemma w1p0Vec_div_ae_of_grad_scale {R : ℝ} (hR : 0 < R) {E : Set Euc3} (hopen : IsOpen E)
    {q : ℝ} (_hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (v : W1p0Vec ⟨E, hopen⟩ (ENNReal.ofReal q))
    (w : W1p0Vec ⟨R • E, hopen.smul₀ hR.ne'⟩ (ENNReal.ofReal q))
    (hw_grad : ∀ j : Fin 3, ∀ᵐ y ∂volume.restrict (R • E),
      W1p.gradient (w j : W1p volume ⟨R • E, hopen.smul₀ hR.ne'⟩ (ENNReal.ofReal q)) y =
        R⁻¹ • W1p.gradient (v j : W1p volume ⟨E, hopen⟩ (ENNReal.ofReal q)) (R⁻¹ • y)) :
    (sobolevDivW1p0L w : Euc3 → ℝ) =ᵐ[volume.restrict (R • E)]
      fun y ↦ R⁻¹ * (sobolevDivW1p0L v : Euc3 → ℝ) (R⁻¹ • y) := by
  let Ψ : Euc3 → Euc3 := fun y ↦ R⁻¹ • y
  have he_inv : MeasurableEmbedding Ψ := measurableEmbedding_const_smul₀ (inv_ne_zero hR.ne')
  have hac_inv : (volume.restrict (R • E)).map Ψ ≪ volume.restrict E :=
    smul_map_measure_inv hR E ▸ Measure.smul_absolutelyContinuous
  have hp_v (j : Fin 3) :
      ∀ᵐ y ∂volume.restrict (R • E),
        (w1pPartialDerivLpL j (w j : W1p volume ⟨R • E, hopen.smul₀ hR.ne'⟩
            (ENNReal.ofReal q)) : Euc3 → ℝ) y =
          R⁻¹ * (w1pPartialDerivLpL j (v j : W1p volume ⟨E, hopen⟩
            (ENNReal.ofReal q)) : Euc3 → ℝ) (R⁻¹ • y) := by
    have hp_pull := ae_comp_of_map_absolutelyContinuous he_inv.measurable.aemeasurable hac_inv
      (w1pPartialDerivLpL_apply_ae_coord j (v j : W1p volume ⟨E, hopen⟩ (ENNReal.ofReal q)))
    filter_upwards
      [w1pPartialDerivLpL_apply_ae_coord j
          (w j : W1p volume ⟨R • E, hopen.smul₀ hR.ne'⟩ (ENNReal.ofReal q)),
        hp_pull, hw_grad j] with y h1 h2 h3
    have h3j := (congrArg (fun z : Euc3 ↦ z j) h3).trans (euc3_smul_apply R⁻¹ _ j)
    exact h1.trans (h3j.trans (congrArg (R⁻¹ * ·) h2.symm))
  have hsum_w_eq := sobolevDivW1p0L_coeFn_ae (hopen.smul₀ hR.ne') w
  have hsum_v_eq := ae_comp_of_map_absolutelyContinuous he_inv.measurable.aemeasurable hac_inv
    (sobolevDivW1p0L_coeFn_ae hopen v)
  filter_upwards [hsum_w_eq, ae_all_iff.mpr hp_v, hsum_v_eq] with y hsum_w hcomp_v hsum_v
  exact hsum_w.trans ((Finset.sum_congr rfl fun j _ ↦ hcomp_v j).trans
    ((Finset.mul_sum Finset.univ _ _).symm.trans (congrArg (R⁻¹ * ·) hsum_v.symm)))

private lemma lp_norm_eq_of_smul_comp_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R q : ℝ} (hR : 0 < R) (hq : 0 < q) {E : Set Euc3}
    (Gw : Lp F (ENNReal.ofReal q) (volume.restrict (R • E)))
    (Gv : Lp F (ENNReal.ofReal q) (volume.restrict E))
    (hgrad_ae : ∀ᵐ y ∂volume.restrict (R • E),
      (Gw : Euc3 → F) y = R⁻¹ • (Gv : Euc3 → F) (R⁻¹ • y)) :
    ‖Gw‖ = R⁻¹ * (R⁻¹) ^ (-(3 : ℝ) / q) * ‖Gv‖ := by
  have hlp := lpNorm_comp_smul_eq (inv_pos.mpr hR) hq (R • E) (Gv : Euc3 → F)
  rw [inv_smul_smul₀ hR.ne' E, lpNorm, lpNorm, ← Lp.norm_def] at hlp
  rw [Lp.norm_def]
  change (eLpNorm (Gw : Euc3 → F) (ENNReal.ofReal q) (volume.restrict (R • E))).toReal = _
  rw [eLpNorm_congr_ae hgrad_ae,
    show (fun y : Euc3 ↦ R⁻¹ • (Gv : Euc3 → F) (R⁻¹ • y)) =
      R⁻¹ • (fun y : Euc3 ↦ (Gv : Euc3 → F) (R⁻¹ • y)) by rfl,
    eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.mpr hR.le),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hR.le), hlp, mul_assoc]

private lemma sobolevGradLpL_w1p0Vec_apply_ae {E : Set Euc3} (hopen : IsOpen E)
    {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)]
    (u : W1p0Vec ⟨E, hopen⟩ (ENNReal.ofReal q)) :
    ∀ᵐ x ∂volume.restrict E,
      (sobolevGradLpL (w1p0VecInclL u) : Euc3 → PiLp 2 (fun _ : Fin 3 ↦ Euc3)) x =
        WithLp.toLp 2 (fun j : Fin 3 ↦
          W1p.gradient (u j : W1p volume ⟨E, hopen⟩ (ENNReal.ofReal q)) x) := by
  filter_upwards [sobolevGradLpL_apply_ae (w1p0VecInclL u)] with x hx
  refine hx.trans (congrArg (WithLp.toLp 2) (funext fun j ↦ ?_))
  exact congrArg (fun g ↦ W1p.gradient g x) (w1p0VecInclL_apply u j)

private lemma w1p0Vec_norm_grad_of_grad_scale {R : ℝ} (hR : 0 < R) {E : Set Euc3} (hopen : IsOpen E)
    {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (v : W1p0Vec ⟨E, hopen⟩ (ENNReal.ofReal q))
    (w : W1p0Vec ⟨R • E, hopen.smul₀ hR.ne'⟩ (ENNReal.ofReal q))
    (hw_grad : ∀ j : Fin 3, ∀ᵐ y ∂volume.restrict (R • E),
      W1p.gradient (w j : W1p volume ⟨R • E, hopen.smul₀ hR.ne'⟩ (ENNReal.ofReal q)) y =
        R⁻¹ • W1p.gradient (v j : W1p volume ⟨E, hopen⟩ (ENNReal.ofReal q)) (R⁻¹ • y)) :
    ‖sobolevGradLpL (w1p0VecInclL w)‖ =
      R⁻¹ * (R⁻¹) ^ (-(3 : ℝ) / q) * ‖sobolevGradLpL (w1p0VecInclL v)‖ := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let Ψ : Euc3 → Euc3 := fun y ↦ R⁻¹ • y
  have he_inv : MeasurableEmbedding Ψ := measurableEmbedding_const_smul₀ (inv_ne_zero hR.ne')
  have hac_inv : (volume.restrict (R • E)).map Ψ ≪ volume.restrict E :=
    smul_map_measure_inv hR E ▸ Measure.smul_absolutelyContinuous
  have hgrad_pull := ae_comp_of_map_absolutelyContinuous he_inv.measurable.aemeasurable hac_inv
    (sobolevGradLpL_w1p0Vec_apply_ae hopen v)
  have hgrad_ae : ∀ᵐ y ∂volume.restrict (R • E),
      (sobolevGradLpL (w1p0VecInclL w) : Euc3 → PiLp 2 (fun _ : Fin 3 ↦ Euc3)) y =
        R⁻¹ • (sobolevGradLpL (w1p0VecInclL v) : Euc3 → PiLp 2 (fun _ : Fin 3 ↦ Euc3))
          (R⁻¹ • y) := by
    filter_upwards [sobolevGradLpL_w1p0Vec_apply_ae (hopen.smul₀ hR.ne') w,
      hgrad_pull, ae_all_iff.mpr hw_grad] with y hw_y hv_y hj_y
    have hvec :
        WithLp.toLp 2 (fun j : Fin 3 ↦
            W1p.gradient (w j : W1p volume ⟨R • E, hopen.smul₀ hR.ne'⟩ (ENNReal.ofReal q)) y) =
          R⁻¹ • WithLp.toLp 2 (fun j : Fin 3 ↦
            W1p.gradient (v j : W1p volume ⟨E, hopen⟩ (ENNReal.ofReal q)) (R⁻¹ • y)) :=
      (congrArg (WithLp.toLp 2) (funext hj_y)).trans (piLp_smul_toLp R⁻¹ _).symm
    exact hw_y.trans (hvec.trans (congrArg (fun z ↦ R⁻¹ • z) hv_y.symm))
  exact lp_norm_eq_of_smul_comp_ae hR hq0
    (sobolevGradLpL (w1p0VecInclL w)) (sobolevGradLpL (w1p0VecInclL v)) hgrad_ae

private lemma bogovskiiConstSet_subset_smul {R : ℝ} (hR : 0 < R) (E : Set Euc3) (q : ℝ) :
    bogovskiiConstSet E q ⊆ bogovskiiConstSet (R • E) q := by
  rintro C ⟨hC_nn, hE, hconn, hq, hbd_all⟩
  let hq_inst : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
  obtain ⟨B_E, hdiv_E, hgrad_E⟩ := @hbd_all hE.isOpen hq_inst
  let hRE := isBoundedLipschitzDomain_smul hR hE
  let hRE_conn := isConnected_smul R hconn
  let ΩE : Opens Euc3 := ⟨E, hE.isOpen⟩
  let ΩR : Opens Euc3 := ⟨R • E, hE.isOpen.smul₀ hR.ne'⟩
  let P := lpPullbackSmulZeroMeanL hR hE.isOpen hq
  let W := w1p0VecCompSmulL hR hE.isOpen hq
  let B_R : lpZeroMeanSubmodule ΩR (ENNReal.ofReal q) →L[ℝ] W1p0Vec ΩR (ENNReal.ofReal q) :=
    W.comp (B_E.comp P)
  have hdiv_R : ∀ f : lpZeroMeanSubmodule ΩR (ENNReal.ofReal q),
      sobolevDivW1p0L (B_R f) = (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (R • E))) := by
    intro f
    let Ψ : Euc3 → Euc3 := fun y ↦ R⁻¹ • y
    have he_inv : MeasurableEmbedding Ψ := measurableEmbedding_const_smul₀ (inv_ne_zero hR.ne')
    have hac_inv : (volume.restrict (R • E)).map Ψ ≪ volume.restrict E :=
      smul_map_measure_inv hR E ▸ Measure.smul_absolutelyContinuous
    have hv_div_ae : (sobolevDivW1p0L (B_E (P f)) : Euc3 → ℝ) =ᵐ[volume.restrict E]
        ((P f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E)) : Euc3 → ℝ) :=
      Lp.ext_iff.mp (hdiv_E (P f))
    have hpf_pull := ae_comp_of_map_absolutelyContinuous he_inv.measurable.aemeasurable hac_inv
      (lpPullbackSmulZeroMeanL_ae hR hE.isOpen hq f)
    have hv_pull := ae_comp_of_map_absolutelyContinuous he_inv.measurable.aemeasurable hac_inv
      hv_div_ae
    have hw_div_ae := w1p0Vec_div_ae_of_grad_scale hR hE.isOpen hq (B_E (P f))
      (W (B_E (P f))) (fun j ↦ w1p0VecCompSmulL_gradient_ae hR hE.isOpen hq (B_E (P f)) j)
    apply Lp.ext
    filter_upwards [hw_div_ae, hv_pull, hpf_pull] with y hw_y hv_y hpf_y
    change (sobolevDivW1p0L (W (B_E (P f))) : Euc3 → ℝ) y = _
    rw [hw_y, hv_y, hpf_y]
    simp only [Ψ, smul_inv_smul₀ hR.ne']
    exact inv_mul_cancel_left₀ hR.ne' _
  have hgrad_R : ∀ f : lpZeroMeanSubmodule ΩR (ENNReal.ofReal q),
      ‖sobolevGradLpL (w1p0VecInclL (B_R f))‖ ≤
        C * ‖(f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (R • E)))‖ := by
    intro f
    have hnorm_w := w1p0Vec_norm_grad_of_grad_scale hR hE.isOpen hq (B_E (P f))
      (W (B_E (P f))) (fun j ↦ w1p0VecCompSmulL_gradient_ae hR hE.isOpen hq (B_E (P f)) j)
    have hbd_v := hgrad_E (P f)
    have hnorm_pf := norm_lpPullbackSmulZeroMeanL hR hE.isOpen hq f
    have hfac1 : R⁻¹ * (R⁻¹) ^ (-(3 : ℝ) / q) * (R * R ^ (-(3 : ℝ) / q)) = 1 := by
      rw [Real.inv_rpow hR.le, ← Real.rpow_neg hR.le, neg_div, neg_neg]
      calc R⁻¹ * R ^ (3 / q) * (R * R ^ (-(3 / q)))
          = (R⁻¹ * R) * (R ^ (3 / q) * R ^ (-(3 / q))) := by ring
        _ = 1 * R ^ (3 / q + -(3 / q)) := by
            rw [inv_mul_cancel₀ hR.ne', ← Real.rpow_add hR]
        _ = 1 := by simp
    calc ‖sobolevGradLpL (w1p0VecInclL (B_R f))‖
        = R⁻¹ * (R⁻¹) ^ (-(3 : ℝ) / q) * ‖sobolevGradLpL (w1p0VecInclL (B_E (P f)))‖ := hnorm_w
      _ ≤ R⁻¹ * (R⁻¹) ^ (-(3 : ℝ) / q) *
            (C * (R * R ^ (-(3 : ℝ) / q) *
              ‖(f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (R • E)))‖)) := by
          gcongr; rwa [← hnorm_pf]
      _ = (R⁻¹ * (R⁻¹) ^ (-(3 : ℝ) / q) * (R * R ^ (-(3 : ℝ) / q))) *
            (C * ‖(f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (R • E)))‖) := by ring
      _ = C * ‖(f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (R • E)))‖ := by rw [hfac1, one_mul]
  exact ⟨hC_nn, hRE, hRE_conn, hq, fun hopen' hq1' ↦
    bogovskiiBoundProp_congr (hopen₁ := hE.isOpen.smul₀ hR.ne') (hopen₂ := hopen')
      (hq₁ := hq_inst) (hq₂ := hq1') ⟨B_R, hdiv_R, hgrad_R⟩⟩

/-- **Exact positive-dilation invariance of `bogovskiiOptimalConst` (Lemma 2.1):**
$C_{\mathrm{Bog}}(RE, q) = C_{\mathrm{Bog}}(E, q)$ for every $R > 0$. -/
theorem bogovskiiOptimalConst_smul_eq {R : ℝ} (hR : 0 < R)
    (E : Set (EuclideanSpace ℝ (Fin 3))) (q : ℝ) :
    bogovskiiOptimalConst (R • E) q = bogovskiiOptimalConst E q := by
  have hrev : bogovskiiConstSet (R • E) q ⊆ bogovskiiConstSet E q :=
    calc bogovskiiConstSet (R • E) q
        ⊆ bogovskiiConstSet (R⁻¹ • (R • E)) q :=
          bogovskiiConstSet_subset_smul (inv_pos.mpr hR) (R • E) q
      _ = bogovskiiConstSet E q := by rw [inv_smul_smul₀ hR.ne' E]
  rw [bogovskiiOptimalConst_def, bogovskiiOptimalConst_def,
    Subset.antisymm hrev (bogovskiiConstSet_subset_smul hR E q)]

/-- **Full Lemma 2.1 (`\label{Lem2.1}`):** for every bounded connected Lipschitz domain
$E \subset \mathbb{R}^3$ and every $1 < q < \infty$, $C_{\mathrm{Bog}}(E, q) > 0$ is
realized as a nonempty infimum-plus-one constant invariant under positive dilations $E \mapsto RE$,
and there exists a continuous linear operator $\mathrm{Bog} : L^q_0(E) \to W^{1,q}_0(E;
\mathbb{R}^3)$ with $\mathrm{div}(\mathrm{Bog}\,f) = f$ and
$\|\nabla(\mathrm{Bog}\,f)\|_{L^q(E)} \le C_{\mathrm{Bog}}(E, q)\|f\|_{L^q(E)}$. -/
theorem exists_bogovskii_boundedLipschitz_scaleInvariant
    {E : Set (EuclideanSpace ℝ (Fin 3))} (hE : IsBoundedLipschitzDomain E)
    (hconn : IsConnected E) {q : ℝ} (hq : 1 < q) :
    let Ω : Opens (EuclideanSpace ℝ (Fin 3)) := ⟨E, hE.isOpen⟩
    let _ : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq.le⟩
    0 < bogovskiiOptimalConst E q ∧
      (bogovskiiConstSet E q).Nonempty ∧
      (∀ {R : ℝ}, 0 < R → bogovskiiOptimalConst (R • E) q = bogovskiiOptimalConst E q) ∧
      ∃ B : lpZeroMeanSubmodule Ω (ENNReal.ofReal q) →L[ℝ] W1p0Vec Ω (ENNReal.ofReal q),
        (∀ f : lpZeroMeanSubmodule Ω (ENNReal.ofReal q),
          sobolevDivW1p0L (B f) = (f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E))) ∧
        (∀ f : lpZeroMeanSubmodule Ω (ENNReal.ofReal q),
          ‖sobolevGradLpL (w1p0VecInclL (B f))‖ ≤
            bogovskiiOptimalConst E q * ‖(f : Lp ℝ (ENNReal.ofReal q) (volume.restrict E))‖) :=
  ⟨bogovskiiOptimalConst_pos E q,
   bogovskiiConstSet_nonempty_of_isBoundedLipschitzDomain hE hconn hq,
   fun {_} hR ↦ bogovskiiOptimalConst_smul_eq hR E q,
   exists_bogovskii_isBoundedLipschitzDomain_optimal hE hconn hq⟩

end BogovskiiOptimalConst

end Papers.arxiv_2504_17285

end
end
