module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Chen, Shumo Cui, Kailiang Wu, Tao
   Xiong, Baoyue Yu, "Bound-Preserving WENO Schemes for Temple-class systems", arXiv:2510.04123,
   https://arxiv.org/abs/2510.04123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2510_04123.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Temple-Class Systems (ARZ and Sedimentation), Domain Inclusion, and Eulerian Reduction

Constructs the concrete `TempleLaw` instances for the Aw–Rascle–Zhang (ARZ) traffic model
(`γ > 0` and `γ = 0`) and the sedimentation model (Section 1.1 of `arXiv:2510.04123`), proves the
local-to-global invariant domain inclusion
`\mathcal{I}^{\mathrm{L}} \subseteq \mathcal{I}^{\mathrm{G}}`, formalizes the fixed-mesh
Eulerian reduction of the curvilinear system at `c = 0, J = 1` (with a counterexample to the
literal `c = 1, J = 1` typo in the source remark), and verifies joint non-vacuity of the
invariant domains.

## Main declarations

* `Papers.arxiv_2510_04123.arzPressure`, `Papers.arxiv_2510_04123.sedimentationPressure`:
  ARZ and sedimentation constitutive pressure functions.
* `Papers.arxiv_2510_04123.arzPosLaw`, `Papers.arxiv_2510_04123.arzZeroLaw`,
  `Papers.arxiv_2510_04123.sedimentationLaw`: verified `TempleLaw` instances satisfying
  Assumption 1.
* `Papers.arxiv_2510_04123.localInvariantDomain_subset_globalInvariantDomain`:
  `\mathcal{I}^{\mathrm{L}}(x, t, t₀) \subseteq \mathcal{I}^{\mathrm{G}}`.
* `Papers.arxiv_2510_04123.curvFlux_eulerian_reduction`,
  `Papers.arxiv_2510_04123.not_curvFlux_eulerian_reduction_one`: fixed-mesh reduction at
  `c = 0, J = 1` and counterexample for `c = 1, J = 1`.
* `Papers.arxiv_2510_04123.nonempty_omega_arzPos`,
  `Papers.arxiv_2510_04123.nonempty_omega_arzZero`,
  `Papers.arxiv_2510_04123.nonempty_omega_sedimentation`: joint non-vacuity witnesses.

## Source correspondence

* `paper.tex:289-312`: `arzPressure`, `sedimentationPressure`, `arzPosLaw`, `arzZeroLaw`,
  `sedimentationLaw`.
* `paper.tex:354`: `localInvariantDomain_subset_globalInvariantDomain`.
* `paper.tex:461-463`: `curvFlux_eulerian_reduction`,
  `not_curvFlux_eulerian_reduction_one`.

## Formalization Notes

* `paper.tex:462`: states `c ≡ 1` and `J ≡ 1` reduces the curvilinear system `\eqref{newsystem}`
  to `\eqref{TC}`; the actual Eulerian reduction requires `c ≡ 0` and `J ≡ 1` (see
  `not_curvFlux_eulerian_reduction_one` and `curvFlux_eulerian_reduction`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04123

open Set Real

/-! ### 1. Pressure Functions and Private Convexity Helpers -/

/-- ARZ traffic pressure `p(φ) = (v_ref / γ) φ^γ` for `γ > 0` and `v_ref log φ` for `γ = 0`
(`paper.tex:295-302`). -/
def arzPressure (vRef γ φ : ℝ) : ℝ :=
  if γ = 0 then vRef * Real.log φ else (vRef / γ) * φ ^ γ

/-- Definitional expansion of `arzPressure`. -/
theorem arzPressure_def (vRef γ φ : ℝ) :
    arzPressure vRef γ φ =
      if γ = 0 then vRef * Real.log φ else (vRef / γ) * φ ^ γ := by rfl

@[simp, grind =] lemma arzPressure_zero (vRef φ : ℝ) :
    arzPressure vRef 0 φ = vRef * Real.log φ := by
  rw [arzPressure_def]
  split_ifs with h
  · rfl
  · exact absurd rfl h

@[simp] lemma arzPressure_of_ne_zero (vRef : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (φ : ℝ) :
    arzPressure vRef γ φ = (vRef / γ) * φ ^ γ := by
  rw [arzPressure_def]; split_ifs with h
  · exact absurd h hγ
  · rfl

/-- Sedimentation constitutive function `p(φ) = (1 - φ)^2` (`paper.tex:311`). -/
def sedimentationPressure (φ : ℝ) : ℝ := (1 - φ) ^ 2

/-- Definitional expansion of `sedimentationPressure`. -/
theorem sedimentationPressure_def (φ : ℝ) :
    sedimentationPressure φ = (1 - φ) ^ 2 := by rfl

@[simp, grind =] lemma sedimentationPressure_apply (φ : ℝ) :
    sedimentationPressure φ = (1 - φ) ^ 2 := by rfl

private lemma convexOn_linear_mul (v : ℝ) {s : Set ℝ} (hs : Convex ℝ s) :
    ConvexOn ℝ s (fun φ : ℝ ↦ v * φ) :=
  ⟨hs, fun x _ y _ a b _ _ _ ↦ by ring_nf; rfl⟩

private lemma strictConvexOn_add_linear {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    (v : ℝ) : StrictConvexOn ℝ s (fun φ ↦ v * φ + f φ) :=
  (convexOn_linear_mul v hf.1).add_strictConvexOn hf

private lemma strictConvexOn_smul_pos {s : Set ℝ} {f : ℝ → ℝ} (hf : StrictConvexOn ℝ s f)
    {c : ℝ} (hc : 0 < c) : StrictConvexOn ℝ s (fun φ ↦ c * f φ) := by
  refine ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := hf.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h ⊢
  nlinarith

private lemma strictConvexOn_mul_log_Ioi :
    StrictConvexOn ℝ (Ioi 0) (fun φ : ℝ ↦ φ * Real.log φ) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0) ?_ ?_
  · exact continuousOn_id.mul (continuousOn_log.mono fun _ h ↦ ne_of_gt h)
  · rw [interior_Ioi]
    intro x hx y hy hxy
    have hdx : HasDerivAt (fun φ : ℝ ↦ φ * Real.log φ) (Real.log x + 1) x := by
      have h : HasDerivAt (fun φ : ℝ ↦ id φ * Real.log φ) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).mul (hasDerivAt_log (ne_of_gt hx))
      simpa [id_eq, mul_inv_cancel₀ (ne_of_gt hx), add_comm] using h
    have hdy : HasDerivAt (fun φ : ℝ ↦ φ * Real.log φ) (Real.log y + 1) y := by
      have h : HasDerivAt (fun φ : ℝ ↦ id φ * Real.log φ) (1 * Real.log y + y * y⁻¹) y :=
        (hasDerivAt_id y).mul (hasDerivAt_log (ne_of_gt hy))
      simpa [id_eq, mul_inv_cancel₀ (ne_of_gt hy), add_comm] using h
    rw [hdx.deriv, hdy.deriv]
    linarith [Real.log_lt_log hx hxy]

private lemma hasDerivAt_sedimentation_base {x : ℝ} (hx : 1 - x ≠ 0) :
    HasDerivAt (fun φ : ℝ ↦ φ / (1 - φ) ^ 2) ((1 + x) / (1 - x) ^ 3) x := by
  have hsub : HasDerivAt (fun φ : ℝ ↦ (1 : ℝ) - φ) (-1) x := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id x).neg.const_add (1 : ℝ))
  have hden : HasDerivAt (fun φ : ℝ ↦ (1 - φ) ^ 2) (2 * (1 - x) ^ 1 * (-1)) x :=
    hsub.pow 2
  have hq : HasDerivAt (fun φ : ℝ ↦ id φ / (1 - φ) ^ 2)
      ((1 * (1 - x) ^ 2 - x * (2 * (1 - x) ^ 1 * (-1))) / ((1 - x) ^ 2) ^ 2) x :=
    (hasDerivAt_id x).div hden (pow_ne_zero 2 hx)
  refine (hq.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun φ ↦ rfl)
  field_simp [hx]
  ring

private lemma strictConvexOn_sedimentation_base :
    StrictConvexOn ℝ (Ioo 0 1) (fun φ : ℝ ↦ φ / (1 - φ) ^ 2) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1) ?_ ?_
  · refine continuousOn_id.div ((continuousOn_const.sub continuousOn_id).pow 2) fun x hx ↦ ?_
    exact pow_ne_zero 2 (sub_pos.mpr hx.2).ne'
  · rw [interior_Ioo]
    intro x hx y hy hxy
    have hdx := hasDerivAt_sedimentation_base (sub_pos.mpr hx.2).ne'
    have hdy := hasDerivAt_sedimentation_base (sub_pos.mpr hy.2).ne'
    rw [hdx.deriv, hdy.deriv, div_lt_div_iff₀ (pow_pos (sub_pos.mpr hx.2) 3)
      (pow_pos (sub_pos.mpr hy.2) 3)]
    have h1 : 1 + x < 1 + y := by linarith
    have h2 : (1 - y) ^ 3 < (1 - x) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (sub_pos.mpr hy.2).le (by decide)
    have hp1 : 0 < 1 + x := by linarith [hx.1]
    have hp2 : 0 < (1 - y) ^ 3 := pow_pos (sub_pos.mpr hy.2) 3
    nlinarith

/-! ### 2. Concrete Temple-Class Law Instances -/

/-- The ARZ traffic model with `γ > 0` and reference velocity `v_ref > 0`
(`paper.tex:289-303`) satisfies `TempleLaw` (Assumption 1). -/
def arzPosLaw (vRef γ : ℝ) (hvRef : 0 < vRef) (hγ : 0 < γ) : TempleLaw where
  phiDomain := Ioi 0
  vDomain := univ
  vBoundDomain := univ
  yFn v φ := φ * (v + (vRef / γ) * φ ^ γ)
  vFn φ y := y / φ - (vRef / γ) * φ ^ γ
  dyDv _ φ := φ
  phiDomain_convex := convex_Ioi 0
  phiDomain_subset_Ioi := Subset.rfl
  Ioo_subset_phiDomain _ h := h.1
  vDomain_subset_vBound := Subset.rfl
  vFn_yFn v φ hφ := by
    have hφne : φ ≠ 0 := ne_of_gt hφ
    field_simp [hφne]
    ring
  yFn_vFn φ hφ y := by
    have hφne : φ ≠ 0 := ne_of_gt hφ
    field_simp [hφne]
    ring
  strictConvex_yFn v _ := by
    have hbase : StrictConvexOn ℝ (Ioi 0) (fun φ : ℝ ↦ φ ^ (γ + 1)) :=
      (strictConvexOn_rpow (by linarith : 1 < γ + 1)).subset Ioi_subset_Ici_self (convex_Ioi 0)
    have hsc := strictConvexOn_add_linear (strictConvexOn_smul_pos hbase (div_pos hvRef hγ)) v
    refine hsc.congr ?_
    intro φ hφ
    have hφne : φ ≠ 0 := ne_of_gt hφ
    dsimp only
    rw [Real.rpow_add_one hφne]
    ring
  convex_yFn v _ := by
    have hbase : StrictConvexOn ℝ (Ioi 0) (fun φ : ℝ ↦ φ ^ (γ + 1)) :=
      (strictConvexOn_rpow (by linarith : 1 < γ + 1)).subset Ioi_subset_Ici_self (convex_Ioi 0)
    have hsc := strictConvexOn_add_linear (strictConvexOn_smul_pos hbase (div_pos hvRef hγ)) v
    refine hsc.convexOn.congr ?_
    intro φ hφ
    have hφne : φ ≠ 0 := ne_of_gt hφ
    dsimp only
    rw [Real.rpow_add_one hφne]
    ring
  hasDerivAt_yFn φ _ v := by
    have h := (hasDerivAt_id v).add_const ((vRef / γ) * φ ^ γ)
    simpa [mul_one] using h.const_mul φ
  dyDv_pos _ hφ _ := hφ

/-- Unfolding `vFn` for `arzPosLaw`. -/
@[simp] lemma arzPosLaw_vFn (vRef γ : ℝ) (hvRef : 0 < vRef) (hγ : 0 < γ) (φ y : ℝ) :
    (arzPosLaw vRef γ hvRef hγ).vFn φ y = y / φ - (vRef / γ) * φ ^ γ := by rfl

/-- Unfolding `yFn` for `arzPosLaw`. -/
@[simp] lemma arzPosLaw_yFn (vRef γ : ℝ) (hvRef : 0 < vRef) (hγ : 0 < γ) (v φ : ℝ) :
    (arzPosLaw vRef γ hvRef hγ).yFn v φ = φ * (v + (vRef / γ) * φ ^ γ) := by rfl

/-- Unfolding `vBoundDomain` for `arzPosLaw`. -/
@[simp] lemma arzPosLaw_vBoundDomain (vRef γ : ℝ) (hvRef : 0 < vRef) (hγ : 0 < γ) :
    (arzPosLaw vRef γ hvRef hγ).vBoundDomain = univ := by rfl

/-- The ARZ traffic model with `γ = 0` and `v_ref > 0` (`paper.tex:295-303`)
satisfies `TempleLaw` (Assumption 1). -/
def arzZeroLaw (vRef : ℝ) (hvRef : 0 < vRef) : TempleLaw where
  phiDomain := Ioi 0
  vDomain := univ
  vBoundDomain := univ
  yFn v φ := φ * (v + vRef * Real.log φ)
  vFn φ y := y / φ - vRef * Real.log φ
  dyDv _ φ := φ
  phiDomain_convex := convex_Ioi 0
  phiDomain_subset_Ioi := Subset.rfl
  Ioo_subset_phiDomain _ h := h.1
  vDomain_subset_vBound := Subset.rfl
  vFn_yFn v φ hφ := by
    have hφne : φ ≠ 0 := ne_of_gt hφ
    field_simp [hφne]
    ring
  yFn_vFn φ hφ y := by
    have hφne : φ ≠ 0 := ne_of_gt hφ
    field_simp [hφne]
    ring
  strictConvex_yFn v _ := by
    have hsc :=
      strictConvexOn_add_linear (strictConvexOn_smul_pos strictConvexOn_mul_log_Ioi hvRef) v
    refine hsc.congr ?_
    intro φ _
    dsimp only
    ring
  convex_yFn v _ := by
    have hsc :=
      strictConvexOn_add_linear (strictConvexOn_smul_pos strictConvexOn_mul_log_Ioi hvRef) v
    refine hsc.convexOn.congr ?_
    intro φ _
    dsimp only
    ring
  hasDerivAt_yFn φ _ v := by
    have h := (hasDerivAt_id v).add_const (vRef * Real.log φ)
    simpa [mul_one] using h.const_mul φ
  dyDv_pos _ hφ _ := hφ

/-- Unfolding `vFn` for `arzZeroLaw`. -/
@[simp] lemma arzZeroLaw_vFn (vRef : ℝ) (hvRef : 0 < vRef) (φ y : ℝ) :
    (arzZeroLaw vRef hvRef).vFn φ y = y / φ - vRef * Real.log φ := by rfl

/-- Unfolding `yFn` for `arzZeroLaw`. -/
@[simp] lemma arzZeroLaw_yFn (vRef : ℝ) (hvRef : 0 < vRef) (v φ : ℝ) :
    (arzZeroLaw vRef hvRef).yFn v φ = φ * (v + vRef * Real.log φ) := by rfl

/-- Unfolding `vBoundDomain` for `arzZeroLaw`. -/
@[simp] lemma arzZeroLaw_vBoundDomain (vRef : ℝ) (hvRef : 0 < vRef) :
    (arzZeroLaw vRef hvRef).vBoundDomain = univ := by rfl

/-- The sedimentation model `v = (y / φ)(1 - φ)^2` (`paper.tex:306-312`) satisfies
`TempleLaw` on `φ ∈ (0, 1)`, with strict convexity for `v > 0` and convexity for `v ≥ 0`. -/
def sedimentationLaw : TempleLaw where
  phiDomain := Ioo 0 1
  vDomain := Ioi 0
  vBoundDomain := Ici 0
  yFn v φ := φ * v / (1 - φ) ^ 2
  vFn φ y := (y / φ) * (1 - φ) ^ 2
  dyDv _ φ := φ / (1 - φ) ^ 2
  phiDomain_convex := convex_Ioo 0 1
  phiDomain_subset_Ioi _ h := h.1
  Ioo_subset_phiDomain := Subset.rfl
  vDomain_subset_vBound := Ioi_subset_Ici_self
  vFn_yFn v φ hφ := by
    have hφ0 : φ ≠ 0 := ne_of_gt hφ.1
    have hφ1 : 1 - φ ≠ 0 := (sub_pos.mpr hφ.2).ne'
    field_simp [hφ0, hφ1]
  yFn_vFn φ hφ y := by
    have hφ0 : φ ≠ 0 := ne_of_gt hφ.1
    have hφ1 : 1 - φ ≠ 0 := (sub_pos.mpr hφ.2).ne'
    field_simp [hφ0, hφ1]
  strictConvex_yFn v hv := by
    refine (strictConvexOn_smul_pos strictConvexOn_sedimentation_base hv).congr ?_
    intro φ _
    dsimp only
    ring
  convex_yFn v hv := by
    rcases hv.eq_or_lt with rfl | hvpos
    · simpa using convexOn_const (0 : ℝ) (convex_Ioo (0 : ℝ) 1)
    · refine (strictConvexOn_smul_pos strictConvexOn_sedimentation_base hvpos).convexOn.congr ?_
      intro φ _
      dsimp only
      ring
  hasDerivAt_yFn φ _ v := by
    have h : HasDerivAt (fun w : ℝ ↦ (φ / (1 - φ) ^ 2) * w) (φ / (1 - φ) ^ 2) v := by
      simpa using (hasDerivAt_id v).const_mul (φ / (1 - φ) ^ 2)
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    ring
  dyDv_pos _ hφ _ := div_pos hφ.1 (pow_pos (sub_pos.mpr hφ.2) 2)

/-- Unfolding `vFn` for `sedimentationLaw`. -/
@[simp] lemma sedimentationLaw_vFn (φ y : ℝ) :
    sedimentationLaw.vFn φ y = (y / φ) * (1 - φ) ^ 2 := by rfl

/-- Unfolding `yFn` for `sedimentationLaw`. -/
@[simp] lemma sedimentationLaw_yFn (v φ : ℝ) :
    sedimentationLaw.yFn v φ = φ * v / (1 - φ) ^ 2 := by rfl

/-- Unfolding `vBoundDomain` for `sedimentationLaw`. -/
@[simp] lemma sedimentationLaw_vBoundDomain :
    sedimentationLaw.vBoundDomain = Ici 0 := by rfl

/-! ### 3. Local-to-Global Inclusion, Eulerian Reduction, and Non-Vacuity -/

/-- Local invariant domain `\mathcal{I}^{\mathrm{L}}(x, t, t₀)` is contained in the global
invariant domain `\mathcal{I}^{\mathrm{G}}` whenever `0 ≤ α * (t - t₀)` and initial values are
globally bounded (`paper.tex:354`). -/
theorem localInvariantDomain_subset_globalInvariantDomain (M : TempleLaw) (U₀ : ℝ → ℝ × ℝ)
    {x t t₀ α : ℝ} (hα : 0 ≤ α * (t - t₀))
    (hvBddBelow : BddBelow ((fun ξ ↦ M.vFn (U₀ ξ).1 (U₀ ξ).2) '' univ))
    (hvBddAbove : BddAbove ((fun ξ ↦ M.vFn (U₀ ξ).1 (U₀ ξ).2) '' univ))
    (hkBddBelow : BddBelow ((fun ξ ↦ kRatio (U₀ ξ)) '' univ))
    (hkBddAbove : BddAbove ((fun ξ ↦ kRatio (U₀ ξ)) '' univ)) :
    localInvariantDomain M U₀ x t t₀ α ⊆
      globalInvariantDomain M (globalVMin M U₀) (globalVMax M U₀)
        (globalKMin U₀) (globalKMax U₀) := by
  have hXne : (domainOfDetermination x t t₀ α).Nonempty := by
    refine ⟨x, ?_⟩
    rw [mem_domainOfDetermination_iff]
    exact ⟨by linarith, by linarith⟩
  have hSub : domainOfDetermination x t t₀ α ⊆ univ := subset_univ _
  have hvMin_le : globalVMin M U₀ ≤ localVMin M U₀ x t t₀ α := by
    rw [globalVMin_def, localVMin_def]
    exact csInf_le_csInf hvBddBelow (hXne.image _) (image_mono hSub)
  have hvMax_le : localVMax M U₀ x t t₀ α ≤ globalVMax M U₀ := by
    rw [localVMax_def, globalVMax_def]
    exact csSup_le_csSup hvBddAbove (hXne.image _) (image_mono hSub)
  have hkMin_le : globalKMin U₀ ≤ localKMin U₀ x t t₀ α := by
    rw [globalKMin_def, localKMin_def]
    exact csInf_le_csInf hkBddBelow (hXne.image _) (image_mono hSub)
  have hkMax_le : localKMax U₀ x t t₀ α ≤ globalKMax U₀ := by
    rw [localKMax_def, globalKMax_def]
    exact csSup_le_csSup hkBddAbove (hXne.image _) (image_mono hSub)
  intro U hU
  rw [localInvariantDomain_def, mem_globalInvariantDomain_iff] at hU
  rw [mem_globalInvariantDomain_iff]
  exact ⟨⟨hvMin_le.trans hU.1.1, hU.1.2.trans hvMax_le⟩,
    ⟨hkMin_le.trans hU.2.1, hU.2.2.trans hkMax_le⟩⟩

/-- When `c = 0` and `J = 1`, the curvilinear state `mkCurvState 1 U.1 U.2` and flux
`curvFlux M (mkCurvState 1 U.1 U.2) 0` simplify to the Eulerian state and flux
(`paper.tex:461-463`, repaired from `c ≡ 1` to `c ≡ 0`). -/
theorem curvFlux_eulerian_reduction (M : TempleLaw) (U : ℝ × ℝ) :
    mkCurvState 1 U.1 U.2 = (U.1, U.2, 1) ∧
      curvFlux M (mkCurvState 1 U.1 U.2) 0 = ((flux M U).1, (flux M U).2, 0) := by
  refine ⟨?_, ?_⟩
  · rw [mkCurvState_def, one_mul, one_mul]
  · rw [curvFlux_def, curvV_mkCurvState M one_ne_zero, curvPhi_mkCurvState one_ne_zero,
      curvY_mkCurvState one_ne_zero, flux_fst, flux_snd]
    simp

/-- Counterexample to the literal `c ≡ 1` remark (`paper.tex:462`): for `arzPosLaw 1 1` at
`U = (1/2, 1)` and `J = 1, c = 1`, `curvFlux` differs from `((flux M U).1, (flux M U).2, 0)`. -/
theorem not_curvFlux_eulerian_reduction_one :
    let M := arzPosLaw 1 1 zero_lt_one zero_lt_one
    let U : ℝ × ℝ := (1 / 2, 1)
    curvFlux M (mkCurvState 1 U.1 U.2) 1 ≠ ((flux M U).1, (flux M U).2, 0) := by
  intro M U h
  have h3 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) h
  simp only [curvFlux_two_two] at h3
  norm_num at h3

/-- Joint non-vacuity of `omega` for `arzPosLaw` on a non-degenerate interior state. -/
theorem nonempty_omega_arzPos :
    (omega (arzPosLaw 1 2 zero_lt_one (by positivity))
      (1 / 100) (1 / 2) 3 (1 / 4) 3).Nonempty := by
  refine ⟨mkCurvState 1 (1 / 2) 1, ?_⟩
  rw [mem_omega_iff, curvJ_mkCurvState, curvPhi_mkCurvState one_ne_zero,
    curvK_mkCurvState one_ne_zero (by norm_num), curvV_mkCurvState _ one_ne_zero, arzPosLaw_vFn]
  norm_num

/-- Joint non-vacuity of `omega` for `arzZeroLaw` on a non-degenerate interior state. -/
theorem nonempty_omega_arzZero :
    (omega (arzZeroLaw 1 zero_lt_one) (1 / 100) 0 4 0 4).Nonempty := by
  refine ⟨mkCurvState 1 (1 / 2) 1, ?_⟩
  rw [mem_omega_iff, curvJ_mkCurvState, curvPhi_mkCurvState one_ne_zero,
    curvK_mkCurvState one_ne_zero (by norm_num), curvV_mkCurvState _ one_ne_zero, arzZeroLaw_vFn]
  have hlog : Real.log (1 / 2) ∈ Icc (-1 : ℝ) 0 := by
    refine ⟨?_, Real.log_nonpos (by norm_num) (by norm_num)⟩
    rw [one_div, Real.log_inv, neg_le_iff_add_nonneg]
    have hexp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlog2 : Real.log 2 ≤ 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (by norm_num) hexp
    linarith
  norm_num
  constructor <;> linarith [hlog.1, hlog.2]

/-- Joint non-vacuity of `omega` for `sedimentationLaw` on a non-degenerate interior state. -/
theorem nonempty_omega_sedimentation :
    (omega sedimentationLaw (1 / 100) (1 / 2) 3 (1 / 8) 2).Nonempty := by
  refine ⟨mkCurvState 1 (1 / 2) 1, ?_⟩
  rw [mem_omega_iff, curvJ_mkCurvState, curvPhi_mkCurvState one_ne_zero,
    curvK_mkCurvState one_ne_zero (by norm_num), curvV_mkCurvState _ one_ne_zero,
    sedimentationLaw_vFn]
  norm_num

end Papers.arxiv_2510_04123
