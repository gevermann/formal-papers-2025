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

public import Papers.arxiv_2510_04123.HighOrderBP

import PaperLib.Analysis.Convex.PerspectiveRecession
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# High-Order Bound Preservation for Concrete Models and Step 3(g) Interface Synchronization

Formalizes smooth tangent support for the ARZ (`γ > 0`, `γ = 0`) and sedimentation models (via
the concave equivalent `gSed`), proves the end-to-end high-order bound-preservation theorems in
`approxLocalDomain` (both for arbitrary valid Step 2 shrink factors `r` and constructively via
`exists_step2_factor`), and formalizes Step 3(g) multi-cell interface synchronization
(`paper.tex:915-944`).

## Main declarations

* `Papers.arxiv_2510_04123.gSed`, `Papers.arxiv_2510_04123.gSed_nonpos_iff`,
  `Papers.arxiv_2510_04123.gSed_nonneg_iff`, `Papers.arxiv_2510_04123.concaveOn_gSed`:
  concave velocity level-set surrogate repairing `hFunSed` (`paper.tex:806, 810`).
* `Papers.arxiv_2510_04123.step2VertexScaled`,
  `Papers.arxiv_2510_04123.step2VertexScaled_def`: scaled Step 2 vertices.
* `Papers.arxiv_2510_04123.highOrderStep_arzPos_mem_approxLocalDomain`,
  `Papers.arxiv_2510_04123.exists_highOrderStep_arzPos_mem_approxLocalDomain`,
  `Papers.arxiv_2510_04123.highOrderStep_arzZero_mem_approxLocalDomain`,
  `Papers.arxiv_2510_04123.exists_highOrderStep_arzZero_mem_approxLocalDomain`,
  `Papers.arxiv_2510_04123.highOrderStep_sedimentation_mem_approxLocalDomain`,
  `Papers.arxiv_2510_04123.exists_highOrderStep_sedimentation_mem_approxLocalDomain`:
  end-to-end high-order bound preservation for ARZ (`γ > 0`, `γ = 0`) and sedimentation.
* `Papers.arxiv_2510_04123.step3Neighbors`, `Papers.arxiv_2510_04123.step3ActiveKStar`,
  `Papers.arxiv_2510_04123.step3UpdateFaces`,
  `Papers.arxiv_2510_04123.step3NextActiveSet`,
  `Papers.arxiv_2510_04123.step3_worklist_step_mem`,
  `Papers.arxiv_2510_04123.step3_sync_mem_approxLocalDomain`,
  `Papers.arxiv_2510_04123.step3_zero_fixed_point`,
  `Papers.arxiv_2510_04123.step3_exists_pos_sync`: Step 3(g) neighborhood-localized
  interface synchronization and global multi-cell BP invariant.

## Source correspondence

* `paper.tex:805-810, 823-945`: all concrete model theorems and Step 3(g) synchronization.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04123

open Set

/-! ### 1. Smooth Level-Set Derivatives & Concave Sedimentation Surrogate -/

private noncomputable def projU1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

private noncomputable def projU2 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

private noncomputable def projU3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

@[simp] private lemma projU1_apply (V : ℝ × ℝ × ℝ) : projU1 V = V.1 := by rfl
@[simp] private lemma projU2_apply (V : ℝ × ℝ × ℝ) : projU2 V = V.2.1 := by rfl
@[simp] private lemma projU3_apply (V : ℝ × ℝ × ℝ) : projU3 V = V.2.2 := by rfl

private lemma convex_curvUnitDomain :
    Convex ℝ {W : ℝ × ℝ × ℝ | 0 < curvJ W ∧ curvPhi W ∈ Ioo 0 1} := by
  have heq : {W : ℝ × ℝ × ℝ | 0 < curvJ W ∧ curvPhi W ∈ Ioo 0 1} =
      {W : ℝ × ℝ × ℝ | 0 < W.2.2 ∧ 0 < W.1 ∧ W.1 < W.2.2} := by
    ext W
    simp only [mem_ofPred_eq, curvJ_def, curvPhi_def, mem_Ioo]
    exact ⟨fun ⟨hJ, h1, h2⟩ ↦ ⟨hJ, (div_pos_iff_of_pos_right hJ).mp h1, (div_lt_one hJ).mp h2⟩,
      fun ⟨hJ, h1, h2⟩ ↦ ⟨hJ, div_pos h1 hJ, (div_lt_one hJ).mpr h2⟩⟩
  rw [heq]
  intro W₁ hW₁ W₂ hW₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
    smul_eq_mul] at hW₁ hW₂ ⊢
  rcases ha.eq_or_lt with rfl | ha'
  · simpa [show b = 1 by linarith] using hW₂
  · rcases hb.eq_or_lt with rfl | hb'
    · simpa [show a = 1 by linarith] using hW₁
    · refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma hasFDerivAt_hFunARZPos {vRef γ : ℝ} (hγ : 0 < γ) (s : ℝ)
    {U : ℝ × ℝ × ℝ} (hU1 : 0 < U.1) (hU3 : 0 < U.2.2) :
    ∃ df : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (fun V ↦ hFunARZ vRef γ V s) df U := by
  let fn1 : (ℝ × ℝ × ℝ) → ℝ := fun V ↦ V.1 ^ (γ + 1)
  let fn3 : (ℝ × ℝ × ℝ) → ℝ := fun V ↦ V.2.2 ^ (-γ)
  let dfn1 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ((γ + 1) * U.1 ^ (γ + 1 - 1)) • projU1
  let dfn3 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ := ((-γ) * U.2.2 ^ (-γ - 1)) • projU3
  have hd1 : HasFDerivAt fn1 dfn1 U :=
    (projU1.hasFDerivAt (x := U)).rpow_const (Or.inl hU1.ne')
  have hd3 : HasFDerivAt fn3 dfn3 U :=
    (projU3.hasFDerivAt (x := U)).rpow_const (Or.inl hU3.ne')
  have hd_prod := hd1.mul hd3
  have hd_main := ((projU2.hasFDerivAt (x := U)).sub
    ((projU1.hasFDerivAt (x := U)).const_mul s)).sub (hd_prod.const_mul (vRef / γ))
  refine ⟨_, hd_main.congr_of_eventuallyEq ?_⟩
  have hopen : IsOpen {V : ℝ × ℝ × ℝ | 0 < V.1 ∧ 0 < V.2.2} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd.snd)
  filter_upwards [hopen.mem_nhds ⟨hU1, hU3⟩] with V hV
  have hV1 : 0 < V.1 := hV.1
  have hV3 : 0 < V.2.2 := hV.2
  dsimp only [Pi.sub_apply, Pi.mul_apply, fn1, fn3]
  simp only [projU1_apply, projU2_apply]
  rw [hFunARZ_def, arzPressure_of_ne_zero vRef hγ.ne', curvPhi_def,
    Real.div_rpow hV1.le hV3.le, Real.rpow_add_one hV1.ne', Real.rpow_neg hV3.le]
  field_simp [hV3.ne']
  ring

private lemma hasFDerivAt_hFunARZZero (vRef s : ℝ) {U : ℝ × ℝ × ℝ}
    (hU1 : 0 < U.1) (hU3 : 0 < U.2.2) :
    ∃ df : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (fun V ↦ hFunARZ vRef 0 V s) df U := by
  have hlog1 : HasFDerivAt (fun V : ℝ × ℝ × ℝ ↦ Real.log V.1) (U.1⁻¹ • projU1) U :=
    (projU1.hasFDerivAt (x := U)).log hU1.ne'
  have hlog3 : HasFDerivAt (fun V : ℝ × ℝ × ℝ ↦ Real.log V.2.2) (U.2.2⁻¹ • projU3) U :=
    (projU3.hasFDerivAt (x := U)).log hU3.ne'
  have hd_main := ((projU2.hasFDerivAt (x := U)).sub
    ((projU1.hasFDerivAt (x := U)).const_mul s)).sub
    (((projU1.hasFDerivAt (x := U)).mul (hlog1.sub hlog3)).const_mul vRef)
  refine ⟨_, hd_main.congr_of_eventuallyEq ?_⟩
  have hopen : IsOpen {V : ℝ × ℝ × ℝ | 0 < V.1 ∧ 0 < V.2.2} :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd.snd)
  filter_upwards [hopen.mem_nhds ⟨hU1, hU3⟩] with V hV
  dsimp only [Pi.sub_apply, Pi.mul_apply]
  simp only [projU1_apply, projU2_apply]
  rw [hFunARZ_def, arzPressure_zero, curvPhi_def, Real.log_div hV.1.ne' hV.2.ne']
  ring

/-- Concave equivalent velocity level-set function `gSed s U = Jy - s * (Jφ) * J^2 / (J - Jφ)^2`
for the sedimentation model (`paper.tex:806, 810` repair): has identical signs with `hFunSed U s`
on `0 < curvJ U` and `curvPhi U ∈ Ioo 0 1` while being genuinely concave when `0 ≤ s`. -/
def gSed (s : ℝ) (U : ℝ × ℝ × ℝ) : ℝ :=
  U.2.1 - s * U.1 * U.2.2 ^ 2 / (U.2.2 - U.1) ^ 2

/-- Definitional expansion of `gSed`. -/
theorem gSed_def (s : ℝ) (U : ℝ × ℝ × ℝ) :
    gSed s U = U.2.1 - s * U.1 * U.2.2 ^ 2 / (U.2.2 - U.1) ^ 2 := by rfl

/-- Evaluation formula for `gSed`. -/
@[simp, grind =] lemma gSed_apply (s : ℝ) (U : ℝ × ℝ × ℝ) :
    gSed s U = U.2.1 - s * U.1 * U.2.2 ^ 2 / (U.2.2 - U.1) ^ 2 := by rfl

private lemma mul_nonpos_iff_of_pos_left' {a b : ℝ} (ha : 0 < a) : a * b ≤ 0 ↔ b ≤ 0 :=
  ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos ha.le h⟩

private lemma gSed_eq_mul_hFunSed {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : curvPhi U ∈ Ioo 0 1)
    (s : ℝ) :
    gSed s U = (U.2.2 / (U.2.2 - U.1)) ^ 2 * hFunSed U s := by
  rw [curvJ_def] at hJ
  rw [curvPhi_def, mem_Ioo] at hφ
  have hlt : U.1 < U.2.2 := (div_lt_one hJ).mp hφ.2
  have hsub : U.2.2 - U.1 ≠ 0 := (sub_pos.mpr hlt).ne'
  rw [gSed_def, hFunSed_def, sedimentationPressure_apply, curvPhi_def]
  field_simp [hJ.ne', hsub]

/-- Equivalence `gSed s U ≤ 0 ↔ curvV sedimentationLaw U ≤ s` on `0 < curvJ U` and
`curvPhi U ∈ Ioo 0 1`. -/
lemma gSed_nonpos_iff {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : curvPhi U ∈ Ioo 0 1) (s : ℝ) :
    gSed s U ≤ 0 ↔ curvV sedimentationLaw U ≤ s := by
  rw [gSed_eq_mul_hFunSed hJ hφ s]
  have hJ' : 0 < U.2.2 := curvJ_def U ▸ hJ
  have hφ' : U.1 / U.2.2 ∈ Ioo 0 1 := curvPhi_def U ▸ hφ
  have hlt : U.1 < U.2.2 := (div_lt_one hJ').mp hφ'.2
  have hpos : 0 < (U.2.2 / (U.2.2 - U.1)) ^ 2 := pow_pos (div_pos hJ' (sub_pos.mpr hlt)) 2
  rw [mul_nonpos_iff_of_pos_left' hpos]
  exact hFunSed_nonpos_iff hJ hφ s

/-- Equivalence `0 ≤ gSed s U ↔ s ≤ curvV sedimentationLaw U` on `0 < curvJ U` and
`curvPhi U ∈ Ioo 0 1`. -/
lemma gSed_nonneg_iff {U : ℝ × ℝ × ℝ} (hJ : 0 < curvJ U) (hφ : curvPhi U ∈ Ioo 0 1) (s : ℝ) :
    0 ≤ gSed s U ↔ s ≤ curvV sedimentationLaw U := by
  rw [gSed_eq_mul_hFunSed hJ hφ s]
  have hJ' : 0 < U.2.2 := curvJ_def U ▸ hJ
  have hφ' : U.1 / U.2.2 ∈ Ioo 0 1 := curvPhi_def U ▸ hφ
  have hlt : U.1 < U.2.2 := (div_lt_one hJ').mp hφ'.2
  have hpos : 0 < (U.2.2 / (U.2.2 - U.1)) ^ 2 := pow_pos (div_pos hJ' (sub_pos.mpr hlt)) 2
  rw [mul_nonneg_iff_of_pos_left hpos]
  exact hFunSed_nonneg_iff hJ hφ s

/-- Concavity of `gSed s` on `{U | 0 < curvJ U ∧ curvPhi U ∈ Ioo 0 1}` for all `s ≥ 0`. -/
theorem concaveOn_gSed {s : ℝ} (hs : 0 ≤ s) :
    ConcaveOn ℝ {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ Ioo 0 1} (gSed s) := by
  have hDom := convex_curvUnitDomain
  have hconv_base : ConvexOn ℝ (Ioo 0 1) (fun φ : ℝ ↦ φ * s / (1 - φ) ^ 2) := by
    have hbase : StrictConvexOn ℝ (Ioo 0 1) (fun φ : ℝ ↦ φ / (1 - φ) ^ 2) := by
      refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo 0 1) ?_ ?_
      · exact continuousOn_id.div ((continuousOn_const.sub continuousOn_id).pow 2)
          fun x hx ↦ pow_ne_zero 2 (sub_pos.mpr hx.2).ne'
      · rw [interior_Ioo]
        intro x hx y hy hxy
        have hd : ∀ z ∈ Ioo (0 : ℝ) 1,
            HasDerivAt (fun φ : ℝ ↦ φ / (1 - φ) ^ 2) ((1 + z) / (1 - z) ^ 3) z := by
          intro z hz
          have hz1 : 1 - z ≠ 0 := (sub_pos.mpr hz.2).ne'
          have hsub : HasDerivAt (fun φ : ℝ ↦ (1 : ℝ) - φ) (-1) z := by
            simpa [sub_eq_add_neg] using ((hasDerivAt_id z).neg.const_add (1 : ℝ))
          have hq := (hasDerivAt_id z).div (hsub.pow 2) (pow_ne_zero 2 hz1)
          refine (hq.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
          dsimp only [id_eq, Pi.div_apply, Pi.pow_apply]
          field_simp [hz1]; ring
        rw [(hd x hx).deriv, (hd y hy).deriv,
          div_lt_div_iff₀ (pow_pos (sub_pos.mpr hx.2) 3) (pow_pos (sub_pos.mpr hy.2) 3)]
        have hp1 : 0 < 1 + x := by linarith [hx.1]
        have hp2 : 0 < (1 - y) ^ 3 := pow_pos (sub_pos.mpr hy.2) 3
        have h1 : 1 + x < 1 + y := by linarith
        have h2 : (1 - y) ^ 3 < (1 - x) ^ 3 :=
          pow_lt_pow_left₀ (by linarith) (sub_pos.mpr hy.2).le (by decide)
        nlinarith
    exact (hbase.convexOn.smul hs).congr fun φ _ ↦ by dsimp only [smul_eq_mul]; ring
  let proj : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun U ↦ (U.1, U.2.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hPersp := (TauCeti.convexOn_realPerspective hconv_base).comp_linearMap proj
  have hPre : {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ Ioo 0 1} ⊆
      proj ⁻¹' {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Ioo 0 1} := by
    intro U hU
    simp only [mem_preimage, proj, LinearMap.coe_mk, AddHom.coe_mk, mem_ofPred_eq, smul_eq_mul,
      ← div_eq_inv_mul]
    exact ⟨curvJ_def U ▸ hU.1, curvPhi_def U ▸ hU.2⟩
  have hPersp' := hPersp.subset hPre hDom
  have hLin : ConcaveOn ℝ {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ Ioo 0 1}
      (fun U : ℝ × ℝ × ℝ ↦ U.2.1) :=
    ⟨hDom, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; rfl⟩
  refine (hLin.add hPersp'.neg).congr fun U hU ↦ ?_
  have hJ : 0 < U.2.2 := curvJ_def U ▸ hU.1
  have hφ : curvPhi U ∈ Ioo 0 1 := hU.2
  rw [curvPhi_def] at hφ
  have h1 : 0 < 1 - U.1 / U.2.2 := sub_pos.mpr hφ.2
  dsimp only [Pi.add_apply, Pi.neg_apply, Function.comp_apply, proj, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [TauCeti.realPerspective_of_pos _ (p := (U.1, U.2.2)) hJ, smul_eq_mul, inv_mul_eq_div,
    gSed_def]
  field_simp [hJ.ne', h1.ne']
  ring

private lemma hasFDerivAt_gSed (s : ℝ) {U : ℝ × ℝ × ℝ} (hlt : U.1 < U.2.2) :
    ∃ df : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (gSed s) df U := by
  have hden0 : (U.2.2 - U.1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_pos.mpr hlt).ne'
  have hnum := ((projU1.hasFDerivAt (x := U)).const_mul s).mul
    ((projU3.hasFDerivAt (x := U)).pow 2)
  have hden := ((projU3.hasFDerivAt (x := U)).sub (projU1.hasFDerivAt (x := U))).pow 2
  have hinv := (hasDerivAt_inv hden0).comp_hasFDerivAt U hden
  have hd := (projU2.hasFDerivAt (x := U)).sub (hnum.mul hinv)
  refine ⟨_, hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun V ↦ ?_)⟩
  dsimp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
  simp only [projU1_apply, projU2_apply, projU3_apply]
  rw [gSed_def, div_eq_mul_inv]

private lemma affineMap_hasFDerivAt (L : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ × ℝ)) (b : ℝ × ℝ) :
    HasFDerivAt (fun θ ↦ L θ) L.linear.toContinuousLinearMap b := by
  have hd := ((L.linear.toContinuousLinearMap).hasFDerivAt (x := b)).const_add (L 0)
  refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ ?_)
  have hmap := (L.map_vadd 0 θ).trans (add_comm _ _)
  simpa [vadd_eq_add, add_zero] using hmap

/-! ### 2. Abstract Concave Step 2–3 Glue and Concrete Model Theorems -/

private lemma smul_step2Vertex_mem_rectStep1 {dτ dξ ε kMin kMax eps1 : ℝ}
    {U : ℝ × ℝ × ℝ} {vCurr vNext : ℝ} {GhatM GhatP : ℝ × ℝ × ℝ}
    (hb : have b := lambdaStep1 dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP
      0 ≤ b.1 ∧ b.1 ≤ 1 ∧ 0 ≤ b.2 ∧ b.2 ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (i : Fin 3) :
    let b1 := lambdaStep1 dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP
    t • step2Vertices b1.1 b1.2 i ∈
      rectStep1 dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP := by
  intro b1
  rw [rectStep1_def, mem_rectBox_iff]
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · change (t • step2Vertices b1.1 b1.2 0).1 ∈ Icc 0 b1.1 ∧
      (t • step2Vertices b1.1 b1.2 0).2 ∈ Icc 0 b1.2
    simp only [step2Vertices_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero]
    exact ⟨⟨mul_nonneg ht.1 hb.1, mul_le_of_le_one_left hb.1 ht.2⟩, ⟨le_rfl, hb.2.2.1⟩⟩
  · change (t • step2Vertices b1.1 b1.2 1).1 ∈ Icc 0 b1.1 ∧
      (t • step2Vertices b1.1 b1.2 1).2 ∈ Icc 0 b1.2
    simp only [step2Vertices_one, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨⟨mul_nonneg ht.1 hb.1, mul_le_of_le_one_left hb.1 ht.2⟩,
      ⟨mul_nonneg ht.1 hb.2.2.1, mul_le_of_le_one_left hb.2.2.1 ht.2⟩⟩
  · change (t • step2Vertices b1.1 b1.2 2).1 ∈ Icc 0 b1.1 ∧
      (t • step2Vertices b1.1 b1.2 2).2 ∈ Icc 0 b1.2
    simp only [step2Vertices_two, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero]
    exact ⟨⟨le_rfl, hb.1⟩,
      ⟨mul_nonneg ht.1 hb.2.2.1, mul_le_of_le_one_left hb.2.2.1 ht.2⟩⟩
  · omega

/-- Scaled Step 2 polygon vertex `b_i = r_i a_i` (`paper.tex:901`). -/
def step2VertexScaled (dτ dξ ε kMin kMax eps1 : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) (r : Fin 3 → ℝ) (i : Fin 3) : ℝ × ℝ :=
  let b1 := lambdaStep1 dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP
  r i • step2Vertices b1.1 b1.2 i

/-- Definitional expansion of `step2VertexScaled`. -/
theorem step2VertexScaled_def (dτ dξ ε kMin kMax eps1 : ℝ) (U : ℝ × ℝ × ℝ) (vCurr vNext : ℝ)
    (GhatM GhatP : ℝ × ℝ × ℝ) (r : Fin 3 → ℝ) (i : Fin 3) :
    step2VertexScaled dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP r i =
      let b1 := lambdaStep1 dτ dξ ε kMin kMax eps1 U vCurr vNext GhatM GhatP
      r i • step2Vertices b1.1 b1.2 i := by rfl

private theorem highOrderStep_mem_approxLocalDomain_of_concave
    (M : TempleLaw) (H : (ℝ × ℝ × ℝ) → ℝ)
    (hH_conc : ConcaveOn ℝ {U : ℝ × ℝ × ℝ | 0 < curvJ U ∧ curvPhi U ∈ Ioo 0 1} H)
    (hH_deriv : ∀ U : ℝ × ℝ × ℝ, 0 < curvJ U → curvPhi U ∈ Ioo 0 1 →
      ∃ dU : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt H dU U)
    {dτ dξ ε eps1 : ℝ}
    (hdτ : 0 < dτ) (hdξ : 0 < dξ) (heps : 0 < eps1) (hε : 0 ≤ ε)
    (x : Fin 3 → ℝ) (U_stencil : Fin 3 → ℝ × ℝ × ℝ) (vCurr vNext : ℝ) (GhatM GhatP : ℝ × ℝ × ℝ)
    (hFO : firstOrderStep dτ dξ (U_stencil 1) vCurr vNext ∈
      omega1 ε (approxLocalKMin ε x U_stencil) (approxLocalKMax ε x U_stencil))
    (hvFO : curvV M (firstOrderStep dτ dξ (U_stencil 1) vCurr vNext) ∈
      Icc (approxLocalVMin M ε x U_stencil) (approxLocalVMax M ε x U_stencil))
    (hvMin : approxLocalVMin M ε x U_stencil ∈ M.vBoundDomain)
    (r : Fin 3 → ℝ) (hr : ∀ i : Fin 3, r i ∈ Icc 0 1)
    (hb2 : ∀ i : Fin 3,
      let bi := step2VertexScaled dτ dξ ε (approxLocalKMin ε x U_stencil)
        (approxLocalKMax ε x U_stencil) eps1 (U_stencil 1) vCurr vNext GhatM GhatP r i
      limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP bi.1 bi.2 ∈
        omega2 M ε (approxLocalVMin M ε x U_stencil))
    (hs_match : ∀ U : ℝ × ℝ × ℝ, 0 < curvJ U → curvPhi U ∈ Ioo 0 1 →
      (H U ≤ 0 ↔ curvV M U ≤ approxLocalVMax M ε x U_stencil)) :
    let b1 := lambdaStep1 dτ dξ ε (approxLocalKMin ε x U_stencil)
      (approxLocalKMax ε x U_stencil) eps1 (U_stencil 1) vCurr vNext GhatM GhatP
    let r2 := step2Bounds b1.1 b1.2 r
    ∃ lM3 ∈ Icc 0 r2.1, ∃ lP3 ∈ Icc 0 r2.2, ∀ θ ∈ rectBox lM3 lP3,
      limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP θ.1 θ.2 ∈
        approxLocalDomain M ε x U_stencil := by
  intro b1 b2
  let kMin_loc := approxLocalKMin ε x U_stencil
  let kMax_loc := approxLocalKMax ε x U_stencil
  let vMin_loc := approxLocalVMin M ε x U_stencil
  let vMax_loc := approxLocalVMax M ε x U_stencil
  let U := U_stencil 1
  let L := limitedStepAffineMap dτ dξ U vCurr vNext GhatM GhatP
  let D : Set (ℝ × ℝ) := L ⁻¹' {W : ℝ × ℝ × ℝ | 0 < curvJ W ∧ curvPhi W ∈ Ioo 0 1}
  have hb1_bounds := lambdaStep1_bounds hdτ hdξ heps hε GhatM GhatP hFO
  have hb2_0 : 0 ≤ b2.1 ∧ 0 ≤ b2.2 := by
    rw [show b2 = step2Bounds b1.1 b1.2 r from rfl, step2Bounds_apply]
    exact ⟨mul_nonneg (le_min (hr 0).1 (hr 1).1) hb1_bounds.1,
      mul_nonneg (le_min (hr 1).1 (hr 2).1) hb1_bounds.2.2.1⟩
  have h0_mem12 : limitedStep dτ dξ U vCurr vNext GhatM GhatP 0 0 ∈
      omega1 ε kMin_loc kMax_loc ∧
      limitedStep dτ dξ U vCurr vNext GhatM GhatP 0 0 ∈ omega2 M ε vMin_loc := by
    have h0eq : limitedStep dτ dξ U vCurr vNext GhatM GhatP 0 0 =
        firstOrderStep dτ dξ U vCurr vNext := by
      rw [limitedStep_zero_zero, firstOrderStep_apply]
    rw [h0eq]
    refine ⟨hFO, ?_⟩
    rw [mem_omega1_iff] at hFO
    rw [mem_omega2_iff]
    exact ⟨hFO.1, M.Ioo_subset_phiDomain hFO.2.1, hvFO.1⟩
  have hb_mem12 : ∀ i : Fin 3,
      let bi := r i • step2Vertices b1.1 b1.2 i
      limitedStep dτ dξ U vCurr vNext GhatM GhatP bi.1 bi.2 ∈ omega1 ε kMin_loc kMax_loc ∧
        limitedStep dτ dξ U vCurr vNext GhatM GhatP bi.1 bi.2 ∈ omega2 M ε vMin_loc := by
    intro i bi
    have hS1 : bi ∈ rectStep1 dτ dξ ε kMin_loc kMax_loc eps1 U vCurr vNext GhatM GhatP :=
      smul_step2Vertex_mem_rectStep1 hb1_bounds (hr i) i
    exact ⟨limitedStep_mem_omega1_of_step1 hdτ hdξ heps hε hFO hS1,
      by simpa only [step2VertexScaled_def] using hb2 i⟩
  have hS2_mem12 : ∀ θ ∈ rectBox b2.1 b2.2,
      limitedStep dτ dξ U vCurr vNext GhatM GhatP θ.1 θ.2 ∈ omega1 ε kMin_loc kMax_loc ∧
        limitedStep dτ dξ U vCurr vNext GhatM GhatP θ.1 θ.2 ∈ omega2 M ε vMin_loc := by
    intro θ hθ
    have hθ' : θ ∈ rectStep2 b1.1 b1.2 r := by
      rw [rectStep2_def]; exact hθ
    exact limitedStep_step2_mem_omega1_and_omega2 M hε hb1_bounds.1 hb1_bounds.2.2.1
      hvMin U vCurr vNext GhatM GhatP hr h0_mem12 hb_mem12 hθ'
  have hsubD : rectBox b2.1 b2.2 ⊆ D := by
    intro θ hθ
    have h1 := (hS2_mem12 θ hθ).1
    rw [mem_omega1_iff] at h1
    rw [mem_preimage, limitedStepAffineMap_apply]
    exact ⟨hε.trans_lt h1.1, h1.2.1⟩
  have hf_conc : ConcaveOn ℝ D (fun θ ↦ H (L θ)) := hH_conc.comp_affineMap L
  have hf_deriv : ∀ b ∈ D, ∃ df : (ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (fun θ ↦ H (L θ)) df b := by
    intro b hb
    rw [mem_preimage] at hb
    obtain ⟨dU, hdU⟩ := hH_deriv (L b) hb.1 hb.2
    exact ⟨dU.comp L.linear.toContinuousLinearMap, hdU.comp b (affineMap_hasFDerivAt L b)⟩
  have hf_cont : ContinuousOn (fun θ ↦ H (L θ)) (rectBox b2.1 b2.2) := fun θ hθ ↦ by
    obtain ⟨df, hdf⟩ := hf_deriv θ (hsubD hθ)
    exact hdf.continuousAt.continuousWithinAt
  have hf0 : H (L (0, 0)) ≤ 0 := by
    have h0D := hsubD (zero_mem_rectBox hb2_0.1 hb2_0.2)
    rw [mem_preimage] at h0D
    rw [hs_match (L (0, 0)) h0D.1 h0D.2]
    have hL0 : L (0, 0) = firstOrderStep dτ dξ U vCurr vNext := by
      rw [limitedStepAffineMap_apply, limitedStep_zero_zero, firstOrderStep_apply]
    rw [hL0]
    exact hvFO.2
  obtain ⟨lM3, hlM, lP3, hlP, hbox, _⟩ :=
    step3_exists_box hf_conc hf_deriv hb2_0.1 hb2_0.2 hsubD hf_cont hf0
  refine ⟨lM3, hlM, lP3, hlP, fun θ hθ ↦ ?_⟩
  have h12 := hS2_mem12 θ (rectBox_mono hlM.2 hlP.2 hθ)
  have hθD := hsubD (rectBox_mono hlM.2 hlP.2 hθ)
  rw [mem_preimage, limitedStepAffineMap_apply] at hθD
  have hbox' := hbox θ hθ
  rw [limitedStepAffineMap_apply] at hbox'
  have hVmax : curvV M (limitedStep dτ dξ U vCurr vNext GhatM GhatP θ.1 θ.2) ≤ vMax_loc :=
    (hs_match _ hθD.1 hθD.2).mp hbox'
  rw [mem_approxLocalDomain_iff]
  have h1' := (mem_omega1_iff _ _ _ _).mp h12.1
  have h2' := (mem_omega2_iff M ε vMin_loc _).mp h12.2
  exact ⟨h1'.1, h1'.2.1, h1'.2.2, ⟨h2'.2.2, hVmax⟩⟩

private theorem exists_step2_factors_of_deriv (M : TempleLaw) (HMin : (ℝ × ℝ × ℝ) → ℝ)
    (hHMin_deriv : ∀ U : ℝ × ℝ × ℝ, 0 < curvJ U → curvPhi U ∈ Ioo 0 1 →
      ∃ dU : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt HMin dU U)
    {dτ dξ ε eps1 : ℝ}
    (hdτ : 0 < dτ) (hdξ : 0 < dξ) (heps : 0 < eps1) (hε : 0 ≤ ε)
    (x : Fin 3 → ℝ) (U_stencil : Fin 3 → ℝ × ℝ × ℝ) (vCurr vNext : ℝ) (GhatM GhatP : ℝ × ℝ × ℝ)
    (hFO : firstOrderStep dτ dξ (U_stencil 1) vCurr vNext ∈
      omega1 ε (approxLocalKMin ε x U_stencil) (approxLocalKMax ε x U_stencil))
    (hvFO : approxLocalVMin M ε x U_stencil ≤
      curvV M (firstOrderStep dτ dξ (U_stencil 1) vCurr vNext))
    (hsMin_match : ∀ U : ℝ × ℝ × ℝ, 0 < curvJ U → curvPhi U ∈ Ioo 0 1 →
      (0 ≤ HMin U ↔ approxLocalVMin M ε x U_stencil ≤ curvV M U)) :
    let kMin := approxLocalKMin ε x U_stencil
    let kMax := approxLocalKMax ε x U_stencil
    let b1 := lambdaStep1 dτ dξ ε kMin kMax eps1 (U_stencil 1) vCurr vNext GhatM GhatP
    ∃ r : Fin 3 → ℝ, (∀ i : Fin 3, r i ∈ Icc (0 : ℝ) 1) ∧
      (∀ i : Fin 3,
        0 ≤ HMin (limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP
          (step2Vertices b1.1 b1.2 i).1 (step2Vertices b1.1 b1.2 i).2) → r i = 1) ∧
      (∀ i : Fin 3,
        let bi := step2VertexScaled dτ dξ ε kMin kMax eps1 (U_stencil 1) vCurr vNext GhatM GhatP
          r i
        limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP bi.1 bi.2 ∈
          omega2 M ε (approxLocalVMin M ε x U_stencil)) := by
  intro kMin kMax b1
  have hb1 := lambdaStep1_bounds hdτ hdξ heps hε GhatM GhatP hFO
  have hex : ∀ i : Fin 3, ∃ ri ∈ Icc (0 : ℝ) 1,
      (0 ≤ HMin (limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP
        (step2Vertices b1.1 b1.2 i).1 (step2Vertices b1.1 b1.2 i).2) → ri = 1) ∧
      let bi := ri • step2Vertices b1.1 b1.2 i
      limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP bi.1 bi.2 ∈
        omega2 M ε (approxLocalVMin M ε x U_stencil) := by
    intro i
    let ai := step2Vertices b1.1 b1.2 i
    let L := limitedStepAffineMap dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP
    let fRay : ℝ → ℝ := fun t ↦ HMin (L (t • ai))
    have hRay_S1 : ∀ t ∈ Icc (0 : ℝ) 1,
        t • ai ∈ rectStep1 dτ dξ ε kMin kMax eps1 (U_stencil 1) vCurr vNext GhatM GhatP :=
      fun t ht ↦ smul_step2Vertex_mem_rectStep1 hb1 ht i
    have hRay_omega1 : ∀ t ∈ Icc (0 : ℝ) 1,
        L (t • ai) ∈ omega1 ε kMin kMax := fun t ht ↦ by
      rw [limitedStepAffineMap_apply]
      exact limitedStep_mem_omega1_of_step1 hdτ hdξ heps hε hFO (hRay_S1 t ht)
    have hRay_cont : ContinuousOn fRay (Icc 0 1) := fun t ht ↦ by
      have h1 := (mem_omega1_iff _ _ _ _).mp (hRay_omega1 t ht)
      obtain ⟨dU, hdU⟩ := hHMin_deriv (L (t • ai)) (hε.trans_lt h1.1) h1.2.1
      have hL_fderiv : HasFDerivAt (fun θ ↦ HMin (L θ))
          (dU.comp L.linear.toContinuousLinearMap) (t • ai) :=
        hdU.comp (t • ai) (affineMap_hasFDerivAt L (t • ai))
      have hsmul : HasDerivAt (fun s : ℝ ↦ s • ai) ((1 : ℝ) • ai) t :=
        (hasDerivAt_id t).smul_const ai
      exact (hL_fderiv.comp_hasDerivAt t hsmul).continuousAt.continuousWithinAt
    have hRay_0 : 0 ≤ fRay 0 := by
      have h01 := (mem_omega1_iff _ _ _ _).mp (hRay_omega1 0 ⟨le_rfl, zero_le_one⟩)
      dsimp only [fRay]
      rw [hsMin_match _ (hε.trans_lt h01.1) h01.2.1, limitedStepAffineMap_apply, zero_smul,
        Prod.fst_zero, Prod.snd_zero, limitedStep_zero_zero, ← firstOrderStep_apply]
      exact hvFO
    obtain ⟨ri, hri, hfri, hri_one⟩ := exists_step2_factor hRay_cont hRay_0
    have hri1 := (mem_omega1_iff _ _ _ _).mp (hRay_omega1 ri hri)
    refine ⟨ri, hri, fun h1 ↦ hri_one ?_, ?_⟩
    · simpa only [fRay, one_smul, L, limitedStepAffineMap_apply] using h1
    · rw [mem_omega2_iff]
      have hLri : L (ri • ai) =
          limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP (ri • ai).1 (ri • ai).2 :=
        limitedStepAffineMap_apply dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP (ri • ai)
      have hV : approxLocalVMin M ε x U_stencil ≤ curvV M
          (limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP (ri • ai).1 (ri • ai).2) := by
        rw [← hLri, ← hsMin_match _ (hε.trans_lt hri1.1) hri1.2.1]
        exact hfri
      have h1_lt : limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP
          (ri • ai).1 (ri • ai).2 ∈ omega1 ε kMin kMax := by
        simpa only [L, limitedStepAffineMap_apply] using hRay_omega1 ri hri
      rw [mem_omega1_iff] at h1_lt
      exact ⟨h1_lt.1, M.Ioo_subset_phiDomain h1_lt.2.1, hV⟩
  refine ⟨fun i ↦ Classical.choose (hex i), fun i ↦ (Classical.choose_spec (hex i)).1,
    fun i ↦ (Classical.choose_spec (hex i)).2.1, fun i ↦ ?_⟩
  simpa only [step2VertexScaled_def] using (Classical.choose_spec (hex i)).2.2

/-- End-to-end high-order bound preservation for `arzPosLaw` (`γ > 0`, `paper.tex:823-945`)
for any valid Step 2 factor `r`: there exists a Step 3 sub-box `rectBox lM3 lP3 ⊆ rectStep2`
mapping every `θ` into `approxLocalDomain`. -/
theorem highOrderStep_arzPos_mem_approxLocalDomain
    {vRef γ dτ dξ ε eps1 : ℝ} (hvRef : 0 < vRef) (hγ : 0 < γ)
    (hdτ : 0 < dτ) (hdξ : 0 < dξ) (heps : 0 < eps1) (hε : 0 ≤ ε)
    (x : Fin 3 → ℝ) (U_stencil : Fin 3 → ℝ × ℝ × ℝ) (vCurr vNext : ℝ) (GhatM GhatP : ℝ × ℝ × ℝ)
    (hFO : firstOrderStep dτ dξ (U_stencil 1) vCurr vNext ∈
      omega1 ε (approxLocalKMin ε x U_stencil) (approxLocalKMax ε x U_stencil))
    (hvFO : curvV (arzPosLaw vRef γ hvRef hγ) (firstOrderStep dτ dξ (U_stencil 1) vCurr vNext) ∈
      Icc (approxLocalVMin (arzPosLaw vRef γ hvRef hγ) ε x U_stencil)
        (approxLocalVMax (arzPosLaw vRef γ hvRef hγ) ε x U_stencil))
    (r : Fin 3 → ℝ) (hr : ∀ i : Fin 3, r i ∈ Icc 0 1)
    (hb2 : ∀ i : Fin 3,
      let bi := step2VertexScaled dτ dξ ε (approxLocalKMin ε x U_stencil)
        (approxLocalKMax ε x U_stencil) eps1 (U_stencil 1) vCurr vNext GhatM GhatP r i
      limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP bi.1 bi.2 ∈
        omega2 (arzPosLaw vRef γ hvRef hγ) ε
          (approxLocalVMin (arzPosLaw vRef γ hvRef hγ) ε x U_stencil)) :
    let b1 := lambdaStep1 dτ dξ ε (approxLocalKMin ε x U_stencil)
      (approxLocalKMax ε x U_stencil) eps1 (U_stencil 1) vCurr vNext GhatM GhatP
    ∃ lM3 ∈ Icc 0 (step2Bounds b1.1 b1.2 r).1, ∃ lP3 ∈ Icc 0 (step2Bounds b1.1 b1.2 r).2,
      ∀ θ ∈ rectBox lM3 lP3, limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP θ.1 θ.2 ∈
        approxLocalDomain (arzPosLaw vRef γ hvRef hγ) ε x U_stencil := by
  let M := arzPosLaw vRef γ hvRef hγ
  let vMax := approxLocalVMax M ε x U_stencil
  have hconc : ConcaveOn ℝ {W : ℝ × ℝ × ℝ | 0 < curvJ W ∧ curvPhi W ∈ Ioo 0 1}
      (fun W ↦ hFunARZ vRef γ W vMax) :=
    (concaveOn_hFunARZPos hvRef hγ vMax).subset (fun _ h ↦ ⟨h.1, h.2.1⟩) convex_curvUnitDomain
  have hderiv : ∀ W : ℝ × ℝ × ℝ, 0 < curvJ W → curvPhi W ∈ Ioo 0 1 →
      ∃ dW : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (fun V ↦ hFunARZ vRef γ V vMax) dW W := by
    intro W hJ hφ
    have hJ' : 0 < W.2.2 := curvJ_def W ▸ hJ
    have hW1 : 0 < W.1 := (div_pos_iff_of_pos_right hJ').mp (curvPhi_def W ▸ hφ).1
    exact hasFDerivAt_hFunARZPos hγ vMax hW1 hJ'
  have hequiv : ∀ W : ℝ × ℝ × ℝ, 0 < curvJ W → curvPhi W ∈ Ioo 0 1 →
      (hFunARZ vRef γ W vMax ≤ 0 ↔ curvV M W ≤ vMax) :=
    fun W hJ hφ ↦ hFunARZPos_nonpos_iff hvRef hγ hJ hφ.1 vMax
  have hvMin_dom : approxLocalVMin M ε x U_stencil ∈ M.vBoundDomain := by
    change approxLocalVMin M ε x U_stencil ∈ (arzPosLaw vRef γ hvRef hγ).vBoundDomain
    rw [arzPosLaw_vBoundDomain]
    exact mem_univ _
  exact highOrderStep_mem_approxLocalDomain_of_concave M (fun W ↦ hFunARZ vRef γ W vMax)
    hconc hderiv hdτ hdξ heps hε x U_stencil vCurr vNext GhatM GhatP
    hFO hvFO hvMin_dom r hr hb2 hequiv

/-- Constructive existence of Step 2 factors `r` and Step 3 sub-box `rectBox lM3 lP3` for
`arzPosLaw` (`γ > 0`, `paper.tex:823-945`) directly from first-order feasibility. -/
theorem exists_highOrderStep_arzPos_mem_approxLocalDomain
    {vRef γ dτ dξ ε eps1 : ℝ} (hvRef : 0 < vRef) (hγ : 0 < γ)
    (hdτ : 0 < dτ) (hdξ : 0 < dξ) (heps : 0 < eps1) (hε : 0 ≤ ε)
    (x : Fin 3 → ℝ) (U_stencil : Fin 3 → ℝ × ℝ × ℝ) (vCurr vNext : ℝ) (GhatM GhatP : ℝ × ℝ × ℝ)
    (hFO : firstOrderStep dτ dξ (U_stencil 1) vCurr vNext ∈
      omega1 ε (approxLocalKMin ε x U_stencil) (approxLocalKMax ε x U_stencil))
    (hvFO : curvV (arzPosLaw vRef γ hvRef hγ) (firstOrderStep dτ dξ (U_stencil 1) vCurr vNext) ∈
      Icc (approxLocalVMin (arzPosLaw vRef γ hvRef hγ) ε x U_stencil)
        (approxLocalVMax (arzPosLaw vRef γ hvRef hγ) ε x U_stencil)) :
    let b1 := lambdaStep1 dτ dξ ε (approxLocalKMin ε x U_stencil)
      (approxLocalKMax ε x U_stencil) eps1 (U_stencil 1) vCurr vNext GhatM GhatP
    ∃ r : Fin 3 → ℝ, (∀ i : Fin 3, r i ∈ Icc (0 : ℝ) 1) ∧ (∀ i : Fin 3,
      0 ≤ hFunARZ vRef γ (limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP
        (step2Vertices b1.1 b1.2 i).1 (step2Vertices b1.1 b1.2 i).2)
        (approxLocalVMin (arzPosLaw vRef γ hvRef hγ) ε x U_stencil) → r i = 1) ∧
      ∃ lM3 ∈ Icc 0 (step2Bounds b1.1 b1.2 r).1, ∃ lP3 ∈ Icc 0 (step2Bounds b1.1 b1.2 r).2,
        ∀ θ ∈ rectBox lM3 lP3,
          limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP θ.1 θ.2 ∈
            approxLocalDomain (arzPosLaw vRef γ hvRef hγ) ε x U_stencil := by
  let M := arzPosLaw vRef γ hvRef hγ
  let vMin := approxLocalVMin M ε x U_stencil
  have hderivMin : ∀ W : ℝ × ℝ × ℝ, 0 < curvJ W → curvPhi W ∈ Ioo 0 1 →
      ∃ dW : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (fun V ↦ hFunARZ vRef γ V vMin) dW W := by
    intro W hJ hφ
    have hJ' : 0 < W.2.2 := curvJ_def W ▸ hJ
    have hW1 : 0 < W.1 := (div_pos_iff_of_pos_right hJ').mp (curvPhi_def W ▸ hφ).1
    exact hasFDerivAt_hFunARZPos hγ vMin hW1 hJ'
  obtain ⟨r, hr, hr1, hb2⟩ := exists_step2_factors_of_deriv M (fun W ↦ hFunARZ vRef γ W vMin)
    hderivMin hdτ hdξ heps hε x U_stencil vCurr vNext GhatM GhatP hFO hvFO.1
    fun W hJ hφ ↦ hFunARZPos_nonneg_iff hvRef hγ hJ hφ.1 vMin
  obtain ⟨lM3, hlM, lP3, hlP, hmem⟩ := highOrderStep_arzPos_mem_approxLocalDomain hvRef hγ hdτ hdξ
    heps hε x U_stencil vCurr vNext GhatM GhatP hFO hvFO r hr hb2
  exact ⟨r, hr, hr1, lM3, hlM, lP3, hlP, hmem⟩

/-- End-to-end high-order bound preservation for `arzZeroLaw` (`γ = 0`, `paper.tex:823-945`)
for any valid Step 2 factor `r`. -/
theorem highOrderStep_arzZero_mem_approxLocalDomain
    {vRef dτ dξ ε eps1 : ℝ} (hvRef : 0 < vRef)
    (hdτ : 0 < dτ) (hdξ : 0 < dξ) (heps : 0 < eps1) (hε : 0 ≤ ε)
    (x : Fin 3 → ℝ) (U_stencil : Fin 3 → ℝ × ℝ × ℝ) (vCurr vNext : ℝ) (GhatM GhatP : ℝ × ℝ × ℝ)
    (hFO : firstOrderStep dτ dξ (U_stencil 1) vCurr vNext ∈
      omega1 ε (approxLocalKMin ε x U_stencil) (approxLocalKMax ε x U_stencil))
    (hvFO : curvV (arzZeroLaw vRef hvRef) (firstOrderStep dτ dξ (U_stencil 1) vCurr vNext) ∈
      Icc (approxLocalVMin (arzZeroLaw vRef hvRef) ε x U_stencil)
        (approxLocalVMax (arzZeroLaw vRef hvRef) ε x U_stencil))
    (r : Fin 3 → ℝ) (hr : ∀ i : Fin 3, r i ∈ Icc 0 1)
    (hb2 : ∀ i : Fin 3,
      let bi := step2VertexScaled dτ dξ ε (approxLocalKMin ε x U_stencil)
        (approxLocalKMax ε x U_stencil) eps1 (U_stencil 1) vCurr vNext GhatM GhatP r i
      limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP bi.1 bi.2 ∈
        omega2 (arzZeroLaw vRef hvRef) ε
          (approxLocalVMin (arzZeroLaw vRef hvRef) ε x U_stencil)) :
    let b1 := lambdaStep1 dτ dξ ε (approxLocalKMin ε x U_stencil)
      (approxLocalKMax ε x U_stencil) eps1 (U_stencil 1) vCurr vNext GhatM GhatP
    ∃ lM3 ∈ Icc 0 (step2Bounds b1.1 b1.2 r).1, ∃ lP3 ∈ Icc 0 (step2Bounds b1.1 b1.2 r).2,
      ∀ θ ∈ rectBox lM3 lP3, limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP θ.1 θ.2 ∈
        approxLocalDomain (arzZeroLaw vRef hvRef) ε x U_stencil := by
  let M := arzZeroLaw vRef hvRef
  let vMax := approxLocalVMax M ε x U_stencil
  have hconc : ConcaveOn ℝ {W : ℝ × ℝ × ℝ | 0 < curvJ W ∧ curvPhi W ∈ Ioo 0 1}
      (fun W ↦ hFunARZ vRef 0 W vMax) :=
    (concaveOn_hFunARZZero hvRef vMax).subset (fun _ h ↦ ⟨h.1, h.2.1⟩) convex_curvUnitDomain
  have hderiv : ∀ W : ℝ × ℝ × ℝ, 0 < curvJ W → curvPhi W ∈ Ioo 0 1 →
      ∃ dW : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (fun V ↦ hFunARZ vRef 0 V vMax) dW W := by
    intro W hJ hφ
    have hJ' : 0 < W.2.2 := curvJ_def W ▸ hJ
    have hW1 : 0 < W.1 := (div_pos_iff_of_pos_right hJ').mp (curvPhi_def W ▸ hφ).1
    exact hasFDerivAt_hFunARZZero vRef vMax hW1 hJ'
  have hequiv : ∀ W : ℝ × ℝ × ℝ, 0 < curvJ W → curvPhi W ∈ Ioo 0 1 →
      (hFunARZ vRef 0 W vMax ≤ 0 ↔ curvV M W ≤ vMax) :=
    fun W hJ hφ ↦ hFunARZZero_nonpos_iff hvRef hJ hφ.1 vMax
  have hvMin_dom : approxLocalVMin M ε x U_stencil ∈ M.vBoundDomain := by
    change approxLocalVMin M ε x U_stencil ∈ (arzZeroLaw vRef hvRef).vBoundDomain
    rw [arzZeroLaw_vBoundDomain]
    exact mem_univ _
  exact highOrderStep_mem_approxLocalDomain_of_concave M (fun W ↦ hFunARZ vRef 0 W vMax)
    hconc hderiv hdτ hdξ heps hε x U_stencil vCurr vNext GhatM GhatP
    hFO hvFO hvMin_dom r hr hb2 hequiv

/-- Constructive existence of Step 2 factors `r` and Step 3 sub-box `rectBox lM3 lP3` for
`arzZeroLaw` (`γ = 0`, `paper.tex:823-945`) directly from first-order feasibility. -/
theorem exists_highOrderStep_arzZero_mem_approxLocalDomain
    {vRef dτ dξ ε eps1 : ℝ} (hvRef : 0 < vRef)
    (hdτ : 0 < dτ) (hdξ : 0 < dξ) (heps : 0 < eps1) (hε : 0 ≤ ε)
    (x : Fin 3 → ℝ) (U_stencil : Fin 3 → ℝ × ℝ × ℝ) (vCurr vNext : ℝ) (GhatM GhatP : ℝ × ℝ × ℝ)
    (hFO : firstOrderStep dτ dξ (U_stencil 1) vCurr vNext ∈
      omega1 ε (approxLocalKMin ε x U_stencil) (approxLocalKMax ε x U_stencil))
    (hvFO : curvV (arzZeroLaw vRef hvRef) (firstOrderStep dτ dξ (U_stencil 1) vCurr vNext) ∈
      Icc (approxLocalVMin (arzZeroLaw vRef hvRef) ε x U_stencil)
        (approxLocalVMax (arzZeroLaw vRef hvRef) ε x U_stencil)) :
    let b1 := lambdaStep1 dτ dξ ε (approxLocalKMin ε x U_stencil)
      (approxLocalKMax ε x U_stencil) eps1 (U_stencil 1) vCurr vNext GhatM GhatP
    ∃ r : Fin 3 → ℝ, (∀ i : Fin 3, r i ∈ Icc (0 : ℝ) 1) ∧ (∀ i : Fin 3,
      0 ≤ hFunARZ vRef 0 (limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP
        (step2Vertices b1.1 b1.2 i).1 (step2Vertices b1.1 b1.2 i).2)
        (approxLocalVMin (arzZeroLaw vRef hvRef) ε x U_stencil) → r i = 1) ∧
      ∃ lM3 ∈ Icc 0 (step2Bounds b1.1 b1.2 r).1, ∃ lP3 ∈ Icc 0 (step2Bounds b1.1 b1.2 r).2,
        ∀ θ ∈ rectBox lM3 lP3,
          limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP θ.1 θ.2 ∈
            approxLocalDomain (arzZeroLaw vRef hvRef) ε x U_stencil := by
  let M := arzZeroLaw vRef hvRef
  let vMin := approxLocalVMin M ε x U_stencil
  have hderivMin : ∀ W : ℝ × ℝ × ℝ, 0 < curvJ W → curvPhi W ∈ Ioo 0 1 →
      ∃ dW : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (fun V ↦ hFunARZ vRef 0 V vMin) dW W := by
    intro W hJ hφ
    have hJ' : 0 < W.2.2 := curvJ_def W ▸ hJ
    have hW1 : 0 < W.1 := (div_pos_iff_of_pos_right hJ').mp (curvPhi_def W ▸ hφ).1
    exact hasFDerivAt_hFunARZZero vRef vMin hW1 hJ'
  obtain ⟨r, hr, hr1, hb2⟩ := exists_step2_factors_of_deriv M (fun W ↦ hFunARZ vRef 0 W vMin)
    hderivMin hdτ hdξ heps hε x U_stencil vCurr vNext GhatM GhatP hFO hvFO.1
    fun W hJ hφ ↦ hFunARZZero_nonneg_iff hvRef hJ hφ.1 vMin
  obtain ⟨lM3, hlM, lP3, hlP, hmem⟩ := highOrderStep_arzZero_mem_approxLocalDomain hvRef hdτ hdξ
    heps hε x U_stencil vCurr vNext GhatM GhatP hFO hvFO r hr hb2
  exact ⟨r, hr, hr1, lM3, hlM, lP3, hlP, hmem⟩

/-- End-to-end high-order bound preservation for `sedimentationLaw` (`paper.tex:823-945`)
for any valid Step 2 factor `r`, using the concave level-set surrogate `gSed`. -/
theorem highOrderStep_sedimentation_mem_approxLocalDomain
    {dτ dξ ε eps1 : ℝ}
    (hdτ : 0 < dτ) (hdξ : 0 < dξ) (heps : 0 < eps1) (hε : 0 ≤ ε)
    (x : Fin 3 → ℝ) (U_stencil : Fin 3 → ℝ × ℝ × ℝ) (vCurr vNext : ℝ) (GhatM GhatP : ℝ × ℝ × ℝ)
    (hFO : firstOrderStep dτ dξ (U_stencil 1) vCurr vNext ∈
      omega1 ε (approxLocalKMin ε x U_stencil) (approxLocalKMax ε x U_stencil))
    (hvFO : curvV sedimentationLaw (firstOrderStep dτ dξ (U_stencil 1) vCurr vNext) ∈
      Icc (approxLocalVMin sedimentationLaw ε x U_stencil)
        (approxLocalVMax sedimentationLaw ε x U_stencil))
    (r : Fin 3 → ℝ) (hr : ∀ i : Fin 3, r i ∈ Icc 0 1)
    (hb2 : ∀ i : Fin 3,
      let bi := step2VertexScaled dτ dξ ε (approxLocalKMin ε x U_stencil)
        (approxLocalKMax ε x U_stencil) eps1 (U_stencil 1) vCurr vNext GhatM GhatP r i
      limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP bi.1 bi.2 ∈
        omega2 sedimentationLaw ε (approxLocalVMin sedimentationLaw ε x U_stencil)) :
    let b1 := lambdaStep1 dτ dξ ε (approxLocalKMin ε x U_stencil)
      (approxLocalKMax ε x U_stencil) eps1 (U_stencil 1) vCurr vNext GhatM GhatP
    ∃ lM3 ∈ Icc 0 (step2Bounds b1.1 b1.2 r).1, ∃ lP3 ∈ Icc 0 (step2Bounds b1.1 b1.2 r).2,
      ∀ θ ∈ rectBox lM3 lP3, limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP θ.1 θ.2 ∈
        approxLocalDomain sedimentationLaw ε x U_stencil := by
  let vMax := approxLocalVMax sedimentationLaw ε x U_stencil
  have hvMax0 : 0 ≤ vMax :=
    (approxLocalVMin_nonneg sedimentationLaw ε x U_stencil).trans (hvFO.1.trans hvFO.2)
  have hconc : ConcaveOn ℝ {W : ℝ × ℝ × ℝ | 0 < curvJ W ∧ curvPhi W ∈ Ioo 0 1} (gSed vMax) :=
    concaveOn_gSed hvMax0
  have hderiv : ∀ W : ℝ × ℝ × ℝ, 0 < curvJ W → curvPhi W ∈ Ioo 0 1 →
      ∃ dW : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (gSed vMax) dW W := by
    intro W hJ hφ
    have hJ' : 0 < W.2.2 := curvJ_def W ▸ hJ
    have hlt : W.1 < W.2.2 := (div_lt_one hJ').mp (curvPhi_def W ▸ hφ).2
    exact hasFDerivAt_gSed vMax hlt
  have hequiv : ∀ W : ℝ × ℝ × ℝ, 0 < curvJ W → curvPhi W ∈ Ioo 0 1 →
      (gSed vMax W ≤ 0 ↔ curvV sedimentationLaw W ≤ vMax) :=
    fun W hJ hφ ↦ gSed_nonpos_iff hJ hφ vMax
  have hvMin_dom : approxLocalVMin sedimentationLaw ε x U_stencil ∈
      sedimentationLaw.vBoundDomain := by
    rw [sedimentationLaw_vBoundDomain, mem_Ici]
    exact approxLocalVMin_nonneg sedimentationLaw ε x U_stencil
  exact highOrderStep_mem_approxLocalDomain_of_concave sedimentationLaw (gSed vMax)
    hconc hderiv hdτ hdξ heps hε x U_stencil vCurr vNext GhatM GhatP
    hFO hvFO hvMin_dom r hr hb2 hequiv

/-- Constructive existence of Step 2 factors `r` and Step 3 sub-box `rectBox lM3 lP3` for
`sedimentationLaw` (`paper.tex:823-945`) directly from first-order feasibility. -/
theorem exists_highOrderStep_sedimentation_mem_approxLocalDomain
    {dτ dξ ε eps1 : ℝ}
    (hdτ : 0 < dτ) (hdξ : 0 < dξ) (heps : 0 < eps1) (hε : 0 ≤ ε)
    (x : Fin 3 → ℝ) (U_stencil : Fin 3 → ℝ × ℝ × ℝ) (vCurr vNext : ℝ) (GhatM GhatP : ℝ × ℝ × ℝ)
    (hFO : firstOrderStep dτ dξ (U_stencil 1) vCurr vNext ∈
      omega1 ε (approxLocalKMin ε x U_stencil) (approxLocalKMax ε x U_stencil))
    (hvFO : curvV sedimentationLaw (firstOrderStep dτ dξ (U_stencil 1) vCurr vNext) ∈
      Icc (approxLocalVMin sedimentationLaw ε x U_stencil)
        (approxLocalVMax sedimentationLaw ε x U_stencil)) :
    let b1 := lambdaStep1 dτ dξ ε (approxLocalKMin ε x U_stencil)
      (approxLocalKMax ε x U_stencil) eps1 (U_stencil 1) vCurr vNext GhatM GhatP
    ∃ r : Fin 3 → ℝ, (∀ i : Fin 3, r i ∈ Icc (0 : ℝ) 1) ∧ (∀ i : Fin 3,
      0 ≤ gSed (approxLocalVMin sedimentationLaw ε x U_stencil)
        (limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP
          (step2Vertices b1.1 b1.2 i).1 (step2Vertices b1.1 b1.2 i).2) → r i = 1) ∧
      ∃ lM3 ∈ Icc 0 (step2Bounds b1.1 b1.2 r).1, ∃ lP3 ∈ Icc 0 (step2Bounds b1.1 b1.2 r).2,
        ∀ θ ∈ rectBox lM3 lP3,
          limitedStep dτ dξ (U_stencil 1) vCurr vNext GhatM GhatP θ.1 θ.2 ∈
            approxLocalDomain sedimentationLaw ε x U_stencil := by
  let vMin := approxLocalVMin sedimentationLaw ε x U_stencil
  have hderivMin : ∀ W : ℝ × ℝ × ℝ, 0 < curvJ W → curvPhi W ∈ Ioo 0 1 →
      ∃ dW : (ℝ × ℝ × ℝ) →L[ℝ] ℝ, HasFDerivAt (gSed vMin) dW W := by
    intro W hJ hφ
    have hJ' : 0 < W.2.2 := curvJ_def W ▸ hJ
    have hlt : W.1 < W.2.2 := (div_lt_one hJ').mp (curvPhi_def W ▸ hφ).2
    exact hasFDerivAt_gSed vMin hlt
  obtain ⟨r, hr, hr1, hb2⟩ := exists_step2_factors_of_deriv sedimentationLaw (gSed vMin)
    hderivMin hdτ hdξ heps hε x U_stencil vCurr vNext GhatM GhatP hFO hvFO.1
    fun W hJ hφ ↦ gSed_nonneg_iff hJ hφ vMin
  obtain ⟨lM3, hlM, lP3, hlP, hmem⟩ := highOrderStep_sedimentation_mem_approxLocalDomain hdτ hdξ
    heps hε x U_stencil vCurr vNext GhatM GhatP hFO hvFO r hr hb2
  exact ⟨r, hr, hr1, lM3, hlM, lP3, hlP, hmem⟩

/-! ### 3. Step 3(g) Interface Synchronization Across Coupled Cells (`paper.tex:915-944`) -/

/-- Immediate neighbor set `\mathbb{K}_j = \{j - 1, j + 1\} \cap \{1, \dots, N_\xi\}` of cell
`j : Fin N` (`paper.tex:917`). -/
def step3Neighbors {N : ℕ} (j : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun k : Fin N ↦ k.1 + 1 = j.1 ∨ j.1 + 1 = k.1)

/-- Definitional expansion of `step3Neighbors`. -/
theorem step3Neighbors_def {N : ℕ} (j : Fin N) :
    step3Neighbors j = Finset.univ.filter (fun k : Fin N ↦ k.1 + 1 = j.1 ∨ j.1 + 1 = k.1) := by
  rfl

/-- Membership characterization for `step3Neighbors`. -/
@[simp] lemma mem_step3Neighbors_iff {N : ℕ} (j k : Fin N) :
    k ∈ step3Neighbors j ↔ k.1 + 1 = j.1 ∨ j.1 + 1 = k.1 := by
  simp [step3Neighbors]

lemma self_not_mem_step3Neighbors {N : ℕ} (j : Fin N) : j ∉ step3Neighbors j := by
  rw [mem_step3Neighbors_iff]; omega

/-- Subset `\mathbb{K}_j^* \subseteq \mathbb{K}_j` of neighbors `k` violating
`v_k^{n+1} ≤ (v_max)_k^{n+1}` after updating the interface parameters of cell `j`
(`paper.tex:939`). -/
noncomputable def step3ActiveKStar {N : ℕ} (M : TempleLaw) (dτ dξ : ℝ)
    (U : Fin N → ℝ × ℝ × ℝ) (vCurr vNext : Fin N → ℝ) (GhatM GhatP : Fin N → ℝ × ℝ × ℝ)
    (vMax : Fin N → ℝ) (θFace : Fin (N + 1) → ℝ) (j : Fin N) : Finset (Fin N) :=
  (step3Neighbors j).filter (fun k ↦ ¬ curvV M
    (limitedStep dτ dξ (U k) (vCurr k) (vNext k) (GhatM k) (GhatP k)
      (θFace k.castSucc) (θFace k.succ)) ≤ vMax k)

/-- Definitional expansion of `step3ActiveKStar`. -/
theorem step3ActiveKStar_def {N : ℕ} (M : TempleLaw) (dτ dξ : ℝ)
    (U : Fin N → ℝ × ℝ × ℝ) (vCurr vNext : Fin N → ℝ) (GhatM GhatP : Fin N → ℝ × ℝ × ℝ)
    (vMax : Fin N → ℝ) (θFace : Fin (N + 1) → ℝ) (j : Fin N) :
    step3ActiveKStar M dτ dξ U vCurr vNext GhatM GhatP vMax θFace j =
      (step3Neighbors j).filter (fun k ↦ ¬ curvV M
        (limitedStep dτ dξ (U k) (vCurr k) (vNext k) (GhatM k) (GhatP k)
          (θFace k.castSucc) (θFace k.succ)) ≤ vMax k) := by rfl

/-- Membership characterization for `step3ActiveKStar`. -/
@[simp] lemma mem_step3ActiveKStar_iff {N : ℕ} (M : TempleLaw) (dτ dξ : ℝ)
    (U : Fin N → ℝ × ℝ × ℝ) (vCurr vNext : Fin N → ℝ) (GhatM GhatP : Fin N → ℝ × ℝ × ℝ)
    (vMax : Fin N → ℝ) (θFace : Fin (N + 1) → ℝ) (j k : Fin N) :
    k ∈ step3ActiveKStar M dτ dξ U vCurr vNext GhatM GhatP vMax θFace j ↔
      k ∈ step3Neighbors j ∧ ¬ curvV M
        (limitedStep dτ dξ (U k) (vCurr k) (vNext k) (GhatM k) (GhatP k)
          (θFace k.castSucc) (θFace k.succ)) ≤ vMax k := by
  simp [step3ActiveKStar]

/-- Interface limiter array update setting `θ_{j-1/2} := lM3` and `θ_{j+1/2} := lP3`
(`paper.tex:931-937`). -/
def step3UpdateFaces {N : ℕ} (θFace : Fin (N + 1) → ℝ) (j : Fin N) (lM3 lP3 : ℝ) :
    Fin (N + 1) → ℝ :=
  fun e ↦ if e = j.castSucc then lM3 else if e = j.succ then lP3 else θFace e

/-- Definitional expansion of `step3UpdateFaces`. -/
theorem step3UpdateFaces_def {N : ℕ} (θFace : Fin (N + 1) → ℝ) (j : Fin N) (lM3 lP3 : ℝ) :
    step3UpdateFaces θFace j lM3 lP3 =
      fun e ↦ if e = j.castSucc then lM3 else if e = j.succ then lP3 else θFace e := by rfl

@[simp, grind =] lemma step3UpdateFaces_castSucc {N : ℕ} (θFace : Fin (N + 1) → ℝ)
    (j : Fin N) (lM3 lP3 : ℝ) :
    step3UpdateFaces θFace j lM3 lP3 j.castSucc = lM3 := by
  simp [step3UpdateFaces]

@[simp, grind =] lemma step3UpdateFaces_succ {N : ℕ} (θFace : Fin (N + 1) → ℝ)
    (j : Fin N) (lM3 lP3 : ℝ) :
    step3UpdateFaces θFace j lM3 lP3 j.succ = lP3 := by
  have hne : j.succ ≠ j.castSucc := by
    intro h; have hv := congrArg (Fin.val : Fin (N + 1) → ℕ) h; simp at hv
  simp [step3UpdateFaces, hne]

lemma step3UpdateFaces_of_ne {N : ℕ} (θFace : Fin (N + 1) → ℝ) (j : Fin N) (lM3 lP3 : ℝ)
    {e : Fin (N + 1)} (hm : e ≠ j.castSucc) (hp : e ≠ j.succ) :
    step3UpdateFaces θFace j lM3 lP3 e = θFace e := by
  simp [step3UpdateFaces, hm, hp]

/-- Updated Step 3(g) worklist `\mathbb{I}' = (\mathbb{I} \setminus \{j\}) \cup \mathbb{K}_j^*`
(`paper.tex:939`). -/
def step3NextActiveSet {N : ℕ} (I : Finset (Fin N)) (j : Fin N) (KStar : Finset (Fin N)) :
    Finset (Fin N) :=
  (I.erase j) ∪ KStar

/-- Definitional expansion of `step3NextActiveSet`. -/
theorem step3NextActiveSet_def {N : ℕ} (I : Finset (Fin N)) (j : Fin N)
    (KStar : Finset (Fin N)) :
    step3NextActiveSet I j KStar = (I.erase j) ∪ KStar := by rfl

@[simp] lemma mem_step3NextActiveSet_iff {N : ℕ} (I : Finset (Fin N)) (j : Fin N)
    (KStar : Finset (Fin N)) (k : Fin N) :
    k ∈ step3NextActiveSet I j KStar ↔ (k ∈ I ∧ k ≠ j) ∨ k ∈ KStar := by
  simp [step3NextActiveSet, and_comm]

private lemma edge_disjoint_of_ne_not_neighbor {N : ℕ} {j k : Fin N} (hne : k ≠ j)
    (hnot : k ∉ step3Neighbors j) :
    k.castSucc ≠ j.castSucc ∧ k.castSucc ≠ j.succ ∧
      k.succ ≠ j.castSucc ∧ k.succ ≠ j.succ := by
  rw [mem_step3Neighbors_iff] at hnot
  have hk_ne : k.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
  refine ⟨fun h ↦ hk_ne (congrArg (Fin.val : Fin (N + 1) → ℕ) h),
    fun h ↦ hnot (Or.inr (congrArg (Fin.val : Fin (N + 1) → ℕ) h).symm),
    fun h ↦ hnot (Or.inl (congrArg (Fin.val : Fin (N + 1) → ℕ) h)), fun h ↦ hk_ne ?_⟩
  have hv := congrArg (Fin.val : Fin (N + 1) → ℕ) h
  simp only [Fin.val_succ] at hv
  omega

/-- Single Step 3(g) worklist iteration (`paper.tex:919-940`): shrinking `(θ_{j-1/2}, θ_{j+1/2})`
inside `[0, θFace j.castSucc] × [0, θFace j.succ]` preserves nonnegativity and Step 2 containment
on all cells `k : Fin N`, shrinks every interface parameter monotonically, and maintains the
inactive-cell invariant `∀ k ∉ I', v_k^{n+1} ≤ vMax k`. -/
theorem step3_worklist_step_mem {N : ℕ} (M : TempleLaw) (dτ dξ : ℝ)
    (U : Fin N → ℝ × ℝ × ℝ) (vCurr vNext : Fin N → ℝ) (GhatM GhatP : Fin N → ℝ × ℝ × ℝ)
    (vMax bM bP : Fin N → ℝ) (θFace : Fin (N + 1) → ℝ) (I : Finset (Fin N)) (j : Fin N)
    (hFace_nonneg : ∀ e : Fin (N + 1), 0 ≤ θFace e)
    (hCell_box : ∀ k : Fin N, (θFace k.castSucc, θFace k.succ) ∈ rectBox (bM k) (bP k))
    (hInv : ∀ k : Fin N, k ∉ I →
      curvV M (limitedStep dτ dξ (U k) (vCurr k) (vNext k) (GhatM k) (GhatP k)
        (θFace k.castSucc) (θFace k.succ)) ≤ vMax k)
    {lM3 lP3 : ℝ} (hlM : lM3 ∈ Icc (0 : ℝ) (θFace j.castSucc))
    (hlP : lP3 ∈ Icc (0 : ℝ) (θFace j.succ))
    (hj_valid : ∀ θ ∈ rectBox lM3 lP3,
      curvV M (limitedStep dτ dξ (U j) (vCurr j) (vNext j) (GhatM j) (GhatP j)
        θ.1 θ.2) ≤ vMax j) :
    let θFace' := step3UpdateFaces θFace j lM3 lP3
    let KStar := step3ActiveKStar M dτ dξ U vCurr vNext GhatM GhatP vMax θFace' j
    let I' := step3NextActiveSet I j KStar
    (∀ e : Fin (N + 1), 0 ≤ θFace' e ∧ θFace' e ≤ θFace e) ∧
      (∀ k : Fin N, (θFace' k.castSucc, θFace' k.succ) ∈ rectBox (bM k) (bP k)) ∧
      (∀ k : Fin N, k ∉ I' →
        curvV M (limitedStep dτ dξ (U k) (vCurr k) (vNext k) (GhatM k) (GhatP k)
          (θFace' k.castSucc) (θFace' k.succ)) ≤ vMax k) := by
  intro θFace' KStar I'
  have hmono : ∀ e : Fin (N + 1), 0 ≤ θFace' e ∧ θFace' e ≤ θFace e := by
    intro e
    by_cases hm : e = j.castSucc
    · subst hm
      rw [show θFace' j.castSucc = lM3 from step3UpdateFaces_castSucc θFace j lM3 lP3]
      exact hlM
    · by_cases hp : e = j.succ
      · subst hp
        rw [show θFace' j.succ = lP3 from step3UpdateFaces_succ θFace j lM3 lP3]
        exact hlP
      · rw [show θFace' e = θFace e from step3UpdateFaces_of_ne θFace j lM3 lP3 hm hp]
        exact ⟨hFace_nonneg e, le_rfl⟩
  refine ⟨hmono, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · have hbk := hCell_box k
    rw [mem_rectBox_iff] at hbk ⊢
    exact ⟨⟨(hmono k.castSucc).1, (hmono k.castSucc).2.trans hbk.1.2⟩,
      ⟨(hmono k.succ).1, (hmono k.succ).2.trans hbk.2.2⟩⟩
  · rw [mem_step3NextActiveSet_iff, not_or] at hk
    by_cases hkj : k = j
    · subst hkj
      simp only [θFace', step3UpdateFaces_castSucc, step3UpdateFaces_succ]
      exact hj_valid (lM3, lP3)
        (by rw [mem_rectBox_iff]; exact ⟨⟨hlM.1, le_rfl⟩, ⟨hlP.1, le_rfl⟩⟩)
    · by_cases hkn : k ∈ step3Neighbors j
      · have hnot : k ∉ KStar := hk.2
        rw [mem_step3ActiveKStar_iff, not_and, not_not] at hnot
        exact hnot hkn
      · obtain ⟨hm1, hm2, hp1, hp2⟩ := edge_disjoint_of_ne_not_neighbor hkj hkn
        have hkI : k ∉ I := fun h ↦ hk.1 ⟨h, hkj⟩
        rw [show θFace' k.castSucc = θFace k.castSucc from
          step3UpdateFaces_of_ne θFace j lM3 lP3 hm1 hm2,
          show θFace' k.succ = θFace k.succ from
            step3UpdateFaces_of_ne θFace j lM3 lP3 hp1 hp2]
        exact hInv k hkI

/-- Completion of the Step 3(g) loop (`I = ∅`): when every cell lies in `Ω₁ ∩ Ω₂` (guaranteed
on `S₂`) and the active worklist `I` is empty, every cell `j : Fin N` maps into
`approxLocalDomain` (`paper.tex:939-944`). -/
theorem step3_sync_mem_approxLocalDomain {N : ℕ} (M : TempleLaw) (dτ dξ ε : ℝ)
    (x : Fin N → Fin 3 → ℝ) (U_stencil : Fin N → Fin 3 → ℝ × ℝ × ℝ)
    (vCurr vNext : Fin N → ℝ) (GhatM GhatP : Fin N → ℝ × ℝ × ℝ)
    (θFace : Fin (N + 1) → ℝ)
    (hS2 : ∀ j : Fin N,
      limitedStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j) (GhatM j) (GhatP j)
        (θFace j.castSucc) (θFace j.succ) ∈
        omega1 ε (approxLocalKMin ε (x j) (U_stencil j))
          (approxLocalKMax ε (x j) (U_stencil j)) ∩
        omega2 M ε (approxLocalVMin M ε (x j) (U_stencil j)))
    {I : Finset (Fin N)} (hI : I = ∅)
    (hInv : ∀ j : Fin N, j ∉ I →
      curvV M (limitedStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j) (GhatM j) (GhatP j)
        (θFace j.castSucc) (θFace j.succ)) ≤ approxLocalVMax M ε (x j) (U_stencil j)) :
    ∀ j : Fin N,
      limitedStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j) (GhatM j) (GhatP j)
        (θFace j.castSucc) (θFace j.succ) ∈
        approxLocalDomain M ε (x j) (U_stencil j) := by
  intro j
  have hj12 := hS2 j
  have h1 := (mem_omega1_iff _ _ _ _).mp hj12.1
  have h2 := (mem_omega2_iff M ε _ _).mp hj12.2
  have hj_not : j ∉ I := by rw [hI]; exact Finset.notMem_empty j
  rw [mem_approxLocalDomain_iff]
  exact ⟨h1.1, h1.2.1, h1.2.2, ⟨h2.2.2, hInv j hj_not⟩⟩

/-- The zero edge-limiter profile `θFace _ = 0` is always a valid synchronized fixed point of
Step 3(g) (`I = ∅`) preserving `approxLocalDomain` in every cell (`paper.tex:919, 939`). -/
theorem step3_zero_fixed_point {N : ℕ} (M : TempleLaw) (dτ dξ ε : ℝ)
    (x : Fin N → Fin 3 → ℝ) (U_stencil : Fin N → Fin 3 → ℝ × ℝ × ℝ)
    (vCurr vNext : Fin N → ℝ) (GhatM GhatP : Fin N → ℝ × ℝ × ℝ)
    (hFO : ∀ j : Fin N,
      firstOrderStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j) ∈
        omega1 ε (approxLocalKMin ε (x j) (U_stencil j))
          (approxLocalKMax ε (x j) (U_stencil j)))
    (hvFO : ∀ j : Fin N,
      curvV M (firstOrderStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j)) ∈
        Icc (approxLocalVMin M ε (x j) (U_stencil j))
          (approxLocalVMax M ε (x j) (U_stencil j))) :
    let θFace : Fin (N + 1) → ℝ := fun _ ↦ 0
    (∀ j : Fin N,
      curvV M (limitedStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j) (GhatM j) (GhatP j)
        (θFace j.castSucc) (θFace j.succ)) ≤ approxLocalVMax M ε (x j) (U_stencil j)) ∧
      (∀ j : Fin N,
        limitedStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j) (GhatM j) (GhatP j)
          (θFace j.castSucc) (θFace j.succ) ∈
          approxLocalDomain M ε (x j) (U_stencil j)) := by
  intro θFace
  have hS2 : ∀ j : Fin N,
      limitedStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j) (GhatM j) (GhatP j)
        (θFace j.castSucc) (θFace j.succ) ∈
        omega1 ε (approxLocalKMin ε (x j) (U_stencil j))
          (approxLocalKMax ε (x j) (U_stencil j)) ∩
        omega2 M ε (approxLocalVMin M ε (x j) (U_stencil j)) := by
    intro j
    have h0eq : limitedStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j) (GhatM j) (GhatP j) 0 0 =
        firstOrderStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j) := by
      rw [limitedStep_zero_zero, firstOrderStep_apply]
    simp only [θFace, h0eq, mem_inter_iff]
    have h1 := (mem_omega1_iff _ _ _ _).mp (hFO j)
    exact ⟨hFO j, (mem_omega2_iff _ _ _ _).mpr ⟨h1.1, M.Ioo_subset_phiDomain h1.2.1, (hvFO j).1⟩⟩
  have hInv : ∀ j : Fin N, j ∉ (∅ : Finset (Fin N)) →
      curvV M (limitedStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j) (GhatM j) (GhatP j)
        (θFace j.castSucc) (θFace j.succ)) ≤ approxLocalVMax M ε (x j) (U_stencil j) := by
    intro j _
    have h0eq : limitedStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j) (GhatM j) (GhatP j) 0 0 =
        firstOrderStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j) := by
      rw [limitedStep_zero_zero, firstOrderStep_apply]
    simp only [θFace, h0eq]
    exact (hvFO j).2
  exact ⟨fun j ↦ hInv j (Finset.notMem_empty j),
    step3_sync_mem_approxLocalDomain M dτ dξ ε x U_stencil vCurr vNext GhatM GhatP θFace
      hS2 rfl hInv⟩

/-- Existence of a strictly positive synchronized edge limiter profile (`0 < δ`) across all
coupled cells `j : Fin N` when each cell has positive Step 2 bounds and strict first-order
interior velocity `curvV M (firstOrderStep ...) < approxLocalVMax ...` (`paper.tex:915-944`). -/
theorem step3_exists_pos_sync {N : ℕ} (M : TempleLaw) (H : Fin N → (ℝ × ℝ × ℝ) → ℝ)
    (dτ dξ ε : ℝ) (x : Fin N → Fin 3 → ℝ) (U_stencil : Fin N → Fin 3 → ℝ × ℝ × ℝ)
    (vCurr vNext : Fin N → ℝ) (GhatM GhatP : Fin N → ℝ × ℝ × ℝ)
    (bM bP : Fin N → ℝ)
    (hb_pos : ∀ j : Fin N, 0 < bM j ∧ 0 < bP j)
    (hS2 : ∀ j : Fin N, ∀ θ ∈ rectBox (bM j) (bP j),
      limitedStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j) (GhatM j) (GhatP j) θ.1 θ.2 ∈
        omega1 ε (approxLocalKMin ε (x j) (U_stencil j))
          (approxLocalKMax ε (x j) (U_stencil j)) ∩
        omega2 M ε (approxLocalVMin M ε (x j) (U_stencil j)))
    (hH_cont : ∀ j : Fin N, ContinuousAt (H j)
      (firstOrderStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j)))
    (hH_neg : ∀ j : Fin N, H j (firstOrderStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j)) < 0)
    (hs_match : ∀ j : Fin N, ∀ W : ℝ × ℝ × ℝ,
      W ∈ omega1 ε (approxLocalKMin ε (x j) (U_stencil j))
        (approxLocalKMax ε (x j) (U_stencil j)) →
      (H j W ≤ 0 ↔ curvV M W ≤ approxLocalVMax M ε (x j) (U_stencil j))) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ j : Fin N, (δ, δ) ∈ rectBox (bM j) (bP j)) ∧
      (∀ j : Fin N,
        limitedStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j) (GhatM j) (GhatP j) δ δ ∈
          approxLocalDomain M ε (x j) (U_stencil j)) := by
  have hcell : ∀ j : Fin N, ∃ δj : ℝ, 0 < δj ∧
      (δj, δj) ∈ rectBox (bM j) (bP j) ∧
      ∀ θ ∈ rectBox δj δj,
        H j (limitedStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j)
          (GhatM j) (GhatP j) θ.1 θ.2) < 0 := by
    intro j
    let L := limitedStepAffineMap dτ dξ (U_stencil j 1) (vCurr j) (vNext j) (GhatM j) (GhatP j)
    have hL0 : L (0, 0) = firstOrderStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j) := by
      rw [limitedStepAffineMap_apply, limitedStep_zero_zero, firstOrderStep_apply]
    have hL_cont : ContinuousAt L (0, 0) :=
      (affineMap_hasFDerivAt L (0, 0)).continuousAt
    have hHL_cont : ContinuousAt (fun θ ↦ H j (L θ)) (0, 0) :=
      (hH_cont j).comp_of_eq hL_cont hL0
    have hnhds : {θ : ℝ × ℝ | H j (L θ) < 0} ∈ nhds ((0 : ℝ), 0) :=
      hHL_cont (Iio_mem_nhds (by dsimp only; rw [hL0]; exact hH_neg j))
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨ρ, hρpos, hρball⟩ := hnhds
    let δj : ℝ := min (bM j) (min (bP j) (ρ / 2))
    have hδj_pos : 0 < δj := lt_min (hb_pos j).1 (lt_min (hb_pos j).2 (by positivity))
    have hδj_M : δj ≤ bM j := min_le_left _ _
    have hδj_P : δj ≤ bP j := (min_le_right _ _).trans (min_le_left _ _)
    have hδj_rho : δj ≤ ρ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δj, hδj_pos, by rw [mem_rectBox_iff]; exact ⟨⟨hδj_pos.le, hδj_M⟩, ⟨hδj_pos.le, hδj_P⟩⟩,
      fun θ hθ ↦ ?_⟩
    rw [mem_rectBox_iff] at hθ
    have hdist : dist θ (0, 0) < ρ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.1.1]; linarith [hθ.1.2]
      · rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ.2.1]; linarith [hθ.2.2]
    have hθ_ball : H j (L θ) < 0 := hρball hdist
    simpa only [L, limitedStepAffineMap_apply] using hθ_ball
  choose δj hδ_pos hδ_box hδ_neg using hcell
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · exact ⟨1, zero_lt_one, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  · have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
    let δ : ℝ := Finset.univ.inf' hne δj
    have hδpos : 0 < δ := by
      rw [Finset.lt_inf'_iff]; intro j _; exact hδ_pos j
    have hδ_le : ∀ j : Fin N, δ ≤ δj j := fun j ↦
      Finset.inf'_le δj (Finset.mem_univ j)
    refine ⟨δ, hδpos, fun j ↦ ?_, fun j ↦ ?_⟩
    · have hj := hδ_box j
      rw [mem_rectBox_iff] at hj ⊢
      exact ⟨⟨hδpos.le, (hδ_le j).trans hj.1.2⟩, ⟨hδpos.le, (hδ_le j).trans hj.2.2⟩⟩
    · have hrect : (δ, δ) ∈ rectBox (bM j) (bP j) := by
        have hj := hδ_box j
        rw [mem_rectBox_iff] at hj ⊢
        exact ⟨⟨hδpos.le, (hδ_le j).trans hj.1.2⟩, ⟨hδpos.le, (hδ_le j).trans hj.2.2⟩⟩
      have hj12 := hS2 j (δ, δ) hrect
      have hVmax : curvV M (limitedStep dτ dξ (U_stencil j 1) (vCurr j) (vNext j)
          (GhatM j) (GhatP j) δ δ) ≤ approxLocalVMax M ε (x j) (U_stencil j) := by
        refine (hs_match j _ hj12.1).mp (le_of_lt (hδ_neg j (δ, δ) ?_))
        rw [mem_rectBox_iff]
        exact ⟨⟨hδpos.le, hδ_le j⟩, ⟨hδpos.le, hδ_le j⟩⟩
      have h1 := (mem_omega1_iff _ _ _ _).mp hj12.1
      have h2 := (mem_omega2_iff M ε _ _).mp hj12.2
      rw [mem_approxLocalDomain_iff]
      exact ⟨h1.1, h1.2.1, h1.2.2, ⟨h2.2.2, hVmax⟩⟩

end Papers.arxiv_2510_04123
