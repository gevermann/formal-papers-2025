module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08657.CriticalExponents
public import Papers.arxiv_2501_08657.StabilityCounterexampleProfiles

import Papers.arxiv_2501_08657.AppendixStability
import Papers.arxiv_2501_08657.CharacteristicExponents
import Papers.arxiv_2501_08657.Defs
import Papers.arxiv_2501_08657.ExistenceSupersolutions
import Papers.arxiv_2501_08657.HalfSpacePowBarrier
import Papers.arxiv_2501_08657.LiouvilleNonexistence
import Papers.arxiv_2501_08657.StabilityCounterexample
import Papers.arxiv_2501_08657.StabilityLemma
import Mathlib.Data.EReal.Operations

/-!
# Concrete Validation Witnesses and Non-Vacuity Checks

Provides concrete, non-vacuous parameter tuples and genuine `EuclideanSpace ℝ (Fin 2) → ℝ`
instantiations for the existence, barrier, stability, Liouville nonexistence, counterexample,
errata, critical-exponent, and Open Problem 2 theorems of Galise–Ishii (`arXiv:2501.08657`).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

private lemma hasNontrivial_of_th1_2 {p : ℝ} (hp : 0 < p) :
    ∃ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (C : NNReal) (M : ℝ),
      HolderWith C (Real.toNNReal (1 / 4)) u ∧ (∀ x, |u x| ≤ M) ∧ (∀ x, 0 ≤ u x) ∧
      HasNontrivialHalfSpaceSupersol 2 (.min 1) (1 / 4) p u := by
  obtain ⟨u, C, hhold, ⟨M, hM⟩, hu_nn, hsup, hout, L, hL, _, hlim⟩ :=
    th1 (k := 1) (N := 2) le_rfl (by norm_num) (s := 1 / 4) (p := p)
      (by norm_num) (by norm_num) hp
  obtain ⟨t, ht, htx⟩ := hlim 0
  let x₀ : EuclideanSpace ℝ (Fin 2) := t • eLast 2
  have hx₀_lc : lastCoord x₀ = t := by
    dsimp only [x₀]; rw [lastCoord_smul, lastCoord_eLast (by norm_num), mul_one]
  refine ⟨u, C, M, hhold, hM, hu_nn, (hasNontrivialHalfSpaceSupersol_iff _ _ _ _ _).2 ?_⟩
  exact ⟨hsup, hout, fun x _ ↦ hu_nn x,
    ⟨x₀, by rwa [mem_halfSpacePos_iff, hx₀_lc], by rw [htx x₀ hx₀_lc]; exact hL.ne'⟩⟩

private lemma hasLittleO_of_bounded {p : ℝ} (hp₁ : p < 1)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : ∀ x, |u x| ≤ M)
    (hu : HasNontrivialHalfSpaceSupersol 2 (.min 1) (1 / 4) p u) :
    HasLittleOHalfSpaceSupersol 2 (.min 1) (1 / 4) p u := by
  rw [hasLittleOHalfSpaceSupersol_iff]
  refine ⟨hu, ?_⟩
  have hα : 0 < 2 * (1 / 4 : ℝ) / (1 - p) := div_pos (by norm_num) (sub_pos.2 hp₁)
  have hnorm : Tendsto (norm : EuclideanSpace ℝ (Fin 2) → ℝ)
      (comap norm atTop ⊓ 𝓟 (halfSpacePos 2)) atTop := tendsto_comap.mono_left inf_le_left
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
      max M 0 * ‖x‖ ^ (-(2 * (1 / 4 : ℝ) / (1 - p))))
      (comap norm atTop ⊓ 𝓟 (halfSpacePos 2)) (𝓝 0) :=
    ((by simpa only [mul_zero] using (_root_.tendsto_rpow_neg_atTop hα).const_mul (max M 0) :
      Tendsto (fun r : ℝ ↦ max M 0 * r ^ (-(2 * (1 / 4 : ℝ) / (1 - p)))) atTop (𝓝 0))).comp
      hnorm
  refine squeeze_zero' (Eventually.of_forall fun x ↦ div_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (norm_nonneg _) _)) ?_ hlim
  filter_upwards [hnorm.eventually (eventually_ge_atTop (1 : ℝ))] with x (hx1 : 1 ≤ ‖x‖)
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans_le hx1
  rw [div_eq_mul_inv, ← Real.rpow_neg hx0.le]
  exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left M 0)) (Real.rpow_nonneg hx0.le _)

private lemma isHalfSpacePowSupersol_zero {N : ℕ} (op : TruncLapKind) (hkN : op.rank ≤ N)
    {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp₀ : 0 < p) :
    IsHalfSpacePowSupersol op s p (0 : EuclideanSpace ℝ (Fin N) → ℝ) := by
  rw [isHalfSpacePowSupersol_iff]
  refine ⟨isViscositySupersol_of_classical op hkN hs₀ hs₁
    (MemGrowthSpaceOn.const hs₀ (halfSpacePos N) 0)
    (continuous_const.lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun _ _ ↦ contDiffAt_const) fun x₀ _ ↦ ?_, fun _ _ ↦ le_rfl⟩
  change truncFracOp op s (fun _ ↦ (0 : ℝ)) x₀ + (0 : ℝ) ^ p ≤ 0
  rw [truncFracOp_const op hkN s 0 x₀, Real.zero_rpow hp₀.ne', add_zero]

/-- Concrete half-space geometry validation in dimension `N = 2`. -/
theorem validation_halfSpace_geometry :
    eLast 2 ∈ halfSpacePos 2 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∉ halfSpacePos 2 ∧
    (halfSpacePos 2).Nonempty ∧ IsConnected (halfSpacePos 2) := by
  have hc := isConnected_halfSpacePos (N := 2) (by norm_num)
  exact ⟨eLast_mem_halfSpacePos (by norm_num), by simp [mem_halfSpacePos_iff], hc.nonempty, hc⟩

/-- Validation of `prop_0801prop1`, `remark_T49_5`, and `remark_139eq1` at `N = 2`, `k = 1`,
`s = 1 / 4`, `μ = 1 / 8`, and `x = eLast 2`. -/
theorem validation_halfSpacePow_barriers :
    (∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 → ∀ x ∈ halfSpacePos 2,
      dirFracOp (1 / 4) ξ (halfSpacePow (1 / 8)) x ≤ 0) ∧
    (∀ op : TruncLapKind, op.rank ≤ 2 →
      IsViscositySupersol op (1 / 4) (halfSpacePos 2) (fun _ _ ↦ 0) (halfSpacePow (1 / 8))) ∧
    halfSpacePowConst (1 / 4) (1 / 8) < 0 ∧
    dirFracOp (1 / 4) (eLast 2) (halfSpacePow (1 / 8)) (eLast 2) =
      fracConst (1 / 4) * halfSpacePowConst (1 / 4) (1 / 8) ∧
    truncFracOpMax 1 (1 / 4) (halfSpacePow (1 / 8)) (eLast 2) = 0 ∧
    ∀ p : ℝ, 0 < truncFracOpMax 1 (1 / 4) (halfSpacePow (1 / 8)) (eLast 2) +
      (halfSpacePow (1 / 8) (eLast 2)) ^ p := by
  have hx : eLast 2 ∈ halfSpacePos 2 := eLast_mem_halfSpacePos (by norm_num)
  have hP := prop_0801prop1 (N := 2) (by norm_num) (s := 1 / 4) (μ := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hT := remark_T49_5 (N := 2) (by norm_num) (s := 1 / 4) (μ := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) hx
  have hR := remark_139eq1 (k := 1) (N := 2) le_rfl (by norm_num) (s := 1 / 4) (μ := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx
  have hdir : dirFracOp (1 / 4) (eLast 2) (halfSpacePow (1 / 8)) (eLast 2) =
      fracConst (1 / 4) * halfSpacePowConst (1 / 4) (1 / 8) := by
    simpa [lastCoord_eLast (N := 2) (by norm_num)] using hT.2.1
  exact ⟨hP.1, hP.2, hT.1, hdir, hR.1, hR.2⟩

/-- Validation of `th1`, `HasNontrivialHalfSpaceSupersol.powTransform` (`propS2`), and
`HasLittleOHalfSpaceSupersol` at `N = 2`, `k = 1`, `s = 1 / 4`. -/
theorem validation_th1_and_propS2 :
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      HasNontrivialHalfSpaceSupersol 2 (.min 1) (1 / 4) 2 u ∧
      HasNontrivialHalfSpaceSupersol 2 (.min 1) (1 / 4) 3 (powTransform 2 3 u)) ∧
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      HasLittleOHalfSpaceSupersol 2 (.min 1) (1 / 4) (1 / 2) u ∧
      HasLittleOHalfSpaceSupersol 2 (.min 1) (1 / 4) (1 / 4) (powTransform (1 / 2) (1 / 4) u)) ∧
    (∃ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      HasLittleOHalfSpaceSupersol 2 (.min 1) (1 / 4) (1 / 4) w) := by
  obtain ⟨u₁, _, _, _, _, _, hu₁⟩ := hasNontrivial_of_th1_2 (p := 2) (by norm_num)
  have hu₁_3 := hu₁.powTransform (N := 2) (op := .min 1) le_rfl (by norm_num)
    (s := 1 / 4) (p := 2) (q := 3) (by norm_num) (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)
  obtain ⟨u₂, _, M₂, _, hM₂, hu₂_nn, hu₂⟩ := hasNontrivial_of_th1_2 (p := 1 / 2) (by norm_num)
  have hu₂_q := hu₂.powTransform (N := 2) (op := .min 1) le_rfl (by norm_num)
    (s := 1 / 4) (p := 1 / 2) (q := 1 / 4) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num, by norm_num⟩)
  have hpq : (1 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 / 4) ∨ (1 / 4 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1) :=
    Or.inr ⟨by norm_num, by norm_num⟩
  have hpow_bd : ∀ x : EuclideanSpace ℝ (Fin 2), |powTransform (1 / 2) (1 / 4) u₂ x| ≤
      powTransformScale (1 / 2) (1 / 4) * (max M₂ 0) ^ powTransformExp (1 / 2) (1 / 4) :=
    fun x ↦ by
      rw [powTransform_apply, abs_mul, abs_of_pos (powTransformScale_pos hpq),
        abs_of_nonneg (Real.rpow_nonneg (hu₂_nn x) _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hu₂_nn x)
        ((le_abs_self (u₂ x)).trans ((hM₂ x).trans (le_max_left M₂ 0)))
        (powTransformExp_mem_Ioo hpq).1.le) (powTransformScale_pos hpq).le
  obtain ⟨u₃, _, M₃, _, hM₃, _, hu₃⟩ := hasNontrivial_of_th1_2 (p := 1 / 4) (by norm_num)
  exact ⟨⟨u₁, hu₁, hu₁_3⟩,
    ⟨u₂, hasLittleO_of_bounded (by norm_num) hM₂ hu₂,
      hasLittleO_of_bounded (by norm_num) hpow_bd hu₂_q⟩,
    ⟨u₃, hasLittleO_of_bounded (by norm_num) hM₃ hu₃⟩⟩

/-- Validation of `thIN` and `HasPosHalfSpaceSupersol.powTransform` (`propS`) at `N = 2` and
`s = 1 / 4`. -/
theorem validation_thIN_and_propS :
    let p : ℝ := 1 + 2 * (1 / 4) / gammaPlus 2 (1 / 4) + 1
    let q : ℝ := p + 1
    1 < p ∧ p < q ∧
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      HasPosHalfSpaceSupersol 2 (.min 2) (1 / 4) p u ∧
      Tendsto u (comap norm atTop) (𝓝 0) ∧
      HasPosHalfSpaceSupersol 2 (.min 2) (1 / 4) q (powTransform p q u) := by
  intro p q
  have hgp_pos : 0 < gammaPlus 2 (1 / 4) :=
    (gammaTilde_spec (N := 2) (by norm_num) (s := 1 / 4) (by norm_num) (by norm_num)).1.trans
      (lemma_T49_1 (N := 2) (by norm_num) (s := 1 / 4) (by norm_num) (by norm_num)).1
  have hfrac : 0 < 2 * (1 / 4 : ℝ) / gammaPlus 2 (1 / 4) := div_pos (by norm_num) hgp_pos
  have hp1 : 1 < p := by dsimp only [p]; linarith
  have hpq : p < q := by dsimp only [q]; linarith
  obtain ⟨u, _, _, hsup, hout, hpos, hlim⟩ := thIN (N := 2) (by norm_num) (s := 1 / 4) (p := p)
    (by norm_num) (by norm_num) (by dsimp only [p]; linarith)
  have hu_pos : HasPosHalfSpaceSupersol 2 (.min 2) (1 / 4) p u :=
    (hasPosHalfSpaceSupersol_iff 2 (.min 2) (1 / 4) p u).2 ⟨hsup, hout, hpos⟩
  exact ⟨hp1, hpq, u, hu_pos, hlim, hu_pos.powTransform (N := 2) (op := .min 2)
    (hk₁ := by norm_num) (hkN := by norm_num) (s := 1 / 4) (p := p) (q := q)
    (by norm_num) (by norm_num) (Or.inl ⟨hp1, hpq⟩)⟩

/-- Validation of `th_singular` and `HasPosHalfSpaceSupersol.powTransform` at `N = 2`, `s = 1 / 4`,
`p = -2`, and `q = -3` for both `.min 1` and `.max 2`. -/
theorem validation_th_singular_and_propS :
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      HasPosHalfSpaceSupersol 2 (.min 1) (1 / 4) (-2) u ∧
      HasPosHalfSpaceSupersol 2 (.min 1) (1 / 4) (-3) (powTransform (-2) (-3) u)) ∧
    (∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      HasPosHalfSpaceSupersol 2 (.max 2) (1 / 4) (-2) u ∧
      HasPosHalfSpaceSupersol 2 (.max 2) (1 / 4) (-3) (powTransform (-2) (-3) u)) := by
  obtain ⟨u₁, _, _, _, hsup₁, hout₁, hpos₁⟩ := th_singular (N := 2) (by norm_num) (s := 1 / 4)
    (p := -2) (by norm_num) (by norm_num) (by norm_num) (.min 1)
    (Or.inl ⟨1, le_rfl, by norm_num, rfl⟩)
  have hu₁ : HasPosHalfSpaceSupersol 2 (.min 1) (1 / 4) (-2) u₁ :=
    (hasPosHalfSpaceSupersol_iff 2 (.min 1) (1 / 4) (-2) u₁).2 ⟨hsup₁, hout₁, hpos₁⟩
  obtain ⟨u₂, _, _, _, hsup₂, hout₂, hpos₂⟩ := th_singular (N := 2) (by norm_num) (s := 1 / 4)
    (p := -2) (by norm_num) (by norm_num) (by norm_num) (.max 2) (Or.inr rfl)
  have hu₂ : HasPosHalfSpaceSupersol 2 (.max 2) (1 / 4) (-2) u₂ :=
    (hasPosHalfSpaceSupersol_iff 2 (.max 2) (1 / 4) (-2) u₂).2 ⟨hsup₂, hout₂, hpos₂⟩
  exact ⟨⟨u₁, hu₁, hu₁.powTransform (N := 2) (op := .min 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩)⟩,
    ⟨u₂, hu₂, hu₂.powTransform (N := 2) (op := .max 2) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩)⟩⟩

/-- Joint validation of all hypotheses of `stability_eps` and `stability` (along
`ε_n = 1 / (n + 1)`) on a nontrivial `th1` supersolution at `N = 2`, `k = 1`, `s = 1 / 4`,
`q = 2`. -/
theorem validation_stability_eps :
    ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∃ x ∈ halfSpacePos 2, u x ≠ 0) ∧
      MemGrowthSpace (1 / 4) u ∧ LowerSemicontinuous u ∧ (∃ C : ℝ, ∀ x, -C ≤ u x) ∧
      (let vEps : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun ε x ↦ u x + ε
       let gEps : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
         fun ε x ↦ (u x + ε) ^ (2 : ℝ) - (u x) ^ (2 : ℝ)
       (∀ ε > 0, IsViscositySupersol (.min 1) (1 / 4) (halfSpacePos 2)
         (fun x y ↦ y ^ (2 : ℝ) - gEps ε x) (vEps ε)) ∧
       (∀ ε > 0, LowerSemicontinuous (vEps ε)) ∧
       (∀ ε > 0, ∀ x, u x < vEps ε x) ∧
       (∀ x, Tendsto (fun ε ↦ vEps ε x) (𝓝[>] 0) (𝓝 (u x))) ∧
       (∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → K ⊆ halfSpacePos 2 →
         ∀ η > 0, ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ∀ x ∈ K, |gEps ε x| < η) ∧
       IsViscositySupersol (.min 1) (1 / 4) (halfSpacePos 2) (fun _ y ↦ y ^ (2 : ℝ)) u) := by
  obtain ⟨u, _, M, hhold, hM, _, hu_nt⟩ := hasNontrivial_of_th1_2 (p := 2) (by norm_num)
  rw [hasNontrivialHalfSpaceSupersol_iff] at hu_nt
  rcases hu_nt with ⟨hu_sup, _, _, hne⟩
  have hu_vis := hu_sup.1
  have huS : MemGrowthSpace (1 / 4) u := (isViscositySupersol_iff _ _ _ _ _).1 hu_vis |>.1
  have hu_cont : Continuous u := hhold.continuous (Real.toNNReal_pos.mpr (by norm_num))
  have hu_lsc : LowerSemicontinuous u := hu_cont.lowerSemicontinuous
  have hu_bdd_below : ∀ x, -M ≤ u x := fun x ↦ by linarith [(abs_le.1 (hM x)).1]
  let vEps : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun ε x ↦ u x + ε
  let gEps : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun ε x ↦ (u x + ε) ^ (2 : ℝ) - (u x) ^ (2 : ℝ)
  have hvEps_vis : ∀ ε > 0, IsViscositySupersol (.min 1) (1 / 4) (halfSpacePos 2)
      (fun x y ↦ y ^ (2 : ℝ) - gEps ε x) (vEps ε) := fun ε _ ↦ by
    rw [isViscositySupersol_iff]
    refine ⟨huS.add_const ε,
      (hu_cont.add continuous_const).lowerSemicontinuous.lowerSemicontinuousOn _,
      fun x₀ hx₀ r hr hball φ hφ hφ0 hφle ↦ ?_⟩
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ φ x - ε
    have hpatch : patchOnBall (vEps ε) φ x₀ r = fun y ↦ patchOnBall u ψ x₀ r y + ε := by
      ext y; by_cases hy : y ∈ Metric.ball x₀ r
      · rw [patchOnBall_of_mem _ _ hy, patchOnBall_of_mem _ _ hy]; dsimp only [ψ]; ring
      · rw [patchOnBall_of_notMem _ _ hy, patchOnBall_of_notMem _ _ hy]
    have hineq := ((isViscositySupersol_iff _ _ _ _ _).1 hu_vis).2.2 x₀ hx₀ r hr hball
      ψ (hφ.sub contDiffOn_const) (by dsimp only [ψ, vEps] at hφ0 ⊢; linarith)
      (fun x hx ↦ by dsimp only [ψ]; linarith [hφle x hx])
    rw [hpatch, truncFracOp_add_const]; dsimp only [vEps, gEps]; linarith
  have hvEps_lsc : ∀ ε > 0, LowerSemicontinuous (vEps ε) :=
    fun ε _ ↦ (hu_cont.add continuous_const).lowerSemicontinuous
  have hvEps_gt : ∀ ε > 0, ∀ x, u x < vEps ε x := fun ε hε x ↦ by dsimp only [vEps]; linarith
  have hvEps_lim : ∀ x, Tendsto (fun ε ↦ vEps ε x) (𝓝[>] 0) (𝓝 (u x)) := fun x ↦ by
    have hcont : ContinuousAt (fun ε : ℝ ↦ u x + ε) 0 := continuousAt_const.add continuousAt_id
    simpa [vEps] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hgEps_lim : ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → K ⊆ halfSpacePos 2 →
      ∀ η > 0, ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ∀ x ∈ K, |gEps ε x| < η := fun _ _ _ η hη ↦ by
    let B : ℝ := 2 * max M 0 + 1; have hB : 0 < B := by positivity
    refine ⟨min 1 (η / B), lt_min zero_lt_one (div_pos hη hB), fun ε hε x _ ↦ ?_⟩
    have hg_eq : gEps ε x = ε * (2 * u x + ε) := by
      dsimp only [gEps]; rw [Real.rpow_two, Real.rpow_two]; ring
    have hbd : |2 * u x + ε| ≤ B := by
      calc |2 * u x + ε| ≤ |2 * u x| + |ε| := abs_add_le _ _
        _ = 2 * |u x| + ε := by rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_pos hε.1]
        _ ≤ B := by linarith [(hM x).trans (le_max_left M 0), hε.2.trans_le (min_le_left _ _)]
    calc |gEps ε x| = ε * |2 * u x + ε| := by rw [hg_eq, abs_mul, abs_of_pos hε.1]
      _ ≤ ε * B := mul_le_mul_of_nonneg_left hbd hε.1.le
      _ < (η / B) * B := mul_lt_mul_of_pos_right (hε.2.trans_le (min_le_right _ _)) hB
      _ = η := div_mul_cancel₀ η hB.ne'
  have hrec_eps := stability_eps (.min 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    huS hu_lsc hu_bdd_below vEps gEps hvEps_vis hvEps_lsc hvEps_gt hvEps_lim hgEps_lim
  let εSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < εSeq n := fun n ↦ div_pos one_pos (by positivity : (0 : ℝ) < n + 1)
  have _hrec_seq := stability (.min 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    huS hu_lsc hu_bdd_below (fun n ↦ vEps (εSeq n)) (fun n ↦ gEps (εSeq n))
    (fun n ↦ hvEps_vis (εSeq n) (hε_pos n)) (fun n ↦ hvEps_lsc (εSeq n) (hε_pos n))
    (fun n x ↦ (hvEps_gt (εSeq n) (hε_pos n) x).le)
    (fun x ↦ (hvEps_lim x).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hε_pos)))
    (fun K hK hKs η hη ↦ by
      obtain ⟨δ, hδ, h_unif⟩ := hgEps_lim K hK hKs η hη
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
      refine ⟨N₀, fun n hn x hx ↦ h_unif (εSeq n) ⟨hε_pos n, ?_⟩ x hx⟩
      have h_gt : 1 / δ < (n : ℝ) + 1 :=
        lt_of_lt_of_le hN₀ (by linarith [(Nat.cast_le (α := ℝ)).mpr hn])
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
        ((div_lt_iff₀ hδ).mp h_gt |> fun h ↦ by linarith))
  exact ⟨u, hne, huS, hu_lsc, ⟨M, hu_bdd_below⟩,
    hvEps_vis, hvEps_lsc, hvEps_gt, hvEps_lim, hgEps_lim, hrec_eps⟩

/-- Parameter consistency, zero-solution PDE checks, non-positivity diagnostics, global zero
instantiations, and singular sharpness contrast for `th3`, `th4`, `th_INsublinear`,
`prop_1novprop1`, `thmsingular`, `th3_global_zero`, `th4_global_zero`, and `th_singular`. -/
theorem validation_liouville_nonexistence_consistency :
    (1 + 1 / 8 : ℝ) < 1 + 2 * (1 / 4) / (gammaBar 1 (1 / 4) + 1) ∧
    (2 : ℝ) < 1 / (1 - 3 / 4) ∧ (1 / 8 : ℝ) < 2 * (1 / 4) / (1 - (-1)) ∧
    IsHalfSpacePowSupersol (.max 1) (1 / 4) (1 + 1 / 8) (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
    IsHalfSpacePowSupersol (.max 1) (3 / 4) 2 (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
    IsHalfSpacePowSupersol (.min 2) (1 / 4) (1 / 2) (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ∧
    ¬ HasNontrivialHalfSpaceSupersol 2 (.min 2) (1 / 4) (1 / 2) 0 ∧
    (¬ ∀ x ∈ halfSpacePos 2, 0 < (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x) ∧
    (∀ x, (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0) ∧
    (∀ C > 0, ∀ {u : EuclideanSpace ℝ (Fin 2) → ℝ},
      IsHalfSpacePowSupersol (.min 2) (1 / 4) (-1) u →
      (∀ x ∈ halfSpacePos 2, 0 < u x ∧ u x ≤ C * (1 + ‖x‖) ^ (1 / 8 : ℝ)) → False) ∧
    ∃ (u : EuclideanSpace ℝ (Fin 2) → ℝ) (C : NNReal),
      HolderWith C (Real.toNNReal (2 * (1 / 4) / (1 - (-2)))) u ∧
      HasPosHalfSpaceSupersol 2 (.min 2) (1 / 4) (-2) u ∧
      ¬ ∃ K > 0, ∀ x ∈ halfSpacePos 2, u x ≤ K * (1 + ‖x‖) ^ (1 / 12 : ℝ) := by
  have hgb := (gammaBar_spec (k := 1) (s := 1 / 4) le_rfl (by norm_num) (by norm_num)
    (fun _ ↦ by norm_num)).1
  have hth3_p : (1 + 1 / 8 : ℝ) < 1 + 2 * (1 / 4) / (gammaBar 1 (1 / 4) + 1) := by
    have hdiv : (1 / 4 : ℝ) < 2 * (1 / 4) / (gammaBar 1 (1 / 4) + 1) := by
      rw [lt_div_iff₀ (by linarith [hgb.1])]; linarith [hgb.2]
    linarith
  have hz3 := isHalfSpacePowSupersol_zero (.max 1) (N := 2) (by norm_num)
    (s := 1 / 4) (p := 1 + 1 / 8) (by norm_num) (by norm_num) (by norm_num)
  have hz4 := isHalfSpacePowSupersol_zero (.max 1) (N := 2) (by norm_num)
    (s := 3 / 4) (p := 2) (by norm_num) (by norm_num) (by norm_num)
  have hzsub := isHalfSpacePowSupersol_zero (.min 2) (N := 2) le_rfl
    (s := 1 / 4) (p := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have _h1 := th_INsublinear (N := 2) (by norm_num) (s := 1 / 4) (p := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hzsub (fun _ _ ↦ le_rfl)
  have _h2 := prop_1novprop1 (N := 2) (by norm_num) (.max 1)
    (Or.inr ⟨1, rfl, le_rfl, by norm_num⟩) (s := 1 / 4) (p := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isHalfSpacePowSupersol_zero (.max 1) (N := 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)) (fun _ _ ↦ le_rfl)
  have _h3 := th3 (k := 1) (N := 2) le_rfl (by norm_num) (by norm_num) (s := 1 / 4) (p := 1 + 1 / 8)
    (by norm_num) (by norm_num) (fun _ ↦ by norm_num) (by norm_num) hth3_p hz3 (fun _ _ ↦ le_rfl)
  have _h4 := th4 (N := 2) (by norm_num) (s := 3 / 4) (p := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hz4 (fun _ _ ↦ le_rfl)
  have hg3 := th3_global_zero (k := 1) (N := 2) le_rfl (by norm_num) (by norm_num) (s := 1 / 4)
    (p := 1 + 1 / 8) (by norm_num) (by norm_num) (fun _ ↦ by norm_num) (by norm_num) hth3_p
    continuous_const.lowerSemicontinuous (fun _ ↦ le_rfl) hz3
  have _hg4 := th4_global_zero (N := 2) (by norm_num) (s := 3 / 4) (p := 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) continuous_const.lowerSemicontinuous
    (fun _ ↦ le_rfl) hz4
  have hnot_nt : ¬ HasNontrivialHalfSpaceSupersol 2 (.min 2) (1 / 4) (1 / 2) 0 := by
    intro h; rw [hasNontrivialHalfSpaceSupersol_iff] at h
    obtain ⟨_, _, _, _, _, hxne⟩ := h; exact hxne rfl
  have hnot_pos : ¬ ∀ x ∈ halfSpacePos 2, 0 < (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x := fun h ↦
    (lt_self_iff_false (0 : ℝ)).1 (h (eLast 2) (eLast_mem_halfSpacePos (by norm_num)))
  obtain ⟨u, C, hhold, _, hsup, hout, hpos⟩ := th_singular (N := 2) (by norm_num) (s := 1 / 4)
    (p := -2) (by norm_num) (by norm_num) (by norm_num) (.min 2)
    (Or.inl ⟨2, by norm_num, le_rfl, rfl⟩)
  exact ⟨hth3_p, by norm_num, by norm_num, hz3, hz4, hzsub, hnot_nt, hnot_pos, hg3,
    fun C hC u hu hbd ↦ thmsingular (N := 2) (by norm_num) (.min 2) (by norm_num) le_rfl
      (s := 1 / 4) (p := -1) (α := 1 / 8) (C := C) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hC hu hbd,
    ⟨u, C, hhold, (hasPosHalfSpaceSupersol_iff _ _ _ _ _).2 ⟨hsup, hout, hpos⟩, by
      rintro ⟨K, hK, hbd⟩
      exact thmsingular (N := 2) (by norm_num) (.min 2) (by norm_num) le_rfl (s := 1 / 4) (p := -2)
        (α := 1 / 12) (C := K) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hK hsup fun x hx ↦ ⟨hpos x hx, hbd x hx⟩⟩⟩

/-- Validation of `example_311224eq3` and all seven confirmed errata theorems (`erratum_0701peq2_*`
at `N = 2, s = 1 / 4` and `erratum_311224eq3_step_*` at `N = 2, r = 1`). -/
theorem validation_counterexample_and_errata :
    (let y : EuclideanSpace ℝ (Fin 2) := (-Real.sqrt 2) • eLast 2
     let u : EuclideanSpace ℝ (Fin 2) → ℝ :=
       fun x ↦ by classical exact if x ∈ Metric.ball y 1 then 1 else 0
     LowerSemicontinuous u ∧ (∃ M, ∀ x, |u x| ≤ M) ∧ (∀ x, 0 ≤ u x) ∧
     (∀ x ∈ halfSpacePos 2, u x = 0) ∧ u y = 1 ∧ 0 < u y ∧
     IsHalfSpacePowSupersol (.min 2) (1 / 4) 2 u) ∧
    (∃ γ > 0, cRadial 2 (1 / 4) γ < cNPlus 2 (1 / 4) γ) ∧
    (¬ ∀ γ > 0, cNPlus 2 (1 / 4) γ < cRadial 2 (1 / 4) γ) ∧
    (∀ γ > 0, cNPlus 2 (1 / 4) γ < (2 : ℝ) * cRadial 2 (1 / 4) γ) ∧
    (∀ γ, 0 < γ → γ ≤ gammaTilde 2 (1 / 4) → cNPlus 2 (1 / 4) γ < cRadial 2 (1 / 4) γ) ∧
    (∀ γ, 0 < γ → γ ≤ gammaPlus 2 (1 / 4) → cNPlus 2 (1 / 4) γ < cRadial 2 (1 / 4) γ) ∧
    (let y : EuclideanSpace ℝ (Fin 2) := (-Real.sqrt 2 * 1) • eLast 2
     y ∉ closure (halfSpacePos 2) ∧ lastCoord y ≤ -Real.sqrt 2 * 1 ∧
       ¬ (-lastCoord y > Real.sqrt 2 * 1)) ∧
    Real.sqrt 2 * 1 < ‖eLast 2 - ((-Real.sqrt 2) • eLast 2)‖ := by
  let y : EuclideanSpace ℝ (Fin 2) := (-Real.sqrt 2) • eLast 2
  have hy_lc : lastCoord y ≤ -Real.sqrt 2 * 1 := by
    dsimp only [y]; rw [lastCoord_smul, lastCoord_eLast (N := 2) (by norm_num)]
  obtain ⟨hlsc, hbd, hnn, hzero, _, hsup⟩ := example_311224eq3 (N := 2) (by norm_num)
    (s := 1 / 4) (p := 2) (r := 1) (by norm_num) (by norm_num) (by norm_num) zero_lt_one hy_lc
    (f := fun _ ↦ 1) continuousOn_const.lowerSemicontinuousOn ⟨1, fun _ _ ↦ by norm_num⟩
    (fun _ _ ↦ zero_le_one) ⟨y, Metric.mem_ball_self zero_lt_one, zero_lt_one⟩
  have huy : (fun x ↦ by classical exact if x ∈ Metric.ball y (1 : ℝ) then (1 : ℝ) else 0) y =
      (1 : ℝ) := by
    classical exact ite_eq_left_iff.mpr fun h ↦ absurd (Metric.mem_ball_self zero_lt_one) h
  exact ⟨⟨hlsc, hbd, hnn, hzero, huy, by linarith [huy], hsup⟩,
    erratum_0701peq2_witness (N := 2) (by norm_num) (s := 1 / 4) (by norm_num) (by norm_num),
    erratum_0701peq2_disproof (N := 2) (by norm_num) (s := 1 / 4) (by norm_num) (by norm_num),
    erratum_0701peq2_repair_mul (N := 2) (by norm_num) (s := 1 / 4) (by norm_num) (by norm_num),
    erratum_0701peq2_repair_le_gammaTilde (N := 2) (by norm_num) (s := 1 / 4)
      (by norm_num) (by norm_num),
    erratum_0701peq2_repair_le_gammaPlus (N := 2) (by norm_num) (s := 1 / 4)
      (by norm_num) (by norm_num),
    erratum_311224eq3_step_disproof (N := 2) (by norm_num) (r := 1) zero_lt_one,
    erratum_311224eq3_step_repair (N := 2) (r := 1) (eLast_mem_halfSpacePos (by norm_num)) hy_lc⟩

/-- Validation of scheme-table critical exponents (`pStar`, `pSubStar`, `pSubStarLittleO`),
interval non-degeneracy, `openProblem2_supersol`, `pStar_max_upper`, and `pStar_max_mem_Icc` at
`N = 2`, `k = 1`, `s = 1 / 4`. -/
theorem validation_critical_exponents_and_open_problem_2 :
    pStar 2 (.min 1) (1 / 4) = (1 : EReal) ∧
    pSubStar 2 (.min 1) (1 / 4) = (1 : EReal) ∧
    pSubStarLittleO 2 (.min 1) (1 / 4) = (1 : EReal) ∧
    ((1 : EReal) ≤ pStar 2 (.min 2) (1 / 4) ∧
      pStar 2 (.min 2) (1 / 4) ≤ ((1 + 2 * (1 / 4) / gammaPlus 2 (1 / 4) : ℝ) : EReal)) ∧
    pSubStarLittleO 2 (.min 2) (1 / 4) = ⊥ ∧
    (((-1 : ℝ) : EReal) ≤ pSubStar 2 (.min 2) (1 / 4) ∧
      pSubStar 2 (.min 2) (1 / 4) ≤ (0 : EReal)) ∧
    ((1 + 2 * (1 / 4) / (gammaBar 1 (1 / 4) + 1) : ℝ) : EReal) <
      ((1 + 2 * (1 / 4) / gammaBar 1 (1 / 4) : ℝ) : EReal) ∧
    (let p : ℝ := 1 + 2 * (1 / 4) / gammaBar 1 (1 / 4) + 1
     ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
       LowerSemicontinuous u ∧ ContinuousOn u (halfSpacePos 2) ∧
       (∃ M : ℝ, ∀ x, |u x| ≤ M) ∧ HasPosHalfSpaceSupersol 2 (.max 1) (1 / 4) p u) ∧
    pStar 2 (.max 1) (1 / 4) ≤ ((1 + 2 * (1 / 4) / gammaBar 1 (1 / 4) : ℝ) : EReal) ∧
    pStar 2 (.max 1) (1 / 4) ∈
      Set.Icc ((1 + 2 * (1 / 4) / (gammaBar 1 (1 / 4) + 1) : ℝ) : EReal)
        ((1 + 2 * (1 / 4) / gammaBar 1 (1 / 4) : ℝ) : EReal) := by
  have hgb_pos : 0 < gammaBar 1 (1 / 4) :=
    (gammaBar_spec (k := 1) (s := 1 / 4) le_rfl (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num)).1.1
  have hnondeg : ((1 + 2 * (1 / 4) / (gammaBar 1 (1 / 4) + 1) : ℝ) : EReal) <
      ((1 + 2 * (1 / 4) / gammaBar 1 (1 / 4) : ℝ) : EReal) := by
    rw [EReal.coe_lt_coe_iff]
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2 * (1 / 4)) hgb_pos
      (lt_add_one (gammaBar 1 (1 / 4)))]
  exact ⟨pStar_min_lt (k := 1) (N := 2) le_rfl (by norm_num) (by norm_num) (by norm_num),
    pSubStar_min_lt (k := 1) (N := 2) le_rfl (by norm_num) (by norm_num) (by norm_num),
    pSubStarLittleO_min_lt (k := 1) (N := 2) le_rfl (by norm_num) (by norm_num) (by norm_num),
    pStar_min_eq (N := 2) (by norm_num) (by norm_num) (by norm_num),
    pSubStarLittleO_min_eq (N := 2) (by norm_num) (by norm_num) (by norm_num),
    pSubStar_min_eq (N := 2) (by norm_num) (by norm_num) (by norm_num),
    hnondeg,
    openProblem2_supersol (k := 1) (N := 2) le_rfl (by norm_num) (by norm_num)
      (s := 1 / 4) (p := 1 + 2 * (1 / 4) / gammaBar 1 (1 / 4) + 1) (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) (by linarith),
    pStar_max_upper (k := 1) (N := 2) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun _ ↦ by norm_num),
    pStar_max_mem_Icc (k := 1) (N := 2) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun _ ↦ by norm_num)⟩

/-- Validation of the `Lemma \ref{stability}` half-space lower semicontinuity counterexample and
all three formal disproofs (`erratum_stability_witness`, `erratum_stability_eps_disproof`,
`erratum_stability_disproof`, `erratum_stability_le_disproof`). -/
theorem validation_stability_erratum :
    (MemGrowthSpace (1 / 4) stabilityCeLimit ∧
      LowerSemicontinuousOn stabilityCeLimit (halfSpacePos 2) ∧
      ¬ IsViscositySupersol (.max 2) (1 / 4) (halfSpacePos 2) (fun _ y ↦ y ^ (2 : ℝ))
        stabilityCeLimit) ∧
    (¬ (∀ {N : ℕ}, 2 ≤ N → ∀ (op : TruncLapKind), 1 ≤ op.rank → op.rank ≤ N →
      ∀ {s q : ℝ}, 0 < s → s < 1 → 0 < q →
      ∀ {v : EuclideanSpace ℝ (Fin N) → ℝ},
      MemGrowthSpace s v → LowerSemicontinuousOn v (halfSpacePos N) →
      ∀ {C : ℝ}, 0 < C → (∀ x, -C ≤ v x) →
      ∀ (vEps gEps : ℝ → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ ε > 0, IsViscositySupersol op s (halfSpacePos N)
        (fun x y ↦ y ^ q - gEps ε x) (vEps ε)) →
      (∀ ε > 0, LowerSemicontinuous (vEps ε)) →
      (∀ ε > 0, ∀ x, v x < vEps ε x) →
      (∀ x, Tendsto (fun ε ↦ vEps ε x) (𝓝[>] 0) (𝓝 (v x))) →
      (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ halfSpacePos N →
        ∀ η > 0, ∃ δ > 0, ∀ ε ∈ Set.Ioo 0 δ, ∀ x ∈ K, |gEps ε x| < η) →
      IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ q) v)) ∧
    (¬ (∀ {N : ℕ}, 2 ≤ N → ∀ (op : TruncLapKind), 1 ≤ op.rank → op.rank ≤ N →
      ∀ {s q : ℝ}, 0 < s → s < 1 → 0 < q →
      ∀ {v : EuclideanSpace ℝ (Fin N) → ℝ},
      MemGrowthSpace s v → LowerSemicontinuousOn v (halfSpacePos N) →
      ∀ {C : ℝ}, 0 < C → (∀ x, -C ≤ v x) →
      ∀ (vSeq gSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ n, IsViscositySupersol op s (halfSpacePos N)
        (fun x y ↦ y ^ q - gSeq n x) (vSeq n)) →
      (∀ n, LowerSemicontinuous (vSeq n)) →
      (∀ n x, v x < vSeq n x) →
      (∀ x, Tendsto (fun n ↦ vSeq n x) atTop (𝓝 (v x))) →
      (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ halfSpacePos N →
        ∀ η > 0, ∃ N₀, ∀ n ≥ N₀, ∀ x ∈ K, |gSeq n x| < η) →
      IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ q) v)) ∧
    (¬ (∀ {N : ℕ}, 2 ≤ N → ∀ (op : TruncLapKind), 1 ≤ op.rank → op.rank ≤ N →
      ∀ {s q : ℝ}, 0 < s → s < 1 → 0 < q →
      ∀ {v : EuclideanSpace ℝ (Fin N) → ℝ},
      MemGrowthSpace s v → LowerSemicontinuousOn v (halfSpacePos N) →
      ∀ {C : ℝ}, 0 < C → (∀ x, -C ≤ v x) →
      ∀ (vSeq gSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ n, IsViscositySupersol op s (halfSpacePos N)
        (fun x y ↦ y ^ q - gSeq n x) (vSeq n)) →
      (∀ n, LowerSemicontinuous (vSeq n)) →
      (∀ n x, v x ≤ vSeq n x) →
      (∀ x, Tendsto (fun n ↦ vSeq n x) atTop (𝓝 (v x))) →
      (∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K → K ⊆ halfSpacePos N →
        ∀ η > 0, ∃ N₀, ∀ n ≥ N₀, ∀ x ∈ K, |gSeq n x| < η) →
      IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ q) v)) :=
  ⟨⟨erratum_stability_witness.1, erratum_stability_witness.2.1,
      erratum_stability_witness.2.2.2.2.2.2.2.2.2⟩,
    erratum_stability_eps_disproof,
    erratum_stability_disproof,
    erratum_stability_le_disproof⟩

end Papers.arxiv_2501_08657

end
