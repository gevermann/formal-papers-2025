module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On bow-up
   conditions for systems of higher order differential inequalities", arXiv:2507.10495,
   https://arxiv.org/abs/2507.10495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2507_10495.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Smooth Radial Cutoffs and Fundamental A Priori Integral Inequalities

This module constructs the smooth radial annulus cutoff `φ(x) = φ₀((r₂ - |x|) / (r₂ - r₁))`,
proves its uniform derivative estimates on annuli `B_{r₂} \ \overline{B}_{r₁}`, and establishes
the foundational a priori integral inequalities from A. A. Kon'kov and A. E. Shishkov
(`arXiv:2507.10495`, Section 3):

- **Smooth cutoff and derivative bounds**: `Papers.arxiv_2507_10495.unitCutoff`,
  `Papers.arxiv_2507_10495.annulusCutoff`,
  `Papers.arxiv_2507_10495.exists_norm_iteratedFDeriv_annulusCutoff_le`.
- **Lemma 3.1 (`(3.1)`–`(3.2)`)**: `Papers.arxiv_2507_10495.lemma_3_1_left`,
  `Papers.arxiv_2507_10495.lemma_3_1_right`.
- **Lemma 3.2 (`(3.3)`–`(3.4)`)**: `Papers.arxiv_2507_10495.lemma_3_2_left`,
  `Papers.arxiv_2507_10495.lemma_3_2_right`.
- **Lemma 3.6 (`(3.14)`–`(3.15)`)**: `Papers.arxiv_2507_10495.lemma_3_6_left`,
  `Papers.arxiv_2507_10495.lemma_3_6_right`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_10495

open MeasureTheory Metric Set Filter
open scoped Topology

/-! ### 1. Smooth One-Dimensional and Radial Annulus Cutoffs -/

/-- Auxiliary smooth bump function on `ℝ` centered at `2` with inner radius `1` and outer radius
`2`, used to build the monotone step cutoff `unitCutoff`. -/
def unitBump : ContDiffBump (2 : ℝ) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Smooth one-dimensional transition function `φ₀ ∈ C^∞(ℝ)` satisfying `φ₀(t) = 0` for `t ≤ 0`,
`φ₀(t) = 1` for `t ≥ 1`, and `0 ≤ φ₀(t) ≤ 1` for all `t ∈ ℝ`. -/
noncomputable def unitCutoff (t : ℝ) : ℝ :=
  if t ≤ 1 then unitBump t else 1

lemma unitCutoff_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : unitCutoff t = 0 := by
  have ht1 : t ≤ 1 := ht.trans zero_le_one
  rw [unitCutoff, ite_eq_left_iff.mpr fun hnot ↦ absurd ht1 hnot]
  refine unitBump.zero_of_le_dist ?_
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  change (2 : ℝ) ≤ -(t - 2)
  linarith

lemma unitCutoff_eq_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : unitCutoff t = 1 := by
  rw [unitCutoff]
  split_ifs with ht1
  · have hteq : t = 1 := le_antisymm ht1 ht
    subst hteq
    refine unitBump.one_of_mem_closedBall ?_
    rw [mem_closedBall, Real.dist_eq]
    change |1 - (2 : ℝ)| ≤ 1
    norm_num
  · rfl

lemma unitCutoff_nonneg (t : ℝ) : 0 ≤ unitCutoff t := by
  rw [unitCutoff]
  split_ifs
  · exact unitBump.nonneg
  · exact zero_le_one

lemma unitCutoff_le_one (t : ℝ) : unitCutoff t ≤ 1 := by
  rw [unitCutoff]
  split_ifs
  · exact unitBump.le_one
  · exact le_rfl

lemma contDiff_unitCutoff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) unitCutoff := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t (3 / 2 : ℝ) with ht | ht
  · have heq : unitCutoff =ᶠ[𝓝 t] unitBump := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      rw [unitCutoff]
      split_ifs with hs1
      · rfl
      · symm
        refine unitBump.one_of_mem_closedBall ?_
        rw [mem_closedBall, Real.dist_eq]
        change |s - (2 : ℝ)| ≤ 1
        rw [abs_le]
        constructor <;> linarith [mem_Iio.mp hs]
    exact unitBump.contDiffAt.congr_of_eventuallyEq heq
  · have heq : unitCutoff =ᶠ[𝓝 t] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (by linarith : (1 : ℝ) < t)] with s hs
      exact unitCutoff_eq_one_of_one_le (le_of_lt (mem_Ioi.mp hs))
    exact contDiffAt_const.congr_of_eventuallyEq heq

private lemma iteratedFDeriv_congr_nhds {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E} (m : ℕ) (h : f =ᶠ[𝓝 x] g) :
    iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x := by
  obtain ⟨U, hU_eq, hU_open, hxU⟩ := _root_.eventually_nhds_iff.mp h
  rw [← iteratedFDerivWithin_of_isOpen (n := m) hU_open hxU,
    iteratedFDerivWithin_congr hU_eq hxU m,
    iteratedFDerivWithin_of_isOpen (n := m) hU_open hxU]

/-- Smooth radial annulus cutoff `φ(x) = φ₀((r₂ - ‖x‖) / (r₂ - r₁))` on `ℝⁿ`. -/
noncomputable def annulusCutoff (n : ℕ) (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  unitCutoff ((r₂ - ‖x‖) / (r₂ - r₁))

lemma annulusCutoff_nonneg (n : ℕ) (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ annulusCutoff n r₁ r₂ x :=
  unitCutoff_nonneg _

lemma annulusCutoff_le_one (n : ℕ) (r₁ r₂ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    annulusCutoff n r₁ r₂ x ≤ 1 :=
  unitCutoff_le_one _

lemma annulusCutoff_eq_one_of_mem_closedBall {n : ℕ} {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁) :
    annulusCutoff n r₁ r₂ x = 1 := by
  rw [annulusCutoff]
  refine unitCutoff_eq_one_of_one_le ?_
  rw [mem_closedBall, dist_zero_right] at hx
  rw [one_le_div (sub_pos.mpr hr₁₂)]
  linarith

lemma annulusCutoff_eq_zero_of_notMem_ball {n : ℕ} {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) r₂) :
    annulusCutoff n r₁ r₂ x = 0 := by
  rw [annulusCutoff]
  refine unitCutoff_eq_zero_of_nonpos ?_
  rw [mem_ball, dist_zero_right, not_lt] at hx
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (sub_nonneg.mpr hr₁₂.le)

lemma contDiff_annulusCutoff {n : ℕ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (annulusCutoff n r₁ r₂) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have heq : annulusCutoff n r₁ r₂ =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin n))] fun _ ↦ (1 : ℝ) := by
      filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hr₁] with y hy
      exact annulusCutoff_eq_one_of_mem_closedBall hr₁₂ hy
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · have hnorm : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) x :=
      (contDiffAt_id.norm ℝ hx).of_le le_top
    have haff : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun y : EuclideanSpace ℝ (Fin n) ↦ (r₂ - ‖y‖) / (r₂ - r₁)) x :=
      (contDiffAt_const.sub hnorm).div_const (r₂ - r₁)
    exact contDiff_unitCutoff.contDiffAt.comp x haff

lemma hasCompactSupport_annulusCutoff {n : ℕ} {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂) :
    HasCompactSupport (annulusCutoff n r₁ r₂) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r₂) fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  by_contra hnot
  have hnotball : x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ :=
    fun hb ↦ hnot (ball_subset_closedBall hb)
  exact hx (annulusCutoff_eq_zero_of_notMem_ball hr₁₂ hnotball)

lemma partialMultiIndex_annulusCutoff_eq_zero_of_mem_ball {n : ℕ} {r₁ r₂ : ℝ} (hr₁₂ : r₁ < r₂)
    {α : MultiIndex n} (hα : 1 ≤ multiIndexOrder α) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁) :
    partialMultiIndex α (annulusCutoff n r₁ r₂) x = 0 := by
  have heq : annulusCutoff n r₁ r₂ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    filter_upwards [closedBall_mem_nhds_of_mem hx] with y hy
    exact annulusCutoff_eq_one_of_mem_closedBall hr₁₂ hy
  rw [partialMultiIndex_def, iteratedFDeriv_congr_nhds (multiIndexOrder α) heq]
  have hne : multiIndexOrder α ≠ 0 := by omega
  rw [iteratedFDeriv_const_of_ne hne]
  simp only [Pi.zero_apply, zero_apply]

lemma partialMultiIndex_annulusCutoff_eq_zero_of_notMem_closedBall {n : ℕ} {r₁ r₂ : ℝ}
    (hr₁₂ : r₁ < r₂) {α : MultiIndex n} (hα : 1 ≤ multiIndexOrder α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂)ᶜ) :
    partialMultiIndex α (annulusCutoff n r₁ r₂) x = 0 := by
  have heq : annulusCutoff n r₁ r₂ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(isOpen_compl_iff.mpr isClosed_closedBall).mem_nhds hx] with y hy
    refine annulusCutoff_eq_zero_of_notMem_ball hr₁₂ fun hb ↦ hy (ball_subset_closedBall hb)
  rw [partialMultiIndex_def, iteratedFDeriv_congr_nhds (multiIndexOrder α) heq]
  have hne : multiIndexOrder α ≠ 0 := by omega
  rw [iteratedFDeriv_const_of_ne hne]
  simp only [Pi.zero_apply, zero_apply]

/-! ### 2. Uniform Derivative Bounds for the Annulus Cutoff -/

/-- Scaling by a nonzero real scalar `c ≠ 0` as a continuous linear equivalence on `ℝⁿ`. -/
private noncomputable def smulEquiv {n : ℕ} (c : ℝ) (hc : c ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := c • x
  map_add' x y := smul_add c x y
  map_smul' r x := smul_comm c r x
  invFun x := c⁻¹ • x
  left_inv x := inv_smul_smul₀ hc x
  right_inv x := smul_inv_smul₀ hc x
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

private lemma smulEquiv_apply {n : ℕ} (c : ℝ) (hc : c ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    smulEquiv c hc x = c • x := rfl

/-- Positive homogeneity of the iterated Fréchet derivative of the Euclidean norm away from `0`:
for `t > 0` and `y ≠ 0`, `‖D^i(‖·‖)(t • y)‖ = t ^ (1 - i) * ‖D^i(‖·‖)(y)‖`. -/
private lemma norm_iteratedFDerivWithin_norm_smul {n : ℕ} (i : ℕ) {t : ℝ} (ht : 0 < t)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    ‖iteratedFDerivWithin ℝ i (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) {z | z ≠ 0} (t • y)‖ =
      t ^ (1 - (i : ℤ)) *
        ‖iteratedFDerivWithin ℝ i (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖) {z | z ≠ 0} y‖ := by
  let E := EuclideanSpace ℝ (Fin n)
  let s : Set E := {z | z ≠ 0}
  let e : E ≃L[ℝ] E := smulEquiv t ht.ne'
  have he_pre : e ⁻¹' s = s := by
    ext z
    change smulEquiv t ht.ne' z ≠ 0 ↔ z ≠ 0
    rw [smulEquiv_apply]
    simp [ht.ne']
  have hcomp_fun : ((fun z : E ↦ ‖z‖) ∘ e) = (t • fun z : E ↦ ‖z‖) := by
    ext z
    change ‖smulEquiv t ht.ne' z‖ = t * ‖z‖
    rw [smulEquiv_apply, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hlhs : iteratedFDerivWithin ℝ i ((fun z : E ↦ ‖z‖) ∘ e) s y =
      t • iteratedFDerivWithin ℝ i (fun z : E ↦ ‖z‖) s y := by
    rw [hcomp_fun]
    exact iteratedFDerivWithin_const_smul_apply
      ((contDiffAt_id.norm ℝ hy).contDiffWithinAt.of_le le_top)
      isOpen_ne.uniqueDiffOn hy
  have hrhs : iteratedFDerivWithin ℝ i ((fun z : E ↦ ‖z‖) ∘ e) s y =
      (iteratedFDerivWithin ℝ i (fun z : E ↦ ‖z‖) s (e y)).compContinuousLinearMap
        (fun _ ↦ (e : E →L[ℝ] E)) := by
    have hey_mem : e y ∈ s := by
      change smulEquiv t ht.ne' y ≠ 0
      rw [smulEquiv_apply]
      simp [ht.ne', hy]
    have h := e.iteratedFDerivWithin_comp_right (fun z : E ↦ ‖z‖) isOpen_ne.uniqueDiffOn
      hey_mem i
    rwa [he_pre] at h
  have hmult :
      ((iteratedFDerivWithin ℝ i (fun z : E ↦ ‖z‖) s (e y)).compContinuousLinearMap
        (fun _ ↦ (e : E →L[ℝ] E))) =
      t ^ i • iteratedFDerivWithin ℝ i (fun z : E ↦ ‖z‖) s (e y) := by
    ext v
    change (iteratedFDerivWithin ℝ i (fun z : E ↦ ‖z‖) s (smulEquiv t ht.ne' y))
      (fun k ↦ smulEquiv t ht.ne' (v k)) =
      t ^ i * (iteratedFDerivWithin ℝ i (fun z : E ↦ ‖z‖) s (smulEquiv t ht.ne' y)) v
    rw [smulEquiv_apply]
    simp only [smulEquiv_apply]
    have hsmul := ContinuousMultilinearMap.map_smul_univ
      (iteratedFDerivWithin ℝ i (fun z : E ↦ ‖z‖) s (t • y)) (fun _ : Fin i ↦ t) v
    simpa [Finset.prod_const, Finset.card_fin] using hsmul
  have heq : t • iteratedFDerivWithin ℝ i (fun z : E ↦ ‖z‖) s y =
      t ^ i • iteratedFDerivWithin ℝ i (fun z : E ↦ ‖z‖) s (t • y) := by
    have hey : e y = t • y := smulEquiv_apply t ht.ne' y
    rw [← hlhs, hrhs, hmult, hey]
  have hnorm_eq := congr_arg norm heq
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht, abs_pow] at hnorm_eq
  have hti : 0 < t ^ i := pow_pos ht i
  rw [zpow_sub₀ ht.ne', zpow_one, zpow_natCast, div_mul_eq_mul_div]
  rw [eq_div_iff hti.ne', mul_comm]
  exact hnorm_eq.symm

/-- Uniform derivative bound on `B_{r₂} \ \overline{B}_{r₁}` for `0 < r₁ < r₂ ≤ 2 r₁`:
there exists `C > 0` depending only on `n` and `m` such that
`‖D^m φ(x)‖ ≤ C (r₂ - r₁)^{-m}` on `B_{r₂} \ \overline{B}_{r₁}`. -/
theorem exists_norm_iteratedFDeriv_annulusCutoff_le (n m : ℕ) :
    ∃ C > 0, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ 2 * r₁ →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ closedBall 0 r₁,
        ‖iteratedFDeriv ℝ m (annulusCutoff n r₁ r₂) x‖ ≤ C * (r₂ - r₁) ^ (-(m : ℤ)) := by
  let E := EuclideanSpace ℝ (Fin n)
  let s : Set E := {z | z ≠ 0}
  have hs_open : IsOpen s := isOpen_ne
  have hs_ud : UniqueDiffOn ℝ s := hs_open.uniqueDiffOn
  have hnorm_cd : ContDiffOn ℝ ⊤ (fun z : E ↦ ‖z‖) s := fun z hz ↦
    (contDiffAt_id.norm ℝ hz).contDiffWithinAt
  have h_unit_bdd : ∀ i : ℕ, ∃ M ≥ 1, ∀ u ∈ sphere (0 : E) 1,
      ‖iteratedFDerivWithin ℝ i (fun z : E ↦ ‖z‖) s u‖ ≤ M := by
    intro i
    have hcont : ContinuousOn
        (fun u : E ↦ ‖iteratedFDerivWithin ℝ i (fun z : E ↦ ‖z‖) s u‖) (sphere 0 1) := by
      refine ContinuousOn.norm ?_
      exact (hnorm_cd.continuousOn_iteratedFDerivWithin (mod_cast le_top) hs_ud).mono
        fun u hu ↦ by
          rw [mem_sphere_zero_iff_norm] at hu
          change u ≠ 0
          intro h0
          rw [h0, norm_zero] at hu
          norm_num at hu
    obtain ⟨B, hB⟩ := (isCompact_sphere (0 : E) 1).bddAbove_image hcont
    refine ⟨max 1 B, le_max_left 1 B, fun u hu ↦ ?_⟩
    exact (hB (mem_image_of_mem _ hu)).trans (le_max_right 1 B)
  choose M hM1 hM using h_unit_bdd
  let D : ℝ := (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩ M
  have hD1 : 1 ≤ D := (hM1 0).trans
    (Finset.le_sup' M (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
  have hM_le_D : ∀ i ≤ m, M i ≤ D := fun i hi ↦
    Finset.le_sup' M (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have h_cut_bdd : ∀ i : ℕ, ∃ K ≥ 1, ∀ t : ℝ, ‖iteratedFDeriv ℝ i unitCutoff t‖ ≤ K := by
    intro i
    have hcont : ContinuousOn (fun t : ℝ ↦ ‖iteratedFDeriv ℝ i unitCutoff t‖) (Icc 0 1) :=
      (contDiff_unitCutoff.continuous_iteratedFDeriv (mod_cast le_top)).norm.continuousOn
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hcont
    refine ⟨max 1 B, le_max_left 1 B, fun t ↦ ?_⟩
    by_cases ht0 : t ≤ 0
    · rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · exact (hB (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one))).trans (le_max_right 1 B)
      · have heq : unitCutoff =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds ht0'] with w hw
          exact unitCutoff_eq_zero_of_nonpos (le_of_lt (mem_Iio.mp hw))
        rw [iteratedFDeriv_congr_nhds i heq]
        by_cases hi0 : i = 0
        · subst hi0
          simp
        · simp [iteratedFDeriv_const_of_ne hi0]
    · by_cases ht1 : 1 ≤ t
      · rcases eq_or_lt_of_le ht1 with rfl | ht1'
        · exact (hB (mem_image_of_mem _ (right_mem_Icc.mpr zero_le_one))).trans (le_max_right 1 B)
        · have heq : unitCutoff =ᶠ[𝓝 t] fun _ : ℝ ↦ (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds ht1'] with w hw
            exact unitCutoff_eq_one_of_one_le (le_of_lt (mem_Ioi.mp hw))
          rw [iteratedFDeriv_congr_nhds i heq]
          by_cases hi0 : i = 0
          · subst hi0
            simp
          · simp [iteratedFDeriv_const_of_ne hi0]
      · have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        exact (hB (mem_image_of_mem _ hmem)).trans (le_max_right 1 B)
  choose K hK1 hK using h_cut_bdd
  let Kmax : ℝ := (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩ K
  have hKmax1 : 1 ≤ Kmax := (hK1 0).trans
    (Finset.le_sup' K (Finset.mem_range.mpr (Nat.zero_lt_succ m)))
  have hK_le_Kmax : ∀ i ≤ m, K i ≤ Kmax := fun i hi ↦
    Finset.le_sup' K (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  refine ⟨(m.factorial : ℝ) * Kmax * D ^ m, by positivity, ?_⟩
  intro r₁ r₂ _ hr₁₂ hr₂ x hx
  obtain ⟨hx_lt, hx_not_le⟩ := hx
  rw [mem_ball, dist_zero_right] at hx_lt
  rw [mem_closedBall, dist_zero_right, not_le] at hx_not_le
  set δ : ℝ := r₂ - r₁
  have hδ_pos : 0 < δ := sub_pos.mpr hr₁₂
  have hδ_le_r₁ : δ ≤ r₁ := by linarith
  let y : E := δ⁻¹ • x
  have hy_norm : 1 < ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ_pos), inv_mul_eq_div,
      one_lt_div hδ_pos]
    exact lt_of_le_of_lt hδ_le_r₁ hx_not_le
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hy_norm
    linarith
  let ψ : E → ℝ := fun z ↦ unitCutoff (r₂ / δ - ‖z‖)
  let e : E ≃L[ℝ] E := smulEquiv δ⁻¹ (inv_ne_zero hδ_pos.ne')
  have hcut_eq : annulusCutoff n r₁ r₂ = ψ ∘ e := by
    ext z
    change unitCutoff ((r₂ - ‖z‖) / (r₂ - r₁)) = unitCutoff (r₂ / δ - ‖smulEquiv δ⁻¹ _ z‖)
    rw [smulEquiv_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ_pos)]
    congr 1
    field_simp [hδ_pos.ne']
    ring
  have hstep1 : ‖iteratedFDeriv ℝ m (annulusCutoff n r₁ r₂) x‖ ≤
      ‖iteratedFDeriv ℝ m ψ y‖ * δ ^ (-(m : ℤ)) := by
    rw [hcut_eq, ← iteratedFDerivWithin_univ]
    have hcomp := e.iteratedFDerivWithin_comp_right ψ uniqueDiffOn_univ (mem_univ (e x)) m
    rw [preimage_univ] at hcomp
    rw [hcomp]
    have hmult :
        ((iteratedFDerivWithin ℝ m ψ univ (e x)).compContinuousLinearMap
          (fun _ ↦ (e : E →L[ℝ] E))) =
        (δ⁻¹) ^ m • iteratedFDeriv ℝ m ψ y := by
      ext v
      change (iteratedFDerivWithin ℝ m ψ univ (smulEquiv δ⁻¹ (inv_ne_zero hδ_pos.ne') x))
        (fun k ↦ smulEquiv δ⁻¹ (inv_ne_zero hδ_pos.ne') (v k)) =
        (δ⁻¹) ^ m * (iteratedFDeriv ℝ m ψ y) v
      rw [iteratedFDerivWithin_univ, smulEquiv_apply]
      simp only [smulEquiv_apply]
      have hsmul := ContinuousMultilinearMap.map_smul_univ
        (iteratedFDeriv ℝ m ψ (δ⁻¹ • x)) (fun _ : Fin m ↦ δ⁻¹) v
      simpa [y, Finset.prod_const, Finset.card_fin] using hsmul
    rw [hmult, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos (inv_pos.mpr hδ_pos),
      mul_comm, zpow_neg, zpow_natCast, inv_pow]
  have hstep2 : ‖iteratedFDeriv ℝ m ψ y‖ ≤ (m.factorial : ℝ) * Kmax * D ^ m := by
    let g : ℝ → ℝ := fun t ↦ unitCutoff (r₂ / δ - t)
    have hψ_eq : ψ = g ∘ fun z : E ↦ ‖z‖ := rfl
    have hg_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
      contDiff_unitCutoff.comp (contDiff_const.sub contDiff_id)
    rw [hψ_eq, ← iteratedFDerivWithin_of_isOpen (n := m) hs_open (show y ∈ s from hy_ne)]
    refine norm_iteratedFDerivWithin_comp_le (C := Kmax) (D := D) hg_cd.contDiffOn
      (hnorm_cd.of_le le_top) (mod_cast le_top) uniqueDiffOn_univ hs_ud
      (mapsTo_univ _ _) (show y ∈ s from hy_ne) ?_ ?_
    · intro i hi
      rw [iteratedFDerivWithin_univ]
      have hg_shift : g = (fun w ↦ unitCutoff (r₂ / δ + w)) ∘ (fun t : ℝ ↦ -t) := by
        ext t
        simp [g, sub_eq_add_neg]
      let negE : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.neg ℝ
      have hneg_equiv : (fun t : ℝ ↦ -t) = (negE : ℝ → ℝ) := rfl
      rw [hg_shift, hneg_equiv, ← iteratedFDerivWithin_univ]
      have hcomp_neg_eq := negE.iteratedFDerivWithin_comp_right
        (fun w ↦ unitCutoff (r₂ / δ + w)) uniqueDiffOn_univ (mem_univ (negE ‖y‖)) i
      rw [preimage_univ] at hcomp_neg_eq
      rw [hcomp_neg_eq]
      have hneg_val : negE ‖y‖ = -‖y‖ := rfl
      rw [hneg_val]
      have hnorm_neg :
          ‖((iteratedFDerivWithin ℝ i (fun w ↦ unitCutoff (r₂ / δ + w))
              univ (-‖y‖)).compContinuousLinearMap
            (fun _ ↦ (negE : ℝ →L[ℝ] ℝ)))‖ =
          ‖iteratedFDeriv ℝ i (fun w ↦ unitCutoff (r₂ / δ + w)) (-‖y‖)‖ := by
        have hcomp_neg :
            ((iteratedFDerivWithin ℝ i (fun w ↦ unitCutoff (r₂ / δ + w))
                univ (-‖y‖)).compContinuousLinearMap
              (fun _ ↦ (negE : ℝ →L[ℝ] ℝ))) =
            (-1 : ℝ) ^ i • iteratedFDeriv ℝ i (fun w ↦ unitCutoff (r₂ / δ + w)) (-‖y‖) := by
          refine ContinuousMultilinearMap.ext fun v ↦ ?_
          rw [iteratedFDerivWithin_univ, smul_apply]
          have hsmul := ContinuousMultilinearMap.map_smul_univ
            (iteratedFDeriv ℝ i (fun w ↦ unitCutoff (r₂ / δ + w)) (-‖y‖))
            (fun _ : Fin i ↦ (-1 : ℝ)) v
          simpa [negE, Finset.prod_const, Finset.card_fin] using hsmul
        rw [hcomp_neg, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [hnorm_neg, iteratedFDeriv_comp_add_left]
      exact (hK i _).trans (hK_le_Kmax i hi)
    · intro i hi1 him
      let u : E := ‖y‖⁻¹ • y
      have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy_norm
      have hu_mem : u ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm]
        simp [u, norm_smul, inv_mul_cancel₀ hy_pos.ne']
      have hu_ne : u ≠ 0 := by
        intro h0
        rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu_mem
        norm_num at hu_mem
      have hy_decomp : y = ‖y‖ • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hy_pos.ne']
      rw [hy_decomp, norm_iteratedFDerivWithin_norm_smul i hy_pos hu_ne]
      have hpow_le : ‖y‖ ^ (1 - (i : ℤ)) ≤ 1 := by
        have hexp : 1 - (i : ℤ) ≤ 0 := by omega
        exact zpow_le_one_of_nonpos₀ hy_norm.le hexp
      calc
        ‖y‖ ^ (1 - (i : ℤ)) *
            ‖iteratedFDerivWithin ℝ i (fun z : E ↦ ‖z‖) s u‖
          ≤ 1 * M i := mul_le_mul hpow_le (hM i u hu_mem) (norm_nonneg _) zero_le_one
        _ = M i := one_mul _
        _ ≤ D := hM_le_D i him
        _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
  calc
    ‖iteratedFDeriv ℝ m (annulusCutoff n r₁ r₂) x‖
      ≤ ‖iteratedFDeriv ℝ m ψ y‖ * δ ^ (-(m : ℤ)) := hstep1
    _ ≤ ((m.factorial : ℝ) * Kmax * D ^ m) * δ ^ (-(m : ℤ)) :=
      mul_le_mul_of_nonneg_right hstep2 (zpow_nonneg hδ_pos.le _)

/-! ### 3. Lemma 3.1: Basic A Priori Annulus-to-Ball Estimate -/

private lemma integrableOn_ball_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : LocallyIntegrable f volume) (r : ℝ) :
    IntegrableOn f (ball (0 : EuclideanSpace ℝ (Fin n)) r) volume :=
  (hf.integrableOn_isCompact (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall

private lemma hasLinearCaratheodoryBound_swap {n m₁ m₂ : ℕ}
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A) :
    HasLinearCaratheodoryBound n m₂ m₁ b a A :=
  ⟨hab.1, hab.2.2.1, hab.2.1, by
    filter_upwards [hab.2.2.2] with x hx ζ
    exact ⟨(hx ζ).2, (hx ζ).1⟩⟩

private lemma isWeakSolution_swap {n m₁ m₂ : ℕ}
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {f₁ f₂ : ℝ → ℝ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂) :
    IsWeakSolution n m₂ m₁ b a f₂ f₁ u₂ u₁ :=
  ⟨hsol.2.1, hsol.1, hsol.2.2.2.1, hsol.2.2.1, hsol.2.2.2.2.2, hsol.2.2.2.2.1⟩

/-- Lemma 3.1 (`(3.1)`): for any weak solution `(u₁, u₂)` and `0 < r₁ < r₂ ≤ 2 r₁`,
`C (r₂ - r₁)^{m₁} ∫_{B_{r₁}} f₁(|u₂|) dx ≤ ∫_{B_{r₂} \ B_{r₁}} |u₁| dx`. -/
theorem lemma_3_1_left {n m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂) :
    ∃ C > 0, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ 2 * r₁ →
      C * (r₂ - r₁) ^ m₁ * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₁ |u₂ x| ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |u₁ x| := by
  obtain ⟨hA_pos, ha_cara, _, hab_bound⟩ := hab
  obtain ⟨hu₁_loc, _, hf₁u₂_loc, _, hweak₁, _⟩ := hsol
  obtain ⟨C₀, hC₀_pos, hderiv_bound⟩ := exists_norm_iteratedFDeriv_annulusCutoff_le n m₁
  let N : ℝ := ((multiIndices n m₁).card : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  let σ : ℝ := A * N * C₀
  have hσ_pos : 0 < σ := mul_pos (mul_pos hA_pos hN_pos) hC₀_pos
  refine ⟨σ⁻¹, inv_pos.mpr hσ_pos, ?_⟩
  intro r₁ r₂ hr₁ hr₁₂ hr₂
  have hr₂_pos : 0 < r₂ := hr₁.trans hr₁₂
  set δ : ℝ := r₂ - r₁
  have hδ_pos : 0 < δ := sub_pos.mpr hr₁₂
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := annulusCutoff n r₁ r₂
  have hφ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := contDiff_annulusCutoff hr₁ hr₁₂
  have hφ_cs : HasCompactSupport φ := hasCompactSupport_annulusCutoff hr₁₂
  have hφ_nonneg : ∀ x, 0 ≤ φ x := annulusCutoff_nonneg n r₁ r₂
  have hineq := hweak₁ φ hφ_cd hφ_cs hφ_nonneg
  have h_integrable_lhs : Integrable (fun x ↦ f₁ |u₂ x| * φ x) volume := by
    have h_on : IntegrableOn (fun x ↦ f₁ |u₂ x| * φ x) (closedBall 0 r₂) volume := by
      refine (hf₁u₂_loc.integrableOn_isCompact (isCompact_closedBall 0 r₂)).mul_continuousOn
        hφ_cd.continuous.continuousOn (isCompact_closedBall 0 r₂)
    rw [← integrableOn_univ, ← union_compl_self (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂)]
    refine integrableOn_union.mpr ⟨h_on, ?_⟩
    refine (integrableOn_zero (μ := volume) (s := (closedBall 0 r₂)ᶜ)).congr_fun
      (fun x hx ↦ ?_) isClosed_closedBall.measurableSet.compl
    have hnot : x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ :=
      fun hb ↦ hx (ball_subset_closedBall hb)
    simp [φ, annulusCutoff_eq_zero_of_notMem_ball hr₁₂ hnot]
  have hlhs_ge : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₁ |u₂ x| ≤
      ∫ x, f₁ |u₂ x| * φ x := by
    calc
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₁ |u₂ x|
        = ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₁ |u₂ x| * φ x := by
          refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
          have h1 : φ x = 1 :=
            annulusCutoff_eq_one_of_mem_closedBall hr₁₂ (ball_subset_closedBall hx)
          rw [h1, mul_one]
      _ ≤ ∫ x, f₁ |u₂ x| * φ x := by
          refine setIntegral_le_integral h_integrable_lhs (Eventually.of_forall fun x ↦ ?_)
          exact mul_nonneg (hf₁.nonneg (abs_nonneg _)) (hφ_nonneg x)
  let g : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ ∑ α ∈ multiIndices n m₁, a α x (u₁ x) * partialMultiIndex α φ x
  have h_ae_zero_outside : ∀ᵐ x ∂volume, x ∉ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁ →
      g x = 0 := by
    have hs1 : volume (sphere (0 : EuclideanSpace ℝ (Fin n)) r₁) = 0 :=
      volume.addHaar_sphere_of_ne_zero 0 hr₁.ne'
    have hs2 : volume (sphere (0 : EuclideanSpace ℝ (Fin n)) r₂) = 0 :=
      volume.addHaar_sphere_of_ne_zero 0 hr₂_pos.ne'
    have hns1 : ∀ᵐ x ∂volume, x ∉ sphere (0 : EuclideanSpace ℝ (Fin n)) r₁ :=
      compl_mem_ae_iff.mpr (by simpa using hs1)
    have hns2 : ∀ᵐ x ∂volume, x ∉ sphere (0 : EuclideanSpace ℝ (Fin n)) r₂ :=
      compl_mem_ae_iff.mpr (by simpa using hs2)
    filter_upwards [hns1, hns2] with x h1 h2 hx_out
    simp only [g]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hmα : 1 ≤ multiIndexOrder α := by
      rw [mem_multiIndices.mp hα]
      exact hm₁
    have hzero_deriv : partialMultiIndex α φ x = 0 := by
      by_cases hx_r₂ : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₂
      · have hx_r₁ : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ := by
          by_contra hnot_r₁
          exact hx_out ⟨hx_r₂, hnot_r₁⟩
        exact partialMultiIndex_annulusCutoff_eq_zero_of_mem_ball hr₁₂ hmα hx_r₁
      · have hx_not_cb : x ∈ (closedBall (0 : EuclideanSpace ℝ (Fin n)) r₂)ᶜ := by
          rw [mem_compl_iff, ← ball_union_sphere]
          rintro (hb | hs)
          · exact hx_r₂ hb
          · exact h2 hs
        exact partialMultiIndex_annulusCutoff_eq_zero_of_notMem_closedBall hr₁₂ hmα hx_not_cb
    rw [hzero_deriv, mul_zero]
  have h_ae_bound_ann : ∀ᵐ x ∂volume, x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁ →
      |g x| ≤ σ * δ ^ (-(m₁ : ℤ)) * |u₁ x| := by
    have hs1 : volume (sphere (0 : EuclideanSpace ℝ (Fin n)) r₁) = 0 :=
      volume.addHaar_sphere_of_ne_zero 0 hr₁.ne'
    have hns1 : ∀ᵐ x ∂volume, x ∉ sphere (0 : EuclideanSpace ℝ (Fin n)) r₁ :=
      compl_mem_ae_iff.mpr (by simpa using hs1)
    filter_upwards [hab_bound, hns1] with x hx_ab h1 hx_ann
    obtain ⟨hx_b2, hx_nb1⟩ := hx_ann
    have hx_ncb1 : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) r₁ := by
      rw [← ball_union_sphere]
      rintro (hb | hs)
      · exact hx_nb1 hb
      · exact h1 hs
    have hx_diff : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ closedBall 0 r₁ :=
      ⟨hx_b2, hx_ncb1⟩
    calc
      |g x| ≤ ∑ α ∈ multiIndices n m₁, |a α x (u₁ x) * partialMultiIndex α φ x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ α ∈ multiIndices n m₁, |a α x (u₁ x)| * |partialMultiIndex α φ x| := by
          refine Finset.sum_congr rfl fun α _ ↦ abs_mul _ _
      _ ≤ ∑ α ∈ multiIndices n m₁, (A * |u₁ x|) * (C₀ * δ ^ (-(m₁ : ℤ))) := by
          refine Finset.sum_le_sum fun α hα ↦ ?_
          have hord : multiIndexOrder α = m₁ := mem_multiIndices.mp hα
          refine mul_le_mul ((hx_ab (u₁ x)).1 α hord) ?_ (abs_nonneg _)
            (mul_nonneg hA_pos.le (abs_nonneg _))
          calc
            |partialMultiIndex α φ x|
              ≤ ‖iteratedFDeriv ℝ (multiIndexOrder α) φ x‖ :=
                abs_partialMultiIndex_le_norm_iteratedFDeriv α φ x
            _ = ‖iteratedFDeriv ℝ m₁ φ x‖ := by rw [hord]
            _ ≤ C₀ * δ ^ (-(m₁ : ℤ)) := hderiv_bound r₁ r₂ hr₁ hr₁₂ hr₂ x hx_diff
      _ = ((multiIndices n m₁).card : ℝ) * (A * |u₁ x| * (C₀ * δ ^ (-(m₁ : ℤ)))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (A * |u₁ x| * (C₀ * δ ^ (-(m₁ : ℤ)))) := by
          refine mul_le_mul_of_nonneg_right (by simp [N]) ?_
          exact mul_nonneg (mul_nonneg hA_pos.le (abs_nonneg _))
            (mul_nonneg hC₀_pos.le (zpow_nonneg hδ_pos.le _))
      _ = σ * δ ^ (-(m₁ : ℤ)) * |u₁ x| := by
          simp only [σ]
          ring
  have hg_int : Integrable g volume := by
    have hg_meas : AEStronglyMeasurable g volume := by
      refine Finset.aestronglyMeasurable_fun_sum _ fun α hα ↦ ?_
      have hcara := ha_cara α (mem_multiIndices.mp hα)
      refine (hcara.aestronglyMeasurable_comp hu₁_loc.aestronglyMeasurable).mul ?_
      have hcont_p : Continuous (partialMultiIndex α φ) := by
        have h_eq : partialMultiIndex α φ =
            fun x ↦ iteratedFDeriv ℝ (multiIndexOrder α) φ x (multiIndexVec α) :=
          funext fun x ↦ partialMultiIndex_def α φ x
        rw [h_eq]
        exact (continuous_eval_const (multiIndexVec α)).comp
          (hφ_cd.continuous_iteratedFDeriv (mod_cast le_top))
      exact hcont_p.aestronglyMeasurable
    have hdom_int : Integrable
        ((ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁).indicator
          (fun x ↦ σ * δ ^ (-(m₁ : ℤ)) * |u₁ x|)) volume := by
      have hmeas_ann : MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁) :=
        measurableSet_ball.diff measurableSet_ball
      rw [integrable_indicator_iff hmeas_ann]
      exact (IntegrableOn.mono_set
        (integrableOn_ball_zero hu₁_loc r₂).norm sdiff_subset).const_mul _
    refine hdom_int.mono' hg_meas ?_
    filter_upwards [h_ae_zero_outside, h_ae_bound_ann] with x hz hb
    rw [Real.norm_eq_abs]
    by_cases hx_ann : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁
    · rw [indicator_of_mem hx_ann]
      exact hb hx_ann
    · rw [indicator_of_notMem hx_ann, hz hx_ann, abs_zero]
  have hmeas_ann : MeasurableSet (ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁) :=
    measurableSet_ball.diff measurableSet_ball
  have hrhs_le : (-1 : ℝ) ^ m₁ * ∫ x, g x ≤
      σ * δ ^ (-(m₁ : ℤ)) * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |u₁ x| := by
    have h_ind : g =ᵐ[volume]
        (ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁).indicator g := by
      filter_upwards [h_ae_zero_outside] with x hz
      by_cases hx_ann : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁
      · rw [indicator_of_mem hx_ann]
      · rw [indicator_of_notMem hx_ann, hz hx_ann]
    calc
      (-1 : ℝ) ^ m₁ * ∫ x, g x
        ≤ |(-1 : ℝ) ^ m₁ * ∫ x, g x| := le_abs_self _
      _ = |∫ x, g x| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      _ = |∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, g x| := by
          rw [integral_congr_ae h_ind, integral_indicator hmeas_ann]
      _ ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |g x| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁,
            σ * δ ^ (-(m₁ : ℤ)) * |u₁ x| := by
          refine integral_mono_ae hg_int.abs.integrableOn
            ((IntegrableOn.mono_set
              (integrableOn_ball_zero hu₁_loc r₂).norm sdiff_subset).const_mul _) ?_
          rw [Filter.EventuallyLE, ae_restrict_iff' hmeas_ann]
          exact h_ae_bound_ann
      _ = σ * δ ^ (-(m₁ : ℤ)) *
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |u₁ x| :=
          integral_const_mul _ _
  have hcomb : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₁ |u₂ x| ≤
      σ * δ ^ (-(m₁ : ℤ)) * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |u₁ x| :=
    hlhs_ge.trans (hineq.trans hrhs_le)
  calc
    σ⁻¹ * δ ^ m₁ * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₁ |u₂ x|
      ≤ σ⁻¹ * δ ^ m₁ *
          (σ * δ ^ (-(m₁ : ℤ)) *
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |u₁ x|) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (σ⁻¹ * σ) * ((δ : ℝ) ^ (m₁ : ℤ) * δ ^ (-(m₁ : ℤ))) *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |u₁ x| := by
        rw [zpow_natCast]
        ring
    _ = ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |u₁ x| := by
        rw [inv_mul_cancel₀ hσ_pos.ne', ← zpow_add₀ hδ_pos.ne', add_neg_cancel, zpow_zero,
          one_mul, one_mul]

/-- Lemma 3.1 (`(3.2)`): symmetric counterpart of `lemma_3_1_left` for `(m₂, f₂, u₂, u₁)`. -/
theorem lemma_3_1_right {n m₁ m₂ : ℕ} (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₂ : IsConvexNonlinearity f₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂) :
    ∃ C > 0, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ ≤ 2 * r₁ →
      C * (r₂ - r₁) ^ m₂ * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₂ |u₁ x| ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |u₂ x| :=
  lemma_3_1_left hm₂ (hasLinearCaratheodoryBound_swap hab) hf₂ (isWeakSolution_swap hsol)

/-! ### 4. Volume Helpers and Lemma 3.2 -/

/-- The `n`-dimensional Euclidean unit ball volume constant `ω_n = √π ^ n / Γ(n / 2 + 1) > 0`. -/
private noncomputable def unitBallVolumeConst (n : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)

private lemma unitBallVolumeConst_pos (n : ℕ) : 0 < unitBallVolumeConst n := by
  unfold unitBallVolumeConst
  have hden : 0 < (n : ℝ) / 2 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) n) (Real.Gamma_pos_of_pos hden)

private lemma volume_real_ball_eq {n : ℕ} [Nonempty (Fin n)] {r : ℝ} (hr : 0 ≤ r) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) = r ^ n * unitBallVolumeConst n := by
  rw [measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin]
  unfold unitBallVolumeConst
  have h1 : (0 : ℝ) ≤ r ^ n := pow_nonneg hr n
  have h2 : (0 : ℝ) ≤ Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) :=
    (unitBallVolumeConst_pos n).le
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul h1, ENNReal.toReal_ofReal (mul_nonneg h1 h2)]

private lemma volume_ball_ne_zero {n : ℕ} [Nonempty (Fin n)] {r : ℝ} (hr : 0 < r) :
    volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ 0 := by
  rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  have h1 : (0 : ℝ) < r ^ n := pow_pos hr n
  have h2 : (0 : ℝ) < Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) :=
    unitBallVolumeConst_pos n
  rw [← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul h1.le]
  exact (ENNReal.ofReal_pos.mpr (mul_pos h1 h2)).ne'

private lemma volume_ball_ne_top {n : ℕ} (r : ℝ) :
    volume (ball (0 : EuclideanSpace ℝ (Fin n)) r) ≠ ⊤ :=
  measure_ball_lt_top.ne

/-- Lemma 3.2 (`(3.3)`): differential-difference inequality on `[R, 2R]` for the normalized
`L¹` ball averages `I_1(r)` and `I_2(r)`. -/
theorem lemma_3_2_left {n m₁ m₂ : ℕ} (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂) :
    ∃ C > 0, ∀ R r₁ r₂ : ℝ, 0 < R → R ≤ r₁ → r₁ < r₂ → r₂ ≤ 2 * R →
      C * (r₂ - r₁) ^ m₁ * f₁ (ballMeanNorm n u₂ R r₁) ≤
        ballMeanNorm n u₁ R r₂ - ballMeanNorm n u₁ R r₁ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨C₀, hC₀_pos, h31⟩ := lemma_3_1_left hm₁ hab hf₁ hsol
  obtain ⟨hu₁_loc, hu₂_loc, hf₁u₂_loc, _⟩ := hsol
  refine ⟨(1 / 2 : ℝ) ^ n * C₀, by positivity, ?_⟩
  intro R r₁ r₂ hR hRr₁ hr₁₂ hr₂R
  have hr₁_pos : 0 < r₁ := hR.trans_le hRr₁
  have hr₂_le_2r₁ : r₂ ≤ 2 * r₁ := hr₂R.trans (by linarith)
  have hvol2R_eq : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)) =
      (2 * R) ^ n * unitBallVolumeConst n :=
    volume_real_ball_eq (by positivity)
  have hvolr₁_eq : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₁) =
      r₁ ^ n * unitBallVolumeConst n :=
    volume_real_ball_eq hr₁_pos.le
  have hvol2R_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)) := by
    rw [hvol2R_eq]
    exact mul_pos (pow_pos (by positivity) n) (unitBallVolumeConst_pos n)
  have hvolr₁_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₁) := by
    rw [hvolr₁_eq]
    exact mul_pos (pow_pos hr₁_pos n) (unitBallVolumeConst_pos n)
  have hvolr₁_le : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₁) ≤
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)) :=
    measureReal_mono (ball_subset_ball (hr₁₂.le.trans hr₂R)) (volume_ball_ne_top _)
  have hvol_ratio : (1 / 2 : ℝ) ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)) ≤
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₁) := by
    rw [hvol2R_eq, hvolr₁_eq]
    have hR_le : (1 / 2 : ℝ) ^ n * (2 * R) ^ n ≤ r₁ ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) n
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hR_le (unitBallVolumeConst_pos n).le
  have hdiff_I₁ : ballMeanNorm n u₁ R r₂ - ballMeanNorm n u₁ R r₁ =
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)))⁻¹ *
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |u₁ x| := by
    have hunion : ball (0 : EuclideanSpace ℝ (Fin n)) r₂ =
        ball 0 r₁ ∪ (ball 0 r₂ \ ball 0 r₁) :=
      (union_sdiff_cancel (ball_subset_ball hr₁₂.le)).symm
    have hsplit : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂, |u₁ x| =
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, |u₁ x|) +
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |u₁ x|) := by
      conv_lhs => rw [hunion]
      exact setIntegral_union disjoint_sdiff_self_right
        (measurableSet_ball.diff measurableSet_ball)
        (integrableOn_ball_zero hu₁_loc r₁).norm
        (IntegrableOn.mono_set (integrableOn_ball_zero hu₁_loc r₂).norm sdiff_subset)
    rw [ballMeanNorm_def, ballMeanNorm_def, hsplit]
    ring
  have hjensen : f₁ ((volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₁))⁻¹ *
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, |u₂ x|) ≤
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₁))⁻¹ *
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₁ |u₂ x| := by
    have h := hf₁.convexOn.map_set_average_le hf₁.continuousOn isClosed_Ici
      (volume_ball_ne_zero hr₁_pos) (volume_ball_ne_top r₁)
      (Eventually.of_forall fun _ ↦ mem_Ici.mpr (abs_nonneg _))
      (integrableOn_ball_zero hu₂_loc r₁).norm (integrableOn_ball_zero hf₁u₂_loc r₁)
    simpa only [setAverage_eq, smul_eq_mul] using h
  have hI₂_le_avg : ballMeanNorm n u₂ R r₁ ≤
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₁))⁻¹ *
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, |u₂ x| := by
    rw [ballMeanNorm_def]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hvolr₁_pos hvolr₁_le)
      (setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _)
  have hmono : f₁ (ballMeanNorm n u₂ R r₁) ≤
      f₁ ((volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₁))⁻¹ *
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, |u₂ x|) :=
    hf₁.monotoneOn (mem_Ici.mpr (ballMeanNorm_nonneg n u₂ R r₁))
      (mem_Ici.mpr (mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
        (setIntegral_nonneg measurableSet_ball fun _ _ ↦ abs_nonneg _)))
      hI₂_le_avg
  have hnonlin_nonneg : 0 ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₁ |u₂ x| :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ hf₁.nonneg (abs_nonneg _)
  have hstep_jensen : (1 / 2 : ℝ) ^ n * f₁ (ballMeanNorm n u₂ R r₁) ≤
      (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)))⁻¹ *
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₁ |u₂ x| := by
    have h1 : (1 / 2 : ℝ) ^ n * f₁ (ballMeanNorm n u₂ R r₁) ≤
        (1 / 2 : ℝ) ^ n * ((volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₁))⁻¹ *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₁ |u₂ x|) :=
      mul_le_mul_of_nonneg_left (hmono.trans hjensen) (by positivity)
    have h2 : (1 / 2 : ℝ) ^ n * (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₁))⁻¹ ≤
        (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)))⁻¹ := by
      rw [div_eq_mul_inv] at hvol_ratio
      rw [mul_inv_le_iff₀ hvolr₁_pos, inv_mul_eq_div, le_div_iff₀ hvol2R_pos]
      exact hvol_ratio
    exact h1.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 hnonlin_nonneg)
  calc
    (1 / 2 : ℝ) ^ n * C₀ * (r₂ - r₁) ^ m₁ * f₁ (ballMeanNorm n u₂ R r₁)
      = C₀ * (r₂ - r₁) ^ m₁ * ((1 / 2 : ℝ) ^ n * f₁ (ballMeanNorm n u₂ R r₁)) := by ring
    _ ≤ C₀ * (r₂ - r₁) ^ m₁ *
          ((volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)))⁻¹ *
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₁ |u₂ x|) :=
        mul_le_mul_of_nonneg_left hstep_jensen (by positivity)
    _ = (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)))⁻¹ *
          (C₀ * (r₂ - r₁) ^ m₁ * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₁ |u₂ x|) := by
        ring
    _ ≤ (volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) (2 * R)))⁻¹ *
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |u₁ x| :=
        mul_le_mul_of_nonneg_left (h31 r₁ r₂ hr₁_pos hr₁₂ hr₂_le_2r₁)
          (inv_nonneg.mpr measureReal_nonneg)
    _ = ballMeanNorm n u₁ R r₂ - ballMeanNorm n u₁ R r₁ := hdiff_I₁.symm

/-- Lemma 3.2 (`(3.4)`): symmetric counterpart of `lemma_3_2_left` for `(m₂, f₂, u₂, u₁)`. -/
theorem lemma_3_2_right {n m₁ m₂ : ℕ} (hn : 1 ≤ n) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₂ : IsConvexNonlinearity f₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂) :
    ∃ C > 0, ∀ R r₁ r₂ : ℝ, 0 < R → R ≤ r₁ → r₁ < r₂ → r₂ ≤ 2 * R →
      C * (r₂ - r₁) ^ m₂ * f₂ (ballMeanNorm n u₁ R r₁) ≤
        ballMeanNorm n u₂ R r₂ - ballMeanNorm n u₂ R r₁ :=
  lemma_3_2_left hn hm₂ (hasLinearCaratheodoryBound_swap hab) hf₂ (isWeakSolution_swap hsol)

/-! ### 5. Lemma 3.6: Global Annulus Inequality for All `0 < r₁ < r₂` -/

/-- Extension of Lemma 3.1 (`(3.1)`) to all `0 < r₁ < r₂` without requiring `r₂ ≤ 2 r₁`,
obtained by applying Lemma 3.1 on `(r₂ / 2, r₂)` when `2 r₁ < r₂`. -/
private theorem lemma_3_1_left_all_radii {n m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂) :
    ∃ C > 0, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      C * (r₂ - r₁) ^ m₁ * ballNonlinIntegral n f₁ u₂ r₁ ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |u₁ x| := by
  obtain ⟨C₀, hC₀_pos, h31⟩ := lemma_3_1_left hm₁ hab hf₁ hsol
  rcases hsol with ⟨hu₁_loc, _, hf₁u₂_loc, _⟩
  refine ⟨(1 / 2 : ℝ) ^ m₁ * C₀, by positivity, ?_⟩
  intro r₁ r₂ hr₁ hr₁₂
  by_cases hdyad : r₂ ≤ 2 * r₁
  · have hhalf_le : (1 / 2 : ℝ) ^ m₁ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hnonlin_nonneg : 0 ≤ ballNonlinIntegral n f₁ u₂ r₁ :=
      ballNonlinIntegral_nonneg hf₁ u₂ r₁
    have hpow_nonneg : 0 ≤ (r₂ - r₁) ^ m₁ := pow_nonneg (sub_nonneg.mpr hr₁₂.le) m₁
    calc
      (1 / 2 : ℝ) ^ m₁ * C₀ * (r₂ - r₁) ^ m₁ * ballNonlinIntegral n f₁ u₂ r₁
        = (1 / 2 : ℝ) ^ m₁ *
            (C₀ * (r₂ - r₁) ^ m₁ * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₁ |u₂ x|) := by
          rw [ballNonlinIntegral_def]
          ring
      _ ≤ 1 * (C₀ * (r₂ - r₁) ^ m₁ *
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₁ |u₂ x|) := by
          refine mul_le_mul_of_nonneg_right hhalf_le ?_
          rw [← ballNonlinIntegral_def]
          exact mul_nonneg (mul_nonneg hC₀_pos.le hpow_nonneg) hnonlin_nonneg
      _ = C₀ * (r₂ - r₁) ^ m₁ * ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₁ |u₂ x| :=
          one_mul _
      _ ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |u₁ x| :=
          h31 r₁ r₂ hr₁ hr₁₂ hdyad
  · push Not at hdyad
    let r₁' : ℝ := r₂ / 2
    have hr₁'_pos : 0 < r₁' := by dsimp [r₁']; linarith
    have hr₁_lt_r₁' : r₁ < r₁' := by dsimp [r₁']; linarith
    have hr₁'_lt_r₂ : r₁' < r₂ := by dsimp [r₁']; linarith
    have hr₂_le_2r₁' : r₂ ≤ 2 * r₁' := by dsimp [r₁']; linarith
    have hsub_ball : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆
        ball (0 : EuclideanSpace ℝ (Fin n)) r₁' :=
      ball_subset_ball hr₁_lt_r₁'.le
    have hsub_ann : ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁' ⊆
        ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁ :=
      sdiff_subset_sdiff_right hsub_ball
    have hstep_pow : (1 / 2 : ℝ) ^ m₁ * (r₂ - r₁) ^ m₁ ≤ (r₂ - r₁') ^ m₁ := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ m₁
      dsimp [r₁']
      linarith
    have hstep_int1 : ballNonlinIntegral n f₁ u₂ r₁ ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁', f₁ |u₂ x| := by
      rw [ballNonlinIntegral_def]
      exact setIntegral_mono_set (integrableOn_ball_zero hf₁u₂_loc r₁')
        (Eventually.of_forall fun _ ↦ hf₁.nonneg (abs_nonneg _))
        (Eventually.of_forall fun x hx ↦ hsub_ball hx)
    have hstep_int2 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁', |u₁ x| ≤
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |u₁ x| :=
      setIntegral_mono_set
        (IntegrableOn.mono_set (integrableOn_ball_zero hu₁_loc r₂).norm sdiff_subset)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun x hx ↦ hsub_ann hx)
    calc
      (1 / 2 : ℝ) ^ m₁ * C₀ * (r₂ - r₁) ^ m₁ * ballNonlinIntegral n f₁ u₂ r₁
        = C₀ * ((1 / 2 : ℝ) ^ m₁ * (r₂ - r₁) ^ m₁) * ballNonlinIntegral n f₁ u₂ r₁ := by ring
      _ ≤ C₀ * (r₂ - r₁') ^ m₁ *
            ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁', f₁ |u₂ x| := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hstep_pow hC₀_pos.le)
            hstep_int1 (ballNonlinIntegral_nonneg hf₁ u₂ r₁) (by positivity)
      _ ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁', |u₁ x| :=
          h31 r₁' r₂ hr₁'_pos hr₁'_lt_r₂ hr₂_le_2r₁'
      _ ≤ ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂ \ ball 0 r₁, |u₁ x| :=
          hstep_int2

/-- Lemma 3.6 (`(3.14)`): for all `0 < r₁ < r₂`,
`C (r₂^n - r₁^n) f₂(σ (r₂ - r₁)^{m₁} / (r₂^n - r₁^n) J₂(r₁)) ≤ J₁(r₂) - J₁(r₁)`. -/
theorem lemma_3_6_left {n m₁ m₂ : ℕ} (hn : 1 ≤ n) (hm₁ : 1 ≤ m₁)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂) :
    ∃ C > 0, ∃ σ > 0, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      C * (r₂ ^ n - r₁ ^ n) *
        f₂ (σ * (r₂ - r₁) ^ m₁ / (r₂ ^ n - r₁ ^ n) * ballNonlinIntegral n f₁ u₂ r₁) ≤
        ballNonlinIntegral n f₂ u₁ r₂ - ballNonlinIntegral n f₂ u₁ r₁ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨C₁, hC₁_pos, h31_all⟩ := lemma_3_1_left_all_radii hm₁ hab hf₁ hsol
  rcases hsol with ⟨hu₁_loc, _, _, hf₂u₁_loc, _⟩
  let ω : ℝ := unitBallVolumeConst n
  have hω_pos : 0 < ω := unitBallVolumeConst_pos n
  refine ⟨ω, hω_pos, C₁ / ω, div_pos hC₁_pos hω_pos, ?_⟩
  intro r₁ r₂ hr₁ hr₁₂
  have hr₂_pos : 0 < r₂ := hr₁.trans hr₁₂
  have hr_pow_pos : 0 < r₂ ^ n - r₁ ^ n :=
    sub_pos.mpr (pow_lt_pow_left₀ hr₁₂ hr₁.le (by omega))
  let ann : Set (EuclideanSpace ℝ (Fin n)) := ball 0 r₂ \ ball 0 r₁
  have hann_meas : MeasurableSet ann := measurableSet_ball.diff measurableSet_ball
  have hvol_ann_eq : volume.real ann = ω * (r₂ ^ n - r₁ ^ n) := by
    have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ ball 0 r₂ :=
      ball_subset_ball hr₁₂.le
    dsimp [ann]
    rw [measureReal_sdiff hsub measurableSet_ball (volume_ball_ne_top r₂),
      volume_real_ball_eq hr₂_pos.le, volume_real_ball_eq hr₁.le]
    simp only [ω]
    ring
  have hvol_ann_pos : 0 < volume.real ann := by
    rw [hvol_ann_eq]
    exact mul_pos hω_pos hr_pow_pos
  have hvol_ann_ne_zero : volume ann ≠ 0 := by
    intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hvol_ann_pos
    exact lt_irrefl 0 hvol_ann_pos
  have hvol_ann_ne_top : volume ann ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top r₂) (measure_mono sdiff_subset)
  have hdiff_J₁ : ballNonlinIntegral n f₂ u₁ r₂ - ballNonlinIntegral n f₂ u₁ r₁ =
      ∫ x in ann, f₂ |u₁ x| := by
    have hunion : ball (0 : EuclideanSpace ℝ (Fin n)) r₂ = ball 0 r₁ ∪ ann :=
      (union_sdiff_cancel (ball_subset_ball hr₁₂.le)).symm
    have hsplit : ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₂, f₂ |u₁ x| =
        (∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) r₁, f₂ |u₁ x|) +
        (∫ x in ann, f₂ |u₁ x|) := by
      conv_lhs => rw [hunion]
      exact setIntegral_union disjoint_sdiff_self_right hann_meas
        (integrableOn_ball_zero hf₂u₁_loc r₁)
        ((integrableOn_ball_zero hf₂u₁_loc r₂).mono_set sdiff_subset)
    rw [ballNonlinIntegral_def, ballNonlinIntegral_def, hsplit]
    ring
  have hjensen : f₂ ((volume.real ann)⁻¹ * ∫ x in ann, |u₁ x|) ≤
      (volume.real ann)⁻¹ * ∫ x in ann, f₂ |u₁ x| := by
    have h := hf₂.convexOn.map_set_average_le hf₂.continuousOn isClosed_Ici
      hvol_ann_ne_zero hvol_ann_ne_top
      (Eventually.of_forall fun _ ↦ mem_Ici.mpr (abs_nonneg _))
      (IntegrableOn.mono_set (integrableOn_ball_zero hu₁_loc r₂).norm sdiff_subset)
      ((integrableOn_ball_zero hf₂u₁_loc r₂).mono_set sdiff_subset)
    simpa only [setAverage_eq, smul_eq_mul] using h
  have harg_le : C₁ / ω * (r₂ - r₁) ^ m₁ / (r₂ ^ n - r₁ ^ n) * ballNonlinIntegral n f₁ u₂ r₁ ≤
      (volume.real ann)⁻¹ * ∫ x in ann, |u₁ x| := by
    have hrew : C₁ / ω * (r₂ - r₁) ^ m₁ / (r₂ ^ n - r₁ ^ n) * ballNonlinIntegral n f₁ u₂ r₁ =
        (volume.real ann)⁻¹ * (C₁ * (r₂ - r₁) ^ m₁ * ballNonlinIntegral n f₁ u₂ r₁) := by
      rw [hvol_ann_eq]
      field_simp [hω_pos.ne', hr_pow_pos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (h31_all r₁ r₂ hr₁ hr₁₂) (inv_nonneg.mpr hvol_ann_pos.le)
  have harg_nonneg :
      0 ≤ C₁ / ω * (r₂ - r₁) ^ m₁ / (r₂ ^ n - r₁ ^ n) * ballNonlinIntegral n f₁ u₂ r₁ := by
    have h1 : 0 ≤ C₁ / ω := div_nonneg hC₁_pos.le hω_pos.le
    have h2 : 0 ≤ (r₂ - r₁) ^ m₁ := pow_nonneg (sub_nonneg.mpr hr₁₂.le) m₁
    have h3 : 0 ≤ ballNonlinIntegral n f₁ u₂ r₁ := ballNonlinIntegral_nonneg hf₁ u₂ r₁
    exact mul_nonneg (div_nonneg (mul_nonneg h1 h2) hr_pow_pos.le) h3
  have hf₂_mono :
      f₂ (C₁ / ω * (r₂ - r₁) ^ m₁ / (r₂ ^ n - r₁ ^ n) * ballNonlinIntegral n f₁ u₂ r₁) ≤
      f₂ ((volume.real ann)⁻¹ * ∫ x in ann, |u₁ x|) :=
    hf₂.monotoneOn (mem_Ici.mpr harg_nonneg)
      (mem_Ici.mpr (harg_nonneg.trans harg_le)) harg_le
  calc
    ω * (r₂ ^ n - r₁ ^ n) *
        f₂ (C₁ / ω * (r₂ - r₁) ^ m₁ / (r₂ ^ n - r₁ ^ n) * ballNonlinIntegral n f₁ u₂ r₁)
      = volume.real ann *
          f₂ (C₁ / ω * (r₂ - r₁) ^ m₁ / (r₂ ^ n - r₁ ^ n) * ballNonlinIntegral n f₁ u₂ r₁) := by
        rw [hvol_ann_eq]
    _ ≤ volume.real ann * ((volume.real ann)⁻¹ * ∫ x in ann, f₂ |u₁ x|) :=
        mul_le_mul_of_nonneg_left (hf₂_mono.trans hjensen) hvol_ann_pos.le
    _ = ∫ x in ann, f₂ |u₁ x| := by
        rw [← mul_assoc, mul_inv_cancel₀ hvol_ann_pos.ne', one_mul]
    _ = ballNonlinIntegral n f₂ u₁ r₂ - ballNonlinIntegral n f₂ u₁ r₁ := hdiff_J₁.symm

/-- Lemma 3.6 (`(3.15)`): symmetric counterpart of `lemma_3_6_left` for `(m₂, f₂, f₁, u₂, u₁)`. -/
theorem lemma_3_6_right {n m₁ m₂ : ℕ} (hn : 1 ≤ n) (hm₂ : 1 ≤ m₂)
    {a b : MultiIndex n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {A : ℝ}
    (hab : HasLinearCaratheodoryBound n m₁ m₂ a b A)
    {f₁ f₂ : ℝ → ℝ} (hf₁ : IsConvexNonlinearity f₁) (hf₂ : IsConvexNonlinearity f₂)
    {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hsol : IsWeakSolution n m₁ m₂ a b f₁ f₂ u₁ u₂) :
    ∃ C > 0, ∃ σ > 0, ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      C * (r₂ ^ n - r₁ ^ n) *
        f₁ (σ * (r₂ - r₁) ^ m₂ / (r₂ ^ n - r₁ ^ n) * ballNonlinIntegral n f₂ u₁ r₁) ≤
        ballNonlinIntegral n f₁ u₂ r₂ - ballNonlinIntegral n f₁ u₂ r₁ :=
  lemma_3_6_left hn hm₂ (hasLinearCaratheodoryBound_swap hab) hf₂ hf₁ (isWeakSolution_swap hsol)

end Papers.arxiv_2507_10495

end
