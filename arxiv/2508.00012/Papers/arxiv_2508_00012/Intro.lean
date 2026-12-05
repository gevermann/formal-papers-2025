module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman, "Bohr
   inequality and Bohr-Rogosinski inequality for $K$-Quasiconformal harmonic mappings",
   arXiv:2508.00012, https://arxiv.org/abs/2508.00012. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00012.Defs
public import PaperLib.Analysis.Complex.UnivalentDistortion.DeBranges
public import PaperLib.Analysis.Complex.SchlichtSubclasses.Subclasses

import PaperLib.Geometry.Euclidean.DirectionalCone
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Introductory Bohr, Bohr–Rogosinski, and Harmonic Theorems (Theorems A–D) for `arXiv:2508.00012`

Formalizes Theorems A, B, C, and D from Section 1 (`Aha-Rah-P3-21-07-2025.tex`, lines 270–351) in
`Papers.arxiv_2508_00012`:

1. **Theorem A** (`theorem_A`, `theorem_A_sharp`): classical Bohr inequality and sharpness.
2. **Theorem B** (`bohrRogosinskiPoly`, `bohrRogosinskiRadius`, `theorem_B`, `theorem_B_sharp`):
   Kayumov–Ponnusamy Bohr–Rogosinski inequality and sharpness for `1 ≤ N`.
3. **Theorem C** (`isMaMindaConvex_cayleyCaratheodoryKernel_of_isConvexAnalytic`, `theorem_C`,
   `theorem_C_sharp`): Liu–Ponnusamy convex $K$-QC harmonic Bohr radius `(K + 1) / (5 * K + 1)`
   and sharpness (under standard Lean axioms).
4. **Theorem D** (`univalentHarBohrPoly`, `univalentHarBohrRadius`, `theorem_D`): Liu–Ponnusamy
   univalent $K$-QC harmonic Bohr inequality via de Branges' theorem and Koebe's $1/4$ theorem.
-/

public section

open Complex Filter Metric Set Topology

namespace Papers.arxiv_2508_00012

/-! ### Theorem A: Classical Bohr inequality and sharpness -/

section TheoremA

/-- **Theorem A** (`\label{eq-1.1}`, classical Bohr inequality): if `f` is analytic on
`Metric.ball (0 : ℂ) 1` with `‖f z‖ ≤ 1`, then `bohrMajorantSum f r ≤ 1` for `r ∈ [0, 1/3]`. -/
theorem theorem_A {f : ℂ → ℂ} (hf : IsDiskSchur f) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) : bohrMajorantSum f r ≤ 1 :=
  hf.bohrMajorantSum_le_one hr

/-- **Theorem A (sharpness)**: for every `r ∈ (1/3, 1)`, there exists `f ∈ IsDiskSchur` with
`1 < bohrMajorantSum f r`. -/
theorem theorem_A_sharp {r : ℝ} (hr : r ∈ Set.Ioo (1 / 3 : ℝ) 1) :
    ∃ f : ℂ → ℂ, IsDiskSchur f ∧ 1 < bohrMajorantSum f r := by
  obtain ⟨f, hf, _, hgt⟩ := exists_isDiskSchur_one_lt_bohrMajorantSum hr
  exact ⟨f, hf, hgt⟩

end TheoremA

/-! ### Theorem B: Kayumov–Ponnusamy Bohr–Rogosinski inequality and sharpness -/

section TheoremB

/-- Polynomial `2(1 + r) r^N - (1 - r)^2` defining the Bohr–Rogosinski radius `R_N`. -/
def bohrRogosinskiPoly (N : ℕ) (r : ℝ) : ℝ :=
  2 * (1 + r) * r ^ N - (1 - r) ^ 2

/-- Pointwise evaluation formula for `bohrRogosinskiPoly`. -/
@[simp]
theorem bohrRogosinskiPoly_apply (N : ℕ) (r : ℝ) :
    bohrRogosinskiPoly N r = 2 * (1 + r) * r ^ N - (1 - r) ^ 2 := by rfl

private lemma strictMonoOn_bohrRogosinskiPoly {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (bohrRogosinskiPoly N) (Set.Icc (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hpow : r₁ ^ N < r₂ ^ N := pow_lt_pow_left₀ hlt hr₁.1 (by omega : N ≠ 0)
  have hpow_nn : 0 ≤ r₁ ^ N := pow_nonneg hr₁.1 N
  simp only [bohrRogosinskiPoly_apply]
  nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]

private lemma existsUnique_bohrRogosinskiPoly_root {N : ℕ} (hN : 1 ≤ N) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ bohrRogosinskiPoly N r = 0 := by
  have hcont : ContinuousOn (bohrRogosinskiPoly N) (Set.Icc 0 1) :=
    (by fun_prop : Continuous fun r : ℝ ↦ 2 * (1 + r) * r ^ N - (1 - r) ^ 2).continuousOn.congr
      fun r _ ↦ bohrRogosinskiPoly_apply N r
  have h0 : bohrRogosinskiPoly N 0 = -1 := by
    simp only [bohrRogosinskiPoly_apply, zero_pow (by omega : N ≠ 0)]; ring
  have h1 : bohrRogosinskiPoly N 1 = 4 := by
    simp only [bohrRogosinskiPoly_apply, one_pow]; ring
  obtain ⟨r, hr_Icc, hr_eq⟩ := intermediate_value_Icc zero_le_one hcont
    (by rw [h0, h1]; norm_num : (0 : ℝ) ∈ Set.Icc _ _)
  have hr_pos : 0 < r := lt_of_le_of_ne hr_Icc.1 fun h ↦ by rw [← h, h0] at hr_eq; norm_num at hr_eq
  have hr_lt : r < 1 := lt_of_le_of_ne hr_Icc.2 fun h ↦ by rw [h, h1] at hr_eq; norm_num at hr_eq
  exact ⟨r, ⟨⟨hr_pos, hr_lt⟩, hr_eq⟩, fun r' ⟨hr'_mem, hr'_eq⟩ ↦
    (strictMonoOn_bohrRogosinskiPoly hN).injOn ⟨hr'_mem.1.le, hr'_mem.2.le⟩ hr_Icc
      (hr'_eq.trans hr_eq.symm)⟩

/-- The Bohr–Rogosinski radius `R_N ∈ (0, 1)` for `1 ≤ N` (`0` when `N = 0`). -/
noncomputable def bohrRogosinskiRadius (N : ℕ) : ℝ :=
  if h : 1 ≤ N then Classical.choose (existsUnique_bohrRogosinskiPoly_root h) else 0

/-- Specification of `bohrRogosinskiRadius N` for `1 ≤ N`. -/
theorem bohrRogosinskiRadius_spec {N : ℕ} (hN : 1 ≤ N) :
    bohrRogosinskiRadius N ∈ Set.Ioo (0 : ℝ) 1 ∧
      bohrRogosinskiPoly N (bohrRogosinskiRadius N) = 0 := by
  have hspec := (Classical.choose_spec (existsUnique_bohrRogosinskiPoly_root hN)).1
  rw [bohrRogosinskiRadius]; split_ifs; exact hspec

/-- Membership `bohrRogosinskiRadius N ∈ (0, 1)` for `1 ≤ N`. -/
theorem bohrRogosinskiRadius_mem_Ioo {N : ℕ} (hN : 1 ≤ N) :
    bohrRogosinskiRadius N ∈ Set.Ioo (0 : ℝ) 1 := (bohrRogosinskiRadius_spec hN).1

/-- Monotonicity equivalence on `[0, 1]`:
`bohrRogosinskiPoly N r ≤ 0 ↔ r ≤ bohrRogosinskiRadius N`. -/
theorem bohrRogosinskiPoly_le_zero_iff {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    bohrRogosinskiPoly N r ≤ 0 ↔ r ≤ bohrRogosinskiRadius N := by
  obtain ⟨hmem, hroot⟩ := bohrRogosinskiRadius_spec hN
  have hmono := strictMonoOn_bohrRogosinskiPoly hN
  refine ⟨fun hle ↦ by_contra fun hgt ↦ ?_, fun hle ↦ ?_⟩
  · push Not at hgt; linarith [hmono ⟨hmem.1.le, hmem.2.le⟩ hr hgt]
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hroot.le
    · exact (hmono hr ⟨hmem.1.le, hmem.2.le⟩ hlt).le.trans hroot.le

/-- Strict monotonicity equivalence on `[0, 1]`:
`0 < bohrRogosinskiPoly N r ↔ bohrRogosinskiRadius N < r`. -/
theorem bohrRogosinskiPoly_pos_iff {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 < bohrRogosinskiPoly N r ↔ bohrRogosinskiRadius N < r := by
  rw [← not_le, bohrRogosinskiPoly_le_zero_iff hN hr, not_le]

/-- **Theorem B** (Kayumov–Ponnusamy Bohr–Rogosinski inequality): for `1 ≤ N`, `f ∈ IsDiskSchur`,
and `z ∈ Metric.ball 0 1` with `‖z‖ ≤ bohrRogosinskiRadius N`, `bohrRogosinskiSum f N z ≤ 1`. -/
theorem theorem_B {N : ℕ} (hN : 1 ≤ N) {f : ℂ → ℂ} (hf : IsDiskSchur f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hzr : ‖z‖ ≤ bohrRogosinskiRadius N) :
    bohrRogosinskiSum f N z ≤ 1 := by
  let a : ℝ := ‖f 0‖
  let r : ℝ := ‖z‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := hf.norm_le_one (mem_ball_self one_pos)
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := mem_ball_zero_iff.mp hz
  have hcoeff : ∀ n : ℕ, ‖taylorCoeffZero f (n + N)‖ * r ^ (n + N) ≤
      ((1 - a ^ 2) * r ^ N) * r ^ n := fun n ↦ by
    have hc := hf.norm_taylorCoeffZero_le (n := n + N) (by omega)
    rw [taylorCoeffZero_zero] at hc
    rw [show r ^ (n + N) = r ^ N * r ^ n by rw [pow_add, mul_comm], ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (pow_nonneg hr0 N))
      (pow_nonneg hr0 n)
  have hs_geom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((1 - a ^ 2) * r ^ N)
  have htail : ∑' n : ℕ, ‖taylorCoeffZero f (n + N)‖ * r ^ (n + N) ≤
      ((1 - a ^ 2) * r ^ N) / (1 - r) := by
    have hs_f := summable_norm_taylorCoeffZero_add_mul_norm_pow hf.differentiableOn N hz
    have hle := hs_f.tsum_le_tsum hcoeff hs_geom.summable
    rwa [hs_geom.tsum_eq, ← div_eq_mul_inv] at hle
  have hsum_le : bohrRogosinskiSum f N z ≤
      (a + r) / (1 + a * r) + ((1 - a ^ 2) * r ^ N) / (1 - r) := by
    rw [bohrRogosinskiSum_apply]; exact add_le_add (hf.norm_le_add_div_one_add_mul hz) htail
  have hpoly := (bohrRogosinskiPoly_le_zero_iff hN ⟨hr0, hr1.le⟩).mpr hzr
  have hdiff : 1 - ((a + r) / (1 + a * r) + ((1 - a ^ 2) * r ^ N) / (1 - r)) =
      ((1 - a) / ((1 + a * r) * (1 - r))) * ((1 - r) ^ 2 - (1 + a) * (1 + a * r) * r ^ N) := by
    field_simp [(by nlinarith : 1 + a * r ≠ 0), (by linarith : 1 - r ≠ 0)]; ring
  have hfac := mul_le_mul (by linarith : 1 + a ≤ 2) (by nlinarith : 1 + a * r ≤ 1 + r)
    (by nlinarith) (by norm_num)
  have hbrack : 0 ≤ (1 - r) ^ 2 - (1 + a) * (1 + a * r) * r ^ N := by
    have hmul := mul_le_mul_of_nonneg_right hfac (pow_nonneg hr0 N)
    simp only [bohrRogosinskiPoly_apply] at hpoly; linarith
  have hpre : 0 ≤ (1 - a) / ((1 + a * r) * (1 - r)) :=
    div_nonneg (by linarith) (mul_pos (by nlinarith) (by linarith)).le
  linarith [hdiff ▸ mul_nonneg hpre hbrack]

/-- **Theorem B (sharpness)**: for `1 ≤ N` and `r ∈ (bohrRogosinskiRadius N, 1)`, there exist
`f ∈ IsDiskSchur` and `z ∈ Metric.ball 0 1` with `‖z‖ = r` and `1 < bohrRogosinskiSum f N z`. -/
theorem theorem_B_sharp {N : ℕ} (hN : 1 ≤ N) {r : ℝ}
    (hr : r ∈ Set.Ioo (bohrRogosinskiRadius N) 1) :
    ∃ (f : ℂ → ℂ) (z : ℂ), IsDiskSchur f ∧ z ∈ Metric.ball (0 : ℂ) 1 ∧ ‖z‖ = r ∧
      1 < bohrRogosinskiSum f N z := by
  have hr0 : 0 < r := (bohrRogosinskiRadius_mem_Ioo hN).1.trans hr.1
  have hr1 : r < 1 := hr.2
  let z : ℂ := -(r : ℂ)
  have hz_norm : ‖z‖ = r := by
    simp only [z, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  let F : ℝ → ℝ := fun a ↦ (1 + a) * (1 + a * r) * a ^ (N - 1) * r ^ N - (1 - r) * (1 - a * r)
  have hF1 : F 1 = bohrRogosinskiPoly N r := by
    simp only [F, one_pow, mul_one, bohrRogosinskiPoly_apply]; ring
  have hP_pos := (bohrRogosinskiPoly_pos_iff hN ⟨hr0.le, hr1.le⟩).mpr hr.1
  have hF_tend : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (F 1)) :=
    (by fun_prop : Continuous F).continuousWithinAt.tendsto
  obtain ⟨a, ha_mem, hFa_pos⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
    (hF_tend.eventually (lt_mem_nhds (hF1 ▸ hP_pos)))).exists
  have ha_Ioo : a ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ha_mem.1], ha_mem.2⟩
  have hfz : ‖diskMoebiusSub a z‖ = (a + r) / (1 + a * r) := by
    have hval : diskMoebiusSub a z = (((a + r : ℝ) : ℂ) / ((1 + a * r : ℝ) : ℂ)) := by
      simp only [diskMoebiusSub_apply, z, sub_neg_eq_add, mul_neg]; push_cast; ring
    rw [hval, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ha_mem.1, hr0]),
      Real.norm_of_nonneg (by nlinarith [ha_mem.1, hr0])]
  have hs_tail : HasSum (fun n : ℕ ↦ ‖taylorCoeffZero (diskMoebiusSub a) (n + N)‖ * ‖z‖ ^ (n + N))
      (((1 - a ^ 2) * a ^ (N - 1) * r ^ N) / (1 - a * r)) := by
    have hg := (hasSum_geometric_of_lt_one (mul_nonneg ha_mem.1.le hr0.le)
      (by nlinarith [ha_mem.2, hr1])).mul_left ((1 - a ^ 2) * a ^ (N - 1) * r ^ N)
    rw [← div_eq_mul_inv] at hg
    refine hg.congr_fun fun n ↦ ?_
    rw [norm_taylorCoeffZero_diskMoebiusSub_succ ha_Ioo (by omega), hz_norm,
      abs_of_nonneg ha_mem.1.le, show n + N - 1 = (N - 1) + n by omega, pow_add, pow_add, mul_pow]
    ring
  have hdiff : bohrRogosinskiSum (diskMoebiusSub a) N z - 1 =
      ((1 - a) / ((1 - a * r) * (1 + a * r))) * F a := by
    rw [bohrRogosinskiSum_apply, hfz, hs_tail.tsum_eq]
    dsimp only [F]
    field_simp [(by nlinarith [ha_mem.2, hr1] : 1 - a * r ≠ 0),
      (by nlinarith [ha_mem.1, hr0] : 1 + a * r ≠ 0)]; ring
  have hpos : 0 < ((1 - a) / ((1 - a * r) * (1 + a * r))) * F a :=
    mul_pos (div_pos (by linarith [ha_mem.2])
      (mul_pos (by nlinarith [ha_mem.2, hr1]) (by nlinarith [ha_mem.1, hr0]))) hFa_pos
  exact ⟨diskMoebiusSub a, z, isDiskSchur_diskMoebiusSub ⟨ha_Ioo.1.le, ha_Ioo.2.le⟩,
    mem_ball_zero_iff.mpr (hz_norm.symm ▸ hr1), hz_norm, by linarith⟩

end TheoremB

/-! ### Shared harmonic-subordination-normalization bridge -/

section SharedBridge

private lemma bohrTailSum_affineNormalize {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hd0 : deriv φ 0 ≠ 0) (r : ℝ) :
    bohrTailSum φ 1 r = ‖deriv φ 0‖ * bohrTailSum (affineNormalize φ) 1 r := by
  have heq : φ = fun z ↦ φ 0 + deriv φ 0 * affineNormalize φ z := by
    funext z; simp only [affineNormalize_apply]; field_simp [hd0]; ring
  have hnorm_diff : DifferentiableOn ℂ (affineNormalize φ) (Metric.ball 0 1) := by
    rw [affineNormalize_def]; exact (hφ.sub_const (φ 0)).div_const (deriv φ 0)
  have hadd : bohrTailSum (fun z ↦ φ 0 + deriv φ 0 * affineNormalize φ z) 1 r =
      bohrTailSum (fun z ↦ deriv φ 0 * affineNormalize φ z) 1 r := by
    rw [bohrTailSum_apply, bohrTailSum_apply]
    exact tsum_congr fun n ↦ by
      simp only [taylorCoeffZero_def, iteratedDeriv_const_add (Nat.succ_pos n)]
  conv_lhs => rw [heq]
  rw [hadd, bohrTailSum_const_mul one_pos hnorm_diff 1 r]

private lemma isSchlicht_affineNormalize_of_injOn {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ_inj : Set.InjOn φ (Metric.ball 0 1)) :
    IsSchlicht (affineNormalize φ) ∧ deriv φ 0 ≠ 0 := by
  have hd0 : deriv φ 0 ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hφ isOpen_ball hφ_inj (mem_ball_self one_pos)
  have hdiff : DifferentiableOn ℂ (affineNormalize φ) (Metric.ball 0 1) := by
    rw [affineNormalize_def]; exact (hφ.sub_const (φ 0)).div_const (deriv φ 0)
  have hnorm : IsNormalizedAnalytic (affineNormalize φ) := isNormalizedAnalytic_iff.mpr
    ⟨hdiff, affineNormalize_zero φ, deriv_affineNormalize_zero one_pos hφ hd0⟩
  have hinj : Set.InjOn (affineNormalize φ) (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ h12 ↦ by
    apply hφ_inj hz₁ hz₂
    simp only [affineNormalize_apply, div_eq_div_iff hd0 hd0] at h12
    exact sub_left_inj.mp (mul_right_cancel₀ hd0 h12)
  exact ⟨isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr ⟨hnorm, hinj⟩, hd0⟩

private lemma harmonicBohrSum_le_of_normalized_bound {K r : ℝ} {h g φ : ℂ → ℂ}
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hsub : IsSubordinate h φ) (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hd0 : deriv φ 0 ≠ 0) (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hbound : (2 * K / (K + 1)) * bohrTailSum (affineNormalize φ) 1 r ≤
      Metric.infDist 0 (frontier (affineNormalize φ '' Metric.ball 0 1))) :
    harmonicBohrSum h g r ≤ Metric.infDist (φ 0) (frontier (φ '' Metric.ball 0 1)) := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hK_nn : 0 ≤ 2 * K / (K + 1) := div_nonneg (by linarith) (by linarith)
  have hhar := harmonicBohrSum_le_of_isQuasiregularHarmonicOn one_pos hf hh hg hr.1
    (by linarith [hr.2])
  have htail_sub : bohrTailSum h 1 r ≤ bohrTailSum φ 1 r := hsub.bohrTailSum_one_le hh hφ hr
  calc harmonicBohrSum h g r
      ≤ (2 * K / (K + 1)) * bohrTailSum h 1 r := hhar
    _ ≤ (2 * K / (K + 1)) * bohrTailSum φ 1 r := mul_le_mul_of_nonneg_left htail_sub hK_nn
    _ = ‖deriv φ 0‖ * ((2 * K / (K + 1)) * bohrTailSum (affineNormalize φ) 1 r) := by
        rw [bohrTailSum_affineNormalize hφ hd0 r]; ring
    _ ≤ ‖deriv φ 0‖ * Metric.infDist 0 (frontier (affineNormalize φ '' Metric.ball 0 1)) :=
        mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = Metric.infDist (φ 0) (frontier (φ '' Metric.ball 0 1)) :=
        (infDist_frontier_eq_norm_deriv_mul_affineNormalize hd0 (Metric.ball 0 1)).symm

end SharedBridge

/-! ### Theorem C: Convex $K$-quasiconformal harmonic Bohr inequality and sharpness -/

section TheoremC

/-- Every analytic convex function in `IsConvexAnalytic` belongs to
`IsMaMindaConvex cayleyCaratheodoryKernel`. -/
theorem isMaMindaConvex_cayleyCaratheodoryKernel_of_isConvexAnalytic {ψ : ℂ → ℂ}
    (hψ : IsConvexAnalytic ψ) : IsMaMindaConvex cayleyCaratheodoryKernel ψ := by
  let q : ℂ → ℂ := fun z ↦ 1 + z * deriv (deriv ψ) z / deriv ψ z
  have hdiff : DifferentiableOn ℂ q (Metric.ball 0 1) := (differentiableOn_const 1).add
    ((differentiableOn_id.mul
      ((hψ.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball).deriv isOpen_ball)).div
      (hψ.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball)
      (fun z hz ↦ hψ.deriv_ne_zero hz))
  have hcar : IsNormalizedCaratheodory q := isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr ⟨hdiff, fun z hz ↦ (hψ.re_one_add_mul_deriv_div_pos hz).le⟩,
      by simp [q]⟩
  obtain ⟨ω, hω_diff, hω0, hω_le, hω_eq⟩ := isNormalizedCaratheodory_iff_exists_schwarz.mp hcar
  have hω_sch : IsSchwarzMap ω := isSchwarzMap_iff.mpr ⟨hω_diff, fun z hz ↦
    mem_ball_zero_iff.mpr ((hω_le z hz).trans_lt (mem_ball_zero_iff.mp hz)), hω0⟩
  refine isMaMindaConvex_iff.mpr ⟨hψ.isNormalizedAnalytic, fun z hz ↦ hψ.deriv_ne_zero hz,
    isSubordinate_iff.mpr ⟨ω, hω_sch, fun z hz ↦ ?_⟩⟩
  simp only [Function.comp_apply, cayleyCaratheodoryKernel_apply]
  exact hω_eq z hz

private lemma one_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ≠ 0 := fun h ↦ by
  have h1 : z = 1 := (sub_eq_zero.mp h).symm
  rw [h1, mem_ball_zero_iff, norm_one] at hz; exact lt_irrefl _ hz

private lemma differentiableOn_div_one_sub :
    DifferentiableOn ℂ (fun z : ℂ ↦ z / (1 - z)) (Metric.ball 0 1) :=
  differentiableOn_id.div ((differentiableOn_const 1).sub differentiableOn_id)
    fun _ hz ↦ one_sub_ne_zero_of_mem_ball hz

private lemma injOn_div_one_sub :
    Set.InjOn (fun z : ℂ ↦ z / (1 - z)) (Metric.ball 0 1) := fun z₁ hz₁ z₂ hz₂ h12 ↦ by
  rw [div_eq_div_iff (one_sub_ne_zero_of_mem_ball hz₁) (one_sub_ne_zero_of_mem_ball hz₂)] at h12
  linear_combination h12

private lemma eqOn_maMindaConvexExtremal_cayley :
    Set.EqOn (fun z : ℂ ↦ z / (1 - z)) (maMindaConvexExtremal cayleyCaratheodoryKernel)
      (Metric.ball 0 1) := by
  let k₀ : ℂ → ℂ := fun z ↦ z / (1 - z)
  have hd1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt k₀ (1 / (1 - z) ^ 2) z := fun z hz ↦ by
    have hd := (hasDerivAt_id z).fun_div ((hasDerivAt_const z 1).fun_sub (hasDerivAt_id z))
      (one_sub_ne_zero_of_mem_ball hz)
    refine hd.congr_deriv ?_
    dsimp only [id_eq]; field_simp [one_sub_ne_zero_of_mem_ball hz]; ring
  have hnorm : IsNormalizedAnalytic k₀ := isNormalizedAnalytic_iff.mpr
    ⟨differentiableOn_div_one_sub, by simp [k₀],
      by simpa using (hd1 0 (mem_ball_self one_pos)).deriv⟩
  have hd_eq : Set.EqOn (deriv k₀) (fun w : ℂ ↦ 1 / (1 - w) ^ 2) (Metric.ball 0 1) :=
    fun z hz ↦ (hd1 z hz).deriv
  have hd1_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv k₀ z ≠ 0 := fun z hz ↦ by
    rw [hd_eq hz]; exact div_ne_zero one_ne_zero (pow_ne_zero 2 (one_sub_ne_zero_of_mem_ball hz))
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv k₀) z / deriv k₀ z = cayleyCaratheodoryKernel z := fun z hz ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)
    have hden : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (-2 * (1 - z)) z :=
      ((hsub.fun_mul hsub).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ sq (1 - w))).congr_deriv (by ring)
    have hd2_aux : HasDerivAt (fun w : ℂ ↦ 1 / (1 - w) ^ 2) (2 / (1 - z) ^ 3) z := by
      refine ((hasDerivAt_const z (1 : ℂ)).fun_div hden
        (pow_ne_zero 2 (one_sub_ne_zero_of_mem_ball hz))).congr_deriv ?_
      field_simp [one_sub_ne_zero_of_mem_ball hz]; ring
    have hd2 : deriv (deriv k₀) z = 2 / (1 - z) ^ 3 := by
      rw [(hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq, hd2_aux.deriv]
    rw [hd2, hd_eq hz, cayleyCaratheodoryKernel_apply]
    field_simp [one_sub_ne_zero_of_mem_ball hz]; ring
  exact isMaMindaFunction_cayleyCaratheodoryKernel.eqOn_maMindaConvexExtremal_of_eq
    hnorm hd1_ne hode

private lemma bohrTailSum_div_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bohrTailSum (fun z : ℂ ↦ z / (1 - z)) 1 r = r / (1 - r) := by
  have hsum_k0 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if n = 0 then (0 : ℂ) else 1) * z ^ n) (z / (1 - z)) := fun z hz ↦ by
    have hg := (hasSum_geometric_of_norm_lt_one (mem_ball_zero_iff.mp hz)).mul_left z
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
    rw [div_eq_mul_inv]
    exact hg.congr_fun fun n ↦ by
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, one_mul, pow_succ']
  have hcoeff : ∀ n : ℕ, taylorCoeffZero (fun z : ℂ ↦ z / (1 - z)) (n + 1) = 1 := fun n ↦ by
    simpa using taylorCoeffZero_eq_of_hasSum_on_ball hsum_k0 (n + 1)
  have hs_geom := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  rw [bohrTailSum_apply, tsum_congr fun n ↦ by rw [hcoeff n, norm_one, one_mul, pow_succ'],
    hs_geom.tsum_eq, div_eq_mul_inv]

private lemma bohrTailSum_convexExtremal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    bohrTailSum (maMindaConvexExtremal cayleyCaratheodoryKernel) 1 r = r / (1 - r) := by
  have hev : (fun z : ℂ ↦ z / (1 - z)) =ᶠ[𝓝 (0 : ℂ)]
      maMindaConvexExtremal cayleyCaratheodoryKernel :=
    eqOn_maMindaConvexExtremal_cayley.eventuallyEq_of_mem
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [← bohrTailSum_div_one_sub hr0 hr1, bohrTailSum_apply, bohrTailSum_apply]
  exact tsum_congr fun n ↦ by
    rw [taylorCoeffZero_def, ← hev.iteratedDeriv_eq (n + 1), ← taylorCoeffZero_def]

private lemma negOneExtremalLimit_convexExtremal :
    negOneExtremalLimit (maMindaConvexExtremal cayleyCaratheodoryKernel) = 1 / 2 := by
  have ht1 :=
    isMaMindaFunction_cayleyCaratheodoryKernel.tendsto_negOneExtremalLimit_maMindaConvexExtremal
  have ht2 : Tendsto (fun r : ℝ ↦ -(maMindaConvexExtremal cayleyCaratheodoryKernel (-r)).re)
      (𝓝[<] (1 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
    have ht_lim : Tendsto (fun r : ℝ ↦ r / (1 + r)) (𝓝[<] (1 : ℝ)) (𝓝 (1 / 2 : ℝ)) := by
      have hcont : ContinuousAt (fun r : ℝ ↦ r / (1 + r)) 1 :=
        continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
      have h0 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      norm_num at h0; exact h0
    refine ht_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hmem : (-(r : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2
    rw [← eqOn_maMindaConvexExtremal_cayley hmem]
    dsimp only
    have hval : (-(r : ℂ)) / (1 - (-(r : ℂ))) = ((-r / (1 + r) : ℝ) : ℂ) := by push_cast; ring
    rw [hval, Complex.ofReal_re]; ring
  exact tendsto_nhds_unique ht1 ht2

/-- **Theorem C** (Liu–Ponnusamy 2019): if `f = h + conj g` is a sense-preserving
$K$-quasiconformal harmonic mapping on `Metric.ball 0 1` (locally univalent, harmonic, and
$|\omega_f| \le k < 1$), `h` is subordinate to a convex univalent function `φ`, and
`r ∈ [0, (K + 1) / (5K + 1)]`, then
`harmonicBohrSum h g r ≤ Metric.infDist (φ 0) (frontier (φ '' Metric.ball 0 1))`. -/
theorem theorem_C {K r : ℝ} {h g φ : ℂ → ℂ}
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hsub : IsSubordinate h φ) (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : Set.InjOn φ (Metric.ball 0 1)) (hφ_conv : Convex ℝ (φ '' Metric.ball 0 1))
    (hr : r ∈ Set.Icc (0 : ℝ) ((K + 1) / (5 * K + 1))) :
    harmonicBohrSum h g r ≤ Metric.infDist (φ 0) (frontier (φ '' Metric.ball 0 1)) := by
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hr_third : (K + 1) / (5 * K + 1) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hr13 : r ∈ Set.Icc (0 : ℝ) (1 / 3) := ⟨hr.1, hr.2.trans hr_third⟩
  have hr1 : r < 1 := hr13.2.trans_lt (by norm_num)
  obtain ⟨hS_norm, hd0⟩ := isSchlicht_affineNormalize_of_injOn hφ hφ_inj
  have hconv_norm : Convex ℝ (affineNormalize φ '' Metric.ball 0 1) := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
    obtain ⟨z, hz, hz_eq⟩ := hφ_conv ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ ha hb hab
    refine ⟨z, hz, ?_⟩
    simp only [affineNormalize_apply, Complex.real_smul] at hz_eq ⊢
    have habc : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    rw [hz_eq]; field_simp [hd0]; linear_combination φ 0 * habc
  have hφ_mm : IsMaMindaConvex cayleyCaratheodoryKernel (affineNormalize φ) :=
    isMaMindaConvex_cayleyCaratheodoryKernel_of_isConvexAnalytic
      (PaperLib.Complex.isConvexAnalytic_iff_isSchlicht_convex_image_ball.mpr
        ⟨hS_norm, hconv_norm⟩)
  have htail_ext := hφ_mm.bohrTailSum_one_le_maMindaConvexExtremal
    isMaMindaFunction_cayleyCaratheodoryKernel hr13
  rw [bohrTailSum_convexExtremal hr.1 hr1] at htail_ext
  have hrad : (2 * K / (K + 1)) * (r / (1 - r)) ≤ 1 / 2 := by
    have hr_le : r * (5 * K + 1) ≤ K + 1 := (le_div_iff₀ (by linarith)).mp hr.2
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos (by linarith) (by linarith))]; linarith
  have hinf_norm : 1 / 2 ≤ Metric.infDist 0 (frontier (affineNormalize φ '' Metric.ball 0 1)) := by
    have hle := hφ_mm.negOneExtremalLimit_le_infDist_frontier
      isMaMindaFunction_cayleyCaratheodoryKernel
    rwa [affineNormalize_zero, negOneExtremalLimit_convexExtremal] at hle
  exact harmonicBohrSum_le_of_normalized_bound hf hh hg hsub hφ hd0 hr13
    ((mul_le_mul_of_nonneg_left htail_ext (div_nonneg (by linarith) (by linarith))).trans
      (hrad.trans hinf_norm))

/-- **Theorem C (sharpness)**: for `1 ≤ K` and `r ∈ ((K + 1) / (5K + 1), 1)`, the radius
`(K + 1) / (5K + 1)` is sharp on `h z = φ z = z / (1 - z)` and `g z = ((K - 1) / (K + 1)) * h z`. -/
theorem theorem_C_sharp {K r : ℝ} (hK : 1 ≤ K)
    (hr : r ∈ Set.Ioo ((K + 1) / (5 * K + 1)) 1) :
    ∃ (h g φ : ℂ → ℂ) (Ω' : Set ℂ),
      IsQuasiconformalHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1) Ω' ∧
        DifferentiableOn ℂ h (Metric.ball 0 1) ∧ DifferentiableOn ℂ g (Metric.ball 0 1) ∧
        g 0 = 0 ∧ IsSubordinate h φ ∧ DifferentiableOn ℂ φ (Metric.ball 0 1) ∧
        Set.InjOn φ (Metric.ball 0 1) ∧ Convex ℝ (φ '' Metric.ball 0 1) ∧
        Metric.infDist (φ 0) (frontier (φ '' Metric.ball 0 1)) < harmonicBohrSum h g r := by
  let k₀ : ℂ → ℂ := fun z ↦ z / (1 - z)
  let c : ℂ := (((K - 1) / (K + 1) : ℝ) : ℂ)
  let g : ℂ → ℂ := fun z ↦ c * k₀ z
  let F : ℂ → ℂ := fun z ↦ k₀ z + starRingEnd ℂ (g z)
  have hqc : IsQuasiconformalHarmonicOn K F (Metric.ball 0 1) (F '' Metric.ball 0 1) := by
    simpa only [mul_one] using isQuasiconformalHarmonicOn_add_conj_smul isOpen_ball
      differentiableOn_div_one_sub injOn_div_one_sub hK (lam := 1) norm_one
  have himg : k₀ '' Metric.ball 0 1 =
      maMindaConvexExtremal cayleyCaratheodoryKernel '' Metric.ball 0 1 :=
    Set.image_congr eqOn_maMindaConvexExtremal_cayley
  have hk0_conv : Convex ℝ (k₀ '' Metric.ball 0 1) := by
    rw [himg]
    have hmm := isMaMindaFunction_cayleyCaratheodoryKernel.isMaMindaConvex_maMindaConvexExtremal
    exact hmm.convex_image_ball isNormalizedCaratheodory_cayleyCaratheodoryKernel
  have hinf : Metric.infDist (k₀ 0) (frontier (k₀ '' Metric.ball 0 1)) = 1 / 2 := by
    have hk0_0 : k₀ 0 = maMindaConvexExtremal cayleyCaratheodoryKernel 0 := by
      rw [maMindaConvexExtremal_zero]; simp [k₀]
    rw [hk0_0, himg,
      isMaMindaFunction_cayleyCaratheodoryKernel.infDist_frontier_maMindaConvexExtremal,
      negOneExtremalLimit_convexExtremal]
  have hr0 : 0 < r := (div_pos (by linarith) (by linarith)).trans hr.1
  have hc_norm : ‖c‖ = (K - 1) / (K + 1) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (by linarith))]
  have hbohr_sum : harmonicBohrSum k₀ g r = (2 * K / (K + 1)) * (r / (1 - r)) := by
    rw [harmonicBohrSum_apply, bohrTailSum_const_mul one_pos differentiableOn_div_one_sub 1 r,
      hc_norm, bohrTailSum_div_one_sub hr0.le hr.2]
    have hK1 : K + 1 ≠ 0 := by linarith
    field_simp [hK1]; ring
  have hlt : 1 / 2 < (2 * K / (K + 1)) * (r / (1 - r)) := by
    have hgt : K + 1 < r * (5 * K + 1) := (div_lt_iff₀ (by linarith)).mp hr.1
    rw [div_mul_div_comm, lt_div_iff₀ (mul_pos (by linarith) (by linarith [hr.2]))]; linarith
  exact ⟨k₀, g, k₀, F '' Metric.ball 0 1, hqc, differentiableOn_div_one_sub,
    (differentiableOn_const c).mul differentiableOn_div_one_sub, by simp [g, k₀],
    IsSubordinate.refl k₀, differentiableOn_div_one_sub, injOn_div_one_sub, hk0_conv,
    by rw [hinf, hbohr_sum]; exact hlt⟩

end TheoremC

/-! ### Theorem D: Univalent $K$-quasiconformal harmonic Bohr inequality -/

section TheoremD

/-- Equation `(1 - r)^2 - 4r(1 + ((K - 1)/(K + 1)) * √(1 + r))` defining `r_u(k)`. -/
noncomputable def univalentHarBohrPoly (K r : ℝ) : ℝ :=
  (1 - r) ^ 2 - 4 * r * (1 + ((K - 1) / (K + 1)) * Real.sqrt (1 + r))

/-- Pointwise evaluation formula for `univalentHarBohrPoly`. -/
@[simp]
theorem univalentHarBohrPoly_apply (K r : ℝ) :
    univalentHarBohrPoly K r =
      (1 - r) ^ 2 - 4 * r * (1 + ((K - 1) / (K + 1)) * Real.sqrt (1 + r)) := by rfl

private lemma strictAntiOn_univalentHarBohrPoly {K : ℝ} (hK : 1 ≤ K) :
    StrictAntiOn (univalentHarBohrPoly K) (Set.Icc (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  let k : ℝ := (K - 1) / (K + 1)
  have hk0 : 0 ≤ k := div_nonneg (by linarith) (by linarith)
  have hsq : (1 - r₂) ^ 2 < (1 - r₁) ^ 2 := by nlinarith [hr₁.2, hr₂.2]
  have hsqrt : Real.sqrt (1 + r₁) ≤ Real.sqrt (1 + r₂) := Real.sqrt_le_sqrt (by linarith)
  have hfac_pos : 0 < 1 + k * Real.sqrt (1 + r₁) := by nlinarith [Real.sqrt_nonneg (1 + r₁)]
  have hmul := mul_le_mul_of_nonneg_left hsqrt hk0
  have h1 : 4 * r₁ * (1 + k * Real.sqrt (1 + r₁)) < 4 * r₂ * (1 + k * Real.sqrt (1 + r₁)) := by
    nlinarith
  have h2 : 4 * r₂ * (1 + k * Real.sqrt (1 + r₁)) ≤ 4 * r₂ * (1 + k * Real.sqrt (1 + r₂)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith [hr₁.1])
  simp only [univalentHarBohrPoly_apply]
  change (1 - r₂) ^ 2 - 4 * r₂ * (1 + k * Real.sqrt (1 + r₂)) <
    (1 - r₁) ^ 2 - 4 * r₁ * (1 + k * Real.sqrt (1 + r₁))
  linarith

private lemma existsUnique_univalentHarBohr_root {K : ℝ} (hK : 1 ≤ K) :
    ∃! r : ℝ, r ∈ Set.Ioo (0 : ℝ) 1 ∧ univalentHarBohrPoly K r = 0 := by
  have hcont : ContinuousOn (univalentHarBohrPoly K) (Set.Icc 0 1) :=
    (by fun_prop : Continuous fun r : ℝ ↦
      (1 - r) ^ 2 - 4 * r * (1 + ((K - 1) / (K + 1)) * Real.sqrt (1 + r))).continuousOn.congr
      fun r _ ↦ univalentHarBohrPoly_apply K r
  have h0 : univalentHarBohrPoly K 0 = 1 := by simp only [univalentHarBohrPoly_apply]; ring
  have h1 : univalentHarBohrPoly K 1 < 0 := by
    have hmul := mul_nonneg (div_nonneg (by linarith : 0 ≤ K - 1) (by linarith : 0 ≤ K + 1))
      (Real.sqrt_nonneg (1 + 1))
    simp only [univalentHarBohrPoly_apply]; linarith
  obtain ⟨r, hr_Icc, hr_eq⟩ := intermediate_value_Icc' zero_le_one hcont
    ⟨h1.le, by rw [h0]; norm_num⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hr_Icc.1 fun h ↦ by rw [← h, h0] at hr_eq; norm_num at hr_eq
  have hr_lt : r < 1 := lt_of_le_of_ne hr_Icc.2 fun h ↦ by rw [h] at hr_eq; linarith
  exact ⟨r, ⟨⟨hr_pos, hr_lt⟩, hr_eq⟩, fun r' ⟨hr'_mem, hr'_eq⟩ ↦
    (strictAntiOn_univalentHarBohrPoly hK).injOn ⟨hr'_mem.1.le, hr'_mem.2.le⟩ hr_Icc
      (hr'_eq.trans hr_eq.symm)⟩

/-- The univalent $K$-quasiconformal harmonic Bohr radius `r_u(k) ∈ (0, 1)` for `1 ≤ K`
(`0` for `K < 1`). -/
noncomputable def univalentHarBohrRadius (K : ℝ) : ℝ :=
  if h : 1 ≤ K then Classical.choose (existsUnique_univalentHarBohr_root h) else 0

/-- Specification of `univalentHarBohrRadius K` for `1 ≤ K`. -/
theorem univalentHarBohrRadius_spec {K : ℝ} (hK : 1 ≤ K) :
    univalentHarBohrRadius K ∈ Set.Ioo (0 : ℝ) 1 ∧
      univalentHarBohrPoly K (univalentHarBohrRadius K) = 0 := by
  have hspec := (Classical.choose_spec (existsUnique_univalentHarBohr_root hK)).1
  rw [univalentHarBohrRadius]; split_ifs; exact hspec

/-- Membership `univalentHarBohrRadius K ∈ (0, 1)` for `1 ≤ K`. -/
theorem univalentHarBohrRadius_mem_Ioo {K : ℝ} (hK : 1 ≤ K) :
    univalentHarBohrRadius K ∈ Set.Ioo (0 : ℝ) 1 := (univalentHarBohrRadius_spec hK).1

/-- Monotonicity equivalence on `[0, 1]` for `univalentHarBohrPoly K`:
`0 ≤ univalentHarBohrPoly K r ↔ r ≤ univalentHarBohrRadius K`. -/
theorem univalentHarBohrPoly_nonneg_iff {K r : ℝ} (hK : 1 ≤ K) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ univalentHarBohrPoly K r ↔ r ≤ univalentHarBohrRadius K := by
  obtain ⟨hmem, hroot⟩ := univalentHarBohrRadius_spec hK
  have hanti := strictAntiOn_univalentHarBohrPoly hK
  refine ⟨fun hnn ↦ by_contra fun hgt ↦ ?_, fun hle ↦ ?_⟩
  · push Not at hgt; linarith [hanti ⟨hmem.1.le, hmem.2.le⟩ hr hgt]
  · rcases eq_or_lt_of_le hle with rfl | hlt
    · exact hroot.symm.le
    · exact hroot.symm.le.trans (hanti hr ⟨hmem.1.le, hmem.2.le⟩ hlt).le

/-- Upper bound `univalentHarBohrRadius K ≤ 3 - 2 * √2` (`< 1 / 3`) for `1 ≤ K`. -/
theorem univalentHarBohrRadius_le_three_sub_two_sqrt_two {K : ℝ} (hK : 1 ≤ K) :
    univalentHarBohrRadius K ≤ 3 - 2 * Real.sqrt 2 ∧ univalentHarBohrRadius K < 1 / 3 := by
  let r₀ : ℝ := 3 - 2 * Real.sqrt 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt_gt : (8 / 3 : ℝ) < 2 * Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hrt_lt : 2 * Real.sqrt 2 < 3 := by nlinarith [Real.sqrt_nonneg 2]
  have hid : (1 - r₀) ^ 2 = 4 * r₀ := by dsimp only [r₀]; nlinarith [hsq2]
  have hpoly_le : univalentHarBohrPoly K r₀ ≤ 0 := by
    have hk0 : 0 ≤ (K - 1) / (K + 1) := div_nonneg (by linarith) (by linarith)
    simp only [univalentHarBohrPoly_apply]
    rw [hid]; nlinarith [Real.sqrt_nonneg (1 + r₀), mul_nonneg hk0 (Real.sqrt_nonneg (1 + r₀))]
  obtain ⟨hmem, hroot⟩ := univalentHarBohrRadius_spec hK
  have hle : univalentHarBohrRadius K ≤ r₀ := by
    by_contra hgt; push Not at hgt
    linarith [strictAntiOn_univalentHarBohrPoly hK ⟨by linarith, by linarith⟩ ⟨hmem.1.le, hmem.2.le⟩
      hgt]
  exact ⟨hle, hle.trans_lt (by linarith)⟩

/-- **Theorem D** (Liu–Ponnusamy 2019): if `f = h + conj g` is a sense-preserving
$K$-quasiconformal harmonic mapping on `Metric.ball 0 1` (locally univalent, harmonic, and
$|\omega_f| \le k < 1$), `h` is subordinate to an analytic univalent function `φ`, and
`r ∈ [0, univalentHarBohrRadius K]`, then
`harmonicBohrSum h g r ≤ Metric.infDist (φ 0) (frontier (φ '' Metric.ball 0 1))`. -/
theorem theorem_D {K r : ℝ} {h g φ : ℂ → ℂ}
    (hf : IsQuasiregularHarmonicOn K (fun z ↦ h z + starRingEnd ℂ (g z)) (Metric.ball 0 1))
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hsub : IsSubordinate h φ) (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : Set.InjOn φ (Metric.ball 0 1))
    (hr : r ∈ Set.Icc (0 : ℝ) (univalentHarBohrRadius K)) :
    harmonicBohrSum h g r ≤ Metric.infDist (φ 0) (frontier (φ '' Metric.ball 0 1)) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr0
  · simp only [harmonicBohrSum_apply, bohrTailSum_zero_right h (le_refl 1),
      bohrTailSum_zero_right g (le_refl 1), add_zero]
    exact Metric.infDist_nonneg
  have hK : 1 ≤ K := (isQuasiregularHarmonicOn_iff.mp hf).1
  have hr_lt3 : r < 1 / 3 := hr.2.trans_lt (univalentHarBohrRadius_le_three_sub_two_sqrt_two hK).2
  have hr1 : r < 1 := hr_lt3.trans (by norm_num)
  obtain ⟨hS_norm, hd0⟩ := isSchlicht_affineNormalize_of_injOn hφ hφ_inj
  have hs_geom : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) (r / (1 - r) ^ 2) := by
    have hs1 : HasSum (fun n : ℕ ↦ (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_of_nonneg hr.1]; exact hr1)
    have h0 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) * r ^ n) 1).mpr hs1
    simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero] using h0
  have htail_db : bohrTailSum (affineNormalize φ) 1 r ≤ r / (1 - r) ^ 2 := by
    rw [bohrTailSum_apply, ← hs_geom.tsum_eq]
    refine (summable_bohrTailSum_of_ball hS_norm.differentiableOn 1 hr.1 hr1).tsum_le_tsum
      (fun n ↦ ?_) hs_geom.summable
    have hdb := norm_iteratedDeriv_zero_div_factorial_le_of_isSchlicht hS_norm (n := n + 1)
      (by omega)
    rw [← taylorCoeffZero_def] at hdb
    exact mul_le_mul_of_nonneg_right hdb (pow_nonneg hr.1 (n + 1))
  have hrad : (2 * K / (K + 1)) * (r / (1 - r) ^ 2) ≤ 1 / 4 := by
    have hpoly := (univalentHarBohrPoly_nonneg_iff hK ⟨hr.1, hr1.le⟩).mpr hr.2
    have hsqrt : 1 ≤ Real.sqrt (1 + r) := Real.one_le_sqrt.mpr (by linarith)
    have hk0 : 0 ≤ (K - 1) / (K + 1) := div_nonneg (by linarith) (by linarith)
    have hk_eq : 2 * K / (K + 1) = 1 + (K - 1) / (K + 1) := by
      field_simp [(by linarith : K + 1 ≠ 0)]; ring
    have hk_le : 2 * K / (K + 1) ≤ 1 + (K - 1) / (K + 1) * Real.sqrt (1 + r) := by
      rw [hk_eq]; nlinarith
    have h4r : 4 * r * (2 * K / (K + 1)) ≤ (1 - r) ^ 2 := by
      simp only [univalentHarBohrPoly_apply] at hpoly; nlinarith
    rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos (by linarith))]; linarith
  have hkoebe : 1 / 4 ≤ Metric.infDist 0 (frontier (affineNormalize φ '' Metric.ball 0 1)) := by
    have hk := quarter_le_koebeRadius_of_isSchlicht hS_norm
    have h0_mem : (0 : ℂ) ∈ affineNormalize φ '' Metric.ball 0 1 :=
      ⟨0, mem_ball_self one_pos, affineNormalize_zero φ⟩
    rwa [koebeRadius_def, ← EuclideanGeometry.infDist_frontier_eq_infDist_compl h0_mem] at hk
  exact harmonicBohrSum_le_of_normalized_bound hf hh hg hsub hφ hd0 ⟨hr.1, hr_lt3.le⟩
    ((mul_le_mul_of_nonneg_left htail_db (div_nonneg (by linarith) (by linarith))).trans
      (hrad.trans hkoebe))

end TheoremD

end Papers.arxiv_2508_00012
