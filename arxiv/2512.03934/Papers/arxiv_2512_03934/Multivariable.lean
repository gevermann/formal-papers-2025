/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thi Van Hang, Felipe Lara, Nguyen
   Dong Yen, "Discontinuous Strongly Quasiconvex Functions", arXiv:2512.03934,
   https://arxiv.org/abs/2512.03934. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2512_03934.Preliminaries

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Section 4: Multivariable Strongly Quasiconvex Functions

Formalization of Section 4 of Hang, Lara, and Yen (*Discontinuous Strongly
Quasiconvex Functions*, `arXiv:2512.03934`) on $\mathbb{R}^n$ (`n ≥ 2`): dense/codense sphere
partition (`sphereRationalPart`), boundary-jump (`bdJumpFun`), point-drop (`pointDropFun`),
sphere-jump (`sphereJumpLsc`, `sphereJumpUsc`, `sphereJumpMixed`), bounded-domain `+\infty`
extensions (`rem4_4`), and affine invariance (`minModulus`, `prop4`).

## Main declarations

- `sphereRationalPart`, `sphere_subset_closure_sphereRationalPart`,
  `sphere_subset_closure_sphereIrrationalPart`, `sphere_inter_open_infinite`, `sphere_infinite`.
- `bdJumpFun`, `bdJumpFun_sq_strongQuasiconvexOn`, `bdJumpFun_sq_continuousOn_interior`,
  `bdJumpFun_sq_not_continuousWithinAt`, `not_upperSemicontinuousOn_bdJumpFun`, `thm1`.
- `pointDropFun`, `pointDropFun_properties`,
  `pointDropFun_not_sqc_without_f0_sqc`, `pointDropFun_not_sqc_when_only_f_has_min`, `thm2`.
- `sphereJumpLsc`, `sphereJumpUsc`, `sphereJumpMixed`, `thm3`, `rem4_2`, `thm4`,
  `remark_after_thm4`, `rem4_4_g1`, `rem4_4_g2`, `rem4_4_g3`, `rem4_4`.
- `affineConj`, `affineImageSet`, `minModulus`, `minModulus_pos`, `minModulus_mul_norm_le`,
  `prop4_pos_dim`, `prop4`.

## Source correspondence

Anchored to `SQC_functions_arXiv.tex`, Section 4: Theorem 4.1 (`thm1`),
Theorem 4.2 (`thm2`), Remark 4.1 after Theorem 4.2 (`pointDropFun_properties`),
Theorem 4.3 (`thm3`), Remark 4.2 (`rem4_2`), Theorem 4.4 (`thm4`), Remark 4.3 after
Theorem 4.4 (`remark_after_thm4`), Remark 4.4 (`rem4_4`), and Proposition 4.1 (`prop4`).
See `README.md` (`## Formalization Notes`) for notes on the proof of Theorem 4.1 and Remark 4.1.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2512_03934

/-! ### Private General Helpers -/

private lemma strongQuasiconvexOn_ineq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {γ : ℝ} {f : E → ℝ} (hf : StrongQuasiconvexOn s γ f)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    f (x + t • (y - x)) ≤ max (f x) (f y) - γ / 2 * t * (1 - t) * ‖y - x‖ ^ 2 :=
  (strongQuasiconvexOn_iff.mp hf).2 hx hy ht0 ht1

private lemma strongQuasiconvexOn_on_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C S : Set E} {γ : ℝ} {f : E → ℝ} (hC : Convex ℝ C) (hCS : C ⊆ S)
    (hf : StrongQuasiconvexOn S γ f) : StrongQuasiconvexOn C γ f :=
  strongQuasiconvexOn_iff.mpr
    ⟨hC, fun _ hx _ hy _ ht0 ht1 ↦ strongQuasiconvexOn_ineq hf (hCS hx) (hCS hy) ht0 ht1⟩

private lemma nontrivial_euclidean (n : ℕ) (hn : 1 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn⟩) h; simp at this⟩⟩

private lemma strict_convex_comb_norm_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ρ : ℝ} (hρ : 0 < ρ) {x y : E} (hxy : x ≠ y)
    (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ‖(1 - t) • x + t • y‖ < ρ := by
  have hid := norm_sq_convex_comb_eq x y t
  have hxsq : ‖x‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [norm_nonneg x]
  have hysq : ‖y‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [norm_nonneg y]
  have hdrop : 0 < (1 - t) * t * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos (sub_pos.mpr ht1) ht0) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
  have hcomb : (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 ≤ ρ ^ 2 := by
    calc (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 ≤ (1 - t) * ρ ^ 2 + t * ρ ^ 2 := by gcongr
      _ = ρ ^ 2 := by ring
  nlinarith [norm_nonneg ((1 - t) • x + t • y)]

private lemma lowerSemicontinuousAt_of_ge_le {E : Type*} [TopologicalSpace E]
    {f f₀ : E → ℝ} {z : E} (hf₀ : ContinuousAt f₀ z) (hge : ∀ y, f₀ y ≤ f y)
    (hz : f z = f₀ z) : LowerSemicontinuousAt f z := by
  intro v hv; rw [hz] at hv
  filter_upwards [hf₀.eventually (lt_mem_nhds hv)] with y hy; exact hy.trans_le (hge y)

private lemma upperSemicontinuousAt_of_le_add {E : Type*} [TopologicalSpace E]
    {f f₀ : E → ℝ} {β : ℝ} {z : E} (hf₀ : ContinuousAt f₀ z)
    (hle : ∀ y, f y ≤ f₀ y + β) (hz : f z = f₀ z + β) : UpperSemicontinuousAt f z := by
  intro v hv; rw [hz] at hv
  filter_upwards [(hf₀.add continuousAt_const).eventually (gt_mem_nhds hv)] with y hy
  exact (hle y).trans_lt hy

private lemma sq_norm_mono {E : Type*} [SeminormedAddCommGroup E]
    {x y : E} (hxy : ‖x‖ ≤ ‖y‖) : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [norm_nonneg x, norm_nonneg y]

private lemma mem_closedBall0_iff {E : Type*} [SeminormedAddCommGroup E] {x : E} {ρ : ℝ} :
    x ∈ Metric.closedBall (0 : E) ρ ↔ ‖x‖ ≤ ρ := by simp

private lemma mem_ball0_iff {E : Type*} [SeminormedAddCommGroup E] {x : E} {ρ : ℝ} :
    x ∈ Metric.ball (0 : E) ρ ↔ ‖x‖ < ρ := by simp

private lemma mem_sphere0_iff {E : Type*} [SeminormedAddCommGroup E] {x : E} {ρ : ℝ} :
    x ∈ Metric.sphere (0 : E) ρ ↔ ‖x‖ = ρ := by simp

/-! ### 1. Dense / Codense Rational-First-Coordinate Partition of the Sphere -/

section SpherePartition

/-- Subset of `Metric.sphere 0 ρ` in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) with rational zeroth
coordinate. -/
def sphereRationalPart (n : ℕ) (hn : 1 ≤ n) (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ | ∃ q : ℚ, x ⟨0, hn⟩ = (q : ℝ)}

/-- Definitional unfolding of `sphereRationalPart`. -/
theorem sphereRationalPart_def (n : ℕ) (hn : 1 ≤ n) (ρ : ℝ) :
    sphereRationalPart n hn ρ =
      {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ | ∃ q : ℚ, x ⟨0, hn⟩ = (q : ℝ)} := rfl

/-- Membership characterization for `sphereRationalPart`. -/
@[simp, grind =]
theorem mem_sphereRationalPart_iff {n : ℕ} {hn : 1 ≤ n} {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sphereRationalPart n hn ρ ↔
      x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ ∧ ∃ q : ℚ, x ⟨0, hn⟩ = (q : ℝ) := Iff.rfl

/-- `sphereRationalPart n hn ρ` is a subset of `Metric.sphere 0 ρ`. -/
theorem sphereRationalPart_subset_sphere (n : ℕ) (hn : 1 ≤ n) (ρ : ℝ) :
    sphereRationalPart n hn ρ ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ := fun _ hx ↦ hx.1

private lemma euclidean_norm_sq_split {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i₀ : Fin n) :
    ‖x‖ ^ 2 = (x i₀) ^ 2 + ∑ i ∈ Finset.univ.erase i₀, (x i) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]
  rw [Finset.add_sum_erase Finset.univ (fun i ↦ (x i) ^ 2) (Finset.mem_univ i₀)]

private lemma sum_erase_eq_single {n : ℕ} {i₀ i₁ : Fin n} (h01 : i₀ ≠ i₁) (f : Fin n → ℝ)
    (hf : ∀ i, i ≠ i₀ → i ≠ i₁ → f i = 0) :
    ∑ i ∈ Finset.univ.erase i₀, f i = f i₁ :=
  Finset.sum_eq_single i₁ (fun i hi hne ↦ hf i (Finset.mem_erase.mp hi).1 hne)
    fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩) hnot

private lemma sum_erase_sq_mul {n : ℕ} (i₀ : Fin n) (c : ℝ) (g : Fin n → ℝ) :
    ∑ i ∈ Finset.univ.erase i₀, (c * g i) ^ 2 = c ^ 2 * ∑ i ∈ Finset.univ.erase i₀, (g i) ^ 2 := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sphere_subset_closure_of_dense_first_coord {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {P : ℝ → Prop} (hP : ∀ ⦃a b : ℝ⦄, a < b → ∃ r, a < r ∧ r < b ∧ P r) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆
      closure {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ | P (x ⟨0, by omega⟩)} := by
  intro z hz; rw [Metric.mem_closure_iff]; intro ε hε; rw [mem_sphere0_iff] at hz
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
  let S : ℝ := ∑ i ∈ Finset.univ.erase i₀, (z i) ^ 2
  have hsum : (z i₀) ^ 2 + S = ρ ^ 2 := by rw [← euclidean_norm_sq_split z i₀, hz]
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
  · have hzi : ∀ i : Fin n, i ≠ i₀ → z i = 0 := fun i hi ↦ sq_eq_zero_iff.mp <| le_antisymm
      ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (z j))
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)).trans hS0.symm.le) (sq_nonneg _)
    have hzi₀_sq : (z i₀) ^ 2 = ρ ^ 2 := by linarith
    let δ := min ρ (ε ^ 2 / (4 * ρ)); have hδ : 0 < δ := lt_min hρ (by positivity)
    obtain ⟨r, hr_gt, hr_lt, hr_close, hPr⟩ : ∃ r, -ρ < r ∧ r < ρ ∧ |z i₀ - r| < δ ∧ P r := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzi₀_sq with hpos | hneg
      · obtain ⟨r, hr1, hr2, hPr⟩ := hP (sub_lt_self ρ hδ)
        exact ⟨r, by linarith [min_le_left ρ (ε ^ 2 / (4 * ρ))], hr2,
          by rw [hpos, abs_of_pos (sub_pos.mpr hr2)]; linarith, hPr⟩
      · obtain ⟨r, hr1, hr2, hPr⟩ := hP (lt_add_of_pos_right (-ρ) hδ)
        exact ⟨r, hr1, by linarith [min_le_left ρ (ε ^ 2 / (4 * ρ))],
          by rw [hneg, abs_of_neg (by linarith)]; linarith, hPr⟩
    have hrad : 0 < ρ ^ 2 - r ^ 2 := by nlinarith
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
      if i = i₀ then r else if i = i₁ then Real.sqrt (ρ ^ 2 - r ^ 2) else 0
    have hx₀ : x i₀ = r := by simp [x]
    have hx₁ : x i₁ = Real.sqrt (ρ ^ 2 - r ^ 2) := by simp [x, hi₀₁.symm]
    have hxi : ∀ i, i ≠ i₀ → i ≠ i₁ → x i = 0 := fun i h0 h1 ↦ by simp [x, h0, h1]
    refine ⟨x, ⟨mem_sphere0_iff.mpr (by
      have hnorm : ‖x‖ ^ 2 = ρ ^ 2 := by
        rw [euclidean_norm_sq_split x i₀, sum_erase_eq_single hi₀₁ _ fun i h0 h1 ↦ by
          rw [hxi i h0 h1]; norm_num, hx₀, hx₁, Real.sq_sqrt hrad.le]; ring
      nlinarith [norm_nonneg x]), by rw [show x ⟨0, by omega⟩ = r from hx₀]; exact hPr⟩, ?_⟩
    have hdist_sq : dist z x ^ 2 = 2 * z i₀ * (z i₀ - r) := by
      rw [dist_eq_norm, euclidean_norm_sq_split (z - x) i₀,
        sum_erase_eq_single hi₀₁ _ fun i h0 h1 ↦ by
          change (z i - x i) ^ 2 = 0; rw [hzi i h0, hxi i h0 h1]; norm_num]
      change (z i₀ - x i₀) ^ 2 + (z i₁ - x i₁) ^ 2 = _
      rw [hx₀, hzi i₁ hi₀₁.symm, hx₁, zero_sub, neg_sq, Real.sq_sqrt hrad.le]; nlinarith
    have habs_z : |z i₀| = ρ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzi₀_sq with h | h <;> simp [h, abs_of_pos hρ]
    have h1 : 2 * z i₀ * (z i₀ - r) ≤ 2 * ρ * |z i₀ - r| := by
      calc 2 * z i₀ * (z i₀ - r) ≤ |2 * z i₀ * (z i₀ - r)| := le_abs_self _
        _ = 2 * ρ * |z i₀ - r| := by simp [abs_mul, habs_z]
    have h2 : |z i₀ - r| < ε ^ 2 / (4 * ρ) := lt_of_lt_of_le hr_close (min_le_right _ _)
    have h3 : 2 * ρ * |z i₀ - r| < ε ^ 2 / 2 := by
      nlinarith [show 2 * ρ * (ε ^ 2 / (4 * ρ)) = ε ^ 2 / 2 by field_simp; norm_num]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by linarith [sq_pos_of_pos hε])
  · have hzi₀ : -ρ < z i₀ ∧ z i₀ < ρ := by
      rw [← abs_lt, ← abs_of_pos hρ]
      exact sq_lt_sq.mp (by simpa [sq_abs] using show (z i₀) ^ 2 < ρ ^ 2 by linarith)
    let K := 1 + 4 * ρ ^ 2 / S; have hK : 0 < K := by positivity
    let δ := min (min (ρ - z i₀) (z i₀ + ρ)) (ε / (2 * Real.sqrt K))
    have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by positivity)
    obtain ⟨r, hr_lo, hr_hi, hPr⟩ := hP (by linarith : z i₀ - δ < z i₀ + δ)
    have hδ1 : δ ≤ ρ - z i₀ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ2 : δ ≤ z i₀ + ρ := (min_le_left _ _).trans (min_le_right _ _)
    have hrad : 0 < ρ ^ 2 - r ^ 2 := by nlinarith
    let lam := Real.sqrt (ρ ^ 2 - r ^ 2) / Real.sqrt S
    have hlam_sq : lam ^ 2 = (ρ ^ 2 - r ^ 2) / S := by
      dsimp [lam]; rw [div_pow, Real.sq_sqrt hrad.le, Real.sq_sqrt hS_pos.le]
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if i = i₀ then r else lam * z i
    have hx₀ : x i₀ = r := by simp [x]
    have hxi : ∀ i, i ≠ i₀ → x i = lam * z i := fun i hi ↦ by simp [x, hi]
    refine ⟨x, ⟨mem_sphere0_iff.mpr (by
      have hrest : ∑ i ∈ Finset.univ.erase i₀, (x i) ^ 2 = lam ^ 2 * S := by
        rw [← sum_erase_sq_mul i₀ lam z]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [hxi i (Finset.mem_erase.mp hi).1]
      have hx_sq : ‖x‖ ^ 2 = ρ ^ 2 := by
        rw [euclidean_norm_sq_split x i₀, hrest, hx₀, hlam_sq]; have := hS_pos.ne'; field_simp; ring
      nlinarith [norm_nonneg x]), by rw [show x ⟨0, by omega⟩ = r from hx₀]; exact hPr⟩, ?_⟩
    have hrest : ∑ i ∈ Finset.univ.erase i₀, ((z - x) i) ^ 2 = (1 - lam) ^ 2 * S := by
      rw [← sum_erase_sq_mul i₀ (1 - lam) z]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      change (z i - x i) ^ 2 = _; rw [hxi i (Finset.mem_erase.mp hi).1]; ring
    have hdist_sq : dist z x ^ 2 = (r - z i₀) ^ 2 + (1 - lam) ^ 2 * S := by
      rw [dist_eq_norm, euclidean_norm_sq_split (z - x) i₀, hrest]
      change (z i₀ - x i₀) ^ 2 + _ = _; rw [hx₀]; ring
    have hlam_alg : (1 - lam) ^ 2 ≤ (1 - lam ^ 2) ^ 2 := by
      have : 0 ≤ lam := by positivity
      nlinarith [show 0 ≤ (1 - lam) ^ 2 * (lam * (lam + 2)) by positivity]
    have hterm2 : (1 - lam) ^ 2 * S ≤ (r - z i₀) ^ 2 * (4 * ρ ^ 2 / S) := by
      have hdiff : 1 - lam ^ 2 = (r ^ 2 - (z i₀) ^ 2) / S := by
        have := hS_pos.ne'; rw [hlam_sq]; field_simp; linarith
      have hsum_sq : (r + z i₀) ^ 2 ≤ 4 * ρ ^ 2 := by nlinarith
      calc (1 - lam) ^ 2 * S ≤ (1 - lam ^ 2) ^ 2 * S := mul_le_mul_of_nonneg_right hlam_alg hS_nn
        _ = (r - z i₀) ^ 2 * (r + z i₀) ^ 2 / S := by
          have := hS_pos.ne'; rw [hdiff]; field_simp; ring
        _ ≤ (r - z i₀) ^ 2 * (4 * ρ ^ 2) / S := by gcongr
        _ = (r - z i₀) ^ 2 * (4 * ρ ^ 2 / S) := by ring
    have hr_diff : (r - z i₀) ^ 2 < δ ^ 2 := by
      rw [← sq_abs (r - z i₀)]
      exact sq_lt_sq' (by linarith [abs_nonneg (r - z i₀)]) (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hδ_sq : δ ^ 2 * K ≤ ε ^ 2 / 4 := by
      calc δ ^ 2 * K ≤ (ε / (2 * Real.sqrt K)) ^ 2 * K :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le (min_le_right _ _) 2) hK.le
        _ = ε ^ 2 / 4 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hK.le]; have := hK.ne'; field_simp; ring
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by
      nlinarith [show (r - z i₀) ^ 2 * K = (r - z i₀) ^ 2 + (r - z i₀) ^ 2 * (4 * ρ ^ 2 / S) by
        dsimp [K]; ring, mul_lt_mul_of_pos_right hr_diff hK, sq_pos_of_pos hε])

/-- In dimension `n ≥ 2`, `sphereRationalPart n _ ρ` is dense in `Metric.sphere 0 ρ`. -/
theorem sphere_subset_closure_sphereRationalPart (n : ℕ) (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆
      closure (sphereRationalPart n (by omega) ρ) := by
  rw [sphereRationalPart_def]
  refine sphere_subset_closure_of_dense_first_coord (P := fun r ↦ ∃ q : ℚ, r = (q : ℝ))
    hn hρ fun a b hab ↦ ?_
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab; exact ⟨(q : ℝ), hqa, hqb, ⟨q, rfl⟩⟩

/-- In dimension `n ≥ 2`, `Metric.sphere 0 ρ \ sphereRationalPart n _ ρ` is dense in
`Metric.sphere 0 ρ`. -/
theorem sphere_subset_closure_sphereIrrationalPart (n : ℕ) (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ ⊆
      closure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ \
        sphereRationalPart n (by omega) ρ) := by
  have hsub : {x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ |
      Irrational (x ⟨0, by omega⟩)} ⊆
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ \ sphereRationalPart n (by omega) ρ :=
    fun _ ⟨hx_sph, hx_irr⟩ ↦ ⟨hx_sph, fun ⟨_, q, hq⟩ ↦ hx_irr.ne_rat q hq⟩
  refine (sphere_subset_closure_of_dense_first_coord hn hρ fun a b hab ↦ ?_).trans
    (closure_mono hsub)
  obtain ⟨r, hr_irr, har, hrb⟩ := exists_irrational_btwn hab; exact ⟨r, har, hrb, hr_irr⟩

private lemma infinite_inter_open_of_disjoint_dense {E : Type*} [TopologicalSpace E] [T1Space E]
    {M S₁ S₂ U : Set E} (hS₂ : S₂ ⊆ M) (hdisj : Disjoint S₁ S₂)
    (hd₁ : M ⊆ closure S₁) (hd₂ : M ⊆ closure S₂) (hU : IsOpen U) (hne : (M ∩ U).Nonempty) :
    (S₁ ∩ U).Infinite := by
  intro hfin; obtain ⟨z, hzM, hzU⟩ := hne
  have hw : ∃ w ∈ M ∩ U, w ∉ S₁ := by
    by_cases hz₁ : z ∈ S₁
    · obtain ⟨w, hwU, hwS₂⟩ := mem_closure_iff.mp (hd₂ hzM) U hU hzU
      exact ⟨w, ⟨hS₂ hwS₂, hwU⟩, fun hwS₁ ↦ hdisj.le_bot ⟨hwS₁, hwS₂⟩⟩
    · exact ⟨z, ⟨hzM, hzU⟩, hz₁⟩
  obtain ⟨w, ⟨hwM, hwU⟩, hwS₁⟩ := hw
  obtain ⟨y, hyU', hyS₁⟩ := mem_closure_iff.mp (hd₁ hwM) _ (hU.sdiff hfin.isClosed)
    ⟨hwU, fun h ↦ hwS₁ h.1⟩
  exact hyU'.2 ⟨hyS₁, hyU'.1⟩

/-- Every open set meeting `Metric.sphere 0 ρ` (`n ≥ 2`, `0 < ρ`) meets both
`sphereRationalPart n _ ρ` and its sphere complement in infinitely many points. -/
theorem sphere_inter_open_infinite (n : ℕ) (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ ∩ U).Nonempty) :
    (sphereRationalPart n (by omega) ρ ∩ U).Infinite ∧
      ((Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ \
        sphereRationalPart n (by omega) ρ) ∩ U).Infinite :=
  ⟨infinite_inter_open_of_disjoint_dense Set.sdiff_subset disjoint_sdiff_self_right
      (sphere_subset_closure_sphereRationalPart n hn hρ)
      (sphere_subset_closure_sphereIrrationalPart n hn hρ) hU hne,
    infinite_inter_open_of_disjoint_dense (sphereRationalPart_subset_sphere n (by omega) ρ)
      disjoint_sdiff_self_left (sphere_subset_closure_sphereIrrationalPart n hn hρ)
      (sphere_subset_closure_sphereRationalPart n hn hρ) hU hne⟩

private lemma sphere_inter_univ_nonempty (n : ℕ) (hn : 1 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ ∩ Set.univ).Nonempty :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ ρ,
    mem_sphere0_iff.mpr (by rw [PiLp.norm_single, Real.norm_of_nonneg hρ.le]), Set.mem_univ _⟩

/-- In dimension `n ≥ 2` and radius `ρ > 0`, `sphereRationalPart n _ ρ` is infinite. -/
theorem sphereRationalPart_infinite (n : ℕ) (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    (sphereRationalPart n (by omega) ρ).Infinite := by
  simpa using (sphere_inter_open_infinite n hn hρ isOpen_univ
    (sphere_inter_univ_nonempty n (by omega) hρ)).1

/-- In dimension `n ≥ 2` and radius `ρ > 0`, `Metric.sphere 0 ρ \ sphereRationalPart n _ ρ` is
infinite. -/
theorem sphereIrrationalPart_infinite (n : ℕ) (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ \
      sphereRationalPart n (by omega) ρ).Infinite := by
  simpa using (sphere_inter_open_infinite n hn hρ isOpen_univ
    (sphere_inter_univ_nonempty n (by omega) hρ)).2

/-- In dimension `n ≥ 2` and radius `ρ > 0`, `Metric.sphere 0 ρ` is infinite. -/
theorem sphere_infinite (n : ℕ) (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) ρ).Infinite :=
  (sphereRationalPart_infinite n hn hρ).mono (sphereRationalPart_subset_sphere n (by omega) ρ)

end SpherePartition

/-! ### 2. Boundary Discontinuities on the Closed Unit Ball -/

section BoundaryJump

/-- Raise `f₀ : E → ℝ` by `α` on `A : Set E` and leave it unchanged outside `A`. -/
noncomputable def bdJumpFun {E : Type*} (f₀ : E → ℝ) (A : Set E) (α : ℝ) (x : E) : ℝ := by
  classical exact if x ∈ A then f₀ x + α else f₀ x

/-- Definitional unfolding of `bdJumpFun`. -/
theorem bdJumpFun_def {E : Type*} (f₀ : E → ℝ) (A : Set E) (α : ℝ) (x : E) :
    bdJumpFun f₀ A α x = (by classical exact if x ∈ A then f₀ x + α else f₀ x) := rfl

/-- Evaluation of `bdJumpFun` at a point of `A`. -/
@[simp, grind =] theorem bdJumpFun_of_mem {E : Type*} {f₀ : E → ℝ} {A : Set E} {α : ℝ}
    {x : E} (hx : x ∈ A) : bdJumpFun f₀ A α x = f₀ x + α := by
  classical simp [bdJumpFun_def, hx]

/-- Evaluation of `bdJumpFun` outside `A`. -/
@[simp, grind =] theorem bdJumpFun_of_notMem {E : Type*} {f₀ : E → ℝ} {A : Set E} {α : ℝ}
    {x : E} (hx : x ∉ A) : bdJumpFun f₀ A α x = f₀ x := by
  classical simp [bdJumpFun_def, hx]

private lemma le_bdJumpFun {E : Type*} {f₀ : E → ℝ} {A : Set E} {α : ℝ} (hα : 0 ≤ α) (x : E) :
    f₀ x ≤ bdJumpFun f₀ A α x := by by_cases hx : x ∈ A <;> simp [hx, hα]

private lemma bdJumpFun_le_add {E : Type*} {f₀ : E → ℝ} {A : Set E} {α : ℝ} (hα : 0 ≤ α) (x : E) :
    bdJumpFun f₀ A α x ≤ f₀ x + α := by by_cases hx : x ∈ A <;> simp [hx, hα]

/-- Raising `x ↦ ‖x‖ ^ 2` by `α ≥ 0` on `A ⊆ frontier (Metric.closedBall 0 1)` preserves
`2`-strong quasiconvexity on `Metric.closedBall 0 1`. -/
theorem bdJumpFun_sq_strongQuasiconvexOn {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    {α : ℝ} (hα : 0 ≤ α) :
    StrongQuasiconvexOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) 2
      (bdJumpFun (fun x ↦ ‖x‖ ^ 2) A α) := by
  rw [strongQuasiconvexOn_iff]; refine ⟨convex_closedBall 0 1, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  by_cases hxy : x = y; · subst hxy; simp
  rcases eq_or_lt_of_le ht0 with rfl | ht0_pos; · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1_lt; · simp
  have hz_int :
      x + t • (y - x) ∈ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero, mem_ball0_iff,
      show x + t • (y - x) = (1 - t) • x + t • y by module]
    exact strict_convex_comb_norm_lt zero_lt_one hxy (mem_closedBall0_iff.mp hx)
      (mem_closedBall0_iff.mp hy) ht0_pos ht1_lt
  rw [bdJumpFun_of_notMem (fun hmem ↦ (hA hmem).2 hz_int)]
  linarith [strongQuasiconvexOn_ineq (ex1_strongQuasiconvexOn n) (Set.mem_univ x)
    (Set.mem_univ y) ht0 ht1, max_le_max (le_bdJumpFun (f₀ := fun v ↦ ‖v‖ ^ 2) (A := A) hα x)
      (le_bdJumpFun (f₀ := fun v ↦ ‖v‖ ^ 2) (A := A) hα y)]

/-- `bdJumpFun (fun x ↦ ‖x‖ ^ 2) A α` is continuous on `interior (Metric.closedBall 0 1)` when
`A ⊆ frontier (Metric.closedBall 0 1)`. -/
theorem bdJumpFun_sq_continuousOn_interior {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) (α : ℝ) :
    ContinuousOn (bdJumpFun (fun x ↦ ‖x‖ ^ 2) A α)
      (interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
  (by fun_prop : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
    (interior (Metric.closedBall 0 1))).congr
    fun _ hx ↦ bdJumpFun_of_notMem (fun hmem ↦ (hA hmem).2 hx)

/-- For `α ≥ 0` and `x ∉ A`, `bdJumpFun (fun x ↦ ‖x‖ ^ 2) A α` is lower semicontinuous within
`Metric.closedBall 0 1` at `x`. -/
theorem bdJumpFun_sq_lowerSemicontinuousWithinAt {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ} (hα : 0 ≤ α) {x : EuclideanSpace ℝ (Fin n)} (hx_not : x ∉ A) :
    LowerSemicontinuousWithinAt (bdJumpFun (fun x ↦ ‖x‖ ^ 2) A α)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) x :=
  (lowerSemicontinuousAt_of_ge_le (by fun_prop) (le_bdJumpFun hα)
    (bdJumpFun_of_notMem hx_not)).lowerSemicontinuousWithinAt _

/-- For `α ≥ 0` and `x ∈ A`, `bdJumpFun (fun x ↦ ‖x‖ ^ 2) A α` is upper semicontinuous within
`Metric.closedBall 0 1` at `x`. -/
theorem bdJumpFun_sq_upperSemicontinuousWithinAt {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ} (hα : 0 ≤ α) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ A) :
    UpperSemicontinuousWithinAt (bdJumpFun (fun x ↦ ‖x‖ ^ 2) A α)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) x :=
  (upperSemicontinuousAt_of_le_add (by fun_prop) (bdJumpFun_le_add hα)
    (bdJumpFun_of_mem hx)).upperSemicontinuousWithinAt _

private lemma norm_eq_one_of_mem_frontier_closedBall {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) : ‖x‖ = 1 :=
  mem_sphere0_iff.mp (frontier_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero ▸ hx)

/-- When `A ⊆ frontier C` (`C = Metric.closedBall 0 1`) is dense in `frontier C` and `α > 0`,
`bdJumpFun (fun x ↦ ‖x‖ ^ 2) A α` fails upper semicontinuity within `C` on `frontier C \ A`. -/
theorem bdJumpFun_sq_not_upperSemicontinuousWithinAt {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hdense : frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ⊆ closure A)
    {α : ℝ} (hα : 0 < α) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) \ A) :
    ¬ UpperSemicontinuousWithinAt (bdJumpFun (fun x ↦ ‖x‖ ^ 2) A α)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) x := by
  intro husc; have hx_norm := norm_eq_one_of_mem_frontier_closedBall hx.1
  have hev : ∀ᶠ y in 𝓝[Metric.closedBall 0 1] x,
      bdJumpFun (fun v ↦ ‖v‖ ^ 2) A α y < 1 + α / 2 := by
    apply husc (1 + α / 2); rw [bdJumpFun_of_notMem hx.2, hx_norm]; linarith
  obtain ⟨δ, hδ, hy⟩ := Metric.mem_nhdsWithin_iff.mp hev
  obtain ⟨y, hy_ball, hy_A⟩ := mem_closure_iff.mp (hdense hx.1) (Metric.ball x δ)
    Metric.isOpen_ball (Metric.mem_ball_self hδ)
  have hlt : bdJumpFun (fun v ↦ ‖v‖ ^ 2) A α y < 1 + α / 2 :=
    hy ⟨hy_ball, Metric.isClosed_closedBall.frontier_subset (hA hy_A)⟩
  rw [bdJumpFun_of_mem hy_A, norm_eq_one_of_mem_frontier_closedBall (hA hy_A)] at hlt; linarith

/-- When `A ⊆ frontier (Metric.closedBall 0 1)` and `α > 0`, `bdJumpFun (fun x ↦ ‖x‖ ^ 2) A α`
fails lower semicontinuity within `Metric.closedBall 0 1` at every point of `A`. -/
theorem bdJumpFun_sq_not_lowerSemicontinuousWithinAt {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    {α : ℝ} (hα : 0 < α) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ A) :
    ¬ LowerSemicontinuousWithinAt (bdJumpFun (fun x ↦ ‖x‖ ^ 2) A α)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) x := by
  intro hlsc; have hx_norm := norm_eq_one_of_mem_frontier_closedBall (hA hx)
  have hev : ∀ᶠ y in 𝓝[Metric.closedBall 0 1] x,
      1 + α / 2 < bdJumpFun (fun v ↦ ‖v‖ ^ 2) A α y := by
    apply hlsc (1 + α / 2); rw [bdJumpFun_of_mem hx, hx_norm]; linarith
  obtain ⟨δ, hδ, hy⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let t := min (1 / 2) (δ / 2); have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ)
  have ht_le : t ≤ 1 / 2 := min_le_left _ _; have ht_δ : t < δ := (min_le_right _ _).trans_lt
    (half_lt_self hδ)
  let y := (1 - t) • x
  have hy_norm : ‖y‖ = 1 - t := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hx_norm, mul_one]
  have hy_int : y ∈ interior (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero, mem_ball0_iff]; linarith
  have hlt : 1 + α / 2 < bdJumpFun (fun v ↦ ‖v‖ ^ 2) A α y :=
    hy ⟨by rw [Metric.mem_ball, dist_eq_norm, show y - x = (-t) • x by dsimp [y]; module,
      norm_smul, Real.norm_of_nonpos (by linarith), hx_norm]; linarith, interior_subset hy_int⟩
  rw [bdJumpFun_of_notMem (fun hmem ↦ (hA hmem).2 hy_int), hy_norm] at hlt; nlinarith

/-- When `A ⊆ frontier C` (`C = Metric.closedBall 0 1`) is dense in `frontier C` and `α > 0`,
`bdJumpFun (fun x ↦ ‖x‖ ^ 2) A α` fails continuity within `C` at every boundary point. -/
theorem bdJumpFun_sq_not_continuousWithinAt {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hdense : frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ⊆ closure A)
    {α : ℝ} (hα : 0 < α) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :
    ¬ ContinuousWithinAt (bdJumpFun (fun x ↦ ‖x‖ ^ 2) A α)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) x := fun hcont ↦ by
  by_cases hxA : x ∈ A
  · exact bdJumpFun_sq_not_lowerSemicontinuousWithinAt hA hα hxA hcont.lowerSemicontinuousWithinAt
  · exact bdJumpFun_sq_not_upperSemicontinuousWithinAt hA hdense hα ⟨hx, hxA⟩
      hcont.upperSemicontinuousWithinAt

/-- Counterexample showing `bdJumpFun (fun x ↦ ‖x‖ ^ 2) A α` is not upper semicontinuous on
`C = Metric.closedBall 0 1` when `α > 0`, `A ⊆ frontier C` is dense in `frontier C`, and
`(frontier C \ A).Nonempty`. -/
theorem not_upperSemicontinuousOn_bdJumpFun {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hdense : frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ⊆ closure A)
    (hne : (frontier (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) \ A).Nonempty)
    {α : ℝ} (hα : 0 < α) :
    ¬ UpperSemicontinuousOn (bdJumpFun (fun x ↦ ‖x‖ ^ 2) A α)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := fun husc ↦
  let ⟨x, hx⟩ := hne
  bdJumpFun_sq_not_upperSemicontinuousWithinAt hA hdense hα hx
    (husc x (Metric.isClosed_closedBall.frontier_subset hx.1))

/-- For every `n ≥ 2`, there exist a closed convex set `C ⊂ EuclideanSpace ℝ (Fin n)` with
nonempty interior and a strongly quasiconvex function on `C` continuous on `interior C` and
discontinuous within `C` at every point (hence infinitely many points) of `frontier C`. -/
theorem thm1 (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : Set (EuclideanSpace ℝ (Fin n)),
      IsClosed C ∧ Convex ℝ C ∧ (interior C).Nonempty ∧
      ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ∃ γ > 0,
        StrongQuasiconvexOn C γ f ∧ ContinuousOn f (interior C) ∧
        (∀ x ∈ frontier C, ¬ ContinuousWithinAt f C x) ∧
        (frontier C).Infinite ∧ {x ∈ frontier C | ¬ ContinuousWithinAt f C x}.Infinite := by
  let C : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1
  let A := sphereRationalPart n (by omega) 1
  have hfr : frontier C = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    frontier_closedBall (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero
  have hA : A ⊆ frontier C := hfr ▸ sphereRationalPart_subset_sphere n (by omega) 1
  have hnot : ∀ x ∈ frontier C,
      ¬ ContinuousWithinAt (bdJumpFun (fun x ↦ ‖x‖ ^ 2) A 1) C x := fun _ hx ↦
    bdJumpFun_sq_not_continuousWithinAt hA
      (hfr ▸ sphere_subset_closure_sphereRationalPart n hn zero_lt_one) zero_lt_one hx
  refine ⟨C, Metric.isClosed_closedBall, convex_closedBall 0 1,
    ⟨0, by rw [interior_closedBall 0 one_ne_zero, mem_ball0_iff, norm_zero]; exact zero_lt_one⟩,
    bdJumpFun (fun x ↦ ‖x‖ ^ 2) A 1, 2, by norm_num,
    bdJumpFun_sq_strongQuasiconvexOn hA zero_le_one, bdJumpFun_sq_continuousOn_interior hA 1,
    hnot, by rw [hfr]; exact sphere_infinite n hn zero_lt_one,
    by rw [Set.sep_eq_self_iff_mem_true.mpr hnot, hfr]; exact sphere_infinite n hn zero_lt_one⟩

end BoundaryJump

/-! ### 3. Single Interior Discontinuity in Higher Dimensions -/

section PointDrop

/-- Drop `f₀ : E → ℝ` at `c : E` by subtracting `α`, leaving all other values unchanged. -/
noncomputable def pointDropFun {E : Type*} (f₀ : E → ℝ) (c : E) (α : ℝ) (x : E) : ℝ := by
  classical exact if x = c then f₀ c - α else f₀ x

/-- Definitional unfolding of `pointDropFun`. -/
theorem pointDropFun_def {E : Type*} (f₀ : E → ℝ) (c : E) (α : ℝ) (x : E) :
    pointDropFun f₀ c α x = (by classical exact if x = c then f₀ c - α else f₀ x) := rfl

/-- Evaluation of `pointDropFun` at `c`. -/
@[simp, grind =] theorem pointDropFun_self {E : Type*} (f₀ : E → ℝ) (c : E) (α : ℝ) :
    pointDropFun f₀ c α c = f₀ c - α := by classical simp [pointDropFun_def]

/-- Evaluation of `pointDropFun` away from `c`. -/
@[simp, grind =] theorem pointDropFun_of_ne {E : Type*} {f₀ : E → ℝ} {c : E} {α : ℝ}
    {x : E} (hx : x ≠ c) : pointDropFun f₀ c α x = f₀ x := by
  classical simp [pointDropFun_def, hx]

private lemma ne_of_convex_comb_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x y : E} (hxy : x ≠ y) {t : ℝ} (ht0 : 0 < t) (hcomb : x + t • (y - x) = x) : False := by
  rcases smul_eq_zero.mp (by calc t • (y - x) = (x + t • (y - x)) - x := by module
      _ = 0 := by rw [hcomb, sub_self]) with htz | hyxz
  · exact ht0.ne' htz
  · exact hxy (sub_eq_zero.mp hyxz).symm

/-- Dropping a `γ`-strongly quasiconvex function `f₀` on `C` by `α ≥ 0` at a minimizer `c ∈ C`
of `f₀` preserves `γ`-strong quasiconvexity on `C`. -/
theorem pointDropFun_strongQuasiconvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f₀ : E → ℝ} {c : E} {α γ : ℝ} (hα : 0 ≤ α)
    (hsqc : StrongQuasiconvexOn C γ f₀) (hmin : IsMinOn f₀ C c) :
    StrongQuasiconvexOn C γ (pointDropFun f₀ c α) := by
  rw [strongQuasiconvexOn_iff]; refine ⟨hsqc.convex, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  by_cases hxy : x = y; · subst hxy; simp
  rcases eq_or_lt_of_le ht0 with rfl | ht0_pos; · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1_lt; · simp
  have hineq := strongQuasiconvexOn_ineq hsqc hx hy ht0 ht1
  by_cases hzc : x + t • (y - x) = c
  · have hxc : x ≠ c := fun h ↦ ne_of_convex_comb_eq hxy ht0_pos (by rwa [← h] at hzc)
    have hyc : y ≠ c := fun h ↦ ne_of_convex_comb_eq (Ne.symm hxy) (sub_pos.mpr ht1_lt)
      (by calc y + (1 - t) • (x - y) = x + t • (y - x) := by module
        _ = y := by rw [hzc, h])
    change pointDropFun f₀ c α (x + t • (y - x)) ≤ _
    rw [pointDropFun_of_ne hxc, pointDropFun_of_ne hyc, hzc, pointDropFun_self]
    rw [hzc] at hineq; linarith
  · change pointDropFun f₀ c α (x + t • (y - x)) ≤ _; rw [pointDropFun_of_ne hzc]
    have hmax : max (f₀ x) (f₀ y) ≤ max (pointDropFun f₀ c α x) (pointDropFun f₀ c α y) := by
      by_cases hxc : x = c
      · subst hxc; rw [pointDropFun_of_ne (Ne.symm hxy), max_eq_right (hmin hy)]
        exact le_max_right _ _
      · by_cases hyc : y = c
        · subst hyc; rw [pointDropFun_of_ne hxc, max_eq_left (hmin hx)]; exact le_max_left _ _
        · rw [pointDropFun_of_ne hxc, pointDropFun_of_ne hyc]
    linarith

/-- If `f₀` is continuous on `C`, then `pointDropFun f₀ c α` is continuous on `C \ {c}`. -/
theorem pointDropFun_continuousOn {E : Type*} [NormedAddCommGroup E]
    {C : Set E} {f₀ : E → ℝ} {c : E} {α : ℝ} (hcont : ContinuousOn f₀ C) :
    ContinuousOn (pointDropFun f₀ c α) (C \ {c}) := fun x hx ↦
  ((hcont x hx.1).mono Set.sdiff_subset).congr_of_eventuallyEq
    (Filter.Eventually.mono (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx.2))
      fun _ hy ↦ pointDropFun_of_ne hy) (pointDropFun_of_ne hx.2)

/-- If `c ∈ C` is a minimizer of `f₀` on `C` and `α > 0`, then `pointDropFun f₀ c α` is lower
semicontinuous within `C` at `c`. -/
theorem pointDropFun_lowerSemicontinuousWithinAt {E : Type*} [TopologicalSpace E]
    {C : Set E} {f₀ : E → ℝ} {c : E} {α : ℝ} (hα : 0 < α) (hmin : IsMinOn f₀ C c) :
    LowerSemicontinuousWithinAt (pointDropFun f₀ c α) C c := by
  intro v hv; rw [pointDropFun_self] at hv
  refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_; change v < pointDropFun f₀ c α y
  by_cases hyc : y = c; · subst hyc; rwa [pointDropFun_self]
  · have hle : f₀ c ≤ f₀ y := hmin hy; rw [pointDropFun_of_ne hyc]; linarith

/-- In a nontrivial normed space, if `c ∈ interior C`, `α > 0`, and `f₀` is continuous on `C`,
then `pointDropFun f₀ c α` fails upper semicontinuity within `C` at `c`. -/
theorem pointDropFun_not_upperSemicontinuousWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {C : Set E} {f₀ : E → ℝ} {c : E} {α : ℝ}
    (hc : c ∈ interior C) (hα : 0 < α) (hcont : ContinuousOn f₀ C) :
    ¬ UpperSemicontinuousWithinAt (pointDropFun f₀ c α) C c := by
  intro husc
  have hev : ∀ᶠ y in 𝓝[C] c, pointDropFun f₀ c α y < f₀ c - α / 2 := by
    apply husc (f₀ c - α / 2); rw [pointDropFun_self]; linarith
  have hC_nhds : C ∈ 𝓝 c := mem_interior_iff_mem_nhds.mp hc
  rw [nhdsWithin_eq_nhds.mpr hC_nhds] at hev
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hev.and
    (((hcont c (interior_subset hc)).continuousAt hC_nhds).eventually
      (lt_mem_nhds (sub_lt_self (f₀ c) (half_pos hα)))))
  obtain ⟨v, hv⟩ := exists_ne (0 : E); have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let y := c + (r / (2 * ‖v‖)) • v
  have hy_ne : y ≠ c := fun h ↦ by
    rcases smul_eq_zero.mp (by calc (r / (2 * ‖v‖)) • v = y - c := by dsimp [y]; module
        _ = 0 := sub_eq_zero.mpr h) with hc | hv0
    · exact (by positivity : 0 < r / (2 * ‖v‖)).ne' hc
    · exact hv hv0
  obtain ⟨hlt1, hlt2⟩ := hball (by
    rw [Metric.mem_ball, dist_eq_norm, show y - c = (r / (2 * ‖v‖)) • v by dsimp [y]; module,
      norm_smul, Real.norm_of_nonneg (by positivity),
      show r / (2 * ‖v‖) * ‖v‖ = r / 2 by field_simp]; linarith)
  rw [pointDropFun_of_ne hy_ne] at hlt1; linarith

/-- Combined properties of `pointDropFun f₀ c α` for a continuous `γ`-strongly quasiconvex function
`f₀` on `C` attaining its minimum on `C` at `c ∈ interior C` (`α > 0`). -/
theorem pointDropFun_properties {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {C : Set E} {f₀ : E → ℝ} {c : E} {α γ : ℝ} (hc : c ∈ interior C) (hα : 0 < α)
    (hcont : ContinuousOn f₀ C) (hsqc : StrongQuasiconvexOn C γ f₀)
    (hmin : IsMinOn f₀ C c) :
    StrongQuasiconvexOn C γ (pointDropFun f₀ c α) ∧
      ContinuousOn (pointDropFun f₀ c α) (C \ {c}) ∧
      LowerSemicontinuousWithinAt (pointDropFun f₀ c α) C c ∧
      ¬ UpperSemicontinuousWithinAt (pointDropFun f₀ c α) C c :=
  ⟨pointDropFun_strongQuasiconvexOn hα.le hsqc hmin, pointDropFun_continuousOn hcont,
    pointDropFun_lowerSemicontinuousWithinAt hα hmin,
    pointDropFun_not_upperSemicontinuousWithinAt hc hα hcont⟩

/-- Dropping `f₀ = 0` at `c = 0` without assuming strong quasiconvexity of `f₀` fails strong
quasiconvexity for every modulus `γ > 0`. -/
theorem pointDropFun_not_sqc_without_f0_sqc :
    ∀ γ > 0, ¬ StrongQuasiconvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) γ
      (pointDropFun (0 : EuclideanSpace ℝ (Fin 2) → ℝ) 0 1) := by
  intro γ hγ hsqc
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (2 : ℝ)
  have hx0 : x ≠ 0 := fun h ↦ by simpa [x] using congrArg (fun v : _ ↦ v 0) h
  have hy0 : y ≠ 0 := fun h ↦ by simpa [y] using congrArg (fun v : _ ↦ v 0) h
  have hz0 : x + (1 / 2 : ℝ) • (y - x) ≠ 0 := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [x, y] at this; norm_num at this
  have hnorm : ‖y - x‖ = 1 := by
    rw [show y - x = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) by
      ext i; fin_cases i <;> simp [x, y]; norm_num, PiLp.norm_single]; norm_num
  have hineq := strongQuasiconvexOn_ineq hsqc (Set.mem_univ x) (Set.mem_univ y)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rw [pointDropFun_of_ne hx0, pointDropFun_of_ne hy0, pointDropFun_of_ne hz0, hnorm] at hineq
  simp only [Pi.zero_apply, max_self, one_pow, mul_one] at hineq; linarith

/-- Counterexample showing that assuming only that `pointDropFun f₀ c α` (rather than `f₀`) attains
its global minimum at `c` is insufficient for strong quasiconvexity. -/
theorem pointDropFun_not_sqc_when_only_f_has_min :
    let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := pointDropFun (fun x ↦ ‖x‖ ^ 2) c 2
    IsMinOn f Set.univ c ∧ ∀ γ > 0, ¬ StrongQuasiconvexOn Set.univ γ f := by
  dsimp only; let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hc_norm : ‖c‖ = 1 := by dsimp [c]; rw [PiLp.norm_single]; norm_num
  have hfc : pointDropFun (fun x ↦ ‖x‖ ^ 2) c 2 c = -1 := by
    rw [pointDropFun_self, hc_norm]; norm_num
  refine ⟨fun x _ ↦ ?_, fun γ hγ hsqc ↦ ?_⟩
  · change pointDropFun (fun x ↦ ‖x‖ ^ 2) c 2 c ≤ pointDropFun (fun x ↦ ‖x‖ ^ 2) c 2 x
    by_cases hxc : x = c; · subst hxc; exact le_rfl
    · rw [pointDropFun_of_ne hxc, hfc]; linarith [sq_nonneg ‖x‖]
  · have h0c : (0 : EuclideanSpace ℝ (Fin 2)) ≠ c := fun h ↦ by
      rw [← h, norm_zero] at hc_norm; norm_num at hc_norm
    have hmid_norm : ‖(0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • (c - 0)‖ = 1 / 2 := by
      rw [sub_zero, zero_add, norm_smul, Real.norm_of_nonneg (by norm_num), hc_norm]; norm_num
    have hmid_ne : (0 : EuclideanSpace ℝ (Fin 2)) + (1 / 2 : ℝ) • (c - 0) ≠ c := fun h ↦ by
      rw [h, hc_norm] at hmid_norm; norm_num at hmid_norm
    have hineq := strongQuasiconvexOn_ineq hsqc
      (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2))) (Set.mem_univ c)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [pointDropFun_of_ne hmid_ne, pointDropFun_of_ne h0c, hmid_norm, norm_zero, hfc] at hineq
    norm_num [hc_norm] at hineq; linarith

/-- For every `n ≥ 2`, there exists a strongly quasiconvex function on `EuclideanSpace ℝ (Fin n)`
continuous everywhere except at a single point `c`, where it is lower semicontinuous and not upper
semicontinuous. -/
theorem thm2 (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ∃ γ > 0,
      StrongQuasiconvexOn Set.univ γ f ∧ ∃ c : EuclideanSpace ℝ (Fin n),
        ContinuousOn f (Set.univ \ {c}) ∧
        LowerSemicontinuousAt f c ∧ ¬ UpperSemicontinuousAt f c ∧ ¬ ContinuousAt f c := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclidean n (by omega)
  have hprop := pointDropFun_properties
    (show (0 : EuclideanSpace ℝ (Fin n)) ∈ interior Set.univ by rw [interior_univ]; trivial)
    zero_lt_one (by fun_prop) (ex1_strongQuasiconvexOn n) (fun x _ ↦ by simp)
  refine ⟨pointDropFun (fun x ↦ ‖x‖ ^ 2) 0 1, 2, by norm_num, hprop.1, 0, hprop.2.1, ?_,
    fun husc ↦ hprop.2.2.2 (husc.upperSemicontinuousWithinAt _),
    fun hc ↦ hprop.2.2.2 (hc.upperSemicontinuousAt.upperSemicontinuousWithinAt _)⟩
  simpa only [LowerSemicontinuousWithinAt, LowerSemicontinuousAt,
    SemicontinuousWithinAt, SemicontinuousAt, nhdsWithin_univ] using hprop.2.2.1

end PointDrop

/-! ### 4. Sphere-Jump Constructions on Euclidean Space -/

section SphereJump

/-- Lower semicontinuous sphere-jump modification of `f₀` on `Metric.closedBall 0 ρ`. -/
noncomputable def sphereJumpLsc {E : Type*} [Norm E] (f₀ : E → ℝ) (ρ β : ℝ) (x : E) : ℝ :=
  if ‖x‖ ≤ ρ then f₀ x else f₀ x + β

/-- Definitional unfolding of `sphereJumpLsc`. -/
theorem sphereJumpLsc_def {E : Type*} [Norm E] (f₀ : E → ℝ) (ρ β : ℝ) (x : E) :
    sphereJumpLsc f₀ ρ β x = if ‖x‖ ≤ ρ then f₀ x else f₀ x + β := rfl

/-- Evaluation of `sphereJumpLsc` inside or on the sphere of radius `ρ`. -/
@[simp, grind =] theorem sphereJumpLsc_of_le {E : Type*} [Norm E] {f₀ : E → ℝ} {ρ β : ℝ}
    {x : E} (hx : ‖x‖ ≤ ρ) : sphereJumpLsc f₀ ρ β x = f₀ x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `sphereJumpLsc` strictly outside the sphere of radius `ρ`. -/
@[simp, grind =] theorem sphereJumpLsc_of_gt {E : Type*} [Norm E] {f₀ : E → ℝ} {ρ β : ℝ}
    {x : E} (hx : ρ < ‖x‖) : sphereJumpLsc f₀ ρ β x = f₀ x + β :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx)

/-- Upper semicontinuous sphere-jump modification of `f₀` on `Metric.ball 0 ρ`. -/
noncomputable def sphereJumpUsc {E : Type*} [Norm E] (f₀ : E → ℝ) (ρ β : ℝ) (x : E) : ℝ :=
  if ‖x‖ < ρ then f₀ x else f₀ x + β

/-- Definitional unfolding of `sphereJumpUsc`. -/
theorem sphereJumpUsc_def {E : Type*} [Norm E] (f₀ : E → ℝ) (ρ β : ℝ) (x : E) :
    sphereJumpUsc f₀ ρ β x = if ‖x‖ < ρ then f₀ x else f₀ x + β := rfl

/-- Evaluation of `sphereJumpUsc` strictly inside the ball of radius `ρ`. -/
@[simp, grind =] theorem sphereJumpUsc_of_lt {E : Type*} [Norm E] {f₀ : E → ℝ} {ρ β : ℝ}
    {x : E} (hx : ‖x‖ < ρ) : sphereJumpUsc f₀ ρ β x = f₀ x :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Evaluation of `sphereJumpUsc` on or outside the sphere of radius `ρ`. -/
@[simp, grind =] theorem sphereJumpUsc_of_ge {E : Type*} [Norm E] {f₀ : E → ℝ} {ρ β : ℝ}
    {x : E} (hx : ρ ≤ ‖x‖) : sphereJumpUsc f₀ ρ β x = f₀ x + β :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge hx)

/-- Mixed sphere-jump modification of `f₀` on `Metric.ball 0 ρ ∪ D₀`. -/
noncomputable def sphereJumpMixed {E : Type*} [Norm E] (f₀ : E → ℝ) (D₀ : Set E) (ρ β : ℝ)
    (x : E) : ℝ := by classical exact if ‖x‖ < ρ ∨ x ∈ D₀ then f₀ x else f₀ x + β

/-- Definitional unfolding of `sphereJumpMixed`. -/
theorem sphereJumpMixed_def {E : Type*} [Norm E] (f₀ : E → ℝ) (D₀ : Set E) (ρ β : ℝ)
    (x : E) : sphereJumpMixed f₀ D₀ ρ β x =
      (by classical exact if ‖x‖ < ρ ∨ x ∈ D₀ then f₀ x else f₀ x + β) := rfl

/-- Evaluation of `sphereJumpMixed` when `‖x‖ < ρ ∨ x ∈ D₀`. -/
@[simp, grind =] theorem sphereJumpMixed_of_mem {E : Type*} [Norm E] {f₀ : E → ℝ} {D₀ : Set E}
    {ρ β : ℝ} {x : E} (hx : ‖x‖ < ρ ∨ x ∈ D₀) : sphereJumpMixed f₀ D₀ ρ β x = f₀ x := by
  classical simp [sphereJumpMixed_def, hx]

/-- Evaluation of `sphereJumpMixed` when `¬ (‖x‖ < ρ ∨ x ∈ D₀)`. -/
@[simp, grind =] theorem sphereJumpMixed_of_notMem {E : Type*} [Norm E] {f₀ : E → ℝ} {D₀ : Set E}
    {ρ β : ℝ} {x : E} (hx : ¬ (‖x‖ < ρ ∨ x ∈ D₀)) :
    sphereJumpMixed f₀ D₀ ρ β x = f₀ x + β := by classical simp [sphereJumpMixed_def, hx]

private lemma indicatorJump_sqc_cross {E : Type*} [NormedAddCommGroup E]
    {f₀ g : E → ℝ} {S : Set E} {ρ β γ t : ℝ} (hS_sub : S ⊆ Metric.closedBall 0 ρ)
    (hball_sub : Metric.ball 0 ρ ⊆ S)
    (hg_mem : ∀ ⦃x⦄, x ∈ S → g x = f₀ x) (hg_not : ∀ ⦃x⦄, x ∉ S → g x = f₀ x + β)
    (hβ : 0 ≤ β) (hmono : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → f₀ x ≤ f₀ y)
    {x y z : E} (hxS : x ∈ S) (hyS : y ∉ S) (hgz : g z ≤ f₀ z + β)
    (hineq : f₀ z ≤ max (f₀ x) (f₀ y) - γ / 2 * t * (1 - t) * ‖y - x‖ ^ 2) :
    g z ≤ max (g x) (g y) - γ / 2 * t * (1 - t) * ‖y - x‖ ^ 2 := by
  have hle : ‖x‖ ≤ ‖y‖ := (mem_closedBall0_iff.mp (hS_sub hxS)).trans (by
    by_contra hlt; push Not at hlt; exact hyS (hball_sub (mem_ball0_iff.mpr hlt)))
  have hfxy : f₀ x ≤ f₀ y := hmono hle
  have hgx_le : g x ≤ g y := by rw [hg_mem hxS, hg_not hyS]; linarith
  rw [max_eq_right hgx_le, hg_not hyS]; rw [max_eq_right hfxy] at hineq; linarith

private lemma indicatorJump_strongQuasiconvexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ g : E → ℝ} {S : Set E} {γ ρ β : ℝ}
    (hS_sub : S ⊆ Metric.closedBall 0 ρ) (hball_sub : Metric.ball 0 ρ ⊆ S)
    (hg_mem : ∀ ⦃x⦄, x ∈ S → g x = f₀ x) (hg_not : ∀ ⦃x⦄, x ∉ S → g x = f₀ x + β)
    (hclosed_z : ∀ ⦃x y : E⦄, x ≠ y → x ∈ S → y ∈ S → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
      (1 - t) • x + t • y ∈ S)
    (hβ : 0 ≤ β) (hsqc : StrongQuasiconvexOn Set.univ γ f₀)
    (hmono : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → f₀ x ≤ f₀ y) : StrongQuasiconvexOn Set.univ γ g := by
  have hg_le : ∀ z, g z ≤ f₀ z + β := fun z ↦ by
    by_cases hz : z ∈ S <;> [rw [hg_mem hz]; rw [hg_not hz]]; linarith
  rw [strongQuasiconvexOn_iff]; refine ⟨convex_univ, fun x _ y _ t ht0 ht1 ↦ ?_⟩
  by_cases hxy : x = y; · subst hxy; simp
  rcases eq_or_lt_of_le ht0 with rfl | ht0_pos; · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1_lt; · simp
  have hineq := strongQuasiconvexOn_ineq hsqc (Set.mem_univ x) (Set.mem_univ y) ht0 ht1
  by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
  · have hzS : x + t • (y - x) ∈ S := by
      rw [show x + t • (y - x) = (1 - t) • x + t • y by module]
      exact hclosed_z hxy hxS hyS ht0_pos ht1_lt
    rwa [hg_mem hxS, hg_mem hyS, hg_mem hzS]
  · exact indicatorJump_sqc_cross hS_sub hball_sub hg_mem hg_not hβ hmono hxS hyS (hg_le _) hineq
  · rw [max_comm (g x) (g y), norm_sub_rev y x]
    rw [max_comm (f₀ x) (f₀ y), norm_sub_rev y x] at hineq
    exact indicatorJump_sqc_cross hS_sub hball_sub hg_mem hg_not hβ hmono hyS hxS (hg_le _) hineq
  · rw [hg_not hxS, hg_not hyS, max_add_add_right]; linarith [hg_le (x + t • (y - x))]

private lemma indicatorJump_continuousOn_ne_norm {E : Type*} [NormedAddCommGroup E]
    {f₀ g : E → ℝ} {S : Set E} {ρ β : ℝ} (hS_sub : S ⊆ Metric.closedBall 0 ρ)
    (hball_sub : Metric.ball 0 ρ ⊆ S)
    (hg_mem : ∀ ⦃x⦄, x ∈ S → g x = f₀ x) (hg_not : ∀ ⦃x⦄, x ∉ S → g x = f₀ x + β)
    (hf₀ : Continuous f₀) : ContinuousOn g {z : E | ‖z‖ ≠ ρ} := fun z hz ↦ by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · exact (hf₀.continuousAt.congr_of_eventuallyEq (Filter.eventually_of_mem
      ((isOpen_lt continuous_norm continuous_const).mem_nhds hlt)
      fun _ hy ↦ hg_mem (hball_sub (mem_ball0_iff.mpr hy)))).continuousWithinAt
  · exact ((hf₀.continuousAt.add continuousAt_const).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hgt)
        fun y hy ↦ hg_not fun hyS ↦ by
          have := mem_closedBall0_iff.mp (hS_sub hyS); change ρ < ‖y‖ at hy; linarith)
      ).continuousWithinAt

private lemma radial_out_not_upperSemicontinuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f₀ : E → ℝ} {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (hf₀ : Continuous f₀) {z : E} (hz_sph : z ∈ Metric.sphere (0 : E) ρ)
    (hfz : f z = f₀ z) (hf_out : ∀ y, ρ < ‖y‖ → f y = f₀ y + β) :
    ¬ UpperSemicontinuousAt f z := by
  intro husc; have hz_norm := mem_sphere0_iff.mp hz_sph
  have hev : ∀ᶠ y in 𝓝 z, f y < f₀ z + β / 2 := by apply husc (f₀ z + β / 2); rw [hfz]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hev.and (hf₀.continuousAt.eventually (lt_mem_nhds (sub_lt_self (f₀ z) (half_pos hβ)))))
  let t := δ / (2 * ρ); have ht_pos : 0 < t := by positivity
  obtain ⟨hlt1, hlt2⟩ := hball (by
    rw [Metric.mem_ball, dist_eq_norm, show (1 + t) • z - z = t • z by module, norm_smul,
      Real.norm_of_nonneg ht_pos.le, hz_norm, show t * ρ = δ / 2 by dsimp [t]; field_simp]
    linarith)
  rw [hf_out ((1 + t) • z) (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hz_norm]; nlinarith)] at hlt1; linarith

private lemma radial_in_not_lowerSemicontinuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f f₀ : E → ℝ} {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (hf₀ : Continuous f₀) {z : E} (hz_sph : z ∈ Metric.sphere (0 : E) ρ)
    (hfz : f z = f₀ z + β) (hf_in : ∀ y, ‖y‖ < ρ → f y = f₀ y) :
    ¬ LowerSemicontinuousAt f z := by
  intro hlsc; have hz_norm := mem_sphere0_iff.mp hz_sph
  have hev : ∀ᶠ y in 𝓝 z, f₀ z + β / 2 < f y := by apply hlsc (f₀ z + β / 2); rw [hfz]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (hev.and (hf₀.continuousAt.eventually (gt_mem_nhds (by linarith : f₀ z < f₀ z + β / 2))))
  let t := min (1 / 2) (δ / (2 * ρ))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  obtain ⟨hlt1, hlt2⟩ := hball (by
    rw [Metric.mem_ball, dist_eq_norm, show (1 - t) • z - z = (-t) • z by module, norm_smul,
      Real.norm_of_nonpos (by linarith), hz_norm]
    have h1 : t * ρ ≤ (δ / (2 * ρ)) * ρ := mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le
    rw [show (δ / (2 * ρ)) * ρ = δ / 2 by field_simp] at h1; linarith)
  rw [hf_in ((1 - t) • z) (by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), hz_norm]; nlinarith)] at hlt1; linarith

/-- General strong quasiconvexity theorem for `sphereJumpLsc` in any real normed space. -/
theorem sphereJumpLsc_strongQuasiconvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : E → ℝ} {γ ρ β : ℝ} (hβ : 0 ≤ β) (hsqc : StrongQuasiconvexOn Set.univ γ f₀)
    (hmono : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → f₀ x ≤ f₀ y) :
    StrongQuasiconvexOn Set.univ γ (sphereJumpLsc f₀ ρ β) :=
  indicatorJump_strongQuasiconvexOn Subset.rfl Metric.ball_subset_closedBall
    (fun _ hx ↦ sphereJumpLsc_of_le (mem_closedBall0_iff.mp hx))
    (fun _ hx ↦ sphereJumpLsc_of_gt (lt_of_not_ge (mem_closedBall0_iff.not.mp hx)))
    (fun _ _ _ hx hy t ht0 ht1 ↦
      (convex_closedBall (0 : E) ρ) hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t))
    hβ hsqc hmono

/-- If `f₀` is continuous and `β ≥ 0`, then `sphereJumpLsc f₀ ρ β` is lower semicontinuous. -/
theorem sphereJumpLsc_lowerSemicontinuous {E : Type*} [NormedAddCommGroup E]
    {f₀ : E → ℝ} {ρ β : ℝ} (hβ : 0 ≤ β) (hf₀ : Continuous f₀) :
    LowerSemicontinuous (sphereJumpLsc f₀ ρ β) := by
  have hfun : sphereJumpLsc f₀ ρ β =
      fun x ↦ f₀ x + Set.indicator {y : E | ρ < ‖y‖} (fun _ ↦ β) x := funext fun x ↦ by
    by_cases hx : ‖x‖ ≤ ρ
    · rw [sphereJumpLsc_of_le hx, Set.indicator_of_notMem (not_lt_of_ge hx), add_zero]
    · rw [sphereJumpLsc_of_gt (lt_of_not_ge hx), Set.indicator_of_mem (lt_of_not_ge hx)]
  rw [hfun]; exact hf₀.lowerSemicontinuous.add
    ((isOpen_lt continuous_const continuous_norm).lowerSemicontinuous_indicator hβ)

/-- If `f₀` is continuous, then `sphereJumpLsc f₀ ρ β` is continuous on `{z | ‖z‖ ≠ ρ}`. -/
theorem sphereJumpLsc_continuousOn {E : Type*} [NormedAddCommGroup E]
    {f₀ : E → ℝ} (ρ β : ℝ) (hf₀ : Continuous f₀) :
    ContinuousOn (sphereJumpLsc f₀ ρ β) {z : E | ‖z‖ ≠ ρ} :=
  indicatorJump_continuousOn_ne_norm Subset.rfl Metric.ball_subset_closedBall
    (fun _ hx ↦ sphereJumpLsc_of_le (mem_closedBall0_iff.mp hx))
    (fun _ hx ↦ sphereJumpLsc_of_gt (lt_of_not_ge (mem_closedBall0_iff.not.mp hx))) hf₀

/-- For `ρ > 0`, `β > 0`, and continuous `f₀`, `sphereJumpLsc f₀ ρ β` fails upper semicontinuity
at every point of `Metric.sphere 0 ρ`. -/
theorem sphereJumpLsc_not_upperSemicontinuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₀ : E → ℝ} {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (hf₀ : Continuous f₀) {z : E} (hz : z ∈ Metric.sphere (0 : E) ρ) :
    ¬ UpperSemicontinuousAt (sphereJumpLsc f₀ ρ β) z :=
  radial_out_not_upperSemicontinuousAt hρ hβ hf₀ hz
    (sphereJumpLsc_of_le (mem_sphere0_iff.mp hz).le) fun _ hy ↦ sphereJumpLsc_of_gt hy

/-- General strong quasiconvexity theorem for `sphereJumpUsc` in any real normed space. -/
theorem sphereJumpUsc_strongQuasiconvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ : E → ℝ} {γ ρ β : ℝ} (hβ : 0 ≤ β) (hsqc : StrongQuasiconvexOn Set.univ γ f₀)
    (hmono : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → f₀ x ≤ f₀ y) :
    StrongQuasiconvexOn Set.univ γ (sphereJumpUsc f₀ ρ β) :=
  indicatorJump_strongQuasiconvexOn Metric.ball_subset_closedBall Subset.rfl
    (fun _ hx ↦ sphereJumpUsc_of_lt (mem_ball0_iff.mp hx))
    (fun _ hx ↦ sphereJumpUsc_of_ge (le_of_not_gt (mem_ball0_iff.not.mp hx)))
    (fun _ _ _ hx hy t ht0 ht1 ↦
      (convex_ball (0 : E) ρ) hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t))
    hβ hsqc hmono

/-- If `f₀` is continuous and `β ≥ 0`, then `sphereJumpUsc f₀ ρ β` is upper semicontinuous. -/
theorem sphereJumpUsc_upperSemicontinuous {E : Type*} [NormedAddCommGroup E]
    {f₀ : E → ℝ} {ρ β : ℝ} (hβ : 0 ≤ β) (hf₀ : Continuous f₀) :
    UpperSemicontinuous (sphereJumpUsc f₀ ρ β) := by
  have hfun : sphereJumpUsc f₀ ρ β =
      fun x ↦ f₀ x + Set.indicator {y : E | ρ ≤ ‖y‖} (fun _ ↦ β) x := funext fun x ↦ by
    by_cases hx : ‖x‖ < ρ
    · rw [sphereJumpUsc_of_lt hx, Set.indicator_of_notMem (not_le_of_gt hx), add_zero]
    · rw [sphereJumpUsc_of_ge (le_of_not_gt hx), Set.indicator_of_mem (le_of_not_gt hx)]
  rw [hfun]; exact hf₀.upperSemicontinuous.add
    ((isClosed_le continuous_const continuous_norm).upperSemicontinuous_indicator hβ)

/-- If `f₀` is continuous, then `sphereJumpUsc f₀ ρ β` is continuous on `{z | ‖z‖ ≠ ρ}`. -/
theorem sphereJumpUsc_continuousOn {E : Type*} [NormedAddCommGroup E]
    {f₀ : E → ℝ} (ρ β : ℝ) (hf₀ : Continuous f₀) :
    ContinuousOn (sphereJumpUsc f₀ ρ β) {z : E | ‖z‖ ≠ ρ} :=
  indicatorJump_continuousOn_ne_norm Metric.ball_subset_closedBall Subset.rfl
    (fun _ hx ↦ sphereJumpUsc_of_lt (mem_ball0_iff.mp hx))
    (fun _ hx ↦ sphereJumpUsc_of_ge (le_of_not_gt (mem_ball0_iff.not.mp hx))) hf₀

/-- For `ρ > 0`, `β > 0`, and continuous `f₀`, `sphereJumpUsc f₀ ρ β` fails lower semicontinuity
at every point of `Metric.sphere 0 ρ`. -/
theorem sphereJumpUsc_not_lowerSemicontinuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₀ : E → ℝ} {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (hf₀ : Continuous f₀) {z : E} (hz : z ∈ Metric.sphere (0 : E) ρ) :
    ¬ LowerSemicontinuousAt (sphereJumpUsc f₀ ρ β) z :=
  radial_in_not_lowerSemicontinuousAt hρ hβ hf₀ hz
    (sphereJumpUsc_of_ge (mem_sphere0_iff.mp hz).ge) fun _ hy ↦ sphereJumpUsc_of_lt hy

/-- General strong quasiconvexity theorem for `sphereJumpMixed` in any real inner product space,
assuming `D₀ ⊆ Metric.sphere 0 ρ`. -/
theorem sphereJumpMixed_strongQuasiconvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f₀ : E → ℝ} {D₀ : Set E} {γ ρ β : ℝ}
    (hD₀ : D₀ ⊆ Metric.sphere 0 ρ) (hρ : 0 < ρ) (hβ : 0 ≤ β)
    (hsqc : StrongQuasiconvexOn Set.univ γ f₀)
    (hmono : ∀ ⦃x y : E⦄, ‖x‖ ≤ ‖y‖ → f₀ x ≤ f₀ y) :
    StrongQuasiconvexOn Set.univ γ (sphereJumpMixed f₀ D₀ ρ β) := by
  have hS_sub : Metric.ball (0 : E) ρ ∪ D₀ ⊆ Metric.closedBall 0 ρ :=
    Set.union_subset Metric.ball_subset_closedBall (hD₀.trans Metric.sphere_subset_closedBall)
  refine indicatorJump_strongQuasiconvexOn hS_sub Set.subset_union_left
    (fun _ hx ↦ sphereJumpMixed_of_mem <| by simpa [mem_ball0_iff] using hx)
    (fun _ hx ↦ sphereJumpMixed_of_notMem <| by simpa [mem_ball0_iff] using hx)
    (fun _ _ hxy hx hy _ ht0 ht1 ↦ Set.mem_union_left D₀ (mem_ball0_iff.mpr
      (strict_convex_comb_norm_lt hρ hxy (mem_closedBall0_iff.mp (hS_sub hx))
        (mem_closedBall0_iff.mp (hS_sub hy)) ht0 ht1))) hβ hsqc hmono

/-- If `D₀ ⊆ Metric.sphere 0 ρ` and `f₀` is continuous, then `sphereJumpMixed f₀ D₀ ρ β` is
continuous on `{z | ‖z‖ ≠ ρ}`. -/
theorem sphereJumpMixed_continuousOn {E : Type*} [NormedAddCommGroup E]
    {f₀ : E → ℝ} {D₀ : Set E} {ρ β : ℝ} (hD₀ : D₀ ⊆ Metric.sphere 0 ρ)
    (hf₀ : Continuous f₀) : ContinuousOn (sphereJumpMixed f₀ D₀ ρ β) {z : E | ‖z‖ ≠ ρ} :=
  indicatorJump_continuousOn_ne_norm
    (Set.union_subset Metric.ball_subset_closedBall (hD₀.trans Metric.sphere_subset_closedBall))
    Set.subset_union_left
    (fun _ hx ↦ sphereJumpMixed_of_mem <| by simpa [mem_ball0_iff] using hx)
    (fun _ hx ↦ sphereJumpMixed_of_notMem <| by simpa [mem_ball0_iff] using hx) hf₀

/-- When `β ≥ 0` and `f₀` is continuous, `sphereJumpMixed f₀ D₀ ρ β` is lower semicontinuous at
every point of `D₀`. -/
theorem sphereJumpMixed_lowerSemicontinuousAt {E : Type*} [NormedAddCommGroup E]
    {f₀ : E → ℝ} {D₀ : Set E} {ρ β : ℝ} (hβ : 0 ≤ β) (hf₀ : Continuous f₀)
    {z : E} (hz : z ∈ D₀) : LowerSemicontinuousAt (sphereJumpMixed f₀ D₀ ρ β) z := by
  refine lowerSemicontinuousAt_of_ge_le hf₀.continuousAt (fun y ↦ ?_)
    (sphereJumpMixed_of_mem (Or.inr hz))
  by_cases hy : ‖y‖ < ρ ∨ y ∈ D₀
  · rw [sphereJumpMixed_of_mem hy]
  · rw [sphereJumpMixed_of_notMem hy]; linarith

/-- When `D₀ ⊆ Metric.sphere 0 ρ`, `ρ > 0`, `β > 0`, and `f₀` is continuous,
`sphereJumpMixed f₀ D₀ ρ β` fails upper semicontinuity at every point of `D₀`. -/
theorem sphereJumpMixed_not_upperSemicontinuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₀ : E → ℝ} {D₀ : Set E} {ρ β : ℝ} (hD₀ : D₀ ⊆ Metric.sphere 0 ρ)
    (hρ : 0 < ρ) (hβ : 0 < β) (hf₀ : Continuous f₀) {z : E} (hz : z ∈ D₀) :
    ¬ UpperSemicontinuousAt (sphereJumpMixed f₀ D₀ ρ β) z := by
  refine radial_out_not_upperSemicontinuousAt hρ hβ hf₀ (hD₀ hz)
    (sphereJumpMixed_of_mem (Or.inr hz)) fun y hy ↦ sphereJumpMixed_of_notMem ?_
  rintro (h1 | h2); · linarith
  · have hy_sph := mem_sphere0_iff.mp (hD₀ h2); linarith

/-- When `β ≥ 0` and `f₀` is continuous, `sphereJumpMixed f₀ D₀ ρ β` is upper semicontinuous at
every point of `Metric.sphere 0 ρ \ D₀`. -/
theorem sphereJumpMixed_upperSemicontinuousAt {E : Type*} [NormedAddCommGroup E]
    {f₀ : E → ℝ} {D₀ : Set E} {ρ β : ℝ} (hβ : 0 ≤ β) (hf₀ : Continuous f₀)
    {z : E} (hz : z ∈ Metric.sphere (0 : E) ρ \ D₀) :
    UpperSemicontinuousAt (sphereJumpMixed f₀ D₀ ρ β) z := by
  have hz_not : ¬ (‖z‖ < ρ ∨ z ∈ D₀) := by
    rintro (h1 | h2) <;> [linarith [mem_sphere0_iff.mp hz.1]; exact hz.2 h2]
  refine upperSemicontinuousAt_of_le_add hf₀.continuousAt (fun y ↦ ?_)
    (sphereJumpMixed_of_notMem hz_not)
  by_cases hy : ‖y‖ < ρ ∨ y ∈ D₀
  · rw [sphereJumpMixed_of_mem hy]; linarith
  · rw [sphereJumpMixed_of_notMem hy]

/-- When `ρ > 0`, `β > 0`, and `f₀` is continuous, `sphereJumpMixed f₀ D₀ ρ β` fails lower
semicontinuity at every point of `Metric.sphere 0 ρ \ D₀`. -/
theorem sphereJumpMixed_not_lowerSemicontinuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f₀ : E → ℝ} {D₀ : Set E} {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (hf₀ : Continuous f₀) {z : E} (hz : z ∈ Metric.sphere (0 : E) ρ \ D₀) :
    ¬ LowerSemicontinuousAt (sphereJumpMixed f₀ D₀ ρ β) z := by
  have hz_not : ¬ (‖z‖ < ρ ∨ z ∈ D₀) := by
    rintro (h1 | h2) <;> [linarith [mem_sphere0_iff.mp hz.1]; exact hz.2 h2]
  exact radial_in_not_lowerSemicontinuousAt hρ hβ hf₀ hz.1 (sphereJumpMixed_of_notMem hz_not)
    fun y hy ↦ sphereJumpMixed_of_mem (Or.inl hy)

/-- For every `n ≥ 2`, there exists a lower semicontinuous strongly quasiconvex function on
`EuclideanSpace ℝ (Fin n)` failing upper semicontinuity and continuity at infinitely many
points. -/
theorem thm3 (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ∃ γ > 0,
      StrongQuasiconvexOn Set.univ γ f ∧ LowerSemicontinuous f ∧
      {z | ¬ UpperSemicontinuousAt f z}.Infinite ∧ {z | ¬ ContinuousAt f z}.Infinite :=
  let f : EuclideanSpace ℝ (Fin n) → ℝ := sphereJumpLsc (fun x ↦ ‖x‖ ^ 2) 1 1
  have hnot : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ {z | ¬ UpperSemicontinuousAt f z} :=
    fun _ hz ↦ sphereJumpLsc_not_upperSemicontinuousAt zero_lt_one zero_lt_one (by fun_prop) hz
  have hsph := sphere_infinite n hn zero_lt_one
  ⟨f, 2, by norm_num, sphereJumpLsc_strongQuasiconvexOn zero_le_one (ex1_strongQuasiconvexOn n)
    (fun _ _ h ↦ sq_norm_mono h), sphereJumpLsc_lowerSemicontinuous zero_le_one (by fun_prop),
    hsph.mono hnot, hsph.mono fun _ hz hc ↦ hnot hz hc.upperSemicontinuousAt⟩

/-- For every `n ≥ 2`, there exists an upper semicontinuous strongly quasiconvex function on
`EuclideanSpace ℝ (Fin n)` failing lower semicontinuity and continuity at infinitely many points. -/
theorem rem4_2 (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ∃ γ > 0,
      StrongQuasiconvexOn Set.univ γ f ∧ UpperSemicontinuous f ∧
      {z | ¬ LowerSemicontinuousAt f z}.Infinite ∧ {z | ¬ ContinuousAt f z}.Infinite :=
  let f : EuclideanSpace ℝ (Fin n) → ℝ := sphereJumpUsc (fun x ↦ ‖x‖ ^ 2) 1 1
  have hnot : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ {z | ¬ LowerSemicontinuousAt f z} :=
    fun _ hz ↦ sphereJumpUsc_not_lowerSemicontinuousAt zero_lt_one zero_lt_one (by fun_prop) hz
  have hsph := sphere_infinite n hn zero_lt_one
  ⟨f, 2, by norm_num, sphereJumpUsc_strongQuasiconvexOn zero_le_one (ex1_strongQuasiconvexOn n)
    (fun _ _ h ↦ sq_norm_mono h), sphereJumpUsc_upperSemicontinuous zero_le_one (by fun_prop),
    hsph.mono hnot, hsph.mono fun _ hz hc ↦ hnot hz hc.lowerSemicontinuousAt⟩

/-- For every `n ≥ 2`, there exists a strongly quasiconvex function on `EuclideanSpace ℝ (Fin n)`
lower semicontinuous and not upper semicontinuous at infinitely many points, and upper
semicontinuous and not lower semicontinuous at infinitely many points. -/
theorem thm4 (n : ℕ) (hn : 2 ≤ n) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ∃ γ > 0,
      StrongQuasiconvexOn Set.univ γ f ∧
      {z | LowerSemicontinuousAt f z ∧ ¬ UpperSemicontinuousAt f z}.Infinite ∧
      {z | UpperSemicontinuousAt f z ∧ ¬ LowerSemicontinuousAt f z}.Infinite :=
  let D₀ := sphereRationalPart n (by omega) 1
  have hD₀ : D₀ ⊆ Metric.sphere 0 1 := sphereRationalPart_subset_sphere n (by omega) 1
  ⟨sphereJumpMixed (fun x ↦ ‖x‖ ^ 2) D₀ 1 1, 2, by norm_num,
    sphereJumpMixed_strongQuasiconvexOn hD₀ zero_lt_one zero_le_one (ex1_strongQuasiconvexOn n)
      (fun _ _ h ↦ sq_norm_mono h),
    (sphereRationalPart_infinite n hn zero_lt_one).mono fun _ hz ↦
      ⟨sphereJumpMixed_lowerSemicontinuousAt zero_le_one (by fun_prop) hz,
        sphereJumpMixed_not_upperSemicontinuousAt hD₀ zero_lt_one zero_lt_one (by fun_prop) hz⟩,
    (sphereIrrationalPart_infinite n hn zero_lt_one).mono fun _ hz ↦
      ⟨sphereJumpMixed_upperSemicontinuousAt zero_le_one (by fun_prop) hz,
        sphereJumpMixed_not_lowerSemicontinuousAt zero_lt_one zero_lt_one (by fun_prop) hz⟩⟩

/-- Instantiation of the three sphere-jump constructions on the nonconvex strongly quasiconvex
base function `ex1aFun n k` (`0 < k`, `2 ≤ n`). -/
theorem remark_after_thm4 (n k : ℕ) (hn : 2 ≤ n) (hk : 0 < k) {ρ β : ℝ}
    (hρ : 0 < ρ) (hβ : 0 < β) :
    let D₀ := sphereRationalPart n (by omega) ρ
    let g₁ := sphereJumpLsc (ex1aFun n k) ρ β
    let g₂ := sphereJumpUsc (ex1aFun n k) ρ β
    let g₃ := sphereJumpMixed (ex1aFun n k) D₀ ρ β
    ∃ γ > 0,
      (StrongQuasiconvexOn Set.univ γ g₁ ∧ LowerSemicontinuous g₁ ∧
        ContinuousOn g₁ {z | ‖z‖ ≠ ρ} ∧
        (∀ z ∈ Metric.sphere 0 ρ, ¬ UpperSemicontinuousAt g₁ z) ∧
        {z | ¬ ContinuousAt g₁ z}.Infinite) ∧
      (StrongQuasiconvexOn Set.univ γ g₂ ∧ UpperSemicontinuous g₂ ∧
        ContinuousOn g₂ {z | ‖z‖ ≠ ρ} ∧
        (∀ z ∈ Metric.sphere 0 ρ, ¬ LowerSemicontinuousAt g₂ z) ∧
        {z | ¬ ContinuousAt g₂ z}.Infinite) ∧
      (StrongQuasiconvexOn Set.univ γ g₃ ∧ ContinuousOn g₃ {z | ‖z‖ ≠ ρ} ∧
        {z | LowerSemicontinuousAt g₃ z ∧ ¬ UpperSemicontinuousAt g₃ z}.Infinite ∧
        {z | UpperSemicontinuousAt g₃ z ∧ ¬ LowerSemicontinuousAt g₃ z}.Infinite) := by
  dsimp only; obtain ⟨γ, hγ, hsqc₀⟩ := ex1a_strongQuasiconvexOn n k hk
  have hcont₀ := ex1aFun_continuous n k
  have hmono₀ : ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄, ‖x‖ ≤ ‖y‖ →
      ex1aFun n k x ≤ ex1aFun n k y := fun _ _ h ↦ ex1aFun_norm_mono n k h
  let D₀ := sphereRationalPart n (by omega) ρ
  have hD₀ : D₀ ⊆ Metric.sphere 0 ρ := sphereRationalPart_subset_sphere n (by omega) ρ
  have hsph := sphere_infinite n hn hρ
  refine ⟨γ, hγ, ⟨sphereJumpLsc_strongQuasiconvexOn hβ.le hsqc₀ hmono₀,
      sphereJumpLsc_lowerSemicontinuous hβ.le hcont₀, sphereJumpLsc_continuousOn ρ β hcont₀,
      fun _ hz ↦ sphereJumpLsc_not_upperSemicontinuousAt hρ hβ hcont₀ hz,
      hsph.mono fun _ hz hc ↦
        sphereJumpLsc_not_upperSemicontinuousAt hρ hβ hcont₀ hz hc.upperSemicontinuousAt⟩,
    ⟨sphereJumpUsc_strongQuasiconvexOn hβ.le hsqc₀ hmono₀,
      sphereJumpUsc_upperSemicontinuous hβ.le hcont₀, sphereJumpUsc_continuousOn ρ β hcont₀,
      fun _ hz ↦ sphereJumpUsc_not_lowerSemicontinuousAt hρ hβ hcont₀ hz,
      hsph.mono fun _ hz hc ↦
        sphereJumpUsc_not_lowerSemicontinuousAt hρ hβ hcont₀ hz hc.lowerSemicontinuousAt⟩,
    ⟨sphereJumpMixed_strongQuasiconvexOn hD₀ hρ hβ.le hsqc₀ hmono₀,
      sphereJumpMixed_continuousOn hD₀ hcont₀, (sphereRationalPart_infinite n hn hρ).mono fun _ hz ↦
        ⟨sphereJumpMixed_lowerSemicontinuousAt hβ.le hcont₀ hz,
          sphereJumpMixed_not_upperSemicontinuousAt hD₀ hρ hβ hcont₀ hz⟩,
      (sphereIrrationalPart_infinite n hn hρ).mono fun _ hz ↦
        ⟨sphereJumpMixed_upperSemicontinuousAt hβ.le hcont₀ hz,
          sphereJumpMixed_not_lowerSemicontinuousAt hρ hβ hcont₀ hz⟩⟩⟩

end SphereJump

/-! ### 5. Bounded Effective Domains via Canonical `+\infty` Extensions -/

section BoundedEffectiveDomain

private lemma lowerSemicontinuousAt_canonicalExt_of_mem {E : Type*} [TopologicalSpace E]
    {C : Set E} {f : E → ℝ} {z : E} (hz : z ∈ C) (hf : LowerSemicontinuousAt f z) :
    LowerSemicontinuousAt (canonicalExt C f) z := by
  intro a ha; rw [canonicalExt_of_mem hz] at ha
  induction a using EReal.rec with
  | bot => exact Filter.Eventually.of_forall fun _ ↦
      bot_lt_iff_ne_bot.mpr (canonicalExt_ne_bot C f _)
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r =>
    filter_upwards [hf r (EReal.coe_lt_coe_iff.mp ha)] with y hy
    by_cases hyC : y ∈ C <;> [rw [canonicalExt_of_mem hyC]; rw [canonicalExt_of_notMem hyC]]
    · exact EReal.coe_lt_coe_iff.mpr hy
    · exact EReal.coe_lt_top r

private lemma lowerSemicontinuousAt_canonicalExt_iff_of_mem_interior {E : Type*}
    [TopologicalSpace E] {C : Set E} {f : E → ℝ} {z : E} (hz : z ∈ interior C) :
    LowerSemicontinuousAt (canonicalExt C f) z ↔ LowerSemicontinuousAt f z := by
  refine ⟨fun h r hr ↦ ?_, lowerSemicontinuousAt_canonicalExt_of_mem (interior_subset hz)⟩
  have hlt : (r : EReal) < canonicalExt C f z := by
    rw [canonicalExt_of_mem (interior_subset hz)]; exact EReal.coe_lt_coe_iff.mpr hr
  filter_upwards [h r hlt, mem_interior_iff_mem_nhds.mp hz] with y hy_lt hyC
  rw [canonicalExt_of_mem hyC] at hy_lt; exact EReal.coe_lt_coe_iff.mp hy_lt

private lemma upperSemicontinuousAt_canonicalExt_iff_of_mem_interior {E : Type*}
    [TopologicalSpace E] {C : Set E} {f : E → ℝ} {z : E} (hz : z ∈ interior C) :
    UpperSemicontinuousAt (canonicalExt C f) z ↔ UpperSemicontinuousAt f z := by
  have hC_nhds : C ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hz
  constructor
  · intro h r hr
    have hlt : canonicalExt C f z < (r : EReal) := by
      rw [canonicalExt_of_mem (interior_subset hz)]; exact EReal.coe_lt_coe_iff.mpr hr
    filter_upwards [h r hlt, hC_nhds] with y hy_lt hyC
    rw [canonicalExt_of_mem hyC] at hy_lt; exact EReal.coe_lt_coe_iff.mp hy_lt
  · intro h a ha; rw [canonicalExt_of_mem (interior_subset hz)] at ha
    induction a using EReal.rec with
    | bot => exact absurd ha (not_lt_of_ge bot_le)
    | top => filter_upwards [hC_nhds] with y hyC
             rw [canonicalExt_of_mem hyC]; exact EReal.coe_lt_top _
    | coe r => filter_upwards [h r (EReal.coe_lt_coe_iff.mp ha), hC_nhds] with y hy_lt hyC
               rw [canonicalExt_of_mem hyC]; exact EReal.coe_lt_coe_iff.mpr hy_lt

private lemma interior_nhds_continuousWithinAt {E : Type*} [TopologicalSpace E]
    {C : Set E} {f : E → ℝ} {z : E} (hz : z ∈ interior C) :
    ContinuousWithinAt f C z ↔ ContinuousAt f z := by
  rw [ContinuousWithinAt, ContinuousAt, nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hz)]

private lemma interior_nhds_lscWithinAt {E : Type*} [TopologicalSpace E]
    {C : Set E} {f : E → ℝ} {z : E} (hz : z ∈ interior C) :
    LowerSemicontinuousWithinAt f C z ↔ LowerSemicontinuousAt f z := by
  simp only [LowerSemicontinuousWithinAt, LowerSemicontinuousAt, SemicontinuousWithinAt,
    SemicontinuousAt, nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hz)]

private lemma interior_nhds_uscWithinAt {E : Type*} [TopologicalSpace E]
    {C : Set E} {f : E → ℝ} {z : E} (hz : z ∈ interior C) :
    UpperSemicontinuousWithinAt f C z ↔ UpperSemicontinuousAt f z := by
  simp only [UpperSemicontinuousWithinAt, UpperSemicontinuousAt, SemicontinuousWithinAt,
    SemicontinuousAt, nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hz)]

private lemma interior_sphere_part_inf (n : ℕ) (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hne : (interior C ∩ Metric.sphere 0 ρ).Nonempty) :
    (interior C ∩ sphereRationalPart n (by omega) ρ).Infinite ∧
      (interior C ∩ (Metric.sphere 0 ρ \ sphereRationalPart n (by omega) ρ)).Infinite := by
  have h := sphere_inter_open_infinite n hn hρ (isOpen_interior (s := C)) (by rwa [Set.inter_comm])
  exact ⟨by simpa [Set.inter_comm] using h.1, by simpa [Set.inter_comm] using h.2⟩

private lemma rem4_4_base {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {f : E → ℝ} (hbdd : Bornology.IsBounded C) (hne : C.Nonempty)
    (hconv : Convex ℝ C) (hsqc : StrongQuasiconvexOn Set.univ 2 f) :
    IsProper (canonicalExt C f) ∧ effectiveDomain (canonicalExt C f) = C ∧
      Bornology.IsBounded (effectiveDomain (canonicalExt C f)) ∧
      IsStronglyQuasiconvexERealOn 2 (canonicalExt C f) Set.univ :=
  ⟨canonicalExt_proper hne f, effectiveDomain_canonicalExt C f,
    (effectiveDomain_canonicalExt C f).symm ▸ hbdd,
    (isStronglyQuasiconvexERealOn_canonicalExt_iff (by norm_num)).mpr
      (strongQuasiconvexOn_on_subset hconv (Set.subset_univ C) hsqc)⟩

/-- Lower semicontinuous bounded-domain canonical `+\infty` extension on a bounded convex set `C`
whose interior meets `Metric.sphere 0 ρ`. -/
theorem rem4_4_g1 (n : ℕ) (hn : 2 ≤ n) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hbdd : Bornology.IsBounded C) (hconv : Convex ℝ C)
    (hne : (interior C ∩ Metric.sphere 0 ρ).Nonempty) :
    let f₁ := sphereJumpLsc (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ρ β
    let g₁ := canonicalExt C f₁
    IsProper g₁ ∧ effectiveDomain g₁ = C ∧ Bornology.IsBounded (effectiveDomain g₁) ∧
      IsStronglyQuasiconvexERealOn 2 g₁ Set.univ ∧
      (∀ z ∈ C ∩ Metric.sphere 0 ρ, LowerSemicontinuousWithinAt f₁ C z) ∧
      (∀ z ∈ C, LowerSemicontinuousAt g₁ z) ∧
      (∀ z ∈ interior C ∩ Metric.sphere 0 ρ,
        ¬ UpperSemicontinuousWithinAt f₁ C z ∧ ¬ UpperSemicontinuousAt g₁ z) ∧
      (interior C ∩ Metric.sphere 0 ρ).Infinite := by
  dsimp only; have hf₀ : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) := by fun_prop
  have hlsc₁ := sphereJumpLsc_lowerSemicontinuous (ρ := ρ) hβ.le hf₀
  obtain ⟨hp, hd, hbd, hs⟩ := rem4_4_base hbdd
    (let ⟨z, hz⟩ := hne; ⟨z, interior_subset hz.1⟩) hconv
    (sphereJumpLsc_strongQuasiconvexOn hβ.le (ex1_strongQuasiconvexOn n)
      (fun _ _ h ↦ sq_norm_mono h))
  exact ⟨hp, hd, hbd, hs, fun z _ ↦ LowerSemicontinuousAt.lowerSemicontinuousWithinAt C (hlsc₁ z),
    fun z hz ↦ lowerSemicontinuousAt_canonicalExt_of_mem hz (hlsc₁ z),
    fun z ⟨hzI, hzS⟩ ↦ have hnot := sphereJumpLsc_not_upperSemicontinuousAt hρ hβ hf₀ hzS
      ⟨fun h ↦ hnot ((interior_nhds_uscWithinAt hzI).mp h),
       fun h ↦ hnot ((upperSemicontinuousAt_canonicalExt_iff_of_mem_interior hzI).mp h)⟩,
    (interior_sphere_part_inf n hn hρ hne).1.mono (by
      rintro z ⟨hzI, hzD⟩; exact ⟨hzI, sphereRationalPart_subset_sphere n (by omega) ρ hzD⟩)⟩

/-- Upper semicontinuous bounded-domain canonical `+\infty` extension on a bounded convex set `C`
whose interior meets `Metric.sphere 0 ρ`. -/
theorem rem4_4_g2 (n : ℕ) (hn : 2 ≤ n) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hbdd : Bornology.IsBounded C) (hconv : Convex ℝ C)
    (hne : (interior C ∩ Metric.sphere 0 ρ).Nonempty) :
    let f₂ := sphereJumpUsc (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ρ β
    let g₂ := canonicalExt C f₂
    IsProper g₂ ∧ effectiveDomain g₂ = C ∧ Bornology.IsBounded (effectiveDomain g₂) ∧
      IsStronglyQuasiconvexERealOn 2 g₂ Set.univ ∧
      (∀ z ∈ interior C ∩ Metric.sphere 0 ρ,
        UpperSemicontinuousWithinAt f₂ C z ∧ ¬ LowerSemicontinuousWithinAt f₂ C z ∧
        UpperSemicontinuousAt g₂ z ∧ ¬ LowerSemicontinuousAt g₂ z) ∧
      (interior C ∩ Metric.sphere 0 ρ).Infinite := by
  dsimp only; have hf₀ : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) := by fun_prop
  have husc₂ := sphereJumpUsc_upperSemicontinuous (ρ := ρ) hβ.le hf₀
  obtain ⟨hp, hd, hbd, hs⟩ := rem4_4_base hbdd
    (let ⟨z, hz⟩ := hne; ⟨z, interior_subset hz.1⟩) hconv
    (sphereJumpUsc_strongQuasiconvexOn hβ.le (ex1_strongQuasiconvexOn n)
      (fun _ _ h ↦ sq_norm_mono h))
  exact ⟨hp, hd, hbd, hs,
    fun z ⟨hzI, hzS⟩ ↦ have hnot := sphereJumpUsc_not_lowerSemicontinuousAt hρ hβ hf₀ hzS
      ⟨UpperSemicontinuousAt.upperSemicontinuousWithinAt C (husc₂ z),
       fun h ↦ hnot ((interior_nhds_lscWithinAt hzI).mp h),
       (upperSemicontinuousAt_canonicalExt_iff_of_mem_interior hzI).mpr (husc₂ z),
       fun h ↦ hnot ((lowerSemicontinuousAt_canonicalExt_iff_of_mem_interior hzI).mp h)⟩,
    (interior_sphere_part_inf n hn hρ hne).1.mono (by
      rintro z ⟨hzI, hzD⟩; exact ⟨hzI, sphereRationalPart_subset_sphere n (by omega) ρ hzD⟩)⟩

/-- Mixed-semicontinuity bounded-domain canonical `+\infty` extension on a bounded convex set `C`
whose interior meets `Metric.sphere 0 ρ`. -/
theorem rem4_4_g3 (n : ℕ) (hn : 2 ≤ n) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hbdd : Bornology.IsBounded C) (hconv : Convex ℝ C)
    (hne : (interior C ∩ Metric.sphere 0 ρ).Nonempty) :
    let D₀ := sphereRationalPart n (by omega) ρ
    let f₃ := sphereJumpMixed (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) D₀ ρ β
    let g₃ := canonicalExt C f₃
    IsProper g₃ ∧ effectiveDomain g₃ = C ∧ Bornology.IsBounded (effectiveDomain g₃) ∧
      IsStronglyQuasiconvexERealOn 2 g₃ Set.univ ∧
      (∀ z ∈ interior C ∩ {z | ‖z‖ ≠ ρ}, ContinuousWithinAt f₃ C z ∧ ContinuousAt g₃ z) ∧
      (∀ z ∈ interior C ∩ D₀,
        LowerSemicontinuousWithinAt f₃ C z ∧ ¬ UpperSemicontinuousWithinAt f₃ C z ∧
        LowerSemicontinuousAt g₃ z ∧ ¬ UpperSemicontinuousAt g₃ z) ∧
      (∀ z ∈ interior C ∩ (Metric.sphere 0 ρ \ D₀),
        UpperSemicontinuousWithinAt f₃ C z ∧ ¬ LowerSemicontinuousWithinAt f₃ C z ∧
        UpperSemicontinuousAt g₃ z ∧ ¬ LowerSemicontinuousAt g₃ z) ∧
      (interior C ∩ D₀).Infinite ∧ (interior C ∩ (Metric.sphere 0 ρ \ D₀)).Infinite := by
  dsimp only; have hf₀ : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) := by fun_prop
  let D₀ := sphereRationalPart n (by omega) ρ
  have hD₀ : D₀ ⊆ Metric.sphere 0 ρ := sphereRationalPart_subset_sphere n (by omega) ρ
  have hinf := interior_sphere_part_inf n hn hρ hne
  obtain ⟨hp, hd, hbd, hs⟩ := rem4_4_base hbdd
    (let ⟨z, hz⟩ := hne; ⟨z, interior_subset hz.1⟩) hconv
    (sphereJumpMixed_strongQuasiconvexOn hD₀ hρ hβ.le (ex1_strongQuasiconvexOn n)
      (fun _ _ h ↦ sq_norm_mono h))
  refine ⟨hp, hd, hbd, hs,
    fun z ⟨hzI, hzNe⟩ ↦
      have hcf := ((sphereJumpMixed_continuousOn hD₀ hf₀ (β := β)) z hzNe).continuousAt
        ((isClosed_eq continuous_norm continuous_const).isOpen_compl.mem_nhds hzNe)
      ⟨(interior_nhds_continuousWithinAt hzI).mpr hcf,
       continuousAt_iff_lower_upperSemicontinuousAt.mpr
         ⟨(lowerSemicontinuousAt_canonicalExt_iff_of_mem_interior hzI).mpr
            hcf.lowerSemicontinuousAt,
          (upperSemicontinuousAt_canonicalExt_iff_of_mem_interior hzI).mpr
            hcf.upperSemicontinuousAt⟩⟩,
    fun z ⟨hzI, hzD₀⟩ ↦
      have hlsc := sphereJumpMixed_lowerSemicontinuousAt (ρ := ρ) hβ.le hf₀ hzD₀
      have hnot := sphereJumpMixed_not_upperSemicontinuousAt hD₀ hρ hβ hf₀ hzD₀
      ⟨hlsc.lowerSemicontinuousWithinAt _, fun h ↦ hnot ((interior_nhds_uscWithinAt hzI).mp h),
       (lowerSemicontinuousAt_canonicalExt_iff_of_mem_interior hzI).mpr hlsc,
       fun h ↦ hnot ((upperSemicontinuousAt_canonicalExt_iff_of_mem_interior hzI).mp h)⟩,
    fun z ⟨hzI, hzD₁⟩ ↦
      have husc := sphereJumpMixed_upperSemicontinuousAt (ρ := ρ) hβ.le hf₀ hzD₁
      have hnot := sphereJumpMixed_not_lowerSemicontinuousAt hρ hβ hf₀ hzD₁
      ⟨husc.upperSemicontinuousWithinAt _, fun h ↦ hnot ((interior_nhds_lscWithinAt hzI).mp h),
       (upperSemicontinuousAt_canonicalExt_iff_of_mem_interior hzI).mpr husc,
       fun h ↦ hnot ((lowerSemicontinuousAt_canonicalExt_iff_of_mem_interior hzI).mp h)⟩,
    hinf.1, hinf.2⟩

/-- Combined bounded-domain extensions on a bounded convex set `C` whose interior meets
`Metric.sphere 0 ρ`. -/
theorem rem4_4 (n : ℕ) (hn : 2 ≤ n) {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hbdd : Bornology.IsBounded C) (hconv : Convex ℝ C)
    (hne : (interior C ∩ Metric.sphere 0 ρ).Nonempty) :
    let D₀ := sphereRationalPart n (by omega) ρ
    let f₁ := sphereJumpLsc (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ρ β
    let f₂ := sphereJumpUsc (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) ρ β
    let f₃ := sphereJumpMixed (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) D₀ ρ β
    let g₁ := canonicalExt C f₁; let g₂ := canonicalExt C f₂; let g₃ := canonicalExt C f₃
    (IsProper g₁ ∧ effectiveDomain g₁ = C ∧ Bornology.IsBounded (effectiveDomain g₁) ∧
      IsStronglyQuasiconvexERealOn 2 g₁ Set.univ ∧
      (∀ z ∈ C ∩ Metric.sphere 0 ρ, LowerSemicontinuousWithinAt f₁ C z) ∧
      (∀ z ∈ C, LowerSemicontinuousAt g₁ z) ∧
      (∀ z ∈ interior C ∩ Metric.sphere 0 ρ,
        ¬ UpperSemicontinuousWithinAt f₁ C z ∧ ¬ UpperSemicontinuousAt g₁ z) ∧
      (interior C ∩ Metric.sphere 0 ρ).Infinite) ∧
    (IsProper g₂ ∧ effectiveDomain g₂ = C ∧ Bornology.IsBounded (effectiveDomain g₂) ∧
      IsStronglyQuasiconvexERealOn 2 g₂ Set.univ ∧
      (∀ z ∈ interior C ∩ Metric.sphere 0 ρ,
        UpperSemicontinuousWithinAt f₂ C z ∧ ¬ LowerSemicontinuousWithinAt f₂ C z ∧
        UpperSemicontinuousAt g₂ z ∧ ¬ LowerSemicontinuousAt g₂ z) ∧
      (interior C ∩ Metric.sphere 0 ρ).Infinite) ∧
    (IsProper g₃ ∧ effectiveDomain g₃ = C ∧ Bornology.IsBounded (effectiveDomain g₃) ∧
      IsStronglyQuasiconvexERealOn 2 g₃ Set.univ ∧
      (∀ z ∈ interior C ∩ {z | ‖z‖ ≠ ρ}, ContinuousWithinAt f₃ C z ∧ ContinuousAt g₃ z) ∧
      (∀ z ∈ interior C ∩ D₀,
        LowerSemicontinuousWithinAt f₃ C z ∧ ¬ UpperSemicontinuousWithinAt f₃ C z ∧
        LowerSemicontinuousAt g₃ z ∧ ¬ UpperSemicontinuousAt g₃ z) ∧
      (∀ z ∈ interior C ∩ (Metric.sphere 0 ρ \ D₀),
        UpperSemicontinuousWithinAt f₃ C z ∧ ¬ LowerSemicontinuousWithinAt f₃ C z ∧
        UpperSemicontinuousAt g₃ z ∧ ¬ LowerSemicontinuousAt g₃ z) ∧
      (interior C ∩ D₀).Infinite ∧ (interior C ∩ (Metric.sphere 0 ρ \ D₀)).Infinite) :=
  ⟨rem4_4_g1 n hn hρ hβ hbdd hconv hne, rem4_4_g2 n hn hρ hβ hbdd hconv hne,
    rem4_4_g3 n hn hρ hβ hbdd hconv hne⟩

end BoundedEffectiveDomain

/-! ### 6. Invertible Affine Transformations -/

section AffineTransform

/-- Pullback of `f : E → ℝ` under the inverse of an invertible affine map `x ↦ A x + b`. -/
def affineConj {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E ≃ₗ[ℝ] E) (b : E) (f : E → ℝ) (z : E) : ℝ := f (A.symm (z - b))

/-- Definitional unfolding of `affineConj`. -/
theorem affineConj_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E ≃ₗ[ℝ] E) (b : E) (f : E → ℝ) (z : E) :
    affineConj A b f z = f (A.symm (z - b)) := rfl

/-- Evaluation formula for `affineConj`. -/
@[simp, grind =] theorem affineConj_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E ≃ₗ[ℝ] E) (b : E) (f : E → ℝ) (z : E) :
    affineConj A b f z = f (A.symm (z - b)) := rfl

/-- Image of `C : Set E` under the invertible affine map `x ↦ A x + b`. -/
def affineImageSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E ≃ₗ[ℝ] E) (b : E) (C : Set E) : Set E := (fun x ↦ A x + b) '' C

/-- Definitional unfolding of `affineImageSet`. -/
theorem affineImageSet_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : E ≃ₗ[ℝ] E) (b : E) (C : Set E) :
    affineImageSet A b C = (fun x ↦ A x + b) '' C := rfl

/-- Membership characterization for `affineImageSet`. -/
@[simp, grind =] theorem mem_affineImageSet_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E ≃ₗ[ℝ] E} {b : E} {C : Set E} {z : E} :
    z ∈ affineImageSet A b C ↔ A.symm (z - b) ∈ C :=
  ⟨fun ⟨_, hx, h⟩ ↦ by subst h; simpa using hx, fun hz ↦ ⟨A.symm (z - b), hz, by simp⟩⟩

/-- The image of a convex set under an invertible affine map is convex. -/
theorem convex_affineImageSet {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : E ≃ₗ[ℝ] E} {b : E} {C : Set E} (hC : Convex ℝ C) :
    Convex ℝ (affineImageSet A b C) := by
  intro z hz w hw a c ha hc hac; rw [mem_affineImageSet_iff] at hz hw ⊢
  rw [show (a • z + c • w) - b = a • (z - b) + c • (w - b) by
    calc (a • z + c • w) - b = (a • z + c • w) - (a + c) • b := by rw [hac, one_smul]
      _ = a • (z - b) + c • (w - b) := by rw [add_smul]; module,
    map_add, map_smul, map_smul]
  exact hC hz hw ha hc hac

/-- Minimum modulus `inf {‖A⁻¹ v‖ | ‖v‖ = 1}` of `A.symm` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def minModulus {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) : ℝ :=
  sInf ((fun v ↦ ‖A.symm v‖) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- Definitional unfolding of `minModulus`. -/
theorem minModulus_def {n : ℕ} (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    minModulus A =
      sInf ((fun v ↦ ‖A.symm v‖) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := rfl

private lemma isCompact_image_norm_symm {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsCompact ((fun v ↦ ‖A.symm v‖) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).image (continuous_norm.comp
    (LinearMap.continuous_of_finiteDimensional
      (A.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))))

/-- For `1 ≤ n` and any linear automorphism `A`, `0 < minModulus A`. -/
theorem minModulus_pos {n : ℕ} (hn : 1 ≤ n)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) : 0 < minModulus A := by
  obtain ⟨v, hv_sph, hv_eq⟩ := IsCompact.sInf_mem (isCompact_image_norm_symm A)
    (Set.Nonempty.image _ ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ),
      mem_sphere0_iff.mpr (by rw [PiLp.norm_single]; norm_num)⟩)
  rw [minModulus_def, ← hv_eq]
  have hv_ne : v ≠ 0 := fun h ↦ by rw [mem_sphere0_iff, h, norm_zero] at hv_sph; norm_num at hv_sph
  exact norm_pos_iff.mpr fun h ↦ hv_ne (A.symm.injective (by simpa using h))

/-- For any dimension `n`, `minModulus A * ‖v‖ ≤ ‖A.symm v‖` holds for every vector `v`. -/
theorem minModulus_mul_norm_le {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) : minModulus A * ‖v‖ ≤ ‖A.symm v‖ := by
  by_cases hv : v = 0; · subst hv; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u := ‖v‖⁻¹ • v
  have hle : minModulus A ≤ ‖A.symm u‖ := csInf_le (isCompact_image_norm_symm A).bddBelow
    ⟨u, mem_sphere0_iff.mpr (by rw [norm_smul, Real.norm_of_nonneg (by positivity)]
                                exact inv_mul_cancel₀ hv_pos.ne'), rfl⟩
  rw [show ‖A.symm u‖ = ‖v‖⁻¹ * ‖A.symm v‖ by
    dsimp [u]; rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]] at hle
  have hmul := mul_le_mul_of_nonneg_right hle hv_pos.le
  rwa [mul_comm (‖v‖⁻¹), mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one] at hmul

/-- Invertible affine change of variables on `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) preserves strong
quasiconvexity with explicit modulus `γ * (minModulus A) ^ 2`. -/
theorem prop4_pos_dim {n : ℕ} (hn : 1 ≤ n)
    {C : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hf : StrongQuasiconvexOn C γ f)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) :
    StrongQuasiconvexOn (affineImageSet A b C) (γ * (minModulus A) ^ 2) (affineConj A b f) := by
  rw [strongQuasiconvexOn_iff]
  refine ⟨convex_affineImageSet hf.convex, fun z hz w hw t ht0 ht1 ↦ ?_⟩
  rw [mem_affineImageSet_iff] at hz hw; let x := A.symm (z - b); let y := A.symm (w - b)
  have hcomb : A.symm ((z + t • (w - z)) - b) = x + t • (y - x) := by
    dsimp [x, y]; rw [show (z + t • (w - z)) - b = (z - b) + t • ((w - b) - (z - b)) by module,
      map_add, map_smul, map_sub A.symm (w - b) (z - b)]
  have hsq_le : (minModulus A) ^ 2 * ‖w - z‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
    rw [show y - x = A.symm (w - z) by
      dsimp [x, y]; rw [← map_sub, show (w - b) - (z - b) = w - z by module], ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (minModulus_pos hn A).le (norm_nonneg _))
      (minModulus_mul_norm_le A _) 2
  have hdrop : γ * (minModulus A) ^ 2 / 2 * t * (1 - t) * ‖w - z‖ ^ 2 ≤
      γ / 2 * t * (1 - t) * ‖y - x‖ ^ 2 :=
    by nlinarith [show 0 ≤ γ / 2 * t * (1 - t) by have := sub_nonneg.mpr ht1; positivity]
  have hineq := strongQuasiconvexOn_ineq hf hz hw ht0 ht1
  rw [affineConj_apply, hcomb]; change _ ≤ max (f x) (f y) - _; linarith

/-- Invertible affine change of variables on `EuclideanSpace ℝ (Fin n)` preserves strong
quasiconvexity on `affineImageSet A b C` for all dimensions `n`. -/
theorem prop4 {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ : ℝ} (hγ : 0 < γ) (hf : StrongQuasiconvexOn C γ f)
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) :
    ∃ γ' > 0, StrongQuasiconvexOn (affineImageSet A b C) γ' (affineConj A b f) := by
  by_cases hn : 1 ≤ n
  · exact ⟨γ * (minModulus A) ^ 2, mul_pos hγ (sq_pos_of_pos (minModulus_pos hn A)),
      prop4_pos_dim hn hγ hf A b⟩
  · have hn0 : n = 0 := by omega
    subst hn0; refine ⟨γ, hγ, strongQuasiconvexOn_iff.mpr
      ⟨convex_affineImageSet hf.convex, fun z _ w _ _ _ _ ↦ by rw [Subsingleton.elim w z]; simp⟩⟩

end AffineTransform

end Papers.arxiv_2512_03934
