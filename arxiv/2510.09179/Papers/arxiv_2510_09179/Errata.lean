module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Ngoc Kien, Nguyen Van Tuyen, Tran Van
   Nghi, "Directional Subdifferentials at Infinity and Its Applications", arXiv:2510.09179,
   https://arxiv.org/abs/2510.09179. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.InfinitySubdiff

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Compiled-Source Discrepancies and Sharp Repairs for arXiv:2510.09179

Formalization of four compiled-source discrepancies in `arXiv:2510.09179v1`
(*Directional Subdifferentials at Infinity and Its Applications*, Kien–Tuyen–Nghi) together with
genuine-carrier counterexamples on `EuclideanSpace ℝ (Fin 2)` and sharp repairs under standard
Lean axioms:

1. **Proposition 3.3 (`\label{pro36}`)**: the proof assumes `x_k ∈ bd Ω` and local closedness of
   `Ω` imply `x_k ∈ Ω`. For the open (hence locally closed) unbounded first quadrant
   `Ω = (0, ∞) × (0, ∞)` and `u = (1, 0)`, we have `u ∈ Ω^∞ ∩ 𝕊` and `u ∈ (bd Ω)^∞`, yet
   `N_Ω(∞; u) = {0}`. Under `IsClosed Ω`, the equivalence holds via
   `VariationalAnalysis.innerDirInfNormalCone_ne_singleton_zero_iff`.
2. **Example 4.3 (`\label{Example-4.3}`, lines 898–902)**: for `f(x₁, x₂) = x₁² + e^{x₂}` and
   `u = (1, 0)`, the compiled example claims that for **any** `δ > 0`, `inf_{V_δ(u)} f(x) = 0`
   and `argmin_{x ∈ V_δ(u)} f(x) = ∅`. For `0 < δ < √2` (e.g., `δ = 1 / 2`), every `x ∈ V_δ(u)`
   has `x₁ ≥ (1 - δ)‖x‖ > 0`, so `inf_{V_δ(u)} f(x) ≥ e⁻¹ > 0` and `argmin_{x ∈ V_δ(u)} f(x)` is
   nonempty; the conclusion holds for `δ ≥ √2` (`example_4_3`).
3. **Example after Corollary 4.5 (`\label{Cor-n-1}`)**: for `f(x₁, x₂) = x₁² + e^{x₂}` and
   `u = (±1, 0)`, the compiled example writes `∂^∞ f(∞; u) = ℝ × {0}` and claims
   `∂^∞ f(∞; u) ∩ u^⊥ = {0}`. In fact `∂^∞ f(∞; (1, 0)) = [0, ∞) × [0, ∞)` and
   `∂^∞ f(∞; (-1, 0)) = (-∞, 0] × [0, ∞)`, so `(0, 1) ∈ ∂^∞ f(∞; u) ∩ u^⊥` and the
   qualification condition fails.
4. **Example after Theorem 4.6 (`\label{Theorem3.3}`)**: for `f(x₁, x₂) = e^{-x₁} + (x₂ - x₁)²`
   and `Ω = {x ∈ ℝ² | x₁ = 0}`, the example omits checking
   `∂^∞ f(∞; u) ∩ (-N_Ω(∞; u)) = {0}` for `u = (0, ±1)`. Along `x_k = (-2 log(k + 1), ±(k + 1))`
   with `t_k = (k + 1)⁻²`, `(-1, 0)` lies in `∂^∞ f(∞; u) ∩ (-N_Ω(∞; u))`, so the qualification
   fails.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology Pointwise InnerProductSpace

namespace Papers.arxiv_2510_09179

/-! ### Common Planar Helpers -/

/-- The two-dimensional Euclidean space `ℝ²`. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- First standard unit basis vector `(1, 0)` in `ℝ²`. -/
noncomputable def dirE1 : R2 := EuclideanSpace.single 0 (1 : ℝ)

/-- Second standard unit basis vector `(0, 1)` in `ℝ²`. -/
noncomputable def dirE2 : R2 := EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem dirE1_apply_zero : dirE1 0 = 1 := by simp [dirE1]
@[simp] theorem dirE1_apply_one : dirE1 1 = 0 := by simp [dirE1]
@[simp] theorem dirE2_apply_zero : dirE2 0 = 0 := by simp [dirE2]
@[simp] theorem dirE2_apply_one : dirE2 1 = 1 := by simp [dirE2]
@[simp] theorem norm_dirE1 : ‖dirE1‖ = 1 := by simp [dirE1]
@[simp] theorem norm_dirE2 : ‖dirE2‖ = 1 := by simp [dirE2]
/-- Norm of `-dirE1` in `ℝ²`. -/
theorem norm_neg_dirE1 : ‖-dirE1‖ = 1 := by simp

/-- Norm of `-dirE2` in `ℝ²`. -/
theorem norm_neg_dirE2 : ‖-dirE2‖ = 1 := by simp

private noncomputable def mkR2 (a b : ℝ) : R2 := a • dirE1 + b • dirE2
@[simp] private lemma mkR2_apply_zero (a b : ℝ) : mkR2 a b 0 = a := by simp [mkR2]
@[simp] private lemma mkR2_apply_one (a b : ℝ) : mkR2 a b 1 = b := by simp [mkR2]
private lemma ext_R2 {x y : R2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma tendsto_R2_of_coords {u : ℕ → R2} {ξ : R2}
    (h0 : Tendsto (fun k ↦ u k 0) atTop (𝓝 (ξ 0)))
    (h1 : Tendsto (fun k ↦ u k 1) atTop (𝓝 (ξ 1))) : Tendsto u atTop (𝓝 ξ) := by
  have hu : u = fun k ↦ (u k 0) • dirE1 + (u k 1) • dirE2 :=
    funext fun k ↦ ext_R2 (by simp) (by simp)
  rw [hu, (ext_R2 (by simp) (by simp) : ξ = (ξ 0) • dirE1 + (ξ 1) • dirE2)]
  exact (h0.smul_const dirE1).add (h1.smul_const dirE2)

private lemma abs_apply_le_norm (x : R2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
private lemma norm_le_abs_sum (x : R2) : ‖x‖ ≤ |x 0| + |x 1| := by
  calc ‖x‖ = ‖x 0 • dirE1 + x 1 • dirE2‖ := congrArg norm (ext_R2 (by simp) (by simp))
    _ ≤ ‖x 0 • dirE1‖ + ‖x 1 • dirE2‖ := norm_add_le _ _
    _ = |x 0| + |x 1| := by simp [norm_smul, Real.norm_eq_abs]

private lemma tendsto_nat_add_one : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
  tendsto_atTop_mono (fun k ↦ by linarith) tendsto_natCast_atTop_atTop
private lemma tendsto_inv_nat_add_one : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_nat_add_one
private lemma tendsto_inv_sq_nat_add_one :
    Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_nat_add_one)
private lemma tendsto_log_div_nat_add_one :
    Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 1) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
  ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_nat_add_one).congr
    fun k ↦ by simp

private lemma dirTendstoAtInf_coord (i : Fin 2) (s c a : ℝ) (hs : s = 1 ∨ s = -1) :
    dirTendstoAtInf
      (fun k : ℕ ↦ (s * ((k : ℝ) + 1)) • EuclideanSpace.single i (1 : ℝ) +
        (c + a * Real.log ((k : ℝ) + 1)) • EuclideanSpace.single (1 - i) (1 : ℝ))
      (s • EuclideanSpace.single i (1 : ℝ)) := by
  let ei : R2 := EuclideanSpace.single i (1 : ℝ)
  let ej : R2 := EuclideanSpace.single (1 - i) (1 : ℝ)
  let x : ℕ → R2 := fun k ↦ (s * ((k : ℝ) + 1)) • ei + (c + a * Real.log ((k : ℝ) + 1)) • ej
  let n : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hn_pos : ∀ k, 0 < n k := fun k ↦ by dsimp [n]; positivity
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hei_norm : ‖ei‖ = 1 := by simp [ei]
  have hej_norm : ‖ej‖ = 1 := by simp [ej]
  have hne : 1 - i ≠ i := by fin_cases i <;> decide
  have hx_i : ∀ k, x k i = s * n k := fun k ↦ by simp [x, n, ei, ej, hne]
  have hx_j : ∀ k, x k (1 - i) = c + a * Real.log (n k) := fun k ↦ by
    simp [x, n, ei, ej, hne.symm]
  have hge : ∀ k, n k ≤ ‖x k‖ := fun k ↦ by
    have h0 := abs_apply_le_norm (x k) i
    rwa [hx_i, abs_mul, hs_abs, one_mul, abs_of_pos (hn_pos k)] at h0
  refine ⟨tendsto_atTop_mono hge tendsto_nat_add_one, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlog_abs : Tendsto (fun k ↦ |Real.log (n k)| / n k) atTop (𝓝 0) :=
    (by simpa [n] using tendsto_log_div_nat_add_one.abs :
        Tendsto (fun k ↦ |Real.log (n k) / n k|) atTop (𝓝 0)).congr fun k ↦ by
      rw [abs_div, abs_of_pos (hn_pos k)]
  have hlim0 : Tendsto (fun k : ℕ ↦ 2 * (|c| * (n k)⁻¹ + |a| * (|Real.log (n k)| / n k)))
      atTop (𝓝 0) := by
    simpa [n] using
      ((tendsto_inv_nat_add_one.const_mul |c|).add (hlog_abs.const_mul |a|)).const_mul 2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim0
  have hnk : 0 < n k := hn_pos k
  have hxk_pos : 0 < ‖x k‖ := lt_of_lt_of_le hnk (hge k)
  have hsum_ij : |x k i| + |x k (1 - i)| = |x k 0| + |x k 1| := by
    fin_cases i <;> simp [add_comm]
  have hnorm_sub : |n k - ‖x k‖| ≤ |c| + |a| * |Real.log (n k)| := by
    have hsum := norm_le_abs_sum (x k)
    rw [← hsum_ij, hx_i, hx_j, abs_mul, hs_abs, one_mul, abs_of_pos hnk] at hsum
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hge k))]
    linarith [abs_add_le c (a * Real.log (n k)), abs_mul a (Real.log (n k))]
  have hvec_norm : ‖x k - ‖x k‖ • (s • ei)‖ ≤ 2 * (|c| + |a| * |Real.log (n k)|) := by
    have hdiff : x k - ‖x k‖ • (s • ei) =
        (s * (n k - ‖x k‖)) • ei + (c + a * Real.log (n k)) • ej := by dsimp [x, n]; module
    rw [hdiff]
    have htri := norm_add_le ((s * (n k - ‖x k‖)) • ei) ((c + a * Real.log (n k)) • ej)
    simp only [norm_smul, hei_norm, hej_norm, mul_one, Real.norm_eq_abs, abs_mul, hs_abs,
      one_mul] at htri
    linarith [abs_add_le c (a * Real.log (n k)), abs_mul a (Real.log (n k))]
  have hrew : ‖x k‖⁻¹ • x k - s • ei = ‖x k‖⁻¹ • (x k - ‖x k‖ • (s • ei)) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hxk_pos.ne', one_smul]
  rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxk_pos.le)]
  calc ‖x k‖⁻¹ * ‖x k - ‖x k‖ • (s • ei)‖
      ≤ (n k)⁻¹ * (2 * (|c| + |a| * |Real.log (n k)|)) :=
        mul_le_mul (inv_anti₀ hnk (hge k)) hvec_norm (norm_nonneg _) (inv_nonneg.2 hnk.le)
    _ = 2 * (|c| * (n k)⁻¹ + |a| * (|Real.log (n k)| / n k)) := by ring

private lemma dirTendstoAtInf_axis_one_const_add_log (s c a : ℝ) (hs : s = 1 ∨ s = -1) :
    dirTendstoAtInf (fun k : ℕ ↦ mkR2 (s * ((k : ℝ) + 1)) (c + a * Real.log ((k : ℝ) + 1)))
      (s • dirE1) := by simpa [mkR2, dirE1, dirE2] using dirTendstoAtInf_coord 0 s c a hs

private lemma dirTendstoAtInf_axis_one (s a : ℝ) (hs : s = 1 ∨ s = -1) :
    dirTendstoAtInf (fun k : ℕ ↦ mkR2 (s * ((k : ℝ) + 1)) (a * Real.log ((k : ℝ) + 1)))
      (s • dirE1) := by simpa [zero_add] using dirTendstoAtInf_axis_one_const_add_log s 0 a hs

private lemma dirTendstoAtInf_axis_two (s a : ℝ) (hs : s = 1 ∨ s = -1) :
    dirTendstoAtInf (fun k : ℕ ↦ mkR2 (a * Real.log ((k : ℝ) + 1)) (s * ((k : ℝ) + 1)))
      (s • dirE2) := by
  have h := dirTendstoAtInf_coord 1 s 0 a hs
  simp only [Fin.isValue, sub_self, zero_add] at h
  exact ⟨h.1.congr fun k ↦ by dsimp [mkR2, dirE1, dirE2]; rw [add_comm],
    h.2.congr fun k ↦ by dsimp [mkR2, dirE1, dirE2]; rw [add_comm]⟩

private lemma hasFDerivAt_proj (i : Fin 2) (x : R2) :
    HasFDerivAt (fun z : R2 ↦ z i) (EuclideanSpace.proj i : R2 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).hasFDerivAt
private lemma innerSL_mkR2_apply (a b : ℝ) (v : R2) :
    innerSL ℝ (mkR2 a b) v = a * v 0 + b * v 1 := by
  simp [mkR2, innerSL_apply_apply, dirE1, dirE2, EuclideanSpace.inner_single_left]
private lemma innerSL_eq_iff {ξ η : R2} : innerSL ℝ ξ = innerSL ℝ η ↔ ξ = η := by
  refine ⟨fun h ↦ ext_R2 ?_ ?_, fun h ↦ h ▸ rfl⟩
  · simpa [innerSL_apply_apply, dirE1, EuclideanSpace.inner_single_right] using
      congrArg (· dirE1) h
  · simpa [innerSL_apply_apply, dirE2, EuclideanSpace.inner_single_right] using
      congrArg (· dirE2) h
private lemma innerFrechetSubdiff_eq_singleton_of_hasFDerivAt {g : R2 → ℝ} {grad : R2 → R2}
    (hg : ∀ x, HasFDerivAt g (innerSL ℝ (grad x)) x) (x : R2) :
    innerFrechetSubdiff (fun z ↦ (g z : EReal)) x = {grad x} := by
  ext ξ; rw [mem_innerFrechetSubdiff_iff, (hg x).frechetSubdiff_coe_eq_singleton,
    mem_singleton_iff, mem_singleton_iff, innerSL_eq_iff]
private lemma innerLimitingSubdiff_eq_singleton_of_contDiff {g : R2 → ℝ} {grad : R2 → R2}
    (hcd : ContDiff ℝ 1 g) (hg : ∀ x, HasFDerivAt g (innerSL ℝ (grad x)) x) (x : R2) :
    innerLimitingSubdiff (fun z ↦ (g z : EReal)) x = {grad x} := by
  ext ξ; rw [mem_innerLimitingSubdiff_iff, limitingSubdiff_coe_eq_singleton_of_contDiffAt
    hcd.contDiffAt, (hg x).fderiv, mem_singleton_iff, mem_singleton_iff, innerSL_eq_iff]

/-! ### Erratum 1: Proposition 3.3 (`\label{pro36}`) -/

/-- Open first quadrant `(0, ∞) × (0, ∞)` in `ℝ²`. -/
def openFirstQuadrant : Set R2 := {x : R2 | 0 < x 0 ∧ 0 < x 1}

theorem isOpen_openFirstQuadrant : IsOpen openFirstQuadrant :=
  (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous)
theorem isLocallyClosed_openFirstQuadrant : IsLocallyClosed openFirstQuadrant :=
  isOpen_openFirstQuadrant.isLocallyClosed

theorem not_isBounded_openFirstQuadrant : ¬ Bornology.IsBounded openFirstQuadrant := by
  rw [isBounded_iff_forall_norm_le]; rintro ⟨R, hR⟩
  obtain ⟨k, hk⟩ := exists_nat_gt R
  let x : R2 := mkR2 ((k : ℝ) + 1) 1
  have h1 : (k : ℝ) + 1 ≤ ‖x‖ := by
    simpa [x, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)] using
      abs_apply_le_norm x 0
  linarith [hR x ⟨by dsimp [x]; simp only [mkR2_apply_zero]; positivity, by simp [x]⟩]

theorem dirE1_mem_asymptoticCone_openFirstQuadrant :
    dirE1 ∈ asymptoticCone ℝ openFirstQuadrant := by
  rw [mem_asymptoticCone_iff_exists_seq_of_norm_eq_one norm_dirE1]
  have hdir := dirTendstoAtInf_axis_one 1 1 (Or.inl rfl)
  simp only [one_mul, one_smul] at hdir
  refine ⟨fun k ↦ mkR2 (((k + 2 : ℕ) : ℝ) + 1) (Real.log (((k + 2 : ℕ) : ℝ) + 1)),
    fun k ↦ ⟨by simp only [mkR2_apply_zero]; positivity, ?_⟩,
    hdir.1.comp (tendsto_add_atTop_nat 2), hdir.2.comp (tendsto_add_atTop_nat 2)⟩
  simpa using Real.log_pos (by exact_mod_cast (show 1 < (k + 2) + 1 by omega))

theorem dirE1_mem_asymptoticCone_frontier_openFirstQuadrant :
    dirE1 ∈ asymptoticCone ℝ (frontier openFirstQuadrant) := by
  rw [mem_asymptoticCone_iff_exists_seq_of_norm_eq_one norm_dirE1]
  have hdir := dirTendstoAtInf_axis_one 1 0 (Or.inl rfl)
  simp only [one_mul, zero_mul, one_smul] at hdir
  refine ⟨fun k ↦ mkR2 ((k : ℝ) + 1) 0, fun k ↦ ?_, hdir.1, hdir.2⟩
  rw [frontier_eq_closure_inter_closure, mem_inter_iff]
  refine ⟨Metric.mem_closure_iff.2 fun ε hε ↦ ⟨mkR2 ((k : ℝ) + 1) (ε / 2),
    ⟨by simp only [mkR2_apply_zero]; positivity, by simp [half_pos hε]⟩, ?_⟩,
    subset_closure (by simp [openFirstQuadrant])⟩
  have hdiff : mkR2 ((k : ℝ) + 1) (ε / 2) - mkR2 ((k : ℝ) + 1) 0 = (ε / 2) • dirE2 :=
    ext_R2 (by simp) (by simp)
  rw [dist_comm, dist_eq_norm, hdiff, norm_smul, norm_dirE2, mul_one,
    Real.norm_of_nonneg (half_pos hε).le]
  exact half_lt_self hε

theorem innerDirInfNormalCone_openFirstQuadrant_dirE1 :
    innerDirInfNormalCone openFirstQuadrant dirE1 = {0} := by
  rw [eq_singleton_iff_unique_mem]
  refine ⟨zero_mem_innerDirInfNormalCone_of_mem_asymptoticCone norm_dirE1
    dirE1_mem_asymptoticCone_openFirstQuadrant, ?_⟩
  rintro ξ ⟨x, d, hd, _, hd_lim⟩
  have hd0 : d = fun _ ↦ 0 := funext fun k ↦ by
    have hdk := hd k
    rw [mem_innerFrechetNormalCone_iff_exists_pos] at hdk
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_openFirstQuadrant (x k) hdk.1
    by_contra hdk0
    have hnorm_pos : 0 < ‖d k‖ := norm_pos_iff.2 hdk0
    obtain ⟨δ, hδ, hline⟩ := hdk.2 (‖d k‖ / 2) (half_pos hnorm_pos)
    let t : ℝ := min (r / (2 * ‖d k‖)) (δ / (2 * ‖d k‖))
    have ht : 0 < t := by positivity
    let y : R2 := x k + t • d k
    have hyx : ‖y - x k‖ = t * ‖d k‖ := by
      rw [show y - x k = t • d k by dsimp [y]; abel, norm_smul, Real.norm_of_nonneg ht.le]
    have hy_mem : y ∈ openFirstQuadrant := hball <| by
      rw [Metric.mem_ball, dist_eq_norm, hyx]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) hnorm_pos.le)
        (by have := hnorm_pos.ne'; field_simp; norm_num)
    have hy_δ : ‖y - x k‖ < δ := by
      rw [hyx]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le)
        (by have := hnorm_pos.ne'; field_simp; norm_num)
    have hineq := hline y hy_mem hy_δ
    rw [show y - x k = t • d k by dsimp [y]; abel, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ht.le] at hineq
    have hsq : t * ‖d k‖ * ‖d k‖ ≤ t * ‖d k‖ * (‖d k‖ / 2) := by linarith
    have hle : ‖d k‖ ≤ ‖d k‖ / 2 := (mul_le_mul_iff_right₀ (by positivity)).1 hsq
    linarith
  rw [hd0] at hd_lim
  exact tendsto_nhds_unique hd_lim tendsto_const_nhds

/-- Counterexample refuting Proposition 3.3 (`\label{pro36}`) for locally closed unbounded sets:
`openFirstQuadrant` is locally closed and unbounded with `dirE1 ∈ asymptoticCone ℝ Ω ∩ 𝕊` and
`dirE1 ∈ asymptoticCone ℝ (frontier Ω)`, yet `innerDirInfNormalCone Ω dirE1 = {0}`. -/
theorem erratum_pro36_counterexample :
    IsLocallyClosed openFirstQuadrant ∧
      ¬ Bornology.IsBounded openFirstQuadrant ∧
      dirE1 ∈ asymptoticCone ℝ openFirstQuadrant ∩ Metric.sphere 0 1 ∧
      dirE1 ∈ asymptoticCone ℝ (frontier openFirstQuadrant) ∧
      innerDirInfNormalCone openFirstQuadrant dirE1 = {0} :=
  ⟨isLocallyClosed_openFirstQuadrant, not_isBounded_openFirstQuadrant,
    ⟨dirE1_mem_asymptoticCone_openFirstQuadrant, by simp⟩,
    dirE1_mem_asymptoticCone_frontier_openFirstQuadrant,
    innerDirInfNormalCone_openFirstQuadrant_dirE1⟩
/-- Sharp repair of Proposition 3.3 (`\label{pro36}`): strengthening local closedness to
closedness (`IsClosed Ω`) restores `innerDirInfNormalCone Ω u ≠ {0} ↔ u ∈ (bd Ω)^∞`. -/
theorem erratum_pro36_repair_of_isClosed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] {Ω : Set H} (hΩ : IsClosed Ω) {u : H}
    (hu_sph : u ∈ Metric.sphere (0 : H) 1) (hu_cone : u ∈ asymptoticCone ℝ Ω) :
    innerDirInfNormalCone Ω u ≠ {0} ↔ u ∈ asymptoticCone ℝ (frontier Ω) :=
  innerDirInfNormalCone_ne_singleton_zero_iff hΩ hu_sph hu_cone

/-! ### Erratum 2: Example after Corollary 4.5 (`\label{Cor-n-1}`) -/

/-- Objective `f(x₁, x₂) = x₁² + e^{x₂}` from the example after Corollary 4.5. -/
noncomputable def fQuadExp (x : R2) : ℝ := (x 0) ^ 2 + Real.exp (x 1)

private noncomputable def gradFQuadExp (x : R2) : R2 := mkR2 (2 * x 0) (Real.exp (x 1))

private lemma contDiff_fQuadExp : ContDiff ℝ 1 fQuadExp :=
  ((EuclideanSpace.proj (0 : Fin 2)).contDiff.pow 2).add
    (Real.contDiff_exp.comp (EuclideanSpace.proj (1 : Fin 2)).contDiff)

private lemma hasFDerivAt_fQuadExp (x : R2) :
    HasFDerivAt fQuadExp (innerSL ℝ (gradFQuadExp x)) x := by
  have h := ((hasFDerivAt_proj 0 x).pow 2).add
    ((Real.hasDerivAt_exp (x 1)).hasFDerivAt.comp x (hasFDerivAt_proj 1 x))
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradFQuadExp, innerSL_mkR2_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    PiLp.proj_apply, smul_eq_mul]
  ring

private lemma innerDirInfLimitingSubdiff_fQuadExp_axis (s : ℝ) (hs : s = 1 ∨ s = -1) :
    innerDirInfLimitingSubdiff (fun x ↦ (fQuadExp x : EReal)) (s • dirE1) = ∅ := by
  rw [innerDirInfLimitingSubdiff_eq_limsup_frechet, eq_empty_iff_forall_notMem]
  rintro ξ ⟨x, ξs, hξs, hdir, hlim⟩
  have hξ_eq : ξs = fun k ↦ gradFQuadExp (x k) := funext fun k ↦ by
    simpa [innerFrechetSubdiff_eq_singleton_of_hasFDerivAt hasFDerivAt_fQuadExp] using hξs k
  have h0_lim : Tendsto (fun k ↦ 2 * x k 0) atTop (𝓝 (ξ 0)) :=
    (((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto ξ).comp hlim).congr fun k ↦ by
      simp [hξ_eq, gradFQuadExp]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (h0_lim.eventually (Metric.ball_mem_nhds (ξ 0) one_pos))
  have hx0_bdd : ∀ k ≥ N₁, |x k 0| ≤ |ξ 0| + 1 := fun k hk ↦ by
    have hb : |2 * x k 0 - ξ 0| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.1 (hN₁ k hk)
    have h2 : |2 * x k 0| ≤ |ξ 0| + 1 := by linarith [abs_sub_abs_le_abs_sub (2 * x k 0) (ξ 0)]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    linarith [abs_nonneg (x k 0)]
  have hdir0 : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 0) atTop (𝓝 s) := by
    have hc := ((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto (s • dirE1)).comp hdir.2
    simpa [Function.comp_def, PiLp.smul_apply, smul_eq_mul] using hc
  have hdir0_zero : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 0) atTop (𝓝 0) := by
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
      (hdir.1.eventually (eventually_gt_atTop (max (|ξ 0| + 1) 1)))
    refine squeeze_zero_norm' (eventually_atTop.2 ⟨max N₁ N₂, fun k hk ↦ ?_⟩)
      (by simpa using (tendsto_inv_atTop_zero.comp hdir.1).const_mul (|ξ 0| + 1))
    have hxk_pos : 0 < ‖x k‖ := lt_of_le_of_lt (le_trans zero_le_one (le_max_right _ _))
      (hN₂ k (le_of_max_le_right hk))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hxk_pos), mul_comm]
    exact mul_le_mul_of_nonneg_right (hx0_bdd k (le_of_max_le_left hk)) (inv_nonneg.2 hxk_pos.le)
  have hs0 : s = 0 := tendsto_nhds_unique hdir0 hdir0_zero
  rcases hs with rfl | rfl <;> norm_num at hs0

theorem innerDirInfLimitingSubdiff_fQuadExp_dirE1 :
    innerDirInfLimitingSubdiff (fun x ↦ (fQuadExp x : EReal)) dirE1 = ∅ := by
  simpa [one_smul] using innerDirInfLimitingSubdiff_fQuadExp_axis 1 (Or.inl rfl)

theorem innerDirInfLimitingSubdiff_fQuadExp_neg_dirE1 :
    innerDirInfLimitingSubdiff (fun x ↦ (fQuadExp x : EReal)) (-dirE1) = ∅ := by
  simpa [neg_one_smul] using innerDirInfLimitingSubdiff_fQuadExp_axis (-1) (Or.inr rfl)

private lemma innerDirInfHorizonSubdiff_fQuadExp_axis (s : ℝ) (hs : s = 1 ∨ s = -1) :
    innerDirInfHorizonSubdiff (fun x ↦ (fQuadExp x : EReal)) (s • dirE1) =
      {ξ : R2 | 0 ≤ s * ξ 0 ∧ 0 ≤ ξ 1} := by
  rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting
    (f := fun x ↦ (fQuadExp x : EReal))
    (continuous_coe_real_ereal.comp contDiff_fQuadExp.continuous).lowerSemicontinuous
    (fun _ ↦ EReal.coe_ne_bot _)]
  ext ξ
  simp only [innerLimitingSubdiff_eq_singleton_of_contDiff contDiff_fQuadExp hasFDerivAt_fQuadExp,
    mem_singleton_iff, mem_ofPred_eq]
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  constructor
  · rintro ⟨x, ξs, t, ht_pos, _, hξs, hdir, hlim⟩
    have hξ_eq : ξs = fun k ↦ gradFQuadExp (x k) := funext hξs
    have h0_lim : Tendsto (fun k ↦ t k * (2 * x k 0)) atTop (𝓝 (ξ 0)) :=
      (((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto ξ).comp hlim).congr fun k ↦ by
        simp [hξ_eq, gradFQuadExp]
    have h1_lim : Tendsto (fun k ↦ t k * Real.exp (x k 1)) atTop (𝓝 (ξ 1)) :=
      (((EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto ξ).comp hlim).congr fun k ↦ by
        simp [hξ_eq, gradFQuadExp]
    have hdir0 : Tendsto (fun k ↦ ‖x k‖⁻¹ * (s * x k 0)) atTop (𝓝 1) := by
      have hc : Tendsto (fun k ↦ ‖x k‖⁻¹ * x k 0) atTop (𝓝 s) := by
        simpa [Function.comp_def, PiLp.smul_apply, smul_eq_mul] using
          ((EuclideanSpace.proj (0 : Fin 2)).continuous.tendsto (s • dirE1)).comp hdir.2
      have hmul := hc.const_mul s
      rw [hss] at hmul; exact hmul.congr fun k ↦ by ring
    refine ⟨ge_of_tendsto (h0_lim.const_mul s) ?_,
      ge_of_tendsto' h1_lim fun k ↦ mul_nonneg (ht_pos k).le (Real.exp_pos _).le⟩
    filter_upwards [hdir0.eventually (Ioi_mem_nhds zero_lt_one),
      hdir.1.eventually (eventually_gt_atTop (0 : ℝ))] with k hk1 hk2
    have hsxk : 0 < s * x k 0 := (mul_pos_iff_of_pos_left (inv_pos.2 hk2)).1 hk1
    rw [show s * (t k * (2 * x k 0)) = 2 * t k * (s * x k 0) by ring]
    exact mul_nonneg (by linarith [ht_pos k]) hsxk.le
  · rintro ⟨hξ0, hξ1⟩
    let n : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    have hn_pos : ∀ k, 0 < n k := fun k ↦ by dsimp [n]; positivity
    let c : ℝ := if ξ 0 = 0 then 1 else s * ξ 0
    let p : ℕ := if ξ 0 = 0 then 2 else 1
    have hc_pos : 0 < c := by
      by_cases h0 : ξ 0 = 0
      · simp [c, h0]
      · have hs0 : 0 < s * ξ 0 := lt_of_le_of_ne hξ0 fun h ↦ h0 <| by
          simpa [← mul_assoc, hss] using congrArg (s * ·) h.symm
        simpa [c, h0] using hs0
    let t : ℕ → ℝ := fun k ↦ c / (2 * (n k) ^ p)
    let c₁ : ℝ := if ξ 1 = 0 then 0 else Real.log (2 * ξ 1 / c)
    let a : ℝ := if ξ 1 = 0 then 0 else (p : ℝ)
    have ht_lim : Tendsto t atTop (𝓝 0) := by
      have hp_ge : 1 ≤ p := by dsimp [p]; split_ifs <;> decide
      have hpow_top : Tendsto (fun k ↦ (n k) ^ p) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ le_self_pow₀ (by dsimp [n]; linarith) (by omega))
          tendsto_nat_add_one
      exact (by simpa using (tendsto_inv_atTop_zero.comp hpow_top).const_mul (c / 2) :
          Tendsto (fun k ↦ (c / 2) * ((n k) ^ p)⁻¹) atTop (𝓝 0)).congr fun k ↦ by
        dsimp [t]; field_simp
    refine ⟨fun k ↦ mkR2 (s * n k) (c₁ + a * Real.log (n k)),
      fun k ↦ gradFQuadExp (mkR2 (s * n k) (c₁ + a * Real.log (n k))),
      t, fun k ↦ by dsimp [t]; positivity, ht_lim, fun _ ↦ rfl,
      dirTendstoAtInf_axis_one_const_add_log s c₁ a hs, tendsto_R2_of_coords ?_ ?_⟩
    · by_cases h0 : ξ 0 = 0
      · rw [h0]
        refine (by simpa using tendsto_inv_nat_add_one.const_mul s :
            Tendsto (fun k ↦ s * (n k)⁻¹) atTop (𝓝 0)).congr fun k ↦ ?_
        have hnk : n k ≠ 0 := (hn_pos k).ne'; simp [t, c, p, h0, gradFQuadExp]; field_simp [hnk]
      · refine tendsto_const_nhds.congr fun k ↦ ?_
        have hnk : n k ≠ 0 := (hn_pos k).ne'
        simp only [t, c, p, h0, ↓reduceIte, gradFQuadExp, mkR2_apply_zero, PiLp.smul_apply,
          smul_eq_mul, pow_one]
        symm; calc s * ξ 0 / (2 * n k) * (2 * (s * n k)) = (s * s) * ξ 0 := by field_simp [hnk]
          _ = ξ 0 := by rw [hss, one_mul]
    · by_cases h1 : ξ 1 = 0
      · rw [h1]; simpa [gradFQuadExp, c₁, a, h1] using ht_lim
      · have h1_pos : 0 < ξ 1 := lt_of_le_of_ne hξ1 (Ne.symm h1)
        refine tendsto_const_nhds.congr fun k ↦ ?_
        have hnk : n k ≠ 0 := (hn_pos k).ne'; have hc0 : c ≠ 0 := hc_pos.ne'
        simp only [gradFQuadExp, mkR2_apply_one, PiLp.smul_apply, smul_eq_mul, c₁, a, h1,
          ↓reduceIte]
        rw [Real.exp_add, Real.exp_log (by positivity),
          show (p : ℝ) * Real.log (n k) = Real.log ((n k) ^ p) by rw [Real.log_pow],
          Real.exp_log (by positivity)]
        dsimp [t]; field_simp [hnk, hc0]

theorem innerDirInfHorizonSubdiff_fQuadExp_dirE1 :
    innerDirInfHorizonSubdiff (fun x ↦ (fQuadExp x : EReal)) dirE1 =
      {ξ : R2 | 0 ≤ ξ 0 ∧ 0 ≤ ξ 1} := by
  simpa [one_smul] using innerDirInfHorizonSubdiff_fQuadExp_axis 1 (Or.inl rfl)
theorem innerDirInfHorizonSubdiff_fQuadExp_neg_dirE1 :
    innerDirInfHorizonSubdiff (fun x ↦ (fQuadExp x : EReal)) (-dirE1) =
      {ξ : R2 | ξ 0 ≤ 0 ∧ 0 ≤ ξ 1} := by
  have h := innerDirInfHorizonSubdiff_fQuadExp_axis (-1) (Or.inr rfl)
  simp only [neg_one_smul, neg_one_mul, Left.nonneg_neg_iff] at h
  exact h

/-- Counterexample refuting the computation and qualification verification in the example after
Corollary 4.5 (`\label{Cor-n-1}`, lines 938–940): for `f(x₁, x₂) = x₁² + e^{x₂}` and
`u ∈ {(1, 0), (-1, 0)}`, `∂^∞ f(∞; u) ≠ ℝ × {0}` and `(0, 1) ∈ ∂^∞ f(∞; u) ∩ u^⊥`, so
`\eqref{equ-n-9}` fails. -/
theorem erratum_example_cor_n_1_counterexample :
    innerDirInfLimitingSubdiff (fun x ↦ (fQuadExp x : EReal)) dirE1 = ∅ ∧
      innerDirInfLimitingSubdiff (fun x ↦ (fQuadExp x : EReal)) (-dirE1) = ∅ ∧
      innerDirInfHorizonSubdiff (fun x ↦ (fQuadExp x : EReal)) dirE1 ≠ {ξ : R2 | ξ 1 = 0} ∧
      innerDirInfHorizonSubdiff (fun x ↦ (fQuadExp x : EReal)) (-dirE1) ≠ {ξ : R2 | ξ 1 = 0} ∧
      dirE2 ∈ innerDirInfHorizonSubdiff (fun x ↦ (fQuadExp x : EReal)) dirE1 ∩
        (Submodule.span ℝ {dirE1})ᗮ ∧
      dirE2 ∈ innerDirInfHorizonSubdiff (fun x ↦ (fQuadExp x : EReal)) (-dirE1) ∩
        (Submodule.span ℝ {-dirE1})ᗮ := by
  have h_e2_1 : dirE2 ∈ innerDirInfHorizonSubdiff (fun x ↦ (fQuadExp x : EReal)) dirE1 := by
    rw [innerDirInfHorizonSubdiff_fQuadExp_dirE1]; simp
  have h_e2_2 : dirE2 ∈ innerDirInfHorizonSubdiff (fun x ↦ (fQuadExp x : EReal)) (-dirE1) := by
    rw [innerDirInfHorizonSubdiff_fQuadExp_neg_dirE1]; simp
  have h_orth1 : dirE2 ∈ (Submodule.span ℝ {dirE1})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [dirE1, dirE2, EuclideanSpace.inner_single_left]
  have h_orth2 : dirE2 ∈ (Submodule.span ℝ {-dirE1})ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_neg_right,
      Submodule.mem_orthogonal_singleton_iff_inner_left.1 h_orth1, neg_zero]
  exact ⟨innerDirInfLimitingSubdiff_fQuadExp_dirE1, innerDirInfLimitingSubdiff_fQuadExp_neg_dirE1,
    fun h ↦ by have := h ▸ h_e2_1; simp at this,
    fun h ↦ by have := h ▸ h_e2_2; simp at this, ⟨h_e2_1, h_orth1⟩, ⟨h_e2_2, h_orth2⟩⟩

/-! ### Erratum 3: Example after Theorem 4.6 (`\label{Theorem3.3}`) -/

/-- Objective `f(x₁, x₂) = e^{-x₁} + (x₂ - x₁)²` from the example after Theorem 4.6. -/
noncomputable def fExpDiffSq (x : R2) : ℝ := Real.exp (-x 0) + (x 1 - x 0) ^ 2

/-- Vertical axis `Ω = {x ∈ ℝ² | x₁ = 0}` from the example after Theorem 4.6. -/
def yAxisSet : Set R2 := {x : R2 | x 0 = 0}

private noncomputable def gradFExpDiffSq (x : R2) : R2 :=
  mkR2 (-Real.exp (-x 0) - 2 * (x 1 - x 0)) (2 * (x 1 - x 0))

private lemma contDiff_fExpDiffSq : ContDiff ℝ 1 fExpDiffSq :=
  (Real.contDiff_exp.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff.neg).add
    (((EuclideanSpace.proj (1 : Fin 2)).contDiff.sub
      (EuclideanSpace.proj (0 : Fin 2)).contDiff).pow 2)

private lemma hasFDerivAt_fExpDiffSq (x : R2) :
    HasFDerivAt fExpDiffSq (innerSL ℝ (gradFExpDiffSq x)) x := by
  have h := ((Real.hasDerivAt_exp (-x 0)).hasFDerivAt.comp x (hasFDerivAt_proj 0 x).neg).add
    (((hasFDerivAt_proj 1 x).sub (hasFDerivAt_proj 0 x)).pow 2)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradFExpDiffSq, innerSL_mkR2_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, neg_apply, sub_apply, Pi.sub_apply,
    ContinuousLinearMap.toSpanSingleton_apply, PiLp.proj_apply, smul_eq_mul]
  ring

private lemma innerDirInfNormalCone_yAxisSet_axis (s : ℝ) (hs : s = 1 ∨ s = -1) :
    innerDirInfNormalCone yAxisSet (s • dirE2) = {ξ : R2 | ξ 1 = 0} := by
  let W : Submodule ℝ R2 := (EuclideanSpace.proj (0 : Fin 2)).ker
  have hW : (W : Set R2) = yAxisSet := rfl
  ext ξ; simp only [mem_ofPred_eq]; constructor
  · rintro ⟨x, d, hd, _, hd_lim⟩
    have hd1 : ∀ k, d k 1 = 0 := fun k ↦ by
      have hdk := hd k; rw [← hW, mem_innerFrechetNormalCone_submodule_iff] at hdk
      simpa [innerSL_apply_apply, dirE2, EuclideanSpace.inner_single_left] using
        hdk.2 dirE2 (by simp [W])
    have h1_lim : Tendsto (fun k ↦ d k 1) atTop (𝓝 (ξ 1)) :=
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.tendsto ξ).comp hd_lim
    rw [(funext hd1 : (fun k ↦ d k 1) = fun _ ↦ 0)] at h1_lim
    exact tendsto_nhds_unique h1_lim tendsto_const_nhds
  · intro hξ1
    have hdir := dirTendstoAtInf_axis_two s 0 hs; simp only [zero_mul] at hdir
    refine ⟨fun k ↦ mkR2 0 (s * ((k : ℝ) + 1)), fun _ ↦ ξ, fun _ ↦ ?_, hdir, tendsto_const_nhds⟩
    rw [← hW, mem_innerFrechetNormalCone_submodule_iff]
    refine ⟨by simp [W], fun w hw ↦ ?_⟩
    have hw0 : w 0 = 0 := hw
    have hξ_eq : ξ = mkR2 (ξ 0) 0 := ext_R2 (by simp) (by simp [hξ1])
    rw [hξ_eq, real_inner_comm, ← innerSL_apply_apply, innerSL_mkR2_apply, hw0]; ring

theorem innerDirInfNormalCone_yAxisSet_dirE2 :
    innerDirInfNormalCone yAxisSet dirE2 = {ξ : R2 | ξ 1 = 0} := by
  simpa [one_smul] using innerDirInfNormalCone_yAxisSet_axis 1 (Or.inl rfl)
theorem innerDirInfNormalCone_yAxisSet_neg_dirE2 :
    innerDirInfNormalCone yAxisSet (-dirE2) = {ξ : R2 | ξ 1 = 0} := by
  simpa [neg_one_smul] using innerDirInfNormalCone_yAxisSet_axis (-1) (Or.inr rfl)

private lemma neg_dirE1_mem_innerDirInfHorizonSubdiff_fExpDiffSq_axis
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    -dirE1 ∈ innerDirInfHorizonSubdiff (fun x ↦ (fExpDiffSq x : EReal)) (s • dirE2) := by
  rw [innerDirInfHorizonSubdiff_eq_limsup_smul_limiting
    (f := fun x ↦ (fExpDiffSq x : EReal))
    (continuous_coe_real_ereal.comp contDiff_fExpDiffSq.continuous).lowerSemicontinuous
    (fun _ ↦ EReal.coe_ne_bot _)]
  let n : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hn_pos : ∀ k, 0 < n k := fun k ↦ by dsimp [n]; positivity
  refine ⟨fun k ↦ mkR2 (-2 * Real.log (n k)) (s * n k),
    fun k ↦ gradFExpDiffSq (mkR2 (-2 * Real.log (n k)) (s * n k)),
    fun k ↦ 1 / (n k) ^ 2, fun k ↦ by positivity,
    by simpa [one_div] using tendsto_inv_sq_nat_add_one,
    fun k ↦ by simp [innerLimitingSubdiff_eq_singleton_of_contDiff
      contDiff_fExpDiffSq hasFDerivAt_fExpDiffSq],
    by simpa [n] using dirTendstoAtInf_axis_two s (-2) hs, ?_⟩
  have hexp_eq : ∀ k, Real.exp (-(-2 * Real.log (n k))) = (n k) ^ 2 := fun k ↦ by
    rw [show -(-2 * Real.log (n k)) = Real.log ((n k) ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have hlog_div_sq : Tendsto (fun k ↦ Real.log (n k) / (n k) ^ 2) atTop (𝓝 0) :=
    (by simpa using tendsto_log_div_nat_add_one.mul tendsto_inv_nat_add_one :
        Tendsto (fun k ↦ (Real.log (n k) / n k) * (n k)⁻¹) atTop (𝓝 0)).congr fun k ↦ by
      have hnk : n k ≠ 0 := (hn_pos k).ne'; field_simp [hnk]
  have hdiff_div_sq :
      Tendsto (fun k ↦ 2 * (s * n k + 2 * Real.log (n k)) / (n k) ^ 2) atTop (𝓝 0) :=
    (by simpa using (tendsto_inv_nat_add_one.const_mul (2 * s)).add (hlog_div_sq.const_mul 4) :
        Tendsto (fun k ↦ 2 * s * (n k)⁻¹ + 4 * (Real.log (n k) / (n k) ^ 2)) atTop (𝓝 0)).congr
      fun k ↦ by have hnk : n k ≠ 0 := (hn_pos k).ne'; field_simp [hnk]; ring
  apply tendsto_R2_of_coords
  · refine (by simpa using tendsto_const_nhds.sub hdiff_div_sq :
        Tendsto (fun k ↦ -1 - 2 * (s * n k + 2 * Real.log (n k)) / (n k) ^ 2)
          atTop (𝓝 (-1))).congr fun k ↦ ?_
    simp only [gradFExpDiffSq, mkR2_apply_zero, mkR2_apply_one, PiLp.smul_apply, smul_eq_mul,
      hexp_eq k]
    have hnk : n k ≠ 0 := (hn_pos k).ne'; field_simp [hnk]; ring
  · refine (by simpa using hdiff_div_sq :
        Tendsto (fun k ↦ 2 * (s * n k + 2 * Real.log (n k)) / (n k) ^ 2)
          atTop (𝓝 ((-dirE1) 1))).congr fun k ↦ ?_
    simp only [gradFExpDiffSq, mkR2_apply_zero, mkR2_apply_one, PiLp.smul_apply, smul_eq_mul]
    have hnk : n k ≠ 0 := (hn_pos k).ne'; field_simp [hnk]; ring

theorem neg_dirE1_mem_innerDirInfHorizonSubdiff_fExpDiffSq_dirE2 :
    -dirE1 ∈ innerDirInfHorizonSubdiff (fun x ↦ (fExpDiffSq x : EReal)) dirE2 := by
  simpa [one_smul] using neg_dirE1_mem_innerDirInfHorizonSubdiff_fExpDiffSq_axis 1 (Or.inl rfl)
theorem neg_dirE1_mem_innerDirInfHorizonSubdiff_fExpDiffSq_neg_dirE2 :
    -dirE1 ∈ innerDirInfHorizonSubdiff (fun x ↦ (fExpDiffSq x : EReal)) (-dirE2) := by
  simpa [neg_one_smul] using
    neg_dirE1_mem_innerDirInfHorizonSubdiff_fExpDiffSq_axis (-1) (Or.inr rfl)

/-- Counterexample refuting the omitted qualification `\eqref{equ-n-6}` in the example after
Theorem 4.6 (`\label{Theorem3.3}`, lines 978–987): for `f(x₁, x₂) = e^{-x₁} + (x₂ - x₁)²` and
`Ω = {x ∈ ℝ² | x₁ = 0}`, `(-1, 0) ∈ ∂^∞ f(∞; u) ∩ (-N_Ω(∞; u))` for both `u = (0, 1)` and
`u = (0, -1)`. -/
theorem erratum_example_theorem33_counterexample :
    (-dirE1 : R2) ≠ 0 ∧
      -dirE1 ∈ innerDirInfHorizonSubdiff (fun x ↦ (fExpDiffSq x : EReal)) dirE2 ∩
        (-innerDirInfNormalCone yAxisSet dirE2) ∧
      -dirE1 ∈ innerDirInfHorizonSubdiff (fun x ↦ (fExpDiffSq x : EReal)) (-dirE2) ∩
        (-innerDirInfNormalCone yAxisSet (-dirE2)) := by
  refine ⟨fun h ↦ by have := congrArg (fun x : R2 ↦ x 0) h; simp at this,
    ⟨neg_dirE1_mem_innerDirInfHorizonSubdiff_fExpDiffSq_dirE2, ?_⟩,
    ⟨neg_dirE1_mem_innerDirInfHorizonSubdiff_fExpDiffSq_neg_dirE2, ?_⟩⟩
  · rw [Set.mem_neg, innerDirInfNormalCone_yAxisSet_dirE2]; simp
  · rw [Set.mem_neg, innerDirInfNormalCone_yAxisSet_neg_dirE2]; simp

/-! ### Erratum 4: Example 4.3 (`\label{Example-4.3}`, lines 898–902) -/

private lemma dirCone_half_dirE1_coords {x : R2} (hx : x ∈ dirCone (1 / 2 : ℝ) dirE1) :
    (1 / 2 : ℝ) * ‖x‖ ≤ x 0 ∧ -(1 / 2 : ℝ) * ‖x‖ ≤ x 1 := by
  rw [mem_dirCone_iff, norm_dirE1, one_smul, mul_one] at hx
  have h0 : |x 0 - ‖x‖| ≤ (1 / 2 : ℝ) * ‖x‖ := by
    simpa [PiLp.sub_apply, PiLp.smul_apply] using (abs_apply_le_norm (x - ‖x‖ • dirE1) 0).trans hx
  have h1 : |x 1| ≤ (1 / 2 : ℝ) * ‖x‖ := by
    simpa [PiLp.sub_apply, PiLp.smul_apply] using (abs_apply_le_norm (x - ‖x‖ • dirE1) 1).trans hx
  rw [abs_le] at h0 h1
  exact ⟨by linarith [h0.1], by linarith [h1.1]⟩

/-- Counterexample refuting the universal `δ > 0` quantifier in Example 4.3 (`\label{Example-4.3}`,
lines 898–902): for `f(x₁, x₂) = x₁² + e^{x₂}`, `u = (1, 0)`, and `δ = 1 / 2 > 0`, we have
`inf_{V_δ(u)} f > 0` (`sInf (fQuadExp '' dirCone (1 / 2) dirE1) ≠ 0`) and `argmin_{V_δ(u)} f` is
nonempty (`∃ x ∈ dirCone (1 / 2) dirE1, IsMinOn fQuadExp (dirCone (1 / 2) dirE1) x`). -/
theorem erratum_example43_counterexample :
    (0 : ℝ) < 1 / 2 ∧
      sInf (fQuadExp '' dirCone (1 / 2 : ℝ) dirE1) ≠ 0 ∧
      ∃ x ∈ dirCone (1 / 2 : ℝ) dirE1, IsMinOn fQuadExp (dirCone (1 / 2 : ℝ) dirE1) x := by
  let C : Set R2 := dirCone (1 / 2 : ℝ) dirE1
  have h0C : (0 : R2) ∈ C := mem_dirCone_iff.2 (by simp)
  have hf0 : fQuadExp 0 = 1 := by simp [fQuadExp]
  have hlb : ∀ x ∈ C, Real.exp (-1) ≤ fQuadExp x := by
    intro x hx
    obtain ⟨hx0, hx1⟩ := dirCone_half_dirE1_coords hx
    by_cases hnorm : ‖x‖ ≤ 2
    · have hexp : Real.exp (-1) ≤ Real.exp (x 1) := Real.exp_le_exp.2 (by linarith)
      dsimp [fQuadExp]; linarith [sq_nonneg (x 0)]
    · push Not at hnorm
      have h1 : (1 : ℝ) ≤ x 0 := by linarith
      have hexp1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      have hsq : (1 : ℝ) ≤ (x 0) ^ 2 := by nlinarith
      dsimp [fQuadExp]; linarith [Real.exp_pos (x 1)]
  have hinf_ne : sInf (fQuadExp '' C) ≠ 0 := by
    have hge : Real.exp (-1) ≤ sInf (fQuadExp '' C) :=
      le_csInf ⟨fQuadExp 0, ⟨0, h0C, rfl⟩⟩ (by rintro _ ⟨x, hx, rfl⟩; exact hlb x hx)
    linarith [Real.exp_pos (-1)]
  have hC_closed : IsClosed C := by
    have heq : C = {x : R2 | ‖‖dirE1‖ • x - ‖x‖ • dirE1‖ ≤ (1 / 2 : ℝ) * ‖x‖ * ‖dirE1‖} := by
      ext x; exact mem_dirCone_iff
    rw [heq]
    refine isClosed_le ?_ ?_
    · exact (((continuous_const : Continuous fun _ : R2 ↦ ‖dirE1‖).smul continuous_id).sub
        (continuous_norm.smul (continuous_const : Continuous fun _ : R2 ↦ dirE1))).norm
    · exact (((continuous_const : Continuous fun _ : R2 ↦ (1 / 2 : ℝ)).mul
        continuous_norm).mul (continuous_const : Continuous fun _ : R2 ↦ ‖dirE1‖))
  have hK_comp : IsCompact (C ∩ Metric.closedBall (0 : R2) 2) :=
    (isCompact_closedBall (0 : R2) 2).inter_left hC_closed
  obtain ⟨x₀, hx₀K, hx₀_min⟩ :=
    hK_comp.exists_isMinOn ⟨0, h0C, by simp⟩ contDiff_fQuadExp.continuous.continuousOn
  refine ⟨by norm_num, hinf_ne, x₀, hx₀K.1, fun y hy ↦ ?_⟩
  by_cases hy2 : ‖y‖ ≤ 2
  · exact hx₀_min ⟨hy, by simpa [Metric.mem_closedBall, dist_zero_right] using hy2⟩
  · push Not at hy2
    obtain ⟨hy0, _⟩ := dirCone_half_dirE1_coords hy
    have h0K : (0 : R2) ∈ C ∩ Metric.closedBall (0 : R2) 2 := ⟨h0C, by simp⟩
    have hx₀_le_1 : fQuadExp x₀ ≤ 1 := hf0 ▸ hx₀_min h0K
    have hy_gt_1 : (1 : ℝ) < fQuadExp y := by
      have h1 : (1 : ℝ) < y 0 := by linarith
      have hsq : (1 : ℝ) < (y 0) ^ 2 := by nlinarith
      dsimp [fQuadExp]; linarith [Real.exp_pos (y 1)]
    exact hx₀_le_1.trans hy_gt_1.le

end Papers.arxiv_2510_09179
