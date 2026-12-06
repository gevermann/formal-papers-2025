module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianrui Zhang, "Differentiation theorems for
   BV functions of several variables, and applications", arXiv:2505.01300 (October 2025 revision),
   https://arxiv.org/abs/2505.01300. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   is implied. See README.md. -/

public import Papers.arxiv_2505_01300.LebesgueDifferentiation

/-!
# Fubini Differentiation Theorem for Jointly Monotone Series

This module formalizes Riesz's lemma on the vanishing of joint derivatives of summable jointly
monotone sequences and the multivariable Fubini differentiation theorem for pointwise convergent
series of jointly monotone functions on closed rectangles `Icc a b ⊆ Fin n → ℝ`:

1. **Finite sums, pointwise limits, and anchored-increment invariance**: linearity of
   `jointIncrement`, `HasJointDerivAt`, `JointDifferentiableAt`, and `jointDeriv` over finite sums,
   preservation of `IsJointMonotoneOn` under pointwise limits on `Icc a b`, and invariance of joint
   differentiability and `jointDeriv` under passing to the anchored increment
   `y ↦ jointIncrement f a y`.
2. **Riesz's lemma (`IsJointMonotoneOn.ae_summable_jointDeriv`,
   `IsJointMonotoneOn.ae_tendsto_jointDeriv_zero`,
   `IsJointMonotoneOn.ae_tendsto_jointDeriv_zero_of_summable_abs`)**: if a sequence of jointly
   monotone increasing functions `φ i` on `Icc a b` is pointwise summable on `Icc a b`, then
   `i ↦ jointDeriv (φ i) x` is summable and tends to `0` at almost every `x ∈ Icc a b`.
3. **Fubini differentiation theorem (`IsJointMonotoneOn.ae_hasJointDerivAt_of_tendsto_sum`,
   `IsJointMonotoneOn.ae_jointDeriv_of_tendsto_sum`, `IsJointMonotoneOn.ae_jointDeriv_tsum`)**:
   if each `f i` is jointly monotone increasing on `Icc a b` and the partial sums
   `∑ i ∈ Finset.range N, f i x` converge to `F x` for every `x ∈ Icc a b`, then for almost every
   `x ∈ Icc a b` the series `∑ i, jointDeriv (f i) x` is summable and `F` has joint derivative
   `∑' i, jointDeriv (f i) x` at `x`.

## Main declarations

* `Papers.arxiv_2505_01300.jointIncrement_zero`,
  `Papers.arxiv_2505_01300.jointIncrement_finsetSum`,
  `Papers.arxiv_2505_01300.tendsto_jointIncrement_of_tendsto_Icc`.
* `Papers.arxiv_2505_01300.IsJointMonotoneOn.finsetSum`,
  `Papers.arxiv_2505_01300.IsJointMonotoneOn.of_tendsto_Icc`.
* `Papers.arxiv_2505_01300.HasJointDerivAt.zero`,
  `Papers.arxiv_2505_01300.HasJointDerivAt.finsetSum`,
  `Papers.arxiv_2505_01300.JointDifferentiableAt.finsetSum`,
  `Papers.arxiv_2505_01300.jointDeriv_finsetSum`.
* `Papers.arxiv_2505_01300.hasJointDerivAt_jointIncrement_left_iff`,
  `Papers.arxiv_2505_01300.jointDifferentiableAt_jointIncrement_left_iff`,
  `Papers.arxiv_2505_01300.jointDeriv_jointIncrement_left`.
* `Papers.arxiv_2505_01300.IsJointMonotoneOn.ae_summable_jointDeriv`,
  `Papers.arxiv_2505_01300.IsJointMonotoneOn.ae_tendsto_jointDeriv_zero`,
  `Papers.arxiv_2505_01300.IsJointMonotoneOn.ae_tendsto_jointDeriv_zero_of_summable_abs`.
* `Papers.arxiv_2505_01300.IsJointMonotoneOn.ae_hasJointDerivAt_of_tendsto_sum`,
  `Papers.arxiv_2505_01300.IsJointMonotoneOn.ae_jointDeriv_of_tendsto_sum`,
  `Papers.arxiv_2505_01300.IsJointMonotoneOn.ae_jointDeriv_tsum`.

## Source correspondence

Formalized from `main.tex` (Theorem 1.7, lines 180–183;
Section 2.7, Lemma 2.5 and Proof of Theorem 1.7, lines 843–880).
-/

public section

open Filter Set MeasureTheory
open scoped Topology

namespace Papers.arxiv_2505_01300

section AlgebraicAndLimitHelpers

variable {n : ℕ}

/-- The joint increment of the zero function is zero in every dimension `n`. -/
@[simp]
theorem jointIncrement_zero (a b : Fin n → ℝ) :
    jointIncrement (0 : (Fin n → ℝ) → ℝ) a b = 0 := by
  simp [jointIncrement_def]

/-- `jointIncrement` commutes with finite sums of functions. -/
theorem jointIncrement_finsetSum {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℝ) → ℝ)
    (a b : Fin n → ℝ) :
    jointIncrement (fun x ↦ ∑ i ∈ s, f i x) a b = ∑ i ∈ s, jointIncrement (f i) a b := by
  simp only [jointIncrement_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Pointwise convergence on `Icc a b` implies convergence of `jointIncrement` for any pair of
endpoints `u, v ∈ Icc a b`. -/
theorem tendsto_jointIncrement_of_tendsto_Icc {ι : Type*} {l : Filter ι}
    {g : ι → (Fin n → ℝ) → ℝ} {F : (Fin n → ℝ) → ℝ} {a b u v : Fin n → ℝ}
    (hlim : ∀ x ∈ Icc a b, Tendsto (fun i ↦ g i x) l (𝓝 (F x)))
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    Tendsto (fun i ↦ jointIncrement (g i) u v) l (𝓝 (jointIncrement F u v)) := by
  simp only [jointIncrement_def]
  refine tendsto_finsetSum _ fun s _ ↦ (hlim _ ?_).const_mul _
  exact ⟨fun k ↦ by dsimp only; split_ifs <;> [exact hv.1 k; exact hu.1 k],
    fun k ↦ by dsimp only; split_ifs <;> [exact hv.2 k; exact hu.2 k]⟩

/-- A finite sum of functions jointly monotone increasing on `t` is jointly monotone increasing
on `t`. -/
theorem IsJointMonotoneOn.finsetSum {ι : Type*} {s : Finset ι} {f : ι → (Fin n → ℝ) → ℝ}
    {t : Set (Fin n → ℝ)} (hf : ∀ i ∈ s, IsJointMonotoneOn (f i) t) :
    IsJointMonotoneOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  rw [isJointMonotoneOn_iff]
  intro x y hx hy hxy
  rw [jointIncrement_finsetSum]
  exact Finset.sum_nonneg fun i hi ↦ (hf i hi).nonneg hx hy hxy

/-- Pointwise limits along a nontrivial filter on `Icc a b` preserve `IsJointMonotoneOn`. -/
theorem IsJointMonotoneOn.of_tendsto_Icc {ι : Type*} {l : Filter ι} [l.NeBot]
    {g : ι → (Fin n → ℝ) → ℝ} {F : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hg : ∀ i, IsJointMonotoneOn (g i) (Icc a b))
    (hlim : ∀ x ∈ Icc a b, Tendsto (fun i ↦ g i x) l (𝓝 (F x))) :
    IsJointMonotoneOn F (Icc a b) := by
  rw [isJointMonotoneOn_iff]
  intro u v hu hv huv
  exact ge_of_tendsto (tendsto_jointIncrement_of_tendsto_Icc hlim hu hv)
    (Eventually.of_forall fun i ↦ (hg i).nonneg hu hv huv)

/-- The zero function has joint derivative `0` at every point in every dimension `n`. -/
theorem HasJointDerivAt.zero (x : Fin n → ℝ) :
    HasJointDerivAt (0 : (Fin n → ℝ) → ℝ) 0 x := by
  simpa only [hasJointDerivAt_iff, jointIncrement_zero, zero_div] using tendsto_const_nhds

/-- `HasJointDerivAt` commutes with finite sums. -/
theorem HasJointDerivAt.finsetSum {ι : Type*} {s : Finset ι} {f : ι → (Fin n → ℝ) → ℝ}
    {d : ι → ℝ} {x : Fin n → ℝ} (hf : ∀ i ∈ s, HasJointDerivAt (f i) (d i) x) :
    HasJointDerivAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, d i) x := by
  rw [hasJointDerivAt_iff]
  simpa only [jointIncrement_finsetSum, Finset.sum_div] using
    tendsto_finsetSum s fun i hi ↦ (hasJointDerivAt_iff (f i) (d i) x).mp (hf i hi)

/-- A finite sum of functions jointly differentiable at `x` is jointly differentiable at `x`. -/
theorem JointDifferentiableAt.finsetSum {ι : Type*} {s : Finset ι} {f : ι → (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : ∀ i ∈ s, JointDifferentiableAt (f i) x) :
    JointDifferentiableAt (fun y ↦ ∑ i ∈ s, f i y) x :=
  (HasJointDerivAt.finsetSum fun i hi ↦ (hf i hi).hasJointDerivAt).jointDifferentiableAt

/-- `jointDeriv` commutes with finite sums of functions jointly differentiable at `x`. -/
theorem jointDeriv_finsetSum {ι : Type*} {s : Finset ι} {f : ι → (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hf : ∀ i ∈ s, JointDifferentiableAt (f i) x) :
    jointDeriv (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, jointDeriv (f i) x :=
  (HasJointDerivAt.finsetSum fun i hi ↦ (hf i hi).hasJointDerivAt).jointDeriv_eq

/-- Passing to the anchored increment `y ↦ jointIncrement f a y` preserves `HasJointDerivAt`. -/
theorem hasJointDerivAt_jointIncrement_left_iff (f : (Fin n → ℝ) → ℝ) (a : Fin n → ℝ)
    (d : ℝ) (x : Fin n → ℝ) :
    HasJointDerivAt (fun y ↦ jointIncrement f a y) d x ↔ HasJointDerivAt f d x := by
  simp only [hasJointDerivAt_iff, jointIncrement_jointIncrement_left]

/-- Passing to the anchored increment `y ↦ jointIncrement f a y` preserves
`JointDifferentiableAt`. -/
theorem jointDifferentiableAt_jointIncrement_left_iff (f : (Fin n → ℝ) → ℝ) (a x : Fin n → ℝ) :
    JointDifferentiableAt (fun y ↦ jointIncrement f a y) x ↔ JointDifferentiableAt f x := by
  simp only [jointDifferentiableAt_iff, hasJointDerivAt_jointIncrement_left_iff]

/-- The joint derivative of `y ↦ jointIncrement f a y` coincides everywhere with `jointDeriv f`. -/
@[simp]
theorem jointDeriv_jointIncrement_left (f : (Fin n → ℝ) → ℝ) (a x : Fin n → ℝ) :
    jointDeriv (fun y ↦ jointIncrement f a y) x = jointDeriv f x := by
  by_cases hf : JointDifferentiableAt f x
  · exact ((hasJointDerivAt_jointIncrement_left_iff f a _ x).mpr hf.hasJointDerivAt).jointDeriv_eq
  · rw [jointDeriv_zero_of_not_jointDifferentiableAt
        ((jointDifferentiableAt_jointIncrement_left_iff f a x).not.mpr hf),
      jointDeriv_zero_of_not_jointDifferentiableAt hf]

end AlgebraicAndLimitHelpers

section RieszAndFubini

variable {n : ℕ}

private lemma jointDeriv_tsum_eq_sum_add_tail {g : ℕ → (Fin n → ℝ) → ℝ} {a b x : Fin n → ℝ}
    (hsum : ∀ y ∈ Icc a b, Summable (fun i ↦ g i y)) (hx_int : x ∈ interior (Icc a b))
    (hg_diff : ∀ i, JointDifferentiableAt (g i) x) (N : ℕ)
    (hrem_diff : JointDifferentiableAt (fun y ↦ ∑' i, g (i + N) y) x) :
    jointDeriv (fun y ↦ ∑' i, g i y) x =
      (∑ i ∈ Finset.range N, jointDeriv (g i) x) +
        jointDeriv (fun y ↦ ∑' i, g (i + N) y) x := by
  let S : (Fin n → ℝ) → ℝ := fun y ↦ ∑ i ∈ Finset.range N, g i y
  let R : (Fin n → ℝ) → ℝ := fun y ↦ ∑' i, g (i + N) y
  have hS_diff : JointDifferentiableAt S x :=
    JointDifferentiableAt.finsetSum fun i _ ↦ hg_diff i
  have hEq : EqOn (S + R) (fun y ↦ ∑' i, g i y) (Icc a b) := fun y hy ↦
    (hsum y hy).sum_add_tsum_nat_add N
  rw [← jointDeriv_congr_of_eqOn hEq hx_int, jointDeriv_add hS_diff hrem_diff,
    jointDeriv_finsetSum fun i _ ↦ hg_diff i]

/-- If each `φ i` is jointly monotone increasing on `Icc a b` and `i ↦ φ i x` is summable at every
`x ∈ Icc a b`, then `i ↦ jointDeriv (φ i) x` is summable at almost every `x ∈ Icc a b`. -/
theorem IsJointMonotoneOn.ae_summable_jointDeriv
    {φ : ℕ → (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hmono : ∀ i, IsJointMonotoneOn (φ i) (Icc a b))
    (hsum : ∀ x ∈ Icc a b, Summable (fun i ↦ φ i x)) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)), Summable (fun i ↦ jointDeriv (φ i) x) := by
  by_cases hab : a ≤ b
  · let Φ : (Fin n → ℝ) → ℝ := fun x ↦ ∑' i, φ i x
    let rem : ℕ → (Fin n → ℝ) → ℝ := fun N x ↦ ∑' i, φ (i + N) x
    have hrem_mono : ∀ N, IsJointMonotoneOn (rem N) (Icc a b) := fun N ↦
      IsJointMonotoneOn.tsum_Icc (fun i ↦ hmono (i + N)) fun x hx ↦
        (summable_nat_add_iff N).mpr (hsum x hx)
    have hφ_diff : ∀ᵐ x ∂(volume.restrict (Icc a b)), ∀ i, JointDifferentiableAt (φ i) x :=
      ae_all_iff.mpr fun i ↦ (hmono i).ae_jointDifferentiableAt
    have hrem_diff : ∀ᵐ x ∂(volume.restrict (Icc a b)), ∀ N, JointDifferentiableAt (rem N) x :=
      ae_all_iff.mpr fun N ↦ (hrem_mono N).ae_jointDifferentiableAt
    filter_upwards [ae_restrict_interior_Icc a b, hφ_diff, hrem_diff]
      with x hx_int hx_φ hx_rem
    refine summable_of_sum_range_le (c := jointDeriv Φ x)
      (fun i ↦ jointDeriv_nonneg_of_isJointMonotoneOn (hmono i) hx_int) fun N ↦ ?_
    have hsplit := jointDeriv_tsum_eq_sum_add_tail hsum hx_int hx_φ N (hx_rem N)
    have hrem_nn : 0 ≤ jointDeriv (rem N) x :=
      jointDeriv_nonneg_of_isJointMonotoneOn (hrem_mono N) hx_int
    linarith
  · rw [Set.Icc_eq_empty hab, Measure.restrict_empty]
    simp [ae_zero]

/-- **Riesz's lemma** for jointly monotone series: if each `φ i` is jointly monotone increasing on
`Icc a b` and `i ↦ φ i x` is summable at every `x ∈ Icc a b`, then `jointDeriv (φ i) x → 0` as
`i → ∞` for almost every `x ∈ Icc a b`. -/
theorem IsJointMonotoneOn.ae_tendsto_jointDeriv_zero
    {φ : ℕ → (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hmono : ∀ i, IsJointMonotoneOn (φ i) (Icc a b))
    (hsum : ∀ x ∈ Icc a b, Summable (fun i ↦ φ i x)) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)), Tendsto (fun i ↦ jointDeriv (φ i) x) atTop (𝓝 0) := by
  filter_upwards [IsJointMonotoneOn.ae_summable_jointDeriv hmono hsum] with x hx
  exact hx.tendsto_atTop_zero

/-- **Riesz's lemma** under pointwise absolute summability: if each `φ i` is jointly monotone
increasing on `Icc a b` and `i ↦ |φ i x|` is summable at every `x ∈ Icc a b`, then
`jointDeriv (φ i) x → 0` as `i → ∞` for almost every `x ∈ Icc a b`. -/
theorem IsJointMonotoneOn.ae_tendsto_jointDeriv_zero_of_summable_abs
    {φ : ℕ → (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hmono : ∀ i, IsJointMonotoneOn (φ i) (Icc a b))
    (hsum : ∀ x ∈ Icc a b, Summable (fun i ↦ |φ i x|)) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)), Tendsto (fun i ↦ jointDeriv (φ i) x) atTop (𝓝 0) :=
  IsJointMonotoneOn.ae_tendsto_jointDeriv_zero hmono fun x hx ↦ (hsum x hx).of_abs

private lemma ae_hasJointDerivAt_of_hasSum_nonneg_le_right
    {g : ℕ → (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ} (hab : a ≤ b)
    (hg_mono : ∀ i, IsJointMonotoneOn (g i) (Icc a b))
    (hg_nn : ∀ i, ∀ x ∈ Icc a b, 0 ≤ g i x)
    (hg_le_b : ∀ i, ∀ x ∈ Icc a b, g i x ≤ g i b)
    (hg_hasSum : ∀ x ∈ Icc a b, HasSum (fun i ↦ g i x) (G x)) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)),
      Summable (fun i ↦ jointDeriv (g i) x) ∧
        HasJointDerivAt G (∑' i, jointDeriv (g i) x) x := by
  have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hg_summable : ∀ x ∈ Icc a b, Summable (fun i ↦ g i x) := fun x hx ↦
    (hg_hasSum x hx).summable
  let φ : ℕ → (Fin n → ℝ) → ℝ := fun N x ↦ ∑' i, g (i + N) x
  have hshift_sum : ∀ N, ∀ x ∈ Icc a b, Summable (fun i ↦ g (i + N) x) := fun N x hx ↦
    (summable_nat_add_iff N (f := fun i ↦ g i x)).mpr (hg_summable x hx)
  have hφ_mono : ∀ N, IsJointMonotoneOn (φ N) (Icc a b) := fun N ↦
    IsJointMonotoneOn.tsum_Icc (fun i ↦ hg_mono (i + N)) (hshift_sum N)
  have hφ_nn : ∀ N, ∀ x ∈ Icc a b, 0 ≤ φ N x := fun N x hx ↦
    tsum_nonneg fun i ↦ hg_nn (i + N) x hx
  have hφ_le_b : ∀ N, ∀ x ∈ Icc a b, φ N x ≤ φ N b := fun N x hx ↦
    (hshift_sum N x hx).tsum_le_tsum (fun i ↦ hg_le_b (i + N) x hx) (hshift_sum N b hb_mem)
  have hφ_b_zero : Tendsto (fun N ↦ φ N b) atTop (𝓝 0) :=
    tendsto_sum_nat_add fun i ↦ g i b
  obtain ⟨k, hk_mono, hk_lt⟩ := hφ_b_zero.subseq_mem fun m : ℕ ↦
    Iio_mem_nhds (show (0 : ℝ) < (1 / 2) ^ m by positivity)
  have hk_sum : ∀ x ∈ Icc a b, Summable (fun m ↦ φ (k m) x) := fun x hx ↦
    Summable.of_nonneg_of_le (fun m ↦ hφ_nn (k m) x hx)
      (fun m ↦ (hφ_le_b (k m) x hx).trans (hk_lt m).le) summable_geometric_two
  have hk_deriv_zero :
      ∀ᵐ x ∂(volume.restrict (Icc a b)),
        Tendsto (fun m ↦ jointDeriv (φ (k m)) x) atTop (𝓝 0) :=
    IsJointMonotoneOn.ae_tendsto_jointDeriv_zero (fun m ↦ hφ_mono (k m)) hk_sum
  have hG_mono : IsJointMonotoneOn G (Icc a b) :=
    IsJointMonotoneOn.of_tendsto_Icc
      (fun N ↦ IsJointMonotoneOn.finsetSum fun i _ ↦ hg_mono i)
      fun x hx ↦ (hg_hasSum x hx).tendsto_sum_nat
  have hg_diff : ∀ᵐ x ∂(volume.restrict (Icc a b)), ∀ i, JointDifferentiableAt (g i) x :=
    ae_all_iff.mpr fun i ↦ (hg_mono i).ae_jointDifferentiableAt
  have hφ_diff : ∀ᵐ x ∂(volume.restrict (Icc a b)), ∀ N, JointDifferentiableAt (φ N) x :=
    ae_all_iff.mpr fun N ↦ (hφ_mono N).ae_jointDifferentiableAt
  filter_upwards [ae_restrict_interior_Icc a b, hG_mono.ae_jointDifferentiableAt,
    hg_diff, hφ_diff, hk_deriv_zero] with x hx_int hxG_diff hxg_diff hxφ_diff hxk_zero
  have hG_eq : EqOn (fun y ↦ ∑' i, g i y) G (Icc a b) := fun y hy ↦ (hg_hasSum y hy).tsum_eq
  have htail_eq : ∀ N,
      jointDeriv (φ N) x = jointDeriv G x - ∑ i ∈ Finset.range N, jointDeriv (g i) x := by
    intro N
    have hsplit := jointDeriv_tsum_eq_sum_add_tail hg_summable hx_int hxg_diff N (hxφ_diff N)
    rw [jointDeriv_congr_of_eqOn hG_eq hx_int] at hsplit
    linarith
  have hdg_nn : ∀ i, 0 ≤ jointDeriv (g i) x := fun i ↦
    jointDeriv_nonneg_of_isJointMonotoneOn (hg_mono i) hx_int
  have hanti : Antitone (fun N ↦ jointDeriv (φ N) x) := by
    intro M N hMN
    dsimp only
    rw [htail_eq M, htail_eq N]
    have hle_sum : ∑ i ∈ Finset.range M, jointDeriv (g i) x ≤
        ∑ i ∈ Finset.range N, jointDeriv (g i) x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun i _ _ ↦ hdg_nn i
    linarith
  have htail_zero : Tendsto (fun N ↦ jointDeriv (φ N) x) atTop (𝓝 0) :=
    (tendsto_iff_tendsto_subseq_of_antitone hanti hk_mono.tendsto_atTop).mpr hxk_zero
  have hpart_lim :
      Tendsto (fun N ↦ ∑ i ∈ Finset.range N, jointDeriv (g i) x) atTop (𝓝 (jointDeriv G x)) := by
    have hsub : (fun N ↦ ∑ i ∈ Finset.range N, jointDeriv (g i) x) =
        fun N ↦ jointDeriv G x - jointDeriv (φ N) x := by
      ext N; linarith [htail_eq N]
    rw [hsub]
    simpa only [sub_zero] using (tendsto_const_nhds (x := jointDeriv G x)).sub htail_zero
  have hhasSum : HasSum (fun i ↦ jointDeriv (g i) x) (jointDeriv G x) :=
    (hasSum_iff_tendsto_nat_of_nonneg hdg_nn (jointDeriv G x)).mpr hpart_lim
  exact ⟨hhasSum.summable, hhasSum.tsum_eq.symm ▸ hxG_diff.hasJointDerivAt⟩

/-- **Fubini differentiation theorem for jointly monotone functions** (partial-sum convergence
form): if each `f i` is jointly monotone increasing on `Icc a b` and the partial sums
`∑ i ∈ Finset.range N, f i x` converge to `F x` for every `x ∈ Icc a b`, then for almost every
`x ∈ Icc a b` the series `i ↦ jointDeriv (f i) x` is summable and `F` has joint derivative
`∑' i, jointDeriv (f i) x` at `x`. -/
theorem IsJointMonotoneOn.ae_hasJointDerivAt_of_tendsto_sum
    {f : ℕ → (Fin n → ℝ) → ℝ} {F : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : ∀ i, IsJointMonotoneOn (f i) (Icc a b))
    (hsum : ∀ x ∈ Icc a b, Tendsto (fun N ↦ ∑ i ∈ Finset.range N, f i x) atTop (𝓝 (F x))) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)),
      Summable (fun i ↦ jointDeriv (f i) x) ∧
        HasJointDerivAt F (∑' i, jointDeriv (f i) x) x := by
  by_cases hab : a ≤ b
  · have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
    have hb_mem : b ∈ Icc a b := right_mem_Icc.mpr hab
    have hfTilde_hasSum : ∀ x ∈ Icc a b,
        HasSum (fun i ↦ jointIncrement (f i) a x) (jointIncrement F a x) := by
      intro x hx
      refine (hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ (hf i).nonneg ha_mem hx hx.1) _).mpr ?_
      simpa only [jointIncrement_finsetSum] using
        tendsto_jointIncrement_of_tendsto_Icc hsum ha_mem hx
    have hae := ae_hasJointDerivAt_of_hasSum_nonneg_le_right hab
      (fun i ↦ isJointMonotoneOn_jointIncrement_left (hf i) a)
      (fun i x hx ↦ (hf i).nonneg ha_mem hx hx.1)
      (fun i x hx ↦ monotoneOn_jointIncrement_left (hf i) hx hb_mem hx.2)
      hfTilde_hasSum
    filter_upwards [hae] with x ⟨hS, hG⟩
    simp only [jointDeriv_jointIncrement_left] at hS hG
    exact ⟨hS, (hasJointDerivAt_jointIncrement_left_iff F a _ x).mp hG⟩
  · rw [Set.Icc_eq_empty hab, Measure.restrict_empty]
    simp [ae_zero]

/-- **Fubini differentiation theorem** (`HasSum` and `jointDeriv` evaluation form): if each `f i`
is jointly monotone increasing on `Icc a b` and `∑ i ∈ Finset.range N, f i x` converges to `F x`
for every `x ∈ Icc a b`, then at almost every `x ∈ Icc a b`, `F` is jointly differentiable at `x`,
`HasSum (fun i ↦ jointDeriv (f i) x) (jointDeriv F x)`, and
`jointDeriv F x = ∑' i, jointDeriv (f i) x`. -/
theorem IsJointMonotoneOn.ae_jointDeriv_of_tendsto_sum
    {f : ℕ → (Fin n → ℝ) → ℝ} {F : (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : ∀ i, IsJointMonotoneOn (f i) (Icc a b))
    (hsum : ∀ x ∈ Icc a b, Tendsto (fun N ↦ ∑ i ∈ Finset.range N, f i x) atTop (𝓝 (F x))) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)),
      JointDifferentiableAt F x ∧
        HasSum (fun i ↦ jointDeriv (f i) x) (jointDeriv F x) ∧
        jointDeriv F x = ∑' i, jointDeriv (f i) x := by
  filter_upwards [IsJointMonotoneOn.ae_hasJointDerivAt_of_tendsto_sum hf hsum] with x ⟨hS, hF⟩
  exact ⟨hF.jointDifferentiableAt, hF.jointDeriv_eq ▸ hS.hasSum, hF.jointDeriv_eq⟩

/-- **Fubini differentiation theorem** (`Summable` / `tsum` form): if each `f i` is jointly
monotone increasing on `Icc a b` and `i ↦ f i x` is summable at every `x ∈ Icc a b`, then for
almost every `x ∈ Icc a b`, `i ↦ jointDeriv (f i) x` is summable, `fun y ↦ ∑' i, f i y` has joint
derivative `∑' i, jointDeriv (f i) x` at `x`, and
`jointDeriv (fun y ↦ ∑' i, f i y) x = ∑' i, jointDeriv (f i) x`. -/
theorem IsJointMonotoneOn.ae_jointDeriv_tsum
    {f : ℕ → (Fin n → ℝ) → ℝ} {a b : Fin n → ℝ}
    (hf : ∀ i, IsJointMonotoneOn (f i) (Icc a b))
    (hsum : ∀ x ∈ Icc a b, Summable (fun i ↦ f i x)) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)),
      Summable (fun i ↦ jointDeriv (f i) x) ∧
        HasJointDerivAt (fun y ↦ ∑' i, f i y) (∑' i, jointDeriv (f i) x) x ∧
        jointDeriv (fun y ↦ ∑' i, f i y) x = ∑' i, jointDeriv (f i) x := by
  have htend : ∀ x ∈ Icc a b,
      Tendsto (fun N ↦ ∑ i ∈ Finset.range N, f i x) atTop (𝓝 (∑' i, f i x)) :=
    fun x hx ↦ (hsum x hx).hasSum.tendsto_sum_nat
  filter_upwards [IsJointMonotoneOn.ae_hasJointDerivAt_of_tendsto_sum hf htend] with x ⟨hS, hF⟩
  exact ⟨hS, hF, hF.jointDeriv_eq⟩

end RieszAndFubini

end Papers.arxiv_2505_01300
