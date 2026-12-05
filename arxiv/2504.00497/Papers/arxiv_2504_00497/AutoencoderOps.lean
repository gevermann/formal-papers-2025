module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Madani, El-Bay Bourennane, "Visually
   Image Encryption and Compression Using a CNN-Based Auto Encoder", arXiv:2504.00497,
   https://arxiv.org/abs/2504.00497, DOI: https://doi.org/10.5121/ijcnc.2025.17207. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Papers.arxiv_2504_00497.Defs
public import TauCeti.Geometry.Neuromanifold.Convolution.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CNN Autoencoder Operators, MSE Loss, and Bottleneck Compression Properties

This module formalizes the mathematical properties of the CNN autoencoder building blocks and
training objective described in `arXiv:2504.00497` (§3, Fig. 2, §4.2):

- 2D multi-channel convolution (`conv2D`), including linearity at zero bias, `ℓ∞` Lipschitz
  stability, and exact agreement with `TauCeti.Neuromanifold.affineConvolution` in the 1D
  single-channel specialization.
- ReLU activation (`reluLayer`), including non-negativity, idempotence, monotonicity, positive
  homogeneity, `1`-Lipschitzness, and MSE contraction.
- 2D max-pooling (`maxPool2D`) and 2D nearest-neighbor upsampling (`upsample2D`), including
  commutation of max-pooling with ReLU, `maxPool2D ∘ upsample2D = id`, exact MSE preservation
  under upsampling, and non-injectivity of max-pooling for stride `s ≥ 2`.
- Mean Squared Error (`imageMSE`) and dataset empirical MSE (`autoencoderEmpiricalMSE`).
- Finite pigeonhole and linear rank-nullity bottleneck theorems explaining unavoidable lossy
  reconstruction under strict `3 : 1` dimensionality reduction on CIFAR-10 and MNIST (§3, §4.2).
-/

public section

namespace Papers.arxiv_2504_00497

/-! ### 2D Convolution Properties (§3) -/

/-- Zero-bias 2D convolution is additive in the input tensor. -/
theorem conv2D_zero_bias_add {h w kh kw cIn cOut : ℕ} (K : Conv2DKernel kh kw cOut cIn)
    (hbias : K.bias = 0) (x y : ImageTensor (h + kh) (w + kw) cIn) :
    conv2D K (x + y) = conv2D K x + conv2D K y := by
  funext ⟨r, col, o⟩
  simp only [Pi.add_apply, conv2D_apply, hbias, Pi.zero_apply, add_zero]
  simp_rw [mul_add, Finset.sum_add_distrib]

/-- Zero-bias 2D convolution is homogeneous in the input tensor. -/
theorem conv2D_zero_bias_smul {h w kh kw cIn cOut : ℕ} (K : Conv2DKernel kh kw cOut cIn)
    (hbias : K.bias = 0) (a : ℝ) (x : ImageTensor (h + kh) (w + kw) cIn) :
    conv2D K (a • x) = a • conv2D K x := by
  funext ⟨r, col, o⟩
  simp only [Pi.smul_apply, smul_eq_mul, conv2D_apply, hbias, Pi.zero_apply, add_zero]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  ring

/-- Zero-bias 2D multi-channel convolution packaged as a linear map over `ℝ`. -/
def conv2DLinearMap {h w kh kw cIn cOut : ℕ} (K : Conv2DKernel kh kw cOut cIn)
    (hbias : K.bias = 0) :
    ImageTensor (h + kh) (w + kw) cIn →ₗ[ℝ] ImageTensor h w cOut where
  toFun := conv2D K
  map_add' := conv2D_zero_bias_add K hbias
  map_smul' a x := by simpa using conv2D_zero_bias_smul K hbias a x

/-- Pointwise `ℓ∞` stability bound for 2D convolution with explicit kernel `ℓ₁` Lipschitz
constant per output channel (§3). -/
theorem abs_conv2D_sub_le {h w kh kw cIn cOut : ℕ} (K : Conv2DKernel kh kw cOut cIn)
    (x y : ImageTensor (h + kh) (w + kw) cIn) {δ : ℝ} (hδ : ∀ idx, |x idx - y idx| ≤ δ)
    (r : Fin h) (col : Fin w) (o : Fin cOut) :
    |conv2D K x (r, col, o) - conv2D K y (r, col, o)| ≤
      (∑ u : Fin (kh + 1), ∑ v : Fin (kw + 1), ∑ c : Fin cIn, |K.weight u v o c|) * δ := by
  have hdiff : conv2D K x (r, col, o) - conv2D K y (r, col, o) =
      ∑ u : Fin (kh + 1), ∑ v : Fin (kw + 1), ∑ c : Fin cIn,
        K.weight u v o c *
          (x (⟨r.val + u.val, by omega⟩, ⟨col.val + v.val, by omega⟩, c) -
           y (⟨r.val + u.val, by omega⟩, ⟨col.val + v.val, by omega⟩, c)) := by
    simp only [conv2D_apply, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [hdiff, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hδ _) (abs_nonneg _)

/-- In the 1D single-channel specialization (`w = 1`, `kw = 0`, `cIn = cOut = 1`), `conv2D`
agrees identically with `TauCeti.Neuromanifold.affineConvolution` (stride `1`). -/
theorem conv2D_eq_tauCeti_affineConvolution {m kh : ℕ}
    (hdim : m + kh = 1 * (m - 1) + (kh + 1))
    (K : Conv2DKernel kh 0 1 1) (x : Fin (m + kh) → ℝ) (i : Fin m) :
    conv2D (w := 1) K (fun p ↦ x p.1) (i, ⟨0, by decide⟩, ⟨0, by decide⟩) =
      TauCeti.Neuromanifold.affineConvolution hdim
        (fun u ↦ K.weight u ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩,
         K.bias ⟨0, by decide⟩) x i := by
  rw [conv2D_apply, TauCeti.Neuromanifold.affineConvolution_apply]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  congr 1
  congr 1
  apply Fin.ext
  simp [TauCeti.Neuromanifold.convolutionIndex_val]

/-! ### ReLU Activation Properties (§3) -/

/-- ReLU outputs are pointwise non-negative. -/
theorem reluLayer_nonneg {H W C : ℕ} (x : ImageTensor H W C) (idx : Fin H × Fin W × Fin C) :
    0 ≤ reluLayer x idx := by
  rw [reluLayer_apply]
  exact le_max_left 0 (x idx)

/-- ReLU is idempotent: applying ReLU twice equals applying it once. -/
@[simp] theorem reluLayer_idempotent {H W C : ℕ} (x : ImageTensor H W C) :
    reluLayer (reluLayer x) = reluLayer x := by
  funext idx
  rw [reluLayer_apply, reluLayer_apply, max_eq_right (le_max_left 0 (x idx))]

/-- ReLU is coordinatewise monotone. -/
theorem reluLayer_mono {H W C : ℕ} {x y : ImageTensor H W C} (hxy : ∀ idx, x idx ≤ y idx)
    (idx : Fin H × Fin W × Fin C) :
    reluLayer x idx ≤ reluLayer y idx := by
  rw [reluLayer_apply, reluLayer_apply]
  exact max_le_max_left 0 (hxy idx)

/-- ReLU is positively homogeneous for `0 ≤ c`. -/
theorem reluLayer_smul_of_nonneg {H W C : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : ImageTensor H W C) :
    reluLayer (c • x) = c • reluLayer x := by
  funext idx
  simp only [reluLayer_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_max_of_nonneg _ _ hc, mul_zero]

/-- ReLU is coordinatewise `1`-Lipschitz. -/
theorem abs_reluLayer_sub_le {H W C : ℕ} (x y : ImageTensor H W C)
    (idx : Fin H × Fin W × Fin C) :
    |reluLayer x idx - reluLayer y idx| ≤ |x idx - y idx| := by
  rw [reluLayer_apply, reluLayer_apply, max_comm 0 (x idx), max_comm 0 (y idx)]
  exact abs_max_sub_max_le_abs (x idx) (y idx) 0

/-- ReLU is a contraction under Mean Squared Error (`imageMSE`). -/
theorem imageMSE_reluLayer_le {H W C : ℕ} (x y : ImageTensor H W C) :
    imageMSE (reluLayer x) (reluLayer y) ≤ imageMSE x y := by
  rw [imageMSE_eq_sum_div, imageMSE_eq_sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun idx _ ↦ ?_
  have habs := abs_reluLayer_sub_le x y idx
  nlinarith [sq_abs (reluLayer x idx - reluLayer y idx), sq_abs (x idx - y idx),
    abs_nonneg (reluLayer x idx - reluLayer y idx), abs_nonneg (x idx - y idx)]

/-! ### 2D Max-Pooling and 2D Upsampling Properties (§3, Fig. 2) -/

/-- Every element in the `s × s` pooling window is bounded above by the max-pooled value. -/
theorem le_maxPool2D {s h w c : ℕ} (hs : 0 < s) (x : ImageTensor (s * h) (s * w) c)
    (r : Fin h) (col : Fin w) (ch : Fin c) (u v : Fin s) :
    x (⟨s * r.val + u.val, poolIdx_lt r u⟩,
       ⟨s * col.val + v.val, poolIdx_lt col v⟩, ch) ≤
      maxPool2D hs x (r, col, ch) := by
  rw [maxPool2D_apply]
  exact Finset.le_sup' (f := fun p : Fin s × Fin s ↦
    x (⟨s * r.val + p.1.val, poolIdx_lt r p.1⟩,
       ⟨s * col.val + p.2.val, poolIdx_lt col p.2⟩, ch)) (Finset.mem_univ (u, v))

/-- Universal upper-bound characterization of `maxPool2D`. -/
theorem maxPool2D_le_iff {s h w c : ℕ} (hs : 0 < s) (x : ImageTensor (s * h) (s * w) c)
    (r : Fin h) (col : Fin w) (ch : Fin c) (t : ℝ) :
    maxPool2D hs x (r, col, ch) ≤ t ↔
      ∀ u v : Fin s,
        x (⟨s * r.val + u.val, poolIdx_lt r u⟩,
           ⟨s * col.val + v.val, poolIdx_lt col v⟩, ch) ≤ t := by
  rw [maxPool2D_apply, Finset.sup'_le_iff]
  constructor
  · intro h u v
    exact h (u, v) (Finset.mem_univ _)
  · intro h p _
    exact h p.1 p.2

/-- 2D max-pooling is pointwise monotone. -/
theorem maxPool2D_mono {s h w c : ℕ} (hs : 0 < s) {x y : ImageTensor (s * h) (s * w) c}
    (hxy : ∀ idx, x idx ≤ y idx) (r : Fin h) (col : Fin w) (ch : Fin c) :
    maxPool2D hs x (r, col, ch) ≤ maxPool2D hs y (r, col, ch) :=
  (maxPool2D_le_iff hs x r col ch _).mpr fun u v ↦
    (hxy _).trans (le_maxPool2D hs y r col ch u v)

/-- 2D max-pooling is positively homogeneous for `0 ≤ a`. -/
theorem maxPool2D_smul_of_nonneg {s h w c : ℕ} (hs : 0 < s) {a : ℝ} (ha : 0 ≤ a)
    (x : ImageTensor (s * h) (s * w) c) :
    maxPool2D hs (a • x) = a • maxPool2D hs x := by
  funext ⟨r, col, ch⟩
  apply le_antisymm
  · exact (maxPool2D_le_iff hs (a • x) r col ch _).mpr fun u v ↦
      mul_le_mul_of_nonneg_left (le_maxPool2D hs x r col ch u v) ha
  · by_cases ha0 : a = 0
    · subst ha0
      simp only [zero_smul, Pi.zero_apply]
      have h0 : (0 : ℝ) ≤ maxPool2D hs (0 : ImageTensor (s * h) (s * w) c) (r, col, ch) :=
        le_maxPool2D hs 0 r col ch ⟨0, hs⟩ ⟨0, hs⟩
      exact h0
    · have hle : maxPool2D hs x (r, col, ch) ≤ a⁻¹ * maxPool2D hs (a • x) (r, col, ch) := by
        refine (maxPool2D_le_iff hs x r col ch _).mpr fun u v ↦ ?_
        have h1 := le_maxPool2D hs (a • x) r col ch u v
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha)
        simpa [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ ha0] using h2
      have h3 := mul_le_mul_of_nonneg_left hle ha
      simpa [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ ha0] using h3

/-- 2D max-pooling is shift-equivariant under adding a constant offset `t`. -/
theorem maxPool2D_add_const {s h w c : ℕ} (hs : 0 < s) (x : ImageTensor (s * h) (s * w) c)
    (t : ℝ) :
    maxPool2D hs (fun idx ↦ x idx + t) = fun idx ↦ maxPool2D hs x idx + t := by
  funext ⟨r, col, ch⟩
  apply le_antisymm
  · exact (maxPool2D_le_iff hs (fun idx ↦ x idx + t) r col ch _).mpr fun u v ↦
      add_le_add (le_maxPool2D hs x r col ch u v) le_rfl
  · have hle : maxPool2D hs x (r, col, ch) ≤
        maxPool2D hs (fun idx ↦ x idx + t) (r, col, ch) - t :=
      (maxPool2D_le_iff hs x r col ch _).mpr fun u v ↦
        le_sub_iff_add_le.mpr (le_maxPool2D hs (fun idx ↦ x idx + t) r col ch u v)
    linarith

/-- 2D max-pooling is `1`-Lipschitz in `ℓ∞`. -/
theorem abs_maxPool2D_sub_le {s h w c : ℕ} (hs : 0 < s)
    (x y : ImageTensor (s * h) (s * w) c) {δ : ℝ} (hδ : ∀ idx, |x idx - y idx| ≤ δ)
    (r : Fin h) (col : Fin w) (ch : Fin c) :
    |maxPool2D hs x (r, col, ch) - maxPool2D hs y (r, col, ch)| ≤ δ := by
  have hxy : maxPool2D hs x (r, col, ch) ≤ maxPool2D hs y (r, col, ch) + δ := by
    refine (maxPool2D_le_iff hs x r col ch _).mpr fun u v ↦ ?_
    have h1 := (abs_sub_le_iff.mp (hδ (⟨s * r.val + u.val, poolIdx_lt r u⟩,
      ⟨s * col.val + v.val, poolIdx_lt col v⟩, ch))).1
    have h2 := le_maxPool2D hs y r col ch u v
    linarith
  have hyx : maxPool2D hs y (r, col, ch) ≤ maxPool2D hs x (r, col, ch) + δ := by
    refine (maxPool2D_le_iff hs y r col ch _).mpr fun u v ↦ ?_
    have h1 := (abs_sub_le_iff.mp (hδ (⟨s * r.val + u.val, poolIdx_lt r u⟩,
      ⟨s * col.val + v.val, poolIdx_lt col v⟩, ch))).2
    have h2 := le_maxPool2D hs x r col ch u v
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- 2D max-pooling commutes with componentwise ReLU activation (§3). -/
theorem maxPool2D_reluLayer {s h w c : ℕ} (hs : 0 < s) (x : ImageTensor (s * h) (s * w) c) :
    maxPool2D hs (reluLayer x) = reluLayer (maxPool2D hs x) := by
  funext ⟨r, col, ch⟩
  apply le_antisymm
  · refine (maxPool2D_le_iff hs (reluLayer x) r col ch _).mpr fun u v ↦ ?_
    rw [reluLayer_apply, reluLayer_apply]
    exact max_le_max_left 0 (le_maxPool2D hs x r col ch u v)
  · rw [reluLayer_apply]
    refine max_le ?_ ?_
    · exact (reluLayer_nonneg x _).trans (le_maxPool2D hs (reluLayer x) r col ch ⟨0, hs⟩ ⟨0, hs⟩)
    · refine (maxPool2D_le_iff hs x r col ch _).mpr fun u v ↦ ?_
      have h1 : x (⟨s * r.val + u.val, poolIdx_lt r u⟩,
          ⟨s * col.val + v.val, poolIdx_lt col v⟩, ch) ≤
        reluLayer x (⟨s * r.val + u.val, poolIdx_lt r u⟩,
          ⟨s * col.val + v.val, poolIdx_lt col v⟩, ch) := by
        rw [reluLayer_apply]
        exact le_max_right 0 _
      exact h1.trans (le_maxPool2D hs (reluLayer x) r col ch u v)

/-- 2D nearest-neighbor upsampling is additive. -/
theorem upsample2D_add {s h w c : ℕ} (x y : ImageTensor h w c) :
    upsample2D (s := s) (x + y) = upsample2D (s := s) x + upsample2D (s := s) y := by
  funext ⟨r, col, ch⟩
  simp only [Pi.add_apply, upsample2D_apply]

/-- 2D nearest-neighbor upsampling is homogeneous. -/
theorem upsample2D_smul {s h w c : ℕ} (a : ℝ) (x : ImageTensor h w c) :
    upsample2D (s := s) (a • x) = a • upsample2D (s := s) x := by
  funext ⟨r, col, ch⟩
  simp only [Pi.smul_apply, smul_eq_mul, upsample2D_apply]

/-- 2D nearest-neighbor upsampling packaged as a linear map over `ℝ`. -/
def upsample2DLinearMap {s h w c : ℕ} :
    ImageTensor h w c →ₗ[ℝ] ImageTensor (s * h) (s * w) c where
  toFun := upsample2D (s := s)
  map_add' := upsample2D_add
  map_smul' a x := by simpa using upsample2D_smul (s := s) a x

/-- 2D nearest-neighbor upsampling is an exact right-inverse of 2D max-pooling (§3, Fig. 2). -/
@[simp] theorem maxPool2D_upsample2D {s h w c : ℕ} (hs : 0 < s) (x : ImageTensor h w c) :
    maxPool2D hs (upsample2D (s := s) x) = x := by
  funext ⟨r, col, ch⟩
  have hdiv : ∀ (n : ℕ) (i : Fin n) (u : Fin s), (s * i.val + u.val) / s = i.val := by
    intro n i u
    rw [Nat.mul_add_div hs, Nat.div_eq_of_lt u.isLt, add_zero]
  apply le_antisymm
  · refine (maxPool2D_le_iff hs (upsample2D (s := s) x) r col ch _).mpr fun u v ↦ ?_
    rw [upsample2D_apply]
    have hr : (⟨(s * r.val + u.val) / s, Nat.div_lt_of_lt_mul (poolIdx_lt r u)⟩ : Fin h) = r :=
      Fin.ext (hdiv h r u)
    have hc : (⟨(s * col.val + v.val) / s,
        Nat.div_lt_of_lt_mul (poolIdx_lt col v)⟩ : Fin w) = col :=
      Fin.ext (hdiv w col v)
    simp only [hr, hc, le_refl]
  · have h0 := le_maxPool2D hs (upsample2D (s := s) x) r col ch ⟨0, hs⟩ ⟨0, hs⟩
    rw [upsample2D_apply] at h0
    have hr : (⟨(s * r.val + 0) / s,
        Nat.div_lt_of_lt_mul (poolIdx_lt r ⟨0, hs⟩)⟩ : Fin h) = r :=
      Fin.ext (hdiv h r ⟨0, hs⟩)
    have hc : (⟨(s * col.val + 0) / s,
        Nat.div_lt_of_lt_mul (poolIdx_lt col ⟨0, hs⟩)⟩ : Fin w) = col :=
      Fin.ext (hdiv w col ⟨0, hs⟩)
    simpa only [hr, hc] using h0

/-- 2D nearest-neighbor upsampling is injective whenever `0 < s`. -/
theorem upsample2D_injective {s h w c : ℕ} (hs : 0 < s) :
    Function.Injective (upsample2D (s := s) (h := h) (w := w) (c := c)) :=
  Function.HasLeftInverse.injective ⟨maxPool2D hs, maxPool2D_upsample2D hs⟩

/-- For any spatial pooling factor `s ≥ 2` on a nonempty image tensor (`0 < h, w, c`), 2D
max-pooling is not injective: distinct spatial patterns within an `s × s` window collapse to the
same pooled output (§3, Fig. 2). -/
theorem not_injective_maxPool2D {s h w c : ℕ} (hs2 : 2 ≤ s) (hh : 0 < h) (hw : 0 < w)
    (hc : 0 < c) :
    ¬ Function.Injective (maxPool2D (h := h) (w := w) (c := c) (by omega : 0 < s)) := by
  have hs : 0 < s := by omega
  intro hinj
  let x : ImageTensor (s * h) (s * w) c := fun _ ↦ 1
  let p0 : Fin (s * h) × Fin (s * w) × Fin c :=
    (⟨0, Nat.mul_pos hs hh⟩, ⟨0, Nat.mul_pos hs hw⟩, ⟨0, hc⟩)
  let y : ImageTensor (s * h) (s * w) c := fun idx ↦ if idx = p0 then 0 else 1
  have hpool : maxPool2D hs x = maxPool2D hs y := by
    funext ⟨r, col, ch⟩
    apply le_antisymm
    · refine (maxPool2D_le_iff hs x r col ch _).mpr fun _ _ ↦ ?_
      have hne : (⟨s * r.val + 1, poolIdx_lt r ⟨1, by omega⟩⟩,
          ⟨s * col.val + 0, poolIdx_lt col ⟨0, hs⟩⟩, ch) ≠ p0 := by
        intro heq
        have hval := congrArg (fun t : Fin (s * h) × Fin (s * w) × Fin c ↦ t.1.val) heq
        dsimp only [p0] at hval
        omega
      have h1 : y (⟨s * r.val + 1, poolIdx_lt r ⟨1, by omega⟩⟩,
          ⟨s * col.val + 0, poolIdx_lt col ⟨0, hs⟩⟩, ch) = 1 :=
        ite_eq_right hne
      have hle := le_maxPool2D hs y r col ch ⟨1, by omega⟩ ⟨0, hs⟩
      simpa only [x, h1] using hle
    · refine maxPool2D_mono hs (fun idx ↦ ?_) r col ch
      dsimp only [x, y]
      split_ifs <;> linarith
  have hxy : x = y := hinj hpool
  have h0 := congrFun hxy p0
  dsimp only [x, y] at h0
  rw [ite_eq_left rfl] at h0
  norm_num at h0

/-- Exact preservation of Mean Squared Error under 2D nearest-neighbor upsampling (§3). -/
theorem imageMSE_upsample2D {s h w c : ℕ} (hs : 0 < s) (x y : ImageTensor h w c) :
    imageMSE (upsample2D (s := s) x) (upsample2D (s := s) y) = imageMSE x y := by
  rw [imageMSE_eq_sum_div, imageMSE_eq_sum_div]
  let e : Fin (s * h) × Fin (s * w) × Fin c ≃ (Fin h × Fin w × Fin c) × (Fin s × Fin s) :=
    { toFun := fun ⟨r, col, ch⟩ ↦
        ((⟨r.val / s, Nat.div_lt_of_lt_mul r.isLt⟩, ⟨col.val / s, Nat.div_lt_of_lt_mul col.isLt⟩,
          ch),
         (⟨r.val % s, Nat.mod_lt _ hs⟩, ⟨col.val % s, Nat.mod_lt _ hs⟩))
      invFun := fun ⟨⟨r, col, ch⟩, ⟨u, v⟩⟩ ↦
        (⟨s * r.val + u.val, poolIdx_lt r u⟩, ⟨s * col.val + v.val, poolIdx_lt col v⟩, ch)
      left_inv := fun ⟨r, col, ch⟩ ↦ by
        refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) rfl)
        · exact Nat.div_add_mod r.val s
        · exact Nat.div_add_mod col.val s
      right_inv := fun ⟨⟨r, col, ch⟩, ⟨u, v⟩⟩ ↦ by
        refine Prod.ext (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) rfl))
          (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
        · dsimp only
          rw [Nat.mul_add_div hs, Nat.div_eq_of_lt u.isLt, add_zero]
        · dsimp only
          rw [Nat.mul_add_div hs, Nat.div_eq_of_lt v.isLt, add_zero]
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt] }
  have hsum : (∑ idx : Fin (s * h) × Fin (s * w) × Fin c,
      (upsample2D (s := s) x idx - upsample2D (s := s) y idx) ^ 2) =
      ((s * s : ℕ) : ℝ) * ∑ idx : Fin h × Fin w × Fin c, (x idx - y idx) ^ 2 := by
    rw [Fintype.sum_equiv e _ (fun p : (Fin h × Fin w × Fin c) × (Fin s × Fin s) ↦
      (x p.1 - y p.1) ^ 2) (fun ⟨r, col, ch⟩ ↦ by
        rw [upsample2D_apply, upsample2D_apply]
        rfl)]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
  have hcard : (Fintype.card (Fin (s * h) × Fin (s * w) × Fin c) : ℝ) =
      ((s * s : ℕ) : ℝ) * (Fintype.card (Fin h × Fin w × Fin c) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    ring
  have hs0 : ((s * s : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hsum, hcard, mul_div_mul_left _ _ hs0]

/-! ### Mean Squared Error and Dataset Empirical Risk (§3) -/

/-- Mean Squared Error is always non-negative. -/
theorem imageMSE_nonneg {ι : Type*} [Fintype ι] (x y : ι → ℝ) : 0 ≤ imageMSE x y := by
  rw [imageMSE_eq_sum_div]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Mean Squared Error is symmetric. -/
theorem imageMSE_symm {ι : Type*} [Fintype ι] (x y : ι → ℝ) : imageMSE x y = imageMSE y x := by
  rw [imageMSE_eq_sum_div, imageMSE_eq_sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Mean Squared Error of any tensor with itself is zero. -/
@[simp] theorem imageMSE_self {ι : Type*} [Fintype ι] (x : ι → ℝ) : imageMSE x x = 0 := by
  rw [imageMSE_eq_sum_div]
  simp

/-- On a nonempty index type, Mean Squared Error vanishes if and only if the two tensors are
equal (§3). -/
theorem imageMSE_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] (x y : ι → ℝ) :
    imageMSE x y = 0 ↔ x = y := by
  rw [imageMSE_eq_sum_div]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_eq_zero_iff, or_iff_left hcard, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  constructor
  · intro h
    funext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
  · intro h i _
    rw [h, sub_self, zero_pow two_ne_zero]

/-- Mean Squared Error scales quadratically under scalar multiplication. -/
theorem imageMSE_smul {ι : Type*} [Fintype ι] (c : ℝ) (x y : ι → ℝ) :
    imageMSE (c • x) (c • y) = c ^ 2 * imageMSE x y := by
  rw [imageMSE_eq_sum_div, imageMSE_eq_sum_div, mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The dataset empirical MSE training loss is non-negative (§3). -/
theorem autoencoderEmpiricalMSE_nonneg {ι : Type*} [Fintype ι] {Z : Type*} {m : ℕ}
    (dataset : Fin m → (ι → ℝ)) (ae : Autoencoder (ι → ℝ) Z) :
    0 ≤ autoencoderEmpiricalMSE dataset ae := by
  rw [autoencoderEmpiricalMSE_eq_sum_div]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ imageMSE_nonneg _ _) (Nat.cast_nonneg _)

/-- On a nonempty dataset of nonempty tensors, empirical MSE vanishes if and only if the
autoencoder reconstructs every training sample exactly (§3). -/
theorem autoencoderEmpiricalMSE_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {Z : Type*} {m : ℕ} (hm : 0 < m) (dataset : Fin m → (ι → ℝ))
    (ae : Autoencoder (ι → ℝ) Z) :
    autoencoderEmpiricalMSE dataset ae = 0 ↔
      ∀ i : Fin m, ae.reconstruct (dataset i) = dataset i := by
  rw [autoencoderEmpiricalMSE_eq_sum_div]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [div_eq_zero_iff, or_iff_left hm0,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ imageMSE_nonneg _ _]
  constructor
  · intro h i
    exact (imageMSE_eq_zero_iff _ _).mp (h i (Finset.mem_univ i))
  · intro h i _
    rw [h i, imageMSE_self]

/-! ### Bottleneck Impossibility Theorems for Lossy Autoencoder Compression (§3, §4.2) -/

/-- Finite pigeonhole bottleneck theorem: whenever the quantized latent space `Z` has strictly
smaller cardinality than the input image space `X`, every autoencoder exhibits distinct inputs
with identical latent codes and therefore cannot achieve lossless reconstruction on all inputs
(§3, §4.2). -/
theorem autoencoder_exists_collision_of_card_lt {X Z : Type*} [Fintype X] [Fintype Z]
    (hlt : Fintype.card Z < Fintype.card X) (ae : Autoencoder X Z) :
    (∃ x₁ x₂ : X, x₁ ≠ x₂ ∧ ae.encode x₁ = ae.encode x₂ ∧
        ae.reconstruct x₁ = ae.reconstruct x₂) ∧
      ¬ ∀ x : X, ae.reconstruct x = x := by
  obtain ⟨x₁, x₂, hne, henc⟩ := Fintype.exists_ne_map_eq_of_card_lt ae.encode hlt
  have hrec : ae.reconstruct x₁ = ae.reconstruct x₂ := by
    rw [Autoencoder.reconstruct_apply, Autoencoder.reconstruct_apply, henc]
  refine ⟨⟨x₁, x₂, hne, henc, hrec⟩, fun hall ↦ hne ?_⟩
  rw [← hall x₁, ← hall x₂, hrec]

/-- Concrete CIFAR-10 `3 : 1` bottleneck impossibility (`8192 < 24576` bits): no autoencoder
mapping CIFAR-10 `32 × 32 × 3` images into `8 × 8 × 16` 8-bit latent tensors can reconstruct
every CIFAR-10 image losslessly (§3, §4.2). -/
theorem cifar10_latent_not_lossless
    (ae : Autoencoder (PixelTensor cifar10Shape) (PixelTensor cifar10LatentShape)) :
    ¬ ∀ x : PixelTensor cifar10Shape, ae.reconstruct x = x := by
  have hlt : Fintype.card (PixelTensor cifar10LatentShape) <
      Fintype.card (PixelTensor cifar10Shape) := by
    rw [card_pixelTensor, card_pixelTensor]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  exact (autoencoder_exists_collision_of_card_lt hlt ae).2

/-- Concrete MNIST `3 : 1` bottleneck impossibility (`6272 < 18816` bits): no autoencoder mapping
`28 × 28 × 3` 8-bit images into `28 × 28 × 1` 8-bit latent tensors can reconstruct every input
losslessly (§1, §3). -/
theorem mnist_latent_not_lossless
    (ae : Autoencoder (PixelTensor mnist3ChShape) (PixelTensor mnistLatentShape)) :
    ¬ ∀ x : PixelTensor mnist3ChShape, ae.reconstruct x = x := by
  have hlt : Fintype.card (PixelTensor mnistLatentShape) <
      Fintype.card (PixelTensor mnist3ChShape) := by
    rw [card_pixelTensor, card_pixelTensor]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  exact (autoencoder_exists_collision_of_card_lt hlt ae).2

/-- Linear rank-nullity bottleneck theorem: any real linear encoder compressing `dIn` coordinates
into strictly fewer `dLat < dIn` latent coordinates has a nontrivial kernel, so any zero-preserving
decoder incurs strictly positive reconstruction MSE on some input (§3). -/
theorem linearAutoencoder_positive_mse_of_lt {dIn dLat : ℕ} (hlt : dLat < dIn)
    (E : (Fin dIn → ℝ) →ₗ[ℝ] (Fin dLat → ℝ)) (D : (Fin dLat → ℝ) → (Fin dIn → ℝ))
    (hD0 : D 0 = 0) :
    ∃ x : Fin dIn → ℝ, x ≠ 0 ∧ E x = 0 ∧ 0 < imageMSE (D (E x)) x := by
  have hnotinj : ¬ Function.Injective E := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin] at hle
    omega
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
  push Not at hnotinj
  obtain ⟨x, hxker, hxne⟩ := hnotinj
  have hEx : E x = 0 := LinearMap.mem_ker.mp hxker
  have : Nonempty (Fin dIn) := ⟨⟨0, by omega⟩⟩
  have hne0 : imageMSE (D (E x)) x ≠ 0 := by
    intro h0
    have heq := (imageMSE_eq_zero_iff (D (E x)) x).mp h0
    rw [hEx, hD0] at heq
    exact hxne heq.symm
  exact ⟨x, hxne, hEx, lt_of_le_of_ne (imageMSE_nonneg _ _) (Ne.symm hne0)⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witness -/

/-- Non-degenerate joint-hypothesis witness exercising `maxPool2D`, `upsample2D`, `imageMSE`, and
`linearAutoencoder_positive_mse_of_lt` simultaneously on non-trivial `2 × 2 × 3` / `4 × 4 × 3`
tensors and a `3 → 2` real bottleneck. -/
theorem autoencoderOps_nonvacuity_witness :
    ∃ (x : ImageTensor 2 2 3) (E : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      (D : (Fin 2 → ℝ) → (Fin 3 → ℝ)),
      x ≠ 0 ∧
      maxPool2D (by decide : 0 < 2) (upsample2D (s := 2) x) = x ∧
      imageMSE (upsample2D (s := 2) x) (upsample2D (s := 2) (2 • x)) =
        imageMSE x (2 • x) ∧
      ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ E v = 0 ∧ 0 < imageMSE (D (E v)) v := by
  let x : ImageTensor 2 2 3 := fun ⟨r, c, ch⟩ ↦ (r.val : ℝ) + (c.val : ℝ) + (ch.val : ℝ) + 1
  let E : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v i ↦ v ⟨i.val, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let D : (Fin 2 → ℝ) → (Fin 3 → ℝ) :=
    fun z j ↦ if hj : j.val < 2 then z ⟨j.val, hj⟩ else 0
  have hxne : x ≠ 0 := by
    intro hx0
    have h0 := congrFun hx0 (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
    dsimp only [x, Pi.zero_apply] at h0
    norm_num at h0
  refine ⟨x, E, D, hxne, maxPool2D_upsample2D (by decide) x,
    imageMSE_upsample2D (by decide) x (2 • x), ?_⟩
  exact linearAutoencoder_positive_mse_of_lt (by decide : 2 < 3) E D (by
    funext j
    dsimp only [D]
    split_ifs <;> rfl)

end Papers.arxiv_2504_00497
