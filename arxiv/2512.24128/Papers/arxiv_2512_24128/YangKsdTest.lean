module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Ebner, Daniel Hlubinka, "A
   goodness-of-fit test for the Zeta distribution with unknown parameter", arXiv:2512.24128,
   https://arxiv.org/abs/2512.24128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Probability.Distributions.Zipf.Finite

import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Yang et al. (2018) Adapted Kernelized Stein Discrepancy Test

Formalization of the adapted Kernelized Stein Discrepancy (KSD) goodness-of-fit test
($S_{\mathrm{KSD}}$) from Section 3 of Bruno Ebner
and Daniel Hlubinka, *"A goodness-of-fit test for the Zeta distribution with unknown parameter"*,
`arXiv:2512.24128v1`:

* **Cyclic neighbor shifts & discrete score**: `yangFwd`, `yangBwd`, inverse properties on
  `Set.Icc 1 K` (`yangBwd_yangFwd`, `yangFwd_yangBwd`), and `yangScore`.
* **Stein kernel & Gaussian RBF positive semidefiniteness**: `yangSteinKernel`,
  `gaussianRbfKernel`, `posSemidef_gaussianRbfKernel`, and `posSemidef_yangSteinKernel`.
* **U-statistic & finite-support Gibbs null expectation**: `yangKsdStat`, V-statistic
  nonnegativity (`yangKsd_vStat_nonneg`, `yangKsdStat_mul_add_diag_nonneg`), and null expectation
  under `TauCeti.Probability.finiteZipfMeasure` (`integral_yangSteinOp_finiteZipfMeasure`,
  `integral_yangSteinKernel_finiteZipfMeasure_left`,
  `integral_yangSteinKernel_finiteZipfMeasure_right`, `integral_yangKsd_finiteZipfMeasure`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_24128

/-! ### Yang et al. (2018) Adapted Kernelized Stein Discrepancy -/

section YangKsd

/-- Forward cyclic neighbor $\tau(x) = x + 1$ for $x < K$ and $\tau(x) = 1$ otherwise, on the
finite support $\{1, \dots, K\}$. -/
def yangFwd (K x : ℕ) : ℕ :=
  if x < K then x + 1 else 1

/-- Unfolding identity for `Papers.arxiv_2512_24128.yangFwd`. -/
lemma yangFwd_def (K x : ℕ) : yangFwd K x = if x < K then x + 1 else 1 := rfl

@[simp]
lemma yangFwd_of_lt {K x : ℕ} (hx : x < K) : yangFwd K x = x + 1 :=
  ite_eq_left hx

@[simp]
lemma yangFwd_of_le {K x : ℕ} (hx : K ≤ x) : yangFwd K x = 1 :=
  ite_eq_right (not_lt.mpr hx)

/-- Backward cyclic neighbor $\rho(x) = x - 1$ for $x > 1$ and $\rho(x) = K$ otherwise, on the
finite support $\{1, \dots, K\}$. -/
def yangBwd (K x : ℕ) : ℕ :=
  if 1 < x then x - 1 else K

/-- Unfolding identity for `Papers.arxiv_2512_24128.yangBwd`. -/
lemma yangBwd_def (K x : ℕ) : yangBwd K x = if 1 < x then x - 1 else K := rfl

@[simp]
lemma yangBwd_of_one_lt {K x : ℕ} (hx : 1 < x) : yangBwd K x = x - 1 :=
  ite_eq_left hx

@[simp]
lemma yangBwd_of_le_one {K x : ℕ} (hx : x ≤ 1) : yangBwd K x = K :=
  ite_eq_right (not_lt.mpr hx)

/-- For `1 ≤ K`, `yangFwd K x` maps into `Set.Icc 1 K`. -/
theorem yangFwd_mem_Icc {K : ℕ} (hK : 1 ≤ K) (x : ℕ) : yangFwd K x ∈ Set.Icc 1 K := by
  rw [yangFwd_def, Set.mem_Icc]
  split_ifs <;> omega

/-- For `x ∈ Set.Icc 1 K`, `yangBwd K x` lies in `Set.Icc 1 K`. -/
theorem yangBwd_mem_Icc {K x : ℕ} (hx : x ∈ Set.Icc 1 K) : yangBwd K x ∈ Set.Icc 1 K := by
  rw [Set.mem_Icc] at hx ⊢
  by_cases hx1 : 1 < x
  · rw [yangBwd_of_one_lt hx1]
    omega
  · rw [yangBwd_of_le_one (not_lt.mp hx1)]
    exact ⟨hx.1.trans hx.2, le_rfl⟩

/-- Left-inverse property `yangBwd K (yangFwd K x) = x` on `Set.Icc 1 K`. -/
theorem yangBwd_yangFwd {K x : ℕ} (hx : x ∈ Set.Icc 1 K) : yangBwd K (yangFwd K x) = x := by
  rw [Set.mem_Icc] at hx
  by_cases hlt : x < K
  · rw [yangFwd_of_lt hlt, yangBwd_of_one_lt (by omega)]
    omega
  · have hxeq : x = K := le_antisymm hx.2 (not_lt.mp hlt)
    rw [hxeq, yangFwd_of_le le_rfl, yangBwd_of_le_one le_rfl]

/-- Right-inverse property `yangFwd K (yangBwd K x) = x` on `Set.Icc 1 K`. -/
theorem yangFwd_yangBwd {K x : ℕ} (hx : x ∈ Set.Icc 1 K) : yangFwd K (yangBwd K x) = x := by
  rw [Set.mem_Icc] at hx
  by_cases hx1 : 1 < x
  · rw [yangBwd_of_one_lt hx1, yangFwd_of_lt (by omega)]
    omega
  · have hxeq : x = 1 := le_antisymm (not_lt.mp hx1) hx.1
    rw [yangBwd_of_le_one (not_lt.mp hx1), yangFwd_of_le le_rfl, hxeq]

/-- Discrete score function $s_{\widehat{s}_n}(x) = 1 - (x / \tau(x))^{\widehat{s}_n}$ for the
adapted Yang et al. (2018) test on $\{1, \dots, K\}$. -/
noncomputable def yangScore (K : ℕ) (s_hat : ℝ) (x : ℕ) : ℝ :=
  1 - ((x : ℝ) / (yangFwd K x : ℝ)) ^ s_hat

/-- Unfolding identity for `Papers.arxiv_2512_24128.yangScore`. -/
lemma yangScore_def (K : ℕ) (s_hat : ℝ) (x : ℕ) :
    yangScore K s_hat x = 1 - ((x : ℝ) / (yangFwd K x : ℝ)) ^ s_hat :=
  rfl

/-- Discrete Stein kernel $\kappa_{\widehat{s}_n}(x, x')$ induced by a base kernel
$k : \mathbb{N} \to \mathbb{N} \to \mathbb{R}$ and backward shift $\rho = \mathrm{yangBwd}\, K$. -/
noncomputable def yangSteinKernel (k : ℕ → ℕ → ℝ) (K : ℕ) (s_hat : ℝ) (x x' : ℕ) : ℝ :=
  yangScore K s_hat x * k x x' * yangScore K s_hat x'
    - yangScore K s_hat x * (k x x' - k x (yangBwd K x'))
    - (k x x' - k (yangBwd K x) x') * yangScore K s_hat x'
    + (k x x' - k (yangBwd K x) x' - k x (yangBwd K x') + k (yangBwd K x) (yangBwd K x'))

/-- Unfolding identity for `Papers.arxiv_2512_24128.yangSteinKernel`. -/
lemma yangSteinKernel_def (k : ℕ → ℕ → ℝ) (K : ℕ) (s_hat : ℝ) (x x' : ℕ) :
    yangSteinKernel k K s_hat x x' =
      yangScore K s_hat x * k x x' * yangScore K s_hat x'
        - yangScore K s_hat x * (k x x' - k x (yangBwd K x'))
        - (k x x' - k (yangBwd K x) x') * yangScore K s_hat x'
        + (k x x' - k (yangBwd K x) x' - k x (yangBwd K x') + k (yangBwd K x) (yangBwd K x')) :=
  rfl

/-- Bilinear factorization of `Papers.arxiv_2512_24128.yangSteinKernel` in terms of the shifted
weights `yangScore K s_hat x - 1` and point evaluations at `(x, yangBwd K x)`. -/
theorem yangSteinKernel_eq_factor (k : ℕ → ℕ → ℝ) (K : ℕ) (s_hat : ℝ) (x x' : ℕ) :
    yangSteinKernel k K s_hat x x' =
      (yangScore K s_hat x - 1) * (yangScore K s_hat x' - 1) * k x x'
        + (yangScore K s_hat x - 1) * k x (yangBwd K x')
        + (yangScore K s_hat x' - 1) * k (yangBwd K x) x'
        + k (yangBwd K x) (yangBwd K x') := by
  rw [yangSteinKernel_def]
  ring

/-- Symmetry of `Papers.arxiv_2512_24128.yangSteinKernel` whenever the underlying kernel `k` is
symmetric. -/
theorem yangSteinKernel_comm {k : ℕ → ℕ → ℝ} (hk : ∀ a b, k a b = k b a)
    (K : ℕ) (s_hat : ℝ) (x x' : ℕ) :
    yangSteinKernel k K s_hat x x' = yangSteinKernel k K s_hat x' x := by
  simp only [yangSteinKernel_def, hk x x', hk x (yangBwd K x'), hk (yangBwd K x) x',
    hk (yangBwd K x) (yangBwd K x')]
  ring

/-- Gaussian RBF kernel $k(x, x') = \exp(-(x - x')^2 / 2)$ on $\mathbb{N}$ used in the simulation
implementation of the adapted Yang et al. (2018) test. -/
noncomputable def gaussianRbfKernel (x x' : ℕ) : ℝ :=
  Real.exp (-((x : ℝ) - (x' : ℝ)) ^ 2 / 2)

/-- Unfolding identity for `Papers.arxiv_2512_24128.gaussianRbfKernel`. -/
lemma gaussianRbfKernel_def (x x' : ℕ) :
    gaussianRbfKernel x x' = Real.exp (-((x : ℝ) - (x' : ℝ)) ^ 2 / 2) :=
  rfl

/-- Symmetry of `Papers.arxiv_2512_24128.gaussianRbfKernel`. -/
theorem gaussianRbfKernel_comm (x x' : ℕ) :
    gaussianRbfKernel x x' = gaussianRbfKernel x' x := by
  rw [gaussianRbfKernel_def, gaussianRbfKernel_def]
  congr 1
  ring

/-- Diagonal normalization `gaussianRbfKernel x x = 1`. -/
@[simp]
theorem gaussianRbfKernel_self (x : ℕ) : gaussianRbfKernel x x = 1 := by
  simp [gaussianRbfKernel_def]

/-- Strict positivity of `Papers.arxiv_2512_24128.gaussianRbfKernel`. -/
theorem gaussianRbfKernel_pos (x x' : ℕ) : 0 < gaussianRbfKernel x x' :=
  Real.exp_pos _

/-- Unit upper bound `gaussianRbfKernel x x' ≤ 1`. -/
theorem gaussianRbfKernel_le_one (x x' : ℕ) : gaussianRbfKernel x x' ≤ 1 := by
  rw [gaussianRbfKernel_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) zero_le_two

/-- The Gaussian RBF kernel `gaussianRbfKernel` is positive semidefinite as a kernel on `ℕ`. -/
theorem posSemidef_gaussianRbfKernel : Matrix.PosSemidef gaussianRbfKernel := by
  rw [TauCeti.posSemidef_iff_finite_sum]
  refine ⟨fun a b ↦ by simp [gaussianRbfKernel_comm], fun {ι : Type} _ v c ↦ ?_⟩
  let μ : Measure ℝ := gaussianReal 0 1
  let f : ι → ℝ → ℂ := fun i z ↦ Complex.exp (((v i : ℝ) * z : ℝ) * Complex.I)
  have hkern (i j : ι) :
      (gaussianRbfKernel (v i) (v j) : ℂ) = ∫ z : ℝ, f i z * star (f j z) ∂μ := by
    have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) ((v i : ℝ) - (v j : ℝ))
    rw [charFun_apply_real] at hcf
    have hnorm : (gaussianRbfKernel (v i) (v j) : ℂ) =
        Complex.exp ((((v i : ℝ) - (v j : ℝ) : ℝ) : ℂ) * (0 : ℝ) * Complex.I -
          ((1 : ℝ≥0) : ℝ) * (((v i : ℝ) - (v j : ℝ) : ℝ) : ℂ) ^ 2 / 2) := by
      rw [gaussianRbfKernel_def, Complex.ofReal_exp]
      congr 1; push_cast; ring
    rw [hnorm, ← hcf]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only [f, RCLike.star_def]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  have hprod_int (i j : ι) :
      Integrable (fun z ↦ (c i : ℂ) * f i z * star ((c j : ℂ) * f j z)) μ := by
    refine (integrable_const (|c i| * |c j|)).mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · have hc : Continuous (fun z : ℝ ↦ (c i : ℂ) * f i z * star ((c j : ℂ) * f j z)) := by
        dsimp only [f, RCLike.star_def]; fun_prop
      exact hc.aestronglyMeasurable
    · dsimp only [f]
      rw [norm_mul, norm_mul, norm_star, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_exp_ofReal_mul_I, mul_one, mul_one]
  have hcomplex :
      ((∑ i : ι, ∑ j : ι, star (c i) * gaussianRbfKernel (v i) (v j) * c j : ℝ) : ℂ) =
        ((∫ z : ℝ, ‖∑ i : ι, (c i : ℂ) * f i z‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    simp only [star_trivial, Complex.ofReal_sum, Complex.ofReal_mul, hkern]
    have hswap : (∑ i : ι, ∑ j : ι, (c i : ℂ) * (∫ z : ℝ, f i z * star (f j z) ∂μ) * c j) =
        ∑ i : ι, ∑ j : ι, ∫ z : ℝ, (c i : ℂ) * f i z * star ((c j : ℂ) * f j z) ∂μ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp only [RCLike.star_def, map_mul, Complex.conj_ofReal]; ring
    rw [hswap]
    simp_rw [← integral_finsetSum _ (fun j _ ↦ hprod_int _ j)]
    rw [← integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hprod_int i j)),
      ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hfactor : (∑ i : ι, ∑ j : ι, (c i : ℂ) * f i z * star ((c j : ℂ) * f j z)) =
        (∑ i : ι, (c i : ℂ) * f i z) * star (∑ j : ι, (c j : ℂ) * f j z) := by
      rw [star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    dsimp only
    rw [hfactor, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_injective hcomplex]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Positive semidefiniteness of `Papers.arxiv_2512_24128.yangSteinKernel` whenever the base
kernel `k` is positive semidefinite. -/
theorem posSemidef_yangSteinKernel {k : ℕ → ℕ → ℝ} (hk : Matrix.PosSemidef k)
    (K : ℕ) (s_hat : ℝ) : Matrix.PosSemidef (yangSteinKernel k K s_hat) := by
  classical
  rw [TauCeti.posSemidef_iff_finite_sum] at hk ⊢
  refine ⟨fun a b ↦ ?_, fun {ι : Type} _ v c ↦ ?_⟩
  · rw [star_trivial, yangSteinKernel_comm (fun x y ↦ by simpa only [star_trivial] using hk.1 x y)]
  · let S : Finset ℕ := Finset.image v Finset.univ ∪ Finset.image (yangBwd K ∘ v) Finset.univ
    let w : ι → S → ℝ := fun i z ↦
      (if v i = (z : ℕ) then yangScore K s_hat (v i) - 1 else 0) +
        (if yangBwd K (v i) = (z : ℕ) then 1 else 0)
    let d : S → ℝ := fun z ↦ ∑ i : ι, c i * w i z
    have hw_eval (i : ι) (g : ℕ → ℝ) :
        ∑ z : S, w i z * g (z : ℕ) =
          (yangScore K s_hat (v i) - 1) * g (v i) + g (yangBwd K (v i)) := by
      have hv_mem : v i ∈ S :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hb_mem : yangBwd K (v i) ∈ S :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simp only [w, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul]
      rw [Finset.sum_eq_single ⟨v i, hv_mem⟩
        (fun z _ hz ↦ by simp [show v i ≠ (z : ℕ) from fun h ↦ hz (Subtype.ext h.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single ⟨yangBwd K (v i), hb_mem⟩
        (fun z _ hz ↦ by simp [show yangBwd K (v i) ≠ (z : ℕ) from fun h ↦ hz (Subtype.ext h.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have hquad :
        ∑ i : ι, ∑ j : ι, star (c i) * yangSteinKernel k K s_hat (v i) (v j) * c j =
          ∑ x : S, ∑ y : S, star (d x) * k (x : ℕ) (y : ℕ) * d y := by
      have hcomm :
          (∑ x : S, ∑ y : S, star (d x) * k (x : ℕ) (y : ℕ) * d y) =
            ∑ i : ι, ∑ j : ι, c i * c j *
              (∑ x : S, w i x * (∑ y : S, w j y * k (x : ℕ) (y : ℕ))) := by
        calc ∑ x : S, ∑ y : S, star (d x) * k (x : ℕ) (y : ℕ) * d y
            = ∑ x : S, ∑ y : S, ∑ i : ι, ∑ j : ι,
                (c i * w i x) * (c j * w j y) * k (x : ℕ) (y : ℕ) := by
                refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
                simp only [star_trivial, d, Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ x : S, ∑ i : ι, ∑ y : S, ∑ j : ι,
                (c i * w i x) * (c j * w j y) * k (x : ℕ) (y : ℕ) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ i : ι, ∑ j : ι, ∑ x : S, ∑ y : S,
                (c i * w i x) * (c j * w j y) * k (x : ℕ) (y : ℕ) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hxy : (∑ x : S, ∑ y : S, ∑ j : ι,
                    (c i * w i x) * (c j * w j y) * k (x : ℕ) (y : ℕ)) =
                    ∑ x : S, ∑ j : ι, ∑ y : S,
                      (c i * w i x) * (c j * w j y) * k (x : ℕ) (y : ℕ) :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                rw [hxy, Finset.sum_comm]
          _ = ∑ i : ι, ∑ j : ι, c i * c j *
                (∑ x : S, w i x * (∑ y : S, w j y * k (x : ℕ) (y : ℕ))) := by
                refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [Finset.mul_sum]
                exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hcomm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [star_trivial]
      have hj (x : S) :
          (∑ y : S, w j y * k (x : ℕ) (y : ℕ)) =
            (yangScore K s_hat (v j) - 1) * k (x : ℕ) (v j) + k (x : ℕ) (yangBwd K (v j)) :=
        hw_eval j (fun y ↦ k (x : ℕ) y)
      simp_rw [hj, mul_add]
      rw [Finset.sum_add_distrib]
      have hsx :
          (∑ x : S, w i x * ((yangScore K s_hat (v j) - 1) * k (x : ℕ) (v j))) =
            (yangScore K s_hat (v j) - 1) * ∑ x : S, w i x * k (x : ℕ) (v j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsx, hw_eval i (fun x ↦ k x (v j)), hw_eval i (fun x ↦ k x (yangBwd K (v j))),
        yangSteinKernel_eq_factor]
      ring
    rw [hquad]
    exact hk.2 (fun z : S ↦ (z : ℕ)) d

/-- Adapted Yang et al. (2018) kernelized Stein discrepancy U-statistic
on the empirical support `{1, ..., K_n}` with `K_n = Finset.univ.sup X`. Totalized to `0` when
`n ≤ 1`. -/
noncomputable def yangKsdStat (k : ℕ → ℕ → ℝ) (s_hat : ℝ) (n : ℕ) (X : Fin n → ℕ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
    ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      yangSteinKernel k (Finset.univ.sup X) s_hat (X i) (X j)

/-- Unfolding identity for `Papers.arxiv_2512_24128.yangKsdStat`. -/
lemma yangKsdStat_def (k : ℕ → ℕ → ℝ) (s_hat : ℝ) (n : ℕ) (X : Fin n → ℕ) :
    yangKsdStat k s_hat n X =
      ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          yangSteinKernel k (Finset.univ.sup X) s_hat (X i) (X j) :=
  rfl

@[simp]
lemma yangKsdStat_zero (k : ℕ → ℕ → ℝ) (s_hat : ℝ) (X : Fin 0 → ℕ) :
    yangKsdStat k s_hat 0 X = 0 := by
  simp [yangKsdStat_def]

@[simp]
lemma yangKsdStat_one (k : ℕ → ℕ → ℝ) (s_hat : ℝ) (X : Fin 1 → ℕ) :
    yangKsdStat k s_hat 1 X = 0 := by
  simp [yangKsdStat_def]

/-- Positive-semidefinite V-statistic nonnegativity: whenever `k` is positive semidefinite, the
full double sum of `yangSteinKernel k K s_hat (X i) (X j)` is nonnegative. -/
theorem yangKsd_vStat_nonneg {k : ℕ → ℕ → ℝ} (hk : Matrix.PosSemidef k) (K : ℕ)
    (s_hat : ℝ) (n : ℕ) (X : Fin n → ℕ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, yangSteinKernel k K s_hat (X i) (X j) := by
  simpa only [star_trivial, one_mul, mul_one] using
    (TauCeti.posSemidef_iff_finite_sum.mp (posSemidef_yangSteinKernel hk K s_hat)).2
      X (fun _ ↦ 1)

/-- V-statistic nonnegativity specialized to `gaussianRbfKernel` and `K = Finset.univ.sup X`. -/
theorem yangKsd_vStat_gaussianRbf_nonneg (s_hat : ℝ) (n : ℕ) (X : Fin n → ℕ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      yangSteinKernel gaussianRbfKernel (Finset.univ.sup X) s_hat (X i) (X j) :=
  yangKsd_vStat_nonneg posSemidef_gaussianRbfKernel (Finset.univ.sup X) s_hat n X

/-- Decomposition of the V-statistic into `(n * (n - 1)) * yangKsdStat` plus the diagonal sum. -/
theorem yangKsdStat_mul_add_diag_eq_vStat (k : ℕ → ℕ → ℝ) (s_hat : ℝ) {n : ℕ} (hn : 2 ≤ n)
    (X : Fin n → ℕ) :
    (n : ℝ) * ((n : ℝ) - 1) * yangKsdStat k s_hat n X +
        ∑ i : Fin n, yangSteinKernel k (Finset.univ.sup X) s_hat (X i) (X i) =
      ∑ i : Fin n, ∑ j : Fin n, yangSteinKernel k (Finset.univ.sup X) s_hat (X i) (X j) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hmul : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := mul_ne_zero hn0 hn1
  rw [yangKsdStat_def, ← mul_assoc, mul_inv_cancel₀ hmul, one_mul, add_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.add_sum_erase Finset.univ
    (fun j ↦ yangSteinKernel k (Finset.univ.sup X) s_hat (X i) (X j)) (Finset.mem_univ i)

/-- Positive-semidefinite lower bound relating the U-statistic `yangKsdStat` and its diagonal
contribution when `k` is positive semidefinite and `2 ≤ n`. -/
theorem yangKsdStat_mul_add_diag_nonneg {k : ℕ → ℕ → ℝ} (hk : Matrix.PosSemidef k)
    (s_hat : ℝ) {n : ℕ} (hn : 2 ≤ n) (X : Fin n → ℕ) :
    0 ≤ (n : ℝ) * ((n : ℝ) - 1) * yangKsdStat k s_hat n X +
      ∑ i : Fin n, yangSteinKernel k (Finset.univ.sup X) s_hat (X i) (X i) := by
  rw [yangKsdStat_mul_add_diag_eq_vStat k s_hat hn X]
  exact yangKsd_vStat_nonneg hk (Finset.univ.sup X) s_hat n X

/-- Discrete Gibbs/Stein weighted sum identity for `yangScore` and `yangBwd` on `{1, ..., K}`. -/
theorem sum_rpow_neg_mul_yangSteinOp_eq_zero {K : ℕ} (hK : 1 ≤ K) (s_hat : ℝ) (f : ℕ → ℝ) :
    ∑ x ∈ Finset.Icc 1 K,
      (x : ℝ) ^ (-s_hat) * (yangScore K s_hat x * f x - (f x - f (yangBwd K x))) = 0 := by
  have hterm : ∀ x ∈ Finset.Icc 1 K,
      (x : ℝ) ^ (-s_hat) * (yangScore K s_hat x * f x - (f x - f (yangBwd K x))) =
        (x : ℝ) ^ (-s_hat) * f (yangBwd K x) - (yangFwd K x : ℝ) ^ (-s_hat) * f x := by
    intro x hx
    have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (Finset.mem_Icc.mp hx).1
    have hfwd_pos : (0 : ℝ) < yangFwd K x :=
      Nat.cast_pos.mpr (yangFwd_mem_Icc hK x).1
    have hpow : (x : ℝ) ^ (-s_hat) * ((x : ℝ) / (yangFwd K x : ℝ)) ^ s_hat =
        (yangFwd K x : ℝ) ^ (-s_hat) := by
      rw [Real.div_rpow hx_pos.le hfwd_pos.le, Real.rpow_neg hx_pos.le,
        Real.rpow_neg hfwd_pos.le]
      have hne : (x : ℝ) ^ s_hat ≠ 0 := (Real.rpow_pos_of_pos hx_pos s_hat).ne'
      field_simp [hne]
    rw [yangScore_def]
    calc (x : ℝ) ^ (-s_hat) * ((1 - ((x : ℝ) / (yangFwd K x : ℝ)) ^ s_hat) * f x -
          (f x - f (yangBwd K x)))
        = (x : ℝ) ^ (-s_hat) * f (yangBwd K x) -
            ((x : ℝ) ^ (-s_hat) * ((x : ℝ) / (yangFwd K x : ℝ)) ^ s_hat) * f x := by ring
      _ = (x : ℝ) ^ (-s_hat) * f (yangBwd K x) - (yangFwd K x : ℝ) ^ (-s_hat) * f x := by
          rw [hpow]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_bij' (fun x _ ↦ yangBwd K x) (fun y _ ↦ yangFwd K y)
    (fun x hx ↦ Finset.mem_Icc.mpr (yangBwd_mem_Icc (Finset.mem_Icc.mp hx)))
    (fun y _ ↦ Finset.mem_Icc.mpr (yangFwd_mem_Icc hK y))
    (fun x hx ↦ yangFwd_yangBwd (Finset.mem_Icc.mp hx))
    (fun y hy ↦ yangBwd_yangFwd (Finset.mem_Icc.mp hy))
    (fun x hx ↦ ?_)
  rw [yangFwd_yangBwd (Finset.mem_Icc.mp hx)]

/-- Discrete Stein expectation identity under `TauCeti.Probability.finiteZipfMeasure K s_hat`:
for every `1 ≤ K`, real `s_hat`, and test function `f : ℕ → ℝ`, the Yang discrete Stein operator
has expectation `0`. -/
theorem integral_yangSteinOp_finiteZipfMeasure {K : ℕ} (hK : 1 ≤ K) (s_hat : ℝ) (f : ℕ → ℝ) :
    ∫ x, (yangScore K s_hat x * f x - (f x - f (yangBwd K x))) ∂finiteZipfMeasure K s_hat = 0 := by
  rw [integral_finiteZipfMeasure]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div,
    sum_rpow_neg_mul_yangSteinOp_eq_zero hK s_hat f, zero_div]

/-- Left marginal discrete Stein expectation of `yangSteinKernel` vanishes under
`finiteZipfMeasure K s_hat` for every `1 ≤ K` and every `x' : ℕ`. -/
theorem integral_yangSteinKernel_finiteZipfMeasure_left {K : ℕ} (hK : 1 ≤ K)
    (k : ℕ → ℕ → ℝ) (s_hat : ℝ) (x' : ℕ) :
    ∫ x, yangSteinKernel k K s_hat x x' ∂finiteZipfMeasure K s_hat = 0 := by
  let g : ℕ → ℝ := fun x ↦ yangScore K s_hat x' * k x x' - (k x x' - k x (yangBwd K x'))
  have heq : (fun x ↦ yangSteinKernel k K s_hat x x') =
      fun x ↦ yangScore K s_hat x * g x - (g x - g (yangBwd K x)) := by
    ext x
    simp only [g, yangSteinKernel_def]
    ring
  rw [heq]
  exact integral_yangSteinOp_finiteZipfMeasure hK s_hat g

/-- Right marginal discrete Stein expectation of `yangSteinKernel` vanishes under
`finiteZipfMeasure K s_hat` for every `1 ≤ K` and every `x : ℕ`. -/
theorem integral_yangSteinKernel_finiteZipfMeasure_right {K : ℕ} (hK : 1 ≤ K)
    (k : ℕ → ℕ → ℝ) (s_hat : ℝ) (x : ℕ) :
    ∫ x', yangSteinKernel k K s_hat x x' ∂finiteZipfMeasure K s_hat = 0 := by
  let g : ℕ → ℝ := fun x' ↦ yangScore K s_hat x * k x x' - (k x x' - k (yangBwd K x) x')
  have heq : (fun x' ↦ yangSteinKernel k K s_hat x x') =
      fun x' ↦ yangScore K s_hat x' * g x' - (g x' - g (yangBwd K x')) := by
    ext x'
    simp only [g, yangSteinKernel_def]
    ring
  rw [heq]
  exact integral_yangSteinOp_finiteZipfMeasure hK s_hat g

private lemma integrable_comp_pair_finiteZipfMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (s_hat : ℝ)
    (f : ℕ → ℕ → ℝ) {Y Z : Ω → ℕ} (hY : P.map Y = finiteZipfMeasure K s_hat)
    (hZ : P.map Z = finiteZipfMeasure K s_hat) (mY : Measurable Y) (mZ : Measurable Z) :
    Integrable (fun ω ↦ f (Y ω) (Z ω)) P := by
  have hmemY : ∀ᵐ ω ∂P, Y ω ∈ Finset.Icc 1 K := by
    have h1 : ∀ᵐ x ∂(P.map Y), x ∈ Finset.Icc 1 K := by
      rw [hY]
      exact ae_mem_Icc_finiteZipfMeasure K s_hat
    exact ae_of_ae_map mY.aemeasurable h1
  have hmemZ : ∀ᵐ ω ∂P, Z ω ∈ Finset.Icc 1 K := by
    have h1 : ∀ᵐ x ∂(P.map Z), x ∈ Finset.Icc 1 K := by
      rw [hZ]
      exact ae_mem_Icc_finiteZipfMeasure K s_hat
    exact ae_of_ae_map mZ.aemeasurable h1
  let S : Finset (ℕ × ℕ) := Finset.Icc 1 K ×ˢ Finset.Icc 1 K
  let C : ℝ := ((S.sup fun p ↦ ‖f p.1 p.2‖₊ : ℝ≥0) : ℝ)
  refine (integrable_const C).mono' ?_ ?_
  · have hm : Measurable (fun ω ↦ f (Y ω) (Z ω)) :=
      (Measurable.of_discrete (f := fun p : ℕ × ℕ ↦ f p.1 p.2)).comp (mY.prodMk mZ)
    exact hm.aestronglyMeasurable
  · filter_upwards [hmemY, hmemZ] with ω hωY hωZ
    have hmem : (Y ω, Z ω) ∈ S := Finset.mem_product.mpr ⟨hωY, hωZ⟩
    have hle : ‖f (Y ω) (Z ω)‖₊ ≤ S.sup (fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖₊) :=
      Finset.le_sup (f := fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖₊) hmem
    simpa only [C, Real.norm_eq_abs, ← coe_nnNorm, NNReal.coe_le_coe] using hle

/-- Null-expectation property of the fixed-support adapted Yang et al. (2018) U-statistic under any
sample of independent random variables distributed according to `finiteZipfMeasure K s_hat`. -/
theorem integral_yangKsd_of_iIndepFun_finiteZipfMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K n : ℕ} (hK : 1 ≤ K)
    (k : ℕ → ℕ → ℝ) (s_hat : ℝ) {X : Fin n → Ω → ℕ}
    (hX_meas : ∀ i, Measurable (X i)) (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, P.map (X i) = finiteZipfMeasure K s_hat) :
    ∫ ω, ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      yangSteinKernel k K s_hat (X i ω) (X j ω) ∂P = 0 := by
  let μ : Measure ℕ := finiteZipfMeasure K s_hat
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_finiteZipfMeasure hK s_hat
  rw [integral_const_mul]
  suffices hsum : ∫ ω, ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      yangSteinKernel k K s_hat (X i ω) (X j ω) ∂P = 0 by
    rw [hsum, mul_zero]
  have hint (i j : Fin n) :
      Integrable (fun ω ↦ yangSteinKernel k K s_hat (X i ω) (X j ω)) P :=
    integrable_comp_pair_finiteZipfMeasure s_hat (yangSteinKernel k K s_hat)
      (hX_law i) (hX_law j) (hX_meas i) (hX_meas j)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hind : IndepFun (X i) (X j) P := hX_indep.indepFun hij
  have hmap : P.map (fun ω ↦ (X i ω, X j ω)) = μ.prod μ := by
    rw [hind.map_prod_eq_prod_map_map (hX_meas i).aemeasurable (hX_meas j).aemeasurable,
      hX_law i, hX_law j]
  have hmeas_prod :
      Measurable (fun p : ℕ × ℕ ↦ yangSteinKernel k K s_hat p.1 p.2) :=
    Measurable.of_discrete
  have hpair :
      ∫ ω, yangSteinKernel k K s_hat (X i ω) (X j ω) ∂P =
        ∫ p : ℕ × ℕ, yangSteinKernel k K s_hat p.1 p.2 ∂(μ.prod μ) := by
    rw [← hmap, integral_map ((hX_meas i).prodMk (hX_meas j)).aemeasurable
      hmeas_prod.aestronglyMeasurable]
  have hint_prod : Integrable (fun p : ℕ × ℕ ↦ yangSteinKernel k K s_hat p.1 p.2) (μ.prod μ) := by
    rw [← hmap, integrable_map_measure hmeas_prod.aestronglyMeasurable
      ((hX_meas i).prodMk (hX_meas j)).aemeasurable]
    exact hint i j
  rw [hpair, integral_prod _ hint_prod]
  simp [μ, integral_yangSteinKernel_finiteZipfMeasure_right hK k s_hat]

/-- Canonical product-measure specialization of the Yang et al. (2018) null-expectation identity
under `Measure.pi (fun _ : Fin n ↦ finiteZipfMeasure K s_hat)`. -/
theorem integral_yangKsd_finiteZipfMeasure {K n : ℕ} (hK : 1 ≤ K)
    (k : ℕ → ℕ → ℝ) (s_hat : ℝ) :
    ∫ X : Fin n → ℕ, ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
      yangSteinKernel k K s_hat (X i) (X j) ∂Measure.pi
        (fun _ : Fin n ↦ finiteZipfMeasure K s_hat) = 0 := by
  let μ : Measure ℕ := finiteZipfMeasure K s_hat
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_finiteZipfMeasure hK s_hat
  exact integral_yangKsd_of_iIndepFun_finiteZipfMeasure hK k s_hat
    (fun i ↦ measurable_pi_apply i)
    (iIndepFun_pi (μ := fun _ : Fin n ↦ μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ μ) i).map_eq)

end YangKsd

end Papers.arxiv_2512_24128
