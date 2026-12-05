module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Narahari
   Kasagatta Ramesh, Alireza Aghasi, "Delay-Tolerant Augmented-Consensus-based Distributed
   Directed Optimization", arXiv:2510.02889 (v1), https://arxiv.org/abs/2510.02889. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Weight-Bias Coordinates, Softplus/Sigmoid Calculus, and Application Objectives

Weight-bias Euclidean coordinate projections (`augVec`, `weightPart`, `biasPart`), scalar
`softplus` and `sigmoid` calculus, and convexity, gradients, Lipschitz smoothness, and strong
convexity for smooth D-SVM (`smoothSvmObj`), distributed least squares (`leastSquaresObj`), and
regularized logistic regression (`weightedLogRegObj`, `logisticRegObj`).
-/

namespace Papers.arxiv_2510_02889

@[expose] public section

noncomputable section

open Filter Finset Matrix PaperLib.Optimization.FirstOrder Set
open scoped InnerProductSpace Matrix NNReal

/-! ### 3a. Weight-bias Euclidean coordinates and 1D softplus calculus -/

section CoordinatesAndSoftplus

/-- Embeds `(w, b)` into `EuclideanSpace ℝ (Fin (d + 1))`. -/
def augVec {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) w.ofLp b)

/-- Definitional formula for `augVec`. -/
theorem augVec_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    augVec w b = WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) w.ofLp b) := rfl

/-- Coordinate evaluation of `augVec`. -/
@[simp, grind =] theorem augVec_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (i : Fin (d + 1)) : augVec w b i = Fin.snoc (α := fun _ ↦ ℝ) w.ofLp b i := rfl

/-- First `d` coordinates of `augVec w b` recover `w`. -/
theorem augVec_castSucc {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) (k : Fin d) :
    augVec w b k.castSucc = w k := Fin.snoc_castSucc (α := fun _ ↦ ℝ) b w.ofLp k

/-- Last coordinate of `augVec w b` equals `b`. -/
theorem augVec_last {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    augVec w b (Fin.last d) = b := Fin.snoc_last (α := fun _ ↦ ℝ) b w.ofLp

/-- Projects `z : EuclideanSpace ℝ (Fin (d + 1))` onto its first `d` weight coordinates. -/
def weightPart {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Fin.init z.ofLp)

/-- Definitional formula for `weightPart`. -/
theorem weightPart_def {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    weightPart z = WithLp.toLp 2 (Fin.init z.ofLp) := rfl

/-- Coordinate evaluation of `weightPart`. -/
@[simp, grind =] theorem weightPart_apply {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) (k : Fin d) :
    weightPart z k = z k.castSucc := rfl

/-- `weightPart` recovers `w` from `augVec w b`. -/
@[simp, grind =] theorem weightPart_augVec {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    weightPart (augVec w b) = w := by ext k; simp [weightPart_apply]

/-- Extracts the scalar bias coordinate `z (Fin.last d)` from `EuclideanSpace ℝ (Fin (d + 1))`. -/
def biasPart {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ := z (Fin.last d)

/-- Definitional formula for `biasPart`. -/
theorem biasPart_def {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    biasPart z = z (Fin.last d) := rfl

/-- `biasPart` recovers `b` from `augVec w b`. -/
@[simp, grind =] theorem biasPart_augVec {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    biasPart (augVec w b) = b := augVec_last w b

private lemma convexOn_sum_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ univ (f i)) :
    ConvexOn ℝ univ (fun z ↦ ∑ i ∈ s, f i z) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ by
    simpa [smul_eq_mul] using (hf i hi).2 (mem_univ x) (mem_univ y) ha hb hab

private lemma inner_augVec {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (v : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ⟪augVec u v, z⟫_ℝ = ⟪u, weightPart z⟫_ℝ + v * biasPart z := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, augVec_last, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, augVec_castSucc, weightPart_apply, biasPart_def]
  rw [mul_comm v]

private lemma norm_augVec_sq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (v : ℝ) :
    ‖augVec u v‖ ^ 2 = ‖u‖ ^ 2 + v ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, augVec_last,
    EuclideanSpace.real_norm_sq_eq]; simp

private lemma norm_weightPart_le {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖weightPart z‖ ≤ ‖z‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  exact le_add_of_nonneg_right (sq_nonneg (z (Fin.last d)))

private lemma norm_smul_augVec_weightPart_sub_le {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖c • augVec (weightPart x) 0 - c • augVec (weightPart y) 0‖ ≤ c * ‖x - y‖ := by
  have hsub : c • augVec (weightPart x) 0 - c • augVec (weightPart y) 0 =
      c • augVec (weightPart (x - y)) 0 := by
    ext i; refine Fin.lastCases (by simp) (fun k ↦ by simp; ring) i
  rw [hsub, norm_smul, Real.norm_of_nonneg hc]
  refine mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_) hc
  rw [norm_augVec_sq, zero_pow (by norm_num), add_zero]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (norm_weightPart_le (x - y))

private def weightPartCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := weightPart
      map_add' := fun _ _ ↦ by ext k; simp
      map_smul' := fun _ _ ↦ by ext k; simp }
    1 (fun z ↦ by simpa using norm_weightPart_le z)

private lemma convexOn_norm_weightPart_sq (d : ℕ) :
    ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ ‖weightPart z‖ ^ 2) := by
  have h0 := (TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin d)) 2).convexOn
    (fun _ ↦ by positivity)
  convert h0.comp_linearMap (weightPartCLM d).toLinearMap using 1
  · ext z; simp
  · ext z; change ‖weightPart z‖ ^ 2 = (2 / 2 : ℝ) * ‖weightPart z‖ ^ 2; norm_num

private lemma hasFDerivAt_half_norm_weightPart {d : ℕ} (z : EuclideanSpace ℝ (Fin (d + 1))) :
    HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * ‖weightPart x‖ ^ 2)
      (innerSL ℝ (augVec (weightPart z) 0)) z := by
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
      (innerSL ℝ (weightPart z)) (weightPart z) :=
    (((hasStrictFDerivAt_norm_sq (weightPart z)).hasFDerivAt).const_smul (1 / 2 : ℝ)).congr_fderiv
      (by ext v; simp [nsmul_eq_mul, smul_eq_mul])
  refine (h1.comp z (weightPartCLM d).hasFDerivAt).congr_fderiv ?_
  ext v; simp [weightPartCLM, inner_augVec]

/-- Scalar softplus function `t ↦ Real.log (1 + Real.exp t)`. -/
def softplus (t : ℝ) : ℝ := Real.log (1 + Real.exp t)

/-- Definitional formula for `softplus`. -/
theorem softplus_def : softplus = fun t ↦ Real.log (1 + Real.exp t) := rfl

/-- Pointwise evaluation of `softplus`. -/
@[simp, grind =] theorem softplus_apply (t : ℝ) : softplus t = Real.log (1 + Real.exp t) := rfl

/-- Scalar logistic sigmoid function `t ↦ (1 + Real.exp (-t))⁻¹`. -/
def sigmoid (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

/-- Definitional formula for `sigmoid`. -/
theorem sigmoid_def : sigmoid = fun t ↦ (1 + Real.exp (-t))⁻¹ := rfl

/-- Pointwise evaluation of `sigmoid`. -/
@[simp, grind =] theorem sigmoid_apply (t : ℝ) : sigmoid t = (1 + Real.exp (-t))⁻¹ := rfl

/-- The derivative of `softplus` at every `t : ℝ` is `sigmoid t`. -/
theorem hasDerivAt_softplus (t : ℝ) : HasDerivAt softplus (sigmoid t) t := by
  have hden : 1 + Real.exp t ≠ 0 := by positivity
  refine (((Real.hasDerivAt_exp t).const_add 1).log hden).congr_deriv ?_
  rw [sigmoid_apply, Real.exp_neg]; field_simp [Real.exp_ne_zero t]; ring

/-- The logistic sigmoid satisfies `0 < sigmoid t < 1` for all `t : ℝ`. -/
theorem sigmoid_mem_Ioo (t : ℝ) : sigmoid t ∈ Set.Ioo 0 1 := by
  rw [sigmoid_apply, Set.mem_Ioo]; have hexp : 0 < Real.exp (-t) := Real.exp_pos (-t)
  exact ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩

private lemma hasDerivAt_sigmoid (t : ℝ) :
    HasDerivAt sigmoid (Real.exp (-t) / (1 + Real.exp (-t)) ^ 2) t := by
  have hden : 1 + Real.exp (-t) ≠ 0 := by positivity
  have hexp : HasDerivAt (fun x ↦ 1 + Real.exp (-x)) (-Real.exp (-t)) t := by
    simpa using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).const_add 1
  exact (hexp.inv hden).congr_deriv (by ring)

/-- The derivative of `sigmoid` is strictly positive and bounded above by `1 / 4`. -/
theorem lipschitzWith_sigmoid : LipschitzWith (1 / 4 : ℝ≥0) sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hasDerivAt_sigmoid t).differentiableAt)
    fun t ↦ ?_
  rw [(hasDerivAt_sigmoid t).deriv]
  have hu : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hden : 0 < (1 + Real.exp (-t)) ^ 2 := by positivity
  have hle : Real.exp (-t) / (1 + Real.exp (-t)) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]; nlinarith [sq_nonneg (1 - Real.exp (-t))]
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (div_nonneg hu.le hden.le)]
  simpa using hle

/-- `softplus` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_softplus : StrictConvexOn ℝ univ softplus :=
  (strictConvexOn_iff_strictMono_deriv hasDerivAt_softplus).2
    (strictMono_of_deriv_pos fun t ↦ by rw [(hasDerivAt_sigmoid t).deriv]; positivity)

/-- `softplus` is convex on `Set.univ`. -/
theorem convexOn_softplus : ConvexOn ℝ univ softplus := strictConvexOn_softplus.convexOn

private lemma convexOn_softplus_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c₀ : ℝ) (a : E) : ConvexOn ℝ univ (fun z : E ↦ softplus (c₀ + ⟪a, z⟫_ℝ)) := by
  refine ⟨convex_univ, fun x _ y _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩; dsimp only
  have haff : c₀ + ⟪a, t₁ • x + t₂ • y⟫_ℝ = t₁ * (c₀ + ⟪a, x⟫_ℝ) + t₂ * (c₀ + ⟪a, y⟫_ℝ) := by
    calc c₀ + ⟪a, t₁ • x + t₂ • y⟫_ℝ
        = (t₁ + t₂) * c₀ + (t₁ * ⟪a, x⟫_ℝ + t₂ * ⟪a, y⟫_ℝ) := by
          rw [hsum, one_mul, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = t₁ * (c₀ + ⟪a, x⟫_ℝ) + t₂ * (c₀ + ⟪a, y⟫_ℝ) := by ring
  rw [haff]; simpa [smul_eq_mul] using convexOn_softplus.2 (mem_univ _) (mem_univ _) ht₁ ht₂ hsum

private lemma hasFDerivAt_softplus_affine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c₀ : ℝ) (a z : E) :
    HasFDerivAt (fun x : E ↦ softplus (c₀ + ⟪a, x⟫_ℝ))
      (innerSL ℝ (sigmoid (c₀ + ⟪a, z⟫_ℝ) • a)) z := by
  have hlin : HasFDerivAt (fun x : E ↦ c₀ + ⟪a, x⟫_ℝ) (innerSL ℝ a) z := by
    simpa using (innerSL ℝ a).hasFDerivAt.const_add c₀
  refine ((hasDerivAt_softplus (c₀ + ⟪a, z⟫_ℝ)).comp_hasFDerivAt z hlin).congr_fderiv ?_
  ext v; simp [smul_eq_mul]

private lemma norm_sigmoid_affine_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c₀ : ℝ) (a x y : E) :
    ‖sigmoid (c₀ + ⟪a, x⟫_ℝ) • a - sigmoid (c₀ + ⟪a, y⟫_ℝ) • a‖ ≤
      (1 / 4 : ℝ) * ‖a‖ ^ 2 * ‖x - y‖ := by
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  have hlip : |sigmoid (c₀ + ⟪a, x⟫_ℝ) - sigmoid (c₀ + ⟪a, y⟫_ℝ)| ≤
      (1 / 4 : ℝ) * |(c₀ + ⟪a, x⟫_ℝ) - (c₀ + ⟪a, y⟫_ℝ)| := by
    simpa [Real.dist_eq] using lipschitzWith_sigmoid.dist_le_mul (c₀ + ⟪a, x⟫_ℝ) (c₀ + ⟪a, y⟫_ℝ)
  have hdiff : (c₀ + ⟪a, x⟫_ℝ) - (c₀ + ⟪a, y⟫_ℝ) = ⟪a, x - y⟫_ℝ := by rw [inner_sub_right]; ring
  rw [hdiff] at hlip
  have hcs := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm a (x - y))
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  calc |sigmoid (c₀ + ⟪a, x⟫_ℝ) - sigmoid (c₀ + ⟪a, y⟫_ℝ)| * ‖a‖
      ≤ ((1 / 4 : ℝ) * (‖a‖ * ‖x - y‖)) * ‖a‖ := by gcongr; exact hlip.trans hcs
    _ = (1 / 4 : ℝ) * ‖a‖ ^ 2 * ‖x - y‖ := by ring

private def affineSoftplusObj {d m : ℕ} (w₀ : ℝ) (c₀ : Fin m → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin (d + 1))) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  w₀ * (∑ j : Fin m, softplus (c₀ j + ⟪a j, z⟫_ℝ)) + (lam / 2) * ‖weightPart z‖ ^ 2

private def affineSoftplusGrad {d m : ℕ} (w₀ : ℝ) (c₀ : Fin m → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin (d + 1))) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  w₀ • (∑ j : Fin m, sigmoid (c₀ j + ⟪a j, z⟫_ℝ) • a j) + lam • augVec (weightPart z) 0

private lemma convexOn_affineSoftplusObj {d m : ℕ} {w₀ lam : ℝ} (hw₀ : 0 ≤ w₀) (hlam : 0 ≤ lam)
    (c₀ : Fin m → ℝ) (a : Fin m → EuclideanSpace ℝ (Fin (d + 1))) :
    ConvexOn ℝ univ (affineSoftplusObj w₀ c₀ a lam) :=
  ((convexOn_sum_univ Finset.univ fun j _ ↦ convexOn_softplus_affine (c₀ j) (a j)).smul hw₀).add
    ((convexOn_norm_weightPart_sq d).smul (div_nonneg hlam zero_le_two))

private lemma hasFDerivAt_affineSoftplusObj {d m : ℕ} (w₀ : ℝ) (c₀ : Fin m → ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin (d + 1))) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : HasFDerivAt (affineSoftplusObj w₀ c₀ a lam)
      (innerSL ℝ (affineSoftplusGrad w₀ c₀ a lam z)) z := by
  have hsum := (HasFDerivAt.sum (u := (Finset.univ : Finset (Fin m))) fun j _ ↦
    hasFDerivAt_softplus_affine (c₀ j) (a j) z).const_smul w₀
  have hreg : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ (lam / 2) * ‖weightPart x‖ ^ 2)
      (lam • innerSL ℝ (augVec (weightPart z) 0)) z := by
    convert (hasFDerivAt_half_norm_weightPart z).const_smul lam using 1
    ext x; simp [smul_eq_mul]; ring
  convert (hsum.add hreg).congr_fderiv ?_ using 1
  · ext x; simp [affineSoftplusObj, smul_eq_mul]
  · ext v; simp [affineSoftplusGrad]

private lemma hasLipschitzGrad_affineSoftplusObj {d m : ℕ} {w₀ lam : ℝ} (hw₀ : 0 ≤ w₀)
    (hlam : 0 ≤ lam) (c₀ : Fin m → ℝ) (a : Fin m → EuclideanSpace ℝ (Fin (d + 1))) :
    TauCeti.HasLipschitzGrad (w₀ * ((1 / 4 : ℝ) * ∑ j : Fin m, ‖a j‖ ^ 2) + lam)
      (affineSoftplusObj w₀ c₀ a lam) (affineSoftplusGrad w₀ c₀ a lam) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by positivity, fun z ↦ hasFDerivAt_affineSoftplusObj w₀ c₀ a lam z, fun x y ↦ ?_⟩
  have hsum : ‖w₀ • ((∑ j : Fin m, sigmoid (c₀ j + ⟪a j, x⟫_ℝ) • a j) -
        ∑ j : Fin m, sigmoid (c₀ j + ⟪a j, y⟫_ℝ) • a j)‖ ≤
      (w₀ * ((1 / 4 : ℝ) * ∑ j : Fin m, ‖a j‖ ^ 2)) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hw₀, ← Finset.sum_sub_distrib]
    have hs := (norm_sum_le (Finset.univ : Finset (Fin m)) _).trans
      (Finset.sum_le_sum fun j _ ↦ norm_sigmoid_affine_sub_le (c₀ j) (a j) x y)
    have heq : w₀ * ∑ j : Fin m, (1 / 4 : ℝ) * ‖a j‖ ^ 2 * ‖x - y‖ =
        (w₀ * ((1 / 4 : ℝ) * ∑ j : Fin m, ‖a j‖ ^ 2)) * ‖x - y‖ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    exact (mul_le_mul_of_nonneg_left hs hw₀).trans_eq heq
  have hreg := norm_smul_augVec_weightPart_sub_le hlam x y
  have hsplit : affineSoftplusGrad w₀ c₀ a lam x - affineSoftplusGrad w₀ c₀ a lam y =
      w₀ • ((∑ j : Fin m, sigmoid (c₀ j + ⟪a j, x⟫_ℝ) • a j) -
        ∑ j : Fin m, sigmoid (c₀ j + ⟪a j, y⟫_ℝ) • a j) +
      (lam • augVec (weightPart x) 0 - lam • augVec (weightPart y) 0) := by
    simp only [affineSoftplusGrad, smul_sub]; abel
  rw [hsplit]
  calc ‖_ + _‖ ≤ _ := norm_add_le _ _
    _ ≤ (w₀ * ((1 / 4 : ℝ) * ∑ j : Fin m, ‖a j‖ ^ 2)) * ‖x - y‖ + lam * ‖x - y‖ :=
        add_le_add hsum hreg
    _ = (w₀ * ((1 / 4 : ℝ) * ∑ j : Fin m, ‖a j‖ ^ 2) + lam) * ‖x - y‖ := by ring

private lemma strongConvexOn_affineSoftplusObj_weight {d m : ℕ} {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (c₀ : Fin m → ℝ) (a : Fin m → EuclideanSpace ℝ (Fin (d + 1))) (lam b : ℝ) :
    StrongConvexOn univ lam (fun w : EuclideanSpace ℝ (Fin d) ↦
      affineSoftplusObj w₀ c₀ a lam (augVec w b)) := by
  have hloss : ConvexOn ℝ univ (fun w : EuclideanSpace ℝ (Fin d) ↦
      w₀ * ∑ j : Fin m, softplus ((c₀ j + biasPart (a j) * b) + ⟪weightPart (a j), w⟫_ℝ)) := by
    refine (convexOn_sum_univ Finset.univ fun j _ ↦ ?_).smul hw₀
    refine (convexOn_softplus_affine (c₀ j + biasPart (a j) * b) (weightPart (a j))).congr
      fun w _ ↦ rfl
  have hsc := TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin d)) lam
  rw [StrongConvexOn] at hsc ⊢
  convert (strongConvexOn_zero.2 hloss).add hsc using 1
  · ext r; simp
  · ext w; simp only [affineSoftplusObj, weightPart_augVec, Pi.add_apply]; congr 2
    refine Finset.sum_congr rfl fun j _ ↦ congrArg softplus ?_
    rw [← real_inner_comm (a j) (augVec w b), inner_augVec, real_inner_comm w (weightPart (a j))]
    ring

end CoordinatesAndSoftplus

/-! ### 3b. Smooth D-SVM objective -/

section SmoothSvm

/-- Smooth distributed SVM objective on `EuclideanSpace ℝ (Fin (d + 1))`. -/
def smoothSvmObj {d N : ℕ} (C μ : ℝ) (feat : Fin N → EuclideanSpace ℝ (Fin d))
    (lbl : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ‖weightPart z‖ ^ 2 +
    C * ∑ j : Fin N, (1 / μ) *
      Real.log (1 + Real.exp (μ * (1 - lbl j * (⟪weightPart z, feat j⟫_ℝ - biasPart z))))

/-- Definitional formula for `smoothSvmObj`. -/
theorem smoothSvmObj_def {d N : ℕ} (C μ : ℝ) (feat : Fin N → EuclideanSpace ℝ (Fin d))
    (lbl : Fin N → ℝ) : smoothSvmObj C μ feat lbl = fun z ↦
      ‖weightPart z‖ ^ 2 + C * ∑ j : Fin N, (1 / μ) *
        Real.log (1 + Real.exp (μ * (1 - lbl j * (⟪weightPart z, feat j⟫_ℝ - biasPart z)))) := rfl

/-- Pointwise evaluation of `smoothSvmObj`. -/
@[simp, grind =] theorem smoothSvmObj_apply {d N : ℕ} (C μ : ℝ)
    (feat : Fin N → EuclideanSpace ℝ (Fin d)) (lbl : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : smoothSvmObj C μ feat lbl z =
      ‖weightPart z‖ ^ 2 + C * ∑ j : Fin N, μ⁻¹ *
        Real.log (1 + Real.exp (μ * (1 - lbl j * (⟪weightPart z, feat j⟫_ℝ - biasPart z)))) := by
  simp [smoothSvmObj_def]

/-- Gradient field of `smoothSvmObj C μ feat lbl` on `EuclideanSpace ℝ (Fin (d + 1))`. -/
def smoothSvmGrad {d N : ℕ} (C μ : ℝ) (feat : Fin N → EuclideanSpace ℝ (Fin d))
    (lbl : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  (2 : ℝ) • augVec (weightPart z) 0 + C • ∑ j : Fin N,
    (1 + Real.exp (-(μ * (1 - lbl j * (⟪weightPart z, feat j⟫_ℝ - biasPart z)))))⁻¹ •
      augVec ((-lbl j) • feat j) (lbl j)

/-- Definitional formula for `smoothSvmGrad`. -/
theorem smoothSvmGrad_def {d N : ℕ} (C μ : ℝ) (feat : Fin N → EuclideanSpace ℝ (Fin d))
    (lbl : Fin N → ℝ) : smoothSvmGrad C μ feat lbl = fun z ↦
      (2 : ℝ) • augVec (weightPart z) 0 + C • ∑ j : Fin N,
        (1 + Real.exp (-(μ * (1 - lbl j * (⟪weightPart z, feat j⟫_ℝ - biasPart z)))))⁻¹ •
          augVec ((-lbl j) • feat j) (lbl j) := rfl

/-- Pointwise evaluation of `smoothSvmGrad`. -/
@[simp, grind =] theorem smoothSvmGrad_apply {d N : ℕ} (C μ : ℝ)
    (feat : Fin N → EuclideanSpace ℝ (Fin d)) (lbl : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : smoothSvmGrad C μ feat lbl z =
      (2 : ℝ) • augVec (weightPart z) 0 + C • ∑ j : Fin N,
        (1 + Real.exp (-(μ * (1 - lbl j * (⟪weightPart z, feat j⟫_ℝ - biasPart z)))))⁻¹ •
          augVec ((-lbl j) • feat j) (lbl j) := rfl

private lemma svm_affine_eq {d : ℕ} (μ lbl_j : ℝ) (feat_j : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    μ * (1 - lbl_j * (⟪weightPart z, feat_j⟫_ℝ - biasPart z)) =
      μ + ⟪augVec ((-μ * lbl_j) • feat_j) (μ * lbl_j), z⟫_ℝ := by
  rw [inner_augVec, real_inner_smul_left, real_inner_comm feat_j (weightPart z)]; ring

private lemma smoothSvmObj_eq_affine {d N : ℕ} (C μ : ℝ) (feat : Fin N → EuclideanSpace ℝ (Fin d))
    (lbl : Fin N → ℝ) : smoothSvmObj C μ feat lbl = affineSoftplusObj (C / μ) (fun _ ↦ μ)
      (fun j ↦ augVec ((-μ * lbl j) • feat j) (μ * lbl j)) 2 := by
  ext z; simp only [smoothSvmObj_def, affineSoftplusObj, softplus_apply, ← svm_affine_eq,
    ← Finset.mul_sum]; ring

private lemma smoothSvmGrad_eq_affine {d N : ℕ} {C μ : ℝ} (hμ : μ ≠ 0)
    (feat : Fin N → EuclideanSpace ℝ (Fin d)) (lbl : Fin N → ℝ) :
    smoothSvmGrad C μ feat lbl = affineSoftplusGrad (C / μ) (fun _ ↦ μ)
      (fun j ↦ augVec ((-μ * lbl j) • feat j) (μ * lbl j)) 2 := by
  ext z i
  simp only [smoothSvmGrad_def, affineSoftplusGrad, sigmoid_apply, ← svm_affine_eq,
    PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rw [add_comm (2 * (augVec (weightPart z) 0).ofLp i), Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ ?_) rfl
  have hsm : augVec ((-μ * lbl j) • feat j) (μ * lbl j) i =
      μ * augVec ((-lbl j) • feat j) (lbl j) i :=
    Fin.lastCases (by simp) (fun r ↦ by simp; ring) i
  rw [hsm]; field_simp [hμ]

/-- `smoothSvmObj C μ feat lbl` is convex on `Set.univ` for `0 ≤ C` and `0 < μ`. -/
theorem convexOn_smoothSvmObj {d N : ℕ} {C μ : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ)
    (feat : Fin N → EuclideanSpace ℝ (Fin d)) (lbl : Fin N → ℝ) :
    ConvexOn ℝ univ (smoothSvmObj C μ feat lbl) :=
  smoothSvmObj_eq_affine C μ feat lbl ▸
    convexOn_affineSoftplusObj (div_nonneg hC hμ.le) zero_le_two _ _

/-- Explicit Fréchet derivative of `smoothSvmObj` when `μ ≠ 0`. -/
theorem hasFDerivAt_smoothSvmObj {d N : ℕ} {C μ : ℝ} (hμ : μ ≠ 0)
    (feat : Fin N → EuclideanSpace ℝ (Fin d)) (lbl : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    HasFDerivAt (smoothSvmObj C μ feat lbl) (innerSL ℝ (smoothSvmGrad C μ feat lbl z)) z :=
  smoothSvmObj_eq_affine C μ feat lbl ▸ smoothSvmGrad_eq_affine hμ feat lbl ▸
    hasFDerivAt_affineSoftplusObj _ _ _ _ z

/-- Explicit Hilbert-space gradient of `smoothSvmObj` when `μ ≠ 0`. -/
theorem hasGradientAt_smoothSvmObj {d N : ℕ} {C μ : ℝ} (hμ : μ ≠ 0)
    (feat : Fin N → EuclideanSpace ℝ (Fin d)) (lbl : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    HasGradientAt (smoothSvmObj C μ feat lbl) (smoothSvmGrad C μ feat lbl z) z :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 (hasFDerivAt_smoothSvmObj hμ feat lbl z)

/-- Global `L`-smoothness (`HasLipschitzGrad`) of `smoothSvmObj C μ feat lbl` for `0 ≤ C` and
`0 < μ`. -/
theorem hasLipschitzGrad_smoothSvmObj {d N : ℕ} {C μ : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ)
    (feat : Fin N → EuclideanSpace ℝ (Fin d)) (lbl : Fin N → ℝ) :
    TauCeti.HasLipschitzGrad (2 + (C * μ / 4) * ∑ j : Fin N, lbl j ^ 2 * (‖feat j‖ ^ 2 + 1))
      (smoothSvmObj C μ feat lbl) (smoothSvmGrad C μ feat lbl) := by
  rw [smoothSvmObj_eq_affine, smoothSvmGrad_eq_affine hμ.ne']
  have h := hasLipschitzGrad_affineSoftplusObj (div_nonneg hC hμ.le) zero_le_two
    (fun _ : Fin N ↦ μ) (fun j ↦ augVec ((-μ * lbl j) • feat j) (μ * lbl j))
  have hnorm : ∀ j : Fin N, ‖augVec ((-μ * lbl j) • feat j) (μ * lbl j)‖ ^ 2 =
      μ ^ 2 * (lbl j ^ 2 * (‖feat j‖ ^ 2 + 1)) := fun j ↦ by
    rw [norm_augVec_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hconst : (C / μ) * ((1 / 4 : ℝ) * ∑ j : Fin N,
      ‖augVec ((-μ * lbl j) • feat j) (μ * lbl j)‖ ^ 2) + 2 =
      2 + (C * μ / 4) * ∑ j : Fin N, lbl j ^ 2 * (‖feat j‖ ^ 2 + 1) := by
    simp only [hnorm, ← Finset.mul_sum]; field_simp [hμ.ne']; ring
  rwa [hconst] at h

/-- For any fixed bias `ν : ℝ`, `ω ↦ smoothSvmObj C μ feat lbl (augVec ω ν)` is `2`-strongly
convex on `Set.univ` whenever `0 ≤ C` and `0 < μ`. -/
theorem strongConvexOn_smoothSvmObj_weight {d N : ℕ} {C μ : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ)
    (feat : Fin N → EuclideanSpace ℝ (Fin d)) (lbl : Fin N → ℝ) (ν : ℝ) :
    StrongConvexOn univ 2 (fun ω : EuclideanSpace ℝ (Fin d) ↦
      smoothSvmObj C μ feat lbl (augVec ω ν)) :=
  smoothSvmObj_eq_affine C μ feat lbl ▸
    strongConvexOn_affineSoftplusObj_weight (div_nonneg hC hμ.le) _ _ 2 ν

/-- Hinge-loss distributed SVM objective `\eqref{eq_svm_cent}` with smoothness exponent `p : ℕ`:
`f_i(ω, ν) = ‖ω‖² + C * ∑ j, max (1 - l_j * (⟪ω, feat j⟫ - ν)) 0 ^ p`. -/
def hingeSvmObj {d N : ℕ} (C : ℝ) (p : ℕ) (feat : Fin N → EuclideanSpace ℝ (Fin d))
    (lbl : Fin N → ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ‖weightPart z‖ ^ 2 +
    C * ∑ j : Fin N, max (1 - lbl j * (⟪weightPart z, feat j⟫_ℝ - biasPart z)) 0 ^ p

/-- Definitional formula for `hingeSvmObj`. -/
theorem hingeSvmObj_def {d N : ℕ} (C : ℝ) (p : ℕ) (feat : Fin N → EuclideanSpace ℝ (Fin d))
    (lbl : Fin N → ℝ) :
    hingeSvmObj C p feat lbl = fun z ↦
      ‖weightPart z‖ ^ 2 +
        C * ∑ j : Fin N, max (1 - lbl j * (⟪weightPart z, feat j⟫_ℝ - biasPart z)) 0 ^ p := rfl

/-- Pointwise evaluation of `hingeSvmObj`. -/
@[simp, grind =] theorem hingeSvmObj_apply {d N : ℕ} (C : ℝ) (p : ℕ)
    (feat : Fin N → EuclideanSpace ℝ (Fin d)) (lbl : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    hingeSvmObj C p feat lbl z =
      ‖weightPart z‖ ^ 2 +
        C * ∑ j : Fin N, max (1 - lbl j * (⟪weightPart z, feat j⟫_ℝ - biasPart z)) 0 ^ p := rfl

private lemma convexOn_max_zero_pow (p : ℕ) :
    ConvexOn ℝ univ (fun t : ℝ ↦ max t 0 ^ p) := by
  have hpow_conv : ∀ (k : ℕ) {u v a b : ℝ}, 0 ≤ u → 0 ≤ v → 0 ≤ a → 0 ≤ b → a + b = 1 →
      (a * u + b * v) ^ k ≤ a * u ^ k + b * v ^ k := by
    intro k
    induction k with
    | zero => intro u v a b _ _ _ _ hab; simp [hab]
    | succ k ih =>
      intro u v a b hu hv ha hb hab
      have h1 : (a * u + b * v) ^ (k + 1) ≤ (a * u + b * v) * (a * u ^ k + b * v ^ k) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (ih hu hv ha hb hab) (by positivity)
      have hmono : 0 ≤ (u - v) * (u ^ k - v ^ k) := by
        rcases le_total u v with huv | hvu
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr huv)
            (sub_nonpos.mpr (pow_le_pow_left₀ hu huv k))
        · exact mul_nonneg (sub_nonneg.mpr hvu) (sub_nonneg.mpr (pow_le_pow_left₀ hv hvu k))
      have hid : a * u ^ (k + 1) + b * v ^ (k + 1) -
          (a * u + b * v) * (a * u ^ k + b * v ^ k) =
          a * b * ((u - v) * (u ^ k - v ^ k)) := by
        have ha' : a = 1 - b := by linarith
        rw [ha', pow_succ', pow_succ']; ring
      have h2 : 0 ≤ a * b * ((u - v) * (u ^ k - v ^ k)) := mul_nonneg (mul_nonneg ha hb) hmono
      linarith
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hmax : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) ha)
      (mul_le_mul_of_nonneg_left (le_max_left y 0) hb))
      (add_nonneg (mul_nonneg ha (le_max_right x 0)) (mul_nonneg hb (le_max_right y 0)))
  have hpow : max (a * x + b * y) 0 ^ p ≤ (a * max x 0 + b * max y 0) ^ p :=
    pow_le_pow_left₀ (le_max_right _ _) hmax p
  simpa [smul_eq_mul] using
    hpow.trans (hpow_conv p (le_max_right x 0) (le_max_right y 0) ha hb hab)

/-- `hingeSvmObj C p feat lbl` (`\eqref{eq_svm_cent}`) is convex on `Set.univ` whenever `0 ≤ C`. -/
theorem convexOn_hingeSvmObj {d N : ℕ} {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    (feat : Fin N → EuclideanSpace ℝ (Fin d)) (lbl : Fin N → ℝ) :
    ConvexOn ℝ univ (hingeSvmObj C p feat lbl) := by
  have hterm : ∀ j : Fin N, ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦
      max (1 - lbl j * (⟪weightPart z, feat j⟫_ℝ - biasPart z)) 0 ^ p) := fun j ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have haff : 1 - lbl j * (⟪weightPart (a • x + b • y), feat j⟫_ℝ - biasPart (a • x + b • y)) =
        a * (1 - lbl j * (⟪weightPart x, feat j⟫_ℝ - biasPart x)) +
        b * (1 - lbl j * (⟪weightPart y, feat j⟫_ℝ - biasPart y)) := by
      have hw : weightPart (a • x + b • y) = a • weightPart x + b • weightPart y := by
        ext k; simp
      have hb' : biasPart (a • x + b • y) = a * biasPart x + b * biasPart y := by
        simp [biasPart_def]
      rw [hw, hb', inner_add_left, real_inner_smul_left, real_inner_smul_left]
      linear_combination -hab
    dsimp only
    rw [haff]
    simpa [smul_eq_mul] using (convexOn_max_zero_pow p).2 (mem_univ _) (mem_univ _) ha hb hab
  exact (convexOn_norm_weightPart_sq d).add
    ((convexOn_sum_univ Finset.univ fun j _ ↦ hterm j).smul hC)

/-- Uniform approximation bound between the smooth D-SVM loss `smoothSvmObj`
(`\eqref{eq_svm_smooth}`) and the `p = 1` hinge D-SVM loss `hingeSvmObj` (`\eqref{eq_svm_cent}`):
for `0 ≤ C` and `0 < μ`, `0 ≤ smoothSvmObj - hingeSvmObj ≤ C * N * (Real.log 2 / μ)`. -/
theorem smoothSvmObj_sub_hingeSvmObj_bounds {d N : ℕ} {C μ : ℝ} (hC : 0 ≤ C) (hμ : 0 < μ)
    (feat : Fin N → EuclideanSpace ℝ (Fin d)) (lbl : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) :
    0 ≤ smoothSvmObj C μ feat lbl z - hingeSvmObj C 1 feat lbl z ∧
      smoothSvmObj C μ feat lbl z - hingeSvmObj C 1 feat lbl z ≤
        C * (N : ℝ) * (Real.log 2 / μ) := by
  have h1d : ∀ t : ℝ, 0 ≤ μ⁻¹ * Real.log (1 + Real.exp (μ * t)) - max t 0 ∧
      μ⁻¹ * Real.log (1 + Real.exp (μ * t)) - max t 0 ≤ Real.log 2 / μ := fun t ↦ by
    have hlow : μ * max t 0 ≤ Real.log (1 + Real.exp (μ * t)) := by
      rcases le_total t 0 with ht | ht
      · rw [max_eq_right ht, mul_zero]
        exact Real.log_nonneg (by linarith [Real.exp_pos (μ * t)])
      · rw [max_eq_left ht]
        conv_lhs => rw [← Real.log_exp (μ * t)]
        exact Real.log_le_log (Real.exp_pos _) (by linarith)
    have hup : Real.log (1 + Real.exp (μ * t)) ≤ μ * max t 0 + Real.log 2 := by
      have hle : 1 + Real.exp (μ * t) ≤ 2 * Real.exp (μ * max t 0) := by
        rcases le_total t 0 with ht | ht
        · rw [max_eq_right ht, mul_zero, Real.exp_zero, mul_one]
          have h1 : Real.exp (μ * t) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hμ.le ht)
          linarith
        · rw [max_eq_left ht]
          have h1 : 1 ≤ Real.exp (μ * t) := Real.one_le_exp (mul_nonneg hμ.le ht)
          linarith
      calc Real.log (1 + Real.exp (μ * t))
          ≤ Real.log (2 * Real.exp (μ * max t 0)) := Real.log_le_log (by positivity) hle
        _ = Real.log 2 + Real.log (Real.exp (μ * max t 0)) :=
            Real.log_mul (by norm_num) (Real.exp_ne_zero _)
        _ = μ * max t 0 + Real.log 2 := by rw [Real.log_exp]; ring
    constructor
    · have hmul := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr hμ.le)
      rw [← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul] at hmul
      linarith
    · have hmul := mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hμ.le)
      rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hμ.ne', one_mul] at hmul
      rw [div_eq_inv_mul]
      linarith
  let margin : Fin N → ℝ := fun j ↦ 1 - lbl j * (⟪weightPart z, feat j⟫_ℝ - biasPart z)
  have hdiff : smoothSvmObj C μ feat lbl z - hingeSvmObj C 1 feat lbl z =
      C * ∑ j : Fin N,
        (μ⁻¹ * Real.log (1 + Real.exp (μ * margin j)) - max (margin j) 0) := by
    simp only [smoothSvmObj_apply, hingeSvmObj_apply, margin, pow_one, Finset.sum_sub_distrib]; ring
  rw [hdiff]
  constructor
  · exact mul_nonneg hC (Finset.sum_nonneg fun j _ ↦ (h1d _).1)
  · calc C * ∑ j : Fin N, _
        ≤ C * ∑ _j : Fin N, (Real.log 2 / μ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (h1d _).2) hC
      _ = C * (N : ℝ) * (Real.log 2 / μ) := by simp [nsmul_eq_mul]; ring

end SmoothSvm

/-! ### 3c. Distributed least-squares objective -/

section LeastSquares

/-- Least-squares objective `(1 / 2) * ‖WithLp.toLp 2 (H *ᵥ z.ofLp) - b‖ ^ 2`. -/
def leastSquaresObj {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ := (1 / 2 : ℝ) * ‖WithLp.toLp 2 (H *ᵥ z.ofLp) - b‖ ^ 2

/-- Definitional formula for `leastSquaresObj`. -/
theorem leastSquaresObj_def {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) :
    leastSquaresObj H b = fun z ↦ (1 / 2 : ℝ) * ‖WithLp.toLp 2 (H *ᵥ z.ofLp) - b‖ ^ 2 := rfl

/-- Pointwise evaluation of `leastSquaresObj`. -/
@[simp, grind =] theorem leastSquaresObj_apply {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin d)) :
    leastSquaresObj H b z = (2 : ℝ)⁻¹ * ‖WithLp.toLp 2 (H *ᵥ z.ofLp) - b‖ ^ 2 := by
  simp [leastSquaresObj_def]

/-- Gradient field `WithLp.toLp 2 (Hᵀ *ᵥ (WithLp.toLp 2 (H *ᵥ z.ofLp) - b).ofLp)`. -/
def leastSquaresGrad {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Hᵀ *ᵥ (WithLp.toLp 2 (H *ᵥ z.ofLp) - b).ofLp)

/-- Definitional formula for `leastSquaresGrad`. -/
theorem leastSquaresGrad_def {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) : leastSquaresGrad H b = fun z ↦
      WithLp.toLp 2 (Hᵀ *ᵥ (WithLp.toLp 2 (H *ᵥ z.ofLp) - b).ofLp) := rfl

/-- Coordinate evaluation of `leastSquaresGrad`. -/
@[simp, grind =] theorem leastSquaresGrad_apply {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    leastSquaresGrad H b z j = (Hᵀ *ᵥ (H *ᵥ z.ofLp - b.ofLp)) j := rfl

private lemma norm_toLp_mulVec_sq_le {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (H *ᵥ v.ofLp)‖ ^ 2 ≤ (∑ i : Fin p, ∑ j : Fin d, H i j ^ 2) * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [mulVec, dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (H i) v.ofLp

private lemma norm_toLp_transpose_mulVec_sq_le {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) :
    ‖WithLp.toLp 2 (Hᵀ *ᵥ u.ofLp)‖ ^ 2 ≤ (∑ i : Fin p, ∑ j : Fin d, H i j ^ 2) * ‖u‖ ^ 2 := by
  have h := norm_toLp_mulVec_sq_le Hᵀ u
  have hsum : (∑ j : Fin d, ∑ i : Fin p, Hᵀ j i ^ 2) = ∑ i : Fin p, ∑ j : Fin d, H i j ^ 2 := by
    rw [Finset.sum_comm]; simp [Matrix.transpose_apply]
  rwa [hsum] at h

private def matrixCLM {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 (H *ᵥ z.ofLp)
      map_add' := fun x y ↦ by
        ext i; change (H *ᵥ (x.ofLp + y.ofLp)) i = (H *ᵥ x.ofLp) i + (H *ᵥ y.ofLp) i
        rw [mulVec_add, Pi.add_apply]
      map_smul' := fun c x ↦ by
        ext i; change (H *ᵥ (c • x.ofLp)) i = c * (H *ᵥ x.ofLp) i
        rw [mulVec_smul, Pi.smul_apply, smul_eq_mul] }
    (Real.sqrt (∑ i : Fin p, ∑ j : Fin d, H i j ^ 2))
    (fun z ↦ by
      dsimp; have hnn : 0 ≤ ∑ i : Fin p, ∑ j : Fin d, H i j ^ 2 := by positivity
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 ?_
      rw [mul_pow, Real.sq_sqrt hnn]; exact norm_toLp_mulVec_sq_le H z)

/-- Explicit Fréchet derivative of `leastSquaresObj H b`. -/
theorem hasFDerivAt_leastSquaresObj {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (leastSquaresObj H b) (innerSL ℝ (leastSquaresGrad H b x)) x := by
  let T := matrixCLM H
  have hq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin p) ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
      (innerSL ℝ (T x - b)) (T x - b) :=
    (((hasStrictFDerivAt_norm_sq (T x - b)).hasFDerivAt).const_smul (1 / 2 : ℝ)).congr_fderiv
      (by ext v; simp [nsmul_eq_mul, smul_eq_mul])
  have hcomp := hq.comp x (T.hasFDerivAt.sub_const b)
  change HasFDerivAt (leastSquaresObj H b) ((innerSL ℝ (T x - b)).comp T) x at hcomp
  refine hcomp.congr_fderiv ?_; ext v
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, T, matrixCLM,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, leastSquaresGrad_def, WithLp.ofLp_sub,
    WithLp.ofLp_toLp]
  simp_rw [mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Explicit Hilbert-space gradient of `leastSquaresObj H b`. -/
theorem hasGradientAt_leastSquaresObj {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (leastSquaresObj H b) (leastSquaresGrad H b z) z :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 (hasFDerivAt_leastSquaresObj H b z)

private lemma leastSquares_aff_eq {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) {x y : EuclideanSpace ℝ (Fin d)} {a₁ a₂ : ℝ}
    (hsum : a₁ + a₂ = 1) : WithLp.toLp 2 (H *ᵥ (a₁ • x + a₂ • y).ofLp) - b =
      a₁ • (WithLp.toLp 2 (H *ᵥ x.ofLp) - b) + a₂ • (WithLp.toLp 2 (H *ᵥ y.ofLp) - b) := by
  ext i; change (H *ᵥ (a₁ • x.ofLp + a₂ • y.ofLp)) i - b i =
    a₁ * ((H *ᵥ x.ofLp) i - b i) + a₂ * ((H *ᵥ y.ofLp) i - b i)
  rw [mulVec_add, mulVec_smul, mulVec_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]; linear_combination (b i) * hsum

/-- `leastSquaresObj H b` is convex on `Set.univ`. -/
theorem convexOn_leastSquaresObj {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) : ConvexOn ℝ univ (leastSquaresObj H b) := by
  refine ⟨convex_univ, fun x _ y _ a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  have hq := (TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin p)) 1).convexOn
    (fun _ ↦ by positivity)
  have hle := hq.2 (mem_univ (WithLp.toLp 2 (H *ᵥ x.ofLp) - b))
    (mem_univ (WithLp.toLp 2 (H *ᵥ y.ofLp) - b)) ha₁ ha₂ hsum
  simp only [leastSquaresObj_def, smul_eq_mul, leastSquares_aff_eq H b hsum]
  simpa [one_div] using hle

/-- Global `L`-smoothness (`HasLipschitzGrad`) of `leastSquaresObj H b` with Frobenius-square
Lipschitz constant `∑ i, ∑ j, H i j ^ 2`. -/
theorem hasLipschitzGrad_leastSquaresObj {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) :
    TauCeti.HasLipschitzGrad (∑ i : Fin p, ∑ j : Fin d, H i j ^ 2)
      (leastSquaresObj H b) (leastSquaresGrad H b) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  set Fsq := ∑ i : Fin p, ∑ j : Fin d, H i j ^ 2
  have hFsq : 0 ≤ Fsq := by positivity
  refine ⟨hFsq, fun z ↦ hasFDerivAt_leastSquaresObj H b z, fun x y ↦ ?_⟩
  have hdiff : leastSquaresGrad H b x - leastSquaresGrad H b y =
      WithLp.toLp 2 (Hᵀ *ᵥ (WithLp.toLp 2 (H *ᵥ (x - y).ofLp)).ofLp) := by
    ext j; change (Hᵀ *ᵥ (H *ᵥ x.ofLp - b.ofLp)) j - (Hᵀ *ᵥ (H *ᵥ y.ofLp - b.ofLp)) j =
      (Hᵀ *ᵥ (H *ᵥ (x.ofLp - y.ofLp))) j
    rw [← Pi.sub_apply, ← Matrix.mulVec_sub, sub_sub_sub_cancel_right, ← Matrix.mulVec_sub]
  rw [hdiff]; refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hFsq (norm_nonneg _))).1 ?_
  have h1 := norm_toLp_transpose_mulVec_sq_le H (WithLp.toLp 2 (H *ᵥ (x - y).ofLp))
  have h2 := norm_toLp_mulVec_sq_le H (x - y)
  rw [mul_pow]; exact h1.trans ((mul_le_mul_of_nonneg_left h2 hFsq).trans_eq (by ring))

/-- If `∀ v, μ * ‖v‖ ^ 2 ≤ ‖WithLp.toLp 2 (H *ᵥ v.ofLp)‖ ^ 2`, then `leastSquaresObj H b` is
`μ`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_leastSquaresObj_of_lowerBound {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) {μ : ℝ}
    (hμ : ∀ v : EuclideanSpace ℝ (Fin d), μ * ‖v‖ ^ 2 ≤ ‖WithLp.toLp 2 (H *ᵥ v.ofLp)‖ ^ 2) :
    StrongConvexOn univ μ (leastSquaresObj H b) := by
  refine ⟨convex_univ, fun x _ y _ a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩
  have hsc := (TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin p)) 1).2
    (mem_univ (WithLp.toLp 2 (H *ᵥ x.ofLp) - b))
    (mem_univ (WithLp.toLp 2 (H *ᵥ y.ofLp) - b)) ha₁ ha₂ hsum
  have hdiff : (WithLp.toLp 2 (H *ᵥ x.ofLp) - b) - (WithLp.toLp 2 (H *ᵥ y.ofLp) - b) =
      WithLp.toLp 2 (H *ᵥ (x - y).ofLp) := by
    ext i; change (H *ᵥ x.ofLp) i - b i - ((H *ᵥ y.ofLp) i - b i) = (H *ᵥ (x - y).ofLp) i
    rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]; ring
  rw [← leastSquares_aff_eq H b hsum, hdiff] at hsc
  have hlb := mul_le_mul_of_nonneg_left (hμ (x - y)) (by positivity : 0 ≤ a₁ * a₂ * (1 / 2 : ℝ))
  simp only [leastSquaresObj_def, smul_eq_mul] at hsc ⊢; linarith

/-- If `Hᵀ * H` is positive definite, then there exists `μ > 0` such that `leastSquaresObj H b` is
`μ`-strongly convex on `Set.univ`. -/
theorem strongConvexOn_leastSquaresObj_of_posDef {p d : ℕ} (H : Matrix (Fin p) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (hpos : (Hᵀ * H).PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ StrongConvexOn univ μ (leastSquaresObj H b) := by
  by_cases hd : d = 0
  · subst hd; refine ⟨1, zero_lt_one, strongConvexOn_leastSquaresObj_of_lowerBound H b fun v ↦ ?_⟩
    have hv : v = 0 := by ext i; exact Fin.elim0 i
    simp [hv]
  · have : NeZero d := ⟨hd⟩
    let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ ‖WithLp.toLp 2 (H *ᵥ v.ofLp)‖ ^ 2
    have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
      refine ⟨WithLp.toLp 2 (Pi.single 0 1), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by simp)
    obtain ⟨u₀, hu₀, hu₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMinOn
      hS_ne ((continuous_norm.comp (matrixCLM H).continuous).pow 2).continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h0 ↦ by
      have hz : u₀ = 0 := WithLp.ofLp_injective 2 h0; simp [hz] at hu₀_norm
    have hφ_eq : ∀ v : EuclideanSpace ℝ (Fin d), φ v = v.ofLp ⬝ᵥ ((Hᵀ * H) *ᵥ v.ofLp) := fun v ↦
      calc ‖WithLp.toLp 2 (H *ᵥ v.ofLp)‖ ^ 2
          = ∑ i, (H *ᵥ v.ofLp) i ^ 2 := EuclideanSpace.real_norm_sq_eq _
        _ = (H *ᵥ v.ofLp) ⬝ᵥ (H *ᵥ v.ofLp) := by simp [dotProduct, sq]
        _ = (v.ofLp ᵥ* Hᵀ) ⬝ᵥ (H *ᵥ v.ofLp) := by rw [Matrix.vecMul_transpose]
        _ = v.ofLp ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ v.ofLp)) :=
            (Matrix.dotProduct_mulVec v.ofLp Hᵀ (H *ᵥ v.ofLp)).symm
        _ = v.ofLp ⬝ᵥ ((Hᵀ * H) *ᵥ v.ofLp) := by rw [Matrix.mulVec_mulVec]
    refine ⟨φ u₀, hφ_eq u₀ ▸ hpos.dotProduct_mulVec_pos hu₀_ne,
      strongConvexOn_leastSquaresObj_of_lowerBound H b fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hmin : φ u₀ ≤ φ (‖v‖⁻¹ • v) := hu₀_min (by simp [norm_smul, inv_mul_cancel₀ hvn.ne'])
      have hhom : φ (‖v‖⁻¹ • v) = (‖v‖⁻¹) ^ 2 * φ v := by
        have hu_mul : WithLp.toLp 2 (H *ᵥ (‖v‖⁻¹ • v).ofLp) =
            ‖v‖⁻¹ • WithLp.toLp 2 (H *ᵥ v.ofLp) := by ext i; simp [mulVec_smul]
        dsimp only [φ]; rw [hu_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), mul_pow]
      rw [hhom] at hmin; have hmul := mul_le_mul_of_nonneg_left hmin (sq_nonneg ‖v‖)
      have hcancel : ‖v‖ ^ 2 * ((‖v‖⁻¹) ^ 2 * φ v) = φ v := by field_simp [hvn.ne']
      rw [hcancel, mul_comm] at hmul; exact hmul

end LeastSquares

/-! ### 3d. Weighted and standard regularized logistic regression objectives -/

section LogisticRegression

/-- Sample-weighted regularized logistic regression objective on
`EuclideanSpace ℝ (Fin (d + 1))`. -/
def weightedLogRegObj {d m : ℕ} (w₀ : ℝ) (feat : Fin m → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m → ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  w₀ * (∑ j : Fin m, Real.log (1 + Real.exp (-(⟪weightPart z, feat j⟫_ℝ + biasPart z) * lbl j))) +
    (lam / 2) * ‖weightPart z‖ ^ 2

/-- Gradient field of `weightedLogRegObj w₀ feat lbl lam` on `EuclideanSpace ℝ (Fin (d + 1))`. -/
def weightedLogRegGrad {d m : ℕ} (w₀ : ℝ) (feat : Fin m → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m → ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  w₀ • (∑ j : Fin m, (1 + Real.exp ((⟪weightPart z, feat j⟫_ℝ + biasPart z) * lbl j))⁻¹ •
    augVec ((-lbl j) • feat j) (-lbl j)) + lam • augVec (weightPart z) 0

private lemma lr_affine_eq {d : ℕ} (lbl_j : ℝ) (feat_j : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin (d + 1))) : -(⟪weightPart z, feat_j⟫_ℝ + biasPart z) * lbl_j =
      0 + ⟪augVec ((-lbl_j) • feat_j) (-lbl_j), z⟫_ℝ := by
  rw [inner_augVec, real_inner_smul_left, real_inner_comm feat_j (weightPart z)]; ring

private lemma weightedLogRegObj_eq_affine {d m : ℕ} (w₀ : ℝ)
    (feat : Fin m → EuclideanSpace ℝ (Fin d)) (lbl : Fin m → ℝ) (lam : ℝ) :
    weightedLogRegObj w₀ feat lbl lam =
      affineSoftplusObj w₀ (fun _ ↦ 0) (fun j ↦ augVec ((-lbl j) • feat j) (-lbl j)) lam := by
  ext z; simp only [weightedLogRegObj, affineSoftplusObj, softplus_apply, ← lr_affine_eq]

private lemma weightedLogRegGrad_eq_affine {d m : ℕ} (w₀ : ℝ)
    (feat : Fin m → EuclideanSpace ℝ (Fin d)) (lbl : Fin m → ℝ) (lam : ℝ) :
    weightedLogRegGrad w₀ feat lbl lam =
      affineSoftplusGrad w₀ (fun _ ↦ 0) (fun j ↦ augVec ((-lbl j) • feat j) (-lbl j)) lam := by
  ext z; simp only [weightedLogRegGrad, affineSoftplusGrad, sigmoid_apply, ← lr_affine_eq,
    neg_mul, neg_neg]

/-- `weightedLogRegObj w₀ feat lbl lam` is convex on `Set.univ` whenever `0 ≤ w₀` and `0 ≤ lam`. -/
theorem convexOn_weightedLogRegObj {d m : ℕ} {w₀ lam : ℝ} (hw₀ : 0 ≤ w₀) (hlam : 0 ≤ lam)
    (feat : Fin m → EuclideanSpace ℝ (Fin d)) (lbl : Fin m → ℝ) :
    ConvexOn ℝ univ (weightedLogRegObj w₀ feat lbl lam) := by
  rw [weightedLogRegObj_eq_affine]; exact convexOn_affineSoftplusObj hw₀ hlam _ _

/-- Explicit Fréchet derivative of `weightedLogRegObj w₀ feat lbl lam`. -/
theorem hasFDerivAt_weightedLogRegObj {d m : ℕ} (w₀ : ℝ)
    (feat : Fin m → EuclideanSpace ℝ (Fin d)) (lbl : Fin m → ℝ) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : HasFDerivAt (weightedLogRegObj w₀ feat lbl lam)
      (innerSL ℝ (weightedLogRegGrad w₀ feat lbl lam z)) z := by
  rw [weightedLogRegObj_eq_affine, weightedLogRegGrad_eq_affine]
  exact hasFDerivAt_affineSoftplusObj w₀ _ _ lam z

/-- Global `L`-smoothness (`HasLipschitzGrad`) of `weightedLogRegObj w₀ feat lbl lam` for `0 ≤ w₀`
and `0 ≤ lam`. -/
theorem hasLipschitzGrad_weightedLogRegObj {d m : ℕ} {w₀ lam : ℝ} (hw₀ : 0 ≤ w₀)
    (hlam : 0 ≤ lam) (feat : Fin m → EuclideanSpace ℝ (Fin d)) (lbl : Fin m → ℝ) :
    TauCeti.HasLipschitzGrad
      (w₀ * ((1 / 4 : ℝ) * ∑ j : Fin m, lbl j ^ 2 * (‖feat j‖ ^ 2 + 1)) + lam)
      (weightedLogRegObj w₀ feat lbl lam) (weightedLogRegGrad w₀ feat lbl lam) := by
  rw [weightedLogRegObj_eq_affine, weightedLogRegGrad_eq_affine]
  have h := hasLipschitzGrad_affineSoftplusObj hw₀ hlam (fun _ : Fin m ↦ 0)
    (fun j ↦ augVec ((-lbl j) • feat j) (-lbl j))
  have hnorm : ∀ j : Fin m, ‖augVec ((-lbl j) • feat j) (-lbl j)‖ ^ 2 =
      lbl j ^ 2 * (‖feat j‖ ^ 2 + 1) := fun j ↦ by
    rw [norm_augVec_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  simpa only [hnorm] using h

/-- For any fixed bias `b : ℝ`, `w ↦ weightedLogRegObj w₀ feat lbl lam (augVec w b)` is
`lam`-strongly convex on `Set.univ` whenever `0 ≤ w₀`. -/
theorem strongConvexOn_weightedLogRegObj_weight {d m : ℕ} {w₀ : ℝ} (hw₀ : 0 ≤ w₀)
    (feat : Fin m → EuclideanSpace ℝ (Fin d)) (lbl : Fin m → ℝ) (lam b : ℝ) :
    StrongConvexOn univ lam (fun w : EuclideanSpace ℝ (Fin d) ↦
      weightedLogRegObj w₀ feat lbl lam (augVec w b)) := by
  rw [weightedLogRegObj_eq_affine]; exact strongConvexOn_affineSoftplusObj_weight hw₀ _ _ lam b

/-- Regularized logistic regression objective on `EuclideanSpace ℝ (Fin (d + 1))`. -/
def logisticRegObj {d m : ℕ} (feat : Fin m → EuclideanSpace ℝ (Fin d)) (lbl : Fin m → ℝ)
    (lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ∑ j : Fin m, Real.log (1 + Real.exp (-(⟪weightPart z, feat j⟫_ℝ + biasPart z) * lbl j)) +
    (lam / 2) * ‖weightPart z‖ ^ 2

/-- Definitional formula for `logisticRegObj`. -/
theorem logisticRegObj_def {d m : ℕ} (feat : Fin m → EuclideanSpace ℝ (Fin d)) (lbl : Fin m → ℝ)
    (lam : ℝ) : logisticRegObj feat lbl lam = fun z ↦
      ∑ j : Fin m, Real.log (1 + Real.exp (-(⟪weightPart z, feat j⟫_ℝ + biasPart z) * lbl j)) +
        (lam / 2) * ‖weightPart z‖ ^ 2 := rfl

/-- Pointwise evaluation of `logisticRegObj`. -/
@[simp, grind =] theorem logisticRegObj_apply {d m : ℕ}
    (feat : Fin m → EuclideanSpace ℝ (Fin d)) (lbl : Fin m → ℝ) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : logisticRegObj feat lbl lam z =
      ∑ j : Fin m, Real.log (1 + Real.exp (-(⟪weightPart z, feat j⟫_ℝ + biasPart z) * lbl j)) +
        (lam / 2) * ‖weightPart z‖ ^ 2 := rfl

/-- Gradient field of `logisticRegObj feat lbl lam` on `EuclideanSpace ℝ (Fin (d + 1))`. -/
def logisticRegGrad {d m : ℕ} (feat : Fin m → EuclideanSpace ℝ (Fin d)) (lbl : Fin m → ℝ)
    (lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  (∑ j : Fin m, (1 + Real.exp ((⟪weightPart z, feat j⟫_ℝ + biasPart z) * lbl j))⁻¹ •
    augVec ((-lbl j) • feat j) (-lbl j)) + lam • augVec (weightPart z) 0

/-- Definitional formula for `logisticRegGrad`. -/
theorem logisticRegGrad_def {d m : ℕ} (feat : Fin m → EuclideanSpace ℝ (Fin d)) (lbl : Fin m → ℝ)
    (lam : ℝ) : logisticRegGrad feat lbl lam = fun z ↦
      (∑ j : Fin m, (1 + Real.exp ((⟪weightPart z, feat j⟫_ℝ + biasPart z) * lbl j))⁻¹ •
        augVec ((-lbl j) • feat j) (-lbl j)) + lam • augVec (weightPart z) 0 := rfl

/-- Pointwise evaluation of `logisticRegGrad`. -/
@[simp, grind =] theorem logisticRegGrad_apply {d m : ℕ}
    (feat : Fin m → EuclideanSpace ℝ (Fin d)) (lbl : Fin m → ℝ) (lam : ℝ)
    (z : EuclideanSpace ℝ (Fin (d + 1))) : logisticRegGrad feat lbl lam z =
      (∑ j : Fin m, (1 + Real.exp ((⟪weightPart z, feat j⟫_ℝ + biasPart z) * lbl j))⁻¹ •
        augVec ((-lbl j) • feat j) (-lbl j)) + lam • augVec (weightPart z) 0 := rfl

private lemma logisticRegObj_eq_weighted {d m : ℕ} (feat : Fin m → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m → ℝ) (lam : ℝ) :
    logisticRegObj feat lbl lam = weightedLogRegObj 1 feat lbl lam := by
  ext z; simp [logisticRegObj, weightedLogRegObj]

private lemma logisticRegGrad_eq_weighted {d m : ℕ} (feat : Fin m → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m → ℝ) (lam : ℝ) :
    logisticRegGrad feat lbl lam = weightedLogRegGrad 1 feat lbl lam := by
  ext z; simp [logisticRegGrad, weightedLogRegGrad]

/-- `logisticRegObj feat lbl lam` is convex on `Set.univ` whenever `0 ≤ lam`. -/
theorem convexOn_logisticRegObj {d m : ℕ} (feat : Fin m → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) : ConvexOn ℝ univ (logisticRegObj feat lbl lam) :=
  logisticRegObj_eq_weighted feat lbl lam ▸ convexOn_weightedLogRegObj zero_le_one hlam feat lbl

/-- Explicit Fréchet derivative of `logisticRegObj feat lbl lam`. -/
theorem hasFDerivAt_logisticRegObj {d m : ℕ} (feat : Fin m → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m → ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    HasFDerivAt (logisticRegObj feat lbl lam) (innerSL ℝ (logisticRegGrad feat lbl lam z)) z := by
  rw [logisticRegObj_eq_weighted, logisticRegGrad_eq_weighted]
  exact hasFDerivAt_weightedLogRegObj 1 feat lbl lam z

/-- Explicit Hilbert-space gradient of `logisticRegObj feat lbl lam`. -/
theorem hasGradientAt_logisticRegObj {d m : ℕ} (feat : Fin m → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m → ℝ) (lam : ℝ) (z : EuclideanSpace ℝ (Fin (d + 1))) :
    HasGradientAt (logisticRegObj feat lbl lam) (logisticRegGrad feat lbl lam z) z :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 (hasFDerivAt_logisticRegObj feat lbl lam z)

/-- Global `L`-smoothness (`HasLipschitzGrad`) of `logisticRegObj feat lbl lam` for `0 ≤ lam`. -/
theorem hasLipschitzGrad_logisticRegObj {d m : ℕ} (feat : Fin m → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    TauCeti.HasLipschitzGrad ((1 / 4 : ℝ) * (∑ j : Fin m, lbl j ^ 2 * (‖feat j‖ ^ 2 + 1)) + lam)
      (logisticRegObj feat lbl lam) (logisticRegGrad feat lbl lam) := by
  rw [logisticRegObj_eq_weighted, logisticRegGrad_eq_weighted]
  simpa using hasLipschitzGrad_weightedLogRegObj zero_le_one hlam feat lbl

/-- For any fixed bias `b : ℝ`, `w ↦ logisticRegObj feat lbl lam (augVec w b)` is `lam`-strongly
convex on `Set.univ`. -/
theorem strongConvexOn_logisticRegObj_weight {d m : ℕ} (feat : Fin m → EuclideanSpace ℝ (Fin d))
    (lbl : Fin m → ℝ) (lam b : ℝ) : StrongConvexOn univ lam
      (fun w : EuclideanSpace ℝ (Fin d) ↦ logisticRegObj feat lbl lam (augVec w b)) :=
  logisticRegObj_eq_weighted feat lbl lam ▸
    strongConvexOn_weightedLogRegObj_weight zero_le_one feat lbl lam b

end LogisticRegression

end
end
end Papers.arxiv_2510_02889
