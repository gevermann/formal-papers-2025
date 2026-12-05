module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Yutong Yan, "The predicable
   dance of random walk: local limit theorems on finitely-generated abelian groups",
   arXiv:2507.00399 (v1), https://arxiv.org/abs/2507.00399. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2507_00399.TorusHaar

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Walk Mean, Covariance, Log-Characteristic Expansion & Gaussian Envelope

This module develops the mean vector `walkMean`, covariance matrix `walkCovMatrix`, positive
semidefiniteness and positive definiteness under genuine full dimensionality, the second-order
principal-branch logarithm expansion `isLittleO_log_fourierTransformIntVec` (Lemma 4.3), and the
local Gaussian envelope `exists_euclidBox_norm_fourierTransformIntVec_le` (Lemma 4.4) from
Evan Randles and Yutong Yan, *"The predicable dance of random walk: local limit theorems on
finitely-generated abelian groups"*, `arXiv:2507.00399v1`, under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2507_00399

open Asymptotics Filter
open scoped BigOperators ENNReal Matrix Real Topology

/-! ### Mean `\mu`, Covariance `\Gamma`, Positive-Definiteness & `Complex.log` Expansion -/
/-- Mean vector `\mu = \mathrm{E}[p] \in \mathbb{R}^d` of `p : PMF (Fin d → ℤ)`. -/
def walkMean {d : ℕ} (p : PMF (Fin d → ℤ)) : Fin d → ℝ :=
  fun k ↦ ∑' b : Fin d → ℤ, (b k : ℝ) * (p b).toReal
theorem walkMean_def {d : ℕ} (p : PMF (Fin d → ℤ)) :
    walkMean p = fun k ↦ ∑' b : Fin d → ℤ, (b k : ℝ) * (p b).toReal := by rfl
@[simp] theorem walkMean_apply {d : ℕ} (p : PMF (Fin d → ℤ)) (k : Fin d) :
    walkMean p k = ∑' b : Fin d → ℤ, (b k : ℝ) * (p b).toReal := by rfl
/-- Covariance matrix `\Gamma = \mathrm{Cov}[p] \in \mathrm{M}_d(\mathbb{R})` of `p`. -/
def walkCovMatrix {d : ℕ} (p : PMF (Fin d → ℤ)) : Matrix (Fin d) (Fin d) ℝ :=
  fun k l ↦ ∑' b : Fin d → ℤ, ((b k : ℝ) - walkMean p k) * ((b l : ℝ) - walkMean p l) * (p b).toReal
theorem walkCovMatrix_def {d : ℕ} (p : PMF (Fin d → ℤ)) :
    walkCovMatrix p = fun k l ↦ ∑' b : Fin d → ℤ,
      ((b k : ℝ) - walkMean p k) * ((b l : ℝ) - walkMean p l) * (p b).toReal := by rfl
@[simp] theorem walkCovMatrix_apply {d : ℕ} (p : PMF (Fin d → ℤ)) (k l : Fin d) :
    walkCovMatrix p k l = ∑' b : Fin d → ℤ,
      ((b k : ℝ) - walkMean p k) * ((b l : ℝ) - walkMean p l) * (p b).toReal := by rfl
private lemma summable_coord_sq_mul_pmf {d : ℕ} {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) (k : Fin d) :
    Summable fun b : Fin d → ℤ ↦ (b k : ℝ) ^ 2 * (p b).toReal :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun b ↦ mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (b i : ℝ)) (Finset.mem_univ k))
      ENNReal.toReal_nonneg)
    ((hasFiniteSecondMoment_intVec_iff p).mp hp2)
/-- Under `HasFiniteSecondMoment p`, first coordinate moments `b_k p(b)` are summable. -/
theorem summable_coord_mul_pmf {d : ℕ} {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) (k : Fin d) :
    Summable fun b : Fin d → ℤ ↦ (b k : ℝ) * (p b).toReal := by
  refine Summable.of_norm_bounded ((summable_pmf_toReal p).add (summable_coord_sq_mul_pmf hp2 k))
    fun b ↦ ?_
  have hp_nn : 0 ≤ (p b).toReal := ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp_nn]
  nlinarith [sq_abs (b k : ℝ), sq_nonneg (1 - |(b k : ℝ)|)]
/-- Under `HasFiniteSecondMoment p`, mixed second coordinate moments `b_k b_l p(b)` are summable. -/
theorem summable_coord_mul_coord_mul_pmf {d : ℕ} {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) (k l : Fin d) :
    Summable fun b : Fin d → ℤ ↦ (b k : ℝ) * (b l : ℝ) * (p b).toReal := by
  refine Summable.of_norm_bounded
    ((summable_coord_sq_mul_pmf hp2 k).add (summable_coord_sq_mul_pmf hp2 l)) fun b ↦ ?_
  have hp_nn : 0 ≤ (p b).toReal := ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp_nn]
  nlinarith [sq_nonneg (|(b k : ℝ)| - |(b l : ℝ)|), sq_abs (b k : ℝ), sq_abs (b l : ℝ)]
/-- Under `HasFiniteSecondMoment p`, centered second-moment series `(b_k - \mu_k)(b_l - \mu_l)p(b)`
are summable. -/
theorem summable_centered_mul_pmf {d : ℕ} {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) (k l : Fin d) :
    Summable fun b : Fin d → ℤ ↦
      ((b k : ℝ) - walkMean p k) * ((b l : ℝ) - walkMean p l) * (p b).toReal := by
  rw [show (fun b : Fin d → ℤ ↦
      ((b k : ℝ) - walkMean p k) * ((b l : ℝ) - walkMean p l) * (p b).toReal) =
    fun b ↦ (b k : ℝ) * (b l : ℝ) * (p b).toReal - walkMean p l * ((b k : ℝ) * (p b).toReal) -
      walkMean p k * ((b l : ℝ) * (p b).toReal) + (walkMean p k * walkMean p l) * (p b).toReal
    by ext b; ring]
  exact (((summable_coord_mul_coord_mul_pmf hp2 k l).sub
    ((summable_coord_mul_pmf hp2 k).mul_left _)).sub
    ((summable_coord_mul_pmf hp2 l).mul_left _)).add ((summable_pmf_toReal p).mul_left _)
/-- Every symmetric walk on `ℤ^d` with finite second moments has zero mean. -/
theorem walkMean_eq_zero_of_isSymmetricWalk {d : ℕ} {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) (hsym : IsSymmetricWalk p) : walkMean p = 0 := by
  ext k; simp only [Pi.zero_apply]
  have hneg : walkMean p k = -walkMean p k := calc
    walkMean p k = ∑' b : Fin d → ℤ, ((-b) k : ℝ) * (p (-b)).toReal :=
      ((Equiv.neg (Fin d → ℤ)).tsum_eq _).symm
    _ = ∑' b : Fin d → ℤ, -((b k : ℝ) * (p b).toReal) :=
      tsum_congr fun b ↦ by rw [(isSymmetricWalk_iff p).mp hsym b]; simp
    _ = -walkMean p k := (summable_coord_mul_pmf hp2 k).hasSum.neg.tsum_eq
  linarith
/-- Decomposition `\Gamma_{k,l} = \mathrm{E}[b_k b_l] - \mu_k \mu_l` of the covariance matrix. -/
theorem walkCovMatrix_apply_eq_sub {d : ℕ} {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) (k l : Fin d) :
    walkCovMatrix p k l =
      (∑' b : Fin d → ℤ, (b k : ℝ) * (b l : ℝ) * (p b).toReal) -
        walkMean p k * walkMean p l := by
  have h1 := summable_coord_mul_coord_mul_pmf hp2 k l
  have h2 := (summable_coord_mul_pmf hp2 k).mul_left (walkMean p l)
  have h3 := (summable_coord_mul_pmf hp2 l).mul_left (walkMean p k)
  have h4 := (summable_pmf_toReal p).mul_left (walkMean p k * walkMean p l)
  rw [walkCovMatrix_apply, show (fun b : Fin d → ℤ ↦
      ((b k : ℝ) - walkMean p k) * ((b l : ℝ) - walkMean p l) * (p b).toReal) =
    fun b ↦ ((b k : ℝ) * (b l : ℝ) * (p b).toReal - walkMean p l * ((b k : ℝ) * (p b).toReal) -
      walkMean p k * ((b l : ℝ) * (p b).toReal)) + (walkMean p k * walkMean p l) * (p b).toReal
    by ext b; ring, ((h1.sub h2).sub h3).tsum_add h4, (h1.sub h2).tsum_sub h3, h1.tsum_sub h2,
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_pmf_toReal p]
  simp only [walkMean_apply]; ring
private lemma summable_dotProduct_centered_sq_mul_pmf {d : ℕ} {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) (η : Fin d → ℝ) :
    Summable fun b : Fin d → ℤ ↦ (η ⬝ᵥ (intCastVec b - walkMean p)) ^ 2 * (p b).toReal := by
  rw [show (fun b : Fin d → ℤ ↦ (η ⬝ᵥ (intCastVec b - walkMean p)) ^ 2 * (p b).toReal) =
    fun b ↦ ∑ k : Fin d, ∑ l : Fin d,
      (η k * η l) * (((b k : ℝ) - walkMean p k) * ((b l : ℝ) - walkMean p l) * (p b).toReal) by
    ext b
    simp only [dotProduct, Pi.sub_apply, intCastVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact summable_sum fun k _ ↦ summable_sum fun l _ ↦
    (summable_centered_mul_pmf hp2 k l).mul_left (η k * η l)
/-- Quadratic form identity
`\eta \cdot (\Gamma \eta) = \sum_{b \in \mathbb{Z}^d} (\eta \cdot (b - \mu))^2 p(b)`. -/
theorem dotProduct_walkCovMatrix_mulVec {d : ℕ} {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) (η : Fin d → ℝ) :
    η ⬝ᵥ walkCovMatrix p *ᵥ η =
      ∑' b : Fin d → ℤ, (η ⬝ᵥ (intCastVec b - walkMean p)) ^ 2 * (p b).toReal := by
  have hinner (k : Fin d) := summable_sum fun l (_ : l ∈ Finset.univ) ↦
    (summable_centered_mul_pmf hp2 k l).mul_left (η k * η l)
  calc η ⬝ᵥ walkCovMatrix p *ᵥ η
      = ∑ k : Fin d, ∑ l : Fin d, ∑' b : Fin d → ℤ, (η k * η l) *
          (((b k : ℝ) - walkMean p k) * ((b l : ℝ) - walkMean p l) * (p b).toReal) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, walkCovMatrix_apply]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← tsum_mul_right, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
    _ = ∑ k : Fin d, ∑' b : Fin d → ℤ, ∑ l : Fin d, (η k * η l) *
          (((b k : ℝ) - walkMean p k) * ((b l : ℝ) - walkMean p l) * (p b).toReal) :=
        Finset.sum_congr rfl fun k _ ↦ (Summable.tsum_finsetSum fun l _ ↦
          (summable_centered_mul_pmf hp2 k l).mul_left _).symm
    _ = ∑' b : Fin d → ℤ, (η ⬝ᵥ (intCastVec b - walkMean p)) ^ 2 * (p b).toReal :=
        (Summable.tsum_finsetSum fun k _ ↦ hinner k).symm.trans <| tsum_congr fun _ ↦ by
          simp only [dotProduct, Pi.sub_apply, intCastVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- The covariance matrix `walkCovMatrix p` is symmetric. -/
theorem isSymm_walkCovMatrix {d : ℕ} (p : PMF (Fin d → ℤ)) : (walkCovMatrix p).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ tsum_congr fun _ ↦ by ring
/-- Under `HasFiniteSecondMoment p`, `walkCovMatrix p` is positive semidefinite. -/
theorem posSemidef_walkCovMatrix {d : ℕ} {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) : (walkCovMatrix p).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isSymm_walkCovMatrix p)
    fun η ↦ by
      simpa [dotProduct_walkCovMatrix_mulVec hp2 η] using
        tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
/-- Under `HasFiniteSecondMoment p` and `IsGenuinelyFullDimWalk p`, `walkCovMatrix p` is
positive definite. -/
theorem posDef_walkCovMatrix {d : ℕ} {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) (hdim : IsGenuinelyFullDimWalk p) :
    (walkCovMatrix p).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isSymm_walkCovMatrix p) fun η hη ↦ ?_
  change 0 < η ⬝ᵥ walkCovMatrix p *ᵥ η
  rw [dotProduct_walkCovMatrix_mulVec hp2 η]
  obtain ⟨b₀, hb₀_supp, hb₀_ne⟩ :=
    IsIntSetOfDim.exists_dotProduct_sub_ne_zero ((isGenuinelyFullDimWalk_iff p).mp hdim)
      (walkMean p) hη
  exact Summable.tsum_pos (summable_dotProduct_centered_sq_mul_pmf hp2 η)
    (fun _ ↦ mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg) b₀
    (mul_pos (sq_pos_of_ne_zero hb₀_ne)
      (ENNReal.toReal_pos ((p.mem_support_iff b₀).mp hb₀_supp) (p.apply_ne_top b₀)))
private lemma exp_I_taylor_bounds (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2)‖ ≤
        3 * θ ^ 2 ∧
      ‖Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2)‖ ≤
        |θ| ^ 4 / 24 + |θ| ^ 3 / 6 := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2) =
      ((Real.cos θ - (1 - θ ^ 2 / 2) : ℝ) : ℂ) + Complex.I * ((Real.sin θ - θ : ℝ) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hnorm_le :
      ‖Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2)‖ ≤
        |Real.cos θ - (1 - θ ^ 2 / 2)| + |Real.sin θ - θ| := by
    rw [hexp]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have hcos_quad : |Real.cos θ - (1 - θ ^ 2 / 2)| ≤ θ ^ 2 / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos)]
    linarith [Real.cos_le_one θ]
  have hsin_quad : |Real.sin θ - θ| ≤ 2 * θ ^ 2 := by
    rcases le_or_gt |θ| 1 with h1 | h1
    · have hc := abs_sub_comm θ (Real.sin θ) ▸ Real.abs_sub_sin_le θ
      have h3 : |θ| ^ 3 ≤ |θ| ^ 2 := by nlinarith [abs_nonneg θ]
      rw [sq_abs] at h3; linarith [sq_nonneg θ]
    · have hs : |Real.sin θ - θ| ≤ 2 * |θ| :=
        (abs_sub _ _).trans (by linarith [Real.abs_sin_le_abs (x := θ)])
      have h2 : |θ| ≤ |θ| ^ 2 := by nlinarith
      rw [sq_abs] at h2; linarith
  have hcos_quar : |Real.cos θ - (1 - θ ^ 2 / 2)| ≤ |θ| ^ 4 / 24 := by
    have hid : Real.cos θ - (1 - θ ^ 2 / 2) =
        2 * ((θ / 2) - Real.sin (θ / 2)) * ((θ / 2) + Real.sin (θ / 2)) := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [hid, abs_mul, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
    have h1 := Real.abs_sub_sin_le (θ / 2)
    have h2 : |θ / 2 + Real.sin (θ / 2)| ≤ 2 * |θ / 2| :=
      (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_abs (x := θ / 2)])
    calc 2 * |θ / 2 - Real.sin (θ / 2)| * |θ / 2 + Real.sin (θ / 2)|
        ≤ 2 * (|θ / 2| ^ 3 / 6) * (2 * |θ / 2|) := by gcongr
      _ = |θ| ^ 4 / 24 := by rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]; ring
  have hsin_cub : |Real.sin θ - θ| ≤ |θ| ^ 3 / 6 := abs_sub_comm θ _ ▸ Real.abs_sub_sin_le θ
  exact ⟨hnorm_le.trans (by linarith [sq_nonneg θ]), hnorm_le.trans (by linarith)⟩
private def l1IntNorm {d : ℕ} (b : Fin d → ℤ) : ℝ := ∑ i : Fin d, |(b i : ℝ)|
private lemma summable_l1IntNorm_sq_mul_pmf {d : ℕ} {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) :
    Summable fun b : Fin d → ℤ ↦ l1IntNorm b ^ 2 * (p b).toReal := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun b ↦ ?_)
    (((hasFiniteSecondMoment_intVec_iff p).mp hp2).mul_left (d : ℝ))
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
    (f := fun i : Fin d ↦ |(b i : ℝ)|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at hcs
  exact (mul_le_mul_of_nonneg_right hcs ENNReal.toReal_nonneg).trans_eq (by ring)
private lemma abs_dotProduct_intCastVec_le {d : ℕ} (u : Fin d → ℝ) (b : Fin d → ℤ) :
    |u ⬝ᵥ intCastVec b| ≤ ‖u‖ * l1IntNorm b := by
  rw [dotProduct, l1IntNorm]; simp only [intCastVec_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (Finset.mul_sum _ _ _).symm)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (norm_le_pi_norm u i) (abs_nonneg _)
private lemma isLittleO_fourierTransformIntVec_taylor {d : ℕ} {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) :
    (fun u : Fin d → ℝ ↦ fourierTransformIntVec p u -
      (1 + (Complex.I * ((walkMean p ⬝ᵥ u : ℝ) : ℂ) -
        ((∑ k : Fin d, ∑ l : Fin d,
          u k * u l * (∑' b : Fin d → ℤ, (b k : ℝ) * (b l : ℝ) * (p b).toReal) : ℝ) : ℂ) / 2)))
      =o[𝓝 0] (fun u : Fin d → ℝ ↦ ‖u‖ ^ 2) := by
  let ψ : ℝ → ℂ := fun θ ↦
    Complex.exp (Complex.I * (θ : ℂ)) - (1 + Complex.I * (θ : ℂ) - (θ : ℂ) ^ 2 / 2)
  have hB_sq := summable_l1IntNorm_sq_mul_pmf hp2
  have hp_nn (b : Fin d → ℤ) : 0 ≤ (p b).toReal := ENNReal.toReal_nonneg
  have hdiff_eq (u : Fin d → ℝ) :
      fourierTransformIntVec p u - (1 + (Complex.I * ((walkMean p ⬝ᵥ u : ℝ) : ℂ) -
        ((∑ k : Fin d, ∑ l : Fin d,
          u k * u l * (∑' b : Fin d → ℤ, (b k : ℝ) * (b l : ℝ) * (p b).toReal) : ℝ) : ℂ) / 2)) =
      ∑' b : Fin d → ℤ, ((p b).toReal : ℂ) * ψ (u ⬝ᵥ intCastVec b) := by
    have hμ : walkMean p ⬝ᵥ u = ∑' b : Fin d → ℤ, (u ⬝ᵥ intCastVec b) * (p b).toReal := by
      simp only [dotProduct, walkMean_apply, intCastVec_apply]
      calc ∑ i : Fin d, (∑' b : Fin d → ℤ, (b i : ℝ) * (p b).toReal) * u i
          = ∑ i : Fin d, ∑' b : Fin d → ℤ, u i * (b i : ℝ) * (p b).toReal :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring
        _ = ∑' b : Fin d → ℤ, (∑ i : Fin d, u i * (b i : ℝ)) * (p b).toReal :=
            (Summable.tsum_finsetSum fun i _ ↦
              ((summable_coord_mul_pmf hp2 i).mul_left (u i)).congr fun _ ↦ by ring).symm.trans
              (tsum_congr fun _ ↦ (Finset.sum_mul _ _ _).symm)
    have hM : (∑ k : Fin d, ∑ l : Fin d,
        u k * u l * (∑' b : Fin d → ℤ, (b k : ℝ) * (b l : ℝ) * (p b).toReal)) =
        ∑' b : Fin d → ℤ, (u ⬝ᵥ intCastVec b) ^ 2 * (p b).toReal := by
      calc ∑ k : Fin d, ∑ l : Fin d,
              u k * u l * (∑' b : Fin d → ℤ, (b k : ℝ) * (b l : ℝ) * (p b).toReal)
          = ∑ k : Fin d, ∑' b : Fin d → ℤ, ∑ l : Fin d,
              (u k * u l) * ((b k : ℝ) * (b l : ℝ) * (p b).toReal) :=
            Finset.sum_congr rfl fun k _ ↦ (Finset.sum_congr rfl fun l _ ↦
              (tsum_mul_left).symm).trans (Summable.tsum_finsetSum fun l _ ↦
              (summable_coord_mul_coord_mul_pmf hp2 k l).mul_left _).symm
        _ = ∑' b : Fin d → ℤ, (u ⬝ᵥ intCastVec b) ^ 2 * (p b).toReal :=
            (Summable.tsum_finsetSum fun k _ ↦ summable_sum fun l _ ↦
              (summable_coord_mul_coord_mul_pmf hp2 k l).mul_left _).symm.trans <|
              tsum_congr fun _ ↦ by
                simp only [dotProduct, intCastVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs1 : Summable fun b : Fin d → ℤ ↦
        ((p b).toReal : ℂ) * Complex.exp (Complex.I * ((u ⬝ᵥ intCastVec b : ℝ) : ℂ)) :=
      Summable.of_norm ((summable_pmf_toReal p).congr fun b ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn b),
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one])
    have hs2 : Summable fun b : Fin d → ℤ ↦ (((u ⬝ᵥ intCastVec b) * (p b).toReal : ℝ) : ℂ) :=
      Complex.summable_ofReal.mpr <| Summable.of_norm_bounded
        ((summable_pmf_toReal p).add (hB_sq.mul_left (‖u‖ ^ 2))) fun b ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nn b)]
          have h1 : |u ⬝ᵥ intCastVec b| ≤ 1 + (‖u‖ * l1IntNorm b) ^ 2 := by
            have := abs_dotProduct_intCastVec_le u b
            nlinarith [sq_nonneg (1 - ‖u‖ * l1IntNorm b)]
          calc |u ⬝ᵥ intCastVec b| * (p b).toReal
              ≤ (1 + (‖u‖ * l1IntNorm b) ^ 2) * (p b).toReal :=
                mul_le_mul_of_nonneg_right h1 (hp_nn b)
            _ = (p b).toReal + ‖u‖ ^ 2 * (l1IntNorm b ^ 2 * (p b).toReal) := by ring
    have hs3 : Summable fun b : Fin d → ℤ ↦ (((u ⬝ᵥ intCastVec b) ^ 2 * (p b).toReal : ℝ) : ℂ) :=
      Complex.summable_ofReal.mpr <| Summable.of_nonneg_of_le
        (fun b ↦ mul_nonneg (sq_nonneg _) (hp_nn b)) (fun b ↦ by
          have hsq : (u ⬝ᵥ intCastVec b) ^ 2 ≤ (‖u‖ * l1IntNorm b) ^ 2 := by
            simpa [sq_abs] using
              pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_intCastVec_le u b) 2
          calc (u ⬝ᵥ intCastVec b) ^ 2 * (p b).toReal
              ≤ (‖u‖ * l1IntNorm b) ^ 2 * (p b).toReal :=
                mul_le_mul_of_nonneg_right hsq (hp_nn b)
            _ = ‖u‖ ^ 2 * (l1IntNorm b ^ 2 * (p b).toReal) := by ring)
        (hB_sq.mul_left (‖u‖ ^ 2))
    have hc1 : Summable fun b : Fin d → ℤ ↦ ((p b).toReal : ℂ) :=
      Complex.summable_ofReal.mpr (summable_pmf_toReal p)
    have hpoly_eq : (fun b : Fin d → ℤ ↦ ((p b).toReal : ℂ) *
        (1 + Complex.I * ((u ⬝ᵥ intCastVec b : ℝ) : ℂ) -
          ((u ⬝ᵥ intCastVec b : ℝ) : ℂ) ^ 2 / 2)) =
      fun b ↦ ((p b).toReal : ℂ) + Complex.I * (((u ⬝ᵥ intCastVec b) * (p b).toReal : ℝ) : ℂ) -
        (1 / 2 : ℂ) * (((u ⬝ᵥ intCastVec b) ^ 2 * (p b).toReal : ℝ) : ℂ) := by
      ext b; push_cast; ring
    have hs_poly : Summable fun b : Fin d → ℤ ↦ ((p b).toReal : ℂ) *
        (1 + Complex.I * ((u ⬝ᵥ intCastVec b : ℝ) : ℂ) -
          ((u ⬝ᵥ intCastVec b : ℝ) : ℂ) ^ 2 / 2) := by
      rw [hpoly_eq]; exact (hc1.add (hs2.mul_left Complex.I)).sub (hs3.mul_left (1 / 2 : ℂ))
    rw [fourierTransformIntVec_eq_tsum, hμ, hM]
    have hpoly_tsum :
        (1 : ℂ) + (Complex.I * ((∑' b, (u ⬝ᵥ intCastVec b) * (p b).toReal : ℝ) : ℂ) -
          ((∑' b, (u ⬝ᵥ intCastVec b) ^ 2 * (p b).toReal : ℝ) : ℂ) / 2) =
        ∑' b : Fin d → ℤ, ((p b).toReal : ℂ) *
          (1 + Complex.I * ((u ⬝ᵥ intCastVec b : ℝ) : ℂ) -
            ((u ⬝ᵥ intCastVec b : ℝ) : ℂ) ^ 2 / 2) := by
      rw [hpoly_eq, (hc1.add (hs2.mul_left Complex.I)).tsum_sub (hs3.mul_left (1 / 2 : ℂ)),
        hc1.tsum_add (hs2.mul_left Complex.I), tsum_mul_left, tsum_mul_left,
        ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, tsum_pmf_toReal p]
      push_cast; ring
    rw [hpoly_tsum, ← hs1.tsum_sub hs_poly]
    exact tsum_congr fun b ↦ (mul_sub _ _ _).symm
  let g : (Fin d → ℝ) → (Fin d → ℤ) → ℝ := fun u b ↦
    if u = 0 then 0 else (p b).toReal * ‖ψ (u ⬝ᵥ intCastVec b)‖ / ‖u‖ ^ 2
  have hg_bound (u : Fin d → ℝ) (b : Fin d → ℤ) :
      ‖g u b‖ ≤ 3 * (l1IntNorm b ^ 2 * (p b).toReal) := by
    dsimp only [g]; split_ifs with hu
    · simp only [norm_zero]; positivity
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      rw [Real.norm_of_nonneg (by positivity)]
      have hψ := (exp_I_taylor_bounds (u ⬝ᵥ intCastVec b)).1
      have hsq : (u ⬝ᵥ intCastVec b) ^ 2 ≤ (‖u‖ * l1IntNorm b) ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_intCastVec_le u b) 2
      have hnum : (p b).toReal * ‖ψ (u ⬝ᵥ intCastVec b)‖ ≤
          (p b).toReal * (3 * (‖u‖ * l1IntNorm b) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (hψ.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))) (hp_nn b)
      exact (div_le_div_of_nonneg_right hnum (sq_nonneg ‖u‖)).trans_eq (by field_simp)
  have hg_tendsto (b : Fin d → ℤ) : Tendsto (fun u ↦ g u b) (𝓝 0) (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun u : Fin d → ℝ ↦
        (p b).toReal * (l1IntNorm b ^ 4 / 24 * ‖u‖ ^ 2 + l1IntNorm b ^ 3 / 6 * ‖u‖))
      (Filter.Eventually.of_forall fun u ↦ ?_) ?_
    · dsimp only [g]; split_ifs with hu
      · subst hu; simp
      · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        rw [Real.norm_of_nonneg (by positivity)]
        have hψ := (exp_I_taylor_bounds (u ⬝ᵥ intCastVec b)).2
        have h3 := pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_intCastVec_le u b) 3
        have h4 := pow_le_pow_left₀ (abs_nonneg _) (abs_dotProduct_intCastVec_le u b) 4
        calc (p b).toReal * ‖ψ (u ⬝ᵥ intCastVec b)‖ / ‖u‖ ^ 2
            ≤ (p b).toReal * ((‖u‖ * l1IntNorm b) ^ 4 / 24 + (‖u‖ * l1IntNorm b) ^ 3 / 6) /
                ‖u‖ ^ 2 := by gcongr; linarith
          _ = (p b).toReal * (l1IntNorm b ^ 4 / 24 * ‖u‖ ^ 2 + l1IntNorm b ^ 3 / 6 * ‖u‖) := by
              field_simp
    · have h0 : Tendsto (fun u : Fin d → ℝ ↦ ‖u‖) (𝓝 0) (𝓝 0) := by
        simpa using continuous_norm.tendsto (0 : Fin d → ℝ)
      simpa using ((((h0.pow 2).const_mul (l1IntNorm b ^ 4 / 24)).add
        (h0.const_mul (l1IntNorm b ^ 3 / 6))).const_mul (p b).toReal)
  have htsum_tendsto : Tendsto (fun u ↦ ∑' b : Fin d → ℤ, g u b) (𝓝 0) (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (hB_sq.mul_left 3) hg_tendsto
      (Filter.Eventually.of_forall hg_bound)
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [htsum_tendsto (Iio_mem_nhds hc)] with u hu
  rw [Real.norm_of_nonneg (sq_nonneg ‖u‖), hdiff_eq u]
  by_cases hu0 : u = 0
  · subst hu0; simp [ψ]
  · have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have hsum_norm : Summable fun b : Fin d → ℤ ↦ ‖((p b).toReal : ℂ) * ψ (u ⬝ᵥ intCastVec b)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun b ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nn b)]
        have hgb := hg_bound u b
        dsimp only [g] at hgb; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu0] at hgb
        rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hu_pos] at hgb; linarith)
        ((hB_sq.mul_left 3).mul_left (‖u‖ ^ 2))
    calc ‖∑' b : Fin d → ℤ, ((p b).toReal : ℂ) * ψ (u ⬝ᵥ intCastVec b)‖
        ≤ ∑' b : Fin d → ℤ, ‖((p b).toReal : ℂ) * ψ (u ⬝ᵥ intCastVec b)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ = (∑' b : Fin d → ℤ, g u b) * ‖u‖ ^ 2 := by
          rw [← tsum_mul_right]; refine tsum_congr fun b ↦ ?_
          dsimp only [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu0, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (hp_nn b)]; field_simp
      _ ≤ c * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hu.le hu_pos.le
/-- Second-order principal-branch logarithm expansion of `\widehat{p}` at `0`:
`\mathrm{Log}(\widehat{p}(u)) = i (\mu \cdot u) - \frac{1}{2} (u \cdot \Gamma u) + o(\|u\|^2)`. -/
theorem isLittleO_log_fourierTransformIntVec {d : ℕ} {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) :
    (fun u : Fin d → ℝ ↦ Complex.log (fourierTransformIntVec p u) -
      (Complex.I * ((walkMean p ⬝ᵥ u : ℝ) : ℂ) -
        ((u ⬝ᵥ walkCovMatrix p *ᵥ u : ℝ) : ℂ) / 2)) =o[nhds 0]
      (fun u : Fin d → ℝ ↦ ‖u‖ ^ 2) := by
  let M₂ : (Fin d → ℝ) → ℝ := fun u ↦ ∑ k : Fin d, ∑ l : Fin d,
    u k * u l * (∑' b : Fin d → ℤ, (b k : ℝ) * (b l : ℝ) * (p b).toReal)
  let L : (Fin d → ℝ) → ℂ := fun u ↦ Complex.I * ((walkMean p ⬝ᵥ u : ℝ) : ℂ)
  let Q : (Fin d → ℝ) → ℂ := fun u ↦ ((M₂ u : ℝ) : ℂ)
  let z : (Fin d → ℝ) → ℂ := fun u ↦ fourierTransformIntVec p u - 1
  let w : (Fin d → ℝ) → ℂ := fun u ↦ L u - Q u / 2
  have hzw : (fun u ↦ z u - w u) =o[𝓝 0] (fun u ↦ ‖u‖ ^ 2) := by
    refine (isLittleO_fourierTransformIntVec_taylor hp2).congr'
      (Filter.Eventually.of_forall fun u ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
    dsimp only [z, w, L, Q, M₂]; ring
  have hL_O : L =O[𝓝 0] (fun u : Fin d → ℝ ↦ ‖u‖) :=
    Asymptotics.IsBigO.of_bound (∑ i : Fin d, |walkMean p i|) <|
      Filter.Eventually.of_forall fun u ↦ by
        simp only [L, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (norm_nonneg u), dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
          (Finset.sum_mul _ _ _).symm)
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (abs_nonneg _)
  have hQ_O : Q =O[𝓝 0] (fun u : Fin d → ℝ ↦ ‖u‖ ^ 2) :=
    Asymptotics.IsBigO.of_bound (∑ k : Fin d, ∑ l : Fin d,
      |∑' b : Fin d → ℤ, (b k : ℝ) * (b l : ℝ) * (p b).toReal|) <|
      Filter.Eventually.of_forall fun u ↦ by
        simp only [Q, M₂, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖u‖)]
        calc |∑ k, ∑ l, u k * u l * (∑' b, (b k : ℝ) * (b l : ℝ) * (p b).toReal)|
            ≤ ∑ k, ∑ l, |u k| * |u l| * |∑' b, (b k : ℝ) * (b l : ℝ) * (p b).toReal| :=
              (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun _ _ ↦ by
                  rw [abs_mul, abs_mul]
          _ ≤ ∑ k, ∑ l, ‖u‖ ^ 2 * |∑' b, (b k : ℝ) * (b l : ℝ) * (p b).toReal| :=
              Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦
                mul_le_mul_of_nonneg_right ((mul_le_mul (norm_le_pi_norm u k) (norm_le_pi_norm u l)
                  (abs_nonneg _) (norm_nonneg u)).trans_eq (sq ‖u‖).symm) (abs_nonneg _)
          _ = _ := by simp_rw [← Finset.mul_sum]; ring
  have hu_o1 : (fun u : Fin d → ℝ ↦ ‖u‖) =o[𝓝 0] (fun _ : Fin d → ℝ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff _).mpr (by simpa using continuous_norm.tendsto (0 : Fin d → ℝ))
  have hsq_O1 : (fun u : Fin d → ℝ ↦ ‖u‖ ^ 2) =O[𝓝 0] (fun u : Fin d → ℝ ↦ ‖u‖) := by
    have hmul := (Asymptotics.isBigO_refl (fun u : Fin d → ℝ ↦ ‖u‖) (𝓝 0)).mul hu_o1.isBigO
    simpa only [sq, mul_one] using hmul
  have hw_O : w =O[𝓝 0] (fun u : Fin d → ℝ ↦ ‖u‖) := by
    have hQ2 : (fun u ↦ Q u / 2) =O[𝓝 0] (fun u : Fin d → ℝ ↦ ‖u‖) := by
      simpa only [div_eq_inv_mul] using (hQ_O.trans hsq_O1).const_mul_left (2 : ℂ)⁻¹
    exact hL_O.sub hQ2
  have hz_O : z =O[𝓝 0] (fun u : Fin d → ℝ ↦ ‖u‖) := by
    simpa only [sub_add_cancel] using (hzw.isBigO.trans hsq_O1).add hw_O
  have hz_tendsto : Tendsto z (𝓝 0) (𝓝 0) := by
    have h0 := ((continuous_fourierTransformIntVec p).tendsto 0).sub
      (tendsto_const_nhds (x := (1 : ℂ)))
    rw [fourierTransformIntVec_zero, sub_self] at h0; exact h0
  have hlog_z : (fun u ↦ Complex.log (1 + z u) - (z u - z u ^ 2 / 2)) =o[𝓝 0]
      (fun u : Fin d → ℝ ↦ ‖u‖ ^ 2) := by
    have h3 : (fun u ↦ Complex.log (1 + z u) - (z u - z u ^ 2 / 2)) =O[𝓝 0]
        (fun u : Fin d → ℝ ↦ ‖z u‖ ^ 3) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [hz_tendsto.eventually
        (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with u hu
      have hu' : ‖z u‖ < 1 / 2 := by simpa [dist_zero_right] using hu
      have htaylor : Complex.logTaylor 3 (z u) = z u - z u ^ 2 / 2 := by
        simp [Complex.logTaylor_succ, Complex.logTaylor_zero]; ring
      have hle := htaylor ▸ Complex.norm_log_sub_logTaylor_le 2 (hu'.trans (by norm_num))
      norm_num at hle
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
      have hinv : (1 - ‖z u‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by positivity)]; linarith
      have hz3_nn : 0 ≤ ‖z u‖ ^ 3 := pow_nonneg (norm_nonneg (z u)) 3
      nlinarith
    have hz2 : (fun u ↦ ‖z u‖ ^ 2) =O[𝓝 0] (fun u : Fin d → ℝ ↦ ‖u‖ ^ 2) := by
      simpa only [sq] using hz_O.norm_left.mul hz_O.norm_left
    exact h3.trans_isLittleO
      (by simpa only [pow_succ, mul_one] using
        hz2.mul_isLittleO (hz_O.norm_left.trans_isLittleO hu_o1))
  have hpoly_diff : (fun u ↦ (z u - z u ^ 2 / 2) - (w u - w u ^ 2 / 2)) =o[𝓝 0]
      (fun u : Fin d → ℝ ↦ ‖u‖ ^ 2) := by
    have hsum_o1 : (fun u ↦ (z u + w u) / 2) =o[𝓝 0] (fun _ : Fin d → ℝ ↦ (1 : ℝ)) := by
      have h1 : (fun u ↦ (z u + w u) / 2) =O[𝓝 0] (fun u : Fin d → ℝ ↦ ‖u‖) := by
        simpa only [div_eq_inv_mul] using (hz_O.add hw_O).const_mul_left (2 : ℂ)⁻¹
      exact h1.trans_isLittleO hu_o1
    rw [show (fun u ↦ (z u - z u ^ 2 / 2) - (w u - w u ^ 2 / 2)) =
      fun u ↦ (z u - w u) - (z u - w u) * ((z u + w u) / 2) by ext u; ring]
    exact hzw.sub (by simpa only [mul_one] using hzw.mul hsum_o1)
  have halg : (fun u ↦ (w u - w u ^ 2 / 2) -
      (L u - ((u ⬝ᵥ walkCovMatrix p *ᵥ u : ℝ) : ℂ) / 2)) =o[𝓝 0]
      (fun u : Fin d → ℝ ↦ ‖u‖ ^ 2) := by
    have hcov_eq (u : Fin d → ℝ) : u ⬝ᵥ walkCovMatrix p *ᵥ u = M₂ u - (walkMean p ⬝ᵥ u) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, walkCovMatrix_apply_eq_sub hp2, M₂, sq,
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [show (fun u ↦ (w u - w u ^ 2 / 2) - (L u - ((u ⬝ᵥ walkCovMatrix p *ᵥ u : ℝ) : ℂ) / 2)) =
        fun u ↦ Q u * (L u / 2) - Q u * (Q u / 8) by
      ext u; simp only [w, L, Q, hcov_eq u]; push_cast
      linear_combination -((((walkMean p ⬝ᵥ u : ℝ) : ℂ) ^ 2) / 2) * Complex.I_sq]
    have hL_o1 : (fun u ↦ L u / 2) =o[𝓝 0] (fun _ : Fin d → ℝ ↦ (1 : ℝ)) := by
      have h1 : (fun u ↦ L u / 2) =O[𝓝 0] (fun u : Fin d → ℝ ↦ ‖u‖) := by
        simpa only [div_eq_inv_mul] using hL_O.const_mul_left (2 : ℂ)⁻¹
      exact h1.trans_isLittleO hu_o1
    have hQ_o1 : (fun u ↦ Q u / 8) =o[𝓝 0] (fun _ : Fin d → ℝ ↦ (1 : ℝ)) := by
      have h1 : (fun u ↦ Q u / 8) =O[𝓝 0] (fun u : Fin d → ℝ ↦ ‖u‖ ^ 2) := by
        simpa only [div_eq_inv_mul] using hQ_O.const_mul_left (8 : ℂ)⁻¹
      exact h1.trans_isLittleO (hsq_O1.trans_isLittleO hu_o1)
    have hQL : (fun u ↦ Q u * (L u / 2)) =o[𝓝 0] (fun u : Fin d → ℝ ↦ ‖u‖ ^ 2) := by
      simpa only [mul_one] using hQ_O.mul_isLittleO hL_o1
    have hQQ : (fun u ↦ Q u * (Q u / 8)) =o[𝓝 0] (fun u : Fin d → ℝ ↦ ‖u‖ ^ 2) := by
      simpa only [mul_one] using hQ_O.mul_isLittleO hQ_o1
    exact hQL.sub hQQ
  refine ((hlog_z.add hpoly_diff).add halg).congr'
    (Filter.Eventually.of_forall fun u ↦ ?_) (Filter.Eventually.of_forall fun _ ↦ rfl)
  simp only [z, add_sub_cancel]; ring

/-! ### Gaussian Envelope -/
private lemma exists_pos_mul_norm_sq_le_dotProduct_mulVec {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ}
    (hΓ : Γ.PosDef) : ∃ c : ℝ, 0 < c ∧ ∀ u : Fin d → ℝ, c * ‖u‖ ^ 2 ≤ u ⬝ᵥ Γ *ᵥ u := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, zero_lt_one, fun u ↦ by rw [Subsingleton.elim u 0]; simp⟩
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hq_cont : Continuous (fun u : Fin d → ℝ ↦ u ⬝ᵥ Γ *ᵥ u) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    obtain ⟨u₀, hu₀S, hu₀_min⟩ :=
      (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn
        ⟨fun _ ↦ 1, by simp [pi_norm_const]⟩ hq_cont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀S
    refine ⟨u₀ ⬝ᵥ Γ *ᵥ u₀, hΓ.dotProduct_mulVec_pos hu₀_ne, fun u ↦ ?_⟩
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hle : u₀ ⬝ᵥ Γ *ᵥ u₀ ≤ (‖u‖⁻¹ • u) ⬝ᵥ Γ *ᵥ (‖u‖⁻¹ • u) :=
        hu₀_min (by simp [norm_smul, inv_mul_cancel₀ hu_pos.ne'])
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hle
      calc (u₀ ⬝ᵥ Γ *ᵥ u₀) * ‖u‖ ^ 2
          ≤ (‖u‖⁻¹ * (‖u‖⁻¹ * (u ⬝ᵥ Γ *ᵥ u))) * ‖u‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hle (sq_nonneg _)
        _ = u ⬝ᵥ Γ *ᵥ u := by field_simp
/-- Local Gaussian envelope on a small centered box `euclidBox d δ₀`:
`‖fourierTransformIntVec p u‖ ≤ exp(- (u ⬝ᵥ walkCovMatrix p *ᵥ u) / 4)`. -/
theorem exists_euclidBox_norm_fourierTransformIntVec_le {d : ℕ} {p : PMF (Fin d → ℤ)}
    (hp2 : HasFiniteSecondMoment p) (hdim : IsGenuinelyFullDimWalk p) :
    ∃ δ₀ ∈ Set.Ioc (0 : ℝ) Real.pi,
      ∀ u ∈ euclidBox d δ₀,
        ‖fourierTransformIntVec p u‖ ≤ Real.exp (-(u ⬝ᵥ walkCovMatrix p *ᵥ u) / 4) := by
  obtain ⟨c, hc_pos, hc_le⟩ :=
    exists_pos_mul_norm_sq_le_dotProduct_mulVec (posDef_walkCovMatrix hp2 hdim)
  have hne0 : ∀ᶠ u in 𝓝 (0 : Fin d → ℝ), fourierTransformIntVec p u ≠ 0 :=
    ((continuous_fourierTransformIntVec p).continuousAt (x := 0)).eventually_ne (by simp)
  have ho := (Asymptotics.isLittleO_iff.mp (isLittleO_log_fourierTransformIntVec hp2))
    (show 0 < c / 4 by positivity)
  obtain ⟨δ₁, hδ₁_pos, hball⟩ := Metric.eventually_nhds_iff.mp (hne0.and ho)
  refine ⟨min δ₁ Real.pi, ⟨lt_min hδ₁_pos Real.pi_pos, min_le_right _ _⟩, fun u hu ↦ ?_⟩
  have hu_norm : ‖u‖ < δ₁ :=
    ((pi_norm_lt_iff (lt_min hδ₁_pos Real.pi_pos)).mpr fun i ↦ by
      rw [Real.norm_eq_abs]; exact abs_lt.mpr (mem_euclidBox.mp hu i)).trans_le (min_le_left _ _)
  obtain ⟨hu_nz, hu_log⟩ := hball (by simpa [dist_zero_right] using hu_norm)
  rw [Real.norm_of_nonneg (sq_nonneg ‖u‖)] at hu_log
  have hre := (Complex.abs_re_le_norm _).trans hu_log
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.div_ofNat_re, zero_mul, one_mul, zero_sub, neg_zero,
    sub_neg_eq_add] at hre
  have hre_bound : |(Complex.log (fourierTransformIntVec p u)).re +
      u ⬝ᵥ walkCovMatrix p *ᵥ u / 2| ≤ u ⬝ᵥ walkCovMatrix p *ᵥ u / 4 :=
    hre.trans (by linarith [hc_le u])
  have hre_le : (Complex.log (fourierTransformIntVec p u)).re ≤
      -(u ⬝ᵥ walkCovMatrix p *ᵥ u) / 4 := by linarith [(abs_le.mp hre_bound).2]
  rw [show ‖fourierTransformIntVec p u‖ = Real.exp (Complex.log (fourierTransformIntVec p u)).re by
    rw [Complex.log_re, Real.exp_log (norm_pos_iff.mpr hu_nz)]]
  exact Real.exp_le_exp.mpr hre_le
/-- For a genuinely full-dimensional walk with finite second moments, every nonzero vector `u` has
strictly positive covariance quadratic form `0 < u ⬝ᵥ walkCovMatrix p *ᵥ u`, and any Gaussian
envelope point `u ≠ 0` satisfies `‖fourierTransformIntVec p u‖ < 1`. -/
theorem norm_fourierTransformIntVec_lt_one_of_ne_zero {d : ℕ}
    {p : PMF (Fin d → ℤ)} (hp2 : HasFiniteSecondMoment p) (hdim : IsGenuinelyFullDimWalk p)
    {u : Fin d → ℝ} (hu : u ≠ 0)
    (henv : ‖fourierTransformIntVec p u‖ ≤ Real.exp (-(u ⬝ᵥ walkCovMatrix p *ᵥ u) / 4)) :
    0 < u ⬝ᵥ walkCovMatrix p *ᵥ u ∧ ‖fourierTransformIntVec p u‖ < 1 := by
  have hq : 0 < u ⬝ᵥ walkCovMatrix p *ᵥ u :=
    (posDef_walkCovMatrix hp2 hdim).dotProduct_mulVec_pos hu
  exact ⟨hq, henv.trans_lt (Real.exp_zero ▸ Real.exp_lt_exp.mpr (by linarith))⟩
end Papers.arxiv_2507_00399
end
end
