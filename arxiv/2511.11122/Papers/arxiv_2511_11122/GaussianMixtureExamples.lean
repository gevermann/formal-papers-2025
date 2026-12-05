module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Huang, Dante Kalise, Hicham
   Kouhkouh, "Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
   Rates", arXiv:2511.11122, https://arxiv.org/abs/2511.11122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2511_11122.ClusteringExamples
public import Papers.arxiv_2511_11122.Defs
public import Papers.arxiv_2511_11122.OptimizationExamples
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2511_11122.OptimizationConnections
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.PosDef

/-! # Gaussian Mixture Negative Log-Likelihood Examples
Formalization of Section 5.4 Example 10 (`main.tex:1821-1844`) of Huang, Kalise, and Kouhkouh
(`arXiv:2511.11122`, standard Lean axioms): multivariate Gaussian mixture negative
log-likelihood (`gmmNllObj`), covariance-collapse singularity, local quadratic growth under
positive-definite Hessian, and the concrete `1D` two-mean mixture witness (`gmmTwoMeanNllObj`).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open Real (exp log sqrt exp_pos exp_le_exp exp_zero exp_neg exp_nat_mul log_le_log log_exp
  log_mul add_one_le_exp sq_sqrt sqrt_sq sqrt_pos sqrt_nonneg)
open scoped Topology NNReal ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2511_11122

/-! ### Shared Helpers: Euclidean Coordinates and Line Convexity -/
section SharedHelpers
private abbrev ES (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev mkE {m : ℕ} (v : Fin m → ℝ) : ES m := (WithLp.equiv 2 (Fin m → ℝ)).symm v
private abbrev e1 (t : ℝ) : ES 1 := mkE ![t]
private abbrev e2 (x y : ℝ) : ES 2 := mkE ![x, y]
private lemma euclid2_norm_sq (x : ES 2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
private lemma abs_coord_le_norm_fin {m : ℕ} (x : ES m) (i : Fin m) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
private lemma le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (Real.le_sqrt_of_sq_le h).trans_eq (sqrt_sq hb)
private lemma continuous_euclid_coord {m : ℕ} (i : Fin m) : Continuous (fun x : ES m ↦ x i) :=
  (EuclideanSpace.proj i).continuous
private lemma line_mem_closedBall {m : ℕ} {x₀ x y : ES m} {r t : ℝ} (hx : x ∈ closedBall x₀ r)
    (hy : y ∈ closedBall x₀ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ‖x + t • (y - x) - x₀‖ ≤ r := by
  rw [show x + t • (y - x) = (1 - t) • x + t • y by module, ← dist_eq_norm]
  exact mem_closedBall.1 ((convex_closedBall x₀ r) hx hy (sub_nonneg.2 ht1) ht0 (by ring))
private lemma prob_sum_one {k : ℕ} (w : Fin k → ℝ) (hw : 0 < ∑ j, w j) :
    ∑ j, w j / ∑ m, w m = 1 := by rw [← Finset.sum_div]; exact div_self hw.ne'
private lemma strongConvexOn_subset {m : ℕ} {S T : Set (ES m)} {μ : ℝ} {f : ES m → ℝ}
    (hT : Convex ℝ T) (hTS : T ⊆ S) (hf : StrongConvexOn S μ f) : StrongConvexOn T μ f :=
  ⟨hT, fun _ hx _ hy _ _ ha hb hab ↦ hf.2 (hTS hx) (hTS hy) ha hb hab⟩
private lemma strongConvexOn_of_line_hasDeriv2 {m : ℕ} {C : Set (ES m)} (hC : Convex ℝ C) {μ : ℝ}
    {f : ES m → ℝ}
    (hfl : ∀ x ∈ C, ∀ y ∈ C, ∃ φ' φ'' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x))) (φ' t) t) ∧
      (∀ t : ℝ, HasDerivAt φ' (φ'' t) t) ∧ ∀ t ∈ Icc (0 : ℝ) 1, μ * ‖y - x‖ ^ 2 ≤ φ'' t) :
    StrongConvexOn C μ f := by
  refine ⟨hC, fun x _ y _ a b ha hb hab ↦ ?_⟩
  obtain ⟨φ', φ'', h1, h2, hge⟩ := hfl x ‹_› y ‹_›; set c := μ / 2 * ‖y - x‖ ^ 2
  let g : ℝ → ℝ := fun t ↦ f (x + t • (y - x)) - c * t ^ 2
  let g' : ℝ → ℝ := fun t ↦ φ' t - 2 * c * t
  have hg1 (t : ℝ) : HasDerivAt g (g' t) t := by
    convert (h1 t).fun_sub ((hasDerivAt_pow 2 t).const_mul c) using 1; simp [g']; ring
  have hg2 (t : ℝ) : HasDerivAt g' (φ'' t - 2 * c) t := by
    convert (h2 t).fun_sub ((hasDerivAt_id' t).const_mul (2 * c)) using 1; ring
  have heq : deriv g = g' := funext fun t ↦ (hg1 t).deriv
  have hcv := convexOn_of_deriv2_nonneg' (convex_Icc 0 1)
    (fun t _ ↦ (hg1 t).differentiableAt.differentiableWithinAt)
    (heq ▸ fun t _ ↦ (hg2 t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      change 0 ≤ deriv (deriv g) t; rw [heq, (hg2 t).deriv]
      linarith [hge t ht, show 2 * c = μ * ‖y - x‖ ^ 2 by dsimp only [c]; ring]
  have hle := hcv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ha hb hab
  have hc : x + b • (y - x) = a • x + b • y := by rw [show a = 1 - b by linarith]; module
  have h0 : g 0 = f x := by
    dsimp only [g]; rw [zero_smul, add_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
  have h1 : g 1 = f y - c := by dsimp only [g]; rw [one_smul, add_sub_cancel, one_pow, mul_one]
  have hm : g (a • 0 + b • 1) = f (a • x + b • y) - c * b ^ 2 := by
    dsimp only [g]; rw [smul_eq_mul, smul_eq_mul, mul_zero, mul_one, zero_add, hc]
  rw [hm, h0, h1] at hle; dsimp only; rw [norm_sub_rev x y]
  simp only [smul_eq_mul] at hle ⊢
  linarith [hle, show a * b * (μ / 2 * ‖y - x‖ ^ 2) = b * c - c * b ^ 2 by
    dsimp only [c]; rw [show a = 1 - b by linarith]; ring]
private lemma quadBounds_of_strongConvexOn_crit {m : ℕ} {C : Set (ES m)} {μ L : ℝ} {f : ES m → ℝ}
    (hlo : StrongConvexOn C μ f) (hhi : StrongConvexOn C (-L) (-f)) {x₀ y : ES m} (hx₀ : x₀ ∈ C)
    (hy : y ∈ C) (hdx : DifferentiableAt ℝ f x₀) (hgrad : gradient f x₀ = 0) :
    (μ / 2) * ‖y - x₀‖ ^ 2 ≤ f y - f x₀ ∧ f y - f x₀ ≤ (L / 2) * ‖y - x₀‖ ^ 2 := by
  have hl := quad_lower_bound_of_strongConvexOn hlo hx₀ hy hdx
  have hu := quad_lower_bound_of_strongConvexOn hhi hx₀ hy hdx.neg
  have hg : gradient (-f) x₀ = 0 := by
    rw [gradient, hdx.hasFDerivAt.neg.fderiv, map_neg]; simpa [gradient] using hgrad
  rw [hgrad, inner_zero_left, add_zero] at hl; rw [hg, inner_zero_left, add_zero] at hu
  simp only [Pi.neg_apply] at hu; exact ⟨by linarith, by linarith⟩
private lemma strongConvexOn_const_add_mul' {m : ℕ} {S : Set (ES m)} {f : ES m → ℝ} {μ : ℝ}
    (c : ℝ) (hc : 0 ≤ c) (C₀ : ℝ) (hf : StrongConvexOn S μ f) :
    StrongConvexOn S (c * μ) (fun x ↦ C₀ + c * f x) :=
  ⟨hf.1, fun x hx y hy a b ha hb hab ↦ by
    have h1 := hf.2 hx hy ha hb hab; dsimp only at h1 ⊢; simp only [smul_eq_mul] at h1 ⊢
    nlinarith [show a * C₀ + b * C₀ = C₀ by linear_combination C₀ * hab]⟩
private lemma eq_of_isMinOn_strongConvexOn {m : ℕ} {C : Set (ES m)} {μ : ℝ} (hμ : 0 < μ)
    {f : ES m → ℝ} (hf : StrongConvexOn C μ f) {x₀ y : ES m} (hx₀ : x₀ ∈ C)
    (hmin : IsMinOn f C x₀) (hy : y ∈ C) (hle : f y ≤ f x₀) : y = x₀ := by
  by_contra hne; have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hmid := hf.2 hy hx₀ hh hh (by norm_num)
  have hm : f x₀ ≤ _ := hmin (hf.1 hy hx₀ hh hh (by norm_num))
  dsimp only at hmid; simp only [smul_eq_mul] at hmid
  linarith [mul_pos hμ (sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne)))]
private lemma gradient_eq_zero_of_isMin {m : ℕ} {f : ES m → ℝ} {x₀ : ES m}
    (hdx : DifferentiableAt ℝ f x₀) (hmin : ∀ x, f x₀ ≤ f x) : gradient f x₀ = 0 :=
  (InnerProductSpace.toDual ℝ (ES m)).injective (by
    simpa using IsLocalMin.hasFDerivAt_eq_zero (Eventually.of_forall hmin)
      hdx.hasGradientAt.hasFDerivAt)
private lemma hasDerivAt_neg_inv_logSumExp {β : ℝ} (hβ : β ≠ 0) (a₁ b₁ a₂ b₂ : ℝ) :
    HasDerivAt (fun t ↦ -β⁻¹ * log (exp (-β * (a₁ + t * b₁) ^ 2) + exp (-β * (a₂ + t * b₂) ^ 2)))
      (2 * (a₁ * b₁ * exp (-β * a₁ ^ 2) + a₂ * b₂ * exp (-β * a₂ ^ 2)) /
        (exp (-β * a₁ ^ 2) + exp (-β * a₂ ^ 2))) 0 := by
  have hd (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ exp (-β * (a + t * b) ^ 2))
      (-2 * β * a * b * exp (-β * a ^ 2)) 0 := by
    convert ((((hasDerivAt_const 0 a).fun_add ((hasDerivAt_id' 0).mul_const b)).fun_pow 2
      ).const_mul (-β)).exp using 1; simp only [zero_mul, add_zero, one_mul]; ring
  convert (((hd a₁ b₁).fun_add (hd a₂ b₂)).log (by positivity)).const_mul (-β⁻¹) using 1
  simp only [zero_mul, add_zero]; field_simp; ring
private lemma exists_perm_infDist {k m : ℕ} (act : Equiv.Perm (Fin k) → ES m → ES m)
    (x xStar : ES m) : ∃ σ : Equiv.Perm (Fin k),
      infDist x {y | ∃ τ : Equiv.Perm (Fin k), y = act τ xStar} = ‖x - act σ xStar‖ := by
  let S : Finset (ES m) := Finset.univ.image fun τ : Equiv.Perm (Fin k) ↦ act τ xStar
  obtain ⟨y, hy, hd⟩ := S.finite_toSet.isClosed.exists_infDist_eq_dist
    ⟨act 1 xStar, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩ x
  rw [Finset.mem_coe, Finset.mem_image] at hy; obtain ⟨σ, _, rfl⟩ := hy
  exact ⟨σ, by rw [show {y | ∃ τ : Equiv.Perm (Fin k), y = act τ xStar} = (S : Set (ES m)) by
    ext y; simp [S, eq_comm], hd, dist_eq_norm]⟩
end SharedHelpers

/-! ### 5. Example 10: Gaussian Mixture Models and the EM Objective -/
section GaussianMixtures

/-- Multivariate Gaussian density `φ(a; μ, cov)` on `ℝᵈ` from `TauCeti`. -/
def gaussianDensity {d : ℕ} (a μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal μ cov a
lemma gaussianDensity_def {d : ℕ} : (gaussianDensity (d := d)) =
    fun a μ cov ↦ TauCeti.Probability.multivariateGaussianPDFReal μ cov a := by rfl
@[simp, grind =] lemma gaussianDensity_apply {d : ℕ} (a μ : EuclideanSpace ℝ (Fin d))
    (cov : Matrix (Fin d) (Fin d) ℝ) :
    gaussianDensity a μ cov = TauCeti.Probability.multivariateGaussianPDFReal μ cov a := by rfl
/-- Positivity of the Gaussian density for positive-definite covariance `cov`. -/
theorem gaussianDensity_pos {d : ℕ} {a μ : EuclideanSpace ℝ (Fin d)}
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : cov.PosDef) : 0 < gaussianDensity a μ cov :=
  TauCeti.Probability.multivariateGaussianPDFReal_pos hcov.det_pos μ a
/-- Closed-form expression of `gaussianDensity` for `0 < cov.det` using `(√cov.det)⁻¹`. -/
theorem gaussianDensity_eq {d : ℕ} {a μ : EuclideanSpace ℝ (Fin d)}
    {cov : Matrix (Fin d) (Fin d) ℝ} (hcov : 0 < cov.det) :
    gaussianDensity a μ cov = (2 * Real.pi) ^ (-(d : ℝ) / 2) * (√cov.det)⁻¹ *
      Real.exp (-inner ℝ (a - μ) (cov⁻¹.toEuclideanLin (a - μ)) / 2) := by
  rw [gaussianDensity_apply, TauCeti.Probability.multivariateGaussianPDFReal_def,
    Fintype.card_fin, Real.sqrt_eq_rpow, ← Real.rpow_neg hcov.le]; ring_nf
/-- Number of upper-triangular entries of a symmetric `d × d` matrix. -/
@[reducible, expose] def gmmSymDim (d : ℕ) : ℕ :=
  Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2}
lemma gmmSymDim_def : gmmSymDim = fun d ↦ Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} := by rfl
@[simp, grind =] lemma gmmSymDim_apply (d : ℕ) :
    gmmSymDim d = Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} := by rfl
/-- Ambient Euclidean dimension `(k - 1) + (k * d + k * gmmSymDim d)` for `k`-component
`d`-dimensional Gaussian mixture parameters. -/
@[reducible, expose] def gmmDim (k d : ℕ) : ℕ := (k - 1) + (k * d + k * gmmSymDim d)
lemma gmmDim_def : gmmDim = fun k d ↦ (k - 1) + (k * d + k * gmmSymDim d) := by rfl
@[simp, grind =] lemma gmmDim_apply (k d : ℕ) :
    gmmDim k d = (k - 1) + (k * d + k * gmmSymDim d) := by rfl
/-- Linear index into upper-triangular entries `{p : Fin d × Fin d // p.1 ≤ p.2}`. -/
def gmmSymIdx {d : ℕ} (r s : Fin d) : Fin (gmmSymDim d) := Fintype.equivFin
  {p : Fin d × Fin d // p.1 ≤ p.2} (if h : r ≤ s then ⟨(r, s), h⟩ else ⟨(s, r), (not_le.1 h).le⟩)
lemma gmmSymIdx_def {d : ℕ} : (gmmSymIdx (d := d)) = fun r s ↦ Fintype.equivFin
    {p : Fin d × Fin d // p.1 ≤ p.2}
    (if h : r ≤ s then ⟨(r, s), h⟩ else ⟨(s, r), (not_le.1 h).le⟩) := by rfl
@[simp, grind =] lemma gmmSymIdx_apply {d : ℕ} (r s : Fin d) : gmmSymIdx r s = Fintype.equivFin
    {p : Fin d × Fin d // p.1 ≤ p.2}
    (if h : r ≤ s then ⟨(r, s), h⟩ else ⟨(s, r), (not_le.1 h).le⟩) := by rfl
private lemma gmmSymIdx_comm {d : ℕ} (r s : Fin d) : gmmSymIdx r s = gmmSymIdx s r := by
  rcases lt_trichotomy r s with h | rfl | h
  · simp [gmmSymIdx_apply, h.le, h.not_ge]
  · rfl
  · simp [gmmSymIdx_apply, h.le, h.not_ge]
private lemma gmmSymIdx_symm_eq {d : ℕ} (i : Fin (gmmSymDim d)) :
    let q := (Fintype.equivFin {p : Fin d × Fin d // p.1 ≤ p.2}).symm i
    gmmSymIdx q.1.1 q.1.2 = i := by
  intro q; rw [gmmSymIdx_apply, dite_eq_left q.2, Subtype.coe_eta, Equiv.apply_symm_apply]
private lemma sum_pred_fin_eq {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) :
    ∑ m : Fin (k - 1), f ⟨m.1, lt_of_lt_of_le m.2 (Nat.sub_le k 1)⟩ =
      ∑ j ∈ Finset.univ.erase ⟨k - 1, Nat.sub_lt hk one_pos⟩, f j :=
  Finset.sum_bij (fun m _ ↦ ⟨m.1, lt_of_lt_of_le m.2 (Nat.sub_le k 1)⟩)
    (fun m _ ↦ Finset.mem_erase.2 ⟨Fin.ne_of_val_ne m.2.ne, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ⟨⟨j.1, Nat.lt_of_le_of_ne
      (Nat.le_pred_of_lt j.2) fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h)⟩,
      Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
/-- Unpack the `k` mixture weights (`∑ j, w j = 1`) from `θ : ℝ^(gmmDim k d)`. -/
def gmmWeights {k d : ℕ} (_hk : 0 < k) (θ : EuclideanSpace ℝ (Fin (gmmDim k d)))
    (j : Fin k) : ℝ := if h : j.1 < k - 1 then θ (finSumFinEquiv (Sum.inl ⟨j.1, h⟩))
  else 1 - ∑ m : Fin (k - 1), θ (finSumFinEquiv (Sum.inl m))
lemma gmmWeights_def {k d : ℕ} (hk : 0 < k) : (gmmWeights (d := d) hk) = fun θ j ↦
    if h : j.1 < k - 1 then θ (finSumFinEquiv (Sum.inl ⟨j.1, h⟩))
    else 1 - ∑ m : Fin (k - 1), θ (finSumFinEquiv (Sum.inl m)) := by rfl
@[simp, grind =] lemma gmmWeights_apply {k d : ℕ} (hk : 0 < k)
    (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) (j : Fin k) : gmmWeights hk θ j =
    if h : j.1 < k - 1 then θ (finSumFinEquiv (Sum.inl ⟨j.1, h⟩))
    else 1 - ∑ m : Fin (k - 1), θ (finSumFinEquiv (Sum.inl m)) := by rfl
/-- Unpack the `j`-th component mean `μ_j ∈ ℝᵈ` from `θ : ℝ^(gmmDim k d)`. -/
def gmmMeans {k d : ℕ} (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) (j : Fin k) :
    EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm fun r ↦
  θ (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl (finProdFinEquiv (j, r))))))
lemma gmmMeans_def {k d : ℕ} : (gmmMeans (k := k) (d := d)) = fun θ j ↦
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun r ↦
      θ (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl (finProdFinEquiv (j, r)))))) := by rfl
@[simp, grind =] lemma gmmMeans_apply {k d : ℕ} (θ : EuclideanSpace ℝ (Fin (gmmDim k d)))
    (j : Fin k) (r : Fin d) : gmmMeans θ j r =
    θ (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl (finProdFinEquiv (j, r)))))) := by rfl
/-- Unpack the `j`-th symmetric covariance matrix `Σ_j` from `θ : ℝ^(gmmDim k d)`. -/
def gmmCovs {k d : ℕ} (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) (j : Fin k) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r s ↦
  θ (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr (finProdFinEquiv (j, gmmSymIdx r s))))))
lemma gmmCovs_def {k d : ℕ} : (gmmCovs (k := k) (d := d)) = fun θ j ↦ Matrix.of fun r s ↦
    θ (finSumFinEquiv (Sum.inr (finSumFinEquiv
      (Sum.inr (finProdFinEquiv (j, gmmSymIdx r s)))))) := by rfl
@[simp, grind =] lemma gmmCovs_apply {k d : ℕ} (θ : EuclideanSpace ℝ (Fin (gmmDim k d)))
    (j : Fin k) (r s : Fin d) : gmmCovs θ j r s = θ (finSumFinEquiv
      (Sum.inr (finSumFinEquiv (Sum.inr (finProdFinEquiv (j, gmmSymIdx r s)))))) := by rfl
/-- Pack `(w, μ, cov)` into `EuclideanSpace ℝ (Fin (gmmDim k d))`. -/
def packGmmVec {k d : ℕ} (_hk : 0 < k) (w : Fin k → ℝ)
    (μ : Fin k → EuclideanSpace ℝ (Fin d)) (cov : Fin k → Matrix (Fin d) (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin (gmmDim k d)) := (WithLp.equiv 2 (Fin (gmmDim k d) → ℝ)).symm
  fun idx ↦ Sum.elim (fun m ↦ w ⟨m.1, lt_of_lt_of_le m.2 (Nat.sub_le k 1)⟩)
    (fun idx2 ↦ Sum.elim (fun p ↦ μ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      (fun p ↦
        let q := (Fintype.equivFin {q : Fin d × Fin d // q.1 ≤ q.2}).symm
          (finProdFinEquiv.symm p).2
        cov (finProdFinEquiv.symm p).1 q.1.1 q.1.2)
      (finSumFinEquiv.symm idx2)) (finSumFinEquiv.symm idx)
lemma packGmmVec_def {k d : ℕ} (hk : 0 < k) : (packGmmVec (d := d) hk) = fun w μ cov ↦
    (WithLp.equiv 2 (Fin (gmmDim k d) → ℝ)).symm fun idx ↦ Sum.elim
      (fun m ↦ w ⟨m.1, lt_of_lt_of_le m.2 (Nat.sub_le k 1)⟩)
      (fun idx2 ↦ Sum.elim (fun p ↦ μ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
        (fun p ↦
          let q := (Fintype.equivFin {q : Fin d × Fin d // q.1 ≤ q.2}).symm
            (finProdFinEquiv.symm p).2
          cov (finProdFinEquiv.symm p).1 q.1.1 q.1.2)
        (finSumFinEquiv.symm idx2)) (finSumFinEquiv.symm idx) := by rfl
@[simp, grind =] lemma packGmmVec_apply {k d : ℕ} (hk : 0 < k) (w : Fin k → ℝ)
    (μ : Fin k → EuclideanSpace ℝ (Fin d)) (cov : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (idx : Fin (gmmDim k d)) : packGmmVec hk w μ cov idx = Sum.elim
      (fun m ↦ w ⟨m.1, lt_of_lt_of_le m.2 (Nat.sub_le k 1)⟩)
      (fun idx2 ↦ Sum.elim (fun p ↦ μ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
        (fun p ↦
          let q := (Fintype.equivFin {q : Fin d × Fin d // q.1 ≤ q.2}).symm
            (finProdFinEquiv.symm p).2
          cov (finProdFinEquiv.symm p).1 q.1.1 q.1.2)
        (finSumFinEquiv.symm idx2)) (finSumFinEquiv.symm idx) := by rfl
private abbrev gmmCovIdx {k d : ℕ} (j : Fin k) (q : Fin (gmmSymDim d)) : Fin (gmmDim k d) :=
  finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr (finProdFinEquiv (j, q)))))
private lemma gmmCovs_isHermitian {k d : ℕ} (θ : EuclideanSpace ℝ (Fin (gmmDim k d)))
    (j : Fin k) : (gmmCovs θ j).IsHermitian := by
  ext r s; simp only [Matrix.conjTranspose_apply, gmmCovs_apply, star_trivial, gmmSymIdx_comm r s]
private lemma sum_gmmWeights {k d : ℕ} (hk : 0 < k) (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) :
    ∑ j : Fin k, gmmWeights hk θ j = 1 := by
  let jL : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
  rw [← Finset.add_sum_erase Finset.univ (gmmWeights hk θ) (Finset.mem_univ jL),
    show gmmWeights hk θ jL = 1 - ∑ m : Fin (k - 1), θ (finSumFinEquiv (Sum.inl m)) by
      simp [gmmWeights_apply, jL], ← sum_pred_fin_eq hk]
  rw [Finset.sum_congr rfl fun m _ ↦ show gmmWeights hk θ ⟨m.1, _⟩ =
    θ (finSumFinEquiv (Sum.inl m)) by simp [gmmWeights_apply, m.2]]; ring
private lemma gmmWeights_packGmmVec {k d : ℕ} (hk : 0 < k) {w : Fin k → ℝ}
    (hw : ∑ j : Fin k, w j = 1) (μ : Fin k → EuclideanSpace ℝ (Fin d))
    (cov : Fin k → Matrix (Fin d) (Fin d) ℝ) (j : Fin k) :
    gmmWeights hk (packGmmVec hk w μ cov) j = w j := by
  rw [gmmWeights_apply]; split_ifs with h
  · simp only [packGmmVec_apply, Equiv.symm_apply_apply, Sum.elim_inl]
  · simp_rw [packGmmVec_apply, Equiv.symm_apply_apply, Sum.elim_inl]; rw [sum_pred_fin_eq hk]
    have hadd := Finset.add_sum_erase Finset.univ w (Finset.mem_univ ⟨k - 1, Nat.sub_lt hk one_pos⟩)
    rw [show j = ⟨k - 1, Nat.sub_lt hk one_pos⟩ from
      Fin.ext (Nat.le_antisymm (Nat.le_pred_of_lt j.2) (not_lt.1 h))]; linarith
private lemma gmmMeans_packGmmVec {k d : ℕ} (hk : 0 < k) (w : Fin k → ℝ)
    (μ : Fin k → EuclideanSpace ℝ (Fin d)) (cov : Fin k → Matrix (Fin d) (Fin d) ℝ) (j : Fin k) :
    gmmMeans (packGmmVec hk w μ cov) j = μ j := by
  ext r; simp only [gmmMeans_apply, packGmmVec_apply, Equiv.symm_apply_apply, Sum.elim_inr,
    Sum.elim_inl]
private lemma gmmCovs_packGmmVec {k d : ℕ} (hk : 0 < k) (w : Fin k → ℝ)
    (μ : Fin k → EuclideanSpace ℝ (Fin d)) {cov : Fin k → Matrix (Fin d) (Fin d) ℝ}
    (hcov : ∀ j, (cov j).IsHermitian) (j : Fin k) :
    gmmCovs (packGmmVec hk w μ cov) j = cov j := by
  ext r s; simp only [gmmCovs_apply, packGmmVec_apply, Equiv.symm_apply_apply, Sum.elim_inr,
    gmmSymIdx_apply]; by_cases hrs : r ≤ s <;> simp [hrs,
    show cov j s r = cov j r s from congrFun (congrFun (hcov j).eq r) s]
private lemma packGmmVec_unpack {k d : ℕ} (hk : 0 < k) (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) :
    packGmmVec hk (gmmWeights hk θ) (gmmMeans θ) (gmmCovs θ) = θ := by
  ext idx; rw [packGmmVec_apply]
  rcases h1 : finSumFinEquiv.symm idx with m | idx2
  · simp only [Sum.elim_inl, gmmWeights_apply, m.2, ↓reduceDIte]
    exact congrArg θ (by rw [finSumFinEquiv.eq_symm_apply.1 h1.symm])
  · simp only [Sum.elim_inr]; rcases h2 : finSumFinEquiv.symm idx2 with p | p
    · simp only [Sum.elim_inl, gmmMeans_apply]
      exact congrArg θ (by
        rw [Prod.mk.eta, Equiv.apply_symm_apply, finSumFinEquiv.eq_symm_apply.1 h2.symm,
          finSumFinEquiv.eq_symm_apply.1 h1.symm])
    · simp only [Sum.elim_inr, gmmCovs_apply, gmmSymIdx_symm_eq]
      exact congrArg θ (by
        rw [Prod.mk.eta, Equiv.apply_symm_apply, finSumFinEquiv.eq_symm_apply.1 h2.symm,
          finSumFinEquiv.eq_symm_apply.1 h1.symm])
/-- Permute the `k` Gaussian mixture components of `θ` by `σ : Equiv.Perm (Fin k)`. -/
def permGmmVec {k d : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k))
    (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) : EuclideanSpace ℝ (Fin (gmmDim k d)) :=
  packGmmVec hk (fun j ↦ gmmWeights hk θ (σ j)) (fun j ↦ gmmMeans θ (σ j))
    (fun j ↦ gmmCovs θ (σ j))
lemma permGmmVec_def {k d : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k)) :
    (permGmmVec (d := d) hk σ) = fun θ ↦ packGmmVec hk (fun j ↦ gmmWeights hk θ (σ j))
      (fun j ↦ gmmMeans θ (σ j)) (fun j ↦ gmmCovs θ (σ j)) := by rfl
@[simp, grind =] lemma permGmmVec_apply {k d : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k))
    (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) (idx : Fin (gmmDim k d)) :
    permGmmVec hk σ θ idx = packGmmVec hk (fun j ↦ gmmWeights hk θ (σ j))
      (fun j ↦ gmmMeans θ (σ j)) (fun j ↦ gmmCovs θ (σ j)) idx := by rfl
private lemma gmmWeights_permGmmVec {k d : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k))
    (θ : ES (gmmDim k d)) (j : Fin k) :
    gmmWeights hk (permGmmVec hk σ θ) j = gmmWeights hk θ (σ j) :=
  (gmmWeights_packGmmVec hk ((Equiv.sum_comp σ (gmmWeights hk θ)).trans (sum_gmmWeights hk θ))
    _ _ j)
private lemma gmmMeans_permGmmVec {k d : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k))
    (θ : ES (gmmDim k d)) (j : Fin k) : gmmMeans (permGmmVec hk σ θ) j = gmmMeans θ (σ j) :=
  gmmMeans_packGmmVec hk ..
private lemma gmmCovs_permGmmVec {k d : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k))
    (θ : ES (gmmDim k d)) (j : Fin k) : gmmCovs (permGmmVec hk σ θ) j = gmmCovs θ (σ j) :=
  gmmCovs_packGmmVec hk _ _ (fun j' ↦ gmmCovs_isHermitian θ (σ j')) j
private lemma permGmmVec_symm {k d : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k))
    (θ : ES (gmmDim k d)) : permGmmVec hk σ⁻¹ (permGmmVec hk σ θ) = θ := by
  rw [permGmmVec_def]; dsimp only
  simp_rw [gmmWeights_permGmmVec, gmmMeans_permGmmVec, gmmCovs_permGmmVec]
  simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]; exact packGmmVec_unpack hk θ
private lemma norm_sq_gmm_decomp {k d : ℕ} (θ : ES (gmmDim k d)) : ‖θ‖ ^ 2 =
    (∑ m : Fin (k - 1), θ (finSumFinEquiv (Sum.inl m)) ^ 2) + (∑ j : Fin k, ‖gmmMeans θ j‖ ^ 2) +
      ∑ j : Fin k, ∑ q : Fin (gmmSymDim d), θ (gmmCovIdx j q) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type,
    ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, add_assoc]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ (EuclideanSpace.real_norm_sq_eq (gmmMeans θ j)).symm
private lemma norm_permGmmVec_sub_le {k d : ℕ} (hk : 0 < k) (σ : Equiv.Perm (Fin k))
    (θ₁ θ₂ : ES (gmmDim k d)) :
    ‖permGmmVec hk σ θ₁ - permGmmVec hk σ θ₂‖ ≤ √(k : ℝ) * ‖θ₁ - θ₂‖ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk; have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let dw : Fin k → ℝ := fun j ↦ gmmWeights hk θ₁ j - gmmWeights hk θ₂ j
  let jL : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
  let u := permGmmVec hk σ θ₁ - permGmmVec hk σ θ₂; let dθ := θ₁ - θ₂
  have hw_sq : ∑ m : Fin (k - 1), u (finSumFinEquiv (Sum.inl m)) ^ 2 ≤
      (k : ℝ) * ∑ m : Fin (k - 1), dθ (finSumFinEquiv (Sum.inl m)) ^ 2 := by
    simp_rw [show ∀ m : Fin (k - 1), u (finSumFinEquiv (Sum.inl m)) =
      dw (σ ⟨m.1, lt_of_lt_of_le m.2 (Nat.sub_le k 1)⟩) from fun m ↦ by simp [u, dw],
      sum_pred_fin_eq hk fun j ↦ dw (σ j) ^ 2]
    have hsub := (Finset.sum_le_sum_of_subset_of_nonneg (f := fun j : Fin k ↦ dw (σ j) ^ 2)
      (Finset.erase_subset jL Finset.univ) fun _ _ _ ↦ sq_nonneg _).trans_eq
      (Equiv.sum_comp σ fun j ↦ dw j ^ 2)
    have hsplit : ∑ j : Fin k, dw j ^ 2 = (∑ m : Fin (k - 1), dθ (finSumFinEquiv (Sum.inl m)) ^ 2) +
        (∑ m : Fin (k - 1), dθ (finSumFinEquiv (Sum.inl m))) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ dw j ^ 2) (Finset.mem_univ jL), add_comm,
        ← sum_pred_fin_eq hk, ← neg_sq (∑ m, _)]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ by
        simp only [dw, dθ, gmmWeights_apply, m.2, ↓reduceDIte, PiLp.sub_apply])
        (congrArg (· ^ 2) (by
        simp only [dw, dθ, gmmWeights_apply, jL, lt_self_iff_false, ↓reduceDIte, PiLp.sub_apply,
          Finset.sum_sub_distrib]; ring))
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun m : Fin (k - 1) ↦ dθ (finSumFinEquiv (Sum.inl m)))
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    have hcast : (1 : ℝ) + ((k - 1 : ℕ) : ℝ) = k := by rw [Nat.cast_sub hk, Nat.cast_one]; ring
    refine hsub.trans ?_; rw [hsplit, ← hcast, add_mul, one_mul]; linarith
  have hm_sq : ∑ j : Fin k, ‖gmmMeans u j‖ ^ 2 = ∑ j : Fin k, ‖gmmMeans dθ j‖ ^ 2 := by
    have hms (a b : ES (gmmDim k d)) j : gmmMeans (a - b) j = gmmMeans a j - gmmMeans b j := by
      ext r; rfl
    dsimp only [u, dθ]; simp_rw [hms, gmmMeans_permGmmVec]
    exact Equiv.sum_comp σ fun j ↦ ‖gmmMeans θ₁ j - gmmMeans θ₂ j‖ ^ 2
  have hc_sq : ∑ j : Fin k, ∑ q : Fin (gmmSymDim d), u (gmmCovIdx j q) ^ 2 =
      ∑ j : Fin k, ∑ q : Fin (gmmSymDim d), dθ (gmmCovIdx j q) ^ 2 := by
    simp_rw [show ∀ j q, u (gmmCovIdx j q) = dθ (gmmCovIdx (σ j) q) from fun j q ↦ by
      simp only [u, dθ, gmmCovIdx, PiLp.sub_apply, permGmmVec_apply, packGmmVec_apply,
        Equiv.symm_apply_apply, Sum.elim_inr, gmmCovs_apply, gmmSymIdx_symm_eq]]
    exact Equiv.sum_comp σ fun j ↦ ∑ q : Fin (gmmSymDim d), dθ (gmmCovIdx j q) ^ 2
  have htot : ‖u‖ ^ 2 ≤ (k : ℝ) * ‖dθ‖ ^ 2 := by
    rw [norm_sq_gmm_decomp u, norm_sq_gmm_decomp dθ, hm_sq, hc_sq]
    have hm1 := mul_le_mul_of_nonneg_right h1k
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ ∑ j : Fin k, ‖gmmMeans dθ j‖ ^ 2)
    have hc1 := mul_le_mul_of_nonneg_right h1k (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ ∑ j, ∑ q, dθ (gmmCovIdx j q) ^ 2)
    linarith
  exact le_of_sq_le_sq (by positivity) (by rwa [mul_pow, Real.sq_sqrt hk_pos.le])
/-- Permutation orbit of a GMM parameter vector `θ ∈ ℝ^(gmmDim k d)`. -/
def gmmOrbit {k d : ℕ} (hk : 0 < k) (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) :
    Set (EuclideanSpace ℝ (Fin (gmmDim k d))) :=
  {φ | ∃ σ : Equiv.Perm (Fin k), φ = permGmmVec hk σ θ}
lemma gmmOrbit_def {k d : ℕ} (hk : 0 < k) (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) :
    gmmOrbit hk θ = {φ | ∃ σ : Equiv.Perm (Fin k), φ = permGmmVec hk σ θ} := by rfl
@[simp, grind =] lemma mem_gmmOrbit_iff {k d : ℕ} {hk : 0 < k}
    {θ φ : EuclideanSpace ℝ (Fin (gmmDim k d))} :
    φ ∈ gmmOrbit hk θ ↔ ∃ σ : Equiv.Perm (Fin k), φ = permGmmVec hk σ θ := by exact Iff.rfl
private lemma gmmOrbit_perm_ball_mem {k d : ℕ} (hk : 0 < k) {θ θStar : ES (gmmDim k d)} {r₀ : ℝ}
    (hθ : infDist θ (gmmOrbit hk θStar) ≤ r₀ / √(k : ℝ)) :
    ∃ σ : Equiv.Perm (Fin k), infDist θ (gmmOrbit hk θStar) = ‖θ - permGmmVec hk σ θStar‖ ∧
      permGmmVec hk σ⁻¹ θ ∈ closedBall θStar r₀ ∧
      infDist θ (gmmOrbit hk θStar) ≤ √(k : ℝ) * ‖permGmmVec hk σ⁻¹ θ - θStar‖ := by
  have hsqrt : 0 < √(k : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hk)
  obtain ⟨σ, hdist⟩ := exists_perm_infDist (permGmmVec hk) θ θStar; rw [← gmmOrbit_def] at hdist
  have hφ : ‖permGmmVec hk σ⁻¹ θ - θStar‖ ≤ r₀ :=
    ((permGmmVec_symm hk σ θStar ▸ norm_permGmmVec_sub_le hk σ⁻¹ θ (permGmmVec hk σ θStar)).trans
      (hdist ▸ mul_le_mul_of_nonneg_left hθ hsqrt.le)).trans_eq (by field_simp [hsqrt.ne'])
  have h1 := permGmmVec_symm hk σ⁻¹ θ; rw [inv_inv] at h1
  refine ⟨σ, hdist, mem_closedBall.2 (by rwa [dist_eq_norm]), ?_⟩
  rw [hdist]; nth_rw 1 [← h1]; exact norm_permGmmVec_sub_le hk σ _ θStar
/-- Open valid-parameter domain for GMMs: positive weights and positive-definite covariances. -/
def IsValidGmmVec {k d : ℕ} (hk : 0 < k) (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) : Prop :=
  ∀ j : Fin k, 0 < gmmWeights hk θ j ∧ (gmmCovs θ j).PosDef
lemma isValidGmmVec_def {k d : ℕ} (hk : 0 < k) (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) :
    IsValidGmmVec hk θ = ∀ j : Fin k, 0 < gmmWeights hk θ j ∧ (gmmCovs θ j).PosDef := by rfl
@[simp, grind =] lemma isValidGmmVec_iff {k d : ℕ} {hk : 0 < k}
    {θ : EuclideanSpace ℝ (Fin (gmmDim k d))} :
    IsValidGmmVec hk θ ↔ ∀ j : Fin k, 0 < gmmWeights hk θ j ∧ (gmmCovs θ j).PosDef := Iff.rfl
/-- The valid GMM parameter domain `{θ | IsValidGmmVec hk θ}` is open in `ℝ^(gmmDim k d)`. -/
theorem isOpen_isValidGmmVec {k d : ℕ} (hk : 0 < k) :
    IsOpen {θ : EuclideanSpace ℝ (Fin (gmmDim k d)) | IsValidGmmVec hk θ} := by
  rw [show {θ : ES (gmmDim k d) | IsValidGmmVec hk θ} = ⋂ j : Fin k, {θ | 0 < gmmWeights hk θ j} ∩
      {θ | ∀ x : Fin d → ℝ, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ (gmmCovs θ j) *ᵥ x)} by
    ext θ; simp only [mem_ofPred_eq, isValidGmmVec_iff, mem_iInter, mem_inter_iff,
      RCLike.re_to_real]
    exact forall_congr' fun j ↦ and_congr Iff.rfl
      ⟨fun h _ hx ↦ (Matrix.posDef_iff_dotProduct_mulVec.1
      h).2 hx, fun h ↦ Matrix.posDef_iff_dotProduct_mulVec.2 ⟨gmmCovs_isHermitian θ j, h⟩⟩]
  refine isOpen_iInter_of_finite fun j ↦ IsOpen.inter (isOpen_lt continuous_const ?_)
    ((TauCeti.isOpen_setOfPred_re_dotProduct_pos (ι := Fin d) (𝕜 := ℝ)).preimage
      (continuous_matrix fun r s ↦ by simp only [gmmCovs_apply]; exact continuous_euclid_coord _))
  simp only [gmmWeights_def]; split_ifs
  · exact continuous_euclid_coord _
  · exact continuous_const.sub (continuous_finsetSum Finset.univ fun _ _ ↦
      continuous_euclid_coord _)
/-- Negative log-likelihood objective `-(1 / N) ∑ᵢ log (∑_j w_j φ(aᵢ; μ_j, Σ_j))`. -/
def gmmNllObj {N k d : ℕ} (hk : 0 < k) (_hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) : ℝ :=
  -(N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (∑ j : Fin k,
    gmmWeights hk θ j * gaussianDensity (a i) (gmmMeans θ j) (gmmCovs θ j))
lemma gmmNllObj_def {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) : gmmNllObj hk hN a = fun θ ↦ -(N : ℝ)⁻¹ *
    ∑ i : Fin N, Real.log (∑ j : Fin k,
      gmmWeights hk θ j * gaussianDensity (a i) (gmmMeans θ j) (gmmCovs θ j)) := by rfl
@[simp, grind =] lemma gmmNllObj_apply {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) :
    gmmNllObj hk hN a θ = -(N : ℝ)⁻¹ * ∑ i : Fin N, Real.log (∑ j : Fin k,
      gmmWeights hk θ j * gaussianDensity (a i) (gmmMeans θ j) (gmmCovs θ j)) := by rfl
/-- The Gaussian mixture negative log-likelihood is invariant under component permutations. -/
theorem gmmNllObj_perm {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin k))
    (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) :
    gmmNllObj hk hN a (permGmmVec hk σ θ) = gmmNllObj hk hN a θ := by
  simp only [gmmNllObj_apply, gmmWeights_permGmmVec, gmmMeans_permGmmVec, gmmCovs_permGmmVec]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ congrArg log (Equiv.sum_comp σ fun j ↦
    gmmWeights hk θ j * gaussianDensity (a i) (gmmMeans θ j) (gmmCovs θ j)))
/-- The Gaussian mixture negative log-likelihood is `C^∞` smooth on `{θ | IsValidGmmVec hk θ}`. -/
theorem gmmNllObj_contDiffOn {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    ContDiffOn ℝ ⊤ (gmmNllObj hk hN a) {θ | IsValidGmmVec hk θ} := by
  let V := ES (gmmDim k d)
  let cd (i) : ContDiff ℝ ⊤ (fun x : V ↦ x i) := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  let invE j r s (θ : V) :=
    (gmmCovs θ j).det⁻¹ * ((gmmCovs θ j).updateRow s (Pi.single r 1)).det
  let qE i j θ := exp (-(∑ r, (∑ s, invE j r s θ *
    (a i s - gmmMeans θ j s)) * (a i r - gmmMeans θ j r)) / 2)
  have hw j : ContDiff ℝ ⊤ (fun θ : V ↦ gmmWeights hk θ j) := by
    simp only [gmmWeights_def]; split_ifs <;>
      first | exact cd _ | exact contDiff_const.sub (ContDiff.sum fun _ _ ↦ cd _)
  have hc j r s : ContDiff ℝ ⊤ (fun θ : V ↦ gmmCovs θ j r s) := by
    simp_rw [gmmCovs_apply]; exact cd _
  have hm j r : ContDiff ℝ ⊤ (fun θ : V ↦ gmmMeans θ j r) := by simp_rw [gmmMeans_apply]; exact cd _
  have heq : ∀ θ ∈ {θ | IsValidGmmVec hk θ}, gmmNllObj hk hN a θ = -(N : ℝ)⁻¹ * ∑ i, log (∑ j,
      gmmWeights hk θ j * ((2 * Real.pi) ^ (-(d : ℝ) / 2) * (√(gmmCovs θ j).det)⁻¹ *
        qE i j θ)) := fun θ hθ ↦ by
    rw [gmmNllObj_apply]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ congrArg log
      (Finset.sum_congr rfl fun j _ ↦ ?_); rw [gaussianDensity_eq (hθ j).2.det_pos]; congr 2
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.inv_def, Ring.inverse_eq_inv]; congr 1
    simp only [neg_div, neg_inj]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [PiLp.toLp_apply, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct]
    simp only [smul_eq_mul, star_trivial, PiLp.sub_apply, Matrix.adjugate_apply, invE]
    rw [Finset.mul_sum]; exact congrArg (· * _) (Finset.sum_congr rfl fun s _ ↦ by ring)
  intro θ₀ hθ₀
  have hinv j r s : ContDiffAt ℝ ⊤ (invE j r s) θ₀ :=
    ((ContDiff.matrix_det (hc j)).contDiffAt.inv (hθ₀ j).2.det_pos.ne').mul
      (ContDiff.matrix_det fun r' s' ↦ by simp only [Matrix.updateRow_apply]; split_ifs <;>
        first | exact contDiff_const | exact hc j r' s').contDiffAt
  have hpos i : 0 < ∑ j : Fin k, gmmWeights hk θ₀ j * ((2 * Real.pi) ^ (-(d : ℝ) / 2) *
      (√(gmmCovs θ₀ j).det)⁻¹ * qE i j θ₀) := Finset.sum_pos (fun j _ ↦ mul_pos (hθ₀ j).1
    (mul_pos (mul_pos (by positivity) (inv_pos.2 (sqrt_pos.2 (hθ₀ j).2.det_pos))) (exp_pos _)))
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  exact (contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ ContDiffAt.log (ContDiffAt.sum fun j _ ↦
    (hw j).contDiffAt.mul ((contDiffAt_const.mul (((ContDiff.matrix_det (hc j)).contDiffAt.sqrt
      (hθ₀ j).2.det_pos.ne').inv (sqrt_pos.2 (hθ₀ j).2.det_pos).ne')).mul (ContDiffAt.exp
      ((ContDiffAt.neg (ContDiffAt.sum fun r _ ↦ (ContDiffAt.sum fun s _ ↦ (hinv j r s).mul
        (contDiffAt_const.sub (hm j s).contDiffAt)).mul (contDiffAt_const.sub
        (hm j r).contDiffAt))).div_const 2)))) (hpos i).ne')).contDiffWithinAt.congr heq
    (heq θ₀ hθ₀)
/-- Singularity witness: without a positive covariance lower bound, `gmmNllObj` is unbounded
below (`→ -∞`) as a component collapses onto a data point `μ₁ = a₀, cov₁ = ε² I → 0`. -/
theorem exists_gmmNllObj_unbounded_below :
    let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![t]
    let a : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e 0, e 1]
    ∀ M : ℝ, ∃ θ : EuclideanSpace ℝ (Fin (gmmDim 2 1)), IsValidGmmVec (by norm_num) θ ∧
      gmmNllObj (N := 2) (k := 2) (d := 1) (by norm_num) (by norm_num) a θ < M := by
  intro e a M; let C := (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 : ℝ) / 2)
  have hC : 0 < C := by positivity
  set ε := exp (-(2 * max (-M) 0 + 2 * |log C| + 1)); have hε : 0 < ε := exp_pos _
  let cov : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := ![ε ^ 2 • 1, 1]
  have hc j : (cov j).IsHermitian := by ext r s; fin_cases r; fin_cases s; simp
  let θ := packGmmVec (by norm_num) ![1 / 2, 1 / 2] a cov
  have hw : ∑ j : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) j = 1 := by norm_num
  have hval : IsValidGmmVec (by norm_num) θ := fun j ↦ by
    rw [gmmWeights_packGmmVec (by norm_num) hw, gmmCovs_packGmmVec (by norm_num) _ _ hc]
    fin_cases j <;> exact ⟨by norm_num, by
      first | exact Matrix.PosDef.one.smul (sq_pos_of_pos hε) | exact Matrix.PosDef.one⟩
  have hle (i : Fin 2) {v : ℝ} (hv : 0 < v) (he : v = gmmWeights (by norm_num) θ i *
      gaussianDensity (a i) (gmmMeans θ i) (gmmCovs θ i)) : log v ≤ log (∑ j : Fin 2,
      gmmWeights (by norm_num) θ j * gaussianDensity (a i) (gmmMeans θ j) (gmmCovs θ j)) :=
    log_le_log hv (he.symm ▸ Finset.single_le_sum (f := fun j ↦ gmmWeights (by norm_num) θ j *
      gaussianDensity (a i) (gmmMeans θ j) (gmmCovs θ j)) (fun j _ ↦
      mul_nonneg (hval j).1.le (gaussianDensity_pos (hval j).2).le) (Finset.mem_univ i))
  have hl0 := hle 0 (by positivity : 0 < C * ε⁻¹) (by
    dsimp [θ]; rw [gmmWeights_packGmmVec (by norm_num) hw, gmmMeans_packGmmVec,
      gmmCovs_packGmmVec (by norm_num) _ _ hc]
    change _ = (1 / 2 : ℝ) * gaussianDensity (a 0) (a 0) (cov 0)
    rw [gaussianDensity_eq (by
      rw [show cov 0 = ε ^ 2 • 1 from rfl, Matrix.det_smul, Fintype.card_fin,
        Matrix.det_one, mul_one]; positivity)]
    simp [cov, sqrt_sq hε.le, C]; ring)
  have hl1 := hle 1 hC (by
    dsimp [θ]; rw [gmmWeights_packGmmVec (by norm_num) hw, gmmMeans_packGmmVec,
      gmmCovs_packGmmVec (by norm_num) _ _ hc]
    change _ = (1 / 2 : ℝ) * gaussianDensity (a 1) (a 1) (cov 1)
    have hc1 : cov 1 = 1 := rfl; rw [hc1, gaussianDensity_eq (by simp)]; simp [C])
  rw [log_mul hC.ne' (inv_pos.2 hε).ne', Real.log_inv,
    show log ε = -(2 * max (-M) 0 + 2 * |log C| + 1) by simp [ε]] at hl0
  refine ⟨θ, hval, ?_⟩; rw [gmmNllObj_apply, Fin.sum_univ_two, show ((2 : ℕ) : ℝ) = 2 by norm_num]
  linarith [hl0, hl1, neg_abs_le (log C), le_max_left (-M) 0, le_max_right (-M) 0]
/-- Truncated search-region GMM NLL objective inside `S` and `M_cut` outside `S`. -/
def gmmTruncObj {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (S : Set (EuclideanSpace ℝ (Fin (gmmDim k d))))
    [DecidablePred (· ∈ S)] (M_cut : ℝ) (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) : ℝ :=
  if θ ∈ S then min (gmmNllObj hk hN a θ) M_cut else M_cut
lemma gmmTruncObj_def {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (S : Set (EuclideanSpace ℝ (Fin (gmmDim k d))))
    [DecidablePred (· ∈ S)] (M_cut : ℝ) : gmmTruncObj hk hN a S M_cut =
    fun θ ↦ if θ ∈ S then min (gmmNllObj hk hN a θ) M_cut else M_cut := by rfl
@[simp, grind =] lemma gmmTruncObj_apply {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (S : Set (EuclideanSpace ℝ (Fin (gmmDim k d))))
    [DecidablePred (· ∈ S)] (M_cut : ℝ) (θ : EuclideanSpace ℝ (Fin (gmmDim k d))) :
    gmmTruncObj hk hN a S M_cut θ =
      if θ ∈ S then min (gmmNllObj hk hN a θ) M_cut else M_cut := by rfl
/-- Local two-sided quadratic bounds for `gmmNllObj` around `gmmOrbit hk θ*`. -/
theorem gmmNllObj_local_quadBounds_of_posDef_hessian {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) {θStar : EuclideanSpace ℝ (Fin (gmmDim k d))}
    {r₀ μ L : ℝ} (hr₀ : 0 < r₀) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hvalid : Metric.closedBall θStar r₀ ⊆ {θ | IsValidGmmVec hk θ})
    (hgrad0 : gradient (gmmNllObj hk hN a) θStar = 0)
    (hsc : StrongConvexOn (Metric.closedBall θStar r₀) μ (gmmNllObj hk hN a))
    (hsmooth : StrongConvexOn (Metric.closedBall θStar r₀) (-L) (-gmmNllObj hk hN a)) :
    ∀ θ : EuclideanSpace ℝ (Fin (gmmDim k d)),
      Metric.infDist θ (gmmOrbit hk θStar) ≤ r₀ / √(k : ℝ) →
      ((μ / k) / 2) * Metric.infDist θ (gmmOrbit hk θStar) ^ 2 ≤
          gmmNllObj hk hN a θ - gmmNllObj hk hN a θStar ∧
        gmmNllObj hk hN a θ - gmmNllObj hk hN a θStar ≤
          ((k * L) / 2) * Metric.infDist θ (gmmOrbit hk θStar) ^ 2 := by
  intro θ hθd; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk; have hL_pos := hμ.trans_le hμL
  obtain ⟨σ, hdist, hmem, hθ_le_φ⟩ := gmmOrbit_perm_ball_mem hk hθd; let φ := permGmmVec hk σ⁻¹ θ
  have hb := quadBounds_of_strongConvexOn_crit hsc hsmooth (mem_closedBall_self hr₀.le) hmem
    (((gmmNllObj_contDiffOn hk hN a).contDiffAt ((isOpen_isValidGmmVec hk).mem_nhds
      (hvalid (mem_closedBall_self hr₀.le)))).differentiableAt (by simp)) hgrad0
  rw [gmmNllObj_perm hk hN a σ⁻¹ θ] at hb
  have hsq1 : infDist θ (gmmOrbit hk θStar) ^ 2 ≤ (k : ℝ) * ‖φ - θStar‖ ^ 2 := by
    simpa [mul_pow, Real.sq_sqrt hk_pos.le] using pow_le_pow_left₀ infDist_nonneg hθ_le_φ 2
  have hsq2 : ‖φ - θStar‖ ^ 2 ≤ (k : ℝ) * infDist θ (gmmOrbit hk θStar) ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _)
      (norm_permGmmVec_sub_le hk σ⁻¹ θ (permGmmVec hk σ θStar)) 2
    rwa [permGmmVec_symm, mul_pow, Real.sq_sqrt hk_pos.le, ← hdist] at h
  refine ⟨le_trans ?_ hb.1, hb.2.trans ?_⟩
  · rw [show (μ / k) / 2 * infDist θ _ ^ 2 = μ / (2 * k) * infDist θ _ ^ 2 by ring, show μ / 2 *
      ‖φ - θStar‖ ^ 2 = μ / (2 * k) * ((k : ℝ) * ‖φ - θStar‖ ^ 2) by
      field_simp [hk_pos.ne']]; gcongr
  · rw [show (k * L) / 2 * infDist θ _ ^ 2 = L / 2 * (k * infDist θ _ ^ 2) by ring]; gcongr
/-- Restricted search-domain `HasQuadGrowth` for `gmmNllObj` under positive-definite Hessian. -/
theorem gmmNllObj_local_quadGrowth_of_posDef_hessian {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) {θStar : EuclideanSpace ℝ (Fin (gmmDim k d))}
    {S : Set (EuclideanSpace ℝ (Fin (gmmDim k d)))} [DecidablePred (· ∈ S)] {M_cut r₀ μ L : ℝ}
    (hr₀ : 0 < r₀) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hS_sub : S ⊆ {θ | IsValidGmmVec hk θ})
    (hS_perm : ∀ σ : Equiv.Perm (Fin k), ∀ θ ∈ S, permGmmVec hk σ θ ∈ S)
    (hball_sub : Metric.closedBall θStar r₀ ⊆ S)
    (hcut : gmmNllObj hk hN a θStar < M_cut)
    (hS_min : ∀ θ ∈ S, gmmNllObj hk hN a θStar ≤ gmmNllObj hk hN a θ)
    (hS_id : ∀ θ ∈ S, gmmNllObj hk hN a θ = gmmNllObj hk hN a θStar → θ ∈ gmmOrbit hk θStar)
    (hgrad0 : gradient (gmmNllObj hk hN a) θStar = 0)
    (hsc : StrongConvexOn (Metric.closedBall θStar r₀) μ (gmmNllObj hk hN a))
    (hsmooth : StrongConvexOn (Metric.closedBall θStar r₀) (-L) (-gmmNllObj hk hN a)) :
    let f := gmmTruncObj hk hN a S M_cut
    let r₁ := min (r₀ / √(k : ℝ)) √(2 * (M_cut - gmmNllObj hk hN a θStar) / (k * L))
    globalMinVal f = gmmNllObj hk hN a θStar ∧ globalMinimizers f = gmmOrbit hk θStar ∧
      HasQuadGrowth f r₁ (μ / k) (k * L) := by
  intro f r₁; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk; have hL_pos := hμ.trans_le hμL
  have h1k : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hθS : θStar ∈ S := hball_sub (mem_closedBall_self hr₀.le)
  have hlb θ : gmmNllObj hk hN a θStar ≤ f θ := by
    dsimp [f]; rw [gmmTruncObj_apply]; split_ifs with h <;>
      first | exact le_min (hS_min θ h) hcut.le | exact hcut.le
  have hmv : globalMinVal f = gmmNllObj hk hN a θStar := le_antisymm ((globalMinVal_le
    ⟨_, fun _ ⟨θ, hθ⟩ ↦ hθ ▸ hlb θ⟩ θStar).trans (by
    simp only [f, gmmTruncObj_apply, hθS, ↓reduceIte, min_le_iff]; left; rfl)) (le_globalMinVal hlb)
  have hset : globalMinimizers f = gmmOrbit hk θStar := by
    ext θ; rw [mem_globalMinimizers_iff, hmv]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · dsimp [f] at h; rw [gmmTruncObj_apply] at h; split_ifs at h with hθ
      · by_cases hle : gmmNllObj hk hN a θ ≤ M_cut
        · rw [min_eq_left hle] at h; exact hS_id θ hθ h
        · rw [min_eq_right (not_le.1 hle).le] at h; linarith
      · linarith
    · obtain ⟨σ, rfl⟩ := mem_gmmOrbit_iff.1 h
      simp only [f, gmmTruncObj_apply, hS_perm σ θStar hθS, ↓reduceIte, gmmNllObj_perm,
        min_eq_left hcut.le]
  refine ⟨hmv, hset, hasQuadGrowth_iff.2 ⟨lt_min (div_pos hr₀ (Real.sqrt_pos.2 hk_pos))
    (Real.sqrt_pos.2 (div_pos (by linarith) (by positivity))), div_pos hμ hk_pos,
    (div_le_self hμ.le h1k).trans (hμL.trans (le_mul_of_one_le_left hL_pos.le h1k)),
    fun θ hθ ↦ ?_⟩⟩
  rw [hset] at hθ ⊢; rw [hmv]; have hθr := hθ.trans (min_le_left _ _)
  have hb := gmmNllObj_local_quadBounds_of_posDef_hessian hk hN a hr₀ hμ hμL
    (hball_sub.trans hS_sub) hgrad0 hsc hsmooth θ hθr
  obtain ⟨σ, _, hφ, _⟩ := gmmOrbit_perm_ball_mem hk hθr
  have hθS' : θ ∈ S := by
    have hs := permGmmVec_symm hk σ⁻¹ θ; rw [inv_inv] at hs; rw [← hs]
    exact hS_perm σ _ (hball_sub hφ)
  have hsq := (pow_le_pow_left₀ infDist_nonneg (hθ.trans (min_le_right _ _)) 2).trans_eq
    (Real.sq_sqrt (div_nonneg (by linarith) (by positivity)))
  have hle : gmmNllObj hk hN a θ ≤ M_cut := by
    have h2 : (k * L / 2) * infDist θ (gmmOrbit hk θStar) ^ 2 ≤ M_cut - gmmNllObj hk hN a θStar :=
      (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by
        field_simp [hk_pos.ne', hL_pos.ne'])
    linarith [hb.2]
  simp only [f, gmmTruncObj_apply, hθS', ↓reduceIte, min_eq_left hle]; exact hb
/-- Concrete `1D` 2-component unit-variance equal-weight Gaussian mixture NLL on `a = ![-m, m]`
as a function of the two component means `μ = (μ₀, μ₁) ∈ ℝ²`. -/
def gmmTwoMeanNllObj (m : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![t]
  let a : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e (-m), e m]; -(2 : ℝ)⁻¹ * ∑ i : Fin 2,
    Real.log ((1 / 2 : ℝ) * gaussianDensity (a i) (e (μ 0)) 1 +
      (1 / 2 : ℝ) * gaussianDensity (a i) (e (μ 1)) 1)
lemma gmmTwoMeanNllObj_def (m : ℝ) : gmmTwoMeanNllObj m = fun μ ↦
    let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![t]
    let a : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e (-m), e m]; -(2 : ℝ)⁻¹ * ∑ i : Fin 2,
      Real.log ((1 / 2 : ℝ) * gaussianDensity (a i) (e (μ 0)) 1 +
        (1 / 2 : ℝ) * gaussianDensity (a i) (e (μ 1)) 1) := by rfl
@[simp, grind =] lemma gmmTwoMeanNllObj_apply (m : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    gmmTwoMeanNllObj m μ =
      let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![t]
      let a : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e (-m), e m]; -(2 : ℝ)⁻¹ * ∑ i : Fin 2,
        Real.log ((1 / 2 : ℝ) * gaussianDensity (a i) (e (μ 0)) 1 +
          (1 / 2 : ℝ) * gaussianDensity (a i) (e (μ 1)) 1) := by rfl
private abbrev gmm2C₀ : ℝ := -log ((1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 : ℝ) / 2))
private abbrev gmm2a4 : Fin 2 → ES 1 := ![e1 (-4), e1 4]
private abbrev gmm2x₀ : ES 2 := e2 (-4) 4
private abbrev sk4 : ES 2 → ℝ :=
  softKmeansObj (N := 2) (k := 2) (d := 1) (by norm_num) (by norm_num) gmm2a4 (1 / 2)
private lemma unpack21 (z : ES 2) (j : Fin 2) : unpackCenters (k := 2) (d := 1) z j = e1 (z j) :=
  by ext r; fin_cases r; rw [unpackCenters_apply]; fin_cases j <;> rfl
private lemma norm1_sq (x y : ℝ) : ‖e1 x - e1 y‖ ^ 2 = (x - y) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [e1]
private lemma perm21_swap (μ : ES 2) :
    permCenters (k := 2) (d := 1) (Equiv.swap 0 1) μ = e2 (μ 1) (μ 0) := by
  ext i; fin_cases i <;> simp only [permCenters_apply, e2] <;> apply congrArg <;> decide
private lemma norm2_sub_sq (z : ES 2) (c d : ℝ) :
    ‖z - e2 c d‖ ^ 2 = (c - z 0) ^ 2 + (d - z 1) ^ 2 := by
  rw [euclid2_norm_sq]; simp [PiLp.sub_apply]; ring
/-- `gmmTwoMeanNllObj m μ` specializes `gmmNllObj` to equal weights `1 / 2` and `cov_j = I₁`. -/
theorem gmmTwoMeanNllObj_eq_gmmNllObj (m : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![t]
    let a : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e (-m), e m]
    let θ := packGmmVec (by norm_num) ![1 / 2, 1 / 2] ![e (μ 0), e (μ 1)] ![1, 1]
    IsValidGmmVec (by norm_num) θ ∧ gmmTwoMeanNllObj m μ =
      gmmNllObj (N := 2) (k := 2) (d := 1) (by norm_num) (by norm_num) a θ := by
  intro e a θ; have hw : ∑ j : Fin 2, (![1 / 2, 1 / 2] : Fin 2 → ℝ) j = 1 := by norm_num
  have hc j : (![(1 : Matrix (Fin 1) (Fin 1) ℝ), 1] j).IsHermitian := by
    fin_cases j <;> exact Matrix.isHermitian_one
  refine ⟨fun j ↦ (by rw [gmmWeights_packGmmVec (by norm_num) hw,
    gmmCovs_packGmmVec (by norm_num) _ _ hc]; fin_cases j <;> exact ⟨by norm_num, .one⟩), ?_⟩
  rw [gmmTwoMeanNllObj_apply, gmmNllObj_apply]; dsimp [θ]
  simp_rw [gmmWeights_packGmmVec (by norm_num) hw, gmmMeans_packGmmVec,
    gmmCovs_packGmmVec (by norm_num) _ _ hc]; simp [Fin.sum_univ_two, a, e]
/-- Exact bridge between `gmmTwoMeanNllObj m` and `softKmeansObj` at `β = 1/2`. -/
theorem gmmTwoMeanNllObj_eq_softKmeansObj (m : ℝ) (μ : EuclideanSpace ℝ (Fin 2)) :
    let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![t]
    let a : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e (-m), e m]
    gmmTwoMeanNllObj m μ = -Real.log ((1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 : ℝ) / 2)) +
      (1 / 2 : ℝ) * softKmeansObj (N := 2) (k := 2) (d := 1) (by norm_num) (by norm_num) a
        (1 / 2) μ := by
  intro e a; let C := (1 / 2 : ℝ) * (2 * Real.pi) ^ (-(1 : ℝ) / 2); have hC : 0 < C := by positivity
  have hgd x y : gaussianDensity (e x) (e y) 1 =
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * exp (-(1 / 2 : ℝ) * ‖e x - e y‖ ^ 2) := by
    rw [gaussianDensity_eq (by simp : (0 : ℝ) < (1 : Matrix (Fin 1) (Fin 1) ℝ).det)]
    simp only [Nat.cast_one, Matrix.det_one, Real.sqrt_one, inv_one, mul_one]; congr 2
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, Matrix.mulVec]; ring
  have hterm x : log ((1 / 2 : ℝ) * gaussianDensity (e x) (e (μ 0)) 1 + (1 / 2 : ℝ) *
      gaussianDensity (e x) (e (μ 1)) 1) = log C + log (exp (-(1 / 2 : ℝ) * ‖e x - e (μ 0)‖ ^ 2) +
      exp (-(1 / 2 : ℝ) * ‖e x - e (μ 1)‖ ^ 2)) := by
    rw [hgd x (μ 0), hgd x (μ 1), ← mul_assoc, ← mul_assoc, ← mul_add]
    exact log_mul hC.ne' (add_pos (exp_pos _) (exp_pos _)).ne'
  rw [gmmTwoMeanNllObj_apply, softKmeansObj_apply]; simp only [Fin.sum_univ_two, Nat.cast_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val_one, a, unpack21]
  rw [hterm (-m), hterm m]; dsimp [C, e, e1, mkE]; norm_num; ring
/-- `gmmTwoMeanNllObj m` is `C^∞` smooth on `ℝ²`. -/
theorem gmmTwoMeanNllObj_contDiff (m : ℝ) : ContDiff ℝ ⊤ (gmmTwoMeanNllObj m) :=
  (show gmmTwoMeanNllObj m = fun μ ↦ gmm2C₀ + (1 / 2 : ℝ) * softKmeansObj (N := 2) (k := 2)
    (d := 1) (by norm_num) (by norm_num) ![e1 (-m), e1 m] (1 / 2) μ from
    funext (gmmTwoMeanNllObj_eq_softKmeansObj m)) ▸
    contDiff_const.add (contDiff_const.mul (softKmeansObj_contDiff _ _ _ _))
private lemma sk21_eq {β : ℝ} (m u₀ u₁ : ℝ) : softKmeansObj (N := 2) (k := 2) (d := 1)
    (by norm_num) (by norm_num) ![e1 (-m), e1 m] β (e2 u₀ u₁) = (2 : ℝ)⁻¹ * ((-β⁻¹ *
      log (exp (-β * (-m - u₀) ^ 2) + exp (-β * (-m - u₁) ^ 2))) + (-β⁻¹ *
      log (exp (-β * (m - u₀) ^ 2) + exp (-β * (m - u₁) ^ 2)))) := by
  simp only [softKmeansObj_apply, Fin.sum_univ_two, Nat.cast_ofNat, unpack21,
    Matrix.cons_val_zero, Matrix.cons_val_one, norm1_sq]; rfl
private lemma d_gmm4_x0 (v₀ v₁ : ℝ) : HasDerivAt (fun t : ℝ ↦ gmmTwoMeanNllObj 4
    (e2 (-4 + t * v₀) (4 + t * v₁))) (4 * (v₁ - v₀) * exp (-32) / (1 + exp (-32))) 0 := by
  rw [show (fun t : ℝ ↦ gmmTwoMeanNllObj 4 (e2 (-4 + t * v₀) (4 + t * v₁))) = fun t ↦ gmm2C₀ +
      (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ * ((-(1 / 2 : ℝ)⁻¹ * log (exp (-(1 / 2 : ℝ) * (0 + t * -v₀) ^ 2) +
      exp (-(1 / 2 : ℝ) * (-8 + t * -v₁) ^ 2))) + (-(1 / 2 : ℝ)⁻¹ * log (exp (-(1 / 2 : ℝ) *
      (8 + t * -v₀) ^ 2) + exp (-(1 / 2 : ℝ) * (0 + t * -v₁) ^ 2))))) from funext fun t ↦ by
      rw [gmmTwoMeanNllObj_eq_softKmeansObj]; dsimp only; rw [sk21_eq]; congr 3; ring_nf]
  convert (hasDerivAt_const (0 : ℝ) _).fun_add (((hasDerivAt_neg_inv_logSumExp (by norm_num :
    (1 / 2 : ℝ) ≠ 0) 0 (-v₀) (-8) (-v₁)).fun_add (hasDerivAt_neg_inv_logSumExp (by norm_num :
    (1 / 2 : ℝ) ≠ 0) 8 (-v₀) 0 (-v₁))).const_mul (2 : ℝ)⁻¹ |>.const_mul (1 / 2 : ℝ)) using 1
  norm_num [exp_zero, add_comm (exp (-32)) 1]; ring
/-- For `m ≥ 2`, `gmmTwoMeanNllObj m` is not globally convex on `ℝ²`. -/
theorem gmmTwoMeanNllObj_not_convexOn {m : ℝ} (hm : 2 ≤ m) :
    ¬ ConvexOn ℝ Set.univ (gmmTwoMeanNllObj m) := by
  intro hc; let x₀ := e2 (-m) m
  let s := softKmeansObj (N := 2) (k := 2) (d := 1) (by norm_num) (by norm_num) ![e1 (-m), e1 m]
    (1 / 2)
  have hmid := hc.2 (mem_univ x₀) (mem_univ (-x₀)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (-x₀) = 0 by simp] at hmid
  simp_rw [gmmTwoMeanNllObj_eq_softKmeansObj] at hmid
  have hx₀ : s x₀ = -(log (1 + exp (-2 * m ^ 2)) + log (1 + exp (-2 * m ^ 2))) := by
    dsimp only [s, x₀]; rw [sk21_eq]; norm_num [exp_zero, add_comm (exp _) 1]; ring_nf
  have hneg : s (-x₀) = s x₀ := (congrArg s (by
    rw [perm21_swap]; ext i; fin_cases i <;> simp [x₀])).trans (softKmeansObj_perm ..)
  have hz : s 0 = m ^ 2 - 2 * log 2 := by
    rw [show (0 : ES 2) = e2 0 0 by ext i; fin_cases i <;> simp]; dsimp only [s]; rw [sk21_eq]
    simp only [sub_zero, neg_sq, ← two_mul, log_mul two_ne_zero (exp_pos _).ne', log_exp]
    norm_num; ring
  have := Real.log_nonneg (by linarith [exp_pos (-2 * m ^ 2)] : 1 ≤ 1 + exp (-2 * m ^ 2))
  have := Real.log_two_lt_d9; change _ ≤ (1 / 2 : ℝ) * _ + (1 / 2 : ℝ) * _ at hmid; nlinarith
private lemma gmm4_bdd : BddBelow (range (gmmTwoMeanNllObj 4)) := ⟨gmm2C₀ - log 2, by
  rintro _ ⟨μ, rfl⟩; rw [gmmTwoMeanNllObj_eq_softKmeansObj]
  have hk0 : 0 ≤ kmeansObj (N := 2) (k := 2) (d := 1) (by norm_num) (by norm_num) gmm2a4 μ := by
    rw [kmeansObj_apply]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun _ _ ↦ Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _)
  have hsq := (softKmeansObj_squeeze (k := 2) (by norm_num) (by norm_num) gmm2a4
    (by norm_num : (0 : ℝ) < 1 / 2) μ).1
  simp only [Nat.cast_ofNat] at hsq; change gmm2C₀ - log 2 ≤ gmm2C₀ + (1 / 2 : ℝ) * sk4 μ; linarith⟩
/-- Parameter shift witness: `(-4, 4)` is not a minimizer of `gmmTwoMeanNllObj 4`. -/
theorem exists_gmmTwoMeanNllObj_true_param_not_minimizer :
    let zTrue : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-4, 4]
    zTrue ∉ globalMinimizers (gmmTwoMeanNllObj 4) := by
  intro zTrue hz; let g : ℝ → ℝ := fun t ↦ gmmTwoMeanNllObj 4 (e2 (-4 + t * 0) (4 + t * 1))
  have hmin : IsMinOn g univ 0 := fun t _ ↦ (show g 0 = gmmTwoMeanNllObj 4 zTrue by
    simp [g, zTrue]).symm ▸ (mem_globalMinimizers_iff.1 hz).le.trans (globalMinVal_le gmm4_bdd _)
  have h0 := (hmin.isLocalMin univ_mem).deriv_eq_zero; rw [(d_gmm4_x0 0 1).deriv] at h0
  linarith [show 0 < 4 * (1 - 0 : ℝ) * exp (-32) / (1 + exp (-32)) by positivity]
private lemma exp_m16 : exp (-16) ≤ 1 / 65536 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith [add_one_le_exp (1 : ℝ)]) 16
  rw [← exp_nat_mul] at h; norm_num at h; rw [exp_neg, one_div]; exact inv_anti₀ (by positivity) h
private lemma gmm4_hterm {z v : ES 2} {r : ℝ} {j₀ j₁ : Fin 2} (hne : j₀ ≠ j₁)
    (hc : |r - z j₀| ≤ 2) (hf : |r - z j₁| ≤ 10) (hg : 32 ≤ (r - z j₁) ^ 2 - (r - z j₀) ^ 2) :
    let pw := fun j ↦ exp (-(1 / 2 : ℝ) * (r - z j) ^ 2) /
      ∑ m : Fin 2, exp (-(1 / 2 : ℝ) * (r - z m) ^ 2)
    let hi : Fin 2 → ℝ := fun j ↦ -2 * ((r - z j) * v j)
    (3 / 2 : ℝ) * v j₀ ^ 2 - (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ (∑ j : Fin 2, pw j * (2 * v j ^ 2)) -
      (1 / 2 : ℝ) * ∑ j : Fin 2, pw j * (hi j - ∑ m : Fin 2, pw m * hi m) ^ 2 := by
  intro pw hi
  have hZ : 0 < ∑ m : Fin 2, exp (-(1 / 2 : ℝ) * (r - z m) ^ 2) :=
    Finset.sum_pos (fun _ _ ↦ exp_pos _) ⟨0, Finset.mem_univ _⟩
  have hnn j : 0 ≤ pw j := div_nonneg (exp_pos _).le hZ.le
  have hpair (f : Fin 2 → ℝ) : ∑ j, f j = f j₀ + f j₁ := by
    fin_cases j₀ <;> fin_cases j₁ <;> simp_all [Fin.sum_univ_two, add_comm]
  have hpw1 : pw j₀ + pw j₁ = 1 :=
    (hpair pw).symm.trans (prob_sum_one (fun j ↦ exp (-(1 / 2 : ℝ) * (r - z j) ^ 2)) hZ)
  have hp1 : pw j₁ ≤ 1 / 65536 := ((div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _)
    (Finset.single_le_sum (f := fun m : Fin 2 ↦ exp (-(1 / 2 : ℝ) * (r - z m) ^ 2))
      (fun _ _ ↦ (exp_pos _).le) (Finset.mem_univ j₀))).trans
    ((Real.exp_sub _ _).symm.trans_le (exp_le_exp.2 (by linarith)))).trans exp_m16
  have hb j : |hi j| ≤ 2 * |r - z j| * ‖v‖ := by
    simpa [hi, abs_mul, ← mul_assoc] using
      mul_le_mul_of_nonneg_left (abs_coord_le_norm_fin v j) (by positivity : 0 ≤ 2 * |r - z j|)
  have hd2 : (hi j₁ - hi j₀) ^ 2 ≤ 576 * ‖v‖ ^ 2 := by
    simpa [mul_pow, show (24 : ℝ) ^ 2 = 576 by norm_num] using pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans ((add_le_add (hb j₁) (hb j₀)).trans (by nlinarith [norm_nonneg v])) :
        |hi j₁ - hi j₀| ≤ 24 * ‖v‖) 2
  have hvar : ∑ j, pw j * (hi j - ∑ m, pw m * hi m) ^ 2 ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
    rw [show ∑ j : Fin 2, pw j * (hi j - ∑ m : Fin 2, pw m * hi m) ^ 2 =
      pw j₀ * pw j₁ * (hi j₁ - hi j₀) ^ 2 by rw [hpair, hpair (fun m ↦ pw m * hi m),
        show pw j₀ = 1 - pw j₁ by linarith]; ring]
    exact (mul_le_mul ((mul_le_mul (by linarith [hnn j₁]) hp1 (hnn j₁) zero_le_one).trans_eq
      (one_mul _)) hd2 (sq_nonneg _) (by norm_num)).trans (by nlinarith [sq_nonneg ‖v‖])
  rw [hpair]; linarith [mul_le_mul_of_nonneg_right (by linarith : (3 / 4 : ℝ) ≤ pw j₀)
    (by positivity : 0 ≤ 2 * v j₀ ^ 2), mul_nonneg (hnn j₁) (by positivity : 0 ≤ 2 * v j₁ ^ 2)]
private lemma gmm4_sc : StrongConvexOn (closedBall gmm2x₀ 2) (1 / 2 : ℝ) sk4 := by
  refine strongConvexOn_of_line_hasDeriv2 (convex_closedBall gmm2x₀ 2) fun x hx y hy ↦ ?_
  obtain ⟨φ', φ'', h1, h2, hd2⟩ := softKmeansObj_line_hasDeriv2 (k := 2) (d := 1)
    (by norm_num) (by norm_num) gmm2a4 (by norm_num : (0 : ℝ) < 1 / 2) x (y - x)
  refine ⟨φ', φ'', h1, h2, fun t ht ↦ ?_⟩; dsimp only at hd2; rw [hd2 t]
  set z := x + t • (y - x); set v := y - x
  have hzb j : |z j - gmm2x₀ j| ≤ 2 :=
    (abs_coord_le_norm_fin (z - gmm2x₀) j).trans (line_mem_closedBall hx hy ht.1 ht.2)
  have hz0 := abs_le.1 (by simpa [gmm2x₀, e2] using hzb 0 : |z 0 - (-4)| ≤ 2)
  have hz1 := abs_le.1 (by simpa [gmm2x₀, e2] using hzb 1 : |z 1 - 4| ≤ 2)
  have h0 := gmm4_hterm (z := z) (v := v) (r := -4) (j₀ := 0) (j₁ := 1) (by decide)
    (abs_sub_comm (-4) (z 0) ▸ abs_le.2 hz0) (abs_le.2 ⟨by linarith, by linarith⟩) (by nlinarith)
  have h1' := gmm4_hterm (z := z) (v := v) (r := 4) (j₀ := 1) (j₁ := 0) (by decide)
    (abs_sub_comm 4 (z 1) ▸ abs_le.2 hz1) (abs_le.2 ⟨by linarith, by linarith⟩) (by nlinarith)
  rw [Fin.sum_univ_two]; simp only [gmm2a4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.cast_ofNat, unpack21, norm1_sq, show ∀ x y w : ℝ, ⟪e1 x - e1 y, e1 w⟫_ℝ = (x - y) * w from
      fun _ _ _ ↦ by rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, e1]; ring,
    show ∀ j : Fin 2, ‖e1 (v j)‖ ^ 2 = v j ^ 2 from fun j ↦ by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [e1]]
  have hsum := add_le_add h0 h1'; rw [euclid2_norm_sq v] at hsum ⊢; norm_num at hsum ⊢; linarith
private lemma gmm4_out (z : ES 2) {d : ℝ} (hd : 0 ≤ d) (hd0 : d ≤ ‖z - gmm2x₀‖)
    (hd1 : d ≤ ‖z - e2 4 (-4)‖) : gmm2C₀ + (1 / 2 : ℝ) * min 16 (d ^ 2 / 2) - log 2 ≤
    gmmTwoMeanNllObj 4 z := by
  have hkm : min 16 (d ^ 2 / 2) ≤ kmeansObj (N := 2) (k := 2) (d := 1) (by norm_num) (by norm_num)
      gmm2a4 z := by
    have hml := min_le_left 16 (d ^ 2 / 2); have hmr := min_le_right 16 (d ^ 2 / 2)
    have h2 : 2 * min 16 (d ^ 2 / 2) ≤
        (Finset.univ.inf' Finset.univ_nonempty fun j : Fin 2 ↦ ‖gmm2a4 0 - unpackCenters z j‖ ^ 2) +
        (Finset.univ.inf' Finset.univ_nonempty fun j : Fin 2 ↦
          ‖gmm2a4 1 - unpackCenters z j‖ ^ 2) := by
      rw [← sub_le_iff_le_add]; refine Finset.le_inf' _ _ fun j0 _ ↦ ?_
      rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
      refine Finset.le_inf' _ _ fun j1 _ ↦ ?_; rw [sub_le_iff_le_add]
      simp only [gmm2a4, Matrix.cons_val_zero, Matrix.cons_val_one, unpack21, norm1_sq]
      fin_cases j0 <;> fin_cases j1 <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
        nlinarith [norm2_sub_sq z (-4) 4, norm2_sub_sq z 4 (-4), pow_le_pow_left₀ hd hd0 2,
          pow_le_pow_left₀ hd hd1 2, sq_nonneg (z 0), sq_nonneg (z 1)]
    rw [kmeansObj_apply, Fin.sum_univ_two, Nat.cast_ofNat]; linarith
  rw [gmmTwoMeanNllObj_eq_softKmeansObj]
  have hsq := (softKmeansObj_squeeze (k := 2) (by norm_num) (by norm_num) gmm2a4
    (by norm_num : (0 : ℝ) < 1 / 2) z).1
  simp only [Nat.cast_ofNat] at hsq
  change gmm2C₀ + (1 / 2 : ℝ) * min 16 (d ^ 2 / 2) - log 2 ≤ gmm2C₀ + (1 / 2 : ℝ) * sk4 z; linarith
/-- Concrete `1D` 2-component GMM witness (`m = 4`): minimizer pair `{z*, zSwap}`, local
strong convexity and smoothness on `closedBall z* 1`, `HasQuadGrowth`, and `truncObj` tie-in. -/
theorem gmmTwoMeanNllObj_four_quadGrowth :
    ∃ mStar : ℝ, 3 < mStar ∧ mStar < 5 ∧
      let zStar : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-mStar, mStar]
      let zSwap : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![mStar, -mStar]
      globalMinimizers (gmmTwoMeanNllObj 4) = {zStar, zSwap} ∧
      StrongConvexOn (Metric.closedBall zStar 1) (1 / 4 : ℝ) (gmmTwoMeanNllObj 4) ∧
      StrongConvexOn (Metric.closedBall zStar 1) (-1 : ℝ) (-gmmTwoMeanNllObj 4) ∧
      HasQuadGrowth (gmmTwoMeanNllObj 4) 1 (1 / 4 : ℝ) 1 ∧
      ∃ M_cut r_t : ℝ, globalMinVal (gmmTwoMeanNllObj 4) < M_cut ∧
        IsNiceObj (truncObj (gmmTwoMeanNllObj 4) M_cut)
          (globalMinVal (gmmTwoMeanNllObj 4)) M_cut ∧
        HasMinimizer (truncObj (gmmTwoMeanNllObj 4) M_cut) ∧
        IsCompact (globalMinimizers (truncObj (gmmTwoMeanNllObj 4) M_cut)) ∧
        (∃ γ, HasEnergyGap (truncObj (gmmTwoMeanNllObj 4) M_cut) γ) ∧
        HasQuadGrowth (truncObj (gmmTwoMeanNllObj 4) M_cut) r_t (1 / 4 : ℝ) 1 := by
  let x₀S := e2 4 (-4); let f := gmmTwoMeanNllObj 4
  have hf_eq : ∀ μ, f μ = gmm2C₀ + (1 / 2 : ℝ) * sk4 μ := gmmTwoMeanNllObj_eq_softKmeansObj 4
  have hswap (μ : ES 2) : f (e2 (μ 1) (μ 0)) = f μ := by
    rw [hf_eq, hf_eq, (perm21_swap μ).symm]; exact congrArg _ (congrArg _ (softKmeansObj_perm ..))
  have hnegSwap (μ : ES 2) : f (e2 (-μ 1) (-μ 0)) = f μ := by
    rw [hf_eq, hf_eq]; conv_rhs => rw [show μ = e2 (μ 0) (μ 1) by ext i; fin_cases i <;> rfl]
    simp only [sk4, sk21_eq, show ∀ x : ℝ, (-4 - -x) ^ 2 = (4 - x) ^ 2 from fun _ ↦ by ring,
      show ∀ x : ℝ, (4 - -x) ^ 2 = (-4 - x) ^ 2 from fun _ ↦ by ring]
    rw [add_comm (exp (-(1 / 2 : ℝ) * (4 - μ 1) ^ 2)),
      add_comm (exp (-(1 / 2 : ℝ) * (-4 - μ 1) ^ 2))]; ring
  have hf_sc : StrongConvexOn (closedBall gmm2x₀ 2) (1 / 4 : ℝ) f :=
    (show f = fun x ↦ gmm2C₀ + (1 / 2 : ℝ) * sk4 x from funext hf_eq) ▸
      (show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num) ▸
      strongConvexOn_const_add_mul' (1 / 2) (by norm_num) gmm2C₀ gmm4_sc
  have hf_ub : StrongConvexOn (closedBall gmm2x₀ 2) (-1 : ℝ) (-f) :=
    (show (-f) = fun x ↦ -gmm2C₀ + (1 / 2 : ℝ) * (-sk4) x from funext fun x ↦ by
      dsimp; rw [hf_eq]; ring) ▸ (show (-1 : ℝ) = (1 / 2 : ℝ) * (-2) by norm_num) ▸
      strongConvexOn_const_add_mul' (1 / 2) (by norm_num) (-gmm2C₀) (strongConvexOn_subset
        (convex_closedBall gmm2x₀ 2) (subset_univ _) (softKmeansObj_strongConvexOn_neg
          (N := 2) (k := 2) (d := 1) (by norm_num) (by norm_num) gmm2a4
          (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨zStar, hzM, hzMin⟩ := (isCompact_closedBall gmm2x₀ 2).exists_isMinOn ⟨gmm2x₀,
    mem_closedBall_self (by norm_num)⟩ (gmmTwoMeanNllObj_contDiff 4).continuous.continuousOn
  have huniq w (hw : w ∈ closedBall gmm2x₀ 2) : f zStar ≤ f w ∧ (f w = f zStar → w = zStar) :=
    ⟨hzMin hw, fun h ↦ eq_of_isMinOn_strongConvexOn (by norm_num) hf_sc hzM hzMin hw h.le⟩
  have hnorm_swp c (q : ES 2) : ‖e2 (q 1) (q 0) - e2 (-c) c‖ = ‖q - e2 c (-c)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      (by rw [norm2_sub_sq _ (-c) c, norm2_sub_sq q c (-c)]; simp [e2]; ring)
  have hzStar_sym : zStar 0 = -zStar 1 := by
    have hw : e2 (-zStar 1) (-zStar 0) ∈ closedBall gmm2x₀ 2 := mem_closedBall.2 (by
      rw [dist_eq_norm]; refine le_of_sq_le_sq (by norm_num) ?_
      have h2 := pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [mem_closedBall, dist_eq_norm] using hzM :
        ‖zStar - gmm2x₀‖ ≤ 2) 2
      rw [norm2_sub_sq zStar (-4) 4] at h2; rw [norm2_sub_sq _ (-4) 4]; simp [e2]; linarith)
    simpa using (congrArg (fun q : ES 2 ↦ q 0) ((huniq _ hw).2 (hnegSwap zStar))).symm
  have hdx0 : DifferentiableAt ℝ f gmm2x₀ :=
    (gmmTwoMeanNllObj_contDiff 4).differentiable (by simp) _
  have hzStar_close : ‖zStar - gmm2x₀‖ < 1 := by
    set v := zStar - gmm2x₀
    have hd : HasDerivAt (f ∘ fun t : ℝ ↦ gmm2x₀ + t • v)
        (4 * (v 1 - v 0) * exp (-32) / (1 + exp (-32))) 0 := by
      rw [show (f ∘ fun t : ℝ ↦ gmm2x₀ + t • v) = fun t ↦ f (e2 (-4 + t * v 0) (4 + t * v 1)) from
        funext fun t ↦ congrArg f (by ext i; fin_cases i <;> simp [gmm2x₀])]; exact d_gmm4_x0 ..
    have hf0 := hdx0.hasGradientAt.hasFDerivAt
    conv at hf0 => arg 3; rw [show gmm2x₀ = gmm2x₀ + (0 : ℝ) • v by simp]
    have hcomp : ⟪gradient f gmm2x₀, v⟫_ℝ = 4 * (v 1 - v 0) * exp (-32) / (1 + exp (-32)) := by
      have hlin : HasDerivAt (fun t : ℝ ↦ gmm2x₀ + t • v) v 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add gmm2x₀
      simpa using (hf0.comp_hasDerivAt (0 : ℝ) hlin).unique hd
    have hlow := quad_lower_bound_of_strongConvexOn hf_sc
      (mem_closedBall_self (by norm_num)) hzM hdx0
    have hexp : exp (-32) ≤ 1 / 65536 :=
      (exp_le_exp.2 (by norm_num : (-32 : ℝ) ≤ -16)).trans exp_m16
    have hgb : -(1 / 64 : ℝ) * ‖v‖ ≤ 4 * (v 1 - v 0) * exp (-32) / (1 + exp (-32)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [(abs_le.1 (abs_coord_le_norm_fin v 0)).2,
        (abs_le.1 (abs_coord_le_norm_fin v 1)).1, norm_nonneg v, exp_pos (-32)]
    have hfz : f zStar ≤ f gmm2x₀ := hzMin (mem_closedBall_self (by norm_num))
    change f gmm2x₀ + ⟪gradient f gmm2x₀, v⟫_ℝ + (1 / 4 / 2) * ‖v‖ ^ 2 ≤ f zStar at hlow
    rw [hcomp] at hlow; by_contra! hv1; nlinarith
  let mStar := zStar 1; let zSwap := e2 mStar (-mStar)
  have hmStar_bd : 3 < mStar ∧ mStar < 5 := by
    have := abs_lt.1 (by simpa [gmm2x₀, PiLp.sub_apply, mStar] using
      (abs_coord_le_norm_fin (zStar - gmm2x₀) 1).trans_lt hzStar_close : |mStar - 4| < 1)
    exact ⟨by linarith, by linarith⟩
  have hzStar_eq : zStar = e2 (-mStar) mStar := by ext i; fin_cases i <;> simp [hzStar_sym, mStar]
  have hf_swap : f zSwap = f zStar := (show e2 (zStar 1) (zStar 0) = zSwap by
    ext i; fin_cases i <;> simp [zSwap, hzStar_sym, mStar]) ▸ hswap zStar
  have hfzStar_lt : f zStar < gmm2C₀ := (hzMin (mem_closedBall_self (by norm_num))).trans_lt (by
    have hsx : sk4 gmm2x₀ = -2 * log (1 + exp (-32)) := by
      dsimp [sk4, gmm2x₀, gmm2a4]; rw [sk21_eq]; norm_num [exp_zero, add_comm (exp (-32)) 1]; ring
    change f gmm2x₀ < gmm2C₀; rw [hf_eq, hsx]
    linarith [Real.log_pos (by linarith [exp_pos (-32)] : 1 < 1 + exp (-32))])
  have hlog2 : log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hglob (z : ES 2) : f zStar ≤ f z ∧ (f z = f zStar ↔ z = zStar ∨ z = zSwap) := by
    have hrfl (h : z = zStar ∨ z = zSwap) : f z = f zStar := h.elim (· ▸ rfl) (· ▸ hf_swap)
    by_cases hz0 : z ∈ closedBall gmm2x₀ 2
    · exact ⟨(huniq z hz0).1, ⟨fun h ↦ Or.inl ((huniq z hz0).2 h), hrfl⟩⟩
    · by_cases hz1 : z ∈ closedBall x₀S 2
      · have hz' : e2 (z 1) (z 0) ∈ closedBall gmm2x₀ 2 :=
          mem_closedBall.2 (by rw [dist_eq_norm]; exact (hnorm_swp 4 z).trans_le hz1)
        refine ⟨hswap z ▸ (huniq _ hz').1, ⟨fun heq ↦ Or.inr ?_, hrfl⟩⟩
        have hze := (huniq _ hz').2 ((hswap z).trans heq)
        ext i; fin_cases i <;> [exact (congrArg (fun q : ES 2 ↦ q 1) hze).trans
          (by simp [zSwap, mStar]);
          exact (congrArg (fun q : ES 2 ↦ q 0) hze).trans (by simp [zSwap, hzStar_sym, mStar])]
      · have ho := gmm4_out z (by norm_num : (0 : ℝ) ≤ 2)
          (le_of_not_ge (by simpa [mem_closedBall, dist_eq_norm] using hz0))
          (le_of_not_ge (by simpa [mem_closedBall, dist_eq_norm] using hz1))
        rw [show (1 / 2 : ℝ) * min 16 ((2 : ℝ) ^ 2 / 2) = 1 by norm_num] at ho
        have hgt : f zStar < f z := by change gmm2C₀ + 1 - log 2 ≤ f z at ho; linarith
        exact ⟨hgt.le, ⟨fun h ↦ absurd h hgt.ne', fun h ↦ absurd (hrfl h) hgt.ne'⟩⟩
  have hminval : globalMinVal f = f zStar :=
    le_antisymm (globalMinVal_le gmm4_bdd zStar) (le_globalMinVal fun z ↦ (hglob z).1)
  have hminset : globalMinimizers f = {zStar, zSwap} := by
    ext z; simp [mem_globalMinimizers_iff, hminval, (hglob z).2]
  have hball_sub : closedBall zStar 1 ⊆ closedBall gmm2x₀ 2 := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    have h := norm_add_le (z - zStar) (zStar - gmm2x₀); rw [sub_add_sub_cancel] at h; linarith
  have hf_sc1 := strongConvexOn_subset (convex_closedBall zStar 1) hball_sub hf_sc
  have hf_ub1 := strongConvexOn_subset (convex_closedBall zStar 1) hball_sub hf_ub
  have hdz : DifferentiableAt ℝ f zStar := (gmmTwoMeanNllObj_contDiff 4).differentiable (by simp) _
  have hgrad0 : gradient f zStar = 0 := gradient_eq_zero_of_isMin hdz fun z ↦ (hglob z).1
  have hqg : HasQuadGrowth f 1 (1 / 4 : ℝ) 1 := hasQuadGrowth_iff.2 ⟨one_pos, by norm_num,
    by norm_num, fun z hz ↦ by
    rw [hminset] at hz ⊢; rw [hminval]
    obtain ⟨w, hw, hdw⟩ := (toFinite ({zStar, zSwap} : Set _)).isClosed.exists_infDist_eq_dist
      ⟨zStar, mem_insert _ _⟩ z; rw [dist_eq_norm] at hdw; rw [hdw] at hz ⊢
    rcases hw with rfl | rfl
    · exact quadBounds_of_strongConvexOn_crit hf_sc1 hf_ub1 (mem_closedBall_self zero_le_one)
        (mem_closedBall.2 (by rw [dist_eq_norm]; exact hz)) hdz hgrad0
    · have hn : ‖e2 (z 1) (z 0) - zStar‖ = ‖z - zSwap‖ := hzStar_eq ▸ hnorm_swp mStar z
      have hb := quadBounds_of_strongConvexOn_crit hf_sc1 hf_ub1 (mem_closedBall_self zero_le_one)
        (mem_closedBall.2 (by rw [dist_eq_norm, hn]; exact hz)) hdz hgrad0
      rwa [hswap z, hn] at hb⟩
  have hsub8 : globalMinimizers f ⊆ closedBall 0 8 := fun w hw ↦ mem_closedBall.2 (by
    rw [hminset] at hw; rw [dist_eq_norm, sub_zero]; have hm2 : mStar ^ 2 ≤ 25 := by nlinarith
    have hn : ‖w‖ ^ 2 = 2 * mStar ^ 2 := by rcases hw with rfl | rfl <;>
      [rw [euclid2_norm_sq, hzStar_sym]; rw [euclid2_norm_sq]] <;> [simp [mStar]; simp [zSwap]] <;>
        ring
    exact le_of_sq_le_sq (by norm_num) (by linarith))
  have hfar20 : ∀ z, 20 ≤ ‖z‖ → gmm2C₀ + 1 ≤ f z := fun z hz ↦ by
    have h6 (c : ES 2) (hc : ‖c‖ ^ 2 = 32) : ‖c‖ ≤ 6 := le_of_sq_le_sq (by norm_num) (by linarith)
    have ho := gmm4_out z (by norm_num : (0 : ℝ) ≤ 14)
      (by linarith [norm_sub_norm_le z gmm2x₀,
        h6 gmm2x₀ (by rw [euclid2_norm_sq]; simp [gmm2x₀]; norm_num)])
      (by linarith [norm_sub_norm_le z x₀S,
        h6 x₀S (by rw [euclid2_norm_sq]; simp [x₀S]; norm_num)])
    rw [show (1 / 2 : ℝ) * min 16 ((14 : ℝ) ^ 2 / 2) = 8 by norm_num] at ho
    change gmm2C₀ + 8 - log 2 ≤ f z at ho; linarith
  obtain ⟨_, _, hnice, hmin_t, hcomp_t, hgap, hqg_t⟩ := truncObj_preserves_nice_gap_quadGrowth
    (gmmTwoMeanNllObj_contDiff 4).continuous gmm4_bdd
    (hasMinimizer_iff.2 ⟨zStar, hminset ▸ mem_insert _ _⟩) hsub8
    (by linarith : globalMinVal f < gmm2C₀ + 1) hfar20 hqg
  dsimp only [zSwap, e2, mkE] at hzStar_eq hminset hf_sc1 hf_ub1
  exact ⟨mStar, hmStar_bd.1, hmStar_bd.2, by rw [← hzStar_eq]; exact hminset,
    by rw [← hzStar_eq]; exact hf_sc1, by rw [← hzStar_eq]; exact hf_ub1, hqg, gmm2C₀ + 1,
    min 1 √(2 * (gmm2C₀ + 1 - globalMinVal f) / 1),
    by linarith, hnice, hmin_t, hcomp_t, hgap, hqg_t⟩
end GaussianMixtures

end Papers.arxiv_2511_11122
end
