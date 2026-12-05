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
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2511_11122.Defs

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

/-! # k-Means and Soft k-Means Examples
Formalization of Section 5.4 Examples 8 and 9 (`main.tex:1781-1818`) of Huang, Kalise, and
Kouhkouh (`arXiv:2511.11122`, standard Lean axioms): `k`-means (`kmeansObj`) and soft
`k`-means (`softKmeansObj`), including local quadratic growth for well-separated clusters,
repaired large-`β` shifted minimizers, and discrepancy witnesses. -/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open Real (exp log sqrt exp_pos exp_le_exp exp_zero exp_neg exp_nat_mul log_le_log log_exp
  log_mul add_one_le_exp sq_sqrt sqrt_sq sqrt_pos sqrt_nonneg)
open scoped Topology NNReal ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2511_11122

/-! ### Shared Helpers: Perturbation, Probabilities, and Line Convexity -/
section SharedHelpers
private abbrev ES (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev mkE {m : ℕ} (v : Fin m → ℝ) : ES m := (WithLp.equiv 2 (Fin m → ℝ)).symm v
private lemma le_of_sq_le_sq {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (Real.le_sqrt_of_sq_le h).trans_eq (sqrt_sq hb)
private lemma line_mem_closedBall {m : ℕ} {x₀ x y : ES m} {r t : ℝ} (hx : x ∈ closedBall x₀ r)
    (hy : y ∈ closedBall x₀ r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ‖x + t • (y - x) - x₀‖ ≤ r := by
  rw [show x + t • (y - x) = (1 - t) • x + t • y by module, ← dist_eq_norm]
  exact mem_closedBall.1 ((convex_closedBall x₀ r) hx hy (sub_nonneg.2 ht1) ht0 (by ring))
private lemma prob_sum_one {k : ℕ} (w : Fin k → ℝ) (hw : 0 < ∑ j, w j) :
    ∑ j, w j / ∑ m, w m = 1 := by rw [← Finset.sum_div]; exact div_self hw.ne'
private lemma prob_var_eq {k : ℕ} {p h' : Fin k → ℝ} (hp : ∑ j, p j = 1) (c : ℝ) :
    ∑ j, p j * (h' j - ∑ m, p m * h' m) ^ 2 =
      ∑ j, p j * (h' j - c) ^ 2 - (∑ m, p m * h' m - c) ^ 2 := by
  set mb := ∑ m, p m * h' m
  have h0 : ∑ j, p j * (h' j - mb) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]; exact sub_self _
  simp_rw [show ∀ j, p j * (h' j - c) ^ 2 = p j * (h' j - mb) ^ 2 + 2 * (mb - c) *
    (p j * (h' j - mb)) + p j * (mb - c) ^ 2 from fun _ ↦ by ring,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h0, hp]; ring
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
private lemma strongConvexOn_neg_of_line_hasDeriv2 {m : ℕ} {C : Set (ES m)} (hC : Convex ℝ C)
    {L : ℝ} {f : ES m → ℝ}
    (hfl : ∀ x ∈ C, ∀ y ∈ C, ∃ φ' φ'' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x))) (φ' t) t) ∧
      (∀ t : ℝ, HasDerivAt φ' (φ'' t) t) ∧ ∀ t ∈ Icc (0 : ℝ) 1, φ'' t ≤ L * ‖y - x‖ ^ 2) :
    StrongConvexOn C (-L) (-f) :=
  strongConvexOn_of_line_hasDeriv2 hC fun x hx y hy ↦
    let ⟨φ', φ'', h1, h2, hle⟩ := hfl x hx y hy
    ⟨-φ', -φ'', fun t ↦ (h1 t).neg, fun t ↦ (h2 t).neg, fun t ht ↦ by simp; linarith [hle t ht]⟩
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
private lemma perturb_sq_margin {d : ℕ} {a u v u' v' : ES d} {B r δ : ℝ} (hB : ‖a - u‖ ≤ B)
    (hBv : ‖a - v‖ ≤ B) (hu : ‖u - u'‖ ≤ r) (hv : ‖v - v'‖ ≤ r) (hgap : 4 * B * r + r ^ 2 ≤ δ)
    (hmargin : ‖a - u‖ ^ 2 + 2 * δ ≤ ‖a - v‖ ^ 2) : ‖a - u'‖ ^ 2 + δ ≤ ‖a - v'‖ ^ 2 := by
  have hBnn : 0 ≤ B := (norm_nonneg _).trans hB
  have hub : ‖a - u'‖ ^ 2 ≤ ‖a - u‖ ^ 2 + 2 * B * r + r ^ 2 := by
    rw [show a - u' = (a - u) + (u - u') by abel, norm_add_sq_real]
    linarith [(abs_le.1 (abs_real_inner_le_norm (a - u) (u - u'))).2,
      mul_le_mul hB hu (norm_nonneg _) hBnn, pow_le_pow_left₀ (norm_nonneg _) hu 2]
  have hlb : ‖a - v‖ ^ 2 - 2 * B * r ≤ ‖a - v'‖ ^ 2 := by
    rw [show a - v' = (a - v) + (v - v') by abel, norm_add_sq_real]
    linarith [(abs_le.1 (abs_real_inner_le_norm (a - v) (v - v'))).1,
      mul_le_mul hBv hv (norm_nonneg _) hBnn, sq_nonneg ‖v - v'‖]
  linarith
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

/-! ### 3. Example 8: k-Means Objectives -/
section KMeans
/-- Pack `k` centers in `ℝᵈ` into a vector in `EuclideanSpace ℝ (Fin (k * d))`. -/
def packCenters {k d : ℕ} (c : Fin k → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (k * d)) :=
  (WithLp.equiv 2 (Fin (k * d) → ℝ)).symm fun idx ↦
    c (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
lemma packCenters_def {k d : ℕ} : (packCenters (k := k) (d := d)) = fun c ↦
    (WithLp.equiv 2 (Fin (k * d) → ℝ)).symm fun idx ↦
      c (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl
@[simp, grind =] lemma packCenters_apply {k d : ℕ}
    (c : Fin k → EuclideanSpace ℝ (Fin d)) (idx : Fin (k * d)) :
    packCenters c idx = c (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 := by rfl
/-- Unpack the `j`-th cluster center in `ℝᵈ` from `x ∈ ℝ^(k * d)`. -/
def unpackCenters {k d : ℕ} (x : EuclideanSpace ℝ (Fin (k * d))) (j : Fin k) :
    EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun r ↦ x (finProdFinEquiv (j, r))
lemma unpackCenters_def {k d : ℕ} : (unpackCenters (k := k) (d := d)) = fun x j ↦
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun r ↦ x (finProdFinEquiv (j, r)) := by rfl
@[simp, grind =] lemma unpackCenters_apply {k d : ℕ}
    (x : EuclideanSpace ℝ (Fin (k * d))) (j : Fin k) (r : Fin d) :
    unpackCenters x j r = x (finProdFinEquiv (j, r)) := by rfl
lemma unpackCenters_packCenters {k d : ℕ} (c : Fin k → EuclideanSpace ℝ (Fin d)) (j : Fin k) :
    unpackCenters (packCenters c) j = c j := by
  ext r; rw [unpackCenters_apply, packCenters_apply, Equiv.symm_apply_apply]
lemma packCenters_unpackCenters {k d : ℕ} (x : EuclideanSpace ℝ (Fin (k * d))) :
    packCenters (unpackCenters x) = x := by
  ext idx; rw [packCenters_apply, unpackCenters_apply, Equiv.apply_symm_apply]
private abbrev clus {N k : ℕ} (p : Fin N → Fin k) (j : Fin k) : Finset (Fin N) :=
  Finset.univ.filter (p · = j)
private lemma card_clus_pos {N k : ℕ} {p : Fin N → Fin k} (hp : Function.Surjective p)
    (j : Fin k) : 0 < (clus p j).card := by
  obtain ⟨i, hi⟩ := hp j; exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
private lemma unpackCenters_sub {k d : ℕ} (x y : ES (k * d)) (j : Fin k) :
    unpackCenters (x - y) j = unpackCenters x j - unpackCenters y j := by ext r; rfl
private lemma norm_sq_eq_sum_unpackCenters {k d : ℕ} (x : ES (k * d)) :
    ‖x‖ ^ 2 = ∑ j : Fin k, ‖unpackCenters x j‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ ↦ (EuclideanSpace.real_norm_sq_eq (unpackCenters x j)).symm
private lemma norm_unpackCenters_le {k d : ℕ} (x : ES (k * d)) (j : Fin k) :
    ‖unpackCenters x j‖ ≤ ‖x‖ := le_of_sq_le_sq (norm_nonneg _) (by
  rw [norm_sq_eq_sum_unpackCenters]
  exact Finset.single_le_sum (f := fun m : Fin k ↦ ‖unpackCenters x m‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
/-- Permute the `k` centers of `x ∈ ℝ^(k * d)` by `σ : Equiv.Perm (Fin k)`. -/
def permCenters {k d : ℕ} (σ : Equiv.Perm (Fin k)) (x : EuclideanSpace ℝ (Fin (k * d))) :
    EuclideanSpace ℝ (Fin (k * d)) :=
  packCenters fun j ↦ unpackCenters x (σ j)
lemma permCenters_def {k d : ℕ} (σ : Equiv.Perm (Fin k)) :
    (permCenters (d := d) σ) = fun x ↦ packCenters fun j ↦ unpackCenters x (σ j) := by rfl
@[simp, grind =] lemma permCenters_apply {k d : ℕ} (σ : Equiv.Perm (Fin k))
    (x : EuclideanSpace ℝ (Fin (k * d))) (idx : Fin (k * d)) :
    permCenters σ x idx = x (finProdFinEquiv (σ (finProdFinEquiv.symm idx).1,
      (finProdFinEquiv.symm idx).2)) := by rfl
lemma unpackCenters_permCenters {k d : ℕ} (σ : Equiv.Perm (Fin k))
    (x : EuclideanSpace ℝ (Fin (k * d))) (j : Fin k) :
    unpackCenters (permCenters σ x) j = unpackCenters x (σ j) := by
  ext r; rw [unpackCenters_apply, permCenters_apply, Equiv.symm_apply_apply]; rfl
private lemma permCenters_sub {k d : ℕ} (σ : Equiv.Perm (Fin k)) (x y : ES (k * d)) :
    permCenters σ (x - y) = permCenters σ x - permCenters σ y := by ext idx; simp
private lemma norm_permCenters {k d : ℕ} (σ : Equiv.Perm (Fin k)) (x : ES (k * d)) :
    ‖permCenters σ x‖ = ‖x‖ := by
  have hsq : ‖permCenters σ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum_unpackCenters, norm_sq_eq_sum_unpackCenters]
    simp_rw [unpackCenters_permCenters]; exact Equiv.sum_comp σ fun j ↦ ‖unpackCenters x j‖ ^ 2
  exact le_antisymm (le_of_sq_le_sq (norm_nonneg _) hsq.le)
    (le_of_sq_le_sq (norm_nonneg _) hsq.symm.le)
private lemma permCenters_symm {k d : ℕ} (σ : Equiv.Perm (Fin k)) (x : ES (k * d)) :
    permCenters σ⁻¹ (permCenters σ x) = x := by
  rw [← packCenters_unpackCenters (permCenters σ⁻¹ (permCenters σ x))]
  conv_rhs => rw [← packCenters_unpackCenters x]
  congr 1; ext j r; simp [unpackCenters_permCenters]
/-- Permutation orbit of a center vector `x ∈ ℝ^(k * d)`. -/
def centerOrbit {k d : ℕ} (x : EuclideanSpace ℝ (Fin (k * d))) :
    Set (EuclideanSpace ℝ (Fin (k * d))) :=
  {y | ∃ σ : Equiv.Perm (Fin k), y = permCenters σ x}
lemma centerOrbit_def {k d : ℕ} (x : EuclideanSpace ℝ (Fin (k * d))) :
    centerOrbit x = {y | ∃ σ : Equiv.Perm (Fin k), y = permCenters σ x} := by rfl
@[simp, grind =] lemma mem_centerOrbit_iff {k d : ℕ} {x y : EuclideanSpace ℝ (Fin (k * d))} :
    y ∈ centerOrbit x ↔ ∃ σ : Equiv.Perm (Fin k), y = permCenters σ x := by exact Iff.rfl
private lemma mem_centerOrbit_self {k d : ℕ} (x : ES (k * d)) : x ∈ centerOrbit x :=
  mem_centerOrbit_iff.2 ⟨1, by rw [permCenters_def]; simp [packCenters_unpackCenters]⟩
private lemma infDist_centerOrbit_perm {k d : ℕ} (x xStar : ES (k * d)) :
    ∃ σ : Equiv.Perm (Fin k), infDist x (centerOrbit xStar) = ‖permCenters σ⁻¹ x - xStar‖ := by
  obtain ⟨σ, h⟩ := exists_perm_infDist (permCenters (k := k) (d := d)) x xStar
  exact ⟨σ, h.trans (by rw [← norm_permCenters σ⁻¹ (x - permCenters σ xStar), permCenters_sub,
    permCenters_symm])⟩
/-- Empirical `k`-means clustering objective `(1 / N) ∑ᵢ min_j ‖aᵢ - x_j‖²`. -/
def kmeansObj {N k d : ℕ} (hk : 0 < k) (_hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin (k * d))) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    fun j : Fin k ↦ ‖a i - unpackCenters x j‖ ^ 2
lemma kmeansObj_def {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) :
    kmeansObj hk hN a = fun x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
      Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        fun j : Fin k ↦ ‖a i - unpackCenters x j‖ ^ 2 := by rfl
@[simp, grind =] lemma kmeansObj_apply {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin (k * d))) :
    kmeansObj hk hN a x = (N : ℝ)⁻¹ * ∑ i : Fin N,
      Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        fun j : Fin k ↦ ‖a i - unpackCenters x j‖ ^ 2 := by rfl
/-- The `k`-means objective is invariant under center permutations. -/
theorem kmeansObj_perm {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin k))
    (x : EuclideanSpace ℝ (Fin (k * d))) :
    kmeansObj hk hN a (permCenters σ x) = kmeansObj hk hN a x := by
  simp only [kmeansObj_apply, unpackCenters_permCenters]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ le_antisymm
    (Finset.le_inf' _ _ fun j _ ↦ (Finset.inf'_le (fun m ↦ ‖a i - unpackCenters x (σ m)‖ ^ 2)
      (Finset.mem_univ (σ⁻¹ j))).trans_eq (by simp))
    (Finset.le_inf' _ _ fun j _ ↦
      Finset.inf'_le (fun m ↦ ‖a i - unpackCenters x m‖ ^ 2) (Finset.mem_univ (σ j)))
private lemma kmeans_cluster_variance {N d : ℕ} {a : Fin N → ES d} {C : Finset (Fin N)}
    {c y : ES d} (hcent : ∑ i ∈ C, (a i - c) = 0) :
    ∑ i ∈ C, ‖a i - y‖ ^ 2 = ∑ i ∈ C, ‖a i - c‖ ^ 2 + (C.card : ℝ) * ‖c - y‖ ^ 2 := by
  simp_rw [fun i ↦ show ‖a i - y‖ ^ 2 = ‖a i - c‖ ^ 2 + 2 * inner ℝ (a i - c) (c - y) +
    ‖c - y‖ ^ 2 by rw [show a i - y = (a i - c) + (c - y) by abel, norm_add_sq_real],
    Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner, hcent, inner_zero_left, mul_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul]
private lemma kmeans_separated_energy_gap {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    {a : Fin N → ES d} {p : Fin N → Fin k} (hp : Function.Surjective p)
    (hsep : ∀ i₁ i₂, p i₁ ≠ p i₂ →
      2 * (∑ i : Fin N, ‖a i - (((clus p (p i)).card : ℝ)⁻¹ •
        ∑ m ∈ clus p (p i), a m)‖ ^ 2) < ‖a i₁ - a i₂‖ ^ 2) :
    let cStar : Fin k → ES d := fun j ↦ ((clus p j).card : ℝ)⁻¹ • ∑ m ∈ clus p j, a m
    let xStar := packCenters cStar; let S_in := ∑ i : Fin N, ‖a i - cStar (p i)‖ ^ 2
    ∃ G > 0, (∀ j, ∑ i ∈ clus p j, (a i - cStar j) = 0) ∧
      (∀ x, (kmeansObj hk hN a x = (N : ℝ)⁻¹ * S_in ↔ x ∈ centerOrbit xStar)) ∧
      (∀ x, (N : ℝ)⁻¹ * S_in ≤ kmeansObj hk hN a x) ∧
      (∀ r₀ > 0, r₀ ^ 2 ≤ G → ∀ x, r₀ ≤ infDist x (centerOrbit xStar) →
        (N : ℝ)⁻¹ * r₀ ^ 2 ≤ kmeansObj hk hN a x - (N : ℝ)⁻¹ * S_in) := by
  intro cStar xStar S_in
  have hc_pos := card_clus_pos hp
  have hcent (j : Fin k) : ∑ i ∈ clus p j, (a i - cStar j) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (hc_pos j).ne'), one_smul, sub_self]
  have hS_in_eq : S_in = ∑ j : Fin k, ∑ i ∈ clus p j, ‖a i - cStar j‖ ^ 2 := by
    dsimp only [S_in]; rw [← Finset.sum_fiberwise Finset.univ p fun i ↦ ‖a i - cStar (p i)‖ ^ 2]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.1 hi).2]
  have hxStar_val : kmeansObj hk hN a xStar ≤ (N : ℝ)⁻¹ * S_in := by
    rw [kmeansObj_apply]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      (Finset.inf'_le (fun j ↦ ‖a i - unpackCenters xStar j‖ ^ 2) (Finset.mem_univ (p i))).trans_eq
        (by rw [unpackCenters_packCenters])) (inv_nonneg.2 (Nat.cast_nonneg _))
  have hpair_ne (i₁ i₂) (hne : p i₁ ≠ p i₂) : 0 < (1 / 2 : ℝ) * ‖a i₁ - a i₂‖ ^ 2 - S_in := by
    linarith [hsep i₁ i₂ hne]
  have hDichotomy (x : ES (k * d)) :
      (∃ i₁ i₂, p i₁ ≠ p i₂ ∧ (1 / 2 : ℝ) * ‖a i₁ - a i₂‖ ^ 2 ≤ (N : ℝ) * kmeansObj hk hN a x) ∨
      (∃ σ : Equiv.Perm (Fin k), (N : ℝ) * kmeansObj hk hN a x = S_in + ∑ j : Fin k,
        ((clus p j).card : ℝ) * ‖cStar j - unpackCenters x (σ j)‖ ^ 2) := by
    choose q hq using fun i : Fin N ↦ Finset.exists_mem_eq_inf'
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun j : Fin k ↦ ‖a i - unpackCenters x j‖ ^ 2)
    have hNk : (N : ℝ) * kmeansObj hk hN a x = ∑ i : Fin N, ‖a i - unpackCenters x (q i)‖ ^ 2 := by
      rw [kmeansObj_apply, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hN.ne')]
      exact Finset.sum_congr rfl fun i _ ↦ (hq i).2
    by_cases hcoll : ∃ i₁ i₂, p i₁ ≠ p i₂ ∧ q i₁ = q i₂
    · left; obtain ⟨i₁, i₂, hp_ne, hq_eq⟩ := hcoll; refine ⟨i₁, i₂, hp_ne, ?_⟩; rw [hNk]
      have h1 := norm_add_sq_real (a i₁ - unpackCenters x (q i₁)) (unpackCenters x (q i₁) - a i₂)
      have h2 := norm_sub_sq_real (a i₁ - unpackCenters x (q i₁)) (unpackCenters x (q i₁) - a i₂)
      rw [show (a i₁ - unpackCenters x (q i₁)) + (unpackCenters x (q i₁) - a i₂) = a i₁ - a i₂ by
        abel] at h1
      have hcb : ‖unpackCenters x (q i₁) - a i₂‖ = ‖a i₂ - unpackCenters x (q i₁)‖ :=
        norm_sub_rev _ _
      rw [hcb] at h1 h2
      have ha1 := Finset.add_sum_erase Finset.univ
        (fun i ↦ ‖a i - unpackCenters x (q i)‖ ^ 2) (Finset.mem_univ i₁)
      have ha2 : ‖a i₂ - unpackCenters x (q i₁)‖ ^ 2 ≤
          ∑ i ∈ Finset.univ.erase i₁, ‖a i - unpackCenters x (q i)‖ ^ 2 := by
        conv_lhs => rw [hq_eq]
        exact Finset.single_le_sum (f := fun i ↦ ‖a i - unpackCenters x (q i)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_erase.2 ⟨fun h ↦ hp_ne (congrArg p h.symm),
            Finset.mem_univ _⟩)
      linarith [sq_nonneg ‖(a i₁ - unpackCenters x (q i₁)) - (unpackCenters x (q i₁) - a i₂)‖]
    · right; push Not at hcoll; choose rep hrep using hp
      let σ : Equiv.Perm (Fin k) := Equiv.ofBijective (fun j ↦ q (rep j))
        ((Finite.injective_iff_bijective).1 fun j₁ j₂ h ↦ by
          by_contra hne; exact hcoll (rep j₁) (rep j₂) (by rw [hrep j₁, hrep j₂]; exact hne) h)
      have hq_eq (i : Fin N) : q i = σ (p i) := by
        obtain ⟨j, hj⟩ := σ.surjective (q i); by_cases hjp : j = p i
        · rw [← hj, hjp]
        · exact absurd (show q (rep j) = q i from hj) (hcoll (rep j) i (by rw [hrep j]; exact hjp))
      refine ⟨σ, ?_⟩; rw [hNk]; simp_rw [hq_eq]
      rw [← Finset.sum_fiberwise Finset.univ p fun i ↦ ‖a i - unpackCenters x (σ (p i))‖ ^ 2,
        hS_in_eq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]]
        exact kmeans_cluster_variance (hcent j)
  have hlb (x) : (N : ℝ)⁻¹ * S_in ≤ kmeansObj hk hN a x := by
    rw [inv_mul_le_iff₀ (Nat.cast_pos.2 hN)]
    rcases hDichotomy x with ⟨i₁, i₂, hp_ne, hle⟩ | ⟨σ, heq⟩
    · linarith [hpair_ne i₁ i₂ hp_ne]
    · rw [heq]; linarith [Finset.sum_nonneg (s := Finset.univ)
        (f := fun j : Fin k ↦ ((clus p j).card : ℝ) * ‖cStar j - unpackCenters x (σ j)‖ ^ 2)
        fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)]
  let G : ℝ := if hk1 : k ≤ 1 then 1 else
    (Finset.univ.filter fun pq : Fin N × Fin N ↦ p pq.1 ≠ p pq.2).inf' (by
      obtain ⟨i₁, hi₁⟩ := hp ⟨0, hk⟩; obtain ⟨i₂, hi₂⟩ := hp ⟨1, Nat.lt_of_not_ge hk1⟩
      exact ⟨(i₁, i₂), Finset.mem_filter.2 ⟨Finset.mem_univ _,
        fun h ↦ absurd (congrArg Fin.val (hi₁.symm.trans (h.trans hi₂))) (by norm_num)⟩⟩)
      (fun pq ↦ (1 / 2 : ℝ) * ‖a pq.1 - a pq.2‖ ^ 2 - S_in)
  have hG_pos : 0 < G := by
    dsimp only [G]; split_ifs with hk1
    · exact one_pos
    · rw [Finset.lt_inf'_iff]; exact fun pq hpq ↦ hpair_ne pq.1 pq.2 (Finset.mem_filter.1 hpq).2
  have hG_le (i₁ i₂) (hne : p i₁ ≠ p i₂) : G ≤ (1 / 2 : ℝ) * ‖a i₁ - a i₂‖ ^ 2 - S_in := by
    dsimp only [G]; split_ifs with hk1
    · exact absurd (Fin.ext (by omega : (p i₁).1 = (p i₂).1)) hne
    · exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ (i₁, i₂), hne⟩)
  refine ⟨G, hG_pos, hcent, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩, hlb, fun r₀ hr₀ _ x hxd ↦ ?_⟩
  · have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    rcases hDichotomy x with ⟨i₁, i₂, hp_ne, hle⟩ | ⟨σ, heq⟩
    · exfalso; have := hpair_ne i₁ i₂ hp_ne; rw [hx, mul_inv_cancel_left₀ hN_ne] at hle; linarith
    · rw [hx, mul_inv_cancel_left₀ hN_ne] at heq
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (sq_nonneg ‖cStar j - unpackCenters x (σ j)‖)).1 (by linarith :
        ∑ j : Fin k, ((clus p j).card : ℝ) * ‖cStar j - unpackCenters x (σ j)‖ ^ 2 = 0)
      refine mem_centerOrbit_iff.2 ⟨σ⁻¹, ?_⟩
      rw [← packCenters_unpackCenters x, permCenters]; congr 1; funext j
      rcases mul_eq_zero.1 (hall (σ⁻¹ j) (Finset.mem_univ _)) with hcard | hnorm
      · exact absurd hcard (Nat.cast_ne_zero.2 (hc_pos (σ⁻¹ j)).ne')
      · rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hnorm
        rw [show σ (σ⁻¹ j) = j by simp] at hnorm; rw [unpackCenters_packCenters]; exact hnorm.symm
  · obtain ⟨σ, rfl⟩ := mem_centerOrbit_iff.1 hx; rw [kmeansObj_perm]
    exact le_antisymm hxStar_val (hlb xStar)
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    rw [show kmeansObj hk hN a x - (N : ℝ)⁻¹ * S_in =
        (N : ℝ)⁻¹ * ((N : ℝ) * kmeansObj hk hN a x - S_in) by field_simp [hN_pos.ne']]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hN_pos.le)
    rcases hDichotomy x with ⟨i₁, i₂, hp_ne, hle⟩ | ⟨σ, heq⟩
    · linarith [hG_le i₁ i₂ hp_ne]
    · rw [heq, add_sub_cancel_left]
      have hnorm_ge : ‖xStar - permCenters σ x‖ ^ 2 ≤
          ∑ j : Fin k, ((clus p j).card : ℝ) * ‖cStar j - unpackCenters x (σ j)‖ ^ 2 := by
        rw [norm_sq_eq_sum_unpackCenters]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [unpackCenters_sub, unpackCenters_packCenters, unpackCenters_permCenters]
        simpa using mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ (clus p j).card from by exact_mod_cast hc_pos j) (sq_nonneg _)
      have hd_le : r₀ ≤ ‖x - permCenters σ⁻¹ xStar‖ := hxd.trans
        ((infDist_le_dist_of_mem (mem_centerOrbit_iff.2 ⟨σ⁻¹, rfl⟩)).trans_eq (dist_eq_norm _ _))
      have hd_eq : ‖xStar - permCenters σ x‖ = ‖x - permCenters σ⁻¹ xStar‖ := by
        rw [← norm_permCenters σ⁻¹ (xStar - permCenters σ x), permCenters_sub, permCenters_symm,
          norm_sub_rev]
      exact (pow_le_pow_left₀ hr₀.le hd_le 2).trans (by rw [← hd_eq]; exact hnorm_ge)
/-- When data points form `k` well-separated clusters (`2 * S_in < ‖aᵢ₁ - aᵢ₂‖²` across
distinct clusters), the global minimizers of `kmeansObj` equal the centroid orbit. -/
theorem kmeansObj_globalMinimizers_eq_orbit_of_separated_clusters {N k d : ℕ}
    (hk : 0 < k) (hN : 0 < N) (a : Fin N → EuclideanSpace ℝ (Fin d))
    (p : Fin N → Fin k) (hp : Function.Surjective p)
    (hsep : ∀ i₁ i₂, p i₁ ≠ p i₂ →
      2 * (∑ i : Fin N, ‖a i - (((Finset.univ.filter (p · = p i)).card : ℝ)⁻¹ •
        ∑ m ∈ Finset.univ.filter (p · = p i), a m)‖ ^ 2) < ‖a i₁ - a i₂‖ ^ 2) :
    let cStar : Fin k → EuclideanSpace ℝ (Fin d) := fun j ↦
      ((Finset.univ.filter (p · = j)).card : ℝ)⁻¹ •
        ∑ m ∈ Finset.univ.filter (p · = j), a m
    globalMinVal (kmeansObj hk hN a) = (N : ℝ)⁻¹ * ∑ i : Fin N, ‖a i - cStar (p i)‖ ^ 2 ∧
      globalMinimizers (kmeansObj hk hN a) = centerOrbit (packCenters cStar) := by
  intro cStar
  obtain ⟨_, _, _, horb, hlb, _⟩ := kmeans_separated_energy_gap hk hN hp hsep
  dsimp only at horb hlb
  have hmin : globalMinVal (kmeansObj hk hN a) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖a i - cStar (p i)‖ ^ 2 :=
    le_antisymm ((globalMinVal_le ⟨_, fun _ ⟨z, hz⟩ ↦ hz ▸ hlb z⟩ _).trans
      ((horb _).2 (mem_centerOrbit_self _)).le) (le_globalMinVal hlb)
  refine ⟨hmin, ?_⟩; ext x; rw [mem_globalMinimizers_iff, hmin]; exact horb x
private lemma kmeans_ball_quad_bounds {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    {a : Fin N → ES d} {xStar : ES (k * d)} {p : Fin N → Fin k} (hp : Function.Surjective p)
    (hcent : ∀ j : Fin k, ∑ i ∈ clus p j, (a i - unpackCenters xStar j) = 0)
    {γ : ℝ} (hγ : 0 < γ) (hmargin : ∀ i : Fin N, ∀ j ≠ p i,
      ‖a i - unpackCenters xStar (p i)‖ ^ 2 + γ ≤ ‖a i - unpackCenters xStar j‖ ^ 2)
    {y : ES (k * d)} (hyr : ‖y - xStar‖ ≤ min 1 (γ / (8 * ((∑ i : Fin N, ∑ j : Fin k,
      ‖a i - unpackCenters xStar j‖) + 1) + 2))) :
    (1 / (N : ℝ)) * ‖y - xStar‖ ^ 2 ≤ kmeansObj hk hN a y - kmeansObj hk hN a xStar ∧
      kmeansObj hk hN a y - kmeansObj hk hN a xStar ≤ ‖y - xStar‖ ^ 2 := by
  set B := (∑ i : Fin N, ∑ j : Fin k, ‖a i - unpackCenters xStar j‖) + 1
  set r := min 1 (γ / (8 * B + 2)); have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hB : 1 ≤ B := by
    have := Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin N ↦ ∑ j : Fin k,
      ‖a i - unpackCenters xStar j‖) fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [B]; linarith
  have hy_norm (j : Fin k) : ‖unpackCenters xStar j - unpackCenters y j‖ ≤ r :=
    (unpackCenters_sub xStar y j ▸ norm_unpackCenters_le (xStar - y) j).trans
      (by rwa [norm_sub_rev])
  have hB_ij (i : Fin N) (j : Fin k) : ‖a i - unpackCenters xStar j‖ ≤ B := by
    have h1 := Finset.single_le_sum (f := fun m : Fin k ↦ ‖a i - unpackCenters xStar m‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun s : Fin N ↦ ∑ m : Fin k,
      ‖a s - unpackCenters xStar m‖) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ i)
    dsimp only [B]; linarith
  have hass (i : Fin N) (j : Fin k) :
      ‖a i - unpackCenters y (p i)‖ ^ 2 ≤ ‖a i - unpackCenters y j‖ ^ 2 := by
    by_cases hjp : j = p i
    · rw [hjp]
    · have h1 : (8 * B + 2) * r ≤ γ := by
        rw [mul_comm]; exact (le_div_iff₀ (by linarith)).1 (min_le_right 1 (γ / (8 * B + 2)))
      have h2 : r ^ 2 ≤ r := by
        have hr0 : 0 ≤ r := le_min zero_le_one (div_nonneg hγ.le (by linarith))
        have hle1 : r ≤ 1 := min_le_left _ _; nlinarith
      linarith [perturb_sq_margin (δ := γ / 2) (hB_ij i (p i)) (hB_ij i j) (hy_norm (p i))
        (hy_norm j) (by linarith) (by linarith [hmargin i j hjp])]
  have hval_y : kmeansObj hk hN a y =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖a i - unpackCenters y (p i)‖ ^ 2 := by
    rw [kmeansObj_apply]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ le_antisymm
      (Finset.inf'_le (fun j ↦ ‖a i - unpackCenters y j‖ ^ 2) (Finset.mem_univ (p i)))
      (Finset.le_inf' _ _ fun j _ ↦ hass i j)
  have hval_x : kmeansObj hk hN a xStar =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖a i - unpackCenters xStar (p i)‖ ^ 2 := by
    rw [kmeansObj_apply]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ le_antisymm
      (Finset.inf'_le (fun j ↦ ‖a i - unpackCenters xStar j‖ ^ 2) (Finset.mem_univ (p i)))
      (Finset.le_inf' _ _ fun j _ ↦ by by_cases h : j = p i <;> [rw [h]; linarith [hmargin i j h]])
  have hdiff : kmeansObj hk hN a y - kmeansObj hk hN a xStar = (N : ℝ)⁻¹ * ∑ j : Fin k,
      ((clus p j).card : ℝ) * ‖unpackCenters xStar j - unpackCenters y j‖ ^ 2 := by
    rw [hval_y, hval_x, ← mul_sub]; congr 1
    rw [← Finset.sum_fiberwise Finset.univ p fun i ↦ ‖a i - unpackCenters y (p i)‖ ^ 2,
      ← Finset.sum_fiberwise Finset.univ p fun i ↦ ‖a i - unpackCenters xStar (p i)‖ ^ 2]
    have hsum_y : ∑ j : Fin k, ∑ i ∈ clus p j, ‖a i - unpackCenters y (p i)‖ ^ 2 = ∑ j : Fin k,
        (∑ i ∈ clus p j, ‖a i - unpackCenters xStar j‖ ^ 2 +
          ((clus p j).card : ℝ) * ‖unpackCenters xStar j - unpackCenters y j‖ ^ 2) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]]
        exact kmeans_cluster_variance (hcent j)
    have hsum_x : ∑ j : Fin k, ∑ i ∈ clus p j, ‖a i - unpackCenters xStar (p i)‖ ^ 2 =
        ∑ j : Fin k, ∑ i ∈ clus p j, ‖a i - unpackCenters xStar j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.1 hi).2]
    rw [hsum_y, hsum_x, Finset.sum_add_distrib, add_sub_cancel_left]
  have hnorm_diff : ‖y - xStar‖ ^ 2 =
      ∑ j : Fin k, ‖unpackCenters xStar j - unpackCenters y j‖ ^ 2 := by
    rw [norm_sq_eq_sum_unpackCenters]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [unpackCenters_sub, norm_sub_rev]
  rw [hdiff, hnorm_diff]; refine ⟨?_, ?_⟩
  · rw [one_div]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ by
      have hc : (1 : ℝ) ≤ (clus p j).card := by exact_mod_cast card_clus_pos hp j
      simpa using mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (inv_nonneg.2 hN_pos.le)
  · rw [← one_mul (∑ j : Fin k, ‖unpackCenters xStar j - unpackCenters y j‖ ^ 2),
      show (1 : ℝ) = (N : ℝ)⁻¹ * N by rw [inv_mul_cancel₀ hN_pos.ne'], mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hN_pos.le); rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
      (by exact_mod_cast (clus p j).card_le_univ.trans_eq (Fintype.card_fin N)) (sq_nonneg _)
/-- Local two-sided quadratic growth for `kmeansObj` around the permutation orbit of a separated
non-empty cluster solution `x*`. -/
theorem kmeansObj_local_quadGrowth {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    {a : Fin N → EuclideanSpace ℝ (Fin d)} {xStar : EuclideanSpace ℝ (Fin (k * d))}
    {p : Fin N → Fin k} (hp : Function.Surjective p)
    (hcent : ∀ j : Fin k,
      ∑ i ∈ Finset.univ.filter (p · = j), (a i - unpackCenters xStar j) = 0)
    {γ : ℝ} (hγ : 0 < γ)
    (hmargin : ∀ i : Fin N, ∀ j ≠ p i,
      ‖a i - unpackCenters xStar (p i)‖ ^ 2 + γ ≤ ‖a i - unpackCenters xStar j‖ ^ 2)
    (huniq : globalMinimizers (kmeansObj hk hN a) = centerOrbit xStar) :
    let B := (∑ i : Fin N, ∑ j : Fin k, ‖a i - unpackCenters xStar j‖) + 1
    let r := min 1 (γ / (8 * B + 2))
    HasQuadGrowth (kmeansObj hk hN a) r (2 / (N : ℝ)) 2 := by
  intro B r; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hB : 1 ≤ B := by
    have := Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin N ↦ ∑ j : Fin k,
      ‖a i - unpackCenters xStar j‖) fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [B]; linarith
  have hxStar_min := mem_globalMinimizers_iff.1 (by rw [huniq]; exact mem_centerOrbit_self xStar)
  refine hasQuadGrowth_iff.2 ⟨lt_min one_pos (div_pos hγ (by linarith)), div_pos two_pos hN_pos,
    div_le_self two_pos.le (by exact_mod_cast hN), fun x hx ↦ ?_⟩
  rw [huniq] at hx ⊢; obtain ⟨σ, hdist⟩ := infDist_centerOrbit_perm x xStar; rw [hdist] at hx ⊢
  have hperm := kmeans_ball_quad_bounds hk hN hp hcent hγ hmargin hx
  rw [kmeansObj_perm, hxStar_min] at hperm
  simpa only [show (2 / (N : ℝ)) / 2 = 1 / (N : ℝ) by ring, show (2 : ℝ) / 2 = 1 by norm_num,
    one_mul] using hperm
/-- Erratum witness for the missing square on the right-hand side of the cluster separation
condition: the linear bound `‖a - x₀‖² + γ ≤ ‖a - x₁‖` both admits non-separated configurations
and fails on genuinely well-separated large points. -/
theorem exists_kmeans_missing_sq_counterexample :
    (∃ a x₀ x₁ γ : ℝ, 0 < γ ∧ |a - x₀| ^ 2 + γ ≤ |a - x₁| ∧
      |a - x₁| ^ 2 < |a - x₀| ^ 2 + γ) ∧
    (∃ a x₀ x₁ γ : ℝ, 0 < γ ∧ |a - x₀| ^ 2 + γ ≤ |a - x₁| ^ 2 ∧
      |a - x₁| < |a - x₀| ^ 2 + γ) := by
  refine ⟨⟨0, 2 / 5, 9 / 20, 1 / 20, by norm_num, by norm_num, by norm_num⟩,
    ⟨0, 2, -3, 1, by norm_num, by norm_num, by norm_num⟩⟩
/-- Boundary witness when a cluster is empty: for `N = 1, k = 2, a = ![0]`, `x* = (0, 10)` is
a global minimizer with squared margin `100`, yet `(0, t)` is a global minimizer for every
`t : ℝ`, so `globalMinimizers ≠ centerOrbit x*` and the minimizer set is non-compact. -/
theorem exists_kmeans_empty_cluster_not_orbit :
    let a : Fin 1 → EuclideanSpace ℝ (Fin 1) := ![0]
    let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![t]
    let xStar := packCenters ![e 0, e 10]
    let f := kmeansObj (N := 1) (k := 2) (d := 1) (by norm_num) (by norm_num) a
    xStar ∈ globalMinimizers f ∧ (∀ t : ℝ, packCenters ![e 0, e t] ∈ globalMinimizers f) ∧
    globalMinimizers f ≠ centerOrbit xStar ∧ ¬ IsCompact (globalMinimizers f) := by
  intro a e xStar f
  have hf_nn (x) : 0 ≤ f x := by
    rw [show f = kmeansObj (by norm_num) (by norm_num) a from rfl, kmeansObj_apply]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
      Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _)
  have hf_line (t : ℝ) : f (packCenters ![e 0, e t]) = 0 := by
    rw [show f = kmeansObj (by norm_num) (by norm_num) a from rfl, kmeansObj_apply]
    simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
    exact le_antisymm ((Finset.inf'_le (fun j : Fin 2 ↦ ‖a 0 - unpackCenters (packCenters
      ![e 0, e t]) j‖ ^ 2) (Finset.mem_univ 0)).trans_eq
      (by rw [unpackCenters_packCenters]; simp [a, e]))
      (Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _)
  have hmin0 : globalMinVal f = 0 := le_antisymm
    ((globalMinVal_le ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ hf_nn x⟩ (packCenters ![e 0, e 0])).trans
      (hf_line 0).le) (le_globalMinVal hf_nn)
  have hall (t : ℝ) : packCenters ![e 0, e t] ∈ globalMinimizers f := by
    rw [mem_globalMinimizers_iff, hmin0, hf_line t]
  have hne : globalMinimizers f ≠ centerOrbit xStar := fun heq ↦ by
    obtain ⟨σ, hσ⟩ := mem_centerOrbit_iff.1 (heq ▸ hall 1)
    have h1 := congrArg (fun z ↦ unpackCenters z 1 0) hσ
    rw [unpackCenters_packCenters, unpackCenters_permCenters] at h1
    rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) (σ 1) with h0 | h0 <;> simp [h0, xStar, e] at h1
  refine ⟨hall 10, hall, hne, fun hcomp ↦ ?_⟩
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall 0
  have hmem := hR (hall (‖R‖ + 1)); rw [mem_closedBall_zero_iff] at hmem
  have hsq : (‖R‖ + 1) ^ 2 ≤ ‖packCenters ![e 0, e (‖R‖ + 1)]‖ ^ 2 := by
    rw [norm_sq_eq_sum_unpackCenters, Fin.sum_univ_two]
    simp only [unpackCenters_packCenters, Matrix.cons_val_zero, Matrix.cons_val_one]
    have he1 : ‖e (‖R‖ + 1)‖ ^ 2 = (‖R‖ + 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]; simp [e]
    linarith [sq_nonneg ‖e 0‖]
  linarith [le_of_sq_le_sq (norm_nonneg _) hsq, le_abs_self R, Real.norm_eq_abs R]
end KMeans

/-! ### 4. Example 9: Exponential / Soft k-Means Objectives -/
section SoftKMeans
/-- Smooth soft `k`-means objective `(1 / N) ∑ᵢ (-β⁻¹ log ∑_j exp(-β ‖aᵢ - x_j‖²))`. -/
def softKmeansObj {N k d : ℕ} (_hk : 0 < k) (_hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (beta : ℝ) (x : EuclideanSpace ℝ (Fin (k * d))) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (-beta⁻¹ * Real.log (∑ j : Fin k,
    Real.exp (-beta * ‖a i - unpackCenters x j‖ ^ 2)))
lemma softKmeansObj_def {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (beta : ℝ) :
    softKmeansObj hk hN a beta = fun x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (-beta⁻¹ * Real.log
      (∑ j : Fin k, Real.exp (-beta * ‖a i - unpackCenters x j‖ ^ 2))) := by rfl
@[simp, grind =] lemma softKmeansObj_apply {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (beta : ℝ) (x : EuclideanSpace ℝ (Fin (k * d))) :
    softKmeansObj hk hN a beta x = (N : ℝ)⁻¹ * ∑ i : Fin N, (-beta⁻¹ * Real.log
      (∑ j : Fin k, Real.exp (-beta * ‖a i - unpackCenters x j‖ ^ 2))) := by rfl
/-- The soft `k`-means objective is `C^∞` smooth on all of `ℝ^(k * d)`. -/
theorem softKmeansObj_contDiff {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (beta : ℝ) :
    ContDiff ℝ ⊤ (softKmeansObj hk hN a beta) := by
  rw [softKmeansObj_def]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ contDiff_const.mul (ContDiff.log
    (ContDiff.sum fun j _ ↦ ContDiff.exp (contDiff_const.mul ?_))
    fun x ↦ (Finset.sum_pos (fun _ _ ↦ exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩).ne'))
  simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, unpackCenters_apply]
  exact ContDiff.sum fun r _ ↦
    (contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (finProdFinEquiv (j, r))).contDiff).pow 2
/-- The soft `k`-means objective is invariant under center permutations. -/
theorem softKmeansObj_perm {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (beta : ℝ) (σ : Equiv.Perm (Fin k))
    (x : EuclideanSpace ℝ (Fin (k * d))) :
    softKmeansObj hk hN a beta (permCenters σ x) = softKmeansObj hk hN a beta x := by
  simp only [softKmeansObj_apply, unpackCenters_permCenters]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ congrArg _ (congrArg log
    (Equiv.sum_comp σ fun j ↦ exp (-beta * ‖a i - unpackCenters x j‖ ^ 2))))
/-- Uniform log-sum-exp sandwich for `β > 0`:
`kmeansObj a x - log k / β ≤ softKmeansObj a β x ≤ kmeansObj a x`. -/
theorem softKmeansObj_squeeze {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) {beta : ℝ} (hbeta : 0 < beta)
    (x : EuclideanSpace ℝ (Fin (k * d))) :
    kmeansObj hk hN a x - Real.log k / beta ≤ softKmeansObj hk hN a beta x ∧
      softKmeansObj hk hN a beta x ≤ kmeansObj hk hN a x := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hterm (i : Fin N) :
      Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun j ↦ ‖a i - unpackCenters x j‖ ^ 2) -
          log k / beta ≤
        -beta⁻¹ * log (∑ j : Fin k, exp (-beta * ‖a i - unpackCenters x j‖ ^ 2)) ∧
      -beta⁻¹ * log (∑ j : Fin k, exp (-beta * ‖a i - unpackCenters x j‖ ^ 2)) ≤
        Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun j ↦ ‖a i - unpackCenters x j‖ ^ 2) := by
    let E : Fin k → ℝ := fun j ↦ exp (-beta * ‖a i - unpackCenters x j‖ ^ 2)
    set m := Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun j ↦ ‖a i - unpackCenters x j‖ ^ 2)
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      (fun j : Fin k ↦ ‖a i - unpackCenters x j‖ ^ 2)
    have hpos : 0 < ∑ j : Fin k, E j :=
      Finset.sum_pos (fun _ _ ↦ exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hlog_lb : -beta * m ≤ log (∑ j : Fin k, E j) := by
      simpa [log_exp] using log_le_log (exp_pos _) ((show exp (-beta * m) = E j₀ by
        simp [E, m, hj₀]).trans_le (Finset.single_le_sum (f := E) (fun _ _ ↦ (exp_pos _).le)
        (Finset.mem_univ j₀)))
    have hlog_ub : log (∑ j : Fin k, E j) ≤ log k - beta * m := by
      have hsum_ub : ∑ j : Fin k, E j ≤ (k : ℝ) * exp (-beta * m) :=
        (Finset.sum_le_sum fun j _ ↦ exp_le_exp.2 (mul_le_mul_of_nonpos_left
          (show m ≤ ‖a i - unpackCenters x j‖ ^ 2 from Finset.inf'_le _ (Finset.mem_univ j))
          (by linarith))).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have h1 := log_le_log hpos hsum_ub
      rw [log_mul hk_pos.ne' (exp_pos _).ne', log_exp] at h1; linarith
    have hm1 := mul_le_mul_of_nonpos_left hlog_ub (neg_neg_of_pos (inv_pos.2 hbeta)).le
    have hm2 := mul_le_mul_of_nonneg_left (neg_le_neg hlog_lb) (inv_pos.2 hbeta).le
    rw [show -beta⁻¹ * (log k - beta * m) = m - log k / beta by field_simp [hbeta.ne']; ring] at hm1
    rw [show beta⁻¹ * -(-beta * m) = m by field_simp [hbeta.ne']] at hm2
    exact ⟨hm1, (by ring : -beta⁻¹ * log (∑ j, E j) = beta⁻¹ * -log (∑ j, E j)).trans_le hm2⟩
  rw [kmeansObj_apply, softKmeansObj_apply]
  have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    (hterm i).1) (inv_nonneg.2 hN_pos.le)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at h1
  exact ⟨h1, mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    (hterm i).2) (inv_nonneg.2 hN_pos.le)⟩
/-- Erratum witness: for `N = k = 2, d = 1` and `a = ![0, 10]`, the hard `k`-means solution
`(0, 10)` is NOT a global minimizer (nor even stationary) for `softKmeansObj a β` at any
finite `β > 0`. -/
theorem exists_softKmeans_hard_centers_not_minimizer :
    let e : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm ![t]
    let a : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![e 0, e 10]
    let xStar := packCenters ![e 0, e 10]
    xStar ∈ globalMinimizers
      (kmeansObj (N := 2) (k := 2) (d := 1) (by norm_num) (by norm_num) a) ∧
    globalMinimizers (kmeansObj (N := 2) (k := 2) (d := 1) (by norm_num) (by norm_num) a) =
      centerOrbit xStar ∧
    ∀ beta > 0, xStar ∉ globalMinimizers
      (softKmeansObj (N := 2) (k := 2) (d := 1) (by norm_num) (by norm_num) a beta) := by
  intro e a xStar
  have ha_sep : ∀ i₁ i₂ : Fin 2, i₁ ≠ i₂ →
      2 * (∑ i : Fin 2, ‖a i - (((Finset.univ.filter (fun m : Fin 2 ↦ m = i)).card : ℝ)⁻¹ •
        ∑ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ m = i), a m)‖ ^ 2) < ‖a i₁ - a i₂‖ ^ 2 := by
    intro i₁ i₂ hne; rw [Finset.sum_eq_zero (fun i _ ↦ by simp [Finset.filter_eq']), mul_zero]
    fin_cases i₁ <;> fin_cases i₂ <;> simp_all [a, e, EuclideanSpace.real_norm_sq_eq]
  obtain ⟨_, horb⟩ := kmeansObj_globalMinimizers_eq_orbit_of_separated_clusters
    (by norm_num) (by norm_num) a id Function.surjective_id ha_sep
  have hc_eq : (fun j : Fin 2 ↦ ((Finset.univ.filter (fun m : Fin 2 ↦ m = j)).card : ℝ)⁻¹ •
      ∑ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ m = j), a m) = ![e 0, e 10] := by
    funext j; fin_cases j <;> simp [Finset.filter_eq', a]
  change globalMinimizers _ = centerOrbit (packCenters fun j ↦
    ((Finset.univ.filter (fun m : Fin 2 ↦ m = j)).card : ℝ)⁻¹ •
      ∑ m ∈ Finset.univ.filter (fun m : Fin 2 ↦ m = j), a m) at horb
  rw [hc_eq] at horb
  refine ⟨by rw [horb]; exact mem_centerOrbit_self xStar, horb, fun beta hbeta hx ↦ ?_⟩
  let g : ℝ → ℝ := fun t ↦
    softKmeansObj (by norm_num) (by norm_num) a beta (packCenters ![e 0, e (10 + t)])
  have hg_min : IsMinOn g univ 0 := fun t _ ↦ by
    have hnn (y : ES (2 * 1)) :
        -(log 2 / beta) ≤ softKmeansObj (by norm_num) (by norm_num) a beta y := by
      have hk0 : 0 ≤ kmeansObj (by norm_num) (by norm_num) a y := by
        rw [kmeansObj_apply]; exact mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun _ _ ↦ Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _)
      have hsq := (softKmeansObj_squeeze (by norm_num) (by norm_num) a hbeta y).1
      simp only [Nat.cast_ofNat] at hsq; linarith
    simpa [g, xStar] using (mem_globalMinimizers_iff.1 hx).le.trans
      (globalMinVal_le ⟨-(log 2 / beta), fun _ ⟨y, hy⟩ ↦ hy ▸ hnn y⟩ _)
  have hg_eq : g = fun t ↦ (2 : ℝ)⁻¹ * (
      (-beta⁻¹ * log (exp (-beta * (0 + t * 0) ^ 2) + exp (-beta * (-10 + t * (-1)) ^ 2))) +
      (-beta⁻¹ * log (exp (-beta * (10 + t * 0) ^ 2) + exp (-beta * (0 + t * (-1)) ^ 2)))) :=
    funext fun t ↦ by
      simp only [g, softKmeansObj_apply, Nat.cast_ofNat, Fin.sum_univ_two,
        unpackCenters_packCenters,
        Matrix.cons_val_zero, Matrix.cons_val_one, a, e, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_one, PiLp.sub_apply, WithLp.equiv_symm_apply]; congr 4 <;> ring_nf
  have hd_g : HasDerivAt g (10 * exp (-100 * beta) / (1 + exp (-100 * beta))) 0 := by
    rw [hg_eq]; convert ((hasDerivAt_neg_inv_logSumExp hbeta.ne' 0 0 (-10) (-1)).fun_add
      (hasDerivAt_neg_inv_logSumExp hbeta.ne' 10 0 0 (-1))).const_mul (2 : ℝ)⁻¹ using 1
    simp only [show (-beta * (-10 : ℝ) ^ 2) = -100 * beta by ring,
      show (-beta * (10 : ℝ) ^ 2) = -100 * beta by ring]; norm_num [exp_zero]; ring
  have hderiv0 := (hg_min.isLocalMin univ_mem).deriv_eq_zero; rw [hd_g.deriv] at hderiv0
  linarith [show 0 < 10 * exp (-100 * beta) / (1 + exp (-100 * beta)) by positivity]
/-- Second-derivative formula along line segments for `softKmeansObj`. -/
theorem softKmeansObj_line_hasDeriv2 {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) {beta : ℝ} (hbeta : 0 < beta)
    (x v : EuclideanSpace ℝ (Fin (k * d))) :
    ∃ φ' φ'' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun s ↦ softKmeansObj hk hN a beta (x + s • v)) (φ' t) t) ∧
      (∀ t : ℝ, HasDerivAt φ' (φ'' t) t) ∧ ∀ t : ℝ,
        let y := x + t • v
        let pw := fun i j ↦ exp (-beta * ‖a i - unpackCenters y j‖ ^ 2) /
          ∑ m : Fin k, exp (-beta * ‖a i - unpackCenters y m‖ ^ 2)
        let h' := fun i j ↦ -2 * inner ℝ (a i - unpackCenters y j) (unpackCenters v j)
        φ'' t = (N : ℝ)⁻¹ * ∑ i : Fin N, (∑ j : Fin k, pw i j * (2 * ‖unpackCenters v j‖ ^ 2) -
          beta * ∑ j : Fin k, pw i j * (h' i j - ∑ m : Fin k, pw i m * h' i m) ^ 2) := by
  let h (i : Fin N) (j : Fin k) (t : ℝ) := ‖a i - unpackCenters x j‖ ^ 2 -
    2 * inner ℝ (a i - unpackCenters x j) (unpackCenters v j) * t +
    ‖unpackCenters v j‖ ^ 2 * t ^ 2
  let h' (i : Fin N) (j : Fin k) (t : ℝ) :=
    -2 * inner ℝ (a i - unpackCenters (x + t • v) j) (unpackCenters v j)
  have hu (i : Fin N) (j : Fin k) (t : ℝ) : a i - unpackCenters (x + t • v) j =
      (a i - unpackCenters x j) - t • unpackCenters v j := by ext r; simp; ring
  have heq (i j t) : ‖a i - unpackCenters (x + t • v) j‖ ^ 2 = h i j t := by
    rw [hu, norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
    simp [h]; ring
  have h'eq (i j t) : h' i j t = -2 * inner ℝ (a i - unpackCenters x j) (unpackCenters v j) +
      2 * ‖unpackCenters v j‖ ^ 2 * t := by
    rw [show h' i j t = -2 * inner ℝ (a i - unpackCenters (x + t • v) j) (unpackCenters v j)
      from rfl, hu, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]; simp; ring
  have hd_h (i j t) : HasDerivAt (h i j) (h' i j t) t := by
    rw [h'eq]; convert (((hasDerivAt_const t _).fun_sub ((hasDerivAt_id' t).const_mul _)).fun_add
      ((hasDerivAt_pow 2 t).const_mul _)) using 1; ring
  have hd_h' (i j t) : HasDerivAt (h' i j) (2 * ‖unpackCenters v j‖ ^ 2) t := by
    rw [show h' i j = fun s ↦ -2 * inner ℝ (a i - unpackCenters x j) (unpackCenters v j) +
      2 * ‖unpackCenters v j‖ ^ 2 * s from funext (h'eq i j)]
    convert (hasDerivAt_const t _).fun_add ((hasDerivAt_id' t).const_mul _) using 1; ring
  let E (i j t) := exp (-beta * h i j t); let Z (i t) := ∑ j : Fin k, E i j t
  let pw (i j t) := E i j t / Z i t
  have hZ (i t) : 0 < Z i t := Finset.sum_pos (fun _ _ ↦ exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hd_E (i j t) : HasDerivAt (E i j) (-beta * h' i j t * E i j t) t := by
    convert ((hd_h i j t).const_mul (-beta)).exp using 1; ring
  have hd_p (i j t) : HasDerivAt (pw i j)
      (beta * pw i j t * ((∑ m : Fin k, pw i m t * h' i m t) - h' i j t)) t := by
    convert (hd_E i j t).fun_div (HasDerivAt.fun_sum (u := Finset.univ) fun _ _ ↦ hd_E i _ t)
      (hZ i t).ne' using 1
    simp only [pw, Z, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [show ∑ m : Fin k, -beta * h' i m t * E i m t = -beta * ∑ m, E i m t * h' i m t by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hne : ∑ j : Fin k, E i j t ≠ 0 := (hZ i t).ne'; field_simp [hne]; ring
  refine ⟨fun t ↦ (N : ℝ)⁻¹ * ∑ i, ∑ j, pw i j t * h' i j t, fun t ↦ (N : ℝ)⁻¹ * ∑ i,
      (∑ j, pw i j t * (2 * ‖unpackCenters v j‖ ^ 2) -
        beta * ∑ j, pw i j t * (h' i j t - ∑ m, pw i m t * h' i m t) ^ 2), fun t ↦ ?_,
      fun t ↦ ?_, fun t ↦ by simp only [pw, Z, E, heq, h']⟩
  · rw [show (fun s ↦ softKmeansObj hk hN a beta (x + s • v)) =
        fun s ↦ (N : ℝ)⁻¹ * ∑ i, (-beta⁻¹ * log (Z i s)) from
      funext fun s ↦ by simp only [softKmeansObj_apply, Z, E, heq]]
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_).const_mul _
    convert ((HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hd_E i j t).log
      (hZ i t).ne').const_mul (-beta⁻¹) using 1
    simp only [pw, Z, div_eq_mul_inv]; rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hbeta.ne']
  · refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_).const_mul _
    convert HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hd_p i j t).fun_mul (hd_h' i j t)
      using 1
    have hp1 := prob_sum_one (fun j ↦ E i j t) (hZ i t)
    have hvar : ∑ j, pw i j t * (h' i j t - ∑ m, pw i m t * h' i m t) ^ 2 =
        ∑ j, pw i j t * h' i j t ^ 2 - (∑ m, pw i m t * h' i m t) ^ 2 := by
      simpa only [sub_zero] using prob_var_eq hp1 (c := 0)
    set mi := ∑ m, pw i m t * h' i m t
    have h1 : ∑ j, beta * pw i j t * (mi - h' i j t) * h' i j t =
        beta * (mi ^ 2 - ∑ j, pw i j t * h' i j t ^ 2) := by
      simp_rw [show ∀ j, beta * pw i j t * (mi - h' i j t) * h' i j t =
        beta * mi * (pw i j t * h' i j t) - beta * (pw i j t * h' i j t ^ 2) from fun _ ↦ by ring,
        Finset.sum_sub_distrib, ← Finset.mul_sum]; change beta * mi * mi - _ = _; ring
    rw [hvar, Finset.sum_add_distrib, h1]; ring
/-- Global `2`-smoothness (`(-2)`-strong convexity of `-softKmeansObj`) for `β > 0`. -/
theorem softKmeansObj_strongConvexOn_neg {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) {beta : ℝ} (hbeta : 0 < beta) :
    StrongConvexOn Set.univ (-2 : ℝ) (-softKmeansObj hk hN a beta) := by
  refine strongConvexOn_neg_of_line_hasDeriv2 convex_univ fun x _ y _ ↦ ?_
  obtain ⟨φ', φ'', h1, h2, hd2⟩ := softKmeansObj_line_hasDeriv2 hk hN a hbeta x (y - x)
  refine ⟨φ', φ'', h1, h2, fun t _ ↦ ?_⟩; dsimp only at hd2; rw [hd2 t]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.2 hN_pos.le)).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hN_pos.ne', one_mul])
  set Z := ∑ m : Fin k, exp (-beta * ‖a i - unpackCenters (x + t • (y - x)) m‖ ^ 2)
  have hZ : 0 < Z := Finset.sum_pos (fun _ _ ↦ exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hp1 := prob_sum_one (fun j ↦ exp (-beta * ‖a i - unpackCenters (x + t • (y - x)) j‖ ^ 2)) hZ
  have hle : ∑ j : Fin k, (exp (-beta * ‖a i - unpackCenters (x + t • (y - x)) j‖ ^ 2) / Z) *
      (2 * ‖unpackCenters (y - x) j‖ ^ 2) ≤ 2 * ‖y - x‖ ^ 2 :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_unpackCenters_le (y - x) j) 2) zero_le_two)
      (div_nonneg (exp_pos _).le hZ.le)).trans_eq (by rw [← Finset.sum_mul, hp1, one_mul])
  have hnn : 0 ≤ beta * ∑ j : Fin k,
      (exp (-beta * ‖a i - unpackCenters (x + t • (y - x)) j‖ ^ 2) / Z) *
      (-2 * inner ℝ (a i - unpackCenters (x + t • (y - x)) j) (unpackCenters (y - x) j) -
        ∑ m : Fin k, (exp (-beta * ‖a i - unpackCenters (x + t • (y - x)) m‖ ^ 2) / Z) *
        (-2 * inner ℝ (a i - unpackCenters (x + t • (y - x)) m) (unpackCenters (y - x) m))) ^ 2 :=
    mul_nonneg hbeta.le (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (div_nonneg (exp_pos _).le hZ.le) (sq_nonneg _))
  linarith
private lemma exp_neg_poly_bound {u : ℝ} (hu : 0 < u) : u * exp (-u) ≤ 4 / u := by
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ u / 2)
    (by linarith [add_one_le_exp (u / 2)] : u / 2 ≤ exp (u / 2)) 2
  rw [← exp_nat_mul, show (2 : ℕ) * (u / 2) = u by ring] at hsq
  have hinv : exp (-u) ≤ 4 / u ^ 2 := by
    rw [exp_neg, le_div_iff₀ (sq_pos_of_pos hu), inv_mul_eq_div, div_le_iff₀ (exp_pos _)]; linarith
  exact (mul_le_mul_of_nonneg_left hinv hu.le).trans_eq (by field_simp [hu.ne'])
private lemma softmax_var_le_off {k : ℕ} {p h' : Fin k → ℝ} (j₀ : Fin k)
    (hp_sum : ∑ j : Fin k, p j = 1) {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hoff : ∀ j ≠ j₀, p j ≤ ε ∧ (h' j - h' j₀) ^ 2 ≤ M) :
    ∑ j : Fin k, p j * (h' j - ∑ m : Fin k, p m * h' m) ^ 2 ≤ (k : ℝ) * ε * M := by
  rw [prob_var_eq hp_sum (h' j₀)]
  have her : ∑ j : Fin k, p j * (h' j - h' j₀) ^ 2 =
      ∑ j ∈ Finset.univ.erase j₀, p j * (h' j - h' j₀) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ p j * (h' j - h' j₀) ^ 2)
      (Finset.mem_univ j₀)]; simp
  have hcard : ((Finset.univ.erase j₀).card : ℝ) ≤ k := by
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
  have hle : ∑ j ∈ Finset.univ.erase j₀, p j * (h' j - h' j₀) ^ 2 ≤
      ((Finset.univ.erase j₀).card : ℝ) * (ε * M) :=
    (Finset.sum_le_sum fun j hj ↦ mul_le_mul (hoff j (Finset.mem_erase.1 hj).1).1
      (hoff j (Finset.mem_erase.1 hj).1).2 (sq_nonneg _) hε).trans_eq (by simp)
  nlinarith [sq_nonneg (∑ m : Fin k, p m * h' m - h' j₀),
    mul_le_mul_of_nonneg_right hcard (mul_nonneg hε hM)]
private lemma softKmeans_strongConvex_ball {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    {a : Fin N → ES d} {xStar : ES (k * d)} {p : Fin N → Fin k} (hp : Function.Surjective p)
    {γ r₀ B beta : ℝ} (hγ : 0 < γ) (hr₀_pos : 0 < r₀) (hr₀_le1 : r₀ ≤ 1)
    (hB : ∀ i : Fin N, ∀ j : Fin k, ‖a i - unpackCenters xStar j‖ ≤ B)
    (hr₀_margin : (4 * B + 1) * r₀ ≤ γ / 2)
    (hmargin : ∀ i : Fin N, ∀ j ≠ p i,
      ‖a i - unpackCenters xStar (p i)‖ ^ 2 + γ ≤ ‖a i - unpackCenters xStar j‖ ^ 2)
    (hb1 : 8 * (k : ℝ) / γ ≤ beta)
    (hb2 : 32 * (N : ℝ) * (k : ℝ) * (4 * (B + 1)) ^ 2 / γ ^ 2 ≤ beta) :
    StrongConvexOn (closedBall xStar r₀) (1 / (N : ℝ)) (softKmeansObj hk hN a beta) := by
  have hB_nn : 0 ≤ B := (norm_nonneg _).trans (hB ⟨0, hN⟩ ⟨0, hk⟩)
  have hbeta_pos : 0 < beta := (div_pos (by positivity) hγ).trans_le hb1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  set M1 : ℝ := 4 * (B + 1)
  refine strongConvexOn_of_line_hasDeriv2 (convex_closedBall xStar r₀) fun x hx y hy ↦ ?_
  obtain ⟨φ', φ'', h1, h2, hd2⟩ := softKmeansObj_line_hasDeriv2 hk hN a hbeta_pos x (y - x)
  refine ⟨φ', φ'', h1, h2, fun t ht ↦ ?_⟩; dsimp only at hd2; rw [hd2 t]; set z := x + t • (y - x)
  have hz_norm (j : Fin k) : ‖unpackCenters xStar j - unpackCenters z j‖ ≤ r₀ :=
    (unpackCenters_sub xStar z j ▸ norm_unpackCenters_le (xStar - z) j).trans
      (by rw [norm_sub_rev]; exact line_mem_closedBall hx hy ht.1 ht.2)
  have hgap_z i j (hjp : j ≠ p i) :
      ‖a i - unpackCenters z (p i)‖ ^ 2 + γ / 2 ≤ ‖a i - unpackCenters z j‖ ^ 2 :=
    perturb_sq_margin (hB i (p i)) (hB i j) (hz_norm (p i)) (hz_norm j)
      (by nlinarith [show r₀ ^ 2 ≤ r₀ by nlinarith]) (by linarith [hmargin i j hjp])
  have hk_exp : (k : ℝ) * exp (-(beta * γ / 2)) ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hb1 hγ.le
    rw [show 8 * (k : ℝ) / γ * γ = 8 * (k : ℝ) by field_simp [hγ.ne']] at h1
    have hinv : exp (-(beta * γ / 2)) ≤ (4 * (k : ℝ))⁻¹ := by
      rw [exp_neg]; exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp (beta * γ / 2)])
    linarith [mul_le_mul_of_nonneg_left hinv hk_pos.le,
      show (k : ℝ) * (4 * (k : ℝ))⁻¹ = 1 / 4 by field_simp [hk_pos.ne']]
  have hbeta_exp : beta * (k : ℝ) * exp (-(beta * γ / 2)) * M1 ^ 2 ≤ 1 / (2 * (N : ℝ)) := by
    have hbe : beta * exp (-(beta * γ / 2)) ≤ 16 / (beta * γ ^ 2) := by
      rw [show beta * exp (-(beta * γ / 2)) = (2 / γ) * ((beta * γ / 2) * exp (-(beta * γ / 2)))
        by field_simp [hγ.ne']]
      exact (mul_le_mul_of_nonneg_left (exp_neg_poly_bound (by positivity : 0 < beta * γ / 2))
        (by positivity : 0 ≤ 2 / γ)).trans_eq (by field_simp [hγ.ne', hbeta_pos.ne']; ring)
    have h16 : 16 / (beta * γ ^ 2) * ((k : ℝ) * M1 ^ 2) ≤ 1 / (2 * (N : ℝ)) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right hb2 (sq_nonneg γ)
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hγ).ne'] at h2; linarith
    linarith [mul_le_mul_of_nonneg_right hbe (by positivity : 0 ≤ (k : ℝ) * M1 ^ 2)]
  have hterm (i : Fin N) :
      let Z := ∑ m : Fin k, exp (-beta * ‖a i - unpackCenters z m‖ ^ 2)
      let pw : Fin k → ℝ := fun j ↦ exp (-beta * ‖a i - unpackCenters z j‖ ^ 2) / Z
      let h' : Fin k → ℝ := fun j ↦ -2 * inner ℝ (a i - unpackCenters z j) (unpackCenters (y - x) j)
      2 * (3 / 4 : ℝ) * ‖unpackCenters (y - x) (p i)‖ ^ 2 - 1 / (2 * (N : ℝ)) * ‖y - x‖ ^ 2 ≤
        (∑ j, pw j * (2 * ‖unpackCenters (y - x) j‖ ^ 2)) -
          beta * ∑ j, pw j * (h' j - ∑ m, pw m * h' m) ^ 2 := by
    intro Z pw h'
    have hZ : 0 < Z := Finset.sum_pos (fun _ _ ↦ exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hp_nn j : 0 ≤ pw j := div_nonneg (exp_pos _).le hZ.le
    have hp_sum := prob_sum_one (fun j ↦ exp (-beta * ‖a i - unpackCenters z j‖ ^ 2)) hZ
    have hp_off j (hjp : j ≠ p i) : pw j ≤ exp (-(beta * γ / 2)) := by
      refine ((div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) (Finset.single_le_sum
        (f := fun m : Fin k ↦ exp (-beta * ‖a i - unpackCenters z m‖ ^ 2))
        (fun _ _ ↦ (exp_pos _).le) (Finset.mem_univ (p i)))).trans_eq
        (Real.exp_sub _ _).symm).trans (exp_le_exp.2 ?_)
      linarith [mul_le_mul_of_nonneg_left (hgap_z i j hjp) hbeta_pos.le]
    have hp_main : (3 / 4 : ℝ) ≤ pw (p i) := by
      have h1 : ∑ j ∈ Finset.univ.erase (p i), pw j ≤
          ((Finset.univ.erase (p i)).card : ℝ) * exp (-(beta * γ / 2)) :=
        (Finset.sum_le_sum fun j hj ↦ hp_off j (Finset.mem_erase.1 hj).1).trans_eq (by simp)
      have hc : ((Finset.univ.erase (p i)).card : ℝ) ≤ k := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      have hadd := Finset.add_sum_erase Finset.univ pw (Finset.mem_univ (p i)); rw [hp_sum] at hadd
      linarith [h1.trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)]
    have hquad_lb : 2 * (3 / 4 : ℝ) * ‖unpackCenters (y - x) (p i)‖ ^ 2 ≤
        ∑ j, pw j * (2 * ‖unpackCenters (y - x) j‖ ^ 2) := by
      have h1 := Finset.single_le_sum (f := fun j ↦ pw j * (2 * ‖unpackCenters (y - x) j‖ ^ 2))
        (fun j _ ↦ mul_nonneg (hp_nn j) (by positivity)) (Finset.mem_univ (p i))
      linarith [mul_le_mul_of_nonneg_right hp_main
        (by positivity : 0 ≤ 2 * ‖unpackCenters (y - x) (p i)‖ ^ 2)]
    have hdiff_ub (j : Fin k) : (h' j - h' (p i)) ^ 2 ≤ M1 ^ 2 * ‖y - x‖ ^ 2 := by
      have hvec (m : Fin k) : |h' m| ≤ 2 * (B + 1) * ‖y - x‖ := by
        have hau : ‖a i - unpackCenters z m‖ ≤ B + 1 :=
          (show a i - unpackCenters z m = (a i - unpackCenters xStar m) +
            (unpackCenters xStar m - unpackCenters z m) by abel) ▸
            (norm_add_le _ _).trans (add_le_add (hB i m) ((hz_norm m).trans hr₀_le1))
        rw [show h' m = -2 * inner ℝ (a i - unpackCenters z m) (unpackCenters (y - x) m) from rfl,
          abs_mul, abs_neg, abs_two]
        linarith [abs_real_inner_le_norm (a i - unpackCenters z m) (unpackCenters (y - x) m),
          mul_le_mul hau (norm_unpackCenters_le (y - x) m) (norm_nonneg _) (by positivity)]
      simpa [mul_pow, M1] using pow_le_pow_left₀ (abs_nonneg _)
        (by linarith [abs_sub (h' j) (h' (p i)), hvec j, hvec (p i)] :
          |h' j - h' (p i)| ≤ 4 * (B + 1) * ‖y - x‖) 2
    have hvar_ub : beta * ∑ j, pw j * (h' j - ∑ m, pw m * h' m) ^ 2 ≤
        1 / (2 * (N : ℝ)) * ‖y - x‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left (softmax_var_le_off (p i) hp_sum (exp_pos _).le
        (by positivity) fun j hjp ↦ ⟨hp_off j hjp, hdiff_ub j⟩) hbeta_pos.le
      linarith [mul_le_mul_of_nonneg_right hbeta_exp (sq_nonneg ‖y - x‖)]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
    (inv_nonneg.2 hN_pos.le))
  have hnorm_ge : ‖y - x‖ ^ 2 ≤ ∑ i : Fin N, ‖unpackCenters (y - x) (p i)‖ ^ 2 := by
    rw [← Finset.sum_fiberwise Finset.univ p fun i ↦ ‖unpackCenters (y - x) (p i)‖ ^ 2,
      norm_sq_eq_sum_unpackCenters]
    refine Finset.sum_le_sum fun j _ ↦ ?_; obtain ⟨i₀, hi₀⟩ := hp j
    have hc : (1 : ℝ) ≤ (Finset.univ.filter (p · = j)).card := by
      exact_mod_cast Finset.card_pos.2 ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
    rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
      nsmul_eq_mul]; simpa using mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hsum_lhs : (N : ℝ)⁻¹ * ∑ i : Fin N, (2 * (3 / 4 : ℝ) * ‖unpackCenters (y - x) (p i)‖ ^ 2 -
      1 / (2 * (N : ℝ)) * ‖y - x‖ ^ 2) = (3 / 2 : ℝ) * (N : ℝ)⁻¹ *
      ∑ i : Fin N, ‖unpackCenters (y - x) (p i)‖ ^ 2 - 1 / (2 * (N : ℝ)) * ‖y - x‖ ^ 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; field_simp [hN_pos.ne']; ring
  rw [hsum_lhs]
  have hlin : (1 / (N : ℝ)) * ‖y - x‖ ^ 2 = (3 / 2 : ℝ) * (N : ℝ)⁻¹ * ‖y - x‖ ^ 2 -
      1 / (2 * (N : ℝ)) * ‖y - x‖ ^ 2 := by field_simp [hN_pos.ne']; ring
  linarith [mul_le_mul_of_nonneg_left hnorm_ge (by positivity : 0 ≤ (3 / 2 : ℝ) * (N : ℝ)⁻¹)]
/-- Repaired large-`β` theorem for soft `k`-means: around a separated non-empty cluster
solution `x*`, for all sufficiently large `β ≥ β₀`, `softKmeansObj` is locally strongly convex
and `2`-smooth near a unique shifted minimizer `x*_β`, satisfies `HasQuadGrowth` around
`centerOrbit (x*_β)`, and satisfies `x*_β → x*` as `β → ∞`. -/
theorem softKmeansObj_large_beta_quadGrowth {N k d : ℕ} (hk : 0 < k) (hN : 0 < N)
    {a : Fin N → EuclideanSpace ℝ (Fin d)} {p : Fin N → Fin k} (hp : Function.Surjective p)
    (hsep : ∀ i₁ i₂, p i₁ ≠ p i₂ →
      2 * (∑ i : Fin N, ‖a i - (((Finset.univ.filter (p · = p i)).card : ℝ)⁻¹ •
        ∑ m ∈ Finset.univ.filter (p · = p i), a m)‖ ^ 2) < ‖a i₁ - a i₂‖ ^ 2)
    {γ : ℝ} (hγ : 0 < γ)
    (hmargin : ∀ i : Fin N, ∀ j ≠ p i,
      ‖a i - (((Finset.univ.filter (p · = p i)).card : ℝ)⁻¹ •
        ∑ m ∈ Finset.univ.filter (p · = p i), a m)‖ ^ 2 + γ ≤
      ‖a i - (((Finset.univ.filter (p · = j)).card : ℝ)⁻¹ •
        ∑ m ∈ Finset.univ.filter (p · = j), a m)‖ ^ 2) :
    let cStar : Fin k → EuclideanSpace ℝ (Fin d) := fun j ↦
      ((Finset.univ.filter (p · = j)).card : ℝ)⁻¹ •
        ∑ m ∈ Finset.univ.filter (p · = j), a m
    let xStar := packCenters cStar
    ∃ (beta0 r : ℝ) (xBeta : ℝ → EuclideanSpace ℝ (Fin (k * d))),
      0 < beta0 ∧ 0 < r ∧ (∀ beta ≥ beta0,
        globalMinimizers (softKmeansObj hk hN a beta) = centerOrbit (xBeta beta) ∧
        HasQuadGrowth (softKmeansObj hk hN a beta) r (1 / (N : ℝ)) 2) ∧
      Filter.Tendsto xBeta Filter.atTop (𝓝 xStar) := by
  intro cStar xStar
  obtain ⟨G, hG_pos, hcent, _, _, hgap_far⟩ := kmeans_separated_energy_gap hk hN hp hsep
  have hkm := kmeansObj_globalMinimizers_eq_orbit_of_separated_clusters hk hN a p hp hsep
  dsimp only at hkm hcent hgap_far
  set B : ℝ := (∑ i : Fin N, ∑ j : Fin k, ‖a i - cStar j‖) + 1
  have hB : 1 ≤ B := le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) le_rfl
  set r₀ : ℝ := min 1 (min (√G) (γ / (8 * B + 4)))
  have hr₀_pos : 0 < r₀ := lt_min one_pos (lt_min (sqrt_pos.2 hG_pos) (div_pos hγ (by linarith)))
  have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
  have hr₀_G : r₀ ^ 2 ≤ G := (pow_le_pow_left₀ hr₀_pos.le
    ((min_le_right _ _).trans (min_le_left _ _)) 2).trans_eq (sq_sqrt hG_pos.le)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set B0 : ℝ := 8 * (N : ℝ) * max (log k) 1 / r₀ ^ 2; set B1 : ℝ := 8 * (k : ℝ) / γ
  set B2 : ℝ := 32 * (N : ℝ) * (k : ℝ) * (4 * (B + 1)) ^ 2 / γ ^ 2
  set beta0 : ℝ := max (max B0 B1) B2 + 1
  have hbeta0_pos : 0 < beta0 := by
    have : 0 ≤ B0 := by positivity
    linarith [(le_max_left B0 B1).trans (le_max_left _ B2)]
  have hB_ij (i j) : ‖a i - unpackCenters xStar j‖ ≤ B := by
    rw [show xStar = packCenters cStar from rfl, unpackCenters_packCenters]
    have h1 := Finset.single_le_sum (f := fun m : Fin k ↦ ‖a i - cStar m‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (f := fun s : Fin N ↦ ∑ m : Fin k, ‖a s - cStar m‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
    dsimp only [B]; linarith
  have hcent_u j : ∑ i ∈ Finset.univ.filter (p · = j), (a i - unpackCenters xStar j) = 0 := by
    simpa [xStar, unpackCenters_packCenters] using hcent j
  have hm_u i j (h : j ≠ p i) :
      ‖a i - unpackCenters xStar (p i)‖ ^ 2 + γ ≤ ‖a i - unpackCenters xStar j‖ ^ 2 := by
    simpa [xStar, unpackCenters_packCenters] using hmargin i j h
  have hr₀_m : (4 * B + 1) * r₀ ≤ γ / 2 := by
    linarith [(le_div_iff₀ (by linarith : 0 < 8 * B + 4)).1
      (((min_le_right _ _).trans (min_le_right _ _)) : r₀ ≤ γ / (8 * B + 4))]
  choose xBeta hxBeta_mem hxBeta_min using fun beta : ℝ ↦
    (isCompact_closedBall xStar r₀).exists_isMinOn ⟨xStar, mem_closedBall_self hr₀_pos.le⟩
      (softKmeansObj_contDiff hk hN a beta).continuous.continuousOn
  have hxStar_km : kmeansObj hk hN a xStar = globalMinVal (kmeansObj hk hN a) := by
    rw [← mem_globalMinimizers_iff, hkm.2]; exact mem_centerOrbit_self xStar
  have hxBeta_dist (beta) (hbeta : beta0 ≤ beta) :
      ‖xBeta beta - xStar‖ ^ 2 ≤ (N : ℝ) * log k / beta := by
    have hbeta_pos := hbeta0_pos.trans_le hbeta
    have hxb_r : ‖xBeta beta - xStar‖ ≤ min 1 (γ / (8 * ((∑ i : Fin N, ∑ j : Fin k,
        ‖a i - unpackCenters xStar j‖) + 1) + 2)) := by
      have hxb := mem_closedBall.1 (hxBeta_mem beta); rw [dist_eq_norm] at hxb
      refine hxb.trans (le_min hr₀_le1 (((min_le_right _ _).trans (min_le_right _ _)).trans
        (div_le_div_of_nonneg_left hγ.le (by positivity) ?_)))
      rw [show (∑ i : Fin N, ∑ j : Fin k, ‖a i - unpackCenters xStar j‖) + 1 = B by
        simp [B, xStar, unpackCenters_packCenters]]; linarith
    have h4 := (kmeans_ball_quad_bounds hk hN hp hcent_u hγ hm_u hxb_r).1
    have hxb_min : softKmeansObj hk hN a beta (xBeta beta) ≤ softKmeansObj hk hN a beta xStar :=
      hxBeta_min beta (mem_closedBall_self hr₀_pos.le)
    have hdiv_le : (N : ℝ)⁻¹ * ‖xBeta beta - xStar‖ ^ 2 ≤ log k / beta := by
      rw [one_div] at h4; linarith [(softKmeansObj_squeeze hk hN a hbeta_pos (xBeta beta)).1,
        (softKmeansObj_squeeze hk hN a hbeta_pos xStar).2]
    have hmul := mul_le_mul_of_nonneg_left hdiv_le hN_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hN_pos.ne', one_mul] at hmul; simpa [mul_div_assoc] using hmul
  refine ⟨beta0, r₀ / 2, xBeta, hbeta0_pos, half_pos hr₀_pos, fun beta hbeta ↦ ?_, ?_⟩
  · have hbeta_pos := hbeta0_pos.trans_le hbeta
    have hb0 : B0 < beta := by
      have := (le_max_left B0 B1).trans (le_max_left _ B2); dsimp only [beta0] at hbeta; linarith
    have h_sc := softKmeans_strongConvex_ball (beta := beta) hk hN hp hγ hr₀_pos hr₀_le1 hB_ij
      hr₀_m hm_u
      (by have := (le_max_right B0 B1).trans (le_max_left _ B2); dsimp only [beta0] at hbeta
          linarith)
      (by have := le_max_right (max B0 B1) B2; dsimp only [beta0] at hbeta; linarith)
    have h_ub := softKmeansObj_strongConvexOn_neg hk hN a hbeta_pos
    have hb2' : 8 * (N : ℝ) * max (log k) 1 < beta * r₀ ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hr₀_pos)).1 hb0
    have hxb_lt : ‖xBeta beta - xStar‖ < r₀ / 2 := by
      have hmax := mul_le_mul_of_nonneg_left (le_max_left (log k) 1) hN_pos.le
      exact (sqrt_sq (norm_nonneg _)).symm.trans_lt ((Real.sqrt_lt_sqrt (sq_nonneg _)
        ((hxBeta_dist beta hbeta).trans_lt ((div_lt_iff₀ hbeta_pos).2 (by nlinarith)))).trans_eq
        (sqrt_sq (half_pos hr₀_pos).le))
    have hfar_gt (x) (hxd : r₀ ≤ infDist x (centerOrbit xStar)) :
        softKmeansObj hk hN a beta (xBeta beta) < softKmeansObj hk hN a beta x := by
      have h1 := mul_le_mul_of_nonneg_left (le_max_left (log k) 1) (by positivity : 0 ≤ 8 * (N : ℝ))
      have hlog_lt : log k / beta < (N : ℝ)⁻¹ * r₀ ^ 2 := by
        rw [div_lt_iff₀ hbeta_pos, inv_mul_eq_div, div_mul_eq_mul_div, lt_div_iff₀ hN_pos]
        nlinarith [sq_pos_of_pos hr₀_pos]
      have hxb_min : softKmeansObj hk hN a beta (xBeta beta) ≤ softKmeansObj hk hN a beta xStar :=
        hxBeta_min beta (mem_closedBall_self hr₀_pos.le)
      linarith [hgap_far r₀ hr₀_pos hr₀_G x hxd, (softKmeansObj_squeeze hk hN a hbeta_pos x).1,
        (softKmeansObj_squeeze hk hN a hbeta_pos xStar).2, hxStar_km, hkm.1]
    have horb_eq {x} (h : x ∈ centerOrbit (xBeta beta)) :
        softKmeansObj hk hN a beta x = softKmeansObj hk hN a beta (xBeta beta) := by
      obtain ⟨τ, rfl⟩ := mem_centerOrbit_iff.1 h; rw [softKmeansObj_perm]
    have hglob_eq (x) : softKmeansObj hk hN a beta (xBeta beta) ≤ softKmeansObj hk hN a beta x ∧
        (softKmeansObj hk hN a beta x = softKmeansObj hk hN a beta (xBeta beta) ↔
          x ∈ centerOrbit (xBeta beta)) := by
      by_cases hxd : infDist x (centerOrbit xStar) ≤ r₀
      · obtain ⟨σ, hdist⟩ := infDist_centerOrbit_perm x xStar; rw [hdist] at hxd
        have hmem_ball : permCenters σ⁻¹ x ∈ closedBall xStar r₀ :=
          mem_closedBall.2 (by rwa [dist_eq_norm])
        have hle : softKmeansObj hk hN a beta (xBeta beta) ≤
            softKmeansObj hk hN a beta (permCenters σ⁻¹ x) := hxBeta_min beta hmem_ball
        rw [softKmeansObj_perm] at hle; refine ⟨hle, ⟨fun heq ↦ ?_, horb_eq⟩⟩
        have huniq := eq_of_isMinOn_strongConvexOn (one_div_pos.2 hN_pos) h_sc
          (hxBeta_mem beta) (hxBeta_min beta) hmem_ball (by rw [softKmeansObj_perm, heq])
        refine mem_centerOrbit_iff.2 ⟨σ, ?_⟩
        have hsym := permCenters_symm σ⁻¹ x; rw [inv_inv] at hsym; rw [← hsym, huniq]
      · have hgt := hfar_gt x (le_of_not_ge hxd)
        exact ⟨hgt.le, ⟨fun heq ↦ absurd heq hgt.ne', fun h ↦ absurd (horb_eq h) hgt.ne'⟩⟩
    have hminval : globalMinVal (softKmeansObj hk hN a beta) =
        softKmeansObj hk hN a beta (xBeta beta) :=
      le_antisymm (globalMinVal_le ⟨_, fun _ ⟨x, hx⟩ ↦ hx ▸ (hglob_eq x).1⟩ (xBeta beta))
        (le_globalMinVal fun x ↦ (hglob_eq x).1)
    have hset : globalMinimizers (softKmeansObj hk hN a beta) = centerOrbit (xBeta beta) := by
      ext x; rw [mem_globalMinimizers_iff, hminval]; exact (hglob_eq x).2
    have hdiff_xb : DifferentiableAt ℝ (softKmeansObj hk hN a beta) (xBeta beta) :=
      (softKmeansObj_contDiff hk hN a beta).differentiable (by simp) (xBeta beta)
    refine ⟨hset, hasQuadGrowth_iff.2 ⟨half_pos hr₀_pos, one_div_pos.2 hN_pos,
      (div_le_one hN_pos).2 (by exact_mod_cast hN) |>.trans (by norm_num), fun x hx ↦ ?_⟩⟩
    rw [hset] at hx ⊢; obtain ⟨σ, hdist⟩ := infDist_centerOrbit_perm x (xBeta beta)
    rw [hdist] at hx ⊢
    have hperm_mem : permCenters σ⁻¹ x ∈ closedBall xStar r₀ := mem_closedBall.2 (by
      rw [dist_eq_norm]
      have htri := norm_add_le (permCenters σ⁻¹ x - xBeta beta) (xBeta beta - xStar)
      rw [sub_add_sub_cancel] at htri; linarith)
    have hbounds := quadBounds_of_strongConvexOn_crit h_sc
      (strongConvexOn_subset (convex_closedBall xStar r₀) (subset_univ _) h_ub)
      (hxBeta_mem beta) hperm_mem hdiff_xb
      (gradient_eq_zero_of_isMin hdiff_xb fun y ↦ (hglob_eq y).1)
    rwa [softKmeansObj_perm, ← hminval] at hbounds
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      rw [← Real.sqrt_zero]; exact Real.continuous_sqrt.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (N : ℝ) * max (log k) 0)).div_atTop tendsto_id))
    filter_upwards [eventually_ge_atTop beta0] with beta hbeta
    have hsq := (hxBeta_dist beta hbeta).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left (log k) 0) hN_pos.le) (hbeta0_pos.trans_le hbeta).le)
    refine le_of_sq_le_sq (sqrt_nonneg _) ?_; dsimp only [Function.comp_def, id_eq]
    rwa [sq_sqrt (div_nonneg (mul_nonneg hN_pos.le (le_max_right _ _))
      (hbeta0_pos.trans_le hbeta).le)]
end SoftKMeans

end Papers.arxiv_2511_11122
end
