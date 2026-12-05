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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2511_11122.Defs
public import Papers.arxiv_2511_11122.OptimizationExamples

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Matrix Factorization and Hyperbola Symmetry Examples
Formalization of Section 5.4 Examples 5 and 6 (`main.tex:1756-1770`) of Huang, Kalise, and
Kouhkouh (`arXiv:2511.11122`, standard Lean axioms): matrix factorization (`matFactorObj`) and
hyperbola symmetry loss (`hyperbolaObj`), together with bounded-ball quadratic growth and
global/degenerate failure witnesses. -/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open Real (exp log sqrt exp_pos exp_le_exp exp_zero exp_neg exp_nat_mul log_le_log log_exp
  log_mul add_one_le_exp sq_sqrt sqrt_sq sqrt_pos sqrt_nonneg)
open scoped Topology NNReal ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2511_11122

/-! ### Shared Helpers: Hyperbola Geometry -/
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
private lemma norm_inv_smul_eq_one {m : ℕ} {u : ES m} (hu : u ≠ 0) : ‖‖u‖⁻¹ • u‖ = 1 := by
  simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
private lemma not_hasQuadGrowth_of_seq {n : ℕ} {f : ES n → ℝ} (hf0 : globalMinVal f = 0)
    (hw : ∀ t > 0, ∃ x : ES n, infDist x (globalMinimizers f) ≤ t⁻¹ ∧ 1 / 2 ≤ f x) :
    ¬ ∃ r c₁ c₂, HasQuadGrowth f r c₁ c₂ := by
  rintro ⟨r, c₁, c₂, hqg⟩; rcases hasQuadGrowth_iff.1 hqg with ⟨hr, hc₁, hc₁₂, hb⟩
  set t := max 1 (max r⁻¹ (√c₂ + 1)); have hc₂ := hc₁.trans_le hc₁₂
  obtain ⟨x, hdx, hfx⟩ := hw t (one_pos.trans_le (le_max_left _ _))
  have hct : c₂ * (t⁻¹) ^ 2 < 1 := by
    rw [inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity), ← sq_sqrt hc₂.le]
    exact pow_lt_pow_left₀ (by linarith [(le_max_right r⁻¹ (√c₂ + 1)).trans (le_max_right 1 _)])
      (sqrt_nonneg _) two_ne_zero
  have hu := (hb x (hdx.trans
    (inv_le_of_inv_le₀ hr ((le_max_left _ _).trans (le_max_right _ _))))).2
  rw [hf0, sub_zero] at hu
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ infDist_nonneg hdx 2) (half_pos hc₂).le]
private def scaledHyperbolaSet (σ : ℝ) : Set (ES 2) := {p | p 0 * p 1 = σ}
private lemma isClosed_scaledHyperbolaSet (σ : ℝ) : IsClosed (scaledHyperbolaSet σ) :=
  isClosed_eq ((continuous_euclid_coord 0).mul (continuous_euclid_coord 1)) continuous_const
private lemma nonempty_scaledHyperbolaSet {σ : ℝ} (hσ : 0 < σ) :
    (scaledHyperbolaSet σ).Nonempty :=
  ⟨e2 √σ √σ, by simp [scaledHyperbolaSet, Real.mul_self_sqrt hσ.le]⟩
private lemma hyperbola_two_sided_sq {σ R r₀ : ℝ} (hσ : 0 < σ) {p : ES 2} (hpR : ‖p‖ ≤ R)
    (hpd : infDist p (scaledHyperbolaSet σ) ≤ r₀) (hr₀ : r₀ ≤ 2 * √(2 * σ)) :
    (√(2 * σ) - r₀ / 2) ^ 2 * infDist p (scaledHyperbolaSet σ) ^ 2 ≤ (p 0 * p 1 - σ) ^ 2 ∧
      (p 0 * p 1 - σ) ^ 2 ≤ (R + (3 / 2 : ℝ) * r₀) ^ 2 *
        infDist p (scaledHyperbolaSet σ) ^ 2 ∧
      ∃ w ∈ scaledHyperbolaSet σ, infDist p (scaledHyperbolaSet σ) = ‖p - w‖ ∧
        ‖w‖ ≤ ‖p‖ + infDist p (scaledHyperbolaSet σ) := by
  obtain ⟨w, hw, hd⟩ := (isClosed_scaledHyperbolaSet σ).exists_infDist_eq_dist
    (nonempty_scaledHyperbolaSet hσ) p; rw [dist_eq_norm] at hd; have hwe : w 0 * w 1 = σ := hw
  let g : ℝ → ℝ := fun t ↦ (p 0 - w 0 * exp t) ^ 2 + (p 1 - w 1 * exp (-t)) ^ 2
  have hlag : w 0 * (p 0 - w 0) - w 1 * (p 1 - w 1) = 0 := by
    have hg : IsMinOn g univ 0 := fun t _ ↦ by
      have hm : e2 (w 0 * exp t) (w 1 * exp (-t)) ∈ scaledHyperbolaSet σ := by
        change w 0 * exp t * (w 1 * exp (-t)) = σ
        rw [mul_mul_mul_comm, hwe, ← Real.exp_add, add_neg_cancel, exp_zero, mul_one]
      simpa [g, hd, euclid2_norm_sq, PiLp.sub_apply] using pow_le_pow_left₀ infDist_nonneg
        ((infDist_le_dist_of_mem hm).trans_eq (dist_eq_norm p _)) 2
    have h0 : HasDerivAt (fun t ↦ p 0 - w 0 * exp t) (-w 0) 0 := by
      simpa [exp_zero] using (hasDerivAt_const 0 _).fun_sub ((Real.hasDerivAt_exp 0).const_mul _)
    have h1 : HasDerivAt (fun t ↦ p 1 - w 1 * exp (-t)) (w 1) 0 := by
      simpa [exp_zero] using
        (hasDerivAt_const 0 _).fun_sub (((hasDerivAt_id 0).neg.exp).const_mul _)
    have hder := (hg.isLocalMin univ_mem).deriv_eq_zero
    rw [(by simpa [g, exp_zero] using (h0.fun_pow 2).fun_add (h1.fun_pow 2) :
      HasDerivAt g _ 0).deriv] at hder; linarith
  set d := infDist p (scaledHyperbolaSet σ); have hd0 : 0 ≤ d := infDist_nonneg
  have hd2 : d ^ 2 = (p 0 - w 0) ^ 2 + (p 1 - w 1) ^ 2 := by
    rw [hd, euclid2_norm_sq]; simp [PiLp.sub_apply]
  have h2σ : √(2 * σ) ≤ ‖w‖ := (Real.sqrt_le_sqrt (by
    rw [euclid2_norm_sq, ← hwe]; nlinarith [sq_nonneg (w 0 - w 1)])).trans_eq
    (sqrt_sq (norm_nonneg _))
  have hwn : ‖w‖ ≤ ‖p‖ + d := by
    rw [hd, norm_sub_rev p w]; simpa [add_comm] using norm_add_le p (w - p)
  set A := w 0 * (p 1 - w 1) + w 1 * (p 0 - w 0); set B := (p 0 - w 0) * (p 1 - w 1)
  have hA : |A| = ‖w‖ * d := by
    rw [← Real.sqrt_sq_eq_abs, show A ^ 2 = ‖w‖ ^ 2 * d ^ 2 by
      rw [euclid2_norm_sq, hd2]
      linear_combination -(w 0 * (p 0 - w 0) - w 1 * (p 1 - w 1)) * hlag,
      Real.sqrt_mul (sq_nonneg _), sqrt_sq (norm_nonneg _), sqrt_sq hd0]
  have hB : |B| ≤ (1 / 2 : ℝ) * d * r₀ := (show |B| ≤ (1 / 2 : ℝ) * d ^ 2 by
    rw [hd2, abs_mul]; nlinarith [sq_nonneg (|p 0 - w 0| - |p 1 - w 1|), sq_abs (p 0 - w 0),
      sq_abs (p 1 - w 1)]).trans (by nlinarith)
  have hlo : (√(2 * σ) - r₀ / 2) * d ≤ |A + B| := by
    nlinarith [hA, mul_le_mul_of_nonneg_right h2σ hd0,
      (by simpa [Real.norm_eq_abs] using norm_sub_le (A + B) B : |A| - |B| ≤ |A + B|)]
  have hhi : |A + B| ≤ (R + (3 / 2 : ℝ) * r₀) * d := by
    nlinarith [hA, abs_add_le A B,
      mul_le_mul_of_nonneg_right (hwn.trans (add_le_add hpR hpd)) hd0]
  rw [show (p 0 * p 1 - σ) ^ 2 = (A + B) ^ 2 by rw [← hwe]; ring]
  exact ⟨by simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (mul_nonneg (by linarith) hd0) hlo 2,
    by simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hhi 2, w, hw, hd, hwn⟩
end SharedHelpers

/-! ### 1. Example 5: Matrix Factorization and Low-Rank Learning -/
section MatrixFactorization
/-- Extract the left `n × r` factor matrix `X` from `z ∈ ℝ^(n*r + n*r)`. -/
def matLeft {n r : ℕ} (z : EuclideanSpace ℝ (Fin (n * r + n * r))) : Matrix (Fin n) (Fin r) ℝ :=
  fun i k ↦ z (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, k))))
lemma matLeft_def {n r : ℕ} : (matLeft (n := n) (r := r)) =
    fun z i k ↦ z (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, k)))) := by rfl
@[simp, grind =] lemma matLeft_apply {n r : ℕ} (z : EuclideanSpace ℝ (Fin (n * r + n * r)))
    (i : Fin n) (k : Fin r) :
    matLeft z i k = z (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, k)))) := by rfl
/-- Extract the right `n × r` factor matrix `Y` from `z ∈ ℝ^(n*r + n*r)`. -/
def matRight {n r : ℕ} (z : EuclideanSpace ℝ (Fin (n * r + n * r))) : Matrix (Fin n) (Fin r) ℝ :=
  fun j k ↦ z (finSumFinEquiv (Sum.inr (finProdFinEquiv (j, k))))
lemma matRight_def {n r : ℕ} : (matRight (n := n) (r := r)) =
    fun z j k ↦ z (finSumFinEquiv (Sum.inr (finProdFinEquiv (j, k)))) := by rfl
@[simp, grind =] lemma matRight_apply {n r : ℕ} (z : EuclideanSpace ℝ (Fin (n * r + n * r)))
    (j : Fin n) (k : Fin r) :
    matRight z j k = z (finSumFinEquiv (Sum.inr (finProdFinEquiv (j, k)))) := by rfl
/-- Pack `n × r` factor matrices `(X, Y)` into `EuclideanSpace ℝ (Fin (n * r + n * r))`. -/
def packMatPair {n r : ℕ} (X Y : Matrix (Fin n) (Fin r) ℝ) :
    EuclideanSpace ℝ (Fin (n * r + n * r)) :=
  (WithLp.equiv 2 (Fin (n * r + n * r) → ℝ)).symm fun idx ↦ Sum.elim
    (fun p ↦ X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
    (fun p ↦ Y (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) (finSumFinEquiv.symm idx)
lemma packMatPair_def {n r : ℕ} : (packMatPair (n := n) (r := r)) = fun X Y ↦
    (WithLp.equiv 2 (Fin (n * r + n * r) → ℝ)).symm fun idx ↦ Sum.elim
      (fun p ↦ X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      (fun p ↦ Y (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      (finSumFinEquiv.symm idx) := by rfl
@[simp, grind =] lemma packMatPair_apply {n r : ℕ} (X Y : Matrix (Fin n) (Fin r) ℝ)
    (idx : Fin (n * r + n * r)) : packMatPair X Y idx = Sum.elim
      (fun p ↦ X (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      (fun p ↦ Y (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2)
      (finSumFinEquiv.symm idx) := by rfl
lemma matLeft_packMatPair {n r : ℕ} (X Y : Matrix (Fin n) (Fin r) ℝ) :
    matLeft (packMatPair X Y) = X := by
  ext i k; rw [matLeft_apply, packMatPair_apply, Equiv.symm_apply_apply, Sum.elim_inl,
    Equiv.symm_apply_apply]
lemma matRight_packMatPair {n r : ℕ} (X Y : Matrix (Fin n) (Fin r) ℝ) :
    matRight (packMatPair X Y) = Y := by
  ext j k; rw [matRight_apply, packMatPair_apply, Equiv.symm_apply_apply, Sum.elim_inr,
    Equiv.symm_apply_apply]
lemma packMatPair_matLeft_matRight {n r : ℕ} (z : EuclideanSpace ℝ (Fin (n * r + n * r))) :
    packMatPair (matLeft z) (matRight z) = z := by
  ext idx; rw [packMatPair_apply]; rcases h : finSumFinEquiv.symm idx with p | p
  · rw [Sum.elim_inl, matLeft_apply, Equiv.apply_symm_apply,
      (finSumFinEquiv.eq_symm_apply.1 h.symm).symm]
  · rw [Sum.elim_inr, matRight_apply, Equiv.apply_symm_apply,
      (finSumFinEquiv.eq_symm_apply.1 h.symm).symm]
private lemma matLeft_sub {n r : ℕ} (a b : ES (n * r + n * r)) :
    matLeft (a - b) = matLeft a - matLeft b := by ext i k; rfl
private lemma matRight_sub {n r : ℕ} (a b : ES (n * r + n * r)) :
    matRight (a - b) = matRight a - matRight b := by ext j k; rfl
private lemma norm_sq_eq_matLeft_matRight {n r : ℕ} (z : ES (n * r + n * r)) :
    ‖z‖ ^ 2 = (∑ i : Fin n, ∑ k : Fin r, matLeft z i k ^ 2) +
      (∑ j : Fin n, ∑ k : Fin r, matRight z j k ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  congr 1 <;> [rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type];
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]] <;> rfl
/-- Symmetric matrix factorization objective `(1 / 2) ‖X Yᵀ - M*‖_F²` for `X, Y ∈ ℝ^{n × r}`. -/
def matFactorObj {n r : ℕ} (MStar : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin (n * r + n * r))) : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
  (∑ k : Fin r, matLeft z i k * matRight z j k - MStar i j) ^ 2
lemma matFactorObj_def {n r : ℕ} (MStar : Matrix (Fin n) (Fin n) ℝ) :
    matFactorObj (r := r) MStar = fun z ↦ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      (∑ k : Fin r, matLeft z i k * matRight z j k - MStar i j) ^ 2 := by rfl
@[simp, grind =] lemma matFactorObj_apply {n r : ℕ} (MStar : Matrix (Fin n) (Fin n) ℝ)
    (z : EuclideanSpace ℝ (Fin (n * r + n * r))) : matFactorObj MStar z =
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      (∑ k : Fin r, matLeft z i k * matRight z j k - MStar i j) ^ 2 := by rfl
private lemma matFactorObj_nonneg {n r : ℕ} (MStar : Matrix (Fin n) (Fin n) ℝ)
    (z : ES (n * r + n * r)) : 0 ≤ matFactorObj MStar z := by rw [matFactorObj_apply]; positivity
private lemma matFactorObj_continuous {n r : ℕ} (MStar : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (matFactorObj (r := r) MStar) := by
  rw [matFactorObj_def]; simp only [matLeft_apply, matRight_apply]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_finsetSum Finset.univ fun j _ ↦ ((continuous_finsetSum Finset.univ fun k _ ↦
      (continuous_euclid_coord (finSumFinEquiv (Sum.inl (finProdFinEquiv (i, k))))).mul
        (continuous_euclid_coord (finSumFinEquiv (Sum.inr (finProdFinEquiv (j, k)))))).sub
      continuous_const).pow 2)
/-- When `M*` admits a rank-`r` factorization `X₀ Y₀ᵀ = M*`,
`globalMinVal (matFactorObj M*) = 0`. -/
theorem matFactorObj_globalMinVal_zero {n r : ℕ} {MStar : Matrix (Fin n) (Fin n) ℝ}
    (hfac : ∃ X₀ Y₀ : Matrix (Fin n) (Fin r) ℝ, X₀ * Y₀ᵀ = MStar) :
    globalMinVal (matFactorObj (r := r) MStar) = 0 := by
  obtain ⟨X₀, Y₀, hXY⟩ := hfac
  refine le_antisymm ((globalMinVal_le ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ matFactorObj_nonneg MStar z⟩
    (packMatPair X₀ Y₀)).trans_eq ?_) (le_globalMinVal (matFactorObj_nonneg MStar))
  rw [matFactorObj_apply, mul_eq_zero, matLeft_packMatPair, matRight_packMatPair]
  exact Or.inr (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
    simpa [Matrix.mul_apply, sub_eq_zero] using congrFun (congrFun hXY i) j)
/-- When `M*` admits a rank-`r` factorization, `globalMinimizers (matFactorObj M*)` equals
`{z | matLeft z * (matRight z)ᵀ = M*}`. -/
theorem matFactorObj_globalMinimizers {n r : ℕ} {MStar : Matrix (Fin n) (Fin n) ℝ}
    (hfac : ∃ X₀ Y₀ : Matrix (Fin n) (Fin r) ℝ, X₀ * Y₀ᵀ = MStar) :
    globalMinimizers (matFactorObj (r := r) MStar) = {z | matLeft z * (matRight z)ᵀ = MStar} := by
  ext z; rw [mem_globalMinimizers_iff, matFactorObj_globalMinVal_zero hfac, matFactorObj_apply]
  simp only [mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.mem_univ, true_implies, mem_ofPred_eq]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h i ↦ Finset.sum_eq_zero fun j _ ↦ ?_⟩
  · simpa [Matrix.mul_apply, sub_eq_zero] using
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 (h i) j (Finset.mem_univ j)
  · simpa [Matrix.mul_apply, sub_eq_zero] using congrFun (congrFun h i) j
/-- For `M* ≠ 0` and `0 < r`, `matFactorObj M*` is not globally convex on `ℝ^(2nr)`. -/
theorem matFactorObj_not_convexOn {n r : ℕ} (hr : 0 < r) {MStar : Matrix (Fin n) (Fin n) ℝ}
    (hM : MStar ≠ 0) : ¬ ConvexOn ℝ Set.univ (matFactorObj (r := r) MStar) := by
  intro hc; obtain ⟨i₀, j₀, hM₀⟩ : ∃ i₀ j₀, MStar i₀ j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hM (Matrix.ext h)
  let k₀ : Fin r := ⟨0, hr⟩
  let z₁ := packMatPair (Matrix.of fun i k ↦ if i = i₀ ∧ k = k₀ then 1 else 0)
    (Matrix.of fun j k ↦ if j = j₀ ∧ k = k₀ then MStar i₀ j₀ else 0)
  have hin := hc.2 (mem_univ z₁) (mem_univ (-z₁)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hp (i j) : ∑ k, matLeft z₁ i k * matRight z₁ j k =
      if i = i₀ ∧ j = j₀ then MStar i₀ j₀ else 0 := by
    dsimp only [z₁]; rw [matLeft_packMatPair, matRight_packMatPair,
      Finset.sum_eq_single k₀ (fun _ _ hk ↦ by simp [hk]) (by simp)]
    by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> simp [hi, hj]
  have hs : ∑ i, ∑ j, (if i = i₀ ∧ j = j₀ then MStar i₀ j₀ ^ 2 else 0) = MStar i₀ j₀ ^ 2 := by
    rw [Finset.sum_eq_single i₀ (fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi])
      (by simp)]; simp
  rw [show (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • (-z₁) = 0 by simp,
    show matFactorObj (r := r) MStar (-z₁) = matFactorObj (r := r) MStar z₁ by
      simp [matFactorObj_apply]] at hin
  simp_rw [matFactorObj_apply, hp, show ∀ i j,
    ((if i = i₀ ∧ j = j₀ then MStar i₀ j₀ else 0) - MStar i j) ^ 2 = MStar i j ^ 2 -
      if i = i₀ ∧ j = j₀ then MStar i₀ j₀ ^ 2 else 0 from fun i j ↦ by
        by_cases hi : i = i₀ <;> by_cases hj : j = j₀ <;> simp [hi, hj],
    Finset.sum_sub_distrib, hs, matLeft_apply, matRight_apply, PiLp.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_sub, neg_sq, smul_eq_mul] at hin
  nlinarith [sq_pos_of_ne_zero hM₀]
private def rankOnePack {n : ℕ} (u v : ES n) : ES (n * 1 + n * 1) :=
  packMatPair (Matrix.of fun i _ ↦ u i) (Matrix.of fun j _ ↦ v j)
private def rankOneLeft {n : ℕ} (z : ES (n * 1 + n * 1)) : ES n := mkE fun i ↦ matLeft z i 0
private def rankOneRight {n : ℕ} (z : ES (n * 1 + n * 1)) : ES n := mkE fun j ↦ matRight z j 0
private lemma rankOne_norm_sq {n : ℕ} (z : ES (n * 1 + n * 1)) :
    ‖z‖ ^ 2 = ‖rankOneLeft z‖ ^ 2 + ‖rankOneRight z‖ ^ 2 := by
  rw [norm_sq_eq_matLeft_matRight, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [rankOneLeft, rankOneRight]
private lemma orth_proj_decomp_sq {n : ℕ} {u e : ES n} (he : ‖e‖ = 1) :
    let α := ⟪u, e⟫_ℝ; let up := u - α • e
    ⟪up, e⟫_ℝ = 0 ∧ ∑ i : Fin n, up i * e i = 0 ∧ ‖u‖ ^ 2 = α ^ 2 + ‖up‖ ^ 2 := by
  intro α up; have h0 : ⟪up, e⟫_ℝ = 0 := by simp [up, α, inner_sub_left, inner_smul_left, he]
  refine ⟨h0, by rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h0; simpa only
    [star_trivial, mul_comm (e _)] using h0, ?_⟩
  conv_lhs => rw [show u = α • e + up by simp [up], norm_add_sq_real,
    show ⟪α • e, up⟫_ℝ = 0 by rw [inner_smul_left, real_inner_comm, h0, mul_zero]]
  simp [norm_smul, he, Real.norm_eq_abs, sq_abs]
private lemma orth_sum_sq {n : ℕ} {e w : ES n} (he : ‖e‖ = 1) (hw : ∑ i, w i * e i = 0)
    (a b : ℝ) : ∑ i : Fin n, (a * e i + b * w i) ^ 2 = a ^ 2 + b ^ 2 * ‖w‖ ^ 2 := by
  have he2 : ∑ i, e i ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, he, one_pow]
  simp_rw [show ∀ i, (a * e i + b * w i) ^ 2 = a ^ 2 * e i ^ 2 + 2 * a * b * (w i * e i) +
    b ^ 2 * w i ^ 2 from fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum, he2, hw,
    ← EuclideanSpace.real_norm_sq_eq]; ring
private lemma rankOne_pythagoras {n : ℕ} {e f' u v : ES n} {σ : ℝ} (he : ‖e‖ = 1)
    (hf' : ‖f'‖ = 1) :
    let α := ⟪u, e⟫_ℝ; let β := ⟪v, f'⟫_ℝ; let up := u - α • e; let vp := v - β • f'
    ∑ i : Fin n, ∑ j : Fin n, (u i * v j - σ * e i * f' j) ^ 2 =
      (α * β - σ) ^ 2 + α ^ 2 * ‖vp‖ ^ 2 + β ^ 2 * ‖up‖ ^ 2 + ‖up‖ ^ 2 * ‖vp‖ ^ 2 := by
  intro α β up vp
  have hin (j) : ∑ i, (u i * v j - σ * e i * f' j) ^ 2 =
      (α * v j - σ * f' j) ^ 2 + v j ^ 2 * ‖up‖ ^ 2 := by
    simp_rw [show ∀ i, u i * v j - σ * e i * f' j = (α * v j - σ * f' j) * e i + v j * up i
      from fun i ↦ by simp [up]; ring]
    exact orth_sum_sq he (orth_proj_decomp_sq (u := u) he).2.1 _ _
  have h1 : ∑ j, (α * v j - σ * f' j) ^ 2 = (α * β - σ) ^ 2 + α ^ 2 * ‖vp‖ ^ 2 := by
    simp_rw [show ∀ j, α * v j - σ * f' j = (α * β - σ) * f' j + α * vp j from fun j ↦ by
      simp [vp]; ring]
    exact orth_sum_sq hf' (orth_proj_decomp_sq (u := v) hf').2.1 _ _
  rw [Finset.sum_comm]; simp_rw [hin, Finset.sum_add_distrib, ← Finset.sum_mul, h1,
    (EuclideanSpace.real_norm_sq_eq v).symm.trans (orth_proj_decomp_sq (u := v) hf').2.2]; ring
private lemma rankOne_MStar_eq {n : ℕ} {u₀ v₀ : ES n} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (i j : Fin n) : u₀ i * v₀ j = (‖u₀‖ * ‖v₀‖) * ((‖u₀‖⁻¹ • u₀) i) * ((‖v₀‖⁻¹ • v₀) j) := by
  simp only [PiLp.smul_apply, smul_eq_mul]
  have := norm_ne_zero_iff.2 hu₀; have := norm_ne_zero_iff.2 hv₀; field_simp
private lemma rankOne_minimizers_eq {n : ℕ} {u₀ v₀ : ES n} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) :
    let e := (‖u₀‖⁻¹) • u₀; let f' := (‖v₀‖⁻¹) • v₀; let σ := ‖u₀‖ * ‖v₀‖
    globalMinimizers (matFactorObj (r := 1) (Matrix.of fun i j ↦ u₀ i * v₀ j)) =
      {z | ∃ w ∈ scaledHyperbolaSet σ, z = rankOnePack (w 0 • e) (w 1 • f')} := by
  intro e f' σ; have hσ : 0 < σ := mul_pos (norm_pos_iff.2 hu₀) (norm_pos_iff.2 hv₀)
  have he := norm_inv_smul_eq_one hu₀; have hf' := norm_inv_smul_eq_one hv₀
  rw [matFactorObj_globalMinimizers ⟨Matrix.of fun i _ ↦ u₀ i, Matrix.of fun j _ ↦ v₀ j,
    Matrix.ext fun i j ↦ by simp [Matrix.mul_apply]⟩]
  ext z; simp only [mem_ofPred_eq]; refine ⟨fun hz ↦ ?_, fun ⟨w, hw, hwz⟩ ↦ ?_⟩
  · set u := rankOneLeft z; set v := rankOneRight z; set α := ⟪u, e⟫_ℝ; set β := ⟪v, f'⟫_ℝ
    have hpy : (α * β - σ) ^ 2 + α ^ 2 * ‖v - β • f'‖ ^ 2 + β ^ 2 * ‖u - α • e‖ ^ 2 +
        ‖u - α • e‖ ^ 2 * ‖v - β • f'‖ ^ 2 = 0 := by
      rw [← rankOne_pythagoras he hf']; refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero
        fun j _ ↦ ?_; have h0 : u i * v j = u₀ i * v₀ j := by
        simpa [u, v, rankOneLeft, rankOneRight, Matrix.mul_apply] using congrFun (congrFun hz i) j
      rw [← rankOne_MStar_eq hu₀ hv₀ i j, ← h0, sub_self, zero_pow two_ne_zero]
    have hnn : 0 ≤ α ^ 2 * ‖v - β • f'‖ ^ 2 + β ^ 2 * ‖u - α • e‖ ^ 2 +
        ‖u - α • e‖ ^ 2 * ‖v - β • f'‖ ^ 2 := by positivity
    have hw01 : α * β = σ :=
      sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by linarith) (sq_nonneg _)))
    have hkill {c : ℝ} (hc : c ≠ 0) {w' : ES n} (hle : c ^ 2 * ‖w'‖ ^ 2 ≤ 0) : w' = 0 :=
      norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm
        ((mul_le_mul_iff_right₀ (sq_pos_of_ne_zero hc)).1 (by simpa using hle)) (sq_nonneg _)))
    have hue := sub_eq_zero.1 (hkill (right_ne_zero_of_mul (hw01.symm ▸ hσ.ne'))
      (w' := u - α • e) (by linarith [show 0 ≤ (α * β - σ) ^ 2 + α ^ 2 * ‖v - β • f'‖ ^ 2 +
        ‖u - α • e‖ ^ 2 * ‖v - β • f'‖ ^ 2 by positivity]))
    have hve := sub_eq_zero.1 (hkill (left_ne_zero_of_mul (hw01.symm ▸ hσ.ne'))
      (w' := v - β • f') (by linarith [show 0 ≤ (α * β - σ) ^ 2 + β ^ 2 * ‖u - α • e‖ ^ 2 +
        ‖u - α • e‖ ^ 2 * ‖v - β • f'‖ ^ 2 by positivity]))
    have hpk : rankOnePack u v = z := by
      rw [← packMatPair_matLeft_matRight z, rankOnePack]; congr 1 <;> ext i k <;>
        rw [Fin.eq_zero k] <;> rfl
    exact ⟨e2 α β, hw01, by rw [← hpk, hue, hve]; simp⟩
  · subst hwz; ext i j
    simp only [rankOnePack, matLeft_packMatPair, matRight_packMatPair, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_one, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
    rw [rankOne_MStar_eq hu₀ hv₀ i j]
    dsimp only [scaledHyperbolaSet, mem_ofPred_eq, σ] at hw; linear_combination e i * f' j * hw
private lemma rankOne_infDist_sq {n : ℕ} {u₀ v₀ : ES n} (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (z : ES (n * 1 + n * 1)) :
    let e := (‖u₀‖⁻¹) • u₀; let f' := (‖v₀‖⁻¹) • v₀; let σ := ‖u₀‖ * ‖v₀‖
    let p : ES 2 := mkE ![⟪rankOneLeft z, e⟫_ℝ, ⟪rankOneRight z, f'⟫_ℝ]
    let up := rankOneLeft z - ⟪rankOneLeft z, e⟫_ℝ • e
    let vp := rankOneRight z - ⟪rankOneRight z, f'⟫_ℝ • f'
    infDist z (globalMinimizers (matFactorObj (r := 1) (Matrix.of fun i j ↦ u₀ i * v₀ j))) ^ 2 =
      infDist p (scaledHyperbolaSet σ) ^ 2 + ‖up‖ ^ 2 + ‖vp‖ ^ 2 := by
  intro e f' σ p up vp; let MStar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ u₀ i * v₀ j
  have hσ : 0 < σ := mul_pos (norm_pos_iff.2 hu₀) (norm_pos_iff.2 hv₀)
  have he := norm_inv_smul_eq_one hu₀; have hf' := norm_inv_smul_eq_one hv₀
  have hMeq := rankOne_minimizers_eq hu₀ hv₀
  have horth {c : ℝ} {e' w' : ES n} (he' : ‖e'‖ = 1) (ho : ⟪w', e'⟫_ℝ = 0) :
      ‖c • e' + w'‖ ^ 2 = c ^ 2 + ‖w'‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_left, real_inner_comm, ho, mul_zero, norm_smul,
      Real.norm_eq_abs, he', mul_one, sq_abs]; ring
  have hdid (w : ES 2) :
      ‖z - rankOnePack (w 0 • e) (w 1 • f')‖ ^ 2 = ‖p - w‖ ^ 2 + ‖up‖ ^ 2 + ‖vp‖ ^ 2 := by
    have hL : rankOneLeft (z - rankOnePack (w 0 • e) (w 1 • f')) = (p 0 - w 0) • e + up := by
      ext i; change matLeft (z - rankOnePack _ _) i 0 = _
      rw [matLeft_sub, rankOnePack, matLeft_packMatPair]; simp [rankOneLeft, p, up]; ring
    have hR : rankOneRight (z - rankOnePack (w 0 • e) (w 1 • f')) = (p 1 - w 1) • f' + vp := by
      ext j; change matRight (z - rankOnePack _ _) j 0 = _
      rw [matRight_sub, rankOnePack, matRight_packMatPair]; simp [rankOneRight, p, vp]; ring
    rw [rankOne_norm_sq, hL, hR, horth he (orth_proj_decomp_sq (u := rankOneLeft z) he).1,
      horth hf' (orth_proj_decomp_sq (u := rankOneRight z) hf').1, euclid2_norm_sq (p - w)]
    simp [PiLp.sub_apply]; ring
  have hMne : (globalMinimizers (matFactorObj (r := 1) MStar)).Nonempty :=
    hMeq ▸ (nonempty_scaledHyperbolaSet hσ).elim fun w hw ↦ ⟨_, w, hw, rfl⟩
  obtain ⟨z', hz'M, hzz'⟩ :=
    (isClosed_globalMinimizers (matFactorObj_continuous MStar)).exists_infDist_eq_dist hMne z
  rw [hMeq] at hz'M; obtain ⟨w_z, hw_z, rfl⟩ := hz'M
  obtain ⟨w_p, hw_p, hpw⟩ :=
    (isClosed_scaledHyperbolaSet σ).exists_infDist_eq_dist (nonempty_scaledHyperbolaSet hσ) p
  refine le_antisymm ?_ ?_
  · have hm : rankOnePack (w_p 0 • e) (w_p 1 • f') ∈
        globalMinimizers (matFactorObj (r := 1) MStar) := hMeq ▸ ⟨w_p, hw_p, rfl⟩
    have hsq := pow_le_pow_left₀ infDist_nonneg
      ((infDist_le_dist_of_mem hm).trans_eq (dist_eq_norm z _)) 2
    rwa [hdid w_p, ← dist_eq_norm, ← hpw] at hsq
  · have hsq := pow_le_pow_left₀ infDist_nonneg
      ((infDist_le_dist_of_mem hw_z).trans_eq (dist_eq_norm p _)) 2
    rw [hzz', dist_eq_norm, hdid w_z]; linarith
/-- Rank-1 matrix factorization `(1 / 2) ‖u vᵀ - u₀ v₀ᵀ‖_F²` satisfies two-sided quadratic growth
on every bounded ball around the global minimizer manifold. -/
theorem matFactor_rankOne_boundedBall_quadGrowth {n : ℕ} {u₀ v₀ : EuclideanSpace ℝ (Fin n)}
    (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) {R r₀ : ℝ} (hR : √(2 * (‖u₀‖ * ‖v₀‖)) ≤ R) (hr₀_pos : 0 < r₀)
    (hr₀ : r₀ ≤ min (√(2 * (‖u₀‖ * ‖v₀‖)) / 2) (‖u₀‖ * ‖v₀‖ / (2 * (R + r₀)))) :
    let MStar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ u₀ i * v₀ j
    let σ := ‖u₀‖ * ‖v₀‖; let c₁ := min σ ((σ / (2 * (R + r₀))) ^ 2)
    let c₂ := max ((R + (3 / 2 : ℝ) * r₀) ^ 2) (R ^ 2 + r₀ ^ 2)
    0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ z : EuclideanSpace ℝ (Fin (n * 1 + n * 1)), ‖z‖ ≤ R →
      Metric.infDist z (globalMinimizers (matFactorObj (r := 1) MStar)) ≤ r₀ →
      (c₁ / 2) * Metric.infDist z (globalMinimizers (matFactorObj (r := 1) MStar)) ^ 2 ≤
          matFactorObj (r := 1) MStar z - globalMinVal (matFactorObj (r := 1) MStar) ∧
        matFactorObj (r := 1) MStar z - globalMinVal (matFactorObj (r := 1) MStar) ≤
          (c₂ / 2) * Metric.infDist z (globalMinimizers (matFactorObj (r := 1) MStar)) ^ 2 := by
  intro MStar σ c₁ c₂; have hσ : 0 < σ := mul_pos (norm_pos_iff.2 hu₀) (norm_pos_iff.2 hv₀)
  have hR_pos : 0 < R := (sqrt_pos.2 (by positivity)).trans_le hR
  have h2σ_R : 2 * σ ≤ R ^ 2 :=
    (sq_sqrt (by positivity) : √(2 * σ) ^ 2 = 2 * σ) ▸ pow_le_pow_left₀ (sqrt_nonneg _) hR 2
  have hc_le : σ / (2 * (R + r₀)) ≤ R := by rw [div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨lt_min hσ (sq_pos_of_pos (div_pos hσ (by positivity))), (min_le_right _ _).trans
    ((pow_le_pow_left₀ (div_nonneg hσ.le (by positivity)) hc_le 2).trans
      ((by linarith [sq_nonneg r₀] : R ^ 2 ≤ R ^ 2 + r₀ ^ 2).trans (le_max_right _ _))),
    fun z hzR hzd ↦ ?_⟩
  rw [matFactorObj_globalMinVal_zero ⟨Matrix.of fun i _ ↦ u₀ i, Matrix.of fun j _ ↦ v₀ j,
    Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, MStar]⟩, sub_zero]
  set e := (‖u₀‖⁻¹) • u₀; set f' := (‖v₀‖⁻¹) • v₀
  have he := norm_inv_smul_eq_one hu₀; have hf' := norm_inv_smul_eq_one hv₀
  set u := rankOneLeft z; set v := rankOneRight z
  set α := ⟪u, e⟫_ℝ; set β := ⟪v, f'⟫_ℝ; set up := u - α • e; set vp := v - β • f'
  set p : ES 2 := mkE ![α, β]
  have hpR2 : α ^ 2 + β ^ 2 ≤ R ^ 2 := by
    nlinarith [rankOne_norm_sq z, (orth_proj_decomp_sq (u := u) he).2.2,
      (orth_proj_decomp_sq (u := v) hf').2.2, pow_le_pow_left₀ (norm_nonneg _) hzR 2,
      sq_nonneg ‖up‖, sq_nonneg ‖vp‖]
  have hpR : ‖p‖ ≤ R := le_of_sq_le_sq hR_pos.le (by simpa [euclid2_norm_sq, p] using hpR2)
  have hd_eq := rankOne_infDist_sq hu₀ hv₀ z; set d_H := infDist p (scaledHyperbolaSet σ)
  have hdsq := pow_le_pow_left₀ infDist_nonneg hzd 2
  have hdH : d_H ≤ r₀ := le_of_sq_le_sq hr₀_pos.le (by nlinarith [sq_nonneg ‖up‖, sq_nonneg ‖vp‖])
  have hup : ‖up‖ ≤ r₀ := le_of_sq_le_sq hr₀_pos.le (by nlinarith [sq_nonneg d_H, sq_nonneg ‖vp‖])
  obtain ⟨hhyp1, hhyp2, w, hw, hw_dist, hwn⟩ := hyperbola_two_sided_sq hσ hpR hdH
    ((hr₀.trans (min_le_left _ _)).trans (by linarith [sqrt_nonneg (2 * σ)]))
  have hobj : matFactorObj (r := 1) MStar z = (1 / 2 : ℝ) *
      ((α * β - σ) ^ 2 + α ^ 2 * ‖vp‖ ^ 2 + β ^ 2 * ‖up‖ ^ 2 + ‖up‖ ^ 2 * ‖vp‖ ^ 2) := by
    rw [matFactorObj_apply]; congr 1
    exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [Fin.sum_univ_one, MStar, Matrix.of_apply]
      change (u i * v j - u₀ i * v₀ j) ^ 2 = _; rw [rankOne_MStar_eq hu₀ hv₀ i j]).trans
      (rankOne_pythagoras he hf')
  have hwub : ‖w‖ ≤ R + r₀ := hwn.trans (add_le_add hpR hdH)
  have h01 : |w 0| * |w 1| = σ := by rw [← abs_mul, (hw : w 0 * w 1 = σ), abs_of_pos hσ]
  have hw_lb (x c o : ℝ) (hc : |c| * |o| = σ) (ho : |o| ≤ R + r₀) (hxc : |x - c| ≤ r₀) :
      (σ / (2 * (R + r₀))) ^ 2 ≤ x ^ 2 := by
    have := (div_le_iff₀ (by positivity : 0 < R + r₀)).2
      (hc ▸ mul_le_mul_of_nonneg_left ho (abs_nonneg _))
    have : |c| ≤ |x - c| + |x| := by simpa [abs_sub_comm] using norm_add_le (c - x) x
    have : σ / (R + r₀) - σ / (2 * (R + r₀)) = σ / (2 * (R + r₀)) := by field_simp; ring
    rw [← sq_abs x]; exact pow_le_pow_left₀ (by positivity)
      (by linarith [hr₀.trans (min_le_right _ _)]) 2
  have hαlb := hw_lb α (w 0) (w 1) h01 ((abs_coord_le_norm_fin w 1).trans hwub)
    (by simpa [p] using (abs_coord_le_norm_fin (p - w) 0).trans (hw_dist ▸ hdH))
  have hβlb := hw_lb β (w 1) (w 0) (by linarith) ((abs_coord_le_norm_fin w 0).trans hwub)
    (by simpa [p] using (abs_coord_le_norm_fin (p - w) 1).trans (hw_dist ▸ hdH))
  have hhlb : σ * d_H ^ 2 ≤ (α * β - σ) ^ 2 := by
    have hrt := hr₀.trans (min_le_left _ _)
    have hsq := pow_le_pow_left₀ (by positivity)
      (by linarith : (3 / 4 : ℝ) * √(2 * σ) ≤ √(2 * σ) - r₀ / 2) 2
    rw [mul_pow, sq_sqrt (by positivity)] at hsq
    exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d_H)).trans hhyp1
  rw [hobj, hd_eq]; change (c₁ / 2) * (d_H ^ 2 + ‖up‖ ^ 2 + ‖vp‖ ^ 2) ≤ _ ∧
    _ ≤ (c₂ / 2) * (d_H ^ 2 + ‖up‖ ^ 2 + ‖vp‖ ^ 2); refine ⟨?_, ?_⟩
  · have hcl : c₁ ≤ σ := min_le_left _ _
    have hcr : c₁ ≤ (σ / (2 * (R + r₀))) ^ 2 := min_le_right _ _
    linarith only [mul_le_mul_of_nonneg_right hcl (sq_nonneg d_H), hhlb,
      mul_le_mul_of_nonneg_right (hcr.trans hαlb) (sq_nonneg ‖vp‖),
      mul_le_mul_of_nonneg_right (hcr.trans hβlb) (sq_nonneg ‖up‖),
      mul_nonneg (sq_nonneg ‖up‖) (sq_nonneg ‖vp‖)]
  · have h1 : (α * β - σ) ^ 2 ≤ c₂ * d_H ^ 2 :=
      hhyp2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg d_H))
    have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hup 2) (sq_nonneg ‖vp‖)
    have h5 : (R ^ 2 + r₀ ^ 2) * (‖up‖ ^ 2 + ‖vp‖ ^ 2) ≤ c₂ * (‖up‖ ^ 2 + ‖vp‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith only [h1, h4, h5, mul_le_mul_of_nonneg_right (by linarith [sq_nonneg β] :
      α ^ 2 ≤ R ^ 2) (sq_nonneg ‖vp‖), mul_le_mul_of_nonneg_right (by linarith [sq_nonneg α] :
      β ^ 2 ≤ R ^ 2) (sq_nonneg ‖up‖), mul_nonneg (sq_nonneg R) (sq_nonneg ‖up‖),
      mul_nonneg (sq_nonneg r₀) (sq_nonneg ‖up‖)]
/-- Truncated rank-1 matrix factorization preserves `(A1)`, `(A2)`, minimizers, and growth. -/
theorem matFactor_rankOne_trunc_boundedBall {n : ℕ} {u₀ v₀ : EuclideanSpace ℝ (Fin n)}
    (hu₀ : u₀ ≠ 0) (hv₀ : v₀ ≠ 0) {R r₀ M_cut : ℝ} (hR : √(2 * (‖u₀‖ * ‖v₀‖)) ≤ R)
    (hr₀_pos : 0 < r₀)
    (hr₀ : r₀ ≤ min (√(2 * (‖u₀‖ * ‖v₀‖)) / 2) (‖u₀‖ * ‖v₀‖ / (2 * (R + r₀))))
    (hM_cut : 0 < M_cut) :
    let MStar : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ u₀ i * v₀ j
    let f_t := truncObj (matFactorObj (r := 1) MStar) M_cut; let σ := ‖u₀‖ * ‖v₀‖
    let c₁ := min σ ((σ / (2 * (R + r₀))) ^ 2)
    let c₂ := max ((R + (3 / 2 : ℝ) * r₀) ^ 2) (R ^ 2 + r₀ ^ 2)
    globalMinVal f_t = 0 ∧ globalMinimizers f_t = globalMinimizers (matFactorObj (r := 1) MStar) ∧
      IsNiceObj f_t 0 M_cut ∧ HasMinimizer f_t ∧ ∀ z : EuclideanSpace ℝ (Fin (n * 1 + n * 1)),
        ‖z‖ ≤ R → Metric.infDist z (globalMinimizers f_t) ≤ min r₀ √(2 * M_cut / c₂) →
        (c₁ / 2) * Metric.infDist z (globalMinimizers f_t) ^ 2 ≤ f_t z - globalMinVal f_t ∧
          f_t z - globalMinVal f_t ≤ (c₂ / 2) * Metric.infDist z (globalMinimizers f_t) ^ 2 := by
  intro MStar f_t σ c₁ c₂
  let X₀ : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ u₀ i
  let Y₀ : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun j _ ↦ v₀ j
  have hXY₀ : X₀ * Y₀ᵀ = MStar := Matrix.ext fun i j ↦ by simp [Matrix.mul_apply, X₀, Y₀, MStar]
  have hfac : ∃ X Y : Matrix (Fin n) (Fin 1) ℝ, X * Yᵀ = MStar := ⟨X₀, Y₀, hXY₀⟩
  have hmv := matFactorObj_globalMinVal_zero hfac
  have hbdd : BddBelow (range (matFactorObj (r := 1) MStar)) :=
    ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ matFactorObj_nonneg MStar z⟩
  have hhm : HasMinimizer (matFactorObj (r := 1) MStar) := hasMinimizer_iff.2 ⟨packMatPair X₀ Y₀,
    by rw [matFactorObj_globalMinimizers hfac, mem_ofPred_eq, matLeft_packMatPair,
      matRight_packMatPair]; exact hXY₀⟩
  have htv := truncObj_globalMinVal hbdd hhm (hmv ▸ hM_cut)
  have hts := truncObj_globalMinimizers hbdd hhm (hmv ▸ hM_cut); rw [hmv] at htv
  have hnice : IsNiceObj f_t 0 M_cut := isNiceObj_iff.2 ⟨by
    rw [show f_t = truncObj _ M_cut from rfl, truncObj_def]
    exact (matFactorObj_continuous MStar).min continuous_const, fun z ↦ by
      rw [show f_t z = min (matFactorObj (r := 1) MStar z) M_cut from truncObj_apply _ _ z]
      exact ⟨le_min (matFactorObj_nonneg MStar z) hM_cut.le, min_le_right _ _⟩, htv.symm⟩
  obtain ⟨hc₁, hc₁₂, hbb⟩ := matFactor_rankOne_boundedBall_quadGrowth hu₀ hv₀ hR hr₀_pos hr₀
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂
  refine ⟨htv, hts, hnice, by rw [hasMinimizer_iff, hts]; exact hasMinimizer_iff.1 hhm,
    fun z hzR hzd ↦ ?_⟩
  rw [hts] at hzd ⊢; rw [htv, sub_zero]
  obtain ⟨hl, hu⟩ := hbb z hzR (hzd.trans (min_le_left _ _)); rw [hmv, sub_zero] at hl hu
  have hle : matFactorObj (r := 1) MStar z ≤ M_cut := by
    have hsq := (pow_le_pow_left₀ infDist_nonneg (hzd.trans (min_le_right _ _)) 2).trans_eq
      (sq_sqrt (div_nonneg (by positivity) hc₂.le))
    have : c₂ / 2 * (2 * M_cut / c₂) = M_cut := by field_simp [hc₂.ne']
    linarith [mul_le_mul_of_nonneg_left hsq (half_pos hc₂).le]
  dsimp only [f_t]; rw [truncObj_apply, min_eq_left hle]; exact ⟨hl, hu⟩
/-- Failure witness for global quadratic growth in matrix factorization (`n = r = 1, M* = 1`). -/
theorem exists_matFactor_not_global_hasQuadGrowth :
    ¬ ∃ r c₁ c₂, HasQuadGrowth (matFactorObj (n := 1) (r := 1) 1) r c₁ c₂ := by
  have hfac : ∃ X₀ Y₀ : Matrix (Fin 1) (Fin 1) ℝ, X₀ * Y₀ᵀ = 1 := ⟨1, 1, by simp⟩
  refine not_hasQuadGrowth_of_seq (matFactorObj_globalMinVal_zero hfac) fun t ht ↦ ?_
  let Xz : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ t
  let Yw : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ t⁻¹
  have hw : packMatPair Xz Yw ∈ globalMinimizers (matFactorObj (n := 1) (r := 1) 1) := by
    rw [matFactorObj_globalMinimizers hfac]; ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Xz, Yw, mul_inv_cancel₀ ht.ne']
  have hsq : ‖packMatPair Xz 0 - packMatPair Xz Yw‖ ^ 2 = (t⁻¹) ^ 2 := by
    rw [norm_sq_eq_matLeft_matRight, matLeft_sub, matRight_sub]; simp [Xz, Yw]
  exact ⟨packMatPair Xz 0, (infDist_le_dist_of_mem hw).trans_eq (by
    rw [dist_eq_norm, ← sqrt_sq (norm_nonneg _), hsq, sqrt_sq (inv_nonneg.2 ht.le)]), by simp [Xz]⟩
/-- Failure witness for `M* = 0`: `matFactorObj 0` grows quartically along `(ε e₀, ε e₀)`. -/
theorem exists_matFactor_zero_not_boundedBall_quadGrowth {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    ∀ R > 0, ∀ r₀ > 0, ∀ c₁ > 0, ∃ z : EuclideanSpace ℝ (Fin (n * r + n * r)), ‖z‖ ≤ R ∧
      Metric.infDist z (globalMinimizers (matFactorObj (n := n) (r := r)
        (0 : Matrix (Fin n) (Fin n) ℝ))) ≤ r₀ ∧
      matFactorObj (n := n) (r := r) 0 z -
          globalMinVal (matFactorObj (n := n) (r := r) (0 : Matrix (Fin n) (Fin n) ℝ)) <
        (c₁ / 2) * Metric.infDist z (globalMinimizers (matFactorObj (n := n) (r := r)
          (0 : Matrix (Fin n) (Fin n) ℝ))) ^ 2 := by
  intro R hR r₀ hr₀ c₁ hc₁; let i₀ : Fin n := ⟨0, hn⟩; let k₀ : Fin r := ⟨0, hr⟩
  set ε : ℝ := min (min (R / 2) (r₀ / 2)) (√(c₁ / 2))
  have hε : 0 < ε := lt_min (lt_min (half_pos hR) (half_pos hr₀)) (sqrt_pos.2 (half_pos hc₁))
  let E₀ : Matrix (Fin n) (Fin r) ℝ := Matrix.of fun i k ↦ if i = i₀ ∧ k = k₀ then ε else 0
  let z := packMatPair E₀ E₀
  have hfac : ∃ X Y : Matrix (Fin n) (Fin r) ℝ, X * Yᵀ = 0 := ⟨0, 0, by simp⟩
  have hEd (i j) : ∑ k : Fin r, E₀ i k * E₀ j k = if i = i₀ ∧ j = i₀ then ε ^ 2 else 0 := by
    rw [Finset.sum_eq_single k₀ (fun _ _ hk ↦ by simp [E₀, hk]) (by simp)]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp [E₀, hi, hj, sq]
  have hnle : ‖z‖ ≤ 2 * ε := le_of_sq_le_sq (by positivity) (by
    rw [norm_sq_eq_matLeft_matRight]; simp only [z, matLeft_packMatPair, matRight_packMatPair,
      sq, hEd, and_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; nlinarith)
  have hz0 : (0 : ES (n * r + n * r)) ∈
      globalMinimizers (matFactorObj (n := n) (r := r) (0 : Matrix (Fin n) (Fin n) ℝ)) := by
    rw [matFactorObj_globalMinimizers hfac]; ext i j; simp [Matrix.mul_apply]
  have hdlb : ε ≤ infDist z (globalMinimizers (matFactorObj (n := n) (r := r) 0)) := by
    refine (le_infDist ⟨0, hz0⟩).2 fun w hw ↦ (dist_eq_norm z w).symm ▸ le_of_sq_le_sq
      (norm_nonneg _) ?_
    rw [matFactorObj_globalMinimizers hfac, mem_ofPred_eq] at hw
    have hw00 : ∑ k : Fin r, matLeft w i₀ k * matRight w i₀ k = 0 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hw i₀) i₀
    rw [norm_sq_eq_matLeft_matRight, matLeft_sub, matRight_sub]; dsimp only [z]
    rw [matLeft_packMatPair, matRight_packMatPair]; simp only [Matrix.sub_apply]
    have hs : ∑ k : Fin r, (if k = k₀ then ε ^ 2 else 0) ≤
        ∑ k : Fin r, ((E₀ i₀ k - matLeft w i₀ k) ^ 2 + (E₀ i₀ k - matRight w i₀ k) ^ 2 +
          2 * (matLeft w i₀ k * matRight w i₀ k)) := Finset.sum_le_sum fun k _ ↦ by
      by_cases hk : k = k₀ <;> simp only [E₀, Matrix.of_apply, hk, and_self, and_false, ↓reduceIte]
      · nlinarith [sq_nonneg (ε - (matLeft w i₀ k₀ + matRight w i₀ k₀))]
      · nlinarith [sq_nonneg (matLeft w i₀ k + matRight w i₀ k)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_add_distrib,
      ← Finset.mul_sum, hw00, mul_zero, add_zero] at hs
    have hrow := add_le_add
      (Finset.single_le_sum (f := fun i : Fin n ↦ ∑ k : Fin r, (E₀ i k - matLeft w i k) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
      (Finset.single_le_sum (f := fun j : Fin n ↦ ∑ k : Fin r, (E₀ j k - matRight w j k) ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀))
    linarith
  have hv : matFactorObj (n := n) (r := r) 0 z = (1 / 2 : ℝ) * ε ^ 4 := by
    rw [matFactorObj_apply]; simp only [z, matLeft_packMatPair, matRight_packMatPair,
      Matrix.zero_apply, sub_zero, hEd]
    rw [Finset.sum_eq_single i₀ (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [h])
      (by simp), Finset.sum_eq_single i₀ (fun _ _ h ↦ by simp [h]) (by simp)]
    simp; ring
  have hε2 := (sq_sqrt (half_pos hc₁).le : √(c₁ / 2) ^ 2 = c₁ / 2) ▸
    pow_le_pow_left₀ hε.le (min_le_right _ _) 2
  have hεL := min_le_left (min (R / 2) (r₀ / 2)) (√(c₁ / 2))
  refine ⟨z, hnle.trans (by linarith [hεL.trans (min_le_left _ _)]),
    ((infDist_le_dist_of_mem hz0).trans_eq (by simp [dist_eq_norm])).trans
      (hnle.trans (by linarith [hεL.trans (min_le_right _ _)])), ?_⟩
  rw [matFactorObj_globalMinVal_zero hfac, sub_zero, hv]
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hdlb 2) (half_pos hc₁).le
  have hε2p : 0 < ε ^ 2 := sq_pos_of_pos hε; nlinarith
end MatrixFactorization

/-! ### 2. Example 6: Hyperbola Symmetry Loss -/
section HyperbolaSymmetry
/-- Hyperbola symmetry loss `(1 / 2) (x₀ x₁ - 1)²` on `ℝ²`. -/
def hyperbolaObj (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2 : ℝ) * (x 0 * x 1 - 1) ^ 2
lemma hyperbolaObj_def :
    hyperbolaObj = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (x 0 * x 1 - 1) ^ 2 := by rfl
@[simp, grind =] lemma hyperbolaObj_apply (x : EuclideanSpace ℝ (Fin 2)) :
    hyperbolaObj x = (1 / 2 : ℝ) * (x 0 * x 1 - 1) ^ 2 := by rfl
/-- `globalMinVal hyperbolaObj = 0`. -/
theorem hyperbolaObj_globalMinVal : globalMinVal hyperbolaObj = 0 :=
  le_antisymm ((globalMinVal_le ⟨0, fun _ ⟨x, hx⟩ ↦ hx ▸ by
    rw [hyperbolaObj_apply]; positivity⟩ (e2 1 1)).trans (by simp [hyperbolaObj_apply]))
    (le_globalMinVal fun x ↦ by rw [hyperbolaObj_apply]; positivity)
/-- `globalMinimizers hyperbolaObj` is the hyperbola `{x | x 0 * x 1 = 1}`. -/
theorem hyperbolaObj_globalMinimizers :
    globalMinimizers hyperbolaObj = {x : EuclideanSpace ℝ (Fin 2) | x 0 * x 1 = 1} := by
  ext x; simp [mem_globalMinimizers_iff, hyperbolaObj_apply, hyperbolaObj_globalMinVal, sub_eq_zero]
/-- `hyperbolaObj` is not globally convex on `ℝ²`. -/
theorem hyperbolaObj_not_convexOn : ¬ ConvexOn ℝ Set.univ hyperbolaObj := by
  intro hc
  have h := hc.2 (mem_univ (e2 1 1)) (mem_univ (-(e2 1 1))) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • e2 1 1 + (1 / 2 : ℝ) • (-(e2 1 1)) = 0 by simp] at h
  simp [hyperbolaObj_apply] at h; norm_num at h
/-- Exact Taylor expansion identity `(x₀ x₁ - 1)² = (w₀ δ₁ + w₁ δ₀ + δ₀ δ₁)²` around any
point `w` with `w₀ w₁ = 1`. -/
theorem hyperbolaObj_taylor {x w : EuclideanSpace ℝ (Fin 2)} (hw : w 0 * w 1 = 1) :
    hyperbolaObj x = (1 / 2 : ℝ) *
      (w 0 * (x 1 - w 1) + w 1 * (x 0 - w 0) + (x 0 - w 0) * (x 1 - w 1)) ^ 2 := by
  rw [hyperbolaObj_apply, ← hw]; ring
/-- Bounded-ball two-sided quadratic growth for `hyperbolaObj`: for any `R ≥ 2`, on
`{x | ‖x‖ ≤ R ∧ infDist x M ≤ 1 / 2}`, `(1 / 2) d² ≤ hyperbolaObj x ≤ ((R + 1)² / 2) d²`. -/
theorem hyperbolaObj_boundedBall_quadGrowth {R : ℝ} (hR : 2 ≤ R) : ∀ x : EuclideanSpace ℝ (Fin 2),
    ‖x‖ ≤ R → Metric.infDist x (globalMinimizers hyperbolaObj) ≤ 1 / 2 →
    (1 / 2 : ℝ) * Metric.infDist x (globalMinimizers hyperbolaObj) ^ 2 ≤ hyperbolaObj x ∧
      hyperbolaObj x ≤
        ((R + 1) ^ 2 / 2) * Metric.infDist x (globalMinimizers hyperbolaObj) ^ 2 := by
  intro x hxR hxd; rw [hyperbolaObj_globalMinimizers] at hxd ⊢
  have h14 : (7 / 5 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  obtain ⟨hl, hu, _⟩ := hyperbola_two_sided_sq (σ := 1) one_pos hxR hxd (by rw [mul_one]; linarith)
  dsimp only [scaledHyperbolaSet] at hl hu
  have hc₁ : (1 : ℝ) ≤ (√(2 * 1) - (1 / 2 : ℝ) / 2) ^ 2 := by
    have h := pow_le_pow_left₀ zero_le_one
      (by rw [mul_one]; linarith : (1 : ℝ) ≤ √(2 * 1) - 1 / 4) 2
    linarith [h]
  have hc₂ : (R + (3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ 2 ≤ (R + 1) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  rw [hyperbolaObj_apply]
  exact ⟨by linarith [(mul_le_mul_of_nonneg_right hc₁ (sq_nonneg _)).trans hl],
    by linarith [hu.trans (mul_le_mul_of_nonneg_right hc₂ (sq_nonneg _))]⟩
/-- Global quadratic growth `HasQuadGrowth` fails for `hyperbolaObj` along `(t, 0)` as `t → ∞`,
confirming the need for bounded-domain truncation. -/
theorem hyperbolaObj_not_hasQuadGrowth : ¬ ∃ r c₁ c₂, HasQuadGrowth hyperbolaObj r c₁ c₂ := by
  refine not_hasQuadGrowth_of_seq hyperbolaObj_globalMinVal fun t ht ↦ ?_
  have hw : e2 t t⁻¹ ∈ globalMinimizers hyperbolaObj := by
    rw [hyperbolaObj_globalMinimizers]; simp [mul_inv_cancel₀ ht.ne']
  have hn : ‖e2 t 0 - e2 t t⁻¹‖ = t⁻¹ := (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.2 ht.le)).1
    (by rw [euclid2_norm_sq]; simp [PiLp.sub_apply])
  exact ⟨e2 t 0, (infDist_le_dist_of_mem hw).trans_eq (by rw [dist_eq_norm, hn]),
    by simp [hyperbolaObj_apply]⟩
end HyperbolaSymmetry

end Papers.arxiv_2511_11122
end
