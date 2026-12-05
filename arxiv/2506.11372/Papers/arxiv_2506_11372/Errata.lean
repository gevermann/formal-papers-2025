module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Li, Liang Ding,
   "$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse recovery", arXiv:2506.11372,
   https://arxiv.org/abs/2506.11372. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2506_11372.Defs
public import Papers.arxiv_2506_11372.ProjectedGradient
public import Papers.arxiv_2506_11372.ProximalHalfVariation

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2506_11372.ConvergenceRates
import Papers.arxiv_2506_11372.RegularizerProperties
import Papers.arxiv_2506_11372.WellPosedness
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Formalization Notes Counterexamples and Joint Non-Vacuity Witnesses

Compiling counterexamples on genuine Hilbert-space carriers (`lp (fun _ : ℕ ↦ ℝ) 2` and
`EuclideanSpace ℝ (Fin 2)`) documenting literal discrepancies in Long Li and Liang Ding,
"$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse recovery" (`arXiv:2506.11372`),
together with joint intended-domain non-vacuity witnesses for the main results, proved under
standard Lean axioms.

## Main declarations

* `counterexample_theorem_3_3_range`, `counterexample_theorem_3_3_exponent`: counterexamples to
  Theorem 3.3 for $y \notin \mathcal{R}(A)$ and for $p = 2 \neq q = 1$.
* `counterexample_theorem_3_8_case2`, `counterexample_theorem_3_10`: counterexamples to literal
  Eq. `\eqref{equ3.11}`b (Theorem 3.8, Case 2) and the missing $c_3$ denominator
  in Theorem 3.10.
* `counterexample_theorem_4_9_literal_alg2`: counterexample to literal Algorithm 2
  and Theorem 4.9 using $\mathbb{H}_\alpha$ instead of
  $\mathbb{H}_{\alpha / \overline{L}}$.
* `counterexample_theorem_5_9_no_y_convergence`, `counterexample_theorem_5_9_infinite_dim`:
  finite- and infinite-dimensional counterexamples to Theorem 5.9.
* `exists_joint_sourceCondition_and_discrepancy_witness`, `exists_joint_pg_and_radius_witness`:
  joint intended-domain non-vacuity witnesses for the main theorems.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2506_11372

/-! ### Private auxiliary constructions on $\ell_2(\mathbb{N}, \mathbb{R})$ -/

private lemma lp_add_apply (x y : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) : (x + y) i = x i + y i := rfl
private lemma lp_sub_apply (x y : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) : (x - y) i = x i - y i := rfl
private lemma lp_smul_apply (c : ℝ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) :
    (c • x) i = c * x i := rfl

private theorem abs_apply_le_norm (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : ℕ) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x i

private theorem l1Norm_smul_stdBasis (i : ℕ) (t : ℝ) :
    l1Norm (t • stdBasis i) = ENNReal.ofReal |t| := by
  rw [l1Norm_smul, l1Norm_stdBasis, mul_one, ← ofReal_norm, Real.norm_eq_abs]

private theorem diagOp_memℓp (d : ℕ → ℝ) (hd : ∀ k, |d k| ≤ 1)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) : Memℓp (fun k ↦ d k * x k) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp_rw [hto, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine (summable_sq x).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  have h1 : (d k) ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (d k)) (hd k) 2
  rw [mul_pow]; nlinarith [sq_nonneg (x k)]

private def diagLinear (d : ℕ → ℝ) (hd : ∀ k, |d k| ≤ 1) :
    lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 where
  toFun x := ⟨fun k ↦ d k * x k, diagOp_memℓp d hd x⟩
  map_add' x y := by ext k; exact mul_add (d k) (x k) (y k)
  map_smul' c x := by ext k; change d k * (c * x k) = c * (d k * x k); ring

private def diagOp (d : ℕ → ℝ) (hd : ∀ k, |d k| ≤ 1) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  (diagLinear d hd).mkContinuous 1 fun x ↦ by
    rw [one_mul]
    have hsq : ‖diagLinear d hd x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← tsum_sq_eq_norm_sq, ← tsum_sq_eq_norm_sq]
      refine (summable_sq _).tsum_le_tsum (fun k ↦ ?_) (summable_sq x)
      change (d k * x k) ^ 2 ≤ (x k) ^ 2
      have h1 : (d k) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (d k)) (hd k) 2
      rw [mul_pow]; nlinarith [sq_nonneg (x k)]
    nlinarith [norm_nonneg (diagLinear d hd x), norm_nonneg x]

private theorem diagOp_apply (d : ℕ → ℝ) (hd : ∀ k, |d k| ≤ 1)
    (x : lp (fun _ : ℕ ↦ ℝ) 2) (k : ℕ) : diagOp d hd x k = d k * x k := rfl

private theorem diagOp_stdBasis (d : ℕ → ℝ) (hd : ∀ k, |d k| ≤ 1) (k : ℕ) :
    diagOp d hd (stdBasis k) = d k • stdBasis k := by
  ext j; rw [diagOp_apply, lp_smul_apply, stdBasis_apply]
  split_ifs with h
  · subst h; ring
  · ring

private theorem diagOp_adjoint (d : ℕ → ℝ) (hd : ∀ k, |d k| ≤ 1) :
    (diagOp d hd).adjoint = diagOp d hd := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left,
    ← (lp.hasSum_inner (𝕜 := ℝ) x (diagOp d hd y)).tsum_eq,
    ← (lp.hasSum_inner (𝕜 := ℝ) (diagOp d hd x) y).tsum_eq]
  exact tsum_congr fun k ↦ by simp only [RCLike.inner_apply, conj_trivial, diagOp_apply]; ring

private theorem adjoint_smul_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) :
    (c • ContinuousLinearMap.id ℝ E).adjoint = c • ContinuousLinearMap.id ℝ E := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right]

private theorem hasSum_inv_sub_inv_succ (m : ℕ) :
    HasSum (fun k : ℕ ↦ 1 / ((k + m + 1 : ℕ) : ℝ) - 1 / ((k + m + 2 : ℕ) : ℝ))
      (1 / ((m + 1 : ℕ) : ℝ)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ N : ℕ,
        ∑ k ∈ Finset.range N, (1 / ((k + m + 1 : ℕ) : ℝ) - 1 / ((k + m + 2 : ℕ) : ℝ)) =
          1 / ((m + 1 : ℕ) : ℝ) - 1 / ((N + m + 1 : ℕ) : ℝ) := fun N ↦ by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih,
          show ((n + 1 + m + 1 : ℕ) : ℝ) = ((n + m + 2 : ℕ) : ℝ) by push_cast; ring]
        ring
    simp_rw [hsum]
    have htail : Tendsto (fun N : ℕ ↦ 1 / ((N + m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ by positivity)
        (fun N ↦ one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
        tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero] using (tendsto_const_nhds (x := 1 / ((m + 1 : ℕ) : ℝ))).sub htail
  · intro k
    have hdiv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((k + m + 1 : ℕ) : ℝ))
      (by push_cast; linarith : ((k + m + 1 : ℕ) : ℝ) ≤ ((k + m + 2 : ℕ) : ℝ))
    linarith

private theorem inv_sq_le_inv_sub_inv {t : ℝ} (ht : 0 < t) :
    1 / (t + 1) ^ 2 ≤ 1 / t - 1 / (t + 1) := by
  have ht1 : 0 < t + 1 := by linarith
  rw [show 1 / t - 1 / (t + 1) = 1 / (t * (t + 1)) by field_simp; ring]
  exact one_div_le_one_div_of_le (mul_pos ht ht1) (by nlinarith)

private theorem summable_inv_succ_sq : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) ^ 2) := by
  rw [← summable_nat_add_iff 1]
  refine (hasSum_inv_sub_inv_succ 0).summable.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have h1 : ((k + 0 + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have h2 : ((k + 0 + 2 : ℕ) : ℝ) = (k : ℝ) + 1 + 1 := by push_cast; ring
  rw [h1, h2]; exact inv_sq_le_inv_sub_inv (by positivity)

private theorem tikhonovObj_id_le_of_toReal {yδ xMin z : lp (fun _ : ℕ ↦ ℝ) 2} {α β : ℝ}
    (hβ : 0 ≤ β) (hβα : β ≤ α) (hxMin : l1Norm xMin ≠ ⊤) (hz : l1Norm z ≠ ⊤)
    (hle : (1 / 2 : ℝ) * ‖xMin - yδ‖ ^ 2 + (α * (l1Norm xMin).toReal ^ 2 - β * ‖xMin‖ ^ 2) ≤
      (1 / 2 : ℝ) * ‖z - yδ‖ ^ 2 + (α * (l1Norm z).toReal ^ 2 - β * ‖z‖ ^ 2)) :
    tikhonovObj (ContinuousLinearMap.id ℝ _) yδ 2 α β xMin ≤
      tikhonovObj (ContinuousLinearMap.id ℝ _) yδ 2 α β z := by
  have hreg_ne : ∀ w : lp (fun _ : ℕ ↦ ℝ) 2, l1Norm w ≠ ⊤ → regAlphaBeta α β w ≠ ⊤ := fun w hw ↦
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hw))
      (by rw [regAlphaBeta_def]; exact tsub_le_self)
  have hto : ∀ w : lp (fun _ : ℕ ↦ ℝ) 2, l1Norm w ≠ ⊤ →
      tikhonovObj (ContinuousLinearMap.id ℝ _) yδ 2 α β w =
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖w - yδ‖ ^ 2 +
          (α * (l1Norm w).toReal ^ 2 - β * ‖w‖ ^ 2)) := fun w hw ↦ by
    have hfin : tikhonovObj (ContinuousLinearMap.id ℝ _) yδ 2 α β w ≠ ⊤ := by
      rw [tikhonovObj_def, ENNReal.add_ne_top]; exact ⟨ENNReal.ofReal_ne_top, hreg_ne w hw⟩
    rw [← ENNReal.ofReal_toReal hfin, tikhonovObj_def,
      ENNReal.toReal_add ENNReal.ofReal_ne_top (hreg_ne w hw),
      ENNReal.toReal_ofReal (by positivity), toReal_regAlphaBeta hβ hβα hw,
      ContinuousLinearMap.id_apply, Real.rpow_two]
  rw [hto xMin hxMin, hto z hz]; exact ENNReal.ofReal_le_ofReal hle

private theorem isTikhonovMinimizer_id_smul_stdBasis {α β s : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hβα : β ≤ α) :
    IsTikhonovMinimizer (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (s • stdBasis 0) 2 α β ((s / (1 + 2 * (α - β))) • stdBasis 0) := by
  have hden : 0 < 1 + 2 * (α - β) := by linarith
  set t₀ : ℝ := s / (1 + 2 * (α - β))
  set xMin : lp (fun _ : ℕ ↦ ℝ) 2 := t₀ • stdBasis 0
  rw [isTikhonovMinimizer_iff]
  intro z
  by_cases hz : l1Norm z = ⊤
  · rw [not_ne_iff.mp (mt (tikhonovObj_ne_top_iff _ _ 2 hα β z).mp (not_not.mpr hz))]
    exact le_top
  · have hxMin_l1 : l1Norm xMin = ENNReal.ofReal |t₀| := l1Norm_smul_stdBasis 0 t₀
    refine tikhonovObj_id_le_of_toReal hβ hβα (by rw [hxMin_l1]; exact ENNReal.ofReal_ne_top) hz ?_
    rw [hxMin_l1, ENNReal.toReal_ofReal (abs_nonneg t₀), norm_smul_stdBasis, sq_abs,
      show xMin - s • stdBasis 0 = (t₀ - s) • stdBasis 0 by dsimp only [xMin]; rw [sub_smul],
      norm_smul_stdBasis, sq_abs]
    have hnorm_le : ‖z‖ ^ 2 ≤ (l1Norm z).toReal ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg z) (norm_le_toReal_l1Norm hz) 2
    have hsplit_z := norm_sq_eq_sq_add_sub_single z 0
    have hsplit_sub := norm_sq_eq_sq_add_sub_single (z - s • stdBasis 0) 0
    have hcoord0 : (z - s • stdBasis 0) 0 = z 0 - s := by
      rw [lp_sub_apply, lp_smul_apply, stdBasis_apply]; simp
    have htail_eq :
        (z - s • stdBasis 0) - (z - s • stdBasis 0) 0 • stdBasis 0 = z - z 0 • stdBasis 0 := by
      ext i; simp only [lp_sub_apply, lp_smul_apply, stdBasis_apply]; split_ifs <;> ring
    rw [htail_eq, hcoord0] at hsplit_sub
    have hquad : (1 / 2 : ℝ) * (t₀ - s) ^ 2 + (α - β) * t₀ ^ 2 ≤
        (1 / 2 : ℝ) * (z 0 - s) ^ 2 + (α - β) * (z 0) ^ 2 := by
      have hs : s = (1 + 2 * (α - β)) * t₀ := by dsimp only [t₀]; field_simp [hden.ne']
      rw [hs]
      have hident :
          ((1 / 2 : ℝ) * (z 0 - (1 + 2 * (α - β)) * t₀) ^ 2 + (α - β) * (z 0) ^ 2) -
            ((1 / 2 : ℝ) * (t₀ - (1 + 2 * (α - β)) * t₀) ^ 2 + (α - β) * t₀ ^ 2) =
          (1 / 2 + (α - β)) * (z 0 - t₀) ^ 2 := by ring
      linarith [mul_nonneg (show 0 ≤ 1 / 2 + (α - β) by linarith) (sq_nonneg (z 0 - t₀))]
    have hreg_lb : (α - β) * ‖z‖ ^ 2 ≤ α * (l1Norm z).toReal ^ 2 - β * ‖z‖ ^ 2 := by nlinarith
    have hsplit_ab : (α - β) * ‖z‖ ^ 2 =
        (α - β) * (z 0) ^ 2 + (α - β) * ‖z - z 0 • stdBasis 0‖ ^ 2 := by rw [hsplit_z]; ring
    have hlhs_ab : α * t₀ ^ 2 - β * t₀ ^ 2 = (α - β) * t₀ ^ 2 := by ring
    linarith [mul_nonneg (show 0 ≤ 1 / 2 + (α - β) by linarith)
      (sq_nonneg ‖z - z 0 • stdBasis 0‖)]

private theorem satisfiesSourceCondition_id_smul_stdBasis_zero {r η : ℝ} (hr : r ≠ 0) :
    SatisfiesSourceCondition (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (r • stdBasis 0) η (r • stdBasis 0) := by
  rw [satisfiesSourceCondition_iff]
  refine ⟨smul_ne_zero hr (stdBasis_ne_zero 0), ?_, ?_,
    fun i _ ↦ ⟨stdBasis i, by rw [ContinuousLinearMap.adjoint_id]; rfl⟩⟩
  · rw [isSparse_iff]
    refine (Set.finite_singleton 0).subset fun i hi ↦ ?_
    rw [mem_supportSet_iff, lp_smul_apply, stdBasis_apply] at hi
    by_contra hne
    exact hi (by simp [Set.mem_singleton_iff.not.mp hne])
  · rw [isRegMinimumSolution_iff]
    exact ⟨rfl, fun x hx ↦ by rw [show x = r • stdBasis 0 from hx]⟩

private theorem variational_ineq_id_single {α β r L : ℝ} (hβ : 0 ≤ β) (hβα : β ≤ α)
    (hr : 0 < r) {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : l1Norm x ≠ ⊤)
    (hL : (l1Norm x).toReal ≤ L) :
    l1Norm (x - r • stdBasis 0) ≠ ⊤ ∧
      r * (α - β) * (l1Norm (x - r • stdBasis 0)).toReal ≤
        (regAlphaBeta α β x).toReal - (regAlphaBeta α β (r • stdBasis 0)).toReal +
          (2 * (L + r) * α - 0 * β) * ‖x - r • stdBasis 0‖ := by
  have hα : 0 ≤ α := hβ.trans hβα
  set xDag : lp (fun _ : ℕ ↦ ℝ) 2 := r • stdBasis 0
  have hxd_l1 : l1Norm xDag = ENNReal.ofReal r := by rw [l1Norm_smul_stdBasis, abs_of_pos hr]
  have hxd_ne : l1Norm xDag ≠ ⊤ := by rw [hxd_l1]; exact ENNReal.ofReal_ne_top
  refine ⟨ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx, hxd_ne⟩) (l1Norm_sub_le x xDag), ?_⟩
  set u : lp (fun _ : ℕ ↦ ℝ) 2 := x - x 0 • stdBasis 0
  have hl1_x_split := l1Norm_eq_add_sub_single x 0
  have hu_ne : l1Norm u ≠ ⊤ := ne_top_of_le_ne_top hx (hl1_x_split ▸ le_add_self)
  have hl1_x : (l1Norm x).toReal = |x 0| + (l1Norm u).toReal := by
    rw [hl1_x_split, ENNReal.toReal_add eNorm_ne_top hu_ne, toReal_eNorm, Real.norm_eq_abs]
  have hdiff_0 : (x - xDag) 0 = x 0 - r := by
    rw [lp_sub_apply, lp_smul_apply, stdBasis_apply]; simp
  have hdiff_tail : (x - xDag) - (x - xDag) 0 • stdBasis 0 = u := by
    ext i; dsimp only [u, xDag]; simp only [lp_sub_apply, lp_smul_apply, stdBasis_apply]
    split_ifs <;> ring
  have hl1_diff : (l1Norm (x - xDag)).toReal = |x 0 - r| + (l1Norm u).toReal := by
    have hsplit := l1Norm_eq_add_sub_single (x - xDag) 0
    rw [hdiff_tail, hdiff_0] at hsplit
    rw [hsplit, ENNReal.toReal_add eNorm_ne_top hu_ne, toReal_eNorm, Real.norm_eq_abs]
  have hreg_x : (regAlphaBeta α β x).toReal =
      α * (|x 0| + (l1Norm u).toReal) ^ 2 - β * ((x 0) ^ 2 + ‖u‖ ^ 2) := by
    rw [toReal_regAlphaBeta hβ hβα hx, hl1_x, norm_sq_eq_sq_add_sub_single x 0]
  have hreg_xd : (regAlphaBeta α β xDag).toReal = α * r ^ 2 - β * r ^ 2 := by
    rw [toReal_regAlphaBeta hβ hβα hxd_ne, hxd_l1, ENNReal.toReal_ofReal hr.le,
      norm_smul_stdBasis, abs_of_pos hr]
  set B₁ : ℝ := (l1Norm u).toReal
  set B₂ : ℝ := ‖u‖ ^ 2
  set γ : ℝ := |x 0| + B₁ + r
  have hB₁_nn : 0 ≤ B₁ := ENNReal.toReal_nonneg
  have hγ_nn : 0 ≤ γ := by dsimp only [γ]; linarith [abs_nonneg (x 0)]
  have hγ_le : γ ≤ L + r := by dsimp only [γ]; linarith
  have hT₂ : 0 ≤ γ * B₁ - B₂ := by
    have hB₂_le : B₂ ≤ B₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg u) (norm_le_toReal_l1Norm hu_ne) 2
    have h1 : B₁ ^ 2 ≤ γ * B₁ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by dsimp only [γ]; linarith [abs_nonneg (x 0)]) hB₁_nn
    linarith
  have hDA : r - |x 0| ≤ |x 0 - r| := by
    calc r - |x 0| = |r| - |x 0| := by rw [abs_of_pos hr]
      _ ≤ |r - x 0| := abs_sub_abs_le_abs_sub r (x 0)
      _ = |x 0 - r| := abs_sub_comm r (x 0)
  have hT₁ : (x 0) ^ 2 - r ^ 2 ≤ γ * |x 0 - r| := by
    have hfac : (x 0) ^ 2 - r ^ 2 = (|x 0| + r) * (|x 0| - |r|) := by
      rw [← sq_abs (x 0), abs_of_pos hr]; ring
    have h1 := mul_le_mul_of_nonneg_left (a := |x 0| + r) (abs_sub_abs_le_abs_sub (x 0) r)
      (by linarith [abs_nonneg (x 0)])
    have h2 := mul_le_mul_of_nonneg_right (by dsimp only [γ]; linarith : |x 0| + r ≤ γ)
      (abs_nonneg (x 0 - r))
    linarith
  have habs_le_norm : |x 0 - r| ≤ ‖x - xDag‖ := by
    simpa only [hdiff_0] using abs_apply_le_norm (x - xDag) 0
  have hident :
      (α - β) * γ * (|x 0 - r| + B₁) -
          ((α * (|x 0| + B₁) ^ 2 - β * ((x 0) ^ 2 + B₂)) - (α * r ^ 2 - β * r ^ 2)) =
        α * γ * (r - |x 0|) + (α - β) * γ * |x 0 - r| + β * ((x 0) ^ 2 - r ^ 2) -
          β * (γ * B₁ - B₂) := by
    dsimp only [γ]; ring
  have h1 := mul_le_mul_of_nonneg_left hDA (mul_nonneg hα hγ_nn)
  have h2 := mul_le_mul_of_nonneg_left hT₁ hβ
  have h3 := mul_nonneg hβ hT₂
  have hlhs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by dsimp only [γ]; linarith [abs_nonneg (x 0)] : r ≤ γ)
      (sub_nonneg.mpr hβα))
    (add_nonneg (abs_nonneg (x 0 - r)) hB₁_nn)
  have hrhs1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hγ_le (by linarith : 0 ≤ 2 * α)) (abs_nonneg (x 0 - r))
  have hrhs2 := mul_le_mul_of_nonneg_left habs_le_norm
    (mul_nonneg (by linarith : 0 ≤ 2 * α) (le_trans hγ_nn hγ_le))
  rw [hl1_diff, hreg_x, hreg_xd]
  linarith

private theorem halfVariation_smul_stdBasis_zero {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    halfVariation α (t • stdBasis 0) = (t / (1 + 2 * α)) • stdBasis 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hne : t • stdBasis 0 ≠ 0 := smul_ne_zero ht_pos.ne' (stdBasis_ne_zero 0)
    set τ : ℝ := 2 * α * t / (1 + 2 * α)
    have hden : 0 < 1 + 2 * α := by linarith
    have hτ_pos : 0 < τ := div_pos (by positivity) hden
    have hτ_lt : τ < t := by dsimp only [τ]; rw [div_lt_iff₀ hden]; nlinarith
    have hexcess : softExcessSum (t • stdBasis 0) τ = t - τ := by
      rw [softExcessSum_def, tsum_eq_single (0 : ℕ) fun i hi ↦ by
        rw [lp_smul_apply, stdBasis_apply]; simp [hi, max_eq_right (neg_nonpos.mpr hτ_pos.le)]]
      rw [lp_smul_apply, stdBasis_apply]
      simp [abs_of_pos ht_pos, max_eq_left (sub_nonneg.mpr hτ_lt.le)]
    have hτ_eq : hvThreshold α (t • stdBasis 0) = τ := by
      symm; refine (hvThreshold_unique hα hne).mp ⟨hτ_pos, ?_⟩
      rw [hexcess]; dsimp only [τ]; field_simp [hden.ne']; ring
    ext i; rw [halfVariation_eq_softThreshold hα hne i, hτ_eq]
    by_cases hi : i = 0
    · subst hi; rw [lp_smul_apply, lp_smul_apply, stdBasis_apply]
      simp only [↓reduceIte, mul_one, abs_of_pos ht_pos]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hτ_lt)]
      dsimp only [τ]; field_simp [ht_pos.ne', hden.ne']; ring
    · rw [lp_smul_apply, lp_smul_apply, stdBasis_apply]; simp [hi, hτ_pos.le]

/-! ### Part 1: Compiling counterexamples on genuine Hilbert-space carriers -/

/-- Counterexample showing that requiring $y^{\delta_n} \in \mathcal{R}(A)$ with
$\|y - y^{\delta_n}\| \le \delta_n \to 0$ and $\delta_n^2 / \alpha_n \to 0$ does not guarantee
existence of an $\mathcal{R}_\eta$-minimum solution to $Ax = y$ when $y \notin \mathcal{R}(A)$. -/
theorem counterexample_theorem_3_3_range :
    ∃ (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (y : lp (fun _ : ℕ ↦ ℝ) 2) (ySeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2)
      (δSeq αSeq βSeq : ℕ → ℝ),
      (∀ n, ∃ z : lp (fun _ : ℕ ↦ ℝ) 2, A z = ySeq n) ∧
      (∀ n, 0 ≤ δSeq n ∧ ‖y - ySeq n‖ ≤ δSeq n) ∧
      Tendsto δSeq atTop (𝓝 0) ∧
      (∀ n, 0 < βSeq n ∧ βSeq n < αSeq n) ∧
      Tendsto αSeq atTop (𝓝 0) ∧
      Tendsto βSeq atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (δSeq n) ^ 2 / αSeq n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ βSeq n / αSeq n) atTop (𝓝 (1 / 2 : ℝ)) ∧
      ¬ ∃ xDag : lp (fun _ : ℕ ↦ ℝ) 2, IsRegMinimumSolution A y (1 / 2) xDag := by
  let d : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hd : ∀ k, |d k| ≤ 1 := fun k ↦ by
    dsimp only [d]; rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  let A := diagOp d hd
  have hy_mem : Memℓp d 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    simp_rw [hto, Real.rpow_two, Real.norm_eq_abs, sq_abs, d, div_pow, one_pow]
    exact summable_inv_succ_sq
  let y : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨d, hy_mem⟩
  let ySeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ ∑ k ∈ Finset.range (n + 1), d k • stdBasis k
  let δSeq : ℕ → ℝ := fun n ↦ ‖y - ySeq n‖
  let αSeq : ℕ → ℝ := fun n ↦ 1 / Real.sqrt ((n : ℝ) + 1)
  let βSeq : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * αSeq n
  have hySeq_apply : ∀ n j, ySeq n j = if j < n + 1 then d j else 0 := fun n j ↦ by
    dsimp only [ySeq]
    induction n with
    | zero =>
      rw [Finset.sum_range_one, lp_smul_apply, stdBasis_apply]
      by_cases hj : j = 0 <;> simp [hj]
    | succ m ih =>
      rw [Finset.sum_range_succ, lp_add_apply, ih, lp_smul_apply, stdBasis_apply]
      by_cases h1 : j < m + 1
      · simp [h1, Nat.lt_succ_of_lt h1, Nat.ne_of_lt h1]
      · by_cases h2 : j = m + 1
        · subst h2; simp
        · simp [h1, h2, show ¬ j < m + 2 by omega]
  have hδ_sq_le : ∀ n, (δSeq n) ^ 2 ≤ 1 / ((n : ℝ) + 1) := fun n ↦ by
    dsimp only [δSeq]; rw [← tsum_sq_eq_norm_sq]
    have hsplit := (summable_sq (y - ySeq n)).sum_add_tsum_nat_add (n + 1)
    have hhead : ∑ k ∈ Finset.range (n + 1), ((y - ySeq n) k) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [lp_sub_apply, hySeq_apply]
        change (d k - if k < n + 1 then d k else 0) ^ 2 = 0
        simp [Finset.mem_range.mp hk]
    rw [hhead, zero_add] at hsplit; rw [← hsplit]
    have htele := hasSum_inv_sub_inv_succ n
    have hle_term : ∀ k : ℕ, ((y - ySeq n) (k + (n + 1))) ^ 2 ≤
        1 / ((k + n + 1 : ℕ) : ℝ) - 1 / ((k + n + 2 : ℕ) : ℝ) := fun k ↦ by
      rw [lp_sub_apply, hySeq_apply]
      have hnot : ¬ k + (n + 1) < n + 1 := by omega
      change (d (k + (n + 1)) - if k + (n + 1) < n + 1 then d (k + (n + 1)) else 0) ^ 2 ≤ _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, sub_zero]
      dsimp only [d]; rw [div_pow, one_pow]
      rw [show ((k + n + 1 : ℕ) : ℝ) = (k : ℝ) + (n : ℝ) + 1 by push_cast; ring,
        show ((k + n + 2 : ℕ) : ℝ) = ((k : ℝ) + (n : ℝ) + 1) + 1 by push_cast; ring,
        show ((k + (n + 1) : ℕ) : ℝ) + 1 = ((k : ℝ) + (n : ℝ) + 1) + 1 by push_cast; ring]
      exact inv_sq_le_inv_sub_inv (by positivity)
    have hcomp :=
      ((summable_sq (y - ySeq n)).comp_injective (add_left_injective (n + 1))).tsum_le_tsum
        hle_term htele.summable
    rw [htele.tsum_eq] at hcomp; simpa [Nat.cast_add, Nat.cast_one] using hcomp
  have hα_lim : Tendsto αSeq atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ by
      dsimp only [Function.comp_def, αSeq]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hδ_le_α : ∀ n, δSeq n ≤ αSeq n := fun n ↦ by
    have hsq := hδ_sq_le n
    have hα_sq : (αSeq n) ^ 2 = 1 / ((n : ℝ) + 1) := by
      dsimp only [αSeq]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    nlinarith [norm_nonneg (y - ySeq n), show 0 ≤ αSeq n by dsimp only [αSeq]; positivity]
  refine ⟨A, y, ySeq, δSeq, αSeq, βSeq, fun n ↦ ⟨∑ k ∈ Finset.range (n + 1), stdBasis k, ?_⟩,
    fun _ ↦ ⟨norm_nonneg _, le_rfl⟩, squeeze_zero (fun _ ↦ norm_nonneg _) hδ_le_α hα_lim, ?_,
    hα_lim, by simpa only [mul_zero] using hα_lim.const_mul (1 / 2 : ℝ), ?_, ?_, ?_⟩
  · rw [map_sum]; exact Finset.sum_congr rfl fun k _ ↦ diagOp_stdBasis d hd k
  · intro n
    have hpos : 0 < αSeq n := by dsimp only [αSeq]; positivity
    exact ⟨by dsimp only [βSeq]; linarith, by dsimp only [βSeq]; linarith⟩
  · refine squeeze_zero (fun _ ↦ by dsimp only [δSeq, αSeq]; positivity) (fun n ↦ ?_) hα_lim
    have hpos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hle := div_le_div_of_nonneg_right (hδ_sq_le n) (show 0 ≤ αSeq n by
      dsimp only [αSeq]; positivity)
    have heq : (1 / ((n : ℝ) + 1)) / αSeq n = αSeq n := by
      dsimp only [αSeq]
      have hsq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      field_simp [hpos.ne']; nlinarith
    rwa [heq] at hle
  · have hconst : (fun n ↦ βSeq n / αSeq n) = fun _ ↦ (1 / 2 : ℝ) := funext fun n ↦ by
      have hne : αSeq n ≠ 0 := by dsimp only [αSeq]; positivity
      dsimp only [βSeq]; field_simp [hne]
    rw [hconst]; exact tendsto_const_nhds
  · rintro ⟨xDag, hxDag⟩
    have hones : ∀ k : ℕ, xDag k = 1 := fun k ↦ by
      have hk := congr_arg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v k)
        (isRegMinimumSolution_iff.mp hxDag).1
      rw [diagOp_apply] at hk; change d k * xDag k = d k at hk
      exact mul_left_cancel₀ (show 0 < d k by dsimp only [d]; positivity).ne'
        (by simpa [mul_one] using hk)
    have hsq_one : Tendsto (fun k : ℕ ↦ (xDag k) ^ 2) atTop (𝓝 1) := by
      simp_rw [hones, one_pow]; exact tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique hsq_one (summable_sq xDag).tendsto_atTop_zero)

/-- Counterexample showing that the exponent condition $\delta_n^p / \alpha_n \to 0$ with
$p = 2 \neq q = 1$ does not guarantee convergence of Tikhonov minimizers even when
$y = 0 \in \mathcal{R}(A)$ has unique sparse $\mathcal{R}_\eta$-minimum solution
$x^\dagger = 0$. -/
theorem counterexample_theorem_3_3_exponent :
    ∃ (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (ySeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) (δSeq αSeq βSeq : ℕ → ℝ),
      (∀ n, ∃ z : lp (fun _ : ℕ ↦ ℝ) 2, A z = ySeq n) ∧
      (∀ n, 0 ≤ δSeq n ∧ ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2) - ySeq n‖ ≤ δSeq n) ∧
      Tendsto δSeq atTop (𝓝 0) ∧
      (∀ n, 0 < βSeq n ∧ βSeq n < αSeq n) ∧
      Tendsto αSeq atTop (𝓝 0) ∧
      Tendsto βSeq atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (δSeq n) ^ 2 / αSeq n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ βSeq n / αSeq n) atTop (𝓝 (1 / 2 : ℝ)) ∧
      IsRegMinimumSolution A 0 (1 / 2) 0 ∧
      (∀ x, IsRegMinimumSolution A 0 (1 / 2) x → x = 0) ∧
      ∀ xSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
        (∀ n, IsTikhonovMinimizer A (ySeq n) 1 (αSeq n) (βSeq n) (xSeq n)) →
        (∀ n ≥ 1, (1 / 2 : ℝ) < ‖xSeq n‖) ∧
        ¬ Tendsto xSeq atTop (𝓝 0) ∧
        ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 0) := by
  let d : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
  have hd : ∀ k, |d k| ≤ 1 := fun k ↦ by
    dsimp only [d]; rw [abs_of_pos (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  let A := diagOp d hd
  let δSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ 2
  let ySeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ δSeq n • stdBasis n
  let αSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) ^ 3
  let βSeq : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * αSeq n
  have h1div : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ_lim : Tendsto δSeq atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero] using
      (h1div.pow 2).congr fun n ↦ by dsimp only [δSeq]; rw [div_pow, one_pow]
  have hα_lim : Tendsto αSeq atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (3 : ℕ) ≠ 0)] using
      (h1div.pow 3).congr fun n ↦ by dsimp only [αSeq]; rw [div_pow, one_pow]
  have hker : ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, A x = 0 → x = 0 := fun x hx ↦ by
    ext k
    have hk : d k * x k = 0 := congr_arg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v k) hx
    exact (mul_eq_zero.mp hk).resolve_left (ne_of_gt (by dsimp only [d]; positivity))
  refine ⟨A, ySeq, δSeq, αSeq, βSeq, fun n ↦ ⟨stdBasis n, diagOp_stdBasis d hd n⟩, ?_, hδ_lim, ?_,
    hα_lim, by simpa only [mul_zero] using hα_lim.const_mul (1 / 2 : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨by dsimp only [δSeq]; positivity, ?_⟩
    rw [zero_sub, norm_neg, norm_smul_stdBasis, abs_of_pos (by dsimp only [δSeq]; positivity)]
  · intro n
    have hpos : 0 < αSeq n := by dsimp only [αSeq]; positivity
    exact ⟨by dsimp only [βSeq]; linarith, by dsimp only [βSeq]; linarith⟩
  · refine h1div.congr fun n ↦ ?_
    dsimp only [δSeq, αSeq]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  · have hconst : (fun n ↦ βSeq n / αSeq n) = fun _ ↦ (1 / 2 : ℝ) := funext fun n ↦ by
      have hne : αSeq n ≠ 0 := by dsimp only [αSeq]; positivity
      dsimp only [βSeq]; field_simp [hne]
    rw [hconst]; exact tendsto_const_nhds
  · rw [isRegMinimumSolution_iff]; exact ⟨map_zero A, fun x hx ↦ by rw [hker x hx]⟩
  · exact fun x hx ↦ hker x (isRegMinimumSolution_iff.mp hx).1
  · intro xSeq hmin
    have hlb : ∀ n ≥ 1, (1 / 2 : ℝ) < ‖xSeq n‖ := fun n hn ↦ by
      by_contra hle; push Not at hle
      have hmin_n := (isTikhonovMinimizer_iff.mp (hmin n)) (stdBasis n)
      have hrhs : tikhonovObj A (ySeq n) 1 (αSeq n) (βSeq n) (stdBasis n) =
          ENNReal.ofReal ((1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 3) := by
        rw [tikhonovObj_def, diagOp_stdBasis d hd n, show d n • stdBasis n - ySeq n = 0 from
          sub_self _, norm_zero, Real.zero_rpow one_ne_zero, mul_zero, ENNReal.ofReal_zero,
          zero_add]
        have hne : regAlphaBeta (αSeq n) (βSeq n) (stdBasis n) ≠ ⊤ :=
          (regAlphaBeta_ne_top_iff (by dsimp only [αSeq]; positivity) _ _).mpr
            (by rw [l1Norm_stdBasis]; exact ENNReal.one_ne_top)
        rw [← ENNReal.ofReal_toReal hne,
          toReal_regAlphaBeta (by dsimp only [βSeq, αSeq]; positivity)
            (by dsimp only [βSeq]; linarith [show 0 < αSeq n by dsimp only [αSeq]; positivity])
            (by rw [l1Norm_stdBasis]; exact ENNReal.one_ne_top),
          l1Norm_stdBasis, norm_stdBasis, ENNReal.toReal_one]
        congr 1; dsimp only [βSeq, αSeq]; ring
      have hcoord_abs : |xSeq n n| ≤ 1 / 2 := (abs_apply_le_norm (xSeq n) n).trans hle
      have hres_lb : (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2 ≤ ‖A (xSeq n) - ySeq n‖ := by
        have h1 := abs_apply_le_norm (A (xSeq n) - ySeq n) n
        rw [lp_sub_apply, diagOp_apply, lp_smul_apply, stdBasis_apply] at h1
        simp only [↓reduceIte, mul_one] at h1
        have heq : d n * xSeq n n - δSeq n = -((1 - xSeq n n) / ((n : ℝ) + 1) ^ 2) := by
          dsimp only [d, δSeq]; ring
        rw [heq, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)] at h1
        have hnum : (1 / 2 : ℝ) ≤ |1 - xSeq n n| := by
          have := (abs_le.mp hcoord_abs).2; rw [abs_of_nonneg (by linarith)]; linarith
        exact (div_le_div_of_nonneg_right hnum (by positivity)).trans h1
      have hlhs : ENNReal.ofReal ((1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2) ≤
          tikhonovObj A (ySeq n) 1 (αSeq n) (βSeq n) (xSeq n) := by
        rw [tikhonovObj_def]; refine le_trans ?_ le_self_add
        rw [div_one, one_mul, Real.rpow_one]; exact ENNReal.ofReal_le_ofReal hres_lb
      have hn1 : (2 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr hn]
      have hlt_real : (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 3 < (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2 :=
        div_lt_div_of_pos_left (by norm_num) (by positivity) (by nlinarith)
      rw [hrhs] at hmin_n
      exact not_lt_of_ge (hlhs.trans hmin_n)
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_real)
    have hno_sub : ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 0) := by
      rintro ⟨φ, hφ, hlim⟩
      have hnorm : Tendsto (fun k ↦ ‖xSeq (φ k)‖) atTop (𝓝 0) := by
        simpa only [Function.comp_def, norm_zero] using
          (continuous_norm.tendsto (0 : lp (fun _ : ℕ ↦ ℝ) 2)).comp hlim
      linarith [ge_of_tendsto hnorm
        (eventually_atTop.mpr ⟨1, fun k hk ↦ (hlb (φ k) (hk.trans (hφ.id_le k))).le⟩)]
    exact ⟨hlb, fun hlim ↦ hno_sub ⟨id, strictMono_id, hlim⟩, hno_sub⟩

/-- Counterexample showing that the literal residual inequality in the $q > 1$ convergence-rate
statement (bounding $\|Ax_{\alpha,\beta}^\delta - y^\delta\|_Y$ rather than its $q$-th power with
leading factor $2q$) fails for $A = \mathrm{id}$, $q = 2$, and small $\delta, \alpha, \beta$. -/
theorem counterexample_theorem_3_8_case2 :
    let A := ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    let δ : ℝ := 1 / 10000
    let α : ℝ := 1 / 10000
    let β : ℝ := 1 / 20000
    let xDag : lp (fun _ : ℕ ↦ ℝ) 2 := stdBasis 0
    let y : lp (fun _ : ℕ ↦ ℝ) 2 := stdBasis 0
    let yδ : lp (fun _ : ℕ ↦ ℝ) 2 := (1 - δ) • stdBasis 0
    let xMin : lp (fun _ : ℕ ↦ ℝ) 2 := ((1 - δ) / (1 + 2 * (α - β))) • stdBasis 0
    let c₁ : ℝ := 6
    let c₂ : ℝ := 0
    let c₃ : ℝ := 1
    let M : ℝ := δ ^ 2 / 2 + (α - β)
    (0 < β ∧ β < α ∧ 0 < δ ∧ ‖y - yδ‖ ≤ δ) ∧
      SatisfiesSourceCondition A y (β / α) xDag ∧
      IsTikhonovMinimizer A yδ 2 α β xMin ∧
      (c₂ < c₁ ∧ 0 < c₁ ∧ 0 < c₃ ∧
        ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, regAlphaBeta α β x ≤ ENNReal.ofReal M →
          l1Norm (x - xDag) ≠ ⊤ ∧
            c₃ * (α - β) * (l1Norm (x - xDag)).toReal ≤
              (regAlphaBeta α β x).toReal - (regAlphaBeta α β xDag).toReal +
                (c₁ * α - c₂ * β) * ‖A x - A xDag‖) ∧
      2 * (δ ^ 2 / 2 + (c₁ * α - c₂ * β) * δ +
        (2 - 1) * (2 : ℝ) ^ (1 / ((2 : ℝ) - 1)) *
          (c₁ * α - c₂ * β) ^ (2 / ((2 : ℝ) - 1)) / 2) < ‖A xMin - yδ‖ := by
  intro A δ α β xDag y yδ xMin c₁ c₂ c₃ M
  have hβ : 0 < β := by dsimp only [β]; norm_num
  have hβα : β < α := by dsimp only [α, β]; norm_num
  have hα : 0 < α := hβ.trans hβα
  refine ⟨?_, ?_, isTikhonovMinimizer_id_smul_stdBasis hα hβ.le hβα.le, ?_, ?_⟩
  · refine ⟨hβ, hβα, by dsimp only [δ]; norm_num, ?_⟩
    have hsub : y - yδ = δ • stdBasis 0 := by dsimp only [y, yδ]; rw [sub_smul, one_smul]; abel
    rw [hsub, norm_smul_stdBasis, abs_of_pos (by dsimp only [δ]; norm_num)]
  · simpa only [one_smul] using
      satisfiesSourceCondition_id_smul_stdBasis_zero (r := 1) (η := β / α) one_ne_zero
  · refine ⟨by dsimp only [c₁, c₂]; norm_num, by dsimp only [c₁]; norm_num,
      by dsimp only [c₃]; norm_num, fun x hreg ↦ ?_⟩
    have hx_ne : l1Norm x ≠ ⊤ :=
      (regAlphaBeta_ne_top_iff hα β x).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hreg)
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((sub_mul_l1Norm_sq_le_regAlphaBeta hβ.le hβα.le x).trans hreg)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hβα.le),
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by dsimp only [M, δ, α, β]; norm_num)] at hto
    have hx_le : (l1Norm x).toReal ≤ 2 := by
      have hsq : (l1Norm x).toReal ^ 2 ≤ 4 := by dsimp only [M, δ, α, β] at hto; linarith
      nlinarith [ENNReal.toReal_nonneg (a := l1Norm x)]
    have hvi := variational_ineq_id_single hβ.le hβα.le one_pos hx_ne hx_le
    dsimp only [A, xDag, c₁, c₂, c₃]
    simpa only [one_smul, ContinuousLinearMap.id_apply, show (2 : ℝ) * (2 + 1) = 6 by norm_num]
      using hvi
  · have hsub : A xMin - yδ = ((1 - δ) / (1 + 2 * (α - β)) - (1 - δ)) • stdBasis 0 := by
      dsimp only [A, xMin, yδ]; rw [ContinuousLinearMap.id_apply, ← sub_smul]
    rw [hsub, norm_smul_stdBasis, show (1 : ℝ) / ((2 : ℝ) - 1) = 1 by norm_num,
      show (2 : ℝ) / ((2 : ℝ) - 1) = 2 by norm_num, Real.rpow_one, Real.rpow_two]
    dsimp only [δ, α, β, c₁, c₂]; norm_num

/-- Counterexample showing that omitting the factor $c_3$ from the denominator of the discrepancy
principle bound yields a false inequality for $A = \mathrm{id}$, $q = 2$, $\eta = 1/2$,
$\tau = 1$, and $x^\dagger = \varepsilon e_0$ with $\varepsilon = 1/100$. -/
theorem counterexample_theorem_3_10 :
    let A := ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    let ε : ℝ := 1 / 100
    let δ : ℝ := 1 / 1000
    let xDag : lp (fun _ : ℕ ↦ ℝ) 2 := ε • stdBasis 0
    let y : lp (fun _ : ℕ ↦ ℝ) 2 := ε • stdBasis 0
    let yδ : lp (fun _ : ℕ ↦ ℝ) 2 := (ε - δ) • stdBasis 0
    let α : ℝ := 1 / 8
    let β : ℝ := 1 / 16
    let η : ℝ := 1 / 2
    let τ : ℝ := 1
    let xMin : lp (fun _ : ℕ ↦ ℝ) 2 := (ε - 2 * δ) • stdBasis 0
    let c₁ : ℝ := 4 * ε
    let c₂ : ℝ := 0
    let c₃ : ℝ := ε
    (0 < β ∧ β < α ∧ β = η * α ∧ 0 < δ ∧ ‖y - yδ‖ ≤ δ ∧ 1 ≤ τ) ∧
      SatisfiesSourceCondition A y η xDag ∧
      IsTikhonovMinimizer A yδ 2 α β xMin ∧
      (δ ≤ ‖A xMin - yδ‖ ∧ ‖A xMin - yδ‖ ≤ τ * δ) ∧
      (c₂ < c₁ ∧ 0 < c₁ ∧ 0 < c₃ ∧
        ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, regAlphaBeta α β x ≤ regAlphaBeta α β xDag →
          l1Norm (x - xDag) ≠ ⊤ ∧
            c₃ * (α - β) * (l1Norm (x - xDag)).toReal ≤
              (regAlphaBeta α β x).toReal - (regAlphaBeta α β xDag).toReal +
                (c₁ * α - c₂ * β) * ‖A x - A xDag‖) ∧
      ((c₁ - c₂ * η) * (τ + 1) * δ) / (1 - η) < ‖xMin - xDag‖ := by
  intro A ε δ xDag y yδ α β η τ xMin c₁ c₂ c₃
  have hε : 0 < ε := by dsimp only [ε]; norm_num
  have hβ : 0 < β := by dsimp only [β]; norm_num
  have hβα : β < α := by dsimp only [α, β]; norm_num
  have hα : 0 < α := hβ.trans hβα
  refine ⟨?_, satisfiesSourceCondition_id_smul_stdBasis_zero hε.ne', ?_, ?_, ?_, ?_⟩
  · refine ⟨hβ, hβα, by dsimp only [α, β, η]; norm_num, by dsimp only [δ]; norm_num, ?_, le_rfl⟩
    have hsub : y - yδ = δ • stdBasis 0 := by
      dsimp only [y, yδ]; rw [← sub_smul]; congr 1; ring
    rw [hsub, norm_smul_stdBasis, abs_of_pos (by dsimp only [δ]; norm_num)]
  · have hcoef : (ε - δ) / (1 + 2 * (α - β)) = ε - 2 * δ := by dsimp only [ε, δ, α, β]; norm_num
    simpa only [hcoef] using isTikhonovMinimizer_id_smul_stdBasis (s := ε - δ) hα hβ.le hβα.le
  · have hsub : A xMin - yδ = (-δ) • stdBasis 0 := by
      dsimp only [A, xMin, yδ]; rw [ContinuousLinearMap.id_apply, ← sub_smul]; congr 1; ring
    rw [hsub, norm_smul_stdBasis, abs_neg, abs_of_pos (by dsimp only [δ]; norm_num)]
    exact ⟨le_rfl, by dsimp only [τ]; linarith⟩
  · refine ⟨by dsimp only [c₁, c₂, ε]; norm_num, by dsimp only [c₁, ε]; norm_num, hε,
      fun x hreg ↦ ?_⟩
    have hxd_l1 : l1Norm xDag = ENNReal.ofReal ε := by rw [l1Norm_smul_stdBasis, abs_of_pos hε]
    have hxd_ne : l1Norm xDag ≠ ⊤ := by rw [hxd_l1]; exact ENNReal.ofReal_ne_top
    have hreg_xd_ne : regAlphaBeta α β xDag ≠ ⊤ := (regAlphaBeta_ne_top_iff hα β xDag).mpr hxd_ne
    have hx_ne : l1Norm x ≠ ⊤ :=
      (regAlphaBeta_ne_top_iff hα β x).mp (ne_top_of_le_ne_top hreg_xd_ne hreg)
    have hto := ENNReal.toReal_mono hreg_xd_ne
      ((sub_mul_l1Norm_sq_le_regAlphaBeta hβ.le hβα.le x).trans hreg)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hβα.le), ENNReal.toReal_pow,
      toReal_regAlphaBeta hβ.le hβα.le hxd_ne, hxd_l1, ENNReal.toReal_ofReal hε.le,
      show ‖xDag‖ = ε by dsimp only [xDag]; rw [norm_smul_stdBasis, abs_of_pos hε]] at hto
    have hx_le : (l1Norm x).toReal ≤ ε := by
      have hsq : (l1Norm x).toReal ^ 2 ≤ ε ^ 2 := by nlinarith [sub_pos.mpr hβα]
      nlinarith [ENNReal.toReal_nonneg (a := l1Norm x)]
    have hvi := variational_ineq_id_single hβ.le hβα.le hε hx_ne hx_le
    dsimp only [A, xDag, c₁, c₂, c₃]
    simpa only [ContinuousLinearMap.id_apply, show (2 : ℝ) * (ε + ε) = 4 * ε by ring] using hvi
  · have hsub : xMin - xDag = (-(2 * δ)) • stdBasis 0 := by
      dsimp only [xMin, xDag]; rw [← sub_smul]; congr 1; ring
    rw [hsub, norm_smul_stdBasis, abs_neg, abs_of_pos (by dsimp only [δ]; norm_num)]
    dsimp only [c₁, c₂, ε, δ, η, τ]; norm_num

/-- Counterexample showing that the literal unscaled half-variation iteration using
$\mathbb{H}_\alpha$ rather than $\mathbb{H}_{\alpha / \overline{L}}$ converges to a
non-stationary point when $\overline{L} \neq 1$. -/
theorem counterexample_theorem_4_9_literal_alg2 :
    let A := ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
    let yδ : lp (fun _ : ℕ ↦ ℝ) 2 := stdBasis 0
    let α : ℝ := 1
    let β : ℝ := 1 / 4
    let Lbar : ℝ := 2
    let xStar : lp (fun _ : ℕ ↦ ℝ) 2 := (2 / 9 : ℝ) • stdBasis 0
    (0 < β ∧ β < α ∧ (‖A.adjoint.comp A‖ + 2 * |β|) / 2 < Lbar) ∧
      Tendsto (hvIterLiteral A yδ α β Lbar 0) atTop (𝓝 xStar) ∧
      ¬ IsCompositeStationary (smoothGrad A yδ β) (erealAlphaL1Sq α) xStar := by
  intro A yδ α β Lbar xStar
  have hAdj : A.adjoint = A := ContinuousLinearMap.adjoint_id
  have hiter : hvIterLiteral A yδ α β Lbar 0 =
      fun k ↦ ((2 / 9 : ℝ) * (1 - (1 / 4 : ℝ) ^ k)) • stdBasis 0 := by
    funext k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [hvIterLiteral_succ, ih, hvStepLiteral_def]
      set c : ℝ := (2 / 9 : ℝ) * (1 - (1 / 4 : ℝ) ^ m)
      have hc_nn : 0 ≤ c := by
        have hpow_le : (1 / 4 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        dsimp only [c]; linarith
      have harg : c • stdBasis 0 + (2 * β / Lbar) • (c • stdBasis 0) -
          (1 / Lbar) • A.adjoint (A (c • stdBasis 0) - yδ) =
          ((3 / 4 : ℝ) * c + 1 / 2) • stdBasis 0 := by
        rw [hAdj]; dsimp only [A, yδ, β, Lbar]; simp only [ContinuousLinearMap.id_apply]; module
      rw [harg, halfVariation_smul_stdBasis_zero one_pos (by linarith)]
      congr 1; dsimp only [c, α]; rw [pow_succ]; ring
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by dsimp only [β]; norm_num, by dsimp only [α, β]; norm_num, ?_⟩
    rw [show A.adjoint.comp A = ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2) by rw [hAdj]; rfl]
    have hnorm : ‖ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    have habs : |β| = 1 / 4 := by dsimp only [β]; norm_num
    dsimp only [Lbar]; linarith
  · rw [hiter]
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hcoef :
        Tendsto (fun k : ℕ ↦ (2 / 9 : ℝ) * (1 - (1 / 4 : ℝ) ^ k)) atTop (𝓝 (2 / 9 : ℝ)) := by
      simpa only [sub_zero, mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).const_mul (2 / 9 : ℝ)
    exact hcoef.smul_const (stdBasis 0)
  · intro hstat
    have h1pos : (0 : ℝ) < 1 := by norm_num
    let t₁ : ℝ≥0 := ⟨(1 : ℝ)⁻¹, inv_nonneg.mpr h1pos.le⟩
    have ht₁ : 0 < t₁ := NNReal.coe_pos.mp (inv_pos.mpr h1pos)
    have hfix := (proxGradStep_eq_self_iff_isCompositeStationary
      (isProper_erealAlphaL1Sq α) (lowerSemicontinuous_erealAlphaL1Sq α)
      (convex_epigraph_erealAlphaL1Sq α) ht₁ xStar).mpr hstat
    have hstep := proxGradStep_tikhonov_eq_halfVariation A yδ
      (show 0 < α by dsimp only [α]; norm_num) β h1pos xStar
    change TauCeti.proxGradStep (smoothGrad A yδ β) (erealAlphaL1Sq α) t₁ xStar = _ at hstep
    rw [hfix] at hstep
    have hstep' : xStar = halfVariation α ((10 / 9 : ℝ) • stdBasis 0) := by
      convert hstep using 2
      · rw [div_one]
      · rw [hAdj]; dsimp only [A, yδ, β, xStar]; simp only [ContinuousLinearMap.id_apply]; module
    rw [halfVariation_smul_stdBasis_zero (show 0 < α by dsimp only [α]; norm_num)
      (by norm_num)] at hstep'
    have hcoord := congr_arg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) hstep'
    rw [lp_smul_apply, lp_smul_apply, stdBasis_apply] at hcoord
    dsimp only [α] at hcoord; norm_num at hcoord

/-- Finite-dimensional counterexample showing that $\delta_n \to \delta$ alone (without
$y^{\delta_n} \to y^\delta$) does not ensure stability of stationary points on the $\ell_1$-ball. -/
theorem counterexample_theorem_5_9_no_y_convergence :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : E →L[ℝ] E := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E
    let R : ℝ := 1
    let β : ℝ := 1 / 8
    let y : E := 0
    let yδ : E := EuclideanSpace.single 0 (1 : ℝ)
    let ySeq : ℕ → E := fun _ ↦ -(EuclideanSpace.single 0 (1 : ℝ))
    let δ : ℝ := 1
    let δSeq : ℕ → ℝ := fun _ ↦ 1
    let xStar : E := -(EuclideanSpace.single 0 (1 : ℝ))
    let xStarSeq : ℕ → E := fun _ ↦ xStar
    (∀ n, ‖y - ySeq n‖ ≤ δSeq n) ∧
      ‖y - yδ‖ ≤ δ ∧
      Tendsto δSeq atTop (𝓝 δ) ∧
      (∀ n, IsBallStationary A (ySeq n) β (l1BallFin 2 R) (xStarSeq n)) ∧
      Tendsto xStarSeq atTop (𝓝 xStar) ∧
      ¬ IsBallStationary A yδ β (l1BallFin 2 R) xStar := by
  intro E A R β y yδ ySeq δ δSeq xStar xStarSeq
  have hAdj : A.adjoint = A := adjoint_smul_id (1 / 2 : ℝ)
  have hnorm_e0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : E)‖ = 1 := by
    have hsq : ‖(EuclideanSpace.single 0 (1 : ℝ) : E)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    nlinarith [norm_nonneg (EuclideanSpace.single 0 (1 : ℝ) : E)]
  have hxStar_mem : xStar ∈ l1BallFin 2 R := by
    rw [mem_l1BallFin_iff, Fin.sum_univ_two]; simp [xStar, R]
  refine ⟨?_, ?_, tendsto_const_nhds, ?_, tendsto_const_nhds, ?_⟩
  · intro n; dsimp only [y, ySeq, δSeq]; rw [zero_sub, neg_neg, hnorm_e0]
  · dsimp only [y, yδ, δ]; rw [zero_sub, norm_neg, hnorm_e0]
  · intro n
    rw [isBallStationary_iff]
    refine ⟨hxStar_mem, fun ω hω ↦ ?_⟩
    have hv : (2 * β) • xStarSeq n - A.adjoint (A (xStarSeq n) - ySeq n) =
        (1 / 2 : ℝ) • xStar := by
      rw [hAdj]; dsimp only [A, β, xStarSeq, ySeq, xStar]
      simp only [smul_apply, ContinuousLinearMap.id_apply]; module
    rw [hv]; change ⟪(1 / 2 : ℝ) • xStar, ω - xStar⟫ ≤ 0
    rw [real_inner_smul_left]
    have hinner : ⟪xStar, ω - xStar⟫ = -(ω 0 + 1) := by
      dsimp only [xStar]
      rw [inner_neg_left, inner_sub_right, inner_neg_right,
        EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
      simp
    rw [hinner]; rw [mem_l1BallFin_iff, Fin.sum_univ_two] at hω
    have hω0 : |ω 0| ≤ 1 := by dsimp only [R] at hω; linarith [abs_nonneg (ω 1)]
    linarith [(abs_le.mp hω0).1]
  · intro hstat
    have hineq := (isBallStationary_iff.mp hstat).2 0 (zero_mem_l1BallFin zero_le_one)
    have hv : (2 * β) • xStar - A.adjoint (A xStar - yδ) =
        (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
      rw [hAdj]; dsimp only [A, β, xStar, yδ]
      simp only [smul_apply, ContinuousLinearMap.id_apply]; module
    rw [hv, zero_sub, show -xStar = EuclideanSpace.single 0 (1 : ℝ) by
      dsimp only [xStar]; rw [neg_neg],
      real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm_e0] at hineq
    norm_num at hineq

/-- Infinite-dimensional counterexample on $\ell_2(\mathbb{N}, \mathbb{R})$ showing that a
sequence of stationary points on the $\ell_1$-ball may fail to admit any strongly convergent
subsequence and may converge weakly to a nonzero non-stationary point. -/
theorem counterexample_theorem_5_9_infinite_dim :
    ∃ (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (yδ : lp (fun _ : ℕ ↦ ℝ) 2) (xSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2),
      let β : ℝ := 1 / 2
      let R : ℝ := 1
      let xStar : lp (fun _ : ℕ ↦ ℝ) 2 := (3 / 7 : ℝ) • stdBasis 0
      SatisfiesPGAssumption A β 2 ∧
        (∀ n, IsBallStationary A yδ β (l1BallL2 R) (xSeq n)) ∧
        (∀ m n, m ≠ n → ‖xSeq m - xSeq n‖ = (4 / 7 : ℝ) * Real.sqrt 2) ∧
        (¬ ∃ (z : lp (fun _ : ℕ ↦ ℝ) 2) (φ : ℕ → ℕ),
          StrictMono φ ∧ Tendsto (fun i ↦ xSeq (φ i)) atTop (𝓝 z)) ∧
        Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (xSeq n)) atTop
          (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) xStar)) ∧
        xStar ≠ 0 ∧
        ¬ IsBallStationary A yδ β (l1BallL2 R) xStar := by
  classical
  let d : ℕ → ℝ := fun k ↦ if k = 0 then (1 / 2 : ℝ) else 0
  have hd : ∀ k, |d k| ≤ 1 := fun k ↦ by dsimp only [d]; split_ifs <;> norm_num
  let A := diagOp d hd
  have hAdj : A.adjoint = A := diagOp_adjoint d hd
  have hA_eq : ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, A x = ((1 / 2 : ℝ) * x 0) • stdBasis 0 := fun x ↦ by
    ext k; rw [diagOp_apply, lp_smul_apply, stdBasis_apply]; dsimp only [d]
    split_ifs with h
    · subst h; ring
    · ring
  let yδ : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / 2 : ℝ) • stdBasis 0
  let xSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 :=
    fun n ↦ (3 / 7 : ℝ) • stdBasis 0 + (4 / 7 : ℝ) • stdBasis (n + 1)
  let β : ℝ := 1 / 2
  let R : ℝ := 1
  let xStar : lp (fun _ : ℕ ↦ ℝ) 2 := (3 / 7 : ℝ) • stdBasis 0
  have hAA_apply : ∀ x : lp (fun _ : ℕ ↦ ℝ) 2,
      (A.adjoint.comp A) x = ((1 / 4 : ℝ) * x 0) • stdBasis 0 := fun x ↦ by
    rw [ContinuousLinearMap.comp_apply, hAdj, hA_eq, hA_eq, lp_smul_apply, stdBasis_apply]
    simp only [↓reduceIte, mul_one]; congr 1; ring
  have hAA_norm : ‖A.adjoint.comp A‖ = 1 / 4 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      rw [hAA_apply, norm_smul_stdBasis, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [abs_apply_le_norm x 0]
    · have hle := (A.adjoint.comp A).le_opNorm (stdBasis 0)
      rw [norm_stdBasis, mul_one, hAA_apply, stdBasis_apply] at hle
      simp only [↓reduceIte, mul_one, norm_smul_stdBasis] at hle
      norm_num at hle; exact hle
  have hdist : ∀ m n, m ≠ n → ‖xSeq m - xSeq n‖ = (4 / 7 : ℝ) * Real.sqrt 2 := fun m n hmn ↦ by
    have hsub : xSeq m - xSeq n = (4 / 7 : ℝ) • (stdBasis (m + 1) - stdBasis (n + 1)) := by
      dsimp only [xSeq]; rw [smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 7)]
    congr 1
    have hsq : ‖stdBasis (m + 1) - stdBasis (n + 1)‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, norm_stdBasis, norm_stdBasis, inner_stdBasis_left, stdBasis_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Nat.succ.inj h) hmn]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  refine ⟨A, yδ, xSeq, ?_, ?_, hdist, ?_, ?_, smul_ne_zero (by norm_num) (stdBasis_ne_zero 0), ?_⟩
  · rw [satisfiesPGAssumption_iff, hAA_norm]
    refine ⟨by norm_num, fun x ↦ ?_, by norm_num⟩
    rw [hA_eq, norm_smul_stdBasis, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow]
    linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_norm x 0) 2]
  · intro n
    rw [isBallStationary_iff]
    refine ⟨?_, fun ω hω ↦ ?_⟩
    · rw [mem_l1BallL2_iff]
      calc l1Norm (xSeq n)
          ≤ l1Norm ((3 / 7 : ℝ) • stdBasis 0) + l1Norm ((4 / 7 : ℝ) • stdBasis (n + 1)) :=
            l1Norm_add_le _ _
        _ = ENNReal.ofReal (3 / 7 : ℝ) + ENNReal.ofReal (4 / 7 : ℝ) := by
            rw [l1Norm_smul_stdBasis, l1Norm_smul_stdBasis, abs_of_pos (by norm_num),
              abs_of_pos (by norm_num)]
        _ = ENNReal.ofReal R := by
            rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num [R]
    · have hx0 : xSeq n 0 = 3 / 7 := by
        simp [xSeq, lp_add_apply, lp_smul_apply, stdBasis_apply]
      have hx1 : xSeq n (n + 1) = 4 / 7 := by
        simp [xSeq, lp_add_apply, lp_smul_apply, stdBasis_apply]
      have hv : (2 * β) • xSeq n - A.adjoint (A (xSeq n) - yδ) =
          (4 / 7 : ℝ) • stdBasis 0 + (4 / 7 : ℝ) • stdBasis (n + 1) := by
        rw [hAdj, hA_eq, hA_eq, hx0]; dsimp only [β, xSeq, yδ]
        rw [lp_sub_apply, lp_smul_apply, lp_smul_apply, stdBasis_apply]
        simp only [↓reduceIte, mul_one]; module
      rw [hv, inner_sub_right, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        inner_stdBasis_left, inner_stdBasis_left, inner_stdBasis_left, inner_stdBasis_left,
        hx0, hx1]
      rw [mem_l1BallL2_iff] at hω
      have hpair : ‖ω 0‖ₑ + ‖ω (n + 1)‖ₑ ≤ ENNReal.ofReal 1 := by
        have hsum_le : ∑ i ∈ ({0, n + 1} : Finset ℕ), ‖ω i‖ₑ ≤ l1Norm ω := by
          rw [l1Norm_def]; exact sum_le_tsum _
        rw [Finset.sum_pair (Nat.succ_ne_zero n).symm] at hsum_le; exact hsum_le.trans hω
      have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpair
      rw [ENNReal.toReal_add eNorm_ne_top eNorm_ne_top, toReal_eNorm, toReal_eNorm,
        Real.norm_eq_abs, Real.norm_eq_abs, ENNReal.toReal_ofReal zero_le_one] at hreal
      linarith [le_abs_self (ω 0), le_abs_self (ω (n + 1))]
  · rintro ⟨z, φ, hφ, hlim⟩
    have hdiff : Tendsto (fun i ↦ ‖xSeq (φ (i + 1)) - xSeq (φ i)‖) atTop (𝓝 0) := by
      have hsub : Tendsto (fun i ↦ xSeq (φ (i + 1)) - xSeq (φ i)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, sub_self] using
          (hlim.comp (tendsto_add_atTop_nat 1)).sub hlim
      simpa only [Function.comp_def, norm_zero] using
        (continuous_norm.tendsto (0 : lp (fun _ : ℕ ↦ ℝ) 2)).comp hsub
    have hconst : Tendsto (fun i ↦ ‖xSeq (φ (i + 1)) - xSeq (φ i)‖) atTop
        (𝓝 ((4 / 7 : ℝ) * Real.sqrt 2)) := by
      rw [show (fun i ↦ ‖xSeq (φ (i + 1)) - xSeq (φ i)‖) = fun _ ↦ (4 / 7 : ℝ) * Real.sqrt 2 from
        funext fun i ↦ hdist (φ (i + 1)) (φ i) (hφ (Nat.lt_succ_self i)).ne']
      exact tendsto_const_nhds
    have hzero : (4 / 7 : ℝ) * Real.sqrt 2 = 0 := tendsto_nhds_unique hconst hdiff
    linarith [show (0 : ℝ) < (4 / 7 : ℝ) * Real.sqrt 2 by positivity]
  · rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    have hbasis : Tendsto (fun n : ℕ ↦ f (stdBasis (n + 1))) atTop (𝓝 0) := by
      have h := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        tendsto_stdBasis_toWeakSpace_zero) f
      rw [map_zero] at h; exact h.comp (tendsto_add_atTop_nat 1)
    rw [show (fun n : ℕ ↦ f (xSeq n)) = fun n ↦ f xStar + (4 / 7 : ℝ) * f (stdBasis (n + 1)) from
      funext fun n ↦ by dsimp only [xSeq, xStar]; simp [map_add, map_smul]]
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := f xStar)).add (hbasis.const_mul (4 / 7 : ℝ))
  · intro hstat
    have hineq := (isBallStationary_iff.mp hstat).2 (stdBasis 0)
      (by rw [mem_l1BallL2_iff, l1Norm_stdBasis, ENNReal.ofReal_one])
    have hv : (2 * β) • xStar - A.adjoint (A xStar - yδ) = (4 / 7 : ℝ) • stdBasis 0 := by
      rw [hAdj, hA_eq, hA_eq]; dsimp only [β, xStar, yδ]
      rw [lp_sub_apply, lp_smul_apply, lp_smul_apply, lp_smul_apply, stdBasis_apply]
      simp only [↓reduceIte, mul_one]; module
    rw [hv, show stdBasis 0 - xStar = (4 / 7 : ℝ) • stdBasis 0 by dsimp only [xStar]; module,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_stdBasis] at hineq
    norm_num at hineq

/-! ### Part 2: Joint intended-domain non-vacuity witnesses -/

private theorem l1Norm_two_basis (a b : ℝ) :
    l1Norm (a • stdBasis 0 + b • stdBasis 1) = ‖a‖ₑ + ‖b‖ₑ := by
  rw [l1Norm_def, tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [lp_add_apply, lp_smul_apply, lp_smul_apply, stdBasis_apply, stdBasis_apply]
    simp [hi.1, hi.2]]
  rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
  simp only [lp_add_apply, lp_smul_apply, stdBasis_apply]; simp

private theorem norm_sq_two_basis (a b : ℝ) :
    ‖a • stdBasis 0 + b • stdBasis 1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul_stdBasis, norm_smul_stdBasis, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, inner_stdBasis_left, stdBasis_apply]; simp

private theorem norm_sq_two_split (u : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + ‖u - u 0 • stdBasis 0 - u 1 • stdBasis 1‖ ^ 2 := by
  have h0 := norm_sq_eq_sq_add_sub_single u 0
  have hu1 : (u - u 0 • stdBasis 0) 1 = u 1 := by
    rw [lp_sub_apply, lp_smul_apply, stdBasis_apply]; simp
  have h1 := norm_sq_eq_sq_add_sub_single (u - u 0 • stdBasis 0) 1
  rw [hu1] at h1; linarith

private theorem isTikhonovMinimizer_id_two_basis {α β c : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hβα : β ≤ α) (hβ_half : β ≤ 1 / 2) (hc : 0 ≤ c) :
    let t : ℝ := c / (1 + 4 * α - 2 * β)
    IsTikhonovMinimizer (ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (c • stdBasis 0 + c • stdBasis 1) 2 α β (t • stdBasis 0 + t • stdBasis 1) := by
  intro t
  have hden : 0 < 1 + 4 * α - 2 * β := by linarith
  have ht0 : 0 ≤ t := div_nonneg hc hden.le
  set yδ : lp (fun _ : ℕ ↦ ℝ) 2 := c • stdBasis 0 + c • stdBasis 1
  set xMin : lp (fun _ : ℕ ↦ ℝ) 2 := t • stdBasis 0 + t • stdBasis 1
  rw [isTikhonovMinimizer_iff]
  intro z
  by_cases hz : l1Norm z = ⊤
  · rw [not_ne_iff.mp (mt (tikhonovObj_ne_top_iff _ _ 2 hα β z).mp (not_not.mpr hz))]
    exact le_top
  · have hxMin_l1 : l1Norm xMin = ENNReal.ofReal (2 * t) := by
      dsimp only [xMin]
      rw [l1Norm_two_basis, ← ofReal_norm, Real.norm_of_nonneg ht0, ← ENNReal.ofReal_add ht0 ht0,
        two_mul]
    refine tikhonovObj_id_le_of_toReal hβ hβα (by rw [hxMin_l1]; exact ENNReal.ofReal_ne_top) hz ?_
    have hdiff_xMin : xMin - yδ = (t - c) • stdBasis 0 + (t - c) • stdBasis 1 := by
      dsimp only [xMin, yδ]; module
    rw [hdiff_xMin, norm_sq_two_basis, hxMin_l1, ENNReal.toReal_ofReal (by linarith),
      show ‖xMin‖ ^ 2 = 2 * t ^ 2 by dsimp only [xMin]; rw [norm_sq_two_basis]; ring]
    set z₁ : lp (fun _ : ℕ ↦ ℝ) 2 := z - z 0 • stdBasis 0
    set w : lp (fun _ : ℕ ↦ ℝ) 2 := z₁ - z 1 • stdBasis 1
    have hz₁_1 : z₁ 1 = z 1 := by
      dsimp only [z₁]; rw [lp_sub_apply, lp_smul_apply, stdBasis_apply]; simp
    have hl1_0 := l1Norm_eq_add_sub_single z 0
    have hz₁_ne : l1Norm z₁ ≠ ⊤ := ne_top_of_le_ne_top hz (hl1_0 ▸ le_add_self)
    have hl1_1 : l1Norm z₁ = ‖z 1‖ₑ + l1Norm w := by
      simpa only [hz₁_1] using l1Norm_eq_add_sub_single z₁ 1
    have hw_ne : l1Norm w ≠ ⊤ := ne_top_of_le_ne_top hz₁_ne (hl1_1 ▸ le_add_self)
    have hl1_z : (l1Norm z).toReal = |z 0| + |z 1| + (l1Norm w).toReal := by
      rw [hl1_0, hl1_1, ENNReal.toReal_add eNorm_ne_top
          (ENNReal.add_ne_top.mpr ⟨eNorm_ne_top, hw_ne⟩),
        ENNReal.toReal_add eNorm_ne_top hw_ne, toReal_eNorm, toReal_eNorm,
        Real.norm_eq_abs, Real.norm_eq_abs, add_assoc]
    have hnorm_z : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + ‖w‖ ^ 2 := norm_sq_two_split z
    have hres_z : ‖z - yδ‖ ^ 2 = (z 0 - c) ^ 2 + (z 1 - c) ^ 2 + ‖w‖ ^ 2 := by
      have h0 : (z - yδ) 0 = z 0 - c := by
        simp [yδ, lp_sub_apply, lp_add_apply, lp_smul_apply, stdBasis_apply]
      have h1 : (z - yδ) 1 = z 1 - c := by
        simp [yδ, lp_sub_apply, lp_add_apply, lp_smul_apply, stdBasis_apply]
      have htail : (z - yδ) - (z - yδ) 0 • stdBasis 0 - (z - yδ) 1 • stdBasis 1 = w := by
        ext i; dsimp only [w, z₁, yδ]
        simp only [lp_sub_apply, lp_add_apply, lp_smul_apply, stdBasis_apply]
        by_cases hi0 : i = 0
        · subst hi0; simp
        · by_cases hi1 : i = 1
          · subst hi1; simp
          · simp [hi0, hi1]
      have hsp := norm_sq_two_split (z - yδ); rwa [htail, h0, h1] at hsp
    set a : ℝ := |z 0|
    set b : ℝ := |z 1|
    set R : ℝ := (l1Norm w).toReal
    have hw_le : ‖w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg w) (norm_le_toReal_l1Norm hw_ne) 2
    have ha_sq : (a - c) ^ 2 ≤ (z 0 - c) ^ 2 := by nlinarith [le_abs_self (z 0), sq_abs (z 0)]
    have hb_sq : (b - c) ^ 2 ≤ (z 1 - c) ^ 2 := by nlinarith [le_abs_self (z 1), sq_abs (z 1)]
    have htail_ge : 0 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 + α * (2 * (a + b) * R + R ^ 2) - β * ‖w‖ ^ 2 := by
      have hab : 0 ≤ 2 * (a + b) := by dsimp only [a, b]; positivity
      have h1 := mul_nonneg hab (ENNReal.toReal_nonneg (a := l1Norm w))
      have h2 := mul_le_mul hβα hw_le (sq_nonneg _) hα.le
      linarith [mul_nonneg hα.le h1, show 0 ≤ (1 / 2 : ℝ) * ‖w‖ ^ 2 by positivity]
    have hquad : (t - c) ^ 2 + (4 * α - 2 * β) * t ^ 2 ≤
        (1 / 2 : ℝ) * ((a - c) ^ 2 + (b - c) ^ 2) + α * (a + b) ^ 2 - β * (a ^ 2 + b ^ 2) := by
      have hc_eq : c = (1 + 4 * α - 2 * β) * t := by dsimp only [t]; field_simp [hden.ne']
      rw [hc_eq]
      have hident :
          ((1 / 2 : ℝ) * ((a - (1 + 4 * α - 2 * β) * t) ^ 2 +
              (b - (1 + 4 * α - 2 * β) * t) ^ 2) + α * (a + b) ^ 2 - β * (a ^ 2 + b ^ 2)) -
            ((t - (1 + 4 * α - 2 * β) * t) ^ 2 + (4 * α - 2 * β) * t ^ 2) =
          (1 / 4 + α - β / 2) * (a + b - 2 * t) ^ 2 + (1 / 4 - β / 2) * (a - b) ^ 2 := by ring
      linarith [mul_nonneg (by linarith : 0 ≤ 1 / 4 + α - β / 2) (sq_nonneg (a + b - 2 * t)),
        mul_nonneg (by linarith : 0 ≤ 1 / 4 - β / 2) (sq_nonneg (a - b))]
    rw [hres_z, hl1_z, hnorm_z, (sq_abs (z 0)).symm, (sq_abs (z 1)).symm]
    have hexp : α * (a + b + R) ^ 2 = α * (a + b) ^ 2 + α * (2 * (a + b) * R + R ^ 2) := by ring
    have hlhs_eq : (1 / 2 : ℝ) * ((t - c) ^ 2 + (t - c) ^ 2) +
        (α * (2 * t) ^ 2 - β * (2 * t ^ 2)) = (t - c) ^ 2 + (4 * α - 2 * β) * t ^ 2 := by ring
    change _ ≤ (1 / 2 : ℝ) * ((z 0 - c) ^ 2 + (z 1 - c) ^ 2 + ‖w‖ ^ 2) +
      (α * (a + b + R) ^ 2 - β * (a ^ 2 + b ^ 2 + ‖w‖ ^ 2))
    rw [hlhs_eq, hexp]; linarith

/-- Joint intended-domain non-vacuity witness showing that the source condition, $2$-sparsity,
existence and sparsity of Tikhonov minimizers, and Morozov's discrepancy principle are
simultaneously satisfied on a non-degenerate $2$-sparse vector in $\ell_2(\mathbb{N}, \mathbb{R})$
with $\alpha > \beta > 0$. -/
theorem exists_joint_sourceCondition_and_discrepancy_witness :
    ∃ (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (xDag y yδ xMin : lp (fun _ : ℕ ↦ ℝ) 2) (α β η δ τ : ℝ),
      A ≠ 0 ∧ 0 < β ∧ β < α ∧ β = η * α ∧ 0 < δ ∧ 1 ≤ τ ∧
      y = A xDag ∧ ‖y - yδ‖ ≤ δ ∧
      IsSSparse 2 xDag ∧
      SatisfiesSourceCondition A y η xDag ∧
      IsTikhonovMinimizer A yδ 2 α β xMin ∧
      IsSparse xMin ∧ xMin ≠ 0 ∧
      (δ ≤ ‖A xMin - yδ‖ ∧ ‖A xMin - yδ‖ ≤ τ * δ) ∧
      ∃ c₁ c₂ c₃ : ℝ, c₂ < c₁ ∧ 0 < c₁ ∧ 0 < c₃ ∧
        ‖xMin - xDag‖ ≤ ((c₁ - c₂ * η) * (τ + 1) * δ) / (c₃ * (1 - η)) := by
  let A := ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  let xDag : lp (fun _ : ℕ ↦ ℝ) 2 := (1 / 10 : ℝ) • stdBasis 0 + (1 / 10 : ℝ) • stdBasis 1
  let yδ : lp (fun _ : ℕ ↦ ℝ) 2 := (9 / 100 : ℝ) • stdBasis 0 + (9 / 100 : ℝ) • stdBasis 1
  let xMin : lp (fun _ : ℕ ↦ ℝ) 2 := (9 / 125 : ℝ) • stdBasis 0 + (9 / 125 : ℝ) • stdBasis 1
  have hA_ne : A ≠ 0 := fun h0 ↦ stdBasis_ne_zero 0 <| by
    simpa [A] using congr_arg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] _ ↦ f (stdBasis 0)) h0
  have hsupp : supportSet xDag = {0, 1} := by
    ext i; rw [mem_supportSet_iff]
    simp only [xDag, Set.mem_insert_iff, Set.mem_singleton_iff, lp_add_apply, lp_smul_apply,
      stdBasis_apply]
    by_cases h0 : i = 0
    · subst h0; norm_num
    · by_cases h1 : i = 1
      · subst h1; norm_num
      · simp [h0, h1]
  have hsparse_dag : IsSparse xDag := by
    rw [isSparse_iff, hsupp]; exact (Set.finite_singleton 1).insert 0
  have hssparse : IsSSparse 2 xDag := by
    rw [isSSparse_iff, l0Norm_def, hsupp]; exact ⟨hsparse_dag, Set.ncard_pair (by norm_num)⟩
  have hsrc : SatisfiesSourceCondition A xDag (1 / 2) xDag := by
    rw [satisfiesSourceCondition_iff]
    refine ⟨fun h0 ↦ ?_, hsparse_dag, ?_, fun i _ ↦
      ⟨stdBasis i, by rw [ContinuousLinearMap.adjoint_id]; rfl⟩⟩
    · have hcoord := congr_arg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h0
      simp only [xDag, lp_add_apply, lp_smul_apply, stdBasis_apply] at hcoord; norm_num at hcoord
    · rw [isRegMinimumSolution_iff]; exact ⟨rfl, fun x hx ↦ by rw [show x = xDag from hx]⟩
  have hmin : IsTikhonovMinimizer A yδ 2 (1 / 12) (1 / 24) xMin := by
    have ht : (9 / 100 : ℝ) / (1 + 4 * (1 / 12 : ℝ) - 2 * (1 / 24 : ℝ)) = 9 / 125 := by norm_num
    simpa only [ht] using isTikhonovMinimizer_id_two_basis (α := 1 / 12) (β := 1 / 24)
      (c := 9 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hnoise : ‖xDag - yδ‖ ≤ (3 / 200 : ℝ) := by
    have hsq : ‖xDag - yδ‖ ^ 2 ≤ (3 / 200 : ℝ) ^ 2 := by
      rw [show xDag - yδ = (1 / 100 : ℝ) • stdBasis 0 + (1 / 100 : ℝ) • stdBasis 1 by
        dsimp only [xDag, yδ]; module, norm_sq_two_basis]; norm_num
    nlinarith [norm_nonneg (xDag - yδ)]
  have hdisc : (3 / 200 : ℝ) ≤ ‖A xMin - yδ‖ ∧ ‖A xMin - yδ‖ ≤ 2 * (3 / 200 : ℝ) := by
    have hsq : ‖A xMin - yδ‖ ^ 2 = 81 / 125000 := by
      rw [show A xMin - yδ = (-(9 / 500 : ℝ)) • stdBasis 0 + (-(9 / 500 : ℝ)) • stdBasis 1 by
        dsimp only [A, xMin, yδ]; rw [ContinuousLinearMap.id_apply]; module, norm_sq_two_basis]
      norm_num
    exact ⟨by nlinarith [norm_nonneg (A xMin - yδ)], by nlinarith [norm_nonneg (A xMin - yδ)]⟩
  obtain ⟨c₁, c₂, c₃, hc₂₁, hc₁, hc₃, hrate⟩ :=
    discrepancy_principle_rate (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (by norm_num : (0 : ℝ) < 2) (τ := 2) hsrc
  have hrate_x := hrate (1 / 12) (by norm_num) (3 / 200) (by norm_num) yδ hnoise xMin
    (by simpa only [show (1 / 2 : ℝ) * (1 / 12) = 1 / 24 by norm_num] using hmin) hdisc
  refine ⟨A, xDag, xDag, yδ, xMin, 1 / 12, 1 / 24, 1 / 2, 3 / 200, 2, hA_ne, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, rfl, hnoise, hssparse, hsrc, hmin,
    isSparse_of_isTikhonovMinimizer A (by norm_num) (by norm_num) (by norm_num) yδ hmin,
    fun h0 ↦ ?_, hdisc, ⟨c₁, c₂, c₃, hc₂₁, hc₁, hc₃, hrate_x⟩⟩
  have hcoord := congr_arg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ v 0) h0
  simp only [xMin, lp_add_apply, lp_smul_apply, stdBasis_apply] at hcoord; norm_num at hcoord

/-- Joint intended-domain non-vacuity witness showing that the projected gradient standing
assumptions, subsequence convergence on the finite-dimensional $\ell_1$-ball, and the
$\ell_2$-space radius-determination equivalence are jointly inhabited on non-degenerate
objects. -/
theorem exists_joint_pg_and_radius_witness :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (yδ x₀ : EuclideanSpace ℝ (Fin 2)) (β γ R : ℝ) (hR : 0 < R)
      (a : lp (fun _ : ℕ ↦ ℝ) 2),
      A ≠ 0 ∧ 0 < β ∧
      SatisfiesPGAssumption A β γ ∧
      x₀ ∈ l1BallFin 2 R ∧ x₀ ≠ 0 ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xStar ∈ l1BallFin 2 R,
        Tendsto (fun i ↦ pgIter A yδ β γ (isChebyshev_l1BallFin hR.le) x₀ (φ i))
          atTop (𝓝 xStar) ∧
        IsBallStationary A yδ β (l1BallFin 2 R) xStar) ∧
      ENNReal.ofReal R < l1Norm a ∧
      (∃! α : ℝ, 0 < α ∧ l1Norm (halfVariation α a) = ENNReal.ofReal R) ∧
      ∀ α : ℝ, 0 < α → l1Norm (halfVariation α a) = ENNReal.ofReal R →
        projL1BallL2 hR.le a = halfVariation α a := by
  let E := EuclideanSpace ℝ (Fin 2)
  let A : E →L[ℝ] E := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E
  let yδ : E := EuclideanSpace.single 0 (1 : ℝ)
  let x₀ : E := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
    (1 / 2 : ℝ) • EuclideanSpace.single 1 (1 : ℝ)
  let a : lp (fun _ : ℕ ↦ ℝ) 2 := stdBasis 0 + stdBasis 1
  have he0_ne : (EuclideanSpace.single 0 (1 : ℝ) : E) ≠ 0 := fun h0 ↦ by
    have := congr_arg (fun v : E ↦ v 0) h0; simp at this
  have hA_ne : A ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg (fun f : E →L[ℝ] E ↦ f (EuclideanSpace.single 0 (1 : ℝ))) h0
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, zero_apply] at h1
    exact he0_ne ((smul_eq_zero.mp h1).resolve_left (by norm_num))
  have hAA_norm : ‖A.adjoint.comp A‖ = 1 / 4 := by
    have hAA : A.adjoint.comp A = (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ E :=
      ContinuousLinearMap.ext fun x ↦ by
        rw [ContinuousLinearMap.comp_apply, adjoint_smul_id]
        simp only [A, smul_apply, ContinuousLinearMap.id_apply]; module
    have : Nontrivial E := ⟨⟨EuclideanSpace.single 0 (1 : ℝ), 0, he0_ne⟩⟩
    rw [hAA, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
      ContinuousLinearMap.norm_id, mul_one]
  have hass : SatisfiesPGAssumption A (1 / 4) 2 := by
    rw [satisfiesPGAssumption_iff, hAA_norm]
    refine ⟨by norm_num, fun x ↦ ?_, by norm_num⟩
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]; linarith
  have hx₀_coord : ∀ i : Fin 2, x₀ i = 1 / 2 := fun i ↦ by
    have h := EuclideanSpace.inner_single_left i (1 : ℝ) x₀
    simp only [map_one, one_mul] at h; rw [← h]
    rw [show x₀ = _ from rfl, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    fin_cases i <;> simp
  have hx₀_mem : x₀ ∈ l1BallFin 2 1 := by
    rw [mem_l1BallFin_iff, Fin.sum_univ_two, hx₀_coord 0, hx₀_coord 1]; norm_num
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have hcoord := congr_arg (fun v : E ↦ v 0) h0; rw [hx₀_coord 0] at hcoord; simp at hcoord
  have ha_l1 : ENNReal.ofReal 1 < l1Norm a := by
    have h2 : l1Norm a = 2 := by
      rw [show a = (1 : ℝ) • stdBasis 0 + (1 : ℝ) • stdBasis 1 by dsimp only [a]; simp,
        l1Norm_two_basis, eNorm_one, one_add_one_eq_two]
    rw [h2, ENNReal.ofReal_one]; exact ENNReal.one_lt_two
  obtain ⟨huniq_rad, hproj_rad⟩ := projL1BallL2_eq_halfVariation_of_lt_l1Norm one_pos ha_l1
  exact ⟨A, yδ, x₀, 1 / 4, 2, 1, one_pos, a, hA_ne, by norm_num, hass, hx₀_mem, hx₀_ne,
    pgIter_exists_subseq_tendsto_stationary A yδ (by norm_num) zero_le_one hass hx₀_mem,
    ha_l1, huniq_rad, hproj_rad⟩

end Papers.arxiv_2506_11372
