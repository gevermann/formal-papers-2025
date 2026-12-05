module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyi Li, Zichen Wang, Yifan Bai, Yunxi
   Duan, Yuqing Gao, Pengfei Hao, Zaiwen Wen, "Formalization of Algorithms for Optimization with
   Block Structures", arXiv:2503.18806, https://arxiv.org/abs/2503.18806. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_18806.KurdykaLojasiewicz
public import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.ProdLp

import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Block Coordinate Descent Algorithm (PALM)

This module formalizes Section 4 of *Formalization of Algorithms for Optimization with Block
Structures* (`arXiv:2503.18806`), studying the proximal alternating linearized minimization (PALM)
block coordinate descent scheme for minimizing `Ψ(x, y) = f x + g y + H (x, y)` on real Hilbert
spaces under standard Lean axioms.

## Main Definitions

- `Papers.arxiv_2503_18806.gradFst`, `Papers.arxiv_2503_18806.gradSnd`: partial gradients of
  `H : WithLp 2 (E × F) → ℝ` with respect to each coordinate block.
- `Papers.arxiv_2503_18806.ProblemData`, `Papers.arxiv_2503_18806.BCD`: problem assumptions
  and proximal alternating linearized update scheme.
- `Papers.arxiv_2503_18806.BCD.z`, `Papers.arxiv_2503_18806.BCD.psi`,
  `Papers.arxiv_2503_18806.limitSet`: combined iterates, objective function, and ω-limit set.
- `Papers.arxiv_2503_18806.axStep`, `Papers.arxiv_2503_18806.ayStep`: explicit block
  subgradient components at step `k + 1`.

## Main Results

- `sufficient_descent1`, `sufficient_descent2`: sufficient objective decrease and square-summable
  consecutive iterate differences.
- `bcd_subdiff_formula_and_bound`, `psi_subdiff_bound`: Fréchet subgradient inclusion and linear
  relative-error norm bound `((2 * γ + 2) * l) * ‖z (k + 1) - z k‖`.
- `limitset_property`: nonemptiness, criticality, and constancy of `alg.psi` on `limitSet alg.z`.
- `limited_length`, `convergence_to_critpt`: finite-length summability and global convergence to a
  critical point when `alg.psi` satisfies `KLFunction`.
- `exists_nontrivial_bcd_example`: joint non-vacuity witness on a coupled quadratic objective.
-/

public section

namespace Papers.arxiv_2503_18806

open Filter Set
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### Partial Gradients, Problem Data, and Update Scheme -/

section ProblemAndScheme

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Partial gradient of `H : WithLp 2 (E × F) → ℝ` with respect to the first block `x : E`
at `(x, y)`. -/
noncomputable def gradFst (H : WithLp 2 (E × F) → ℝ) (y : F) (x : E) : E :=
  (gradient H (WithLp.toLp 2 (x, y))).fst

/-- Definitional unfolding of `gradFst`. -/
theorem gradFst_def (H : WithLp 2 (E × F) → ℝ) :
    gradFst H = fun y x ↦ (gradient H (WithLp.toLp 2 (x, y))).fst := by
  rfl

/-- Evaluation formula for `gradFst`. -/
@[simp]
theorem gradFst_apply (H : WithLp 2 (E × F) → ℝ) (y : F) (x : E) :
    gradFst H y x = (gradient H (WithLp.toLp 2 (x, y))).fst := by
  rfl

/-- Partial gradient of `H : WithLp 2 (E × F) → ℝ` with respect to the second block `y : F`
at `(x, y)`. -/
noncomputable def gradSnd (H : WithLp 2 (E × F) → ℝ) (x : E) (y : F) : F :=
  (gradient H (WithLp.toLp 2 (x, y))).snd

/-- Definitional unfolding of `gradSnd`. -/
theorem gradSnd_def (H : WithLp 2 (E × F) → ℝ) :
    gradSnd H = fun x y ↦ (gradient H (WithLp.toLp 2 (x, y))).snd := by
  rfl

/-- Evaluation formula for `gradSnd`. -/
@[simp]
theorem gradSnd_apply (H : WithLp 2 (E × F) → ℝ) (x : E) (y : F) :
    gradSnd H x y = (gradient H (WithLp.toLp 2 (x, y))).snd := by
  rfl

/-- Standing problem assumptions for the composite block objective
`Ψ(x, y) = f x + g y + H (x, y)`. -/
structure ProblemData (f : E → ℝ) (g : F → ℝ) (H : WithLp 2 (E × F) → ℝ)
    (l : NNReal) : Prop where
  /-- Lower boundedness of `f`. -/
  lbdf : BddBelow (f '' Set.univ)
  /-- Lower boundedness of `g`. -/
  lbdg : BddBelow (g '' Set.univ)
  /-- Lower semicontinuity of `f`. -/
  hf : LowerSemicontinuous f
  /-- Lower semicontinuity of `g`. -/
  hg : LowerSemicontinuous g
  /-- Continuous differentiability of the coupling term `H`. -/
  conf : ContDiff ℝ 1 H
  /-- Strict positivity of the gradient Lipschitz constant `l`. -/
  lpos : (0 : ℝ) < l
  /-- Global `l`-Lipschitz continuity of `gradient H`. -/
  lip : LipschitzWith l (gradient H)

private lemma toDual_eq_innerSL_prod {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] (u : W) :
    (InnerProductSpace.toDual ℝ W u : W →L[ℝ] ℝ) = innerSL ℝ u := by
  ext w
  simp [InnerProductSpace.toDual_apply_apply]

/-- Bridge from `ProblemData` (`ContDiff ℝ 1 H` and `LipschitzWith l (gradient H)`) to
`TauCeti.HasLipschitzGrad (l : ℝ) H (gradient H)`. -/
theorem hasLipschitzGrad_of_problemData {f : E → ℝ} {g : F → ℝ}
    {H : WithLp 2 (E × F) → ℝ} {l : NNReal} (hd : ProblemData f g H l) :
    TauCeti.HasLipschitzGrad (l : ℝ) H (gradient H) := by
  refine ⟨l.coe_nonneg, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · have hg := (hd.conf.differentiable one_ne_zero z).hasGradientAt
    have hfd := (hasGradientAt_iff_hasFDerivAt.1 hg)
    rwa [toDual_eq_innerSL_prod] at hfd
  · simpa only [dist_eq_norm] using hd.lip.dist_le_mul z₁ z₂

/-- Proximal alternating linearized minimization (PALM) block coordinate descent scheme starting
at `(x0, y0)`. -/
structure BCD (f : E → ℝ) (g : F → ℝ) (H : WithLp 2 (E × F) → ℝ) (l : NNReal)
    (x0 : E) (y0 : F) extends ProblemData f g H l where
  /-- First-block iterate sequence. -/
  x : ℕ → E
  /-- Second-block iterate sequence. -/
  y : ℕ → F
  /-- Initial condition for the first block. -/
  hx0 : x 0 = x0
  /-- Initial condition for the second block. -/
  hy0 : y 0 = y0
  /-- Step sizes for the first-block proximal updates. -/
  c : ℕ → ℝ
  /-- Step sizes for the second-block proximal updates. -/
  d : ℕ → ℝ
  /-- First-block proximal gradient step `x (k + 1) ∈ prox_{c_k f}(x_k - c_k ∇_x H(x_k, y_k))`. -/
  s₁ : ∀ k, x (k + 1) ∈ proxSet (c k • f) (x k - c k • gradFst H (y k) (x k))
  /-- Second-block proximal gradient step
  `y (k + 1) ∈ prox_{d_k g}(y_k - d_k ∇_y H(x_{k+1}, y_k))`. -/
  s₂ : ∀ k, y (k + 1) ∈ proxSet (d k • g) (y k - d k • gradSnd H (x (k + 1)) (y k))

variable {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ} {l : NNReal} {x0 : E} {y0 : F}

/-- Combined iterate `z^n = (x^n, y^n)` in `WithLp 2 (E × F)`. -/
def BCD.z (self : BCD f g H l x0 y0) (n : ℕ) : WithLp 2 (E × F) :=
  WithLp.toLp 2 (self.x n, self.y n)

/-- Definitional unfolding of `BCD.z`. -/
theorem BCD.z_def (self : BCD f g H l x0 y0) :
    self.z = fun n ↦ WithLp.toLp 2 (self.x n, self.y n) := by
  rfl

/-- First coordinate projection of `BCD.z`. -/
@[simp]
theorem BCD.z_fst (self : BCD f g H l x0 y0) (n : ℕ) :
    (self.z n).fst = self.x n := by
  rfl

/-- Second coordinate projection of `BCD.z`. -/
@[simp]
theorem BCD.z_snd (self : BCD f g H l x0 y0) (n : ℕ) :
    (self.z n).snd = self.y n := by
  rfl

/-- Composite objective function `Ψ(x, y) = f x + g y + H (x, y)` on `WithLp 2 (E × F)`. -/
def BCD.psi (_ : BCD f g H l x0 y0) (z : WithLp 2 (E × F)) : ℝ :=
  f z.fst + g z.snd + H z

/-- Definitional unfolding of `BCD.psi`. -/
theorem BCD.psi_def (self : BCD f g H l x0 y0) :
    self.psi = fun z ↦ f z.fst + g z.snd + H z := by
  rfl

/-- Evaluation formula for `BCD.psi`. -/
@[simp]
theorem BCD.psi_apply (self : BCD f g H l x0 y0) (z : WithLp 2 (E × F)) :
    self.psi z = f z.fst + g z.snd + H z := by
  rfl

end ProblemAndScheme

/-- The ω-limit set (cluster points) of a sequence `z : ℕ → X`, realized on
`TauCeti.omegaLimitSet`. -/
def limitSet {X : Type*} [TopologicalSpace X] (z : ℕ → X) : Set X :=
  PaperLib.Optimization.omegaLimitSet z

/-- Definitional unfolding of `limitSet`. -/
theorem limitSet_def {X : Type*} [TopologicalSpace X] (z : ℕ → X) :
    limitSet z = PaperLib.Optimization.omegaLimitSet z := by
  rfl

/-- Membership characterization of `limitSet`. -/
@[simp]
theorem mem_limitSet_iff {X : Type*} [TopologicalSpace X] {z : ℕ → X} {x : X} :
    x ∈ limitSet z ↔ MapClusterPt x atTop z := by
  rfl

/-! ### Sufficient Descent, Subdifferential Bound, and Global Convergence -/

section NormHelpers

private lemma norm_fst_le_prod {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {u : WithLp 2 (E × F)} : ‖u.fst‖ ≤ ‖u‖ := by
  have hsq : ‖u.fst‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖u.snd‖]
  nlinarith [norm_nonneg u.fst, norm_nonneg u]

private lemma norm_snd_le_prod {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {u : WithLp 2 (E × F)} : ‖u.snd‖ ≤ ‖u‖ := by
  have hsq : ‖u.snd‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    linarith [sq_nonneg ‖u.fst‖]
  nlinarith [norm_nonneg u.snd, norm_nonneg u]

end NormHelpers

section Convergence

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
variable {f : E → ℝ} {g : F → ℝ} {H : WithLp 2 (E × F) → ℝ} {l : NNReal} {x0 : E} {y0 : F}

/-- **Sufficient descent (part 1)**: with constant stepsizes `c_k = d_k = 1 / (γ * l)` (`γ > 1`),
each PALM step decreases `alg.psi` by at least `((γ - 1) * l) / 2 * ‖z (k + 1) - z k‖^2`. -/
theorem sufficient_descent1 {alg : BCD f g H l x0 y0} {γ : ℝ} (hγ : 1 < γ)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l)) :
    ∃ ρ₁ > (0 : ℝ), ρ₁ = (γ - 1) * l ∧
      ∀ k, ρ₁ / 2 * ‖alg.z (k + 1) - alg.z k‖ ^ 2 ≤
        alg.psi (alg.z k) - alg.psi (alg.z (k + 1)) := by
  have hl : (0 : ℝ) < l := alg.lpos
  have hρ₁ : 0 < (γ - 1) * (l : ℝ) := mul_pos (sub_pos.2 hγ) hl
  refine ⟨(γ - 1) * l, hρ₁, rfl, fun k ↦ ?_⟩
  have hc_pos : 0 < alg.c k := by rw [ck k]; positivity
  have hd_pos : 0 < alg.d k := by rw [dk k]; positivity
  have hgrad := hasLipschitzGrad_of_problemData alg.toProblemData
  let zk := alg.z k
  let zmid : WithLp 2 (E × F) := WithLp.toLp 2 (alg.x (k + 1), alg.y k)
  let zk1 := alg.z (k + 1)
  have hs₁_res : alg.x (k + 1) ∈
      TauCeti.moreauYosidaResolvent (fun u ↦ (f u : EReal)) (Real.toNNReal (alg.c k))
        (alg.x k - alg.c k • gradFst H (alg.y k) (alg.x k)) :=
    (mem_proxSet_smul_iff hc_pos).1 (alg.s₁ k)
  have hsmooth₁ :
      H zmid ≤ H zk + ⟪gradFst H (alg.y k) (alg.x k), alg.x (k + 1) - alg.x k⟫_ℝ +
        (l : ℝ) / 2 * ‖alg.x (k + 1) - alg.x k‖ ^ 2 := by
    have hq := hgrad.apply_le_add_inner_add_div_norm_sq zk zmid
    have hdiff : zmid - zk = WithLp.toLp 2 (alg.x (k + 1) - alg.x k, (0 : F)) := by
      dsimp only [zmid, zk]
      rw [BCD.z_def, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]
    have hinn : ⟪gradient H zk, zmid - zk⟫_ℝ =
        ⟪gradFst H (alg.y k) (alg.x k), alg.x (k + 1) - alg.x k⟫_ℝ := by
      rw [hdiff, WithLp.prod_inner_apply]
      dsimp only [zk]
      rw [BCD.z_def]
      simp [gradFst_apply]
    have hnsq : ‖zmid - zk‖ ^ 2 = ‖alg.x (k + 1) - alg.x k‖ ^ 2 := by
      rw [hdiff, WithLp.prod_norm_sq_eq_of_L2]
      simp
    rwa [hinn, hnsq] at hq
  have hdec₁ := PaperLib.Optimization.apply_add_le_sub_of_mem_moreauYosidaResolvent
    (h := fun x ↦ H (WithLp.toLp 2 (x, alg.y k)))
    (gh := gradFst H (alg.y k)) (g := fun u ↦ (f u : EReal))
    hc_pos (fun _ ↦ EReal.coe_ne_bot _) hsmooth₁ hs₁_res
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hdec₁
  have hs₂_res : alg.y (k + 1) ∈
      TauCeti.moreauYosidaResolvent (fun v ↦ (g v : EReal)) (Real.toNNReal (alg.d k))
        (alg.y k - alg.d k • gradSnd H (alg.x (k + 1)) (alg.y k)) :=
    (mem_proxSet_smul_iff hd_pos).1 (alg.s₂ k)
  have hsmooth₂ :
      H zk1 ≤ H zmid + ⟪gradSnd H (alg.x (k + 1)) (alg.y k), alg.y (k + 1) - alg.y k⟫_ℝ +
        (l : ℝ) / 2 * ‖alg.y (k + 1) - alg.y k‖ ^ 2 := by
    have hq := hgrad.apply_le_add_inner_add_div_norm_sq zmid zk1
    have hdiff : zk1 - zmid = WithLp.toLp 2 ((0 : E), alg.y (k + 1) - alg.y k) := by
      dsimp only [zk1, zmid]
      rw [BCD.z_def, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]
    have hinn : ⟪gradient H zmid, zk1 - zmid⟫_ℝ =
        ⟪gradSnd H (alg.x (k + 1)) (alg.y k), alg.y (k + 1) - alg.y k⟫_ℝ := by
      rw [hdiff, WithLp.prod_inner_apply]
      simp [zmid, gradSnd_apply]
    have hnsq : ‖zk1 - zmid‖ ^ 2 = ‖alg.y (k + 1) - alg.y k‖ ^ 2 := by
      rw [hdiff, WithLp.prod_norm_sq_eq_of_L2]
      simp
    rwa [hinn, hnsq] at hq
  have hdec₂ := PaperLib.Optimization.apply_add_le_sub_of_mem_moreauYosidaResolvent
    (h := fun y ↦ H (WithLp.toLp 2 (alg.x (k + 1), y)))
    (gh := gradSnd H (alg.x (k + 1))) (g := fun v ↦ (g v : EReal))
    hd_pos (fun _ ↦ EReal.coe_ne_bot _) hsmooth₂ hs₂_res
  rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hdec₂
  have hc_val : 1 / alg.c k - l = (γ - 1) * l := by rw [ck k]; field_simp [hl.ne']
  have hd_val : 1 / alg.d k - l = (γ - 1) * l := by rw [dk k]; field_simp [hl.ne']
  rw [hc_val] at hdec₁
  rw [hd_val] at hdec₂
  have hz_sq : ‖alg.z (k + 1) - alg.z k‖ ^ 2 =
      ‖alg.x (k + 1) - alg.x k‖ ^ 2 + ‖alg.y (k + 1) - alg.y k‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp
  rw [hz_sq]
  simp only [BCD.psi_apply, BCD.z_fst, BCD.z_snd]
  simp only [BCD.z_def]
  linarith

/-- **Sufficient descent (part 2)**: if `alg.psi` is bounded below, then the squared iterate steps
`‖z (k + 1) - z k‖^2` are summable and `‖z (k + 1) - z k‖ → 0`. -/
theorem sufficient_descent2 {alg : BCD f g H l x0 y0} {γ : ℝ} (hγ : 1 < γ)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l))
    (lbdψ : BddBelow (alg.psi '' Set.univ)) :
    Summable (fun k ↦ ‖alg.z (k + 1) - alg.z k‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖alg.z (k + 1) - alg.z k‖) atTop (𝓝 0) := by
  obtain ⟨ρ₁, hρ₁, _, hdesc⟩ := sufficient_descent1 hγ ck dk
  obtain ⟨m, hm⟩ := lbdψ
  have ha : 0 < ρ₁ / 2 := half_pos hρ₁
  have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, (alg.psi (alg.z k) - alg.psi (alg.z (k + 1))) =
      alg.psi (alg.z 0) - alg.psi (alg.z N) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_bd : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (ρ₁ / 2) * ‖alg.z (k + 1) - alg.z k‖ ^ 2 ≤
        alg.psi (alg.z 0) - m := fun N ↦ by
    have hmN : m ≤ alg.psi (alg.z N) := hm ⟨alg.z N, Set.mem_univ _, rfl⟩
    calc ∑ k ∈ Finset.range N, (ρ₁ / 2) * ‖alg.z (k + 1) - alg.z k‖ ^ 2
        ≤ ∑ k ∈ Finset.range N, (alg.psi (alg.z k) - alg.psi (alg.z (k + 1))) :=
          Finset.sum_le_sum fun k _ ↦ hdesc k
      _ = alg.psi (alg.z 0) - alg.psi (alg.z N) := htel N
      _ ≤ alg.psi (alg.z 0) - m := by linarith
  have hsum_a : Summable (fun k ↦ (ρ₁ / 2) * ‖alg.z (k + 1) - alg.z k‖ ^ 2) :=
    summable_of_sum_range_le (fun k ↦ mul_nonneg ha.le (sq_nonneg _)) hsum_bd
  have hsum_sq : Summable (fun k ↦ ‖alg.z (k + 1) - alg.z k‖ ^ 2) :=
    (hsum_a.mul_left (ρ₁ / 2)⁻¹).congr fun k ↦ by field_simp [ha.ne']
  have hsq0 : Tendsto (fun k ↦ ‖alg.z (k + 1) - alg.z k‖ ^ 2) atTop (𝓝 0) :=
    hsum_sq.tendsto_atTop_zero
  have hlim : Tendsto (fun k ↦ ‖alg.z (k + 1) - alg.z k‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨hsum_sq, hlim⟩

/-- First-block Fréchet subgradient component at iterate `k + 1`. -/
noncomputable def axStep (alg : BCD f g H l x0 y0) (k : ℕ) : E :=
  (alg.c k)⁻¹ • (alg.x k - alg.x (k + 1)) +
    gradFst H (alg.y (k + 1)) (alg.x (k + 1)) - gradFst H (alg.y k) (alg.x k)

/-- Definitional unfolding of `axStep`. -/
theorem axStep_def (alg : BCD f g H l x0 y0) :
    axStep alg = fun k ↦ (alg.c k)⁻¹ • (alg.x k - alg.x (k + 1)) +
      gradFst H (alg.y (k + 1)) (alg.x (k + 1)) - gradFst H (alg.y k) (alg.x k) := by
  rfl

/-- Evaluation formula for `axStep`. -/
@[simp]
theorem axStep_apply (alg : BCD f g H l x0 y0) (k : ℕ) :
    axStep alg k = (alg.c k)⁻¹ • (alg.x k - alg.x (k + 1)) +
      gradFst H (alg.y (k + 1)) (alg.x (k + 1)) - gradFst H (alg.y k) (alg.x k) := by
  rfl

/-- Second-block Fréchet subgradient component at iterate `k + 1`. -/
noncomputable def ayStep (alg : BCD f g H l x0 y0) (k : ℕ) : F :=
  (alg.d k)⁻¹ • (alg.y k - alg.y (k + 1)) +
    gradSnd H (alg.x (k + 1)) (alg.y (k + 1)) - gradSnd H (alg.x (k + 1)) (alg.y k)

/-- Definitional unfolding of `ayStep`. -/
theorem ayStep_def (alg : BCD f g H l x0 y0) :
    ayStep alg = fun k ↦ (alg.d k)⁻¹ • (alg.y k - alg.y (k + 1)) +
      gradSnd H (alg.x (k + 1)) (alg.y (k + 1)) - gradSnd H (alg.x (k + 1)) (alg.y k) := by
  rfl

/-- Evaluation formula for `ayStep`. -/
@[simp]
theorem ayStep_apply (alg : BCD f g H l x0 y0) (k : ℕ) :
    ayStep alg k = (alg.d k)⁻¹ • (alg.y k - alg.y (k + 1)) +
      gradSnd H (alg.x (k + 1)) (alg.y (k + 1)) - gradSnd H (alg.x (k + 1)) (alg.y k) := by
  rfl

/-- Explicit Fréchet subgradient formula and linear relative-error bound for PALM:
`WithLp.toLp 2 (axStep alg k, ayStep alg k) ∈ frechetSubdiff alg.psi (alg.z (k + 1))`, with
norm bounded by `‖axStep alg k‖ + ‖ayStep alg k‖ ≤ ((2 * γ + 2) * l) * ‖z (k + 1) - z k‖`. -/
theorem bcd_subdiff_formula_and_bound {alg : BCD f g H l x0 y0} {γ : ℝ} (hγ : 1 < γ)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l)) (k : ℕ) :
    WithLp.toLp 2 (axStep alg k, ayStep alg k) ∈ frechetSubdiff alg.psi (alg.z (k + 1)) ∧
      ‖WithLp.toLp 2 (axStep alg k, ayStep alg k)‖ ≤ ‖axStep alg k‖ + ‖ayStep alg k‖ ∧
      ‖axStep alg k‖ + ‖ayStep alg k‖ ≤ ((2 * γ + 2) * l) * ‖alg.z (k + 1) - alg.z k‖ := by
  have hl : (0 : ℝ) < l := alg.lpos
  have hc_pos : 0 < alg.c k := by rw [ck k]; positivity
  have hd_pos : 0 < alg.d k := by rw [dk k]; positivity
  let ux : E := (alg.c k)⁻¹ • (alg.x k - alg.x (k + 1)) - gradFst H (alg.y k) (alg.x k)
  let uy : F := (alg.d k)⁻¹ • (alg.y k - alg.y (k + 1)) - gradSnd H (alg.x (k + 1)) (alg.y k)
  have hs₁_res : alg.x (k + 1) ∈
      TauCeti.moreauYosidaResolvent (fun u ↦ (f u : EReal)) (Real.toNNReal (alg.c k))
        (alg.x k - alg.c k • gradFst H (alg.y k) (alg.x k)) :=
    (mem_proxSet_smul_iff hc_pos).1 (alg.s₁ k)
  have hux : InnerProductSpace.toDual ℝ E ux ∈
      VariationalAnalysis.frechetSubdiff (fun u ↦ (f u : EReal)) (alg.x (k + 1)) := by
    simpa only [ux, one_div] using PaperLib.Optimization.toDual_prox_mem_frechetSubdiff hc_pos
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) hs₁_res
  have hs₂_res : alg.y (k + 1) ∈
      TauCeti.moreauYosidaResolvent (fun v ↦ (g v : EReal)) (Real.toNNReal (alg.d k))
        (alg.y k - alg.d k • gradSnd H (alg.x (k + 1)) (alg.y k)) :=
    (mem_proxSet_smul_iff hd_pos).1 (alg.s₂ k)
  have huy : InnerProductSpace.toDual ℝ F uy ∈
      VariationalAnalysis.frechetSubdiff (fun v ↦ (g v : EReal)) (alg.y (k + 1)) := by
    simpa only [uy, one_div] using PaperLib.Optimization.toDual_prox_mem_frechetSubdiff hd_pos
      (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) hs₂_res
  have hprod := VariationalAnalysis.mem_frechetSubdiff_add_prod hux huy
  let e : WithLp 2 (E × F) ≃L[ℝ] E × F := WithLp.prodContinuousLinearEquiv 2 ℝ E F
  have hcomp :
      (((InnerProductSpace.toDual ℝ E ux).comp (.fst ℝ E F) +
          (InnerProductSpace.toDual ℝ F uy).comp (.snd ℝ E F)).comp
            (e : WithLp 2 (E × F) →L[ℝ] E × F)) ∈
        VariationalAnalysis.frechetSubdiff
          ((fun p : E × F ↦ (f p.1 : EReal) + (g p.2 : EReal)) ∘ e) (alg.z (k + 1)) :=
    (VariationalAnalysis.mem_frechetSubdiff_comp_continuousLinearEquiv e).2 hprod
  have heq_sep :
      (((InnerProductSpace.toDual ℝ E ux).comp (.fst ℝ E F) +
          (InnerProductSpace.toDual ℝ F uy).comp (.snd ℝ E F)).comp
            (e : WithLp 2 (E × F) →L[ℝ] E × F)) =
        InnerProductSpace.toDual ℝ (WithLp 2 (E × F)) (WithLp.toLp 2 (ux, uy)) := by
    ext w
    simp [e, InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
  have hfun_sep :
      ((fun p : E × F ↦ (f p.1 : EReal) + (g p.2 : EReal)) ∘ e) =
        fun w : WithLp 2 (E × F) ↦ (f w.fst : EReal) + (g w.snd : EReal) := rfl
  rw [heq_sep, hfun_sep] at hcomp
  have hgrad := hasLipschitzGrad_of_problemData alg.toProblemData
  have hfd : HasFDerivAt H
      (InnerProductSpace.toDual ℝ (WithLp 2 (E × F)) (gradient H (alg.z (k + 1))))
      (alg.z (k + 1)) := by
    rw [toDual_eq_innerSL_prod]
    exact hgrad.hasFDerivAt (alg.z (k + 1))
  have hsub_eq :
      InnerProductSpace.toDual ℝ (WithLp 2 (E × F)) (WithLp.toLp 2 (axStep alg k, ayStep alg k)) -
        InnerProductSpace.toDual ℝ (WithLp 2 (E × F)) (gradient H (alg.z (k + 1))) =
      InnerProductSpace.toDual ℝ (WithLp 2 (E × F)) (WithLp.toLp 2 (ux, uy)) := by
    rw [← map_sub]
    congr 1
    apply WithLp.ofLp_injective
    apply Prod.ext
    · simp [axStep_apply, ux, gradFst_apply, BCD.z_def]
      abel
    · simp [ayStep_apply, uy, gradSnd_apply, BCD.z_def]
      abel
  have hmem_add :
      InnerProductSpace.toDual ℝ (WithLp 2 (E × F)) (WithLp.toLp 2 (axStep alg k, ayStep alg k)) ∈
        VariationalAnalysis.frechetSubdiff
          (fun w : WithLp 2 (E × F) ↦ ((f w.fst : EReal) + (g w.snd : EReal)) + (H w : EReal))
          (alg.z (k + 1)) :=
    (VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hfd).2 (by
      rw [hsub_eq]; exact hcomp)
  have hpsi_fun :
      (fun w : WithLp 2 (E × F) ↦ ((f w.fst : EReal) + (g w.snd : EReal)) + (H w : EReal)) =
        fun w : WithLp 2 (E × F) ↦ (alg.psi w : EReal) := by
    ext w
    simp [BCD.psi_apply, EReal.coe_add]
  rw [hpsi_fun, ← mem_frechetSubdiff_iff_toDual] at hmem_add
  have hnorm_sum :
      ‖WithLp.toLp 2 (axStep alg k, ayStep alg k)‖ ≤ ‖axStep alg k‖ + ‖ayStep alg k‖ := by
    have hsplit : WithLp.toLp 2 (axStep alg k, ayStep alg k) =
        WithLp.toLp 2 (axStep alg k, (0 : F)) + WithLp.toLp 2 ((0 : E), ayStep alg k) := by
      rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
    calc ‖WithLp.toLp 2 (axStep alg k, ayStep alg k)‖
        ≤ ‖WithLp.toLp 2 (axStep alg k, (0 : F))‖ +
            ‖WithLp.toLp 2 ((0 : E), ayStep alg k)‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = ‖axStep alg k‖ + ‖ayStep alg k‖ := by
          rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]
  have hstep_norm :
      ‖axStep alg k‖ + ‖ayStep alg k‖ ≤ ((2 * γ + 2) * l) * ‖alg.z (k + 1) - alg.z k‖ := by
    have hc_inv : |(alg.c k)⁻¹| = γ * (l : ℝ) := by
      rw [ck k, one_div, inv_inv, abs_of_pos (mul_pos (zero_lt_one.trans hγ) hl)]
    have hd_inv : |(alg.d k)⁻¹| = γ * (l : ℝ) := by
      rw [dk k, one_div, inv_inv, abs_of_pos (mul_pos (zero_lt_one.trans hγ) hl)]
    have hxfst : ‖alg.x k - alg.x (k + 1)‖ ≤ ‖alg.z (k + 1) - alg.z k‖ := by
      rw [norm_sub_rev (alg.x k)]
      simpa using norm_fst_le_prod (u := alg.z (k + 1) - alg.z k)
    have hysnd : ‖alg.y k - alg.y (k + 1)‖ ≤ ‖alg.z (k + 1) - alg.z k‖ := by
      rw [norm_sub_rev (alg.y k)]
      simpa using norm_snd_le_prod (u := alg.z (k + 1) - alg.z k)
    have hg₁ :
        ‖gradFst H (alg.y (k + 1)) (alg.x (k + 1)) - gradFst H (alg.y k) (alg.x k)‖ ≤
          (l : ℝ) * ‖alg.z (k + 1) - alg.z k‖ := by
      have hfst := norm_fst_le_prod (u := gradient H (alg.z (k + 1)) - gradient H (alg.z k))
      have hdiff_fst : (gradient H (alg.z (k + 1)) - gradient H (alg.z k)).fst =
          gradFst H (alg.y (k + 1)) (alg.x (k + 1)) - gradFst H (alg.y k) (alg.x k) := by
        simp [gradFst_apply, BCD.z_def]
      rw [hdiff_fst] at hfst
      exact hfst.trans (hgrad.lipschitz (alg.z (k + 1)) (alg.z k))
    have hg₂ :
        ‖gradSnd H (alg.x (k + 1)) (alg.y (k + 1)) - gradSnd H (alg.x (k + 1)) (alg.y k)‖ ≤
          (l : ℝ) * ‖alg.z (k + 1) - alg.z k‖ := by
      let zmid : WithLp 2 (E × F) := WithLp.toLp 2 (alg.x (k + 1), alg.y k)
      have hsnd := norm_snd_le_prod (u := gradient H (alg.z (k + 1)) - gradient H zmid)
      have hdiff_snd : (gradient H (alg.z (k + 1)) - gradient H zmid).snd =
          gradSnd H (alg.x (k + 1)) (alg.y (k + 1)) - gradSnd H (alg.x (k + 1)) (alg.y k) := by
        simp [gradSnd_apply, zmid, BCD.z_def]
      have hzmid : ‖alg.z (k + 1) - zmid‖ ≤ ‖alg.z (k + 1) - alg.z k‖ := by
        have h1 : alg.z (k + 1) - zmid = WithLp.toLp 2 ((0 : E), alg.y (k + 1) - alg.y k) := by
          dsimp only [zmid]
          rw [BCD.z_def, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self]
        rw [h1, WithLp.norm_toLp_snd]
        simpa using norm_snd_le_prod (u := alg.z (k + 1) - alg.z k)
      rw [hdiff_snd] at hsnd
      exact hsnd.trans ((hgrad.lipschitz (alg.z (k + 1)) zmid).trans
        (mul_le_mul_of_nonneg_left hzmid l.coe_nonneg))
    have hax : ‖axStep alg k‖ ≤ (γ * l + l) * ‖alg.z (k + 1) - alg.z k‖ := by
      rw [axStep_apply, add_sub_assoc]
      calc ‖(alg.c k)⁻¹ • (alg.x k - alg.x (k + 1)) +
              (gradFst H (alg.y (k + 1)) (alg.x (k + 1)) - gradFst H (alg.y k) (alg.x k))‖
          ≤ ‖(alg.c k)⁻¹ • (alg.x k - alg.x (k + 1))‖ +
              ‖gradFst H (alg.y (k + 1)) (alg.x (k + 1)) - gradFst H (alg.y k) (alg.x k)‖ :=
            norm_add_le _ _
        _ = (γ * l) * ‖alg.x k - alg.x (k + 1)‖ +
              ‖gradFst H (alg.y (k + 1)) (alg.x (k + 1)) - gradFst H (alg.y k) (alg.x k)‖ := by
            rw [norm_smul, Real.norm_eq_abs, hc_inv]
        _ ≤ (γ * l) * ‖alg.z (k + 1) - alg.z k‖ + (l : ℝ) * ‖alg.z (k + 1) - alg.z k‖ := by
            gcongr
        _ = (γ * l + l) * ‖alg.z (k + 1) - alg.z k‖ := by ring
    have hay : ‖ayStep alg k‖ ≤ (γ * l + l) * ‖alg.z (k + 1) - alg.z k‖ := by
      rw [ayStep_apply, add_sub_assoc]
      calc ‖(alg.d k)⁻¹ • (alg.y k - alg.y (k + 1)) +
              (gradSnd H (alg.x (k + 1)) (alg.y (k + 1)) -
                gradSnd H (alg.x (k + 1)) (alg.y k))‖
          ≤ ‖(alg.d k)⁻¹ • (alg.y k - alg.y (k + 1))‖ +
              ‖gradSnd H (alg.x (k + 1)) (alg.y (k + 1)) -
                gradSnd H (alg.x (k + 1)) (alg.y k)‖ :=
            norm_add_le _ _
        _ = (γ * l) * ‖alg.y k - alg.y (k + 1)‖ +
              ‖gradSnd H (alg.x (k + 1)) (alg.y (k + 1)) -
                gradSnd H (alg.x (k + 1)) (alg.y k)‖ := by
            rw [norm_smul, Real.norm_eq_abs, hd_inv]
        _ ≤ (γ * l) * ‖alg.z (k + 1) - alg.z k‖ + (l : ℝ) * ‖alg.z (k + 1) - alg.z k‖ := by
            gcongr
        _ = (γ * l + l) * ‖alg.z (k + 1) - alg.z k‖ := by ring
    linarith
  exact ⟨hmem_add, hnorm_sum, hstep_norm⟩

/-- Existence and linear relative-error bound for Fréchet subgradients of `alg.psi` along the PALM
iterates. -/
theorem psi_subdiff_bound {alg : BCD f g H l x0 y0} {γ : ℝ} (hγ : 1 < γ)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l)) :
    ∃ ρ > (0 : ℝ), ∀ k, ∃ dψ ∈ frechetSubdiff alg.psi (alg.z (k + 1)),
      ‖dψ‖ ≤ ρ * ‖alg.z (k + 1) - alg.z k‖ := by
  have hρ : 0 < (2 * γ + 2) * (l : ℝ) := mul_pos (by linarith) alg.lpos
  refine ⟨(2 * γ + 2) * l, hρ, fun k ↦ ?_⟩
  obtain ⟨hmem, h1, h2⟩ := bcd_subdiff_formula_and_bound hγ ck dk k
  exact ⟨WithLp.toLp 2 (axStep alg k, ayStep alg k), hmem, h1.trans h2⟩

private lemma block_tendsto_of_prox {W : Type*} [NormedAddCommGroup W]
    {h : W → ℝ} (hlsc : LowerSemicontinuous h) {u p : ℕ → W} {uStar pStar : W}
    {α : ℝ} (hα : 0 < α) {σ : ℕ → ℕ}
    (hu : Tendsto (u ∘ σ) atTop (𝓝 uStar)) (hp : Tendsto p atTop (𝓝 pStar))
    (hprox : ∀ j, u (σ (j + 1)) ∈ proxSet (α • h) (p j)) :
    Tendsto (fun j ↦ h (u (σ j))) atTop (𝓝 (h uStar)) := by
  let err : ℕ → ℝ := fun j ↦ (2 * α)⁻¹ * (‖uStar - p j‖ ^ 2 - ‖u (σ (j + 1)) - p j‖ ^ 2)
  have hu1 : Tendsto (fun j ↦ u (σ (j + 1))) atTop (𝓝 uStar) :=
    hu.comp (tendsto_add_atTop_nat 1)
  have herr : Tendsto err atTop (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := uStar)).sub hp).norm.pow 2
    have h2 := (hu1.sub hp).norm.pow 2
    have hsub := h1.sub h2
    rw [sub_self] at hsub
    simpa [err] using hsub.const_mul (2 * α)⁻¹
  have hup : ∀ j, h (u (σ (j + 1))) ≤ h uStar + err j := fun j ↦ by
    have hmin := mem_proxSet_iff.1 (hprox j) uStar
    simp only [Pi.smul_apply, smul_eq_mul] at hmin
    have hdiv := (le_div_iff₀ hα).2 (by linarith :
      h (u (σ (j + 1))) * α ≤ h uStar * α + (‖uStar - p j‖ ^ 2 - ‖u (σ (j + 1)) - p j‖ ^ 2) / 2)
    have hEq :
        (h uStar * α + (‖uStar - p j‖ ^ 2 - ‖u (σ (j + 1)) - p j‖ ^ 2) / 2) / α =
          h uStar + err j := by
      dsimp only [err]
      field_simp [hα.ne']
    rwa [hEq] at hdiv
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlsc_ev : ∀ᶠ y in 𝓝 uStar, h uStar - ε < h y := hlsc uStar (h uStar - ε) (by linarith)
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 (hu.eventually hlsc_ev)
  obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.1 herr ε hε
  refine ⟨max J₁ (J₂ + 1), fun j hj ↦ ?_⟩
  have hj₁ : J₁ ≤ j := (le_max_left _ _).trans hj
  have hj₂ : J₂ + 1 ≤ j := (le_max_right _ _).trans hj
  rcases j with _ | j'
  · omega
  · have hlo : h uStar - ε < h (u (σ (j' + 1))) := hJ₁ (j' + 1) hj₁
    have herr_lt : err j' < ε := by
      have h0 := hJ₂ j' (by omega)
      rw [Real.dist_eq, sub_zero] at h0
      exact (le_abs_self _).trans_lt h0
    have hhi : h (u (σ (j' + 1))) < h uStar + ε := (hup j').trans_lt (by linarith)
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩

private lemma subseq_psi_tendsto {alg : BCD f g H l x0 y0} {γ : ℝ} (hγ : 1 < γ)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l))
    (lbdψ : BddBelow (alg.psi '' Set.univ))
    {zStar : WithLp 2 (E × F)} {σ : ℕ → ℕ}
    (hσ : StrictMono σ) (hlim : Tendsto (alg.z ∘ σ) atTop (𝓝 zStar)) :
    Tendsto (fun j ↦ alg.psi (alg.z (σ j))) atTop (𝓝 (alg.psi zStar)) := by
  have hl : (0 : ℝ) < l := alg.lpos
  have hstep0 : Tendsto (fun k ↦ ‖alg.z (k + 1) - alg.z k‖) atTop (𝓝 0) :=
    (sufficient_descent2 hγ ck dk lbdψ).2
  have hσ_succ : ∀ j : ℕ, ∃ m : ℕ, σ (j + 1) = m + 1 := fun j ↦
    Nat.exists_eq_succ_of_ne_zero
      ((Nat.zero_le (σ 0)).trans_lt (hσ (Nat.succ_pos j))).ne'
  choose m hm using hσ_succ
  have hm_top : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.1 hσ.tendsto_atTop (N + 1)
    refine ⟨J, fun j hj ↦ ?_⟩
    have h1 := hJ (j + 1) (hj.trans (Nat.le_succ j))
    rw [hm j] at h1
    omega
  have hfst_cont : Continuous (WithLp.fst : WithLp 2 (E × F) → E) :=
    (WithLp.fstL 2 ℝ E F).continuous
  have hsnd_cont : Continuous (WithLp.snd : WithLp 2 (E × F) → F) :=
    (WithLp.sndL 2 ℝ E F).continuous
  have htoLp_cont : Continuous (WithLp.toLp 2 : E × F → WithLp 2 (E × F)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.continuous
  have hxσ : Tendsto (fun j ↦ alg.x (σ j)) atTop (𝓝 zStar.fst) :=
    (hfst_cont.continuousAt.tendsto).comp hlim
  have hyσ : Tendsto (fun j ↦ alg.y (σ j)) atTop (𝓝 zStar.snd) :=
    (hsnd_cont.continuousAt.tendsto).comp hlim
  have hx1 : Tendsto (fun j ↦ alg.x (m j + 1)) atTop (𝓝 zStar.fst) :=
    (hxσ.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by simp [Function.comp_apply, hm j]
  have hy1 : Tendsto (fun j ↦ alg.y (m j + 1)) atTop (𝓝 zStar.snd) :=
    (hyσ.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by simp [Function.comp_apply, hm j]
  have hz_diff_lim : Tendsto (fun j ↦ alg.z (m j + 1) - alg.z (m j)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact hstep0.comp hm_top
  have hx_prev : Tendsto (fun j ↦ alg.x (m j)) atTop (𝓝 zStar.fst) := by
    simpa using hx1.sub ((hfst_cont.continuousAt.tendsto).comp hz_diff_lim)
  have hy_prev : Tendsto (fun j ↦ alg.y (m j)) atTop (𝓝 zStar.snd) := by
    simpa using hy1.sub ((hsnd_cont.continuousAt.tendsto).comp hz_diff_lim)
  have hgrad_cont : Continuous (gradient H) := alg.lip.continuous
  have hgf_lim : Tendsto (fun j ↦ gradFst H (alg.y (m j)) (alg.x (m j))) atTop
      (𝓝 (gradFst H zStar.snd zStar.fst)) := by
    simp only [gradFst_apply]
    have hz_prev : Tendsto (fun j ↦ WithLp.toLp 2 (alg.x (m j), alg.y (m j))) atTop
        (𝓝 (WithLp.toLp 2 (zStar.fst, zStar.snd))) :=
      htoLp_cont.continuousAt.tendsto.comp (hx_prev.prodMk_nhds hy_prev)
    exact (hfst_cont.continuousAt.tendsto).comp (hgrad_cont.continuousAt.tendsto.comp hz_prev)
  have hgs_lim : Tendsto (fun j ↦ gradSnd H (alg.x (m j + 1)) (alg.y (m j))) atTop
      (𝓝 (gradSnd H zStar.fst zStar.snd)) := by
    simp only [gradSnd_apply]
    have hz_mid : Tendsto (fun j ↦ WithLp.toLp 2 (alg.x (m j + 1), alg.y (m j))) atTop
        (𝓝 (WithLp.toLp 2 (zStar.fst, zStar.snd))) :=
      htoLp_cont.continuousAt.tendsto.comp (hx1.prodMk_nhds hy_prev)
    exact (hsnd_cont.continuousAt.tendsto).comp (hgrad_cont.continuousAt.tendsto.comp hz_mid)
  let α : ℝ := 1 / (γ * l)
  have hα : 0 < α := by positivity
  have hf_lim : Tendsto (fun j ↦ f (alg.x (σ j))) atTop (𝓝 (f zStar.fst)) :=
    block_tendsto_of_prox alg.hf hα hxσ (hx_prev.sub (tendsto_const_nhds.smul hgf_lim))
      fun j ↦ by simpa only [hm j, ck (m j)] using alg.s₁ (m j)
  have hg_lim : Tendsto (fun j ↦ g (alg.y (σ j))) atTop (𝓝 (g zStar.snd)) :=
    block_tendsto_of_prox alg.hg hα hyσ (hy_prev.sub (tendsto_const_nhds.smul hgs_lim))
      fun j ↦ by simpa only [hm j, dk (m j)] using alg.s₂ (m j)
  have hH_lim : Tendsto (fun j ↦ H (alg.z (σ j))) atTop (𝓝 (H zStar)) :=
    (alg.conf.continuous.continuousAt.tendsto).comp hlim
  simpa only [BCD.psi_apply, BCD.z_fst, BCD.z_snd, Function.comp_apply] using
    (hf_lim.add hg_lim).add hH_lim

section FiniteDim

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [CompleteSpace E] [CompleteSpace F] in
private lemma finiteDimensional_withLp_prod : FiniteDimensional ℝ (WithLp 2 (E × F)) :=
  (WithLp.linearEquiv 2 ℝ (E × F)).symm.finiteDimensional

omit [CompleteSpace E] [CompleteSpace F] in
private lemma properSpace_withLp_prod : ProperSpace (WithLp 2 (E × F)) := by
  have := finiteDimensional_withLp_prod (E := E) (F := F)
  infer_instance

/-- **Limit-set properties**: under `[FiniteDimensional ℝ E] [FiniteDimensional ℝ F]`, if `alg.z`
is bounded and `alg.psi` is bounded below, then `limitSet alg.z` is nonempty, contained in
`criticalPoint alg.psi`, and `alg.psi` is constant on `limitSet alg.z`. -/
theorem limitset_property {alg : BCD f g H l x0 y0} {γ : ℝ} (hγ : 1 < γ)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l))
    (bd : Bornology.IsBounded (alg.z '' Set.univ)) (lbdψ : BddBelow (alg.psi '' Set.univ)) :
    (limitSet alg.z).Nonempty ∧ limitSet alg.z ⊆ criticalPoint alg.psi ∧
      ∃ c : ℝ, ∀ x ∈ limitSet alg.z, alg.psi x = c := by
  have := properSpace_withLp_prod (E := E) (F := F)
  have hrange_bd : Bornology.IsBounded (Set.range alg.z) := by
    simpa only [Set.image_univ] using bd
  have hne : (limitSet alg.z).Nonempty := by
    rw [limitSet_def]
    exact PaperLib.Optimization.nonempty_omegaLimitSet_of_isBounded hrange_bd
  obtain ⟨ρ₁, hρ₁, _, hdesc⟩ := sufficient_descent1 hγ ck dk
  have hstep0 : Tendsto (fun k ↦ ‖alg.z (k + 1) - alg.z k‖) atTop (𝓝 0) :=
    (sufficient_descent2 hγ ck dk lbdψ).2
  obtain ⟨ρ, hρ, hsub⟩ := psi_subdiff_bound hγ ck dk
  choose dψ hdψ_mem hdψ_norm using hsub
  have he_anti : Antitone (fun k ↦ alg.psi (alg.z k)) := antitone_nat_of_succ_le fun k ↦ by
    linarith [hdesc k, mul_nonneg (half_pos hρ₁).le (sq_nonneg ‖alg.z (k + 1) - alg.z k‖)]
  have he_bdd : BddBelow (Set.range fun k ↦ alg.psi (alg.z k)) := by
    obtain ⟨m, hm⟩ := lbdψ
    exact ⟨m, by rintro _ ⟨k, rfl⟩; exact hm ⟨alg.z k, Set.mem_univ _, rfl⟩⟩
  have he_lim : Tendsto (fun k ↦ alg.psi (alg.z k)) atTop (𝓝 (⨅ k, alg.psi (alg.z k))) :=
    tendsto_atTop_ciInf he_anti he_bdd
  have hconst : ∀ zStar ∈ limitSet alg.z, alg.psi zStar = ⨅ k, alg.psi (alg.z k) := by
    intro zStar hzStar
    obtain ⟨σ, hσ, hσ_lim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hzStar
    have hval := subseq_psi_tendsto hγ ck dk lbdψ hσ hσ_lim
    exact tendsto_nhds_unique hval (he_lim.comp hσ.tendsto_atTop)
  have hcrit : limitSet alg.z ⊆ criticalPoint alg.psi := by
    intro zStar hzStar
    obtain ⟨σ, hσ, hσ_lim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.1 hzStar
    have hσ_succ : ∀ j : ℕ, ∃ m : ℕ, σ (j + 1) = m + 1 := fun j ↦
      Nat.exists_eq_succ_of_ne_zero
        ((Nat.zero_le (σ 0)).trans_lt (hσ (Nat.succ_pos j))).ne'
    choose m hm using hσ_succ
    have hm_top : Tendsto m atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      obtain ⟨J, hJ⟩ := tendsto_atTop_atTop.1 hσ.tendsto_atTop (N + 1)
      refine ⟨J, fun j hj ↦ ?_⟩
      have h1 := hJ (j + 1) (hj.trans (Nat.le_succ j))
      rw [hm j] at h1
      omega
    have hu_lim : Tendsto (fun j ↦ alg.z (m j + 1)) atTop (𝓝 zStar) :=
      (hσ_lim.comp (tendsto_add_atTop_nat 1)).congr fun j ↦ by simp [Function.comp_apply, hm j]
    have hψ_lim : Tendsto (fun j ↦ alg.psi (alg.z (m j + 1))) atTop (𝓝 (alg.psi zStar)) := by
      have hσ1 : StrictMono (fun j ↦ σ (j + 1)) :=
        hσ.comp (strictMono_nat_of_lt_succ fun _ ↦ by omega)
      have hlim1 : Tendsto (alg.z ∘ fun j ↦ σ (j + 1)) atTop (𝓝 zStar) :=
        hσ_lim.comp (tendsto_add_atTop_nat 1)
      exact (subseq_psi_tendsto hγ ck dk lbdψ hσ1 hlim1).congr fun j ↦ by simp [hm j]
    have hv_lim : Tendsto (fun j ↦ dψ (m j)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun j ↦ hdψ_norm (m j))
        (by simpa using (hstep0.comp hm_top).const_mul ρ)
    rw [mem_criticalPoint_iff, mem_limitingSubdiff_iff]
    exact ⟨fun j ↦ alg.z (m j + 1), hu_lim, hψ_lim, fun j ↦ dψ (m j),
      fun j ↦ hdψ_mem (m j), hv_lim⟩
  exact ⟨hne, hcrit, ⨅ k, alg.psi (alg.z k), hconst⟩

private lemma bcd_kl_descent_core {alg : BCD f g H l x0 y0} {γ : ℝ} (hγ : 1 < γ)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l))
    (bd : Bornology.IsBounded (alg.z '' Set.univ)) (hψ : KLFunction alg.psi)
    (lbdψ : BddBelow (alg.psi '' Set.univ)) :
    Summable (fun k ↦ ‖alg.z (k + 1) - alg.z k‖) ∧
      ∃ zStar : WithLp 2 (E × F),
        zStar ∈ criticalPoint alg.psi ∧ Tendsto alg.z atTop (𝓝 zStar) := by
  have := finiteDimensional_withLp_prod (E := E) (F := F)
  have hrange_bd : Bornology.IsBounded (Set.range alg.z) := by
    simpa only [Set.image_univ] using bd
  obtain ⟨ρ₁, hρ₁, _, hdesc⟩ := sufficient_descent1 hγ ck dk
  obtain ⟨ρ, hρ, hsub⟩ := psi_subdiff_bound hγ ck dk
  have hH1 : ∃ a > (0 : ℝ), ∀ k,
      (alg.psi (alg.z (k + 1)) : EReal) + ((a * ‖alg.z (k + 1) - alg.z k‖ ^ 2 : ℝ) : EReal) ≤
        (alg.psi (alg.z k) : EReal) := by
    refine ⟨ρ₁ / 2, half_pos hρ₁, fun k ↦ ?_⟩
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [hdesc k]
  have hH2 : ∃ b > (0 : ℝ), ∀ k,
      ∃ w ∈ VariationalAnalysis.limitingSubdiff (fun u ↦ (alg.psi u : EReal)) (alg.z (k + 1)),
        ‖w‖ ≤ b * ‖alg.z (k + 1) - alg.z k‖ := by
    refine ⟨ρ, hρ, fun k ↦ ?_⟩
    obtain ⟨dψ, hdψ_mem, hdψ_norm⟩ := hsub k
    refine ⟨InnerProductSpace.toDual ℝ (WithLp 2 (E × F)) dψ,
      VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ _
        (mem_frechetSubdiff_iff_toDual.1 hdψ_mem), ?_⟩
    simpa only [LinearIsometryEquiv.norm_map] using hdψ_norm
  have hH3 : ∀ (x : WithLp 2 (E × F)) (σ : ℕ → ℕ),
      StrictMono σ → Tendsto (alg.z ∘ σ) atTop (𝓝 x) →
        (alg.psi x : EReal) ≠ ⊤ ∧
          Tendsto (fun j ↦ ((alg.psi (alg.z (σ j)) : EReal)).toReal) atTop
            (𝓝 ((alg.psi x : EReal)).toReal) := fun x σ hσ hlim ↦
    ⟨EReal.coe_ne_top _, by
      simpa only [EReal.toReal_coe] using subseq_psi_tendsto hγ ck dk lbdψ hσ hlim⟩
  obtain ⟨_, _, hsumm, zStar, hz_lim, h0_mem⟩ :=
    PaperLib.Optimization.summable_norm_sub_and_tendsto_of_kl_descent
      (φ := fun u ↦ (alg.psi u : EReal)) (z := alg.z)
      (fun _ ↦ EReal.coe_ne_bot _) (klFunction_iff_isSubdiffKLFun.1 hψ)
      hrange_bd (fun _ ↦ EReal.coe_ne_top _) hH1 hH2 hH3
  have hcrit : zStar ∈ criticalPoint alg.psi := by
    rw [mem_criticalPoint_iff, mem_limitingSubdiff_iff_toDual, map_zero]
    exact h0_mem
  exact ⟨hsumm, zStar, hcrit, hz_lim⟩

/-- **Finite-length property**: if `alg.psi` is a KL function, `alg.z` is bounded, and `alg.psi`
is bounded below on finite-dimensional `E` and `F`, then the trajectory has finite length. -/
theorem limited_length {alg : BCD f g H l x0 y0} {γ : ℝ} (hγ : 1 < γ)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l))
    (bd : Bornology.IsBounded (alg.z '' Set.univ)) (hψ : KLFunction alg.psi)
    (lbdψ : BddBelow (alg.psi '' Set.univ)) :
    (∃ M : ℝ, ∀ n, ∑ k ∈ Finset.range n, ‖alg.z (k + 1) - alg.z k‖ ≤ M) ∧
      Summable (fun k ↦ ‖alg.z (k + 1) - alg.z k‖) := by
  obtain ⟨hsumm, _⟩ := bcd_kl_descent_core hγ ck dk bd hψ lbdψ
  exact ⟨⟨∑' k, ‖alg.z (k + 1) - alg.z k‖, fun n ↦
    hsumm.sum_le_tsum (Finset.range n) (fun _ _ ↦ norm_nonneg _)⟩, hsumm⟩

/-- **Global convergence to a critical point**: under the assumptions of `limited_length`, the
entire PALM sequence `alg.z` converges to a critical point `zStar` of `alg.psi`. -/
theorem convergence_to_critpt {alg : BCD f g H l x0 y0} {γ : ℝ} (hγ : 1 < γ)
    (ck : ∀ k, alg.c k = 1 / (γ * l)) (dk : ∀ k, alg.d k = 1 / (γ * l))
    (bd : Bornology.IsBounded (alg.z '' Set.univ)) (hψ : KLFunction alg.psi)
    (lbdψ : BddBelow (alg.psi '' Set.univ)) :
    ∃ zStar : WithLp 2 (E × F), zStar ∈ criticalPoint alg.psi ∧ Tendsto alg.z atTop (𝓝 zStar) :=
  (bcd_kl_descent_core hγ ck dk bd hψ lbdψ).2

end FiniteDim

end Convergence

/-! ### Joint Non-Vacuity Witness -/

section Witness

private noncomputable def witnessStep : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 =>
    let xk1 := (witnessStep k).1 / 2 - (witnessStep k).2 / 4
    let yk1 := (witnessStep k).2 / 2 - xk1 / 4
    (xk1, yk1)

private lemma witness_hasGradientAt (z : WithLp 2 (ℝ × ℝ)) :
    HasGradientAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst * w.snd)
      (WithLp.toLp 2 (z.snd, z.fst)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst) (WithLp.fstL 2 ℝ ℝ ℝ) z :=
    (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
  have hg : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.snd) (WithLp.sndL 2 ℝ ℝ ℝ) z :=
    (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
  have hmul := hf.mul hg
  convert hmul using 1
  ext w
  simp [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
  ring

private lemma witness_gradient (z : WithLp 2 (ℝ × ℝ)) :
    gradient (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst * w.snd) z = WithLp.toLp 2 (z.snd, z.fst) :=
  (witness_hasGradientAt z).gradient

private lemma witness_psi_hasGradientAt (z : WithLp 2 (ℝ × ℝ)) :
    HasGradientAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst ^ 2 + w.snd ^ 2 + w.fst * w.snd)
      (WithLp.toLp 2 (2 * z.fst + z.snd, 2 * z.snd + z.fst)) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst) (WithLp.fstL 2 ℝ ℝ ℝ) z :=
    (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
  have hg : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ w.snd) (WithLp.sndL 2 ℝ ℝ ℝ) z :=
    (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
  have hadd := ((hf.pow 2).add (hg.pow 2)).add (hf.mul hg)
  convert hadd using 1
  ext w
  simp [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
  ring

private lemma witness_psi_contDiff :
    ContDiff ℝ 1 (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst ^ 2 + w.snd ^ 2 + w.fst * w.snd) := by
  have hf : ContDiff ℝ 1 (fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst) :=
    (WithLp.fstL 2 ℝ ℝ ℝ).contDiff
  have hg : ContDiff ℝ 1 (fun w : WithLp 2 (ℝ × ℝ) ↦ w.snd) :=
    (WithLp.sndL 2 ℝ ℝ ℝ).contDiff
  exact ((hf.pow 2).add (hg.pow 2)).add (hf.mul hg)

private lemma witness_prox_sq' {a b : ℝ} :
    (a / 2 - b / 4) ∈ proxSet ((1 / 2 : ℝ) • fun x : ℝ ↦ x ^ 2) (a - (1 / 2 : ℝ) * b) := by
  rw [mem_proxSet_iff]
  intro y
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hid : (1 / 2 : ℝ) * (a / 2 - b / 4) ^ 2 + (a / 2 - b / 4 - (a - 1 / 2 * b)) ^ 2 / 2 +
      (y - (a / 2 - b / 4)) ^ 2 =
      (1 / 2 : ℝ) * y ^ 2 + (y - (a - 1 / 2 * b)) ^ 2 / 2 := by ring
  nlinarith [sq_nonneg (y - (a / 2 - b / 4))]

/-- **Joint non-vacuity witness**: constructs a coupled quadratic `BCD` instance on
`WithLp 2 (ℝ × ℝ)` (`f x = x^2`, `g y = y^2`, `H (x, y) = x * y`, `l = 1`, `γ = 2`,
`(x0, y0) = (1, 0)`) satisfying nonconstant iterates (`x 1 = 1 / 2 ≠ x 0`), boundedness,
lower boundedness, `KLFunction alg.psi`, finite length (`limited_length`), and convergence to a
critical point (`convergence_to_critpt`). -/
theorem exists_nontrivial_bcd_example :
    ∃ alg : BCD (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ y ^ 2)
        (fun z : WithLp 2 (ℝ × ℝ) ↦ z.fst * z.snd) 1 1 0,
      (∀ k, alg.c k = 1 / (2 * ((1 : NNReal) : ℝ))) ∧
      (∀ k, alg.d k = 1 / (2 * ((1 : NNReal) : ℝ))) ∧
      Bornology.IsBounded (alg.z '' Set.univ) ∧
      BddBelow (alg.psi '' Set.univ) ∧
      KLFunction alg.psi ∧
      alg.x 1 = 1 / 2 ∧
      alg.x 1 ≠ alg.x 0 ∧
      Summable (fun k ↦ ‖alg.z (k + 1) - alg.z k‖) ∧
      (∃ zStar : WithLp 2 (ℝ × ℝ),
        zStar ∈ criticalPoint alg.psi ∧ Tendsto alg.z atTop (𝓝 zStar)) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2
  let g : ℝ → ℝ := fun y ↦ y ^ 2
  let H : WithLp 2 (ℝ × ℝ) → ℝ := fun z ↦ z.fst * z.snd
  have hconf : ContDiff ℝ 1 H :=
    (WithLp.fstL 2 ℝ ℝ ℝ).contDiff.mul (WithLp.sndL 2 ℝ ℝ ℝ).contDiff
  have hlip : LipschitzWith 1 (gradient H) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, witness_gradient z₁,
      witness_gradient z₂]
    have hsq : ‖WithLp.toLp 2 (z₁.snd, z₁.fst) - WithLp.toLp 2 (z₂.snd, z₂.fst)‖ ^ 2 =
        ‖z₁ - z₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp [add_comm]
    nlinarith [norm_nonneg (WithLp.toLp 2 (z₁.snd, z₁.fst) - WithLp.toLp 2 (z₂.snd, z₂.fst)),
      norm_nonneg (z₁ - z₂)]
  let alg : BCD f g H 1 1 0 :=
    { lbdf := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact sq_nonneg x⟩
      lbdg := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact sq_nonneg y⟩
      hf := (by fun_prop : Continuous f).lowerSemicontinuous
      hg := (by fun_prop : Continuous g).lowerSemicontinuous
      conf := hconf
      lpos := one_pos
      lip := hlip
      x := fun k ↦ (witnessStep k).1
      y := fun k ↦ (witnessStep k).2
      hx0 := rfl
      hy0 := rfl
      c := fun _ ↦ 1 / 2
      d := fun _ ↦ 1 / 2
      s₁ := fun k ↦ by
        rw [gradFst_apply]
        dsimp only [f, H, witnessStep]
        rw [witness_gradient, WithLp.toLp_fst]
        simp only [smul_eq_mul]
        exact witness_prox_sq'
      s₂ := fun k ↦ by
        rw [gradSnd_apply]
        dsimp only [g, H, witnessStep]
        rw [witness_gradient, WithLp.toLp_snd]
        simp only [smul_eq_mul]
        exact witness_prox_sq' }
  have hck : ∀ k, alg.c k = 1 / (2 * ((1 : NNReal) : ℝ)) := fun _ ↦ by norm_num [alg]
  have hdk : ∀ k, alg.d k = 1 / (2 * ((1 : NNReal) : ℝ)) := fun _ ↦ by norm_num [alg]
  have hlbd : BddBelow (alg.psi '' Set.univ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    simp only [BCD.psi_apply, f, g, H]
    nlinarith [sq_nonneg (z.fst + z.snd), sq_nonneg z.fst, sq_nonneg z.snd]
  have hbd_step : ∀ k, |(witnessStep k).1| ≤ 1 ∧ |(witnessStep k).2| ≤ 1 := fun k ↦ by
    induction k with
    | zero => simp [witnessStep]
    | succ k ih =>
      obtain ⟨hxk, hyk⟩ := ih
      have hx1 : |(witnessStep k).1 / 2 - (witnessStep k).2 / 4| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [abs_le.1 hxk, abs_le.1 hyk]
      have hy1 : |(witnessStep k).2 / 2 - ((witnessStep k).1 / 2 - (witnessStep k).2 / 4) / 4| ≤
          1 := by
        rw [abs_le]
        constructor <;> linarith [abs_le.1 hx1, abs_le.1 hyk]
      exact ⟨hx1, hy1⟩
  have hbd : Bornology.IsBounded (alg.z '' Set.univ) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : WithLp 2 (ℝ × ℝ))]
    refine ⟨2, ?_⟩
    rintro _ ⟨k, _, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖alg.z k‖ ^ 2 ≤ 2 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [BCD.z_fst, BCD.z_snd, Real.norm_eq_abs, sq_abs, alg]
      obtain ⟨hxk, hyk⟩ := hbd_step k
      have hx2 : (witnessStep k).1 ^ 2 ≤ 1 := by nlinarith [abs_le.1 hxk]
      have hy2 : (witnessStep k).2 ^ 2 ≤ 1 := by nlinarith [abs_le.1 hyk]
      linarith
    nlinarith [norm_nonneg (alg.z k)]
  have hpsi_eq : alg.psi = fun w : WithLp 2 (ℝ × ℝ) ↦ w.fst ^ 2 + w.snd ^ 2 + w.fst * w.snd := by
    ext w
    simp [BCD.psi_apply, f, g, H]
  have hψ : KLFunction alg.psi := by
    rw [klFunction_iff]
    intro u _
    have hpsi_grad : ∀ w : WithLp 2 (ℝ × ℝ),
        HasGradientAt alg.psi (WithLp.toLp 2 (2 * w.fst + w.snd, 2 * w.snd + w.fst)) w := by
      rw [hpsi_eq]
      exact witness_psi_hasGradientAt
    have hpsi_c1 : ContDiff ℝ 1 alg.psi := by
      rw [hpsi_eq]
      exact witness_psi_contDiff
    have hpsi_sub : ∀ w : WithLp 2 (ℝ × ℝ),
        limitingSubdiff alg.psi w =
          {WithLp.toLp 2 (2 * w.fst + w.snd, 2 * w.snd + w.fst)} := fun w ↦ by
      rw [limitingSubdiff_eq_singleton_of_contDiffAt hpsi_c1.contDiffAt,
        (hpsi_grad w).gradient]
    by_cases hu : u = 0
    · subst hu
      rw [klPoint_iff]
      let φ : ℝ → ℝ := TauCeti.lojasiewiczProfile 1 (1 / 2)
      refine ⟨1, one_pos, Set.univ, Filter.univ_mem, φ,
        mem_desingularizingSet_iff.2
          (TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos one_pos
            ⟨by norm_num, by norm_num⟩), fun z hz ↦ ?_⟩
      have hpsi0 : alg.psi 0 = 0 := by simp [BCD.psi_apply, f, g, H]
      have hz_pos : 0 < alg.psi z := by linarith [hz.2.1, hpsi0]
      rw [hpsi0, sub_zero, hpsi_sub z, Metric.infEDist_singleton, edist_comm, edist_zero_right]
      have hderiv : deriv φ (alg.psi z) = (alg.psi z) ^ (-(1 / 2 : ℝ)) := by
        simpa [φ] using TauCeti.deriv_lojasiewiczProfile (c := 1) (θ := 1 / 2)
          (by norm_num) hz_pos
      let v := WithLp.toLp 2 (2 * z.fst + z.snd, 2 * z.snd + z.fst)
      have hv_sq : alg.psi z ≤ ‖v‖ ^ 2 := by
        simp only [v, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
          Real.norm_eq_abs, sq_abs, BCD.psi_apply, f, g, H]
        linarith [sq_nonneg (z.fst - z.snd), sq_nonneg (z.fst + z.snd)]
      have hsqrt_le : (alg.psi z) ^ (1 / 2 : ℝ) ≤ ‖v‖ := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_iff.2 ⟨norm_nonneg v, hv_sq⟩
      have hmul_ge : 1 ≤ deriv φ (alg.psi z) * ‖v‖ := by
        rw [hderiv, Real.rpow_neg hz_pos.le]
        have hp : 0 < (alg.psi z) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hz_pos _
        calc 1 = ((alg.psi z) ^ (1 / 2 : ℝ))⁻¹ * (alg.psi z) ^ (1 / 2 : ℝ) :=
              (inv_mul_cancel₀ hp.ne').symm
          _ ≤ ((alg.psi z) ^ (1 / 2 : ℝ))⁻¹ * ‖v‖ :=
              mul_le_mul_of_nonneg_left hsqrt_le (inv_nonneg.2 hp.le)
      rw [← ofReal_norm (WithLp.toLp 2 (2 * z.fst + z.snd, 2 * z.snd + z.fst))]
      rw [← ENNReal.ofReal_mul (by rw [hderiv]; positivity), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hmul_ge
    · refine klPoint_of_zero_notMem_limitingSubdiff ?_
      rw [hpsi_sub u, Set.mem_singleton_iff]
      intro h0
      apply hu
      have hf1 : 2 * u.fst + u.snd = 0 := by
        simpa using congrArg WithLp.fst h0.symm
      have hf2 : 2 * u.snd + u.fst = 0 := by
        simpa using congrArg WithLp.snd h0.symm
      apply WithLp.ofLp_injective
      exact Prod.ext (by simp; linarith) (by simp; linarith)
  have hγ : (1 : ℝ) < 2 := by norm_num
  have hlen := (limited_length hγ hck hdk hbd hψ hlbd).2
  have hconv := convergence_to_critpt hγ hck hdk hbd hψ hlbd
  refine ⟨alg, hck, hdk, hbd, hlbd, hψ, ?_, ?_, hlen, hconv⟩
  · dsimp only [alg, witnessStep]; norm_num
  · dsimp only [alg, witnessStep]; norm_num

end Witness

end Papers.arxiv_2503_18806
