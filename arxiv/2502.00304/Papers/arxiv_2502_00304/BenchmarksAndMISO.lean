module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Deng, Hanwen Zhang, Jin Lu, Haijian Sun,
   "HoP: Homeomorphic Polar Learning for Hard Constrained Optimization", arXiv:2502.00304 (v1),
   https://arxiv.org/abs/2502.00304v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00304.PolarHomeomorphisms
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Synthetic Constraint Benchmarks, QoS-MISO WSR Reformulation, and FP Surrogate

This module formalizes the mathematical properties of the synthetic constraint benchmarks
($\ell_p$-quasinorm star-convex sets and polyhedral / semi-unbounded linear constraint sets),
instantiates the HoP homeomorphisms on both the non-convex star-convex $\ell_p$ benchmark and
semi-unbounded polyhedral constraint regions, and proves the complex-to-real block-quadratic
equivalence for the QoS-aware MISO weighted sum rate (QoS-MISO WSR) feasible region together with
the fractional programming (FP) quadratic-transform surrogate equivalence under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2502_00304.lpQuasiNormPow`, `Papers.arxiv_2502_00304.lpConstraintSet`,
  `Papers.arxiv_2502_00304.isStarBody_lpConstraintSet`,
  `Papers.arxiv_2502_00304.lpSlitHomeomorph2D`, and
  `Papers.arxiv_2502_00304.lpSphericalHopHomeomorph`: $\ell_p$-quasinorm functional
  $\sum_i |y_i|^p$ and sublevel set $\{y \mid \|y\|_{\ell_p}^p \le b\}$, closedness, compactness,
  interiority of $0$, `Convex.IsStarBody`, concrete HoP homeomorphism instantiations, and explicit
  non-convexity `not_convex_lpConstraintSet_half` for $d = 2, p = 1/2, b = 1$.
- `Papers.arxiv_2502_00304.posDef_transpose_mul_self_add_one`,
  `Papers.arxiv_2502_00304.linearConstraintSet`,
  `Papers.arxiv_2502_00304.linearSphericalHopHomeomorph`,
  `Papers.arxiv_2502_00304.semiUnbounded_linearConstraintSet_witness`, and
  `Papers.arxiv_2502_00304.semiUnbounded_unitUpperOrthant_homeomorph`: positive definiteness of
  $\mathbf{Q} = \mathbf{A}^T \mathbf{A} + \mathbf{I}$, polyhedral convexity and star-convexity of
  $\{\mathbf{y} \mid \mathbf{A}\mathbf{y} \preceq \mathbf{b}\}$, callback-free spherical HoP
  homeomorphism for semi-unbounded polyhedra, and a concrete semi-unbounded 2-D region possessing
  both unbounded interior rays and finite `rayExitDist`.
- `Papers.arxiv_2502_00304.misoSINR`, `Papers.arxiv_2502_00304.misoWSRObjective`,
  `Papers.arxiv_2502_00304.misoFeasible`, `Papers.arxiv_2502_00304.realifyVec`,
  `Papers.arxiv_2502_00304.realifyChannelRankOne`, `Papers.arxiv_2502_00304.barW`, and
  `Papers.arxiv_2502_00304.barH`: MISO signal-to-interference-plus-noise ratio, complex-to-real
  beamformer/channel splicing, exact rank-one quadratic identity
  $\tilde{\mathbf{w}}_j^T \tilde{\mathbf{H}}_k \tilde{\mathbf{w}}_j = |\langle \mathbf{h}_k,
  \mathbf{w}_j \rangle_{\mathbb{C}}|^2$, full block-quadratic feasibility equivalence
  `misoFeasible_iff_blockQuadratic`, and intended-domain nonemptiness witness
  `misoFeasible_twoUser_nonempty`.
- `Papers.arxiv_2502_00304.fpQuadraticTransform`, `Papers.arxiv_2502_00304.fpOptimalAux`, and
  `Papers.arxiv_2502_00304.fpWSRSurrogateObj`: Shen–Yu fractional programming quadratic
  transform $2 s \sqrt{A} - s^2 B$, unique maximization at $s_k = \sqrt{A} / B$ with value
  $A / B$, and exact agreement between the FP surrogate objective at optimal $s_k$ and
  `misoWSRObjective`.

## Source correspondence

- `main.tex` (`arXiv:2502.00304v1`):
  - Section 4.1(b), Eq. and Appendix D.1.2: `lpQuasiNormPow`,
    `lpConstraintSet`, `isClosed_lpConstraintSet`, `zero_mem_interior_lpConstraintSet`,
    `starConvex_zero_lpConstraintSet`, `isStarConvexSet_lpConstraintSet`,
    `isStarBody_lpConstraintSet`, `lpSlitHomeomorph2D`, `lpSphericalHopHomeomorph`,
    `not_convex_lpConstraintSet_half`, `starConvex_not_convex_lpConstraintSet_half`.
  - Section 4.1(a),(c), Eq., and Appendix D.1.1 / D.1.3, Eq.:
    `posDef_transpose_mul_self_add_one`, `sinusoidalQPObj`,
    `linearConstraintSet`, `isClosed_linearConstraintSet`, `convex_linearConstraintSet`,
    `zero_mem_interior_linearConstraintSet`, `linearSphericalHopHomeomorph`,
    `semiUnbounded_linearConstraintSet_witness`, `semiUnbounded_unitUpperOrthant_homeomorph`.
  - Section 4.2, Eqs.– and Appendix D.2, Eqs.–:
    `rankOneBeamMat_trace`, `quadForm_rankOneBeamMat`, `misoQoS_iff_sinr_ge`,
    `misoQoS_iff_linearized_sinr`, `dotProduct_realifyChannelRankOne`, `dotProduct_barW_barH`,
    `dotProduct_barW_self`, `misoFeasible_iff_blockQuadratic`, `misoFeasible_twoUser_nonempty`.
    Note: Eq. writes $\omega_k \sigma_U^2$ on the $U$-th block row, which is
    written as $\omega_U \sigma_U^2$ four lines later in Eq..
  - Appendix E, Eqs. and:
    `fpQuadraticTransform_eq_sub_sq`, `fpQuadraticTransform_optimal`,
    `fpQuadraticTransform_le_div`, `fpQuadraticTransform_eq_div_iff`,
    `fpWSRSurrogateObj_optimal_eq`, `fpWSRSurrogateObj_le_misoWSRObjective`,
    `fpWSRSurrogateObj_eq_misoWSRObjective_iff`.
-/

public section

open Filter Matrix Metric Set Topology
open scoped ComplexOrder InnerProductSpace Pointwise

namespace Papers.arxiv_2502_00304

private lemma continuous_sum_fin {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : Fin n → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin n, f i x) := by
  classical
  have hsum : ∀ s : Finset (Fin n), Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      simpa using (continuous_const : Continuous fun _ : X ↦ (0 : ℝ))
    | @insert i s hi ih =>
      have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x := by
        ext x
        exact Finset.sum_insert hi
      rw [heq]
      exact (hf i).add ih
  exact hsum Finset.univ

/-! ### Star-Convex Non-Convex $\ell_p$-Quasinorm Constraint Set -/

section LpBenchmark

/-- The $\ell_p$-quasinorm power functional $\sum_{i=1}^d |y_i|^p$ on $\mathbb{R}^d$. -/
noncomputable def lpQuasiNormPow {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, |y i| ^ p

/-- Definitional unfolding of `lpQuasiNormPow`. -/
theorem lpQuasiNormPow_def {d : ℕ} :
    lpQuasiNormPow (d := d) = fun p y ↦ ∑ i : Fin d, |y i| ^ p :=
  (rfl)

/-- Evaluation formula for `lpQuasiNormPow`. -/
@[simp, grind =]
theorem lpQuasiNormPow_apply {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    lpQuasiNormPow p y = ∑ i : Fin d, |y i| ^ p :=
  (rfl)

/-- The $\ell_p$-quasinorm sublevel constraint set $\{y \in \mathbb{R}^d \mid \sum_i |y_i|^p \le
b\}$. -/
def lpConstraintSet (d : ℕ) (p b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | lpQuasiNormPow p y ≤ b}

/-- Definitional unfolding of `lpConstraintSet`. -/
theorem lpConstraintSet_def (d : ℕ) (p b : ℝ) :
    lpConstraintSet d p b = {y | lpQuasiNormPow p y ≤ b} :=
  (rfl)

/-- Membership characterization for `lpConstraintSet`. -/
@[simp, grind =]
theorem mem_lpConstraintSet_iff {d : ℕ} {p b : ℝ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ lpConstraintSet d p b ↔ lpQuasiNormPow p y ≤ b :=
  Iff.rfl

/-- `lpQuasiNormPow p y` is nonnegative for every exponent `p` and vector `y`. -/
theorem lpQuasiNormPow_nonneg {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ lpQuasiNormPow p y := by
  rw [lpQuasiNormPow_apply]
  exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (y i)) p

/-- At the origin, `lpQuasiNormPow p 0 = 0` for every `0 < p`. -/
@[grind =]
theorem lpQuasiNormPow_zero {d : ℕ} {p : ℝ} (hp : 0 < p) :
    lpQuasiNormPow p (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [lpQuasiNormPow_apply, Real.zero_rpow hp.ne']

/-- Positive homogeneity of degree `p`:
`lpQuasiNormPow p (t • y) = |t|^p * lpQuasiNormPow p y`. -/
theorem lpQuasiNormPow_smul {d : ℕ} (p t : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    lpQuasiNormPow p (t • y) = |t| ^ p * lpQuasiNormPow p y := by
  rw [lpQuasiNormPow_apply, lpQuasiNormPow_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg t) (abs_nonneg (y i))]

/-- Continuity of `lpQuasiNormPow p` for `0 ≤ p`. -/
theorem continuous_lpQuasiNormPow {d : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    Continuous (lpQuasiNormPow (d := d) p) := by
  have hfun : lpQuasiNormPow (d := d) p = fun y ↦ ∑ i : Fin d, |y i| ^ p := by
    ext y
    exact lpQuasiNormPow_apply p y
  rw [hfun]
  exact continuous_sum_fin fun i ↦
    (Real.continuous_rpow_const hp).comp (continuous_abs.comp (PiLp.continuous_apply 2 _ i))

/-- For `0 ≤ p`, the $\ell_p$ constraint set is closed. -/
theorem isClosed_lpConstraintSet {d : ℕ} {p : ℝ} (hp : 0 ≤ p) (b : ℝ) :
    IsClosed (lpConstraintSet d p b) := by
  rw [lpConstraintSet_def]
  exact isClosed_le (continuous_lpQuasiNormPow hp) continuous_const

/-- For `0 < p` and `0 ≤ b`, the origin belongs to `lpConstraintSet d p b`. -/
theorem zero_mem_lpConstraintSet {d : ℕ} {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ lpConstraintSet d p b := by
  rw [mem_lpConstraintSet_iff, lpQuasiNormPow_zero hp]
  exact hb

/-- For `0 < p` and `0 < b`, the origin lies strictly in `interior (lpConstraintSet d p b)`. -/
theorem zero_mem_interior_lpConstraintSet {d : ℕ} {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (lpConstraintSet d p b) := by
  let U : Set (EuclideanSpace ℝ (Fin d)) := {y | lpQuasiNormPow p y < b}
  have hsub : U ⊆ lpConstraintSet d p b := fun y hy ↦
    mem_lpConstraintSet_iff.mpr (le_of_lt hy)
  refine interior_maximal hsub (isOpen_lt (continuous_lpQuasiNormPow hp.le) continuous_const) ?_
  change lpQuasiNormPow p 0 < b
  rwa [lpQuasiNormPow_zero hp]

/-- For `0 < p` and every `b : ℝ`, `lpConstraintSet d p b` is star-convex with respect to `0`. -/
theorem starConvex_zero_lpConstraintSet {d : ℕ} {p : ℝ} (hp : 0 < p) (b : ℝ) :
    StarConvex ℝ (0 : EuclideanSpace ℝ (Fin d)) (lpConstraintSet d p b) := by
  rw [starConvex_zero_iff]
  intro y hy t ht₀ ht₁
  rw [mem_lpConstraintSet_iff] at hy ⊢
  rw [lpQuasiNormPow_smul, abs_of_nonneg ht₀]
  have htp : t ^ p ≤ 1 := by
    simpa using Real.rpow_le_rpow ht₀ ht₁ hp.le
  calc t ^ p * lpQuasiNormPow p y
      ≤ 1 * lpQuasiNormPow p y :=
        mul_le_mul_of_nonneg_right htp (lpQuasiNormPow_nonneg p y)
    _ = lpQuasiNormPow p y := one_mul _
    _ ≤ b := hy

/-- For `0 < p` and `0 ≤ b`, `lpConstraintSet d p b` satisfies `IsStarConvexSet`. -/
theorem isStarConvexSet_lpConstraintSet {d : ℕ} {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b) :
    IsStarConvexSet (lpConstraintSet d p b) := by
  rw [isStarConvexSet_iff_exists_starConvex]
  exact ⟨0, zero_mem_lpConstraintSet hp hb, starConvex_zero_lpConstraintSet hp b⟩

/-- Strict positivity of `lpQuasiNormPow p u` for every exponent `p` and nonzero vector `u ≠ 0`. -/
theorem lpQuasiNormPow_pos_of_ne_zero {d : ℕ} (p : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    0 < lpQuasiNormPow p u := by
  have hex : ∃ i : Fin d, u i ≠ 0 := by
    by_contra! hall
    exact hu (by ext i; exact hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  rw [lpQuasiNormPow_apply]
  exact Finset.sum_pos' (fun i _ ↦ Real.rpow_nonneg (abs_nonneg (u i)) p)
    ⟨i₀, Finset.mem_univ i₀, Real.rpow_pos_of_pos (abs_pos.mpr hi₀) p⟩

/-- Compactness of `lpConstraintSet d p b` for `0 < p` and `0 ≤ b`. -/
theorem isCompact_lpConstraintSet {d : ℕ} {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b) :
    IsCompact (lpConstraintSet d p b) := by
  let R : ℝ := Real.sqrt d * b ^ (1 / p)
  have hsub : lpConstraintSet d p b ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    intro y hy
    rw [mem_lpConstraintSet_iff] at hy
    have hcoord : ∀ i : Fin d, |y i| ≤ b ^ (1 / p) := fun i ↦ by
      have hi_le : |y i| ^ p ≤ b :=
        (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (y j)) p)
          (Finset.mem_univ i)).trans hy
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (y i)) p) hi_le
        (one_div_nonneg.mpr hp.le)
      rwa [← Real.rpow_mul (abs_nonneg (y i)), mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
    have hsum_le : (∑ i : Fin d, ‖y i‖ ^ 2) ≤ d * (b ^ (1 / p)) ^ 2 := by
      calc (∑ i : Fin d, ‖y i‖ ^ 2)
          ≤ ∑ _i : Fin d, (b ^ (1 / p)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg (y i)) (hcoord i) 2
        _ = d * (b ^ (1 / p)) ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin d, ‖y i‖ ^ 2)
        ≤ Real.sqrt (d * (b ^ (1 / p)) ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt d * b ^ (1 / p) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg d),
            Real.sqrt_sq (Real.rpow_nonneg hb (1 / p))]
  exact (isCompact_closedBall 0 R).of_isClosed_subset (isClosed_lpConstraintSet hp.le b) hsub

/-- Closed-form radial function of `lpConstraintSet d p b` in any nonzero direction `u ≠ 0`:
`Convex.radialFun (lpConstraintSet d p b) u = (b / lpQuasiNormPow p u) ^ (1 / p)`. -/
theorem radialFun_lpConstraintSet {d : ℕ} {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    Convex.radialFun (lpConstraintSet d p b) u = (b / lpQuasiNormPow p u) ^ (1 / p) := by
  have hpu_pos : 0 < lpQuasiNormPow p u := lpQuasiNormPow_pos_of_ne_zero p hu
  set r₀ : ℝ := (b / lpQuasiNormPow p u) ^ (1 / p)
  have hr₀_nonneg : 0 ≤ r₀ := Real.rpow_nonneg (div_nonneg hb hpu_pos.le) _
  have hr₀_pow : r₀ ^ p = b / lpQuasiNormPow p u := by
    dsimp [r₀]
    rw [← Real.rpow_mul (div_nonneg hb hpu_pos.le), one_div_mul_cancel hp.ne', Real.rpow_one]
  have hr₀_mem : r₀ • u ∈ lpConstraintSet d p b := by
    rw [mem_lpConstraintSet_iff, lpQuasiNormPow_smul, abs_of_nonneg hr₀_nonneg, hr₀_pow,
      div_mul_cancel₀ b hpu_pos.ne']
  rw [Convex.radialFun_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨0, le_rfl, by simpa using zero_mem_lpConstraintSet hp hb⟩ fun c hc ↦ ?_
    have hmem : c ^ p * lpQuasiNormPow p u ≤ b := by
      have h := mem_lpConstraintSet_iff.mp hc.2
      rwa [lpQuasiNormPow_smul, abs_of_nonneg hc.1] at h
    have hdiv : c ^ p ≤ b / lpQuasiNormPow p u := (le_div_iff₀ hpu_pos).mpr hmem
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hc.1 p) hdiv (one_div_nonneg.mpr hp.le)
    rwa [← Real.rpow_mul hc.1, mul_one_div_cancel hp.ne', Real.rpow_one] at hrpow
  · exact le_csSup (Convex.bddAbove_radialSet (isCompact_lpConstraintSet hp hb) hu)
      ⟨hr₀_nonneg, hr₀_mem⟩

/-- **Star-body structure of the non-convex $\ell_p$-quasinorm constraint set**: for every `0 < p`
and `0 < b`, `lpConstraintSet d p b` satisfies `Convex.IsStarBody`. -/
theorem isStarBody_lpConstraintSet {d : ℕ} {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    Convex.IsStarBody (lpConstraintSet d p b) where
  isCompact := isCompact_lpConstraintSet hp hb.le
  starConvex := starConvex_zero_lpConstraintSet hp b
  zero_mem_interior := zero_mem_interior_lpConstraintSet hp hb
  continuous_radialFun := by
    have hu_ne : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, u.1 ≠ 0 := fun u h0 ↦ by
      have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      simp [h0] at h1
    have hfun : (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        Convex.radialFun (lpConstraintSet d p b) u.1) =
        fun u ↦ (b / lpQuasiNormPow p u.1) ^ (1 / p) :=
      funext fun u ↦ radialFun_lpConstraintSet hp hb.le (hu_ne u)
    rw [hfun]
    have hcont_denom : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        lpQuasiNormPow p u.1) :=
      (continuous_lpQuasiNormPow hp.le).comp continuous_subtype_val
    have hcont_div : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        b / lpQuasiNormPow p u.1) :=
      continuous_const.div hcont_denom fun u ↦
        (lpQuasiNormPow_pos_of_ne_zero p (hu_ne u)).ne'
    exact (Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).comp hcont_div

/-- Instantiation of `hopSlitHomeomorph2D` on the planar $\ell_p$-quasinorm benchmark
`lpConstraintSet 2 p b` (`0 < p`, `0 < b`, including non-convex `0 < p < 1`). -/
noncomputable def lpSlitHomeomorph2D {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    Ioo (0 : ℝ) 1 × Ioo (0 : ℝ) (2 * Real.pi) ≃ₜ
      {y : EuclideanSpace ℝ (Fin 2) //
        y ∈ interior (lpConstraintSet 2 p b) ∧
          ¬ ∃ t : ℝ, 0 ≤ t ∧ y = 0 + t • unitDir2D 0} :=
  hopSlitHomeomorph2D (y₀ := 0) (by simpa using isStarBody_lpConstraintSet hp hb)

/-- Instantiation of `sphericalHopHomeomorph` on the $d$-dimensional $\ell_p$-quasinorm benchmark
`lpConstraintSet d p b` (`0 < p`, `0 < b`, including non-convex `0 < p < 1`). -/
noncomputable def lpSphericalHopHomeomorph {d : ℕ} {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    Ioo (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ
      {y : EuclideanSpace ℝ (Fin d) // y ∈ interior (lpConstraintSet d p b) ∧ y ≠ 0} :=
  sphericalHopHomeomorph (starConvex_zero_lpConstraintSet hp b)
    (zero_mem_interior_lpConstraintSet hp hb)
    (continuous_boundaryAngle_of_isStarBody
      (y₀ := 0) (by simpa using isStarBody_lpConstraintSet hp hb))

/-- Explicit non-convexity of the benchmark $\ell_{1/2}$ unit quasinorm ball in $\mathbb{R}^2$:
the standard basis vectors $e_0 = (1, 0)$ and $e_1 = (0, 1)$ lie in `lpConstraintSet 2 (1 / 2) 1`,
whereas their midpoint $(1/2, 1/2)$ has $\ell_{1/2}$-quasinorm power $\sqrt{2} > 1$. -/
theorem not_convex_lpConstraintSet_half :
    ¬ Convex ℝ (lpConstraintSet 2 (1 / 2) 1) := by
  intro hconv
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀ : e₀ ∈ lpConstraintSet 2 (1 / 2) 1 := by
    rw [mem_lpConstraintSet_iff, lpQuasiNormPow_apply, Fin.sum_univ_two]
    simp [e₀]
  have he₁ : e₁ ∈ lpConstraintSet 2 (1 / 2) 1 := by
    rw [mem_lpConstraintSet_iff, lpQuasiNormPow_apply, Fin.sum_univ_two]
    simp [e₁]
  have hmid : (1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁ ∈ lpConstraintSet 2 (1 / 2) 1 :=
    hconv he₀ he₁ (by norm_num) (by norm_num) (by norm_num)
  rw [mem_lpConstraintSet_iff, lpQuasiNormPow_apply, Fin.sum_univ_two] at hmid
  have hc0 : ((1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁) 0 = 1 / 2 := by simp [e₀, e₁]
  have hc1 : ((1 / 2 : ℝ) • e₀ + (1 / 2 : ℝ) • e₁) 1 = 1 / 2 := by simp [e₀, e₁]
  rw [hc0, hc1, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ← Real.sqrt_eq_rpow] at hmid
  have hsq : Real.sqrt (1 / 2) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt (1 / 2) := Real.sqrt_nonneg _
  nlinarith

/-- Bundled benchmark witness: `lpConstraintSet 2 (1 / 2) 1` is closed, contains `0` in its
interior, satisfies `Convex.IsStarBody` and `IsStarConvexSet`, yet is strictly non-convex. -/
theorem starConvex_not_convex_lpConstraintSet_half :
    IsClosed (lpConstraintSet 2 (1 / 2) 1) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (lpConstraintSet 2 (1 / 2) 1) ∧
      Convex.IsStarBody (lpConstraintSet 2 (1 / 2) 1) ∧
      IsStarConvexSet (lpConstraintSet 2 (1 / 2) 1) ∧
      ¬ Convex ℝ (lpConstraintSet 2 (1 / 2) 1) :=
  ⟨isClosed_lpConstraintSet (by norm_num) 1,
    zero_mem_interior_lpConstraintSet (by norm_num) zero_lt_one,
    isStarBody_lpConstraintSet (by norm_num) zero_lt_one,
    isStarConvexSet_lpConstraintSet (by norm_num) zero_le_one,
    not_convex_lpConstraintSet_half⟩

end LpBenchmark

/-! ### Polyhedral and Semi-Unbounded Linear Constraint Sets -/

section LinearBenchmarks

/-- Positive definiteness of $\mathbf{Q} = \mathbf{A}^T \mathbf{A} + \mathbf{I}$ for any real
matrix $\mathbf{A}$. -/
theorem posDef_transpose_mul_self_add_one {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix.PosDef (Aᵀ * A + 1) := by
  have hpsd : (Aᵀ * A).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self A
  exact Matrix.PosDef.posSemidef_add hpsd Matrix.PosDef.one

/-- Positive semidefiniteness of $\mathbf{Q} = \mathbf{A}^T \mathbf{A} + \mathbf{I}$. -/
theorem posSemidef_transpose_mul_self_add_one {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) :
    Matrix.PosSemidef (Aᵀ * A + 1) :=
  (posDef_transpose_mul_self_add_one A).posSemidef

/-- Sinusoidal quadratic programming benchmark objective
$\frac{1}{2} \mathbf{y}^T \mathbf{Q} \mathbf{y} + \sum_i p_i \sin(\beta y_i)$. -/
noncomputable def sinusoidalQPObj {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (β : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * dotProduct y.ofLp (Q *ᵥ y.ofLp) + ∑ i : Fin d, p i * Real.sin (β * y i)

/-- Definitional unfolding of `sinusoidalQPObj`. -/
theorem sinusoidalQPObj_def {d : ℕ} :
    sinusoidalQPObj (d := d) = fun Q p β y ↦
      (1 / 2 : ℝ) * dotProduct y.ofLp (Q *ᵥ y.ofLp) + ∑ i : Fin d, p i * Real.sin (β * y i) :=
  (rfl)

/-- Evaluation formula for `sinusoidalQPObj`. -/
@[simp, grind =]
theorem sinusoidalQPObj_apply {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d)) (β : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    sinusoidalQPObj Q p β y =
      (1 / 2 : ℝ) * dotProduct y.ofLp (Q *ᵥ y.ofLp) + ∑ i : Fin d, p i * Real.sin (β * y i) :=
  (rfl)

/-- Polyhedral linear inequality constraint set $\{\mathbf{y} \in \mathbb{R}^d \mid \forall i,
\sum_j A_{ij} y_j \le b_i\}$. -/
def linearConstraintSet {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ i : Fin m, ∑ j : Fin d, A i j * y j ≤ b i}

/-- Definitional unfolding of `linearConstraintSet`. -/
theorem linearConstraintSet_def {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    linearConstraintSet A b = {y | ∀ i : Fin m, ∑ j : Fin d, A i j * y j ≤ b i} :=
  (rfl)

/-- Membership characterization for `linearConstraintSet`. -/
@[simp, grind =]
theorem mem_linearConstraintSet_iff {m d : ℕ} {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ linearConstraintSet A b ↔ ∀ i : Fin m, ∑ j : Fin d, A i j * y j ≤ b i :=
  Iff.rfl

/-- Every polyhedral constraint set `linearConstraintSet A b` is closed. -/
theorem isClosed_linearConstraintSet {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    IsClosed (linearConstraintSet A b) := by
  have heq : linearConstraintSet A b =
      ⋂ i : Fin m, {y : EuclideanSpace ℝ (Fin d) | ∑ j : Fin d, A i j * y j ≤ b i} := by
    ext y
    simp [mem_linearConstraintSet_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le
    (continuous_sum_fin fun j ↦ continuous_const.mul (PiLp.continuous_apply 2 _ j))
    continuous_const

/-- Every polyhedral constraint set `linearConstraintSet A b` is convex. -/
theorem convex_linearConstraintSet {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (linearConstraintSet A b) := by
  intro x hx y hy a c ha hc hac
  rw [mem_linearConstraintSet_iff] at hx hy ⊢
  intro i
  have hlin : (∑ j : Fin d, A i j * (a • x + c • y) j) =
      a * (∑ j : Fin d, A i j * x j) + c * (∑ j : Fin d, A i j * y j) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hlin]
  calc a * (∑ j : Fin d, A i j * x j) + c * (∑ j : Fin d, A i j * y j)
      ≤ a * b i + c * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hc)
    _ = (a + c) * b i := by ring
    _ = b i := by rw [hac, one_mul]

/-- When `b` has nonnegative entries, `0 ∈ linearConstraintSet A b` and the set satisfies
`IsStarConvexSet`. -/
theorem isStarConvexSet_linearConstraintSet {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    {b : Fin m → ℝ} (hb : ∀ i, 0 ≤ b i) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ linearConstraintSet A b ∧
      IsStarConvexSet (linearConstraintSet A b) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ linearConstraintSet A b := by
    rw [mem_linearConstraintSet_iff]
    intro i
    simp [hb i]
  exact ⟨h0, isStarConvexSet_of_convex ⟨0, h0⟩ (convex_linearConstraintSet A b)⟩

/-- When `b` has strictly positive entries (`∀ i, 0 < b i`), the origin lies strictly in
`interior (linearConstraintSet A b)`. -/
theorem zero_mem_interior_linearConstraintSet {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    {b : Fin m → ℝ} (hb : ∀ i, 0 < b i) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (linearConstraintSet A b) := by
  let U : Set (EuclideanSpace ℝ (Fin d)) :=
    ⋂ i : Fin m, {y | ∑ j : Fin d, A i j * y j < b i}
  have hopen : IsOpen U := isOpen_iInter_of_finite fun i ↦
    isOpen_lt (continuous_sum_fin fun j ↦
      continuous_const.mul (PiLp.continuous_apply 2 _ j)) continuous_const
  have hsub : U ⊆ linearConstraintSet A b := by
    intro y hy
    rw [mem_iInter] at hy
    exact mem_linearConstraintSet_iff.mpr fun i ↦ le_of_lt (hy i)
  refine interior_maximal hsub hopen ?_
  rw [mem_iInter]
  intro i
  change (∑ j : Fin d, A i j * (0 : EuclideanSpace ℝ (Fin d)) j) < b i
  simp [hb i]

private lemma interior_unitUpperOrthant :
    interior (linearConstraintSet (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1)) =
      {y : EuclideanSpace ℝ (Fin 2) | y 0 < 1 ∧ y 1 < 1} := by
  have hmem : ∀ y : EuclideanSpace ℝ (Fin 2),
      y ∈ linearConstraintSet (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) ↔
        y 0 ≤ 1 ∧ y 1 ≤ 1 := by
    intro y
    rw [mem_linearConstraintSet_iff, Fin.forall_fin_two]
    simp [Fin.sum_univ_two]
  apply Subset.antisymm
  · intro y hy
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (ε / 2)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (ε / 2)
    have he₀_ball : y + e₀ ∈ ball y ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
        Real.norm_of_nonneg (half_pos hε_pos).le]
      exact half_lt_self hε_pos
    have he₁_ball : y + e₁ ∈ ball y ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
        Real.norm_of_nonneg (half_pos hε_pos).le]
      exact half_lt_self hε_pos
    have hy₀ := (hmem (y + e₀)).mp (interior_subset (hball he₀_ball))
    have hy₁ := (hmem (y + e₁)).mp (interior_subset (hball he₁_ball))
    simp only [e₀, e₁, PiLp.add_apply, PiLp.single_apply] at hy₀ hy₁
    norm_num at hy₀ hy₁
    exact ⟨by linarith [hy₀.1], by linarith [hy₁.2]⟩
  · refine interior_maximal (fun y hy ↦ (hmem y).mpr ⟨hy.1.le, hy.2.le⟩) ?_
    exact (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const)

/-- **Callback-free spherical HoP homeomorphism for polyhedral / semi-unbounded linear constraint
sets**: whenever `∀ i, 0 < b i`, `(zrBar, u) ↦ sphericalHopMap` is a homeomorphism from
`Ioo 0 1 × sphere 0 1` onto `{y : ℝ^d // y ∈ interior (linearConstraintSet A b) ∧ y ≠ 0}`,
regardless of whether `linearConstraintSet A b` is bounded or semi-unbounded. -/
noncomputable def linearSphericalHopHomeomorph {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℝ)
    {b : Fin m → ℝ} (hb : ∀ i, 0 < b i) :
    Ioo (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ≃ₜ
      {y : EuclideanSpace ℝ (Fin d) // y ∈ interior (linearConstraintSet A b) ∧ y ≠ 0} :=
  sphericalHopHomeomorphOfConvex (convex_linearConstraintSet A b)
    (zero_mem_interior_linearConstraintSet A hb)

/-- Concrete spherical HoP homeomorphism on the 2-D semi-unbounded orthant
`{y ∈ ℝ² | y₀ ≤ 1 ∧ y₁ ≤ 1}`, where both bounded rays (`rayExitDist = 1`, `boundaryAngle = π / 4`)
and unbounded interior rays (`boundaryAngle = π / 2`) coexist continuously. -/
noncomputable def semiUnbounded_unitUpperOrthant_homeomorph :
    Ioo (0 : ℝ) 1 × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      {y : EuclideanSpace ℝ (Fin 2) //
        y ∈ interior (linearConstraintSet (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1)) ∧ y ≠ 0} :=
  linearSphericalHopHomeomorph (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ zero_lt_one)

/-- Explicit semi-unbounded linear benchmark witness (`A = 1`, `b = (1, 1)` on `ℝ²`):
`0` lies in the interior, `u ↦ boundaryAngle C 0 u.1` is continuous on `sphere 0 1`, the negative
diagonal ray `(-1, -1)` stays inside the interior for all `t ≥ 0` (`boundaryAngle = π / 2`), and
the positive axis ray `(1, 0)` is bounded above with finite exit distance `rayExitDist = 1`
(`boundaryAngle = π / 4`). -/
theorem semiUnbounded_linearConstraintSet_witness :
    let C := linearConstraintSet (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1)
    let vNeg : EuclideanSpace ℝ (Fin 2) :=
      -EuclideanSpace.single 0 (1 : ℝ) - EuclideanSpace.single 1 (1 : ℝ)
    let vPos : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior C ∧
      IsStarConvexSet C ∧
      Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ boundaryAngle C 0 u.1) ∧
      (∀ t : ℝ, 0 ≤ t → (0 : EuclideanSpace ℝ (Fin 2)) + t • vNeg ∈ interior C) ∧
      ¬ BddAbove {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) + t • vNeg ∈ interior C} ∧
      boundaryAngle C 0 vNeg = Real.pi / 2 ∧
      BddAbove {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) + t • vPos ∈ interior C} ∧
      rayExitDist C 0 vPos = 1 ∧
      boundaryAngle C 0 vPos = Real.pi / 4 := by
  intro C vNeg vPos
  have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior C :=
    zero_mem_interior_linearConstraintSet _ (fun _ ↦ zero_lt_one)
  have hstar : IsStarConvexSet C :=
    (isStarConvexSet_linearConstraintSet _ (fun _ ↦ zero_le_one)).2
  have hcont :
      Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ boundaryAngle C 0 u.1) :=
    continuous_boundaryAngle_of_convex (convex_linearConstraintSet _ _) h0_int
  have hvNeg_ray : ∀ t : ℝ, 0 ≤ t → (0 : EuclideanSpace ℝ (Fin 2)) + t • vNeg ∈ interior C := by
    intro t ht
    rw [show interior C = {y : EuclideanSpace ℝ (Fin 2) | y 0 < 1 ∧ y 1 < 1} from
      interior_unitUpperOrthant]
    simp only [vNeg, zero_add, mem_ofPred_eq, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.single_apply, smul_eq_mul]
    norm_num
    linarith
  have hvNeg_unbdd :
      ¬ BddAbove {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) + t • vNeg ∈ interior C} := by
    rintro ⟨M, hM⟩
    let t : ℝ := max 0 M + 1
    have ht_nonneg : 0 ≤ t := by positivity
    have ht_le : t ≤ M := hM ⟨ht_nonneg, hvNeg_ray t ht_nonneg⟩
    have : M < t := lt_of_le_of_lt (le_max_right 0 M) (lt_add_one _)
    linarith
  have hset_pos :
      {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) + t • vPos ∈ interior C} =
        Ico (0 : ℝ) 1 := by
    ext t
    rw [show interior C = {y : EuclideanSpace ℝ (Fin 2) | y 0 < 1 ∧ y 1 < 1} from
      interior_unitUpperOrthant]
    simp [vPos]
  have hbdd_pos :
      BddAbove {t : ℝ | 0 ≤ t ∧ (0 : EuclideanSpace ℝ (Fin 2)) + t • vPos ∈ interior C} := by
    rw [hset_pos]
    exact bddAbove_Ico
  have hray_pos : rayExitDist C 0 vPos = 1 := by
    rw [rayExitDist_def, hset_pos]
    exact csSup_Ico zero_lt_one
  refine ⟨h0_int, hstar, hcont, hvNeg_ray, hvNeg_unbdd,
    boundaryAngle_of_not_bddAbove hvNeg_unbdd, hbdd_pos, hray_pos, ?_⟩
  rw [boundaryAngle_of_bddAbove hbdd_pos, hray_pos, Real.arctan_one]

end LinearBenchmarks

/-! ### QoS-MISO WSR Complex-to-Real Block-Quadratic Reformulation -/

section QoSMISO

/-- Rank-one Hermitian outer product matrix $\mathbf{v}\mathbf{v}^H$ on $\mathbb{C}^M$. -/
def rankOneBeamMat {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun a b ↦ v a * star (v b)

/-- Definitional unfolding of `rankOneBeamMat`. -/
theorem rankOneBeamMat_def {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) :
    rankOneBeamMat v = Matrix.of fun a b ↦ v a * star (v b) :=
  (rfl)

/-- Entrywise evaluation of `rankOneBeamMat`. -/
@[simp, grind =]
theorem rankOneBeamMat_apply {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) (a b : Fin M) :
    rankOneBeamMat v a b = v a * star (v b) :=
  (rfl)

/-- Trace identity $\mathrm{Tr}(\mathbf{v}\mathbf{v}^H) = \|\mathbf{v}\|_2^2$. -/
theorem rankOneBeamMat_trace {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) :
    (rankOneBeamMat v).trace = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.diag_apply, rankOneBeamMat_apply, Complex.star_def, Complex.mul_conj']
  norm_cast

/-- Rank-one Hermitian quadratic form identity
$\mathbf{w}_j^H (\mathbf{h}_k \mathbf{h}_k^H) \mathbf{w}_j = |\langle \mathbf{h}_k, \mathbf{w}_j
\rangle_{\mathbb{C}}|^2$. -/
theorem quadForm_rankOneBeamMat {M : ℕ} (hk wj : EuclideanSpace ℂ (Fin M)) :
    star wj.ofLp ⬝ᵥ (rankOneBeamMat hk *ᵥ wj.ofLp) = ((‖⟪hk, wj⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  have hinner : ⟪hk, wj⟫_ℂ = ∑ b : Fin M, star (hk b) * wj b := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [RCLike.inner_apply', Complex.star_def]
  have hconj : star ⟪hk, wj⟫_ℂ = ∑ a : Fin M, star (wj a) * hk a := by
    rw [hinner, star_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [mul_comm]
  have hprod : star ⟪hk, wj⟫_ℂ * ⟪hk, wj⟫_ℂ = ((‖⟪hk, wj⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj']
    norm_cast
  calc star wj.ofLp ⬝ᵥ (rankOneBeamMat hk *ᵥ wj.ofLp)
      = ∑ a : Fin M, star (wj a) * ∑ b : Fin M, (hk a * star (hk b)) * wj b := by
          simp only [dotProduct, mulVec, rankOneBeamMat_apply, Pi.star_apply]
    _ = ∑ a : Fin M, (star (wj a) * hk a) * ∑ b : Fin M, star (hk b) * wj b := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          ring
    _ = (∑ a : Fin M, star (wj a) * hk a) * (∑ b : Fin M, star (hk b) * wj b) := by
          rw [← Finset.sum_mul]
    _ = ((‖⟪hk, wj⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by rw [← hconj, ← hinner, hprod]

/-- Downlink signal-to-interference-plus-noise ratio (SINR) for user `k` in a `U`-user,
`M`-antenna MISO broadcast channel. -/
noncomputable def misoSINR {U M : ℕ} (h w : Fin U → EuclideanSpace ℂ (Fin M))
    (σSq : Fin U → ℝ) (k : Fin U) : ℝ :=
  ‖⟪h k, w k⟫_ℂ‖ ^ 2 / ((∑ j ∈ Finset.univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2) + σSq k)

/-- Definitional unfolding of `misoSINR`. -/
theorem misoSINR_def {U M : ℕ} :
    misoSINR (U := U) (M := M) = fun h w σSq k ↦
      ‖⟪h k, w k⟫_ℂ‖ ^ 2 / ((∑ j ∈ Finset.univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2) + σSq k) :=
  (rfl)

/-- Evaluation formula for `misoSINR`. -/
@[simp, grind =]
theorem misoSINR_apply {U M : ℕ} (h w : Fin U → EuclideanSpace ℂ (Fin M))
    (σSq : Fin U → ℝ) (k : Fin U) :
    misoSINR h w σSq k =
      ‖⟪h k, w k⟫_ℂ‖ ^ 2 / ((∑ j ∈ Finset.univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2) + σSq k) :=
  (rfl)

/-- Converted SINR threshold $\omega = 2^\delta - 1$ associated with QoS rate requirement
$\delta$. -/
noncomputable def misoQoSThreshold (δ : ℝ) : ℝ :=
  (2 : ℝ) ^ δ - 1

/-- Definitional unfolding of `misoQoSThreshold`. -/
theorem misoQoSThreshold_def :
    misoQoSThreshold = fun δ ↦ (2 : ℝ) ^ δ - 1 :=
  (rfl)

/-- Evaluation formula for `misoQoSThreshold`. -/
@[simp, grind =]
theorem misoQoSThreshold_apply (δ : ℝ) :
    misoQoSThreshold δ = (2 : ℝ) ^ δ - 1 :=
  (rfl)

/-- Weighted sum rate (WSR) objective $\sum_{k=1}^U \alpha_k \log_2(1 + \mathrm{SINR}_k)$. -/
noncomputable def misoWSRObjective {U M : ℕ} (α : Fin U → ℝ)
    (h w : Fin U → EuclideanSpace ℂ (Fin M)) (σSq : Fin U → ℝ) : ℝ :=
  ∑ k : Fin U, α k * Real.logb 2 (1 + misoSINR h w σSq k)

/-- Definitional unfolding of `misoWSRObjective`. -/
theorem misoWSRObjective_def {U M : ℕ} :
    misoWSRObjective (U := U) (M := M) = fun α h w σSq ↦
      ∑ k : Fin U, α k * Real.logb 2 (1 + misoSINR h w σSq k) :=
  (rfl)

/-- Evaluation formula for `misoWSRObjective`. -/
@[simp, grind =]
theorem misoWSRObjective_apply {U M : ℕ} (α : Fin U → ℝ)
    (h w : Fin U → EuclideanSpace ℂ (Fin M)) (σSq : Fin U → ℝ) :
    misoWSRObjective α h w σSq =
      ∑ k : Fin U, α k * Real.logb 2 (1 + misoSINR h w σSq k) :=
  (rfl)

/-- Original complex-domain QoS-MISO feasibility predicate combining per-user QoS rate constraints
and the total transmit plus circuit power budget. -/
def misoFeasible {U M : ℕ} (h w : Fin U → EuclideanSpace ℂ (Fin M))
    (σSq δ : Fin U → ℝ) (Pmax Pc : ℝ) : Prop :=
  (∀ k : Fin U, δ k ≤ Real.logb 2 (1 + misoSINR h w σSq k)) ∧
    (∑ k : Fin U, ‖w k‖ ^ 2) + Pc ≤ Pmax

/-- Definitional unfolding of `misoFeasible`. -/
theorem misoFeasible_def {U M : ℕ} (h w : Fin U → EuclideanSpace ℂ (Fin M))
    (σSq δ : Fin U → ℝ) (Pmax Pc : ℝ) :
    misoFeasible h w σSq δ Pmax Pc =
      ((∀ k : Fin U, δ k ≤ Real.logb 2 (1 + misoSINR h w σSq k)) ∧
        (∑ k : Fin U, ‖w k‖ ^ 2) + Pc ≤ Pmax) :=
  (rfl)

/-- Strict positivity of user `k`'s interference-plus-noise denominator when `0 < σSq k`. -/
theorem misoDenom_pos {U M : ℕ} (h w : Fin U → EuclideanSpace ℂ (Fin M))
    {σSq : Fin U → ℝ} {k : Fin U} (hσ : 0 < σSq k) :
    0 < (∑ j ∈ Finset.univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2) + σSq k :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hσ

/-- Nonnegativity of `misoSINR h w σSq k` when `0 < σSq k`. -/
theorem misoSINR_nonneg {U M : ℕ} (h w : Fin U → EuclideanSpace ℂ (Fin M))
    {σSq : Fin U → ℝ} {k : Fin U} (hσ : 0 < σSq k) :
    0 ≤ misoSINR h w σSq k := by
  rw [misoSINR_apply]
  exact div_nonneg (sq_nonneg _) (misoDenom_pos h w hσ).le

/-- Logarithmic QoS constraint $\log_2(1 + \mathrm{SINR}_k) \ge \delta_k$ is equivalent to
$\mathrm{SINR}_k \ge \omega_k = 2^{\delta_k} - 1$ whenever $\sigma_k^2 > 0$. -/
theorem misoQoS_iff_sinr_ge {U M : ℕ} (h w : Fin U → EuclideanSpace ℂ (Fin M))
    {σSq : Fin U → ℝ} {k : Fin U} (hσ : 0 < σSq k) (δk : ℝ) :
    δk ≤ Real.logb 2 (1 + misoSINR h w σSq k) ↔
      misoQoSThreshold δk ≤ misoSINR h w σSq k := by
  have h1pos : 0 < 1 + misoSINR h w σSq k := by
    linarith [misoSINR_nonneg h w hσ]
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) h1pos, misoQoSThreshold_apply]
  constructor <;> intro hle <;> linarith

/-- Fractional SINR threshold $\mathrm{SINR}_k \ge \omega_k$ is equivalent to the difference-of-
squares inequality $|\langle \mathbf{h}_k, \mathbf{w}_k \rangle_{\mathbb{C}}|^2 - \omega_k
\sum_{j \ne k} |\langle \mathbf{h}_k, \mathbf{w}_j \rangle_{\mathbb{C}}|^2 \ge \omega_k
\sigma_k^2$ whenever $\sigma_k^2 > 0$. -/
theorem misoQoS_iff_linearized_sinr {U M : ℕ} (h w : Fin U → EuclideanSpace ℂ (Fin M))
    {σSq : Fin U → ℝ} {k : Fin U} (hσ : 0 < σSq k) (δk : ℝ) :
    δk ≤ Real.logb 2 (1 + misoSINR h w σSq k) ↔
      misoQoSThreshold δk * σSq k ≤
        ‖⟪h k, w k⟫_ℂ‖ ^ 2 -
          misoQoSThreshold δk * ∑ j ∈ Finset.univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2 := by
  rw [misoQoS_iff_sinr_ge h w hσ δk, misoSINR_apply, le_div_iff₀ (misoDenom_pos h w hσ)]
  constructor <;> intro hle <;> linarith

/-- Real-imaginary splicing $\tilde{\mathbf{v}} = [\Re(\mathbf{v})^T, \Im(\mathbf{v})^T]^T$ of a
complex vector $\mathbf{v} \in \mathbb{C}^M$. -/
def realifyVec {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) : Fin M ⊕ Fin M → ℝ :=
  Sum.elim (fun a ↦ (v a).re) (fun a ↦ (v a).im)

/-- Definitional unfolding of `realifyVec`. -/
theorem realifyVec_def {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) :
    realifyVec v = Sum.elim (fun a ↦ (v a).re) (fun a ↦ (v a).im) :=
  (rfl)

/-- Evaluation of `realifyVec` on the real block. -/
@[simp, grind =]
theorem realifyVec_inl {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) (a : Fin M) :
    realifyVec v (Sum.inl a) = (v a).re :=
  (rfl)

/-- Evaluation of `realifyVec` on the imaginary block. -/
@[simp, grind =]
theorem realifyVec_inr {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) (a : Fin M) :
    realifyVec v (Sum.inr a) = (v a).im :=
  (rfl)

/-- Euclidean norm preservation under real-imaginary splicing:
$\tilde{\mathbf{v}}^T \tilde{\mathbf{v}} = \|\mathbf{v}\|_2^2$. -/
theorem dotProduct_realifyVec_self {M : ℕ} (v : EuclideanSpace ℂ (Fin M)) :
    dotProduct (realifyVec v) (realifyVec v) = ‖v‖ ^ 2 := by
  rw [dotProduct, Fintype.sum_sum_type, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [realifyVec_inl, realifyVec_inr, Complex.sq_norm, Complex.normSq_apply]

/-- Real $2M \times 2M$ spliced channel matrix
$\tilde{\mathbf{H}}_k = \begin{bmatrix} \Re(\mathbf{h}_k \mathbf{h}_k^H) &
-\Im(\mathbf{h}_k \mathbf{h}_k^H) \\ \Im(\mathbf{h}_k \mathbf{h}_k^H) &
\Re(\mathbf{h}_k \mathbf{h}_k^H) \end{bmatrix}$. -/
def realifyChannelRankOne {M : ℕ} (hk : EuclideanSpace ℂ (Fin M)) :
    Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun a b ↦ (hk a * star (hk b)).re)
    (-(Matrix.of fun a b ↦ (hk a * star (hk b)).im))
    (Matrix.of fun a b ↦ (hk a * star (hk b)).im)
    (Matrix.of fun a b ↦ (hk a * star (hk b)).re)

/-- Definitional unfolding of `realifyChannelRankOne`. -/
theorem realifyChannelRankOne_def {M : ℕ} (hk : EuclideanSpace ℂ (Fin M)) :
    realifyChannelRankOne hk =
      Matrix.fromBlocks
        (Matrix.of fun a b ↦ (hk a * star (hk b)).re)
        (-(Matrix.of fun a b ↦ (hk a * star (hk b)).im))
        (Matrix.of fun a b ↦ (hk a * star (hk b)).im)
        (Matrix.of fun a b ↦ (hk a * star (hk b)).re) :=
  (rfl)

/-- Symmetry of the spliced channel matrix $\tilde{\mathbf{H}}_k$: since
$\Re(\mathbf{h}_k \mathbf{h}_k^H)$ is symmetric and $\Im(\mathbf{h}_k \mathbf{h}_k^H)$ is
skew-symmetric, $\tilde{\mathbf{H}}_k^T = \tilde{\mathbf{H}}_k$. -/
theorem isSymm_realifyChannelRankOne {M : ℕ} (hk : EuclideanSpace ℂ (Fin M)) :
    (realifyChannelRankOne hk).IsSymm := by
  rw [Matrix.IsSymm, realifyChannelRankOne_def, Matrix.fromBlocks_transpose,
    Matrix.transpose_neg, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a b <;> simp <;> ring

/-- Exact complex-to-real quadratic identity: for any channel vector
$\mathbf{h}_k \in \mathbb{C}^M$ and beamformer $\mathbf{w}_j \in \mathbb{C}^M$,
$\tilde{\mathbf{w}}_j^T \tilde{\mathbf{H}}_k \tilde{\mathbf{w}}_j =
|\langle \mathbf{h}_k, \mathbf{w}_j \rangle_{\mathbb{C}}|^2$. -/
theorem dotProduct_realifyChannelRankOne {M : ℕ} (hk wj : EuclideanSpace ℂ (Fin M)) :
    dotProduct (realifyVec wj) (realifyChannelRankOne hk *ᵥ realifyVec wj) =
      ‖⟪hk, wj⟫_ℂ‖ ^ 2 := by
  let a : Fin M → ℝ := fun i ↦ (hk i).re
  let b : Fin M → ℝ := fun i ↦ (hk i).im
  let u : Fin M → ℝ := fun i ↦ (wj i).re
  let v : Fin M → ℝ := fun i ↦ (wj i).im
  let AU : ℝ := ∑ i : Fin M, a i * u i
  let BU : ℝ := ∑ i : Fin M, b i * u i
  let AV : ℝ := ∑ i : Fin M, a i * v i
  let BV : ℝ := ∑ i : Fin M, b i * v i
  have hinner_re : (⟪hk, wj⟫_ℂ).re = AU + BV := by
    rw [PiLp.inner_apply, Complex.re_sum]
    simp only [AU, BV, a, b, u, v, ← Finset.sum_add_distrib, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
    ring
  have hinner_im : (⟪hk, wj⟫_ℂ).im = AV - BU := by
    rw [PiLp.inner_apply, Complex.im_sum]
    simp only [AV, BU, a, b, u, v, ← Finset.sum_sub_distrib, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
    ring
  have hrhs : ‖⟪hk, wj⟫_ℂ‖ ^ 2 = (AU + BV) ^ 2 + (AV - BU) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hinner_re, hinner_im]
    ring
  let R : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ (hk i * star (hk j)).re
  let J : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ (hk i * star (hk j)).im
  have hprod_sum : ∀ f g : Fin M → ℝ,
      (∑ i : Fin M, f i) * (∑ j : Fin M, g j) = ∑ i : Fin M, ∑ j : Fin M, f i * g j := by
    intro f g
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hR_quad : ∀ x : Fin M → ℝ,
      dotProduct x (R *ᵥ x) = (∑ i : Fin M, a i * x i) ^ 2 + (∑ i : Fin M, b i * x i) ^ 2 := by
    intro x
    have hRij : ∀ i j : Fin M, R i j = a i * a j + b i * b j := fun i j ↦ by
      simp only [R, a, b, of_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [sq, sq, hprod_sum, hprod_sum, ← Finset.sum_add_distrib]
    simp only [dotProduct, mulVec, hRij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hJ_quad : ∀ x y : Fin M → ℝ,
      dotProduct x (J *ᵥ y) =
        (∑ i : Fin M, b i * x i) * (∑ j : Fin M, a j * y j) -
          (∑ i : Fin M, a i * x i) * (∑ j : Fin M, b j * y j) := by
    intro x y
    have hJij : ∀ i j : Fin M, J i j = b i * a j - a i * b j := fun i j ↦ by
      simp only [J, a, b, of_apply, Complex.star_def, Complex.mul_im, Complex.conj_re,
        Complex.conj_im]
      ring
    rw [hprod_sum, hprod_sum, ← Finset.sum_sub_distrib]
    simp only [dotProduct, mulVec, hJij, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [realifyChannelRankOne_def, realifyVec_def, Matrix.fromBlocks_mulVec]
  change dotProduct (Sum.elim u v)
    (Sum.elim (R *ᵥ u + (-J) *ᵥ v) (J *ᵥ u + R *ᵥ v)) = ‖⟪hk, wj⟫_ℂ‖ ^ 2
  have hsum : dotProduct (Sum.elim u v)
      (Sum.elim (R *ᵥ u + (-J) *ᵥ v) (J *ᵥ u + R *ᵥ v)) =
      dotProduct u (R *ᵥ u) - dotProduct u (J *ᵥ v) +
        dotProduct v (J *ᵥ u) + dotProduct v (R *ᵥ v) := by
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.add_apply,
      Matrix.neg_mulVec, Pi.neg_apply, mul_add, mul_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib]
    ring
  rw [hsum, hR_quad u, hJ_quad u v, hJ_quad v u, hR_quad v, hrhs]
  dsimp only [AU, BU, AV, BV]
  ring

/-- Multi-user block weight $f_j(\omega_k) = 1$ for $j = k$ and $-\omega_k$ for $j \ne k$. -/
def misoBlockWeight {U : ℕ} (ωk : ℝ) (k j : Fin U) : ℝ :=
  if j = k then 1 else -ωk

/-- Definitional unfolding of `misoBlockWeight`. -/
theorem misoBlockWeight_def {U : ℕ} (ωk : ℝ) (k j : Fin U) :
    misoBlockWeight ωk k j = if j = k then 1 else -ωk :=
  (rfl)

/-- Evaluation formula for `misoBlockWeight`. -/
@[simp, grind =]
theorem misoBlockWeight_apply {U : ℕ} (ωk : ℝ) (k j : Fin U) :
    misoBlockWeight ωk k j = if j = k then 1 else -ωk :=
  (rfl)

/-- Spliced multi-user real beamformer vector $\bar{\mathbf{w}} \in \mathbb{R}^{2MU}$ stacking
$\tilde{\mathbf{w}}_1, \dots, \tilde{\mathbf{w}}_U$. -/
def barW {U M : ℕ} (w : Fin U → EuclideanSpace ℂ (Fin M)) :
    (Fin M ⊕ Fin M) × Fin U → ℝ :=
  fun p ↦ realifyVec (w p.2) p.1

/-- Definitional unfolding of `barW`. -/
theorem barW_def {U M : ℕ} (w : Fin U → EuclideanSpace ℂ (Fin M)) :
    barW w = fun p ↦ realifyVec (w p.2) p.1 :=
  (rfl)

/-- Entrywise evaluation of `barW`. -/
@[simp, grind =]
theorem barW_apply {U M : ℕ} (w : Fin U → EuclideanSpace ℂ (Fin M))
    (p : (Fin M ⊕ Fin M) × Fin U) :
    barW w p = realifyVec (w p.2) p.1 :=
  (rfl)

/-- Multi-user block-diagonal real channel matrix $\bar{\mathbf{H}}_k =
\mathrm{diag}(f_1(\omega_k)\tilde{\mathbf{H}}_k, \dots, f_U(\omega_k)\tilde{\mathbf{H}}_k)$. -/
def barH {U M : ℕ} (h : Fin U → EuclideanSpace ℂ (Fin M)) (ωk : ℝ) (k : Fin U) :
    Matrix ((Fin M ⊕ Fin M) × Fin U) ((Fin M ⊕ Fin M) × Fin U) ℝ :=
  Matrix.blockDiagonal fun j : Fin U ↦ misoBlockWeight ωk k j • realifyChannelRankOne (h k)

/-- Definitional unfolding of `barH`. -/
theorem barH_def {U M : ℕ} (h : Fin U → EuclideanSpace ℂ (Fin M)) (ωk : ℝ) (k : Fin U) :
    barH h ωk k =
      Matrix.blockDiagonal fun j : Fin U ↦
        misoBlockWeight ωk k j • realifyChannelRankOne (h k) :=
  (rfl)

/-- Symmetry of each multi-user block-diagonal matrix $\bar{\mathbf{H}}_k$. -/
theorem isSymm_barH {U M : ℕ} (h : Fin U → EuclideanSpace ℂ (Fin M)) (ωk : ℝ) (k : Fin U) :
    (barH h ωk k).IsSymm := by
  rw [Matrix.IsSymm, barH_def, Matrix.blockDiagonal_transpose]
  congr 1
  funext j
  rw [Matrix.transpose_smul, (isSymm_realifyChannelRankOne (h k)).eq]

/-- Spliced multi-user block-quadratic identity:
$\bar{\mathbf{w}}^T \bar{\mathbf{H}}_k \bar{\mathbf{w}} =
|\langle \mathbf{h}_k, \mathbf{w}_k \rangle_{\mathbb{C}}|^2 - \omega_k \sum_{j \ne k}
|\langle \mathbf{h}_k, \mathbf{w}_j \rangle_{\mathbb{C}}|^2$. -/
theorem dotProduct_barW_barH {U M : ℕ} (h w : Fin U → EuclideanSpace ℂ (Fin M))
    (ωk : ℝ) (k : Fin U) :
    dotProduct (barW w) (barH h ωk k *ᵥ barW w) =
      ‖⟪h k, w k⟫_ℂ‖ ^ 2 - ωk * ∑ j ∈ Finset.univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2 := by
  have hsplit : dotProduct (barW w) (barH h ωk k *ᵥ barW w) =
      ∑ j : Fin U, misoBlockWeight ωk k j *
        dotProduct (realifyVec (w j)) (realifyChannelRankOne (h k) *ᵥ realifyVec (w j)) := by
    rw [barH_def, dotProduct, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : ∀ a : Fin M ⊕ Fin M,
        (Matrix.blockDiagonal (fun j' : Fin U ↦
          misoBlockWeight ωk k j' • realifyChannelRankOne (h k)) *ᵥ barW w) (a, j) =
          misoBlockWeight ωk k j * (realifyChannelRankOne (h k) *ᵥ realifyVec (w j)) a := by
      intro a
      rw [mulVec, dotProduct, Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single j]
      · simp only [Matrix.blockDiagonal_apply_eq, Matrix.smul_apply, smul_eq_mul, barW_apply,
          mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        ring
      · intro j' _ hj'
        simp [Matrix.blockDiagonal_apply_ne _ _ _ hj'.symm]
      · intro hj_not
        exact False.elim (hj_not (Finset.mem_univ j))
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hmul a, barW_apply]
    ring
  rw [hsplit]
  simp only [dotProduct_realifyChannelRankOne]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  simp only [misoBlockWeight_apply, ↓reduceIte, one_mul]
  have herase : ∑ j ∈ Finset.univ.erase k,
      (if j = k then (1 : ℝ) else -ωk) * ‖⟪h k, w j⟫_ℂ‖ ^ 2 =
      -ωk * ∑ j ∈ Finset.univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
  linarith [herase]

/-- Spliced multi-user total power identity:
$\bar{\mathbf{w}}^T \bar{\mathbf{w}} = \sum_{k=1}^U \|\mathbf{w}_k\|_2^2$. -/
theorem dotProduct_barW_self {U M : ℕ} (w : Fin U → EuclideanSpace ℂ (Fin M)) :
    dotProduct (barW w) (barW w) = ∑ k : Fin U, ‖w k‖ ^ 2 := by
  rw [dotProduct, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← dotProduct_realifyVec_self (w k), dotProduct]
  rfl

/-- Full complex-to-real QoS-MISO feasibility equivalence: when noise powers satisfy
`∀ k, 0 < σSq k`, complex beamformers `w` satisfy the QoS rate constraints and total power budget
if and only if the spliced real vector `barW w` satisfies all block-quadratic inequalities
`barW^T barH_k barW ≥ ω_k σ_k^2` and `barW^T barW ≤ Pmax - Pc`. -/
theorem misoFeasible_iff_blockQuadratic {U M : ℕ}
    (h w : Fin U → EuclideanSpace ℂ (Fin M))
    {σSq : Fin U → ℝ} (hσ : ∀ k, 0 < σSq k) (δ : Fin U → ℝ) (Pmax Pc : ℝ) :
    misoFeasible h w σSq δ Pmax Pc ↔
      (∀ k : Fin U,
        misoQoSThreshold (δ k) * σSq k ≤
          dotProduct (barW w) (barH h (misoQoSThreshold (δ k)) k *ᵥ barW w)) ∧
        dotProduct (barW w) (barW w) ≤ Pmax - Pc := by
  rw [misoFeasible_def, dotProduct_barW_self]
  refine and_congr ?_ ⟨fun hp ↦ by linarith, fun hp ↦ by linarith⟩
  refine forall_congr' fun k ↦ ?_
  rw [misoQoS_iff_linearized_sinr h w (hσ k) (δ k),
    dotProduct_barW_barH h w (misoQoSThreshold (δ k)) k]

/-- Non-degenerate 2-user, 2-antenna MISO witness confirming joint satisfiability of strictly
positive noise variances, strictly positive QoS rate thresholds, positive circuit power, and
`misoFeasible` (hence nonemptiness of the equivalent real block-quadratic constraint set). -/
theorem misoFeasible_twoUser_nonempty :
    ∃ (h w : Fin 2 → EuclideanSpace ℂ (Fin 2)) (σSq δ : Fin 2 → ℝ) (Pmax Pc : ℝ),
      (∀ k, 0 < σSq k) ∧
        (∀ k, 0 < δ k) ∧
        0 < Pc ∧
        misoFeasible h w σSq δ Pmax Pc ∧
        (∀ k : Fin 2,
          misoQoSThreshold (δ k) * σSq k ≤
            dotProduct (barW w) (barH h (misoQoSThreshold (δ k)) k *ᵥ barW w)) ∧
        dotProduct (barW w) (barW w) ≤ Pmax - Pc := by
  let u : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦ EuclideanSpace.single k (1 : ℂ)
  let σSq : Fin 2 → ℝ := fun _ ↦ 1
  let δ : Fin 2 → ℝ := fun _ ↦ 1
  have hσ : ∀ k : Fin 2, 0 < σSq k := fun _ ↦ zero_lt_one
  have hinner_u : ∀ i j : Fin 2, ⟪u i, u j⟫_ℂ = if i = j then 1 else 0 := by
    intro i j
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [u]
  have hsinr : ∀ k : Fin 2, misoSINR u u σSq k = 1 := by
    intro k
    fin_cases k
    · change misoSINR u u σSq 0 = 1
      rw [misoSINR_apply]
      have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
      rw [herase, Finset.sum_singleton, hinner_u 0 0, hinner_u 0 1]
      simp [σSq]
    · change misoSINR u u σSq 1 = 1
      rw [misoSINR_apply]
      have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
      rw [herase, Finset.sum_singleton, hinner_u 1 1, hinner_u 1 0]
      simp [σSq]
  have hfeas : misoFeasible u u σSq δ 5 1 := by
    rw [misoFeasible_def]
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [hsinr k]
      change (1 : ℝ) ≤ Real.logb 2 (1 + 1)
      norm_num
    · rw [Fin.sum_univ_two]
      simp only [u, PiLp.norm_single, norm_one]
      norm_num
  have hblock := (misoFeasible_iff_blockQuadratic u u hσ δ 5 1).mp hfeas
  exact ⟨u, u, σSq, δ, 5, 1, hσ, fun _ ↦ zero_lt_one, zero_lt_one, hfeas, hblock.1, hblock.2⟩

end QoSMISO

/-! ### Fractional Programming (FP) Quadratic-Transform Equivalence -/

section FractionalProgramming

/-- Shen–Yu quadratic transform $2 s \sqrt{A} - s^2 B$ for fractional ratio $A / B$. -/
noncomputable def fpQuadraticTransform (A B s : ℝ) : ℝ :=
  2 * s * Real.sqrt A - s ^ 2 * B

/-- Definitional unfolding of `fpQuadraticTransform`. -/
theorem fpQuadraticTransform_def :
    fpQuadraticTransform = fun A B s ↦ 2 * s * Real.sqrt A - s ^ 2 * B :=
  (rfl)

/-- Evaluation formula for `fpQuadraticTransform`. -/
@[simp, grind =]
theorem fpQuadraticTransform_apply (A B s : ℝ) :
    fpQuadraticTransform A B s = 2 * s * Real.sqrt A - s ^ 2 * B :=
  (rfl)

/-- Optimal fractional-programming auxiliary variable $s^* = \sqrt{A} / B$. -/
noncomputable def fpOptimalAux (A B : ℝ) : ℝ :=
  Real.sqrt A / B

/-- Definitional unfolding of `fpOptimalAux`. -/
theorem fpOptimalAux_def :
    fpOptimalAux = fun A B ↦ Real.sqrt A / B :=
  (rfl)

/-- Evaluation formula for `fpOptimalAux`. -/
@[simp, grind =]
theorem fpOptimalAux_apply (A B : ℝ) :
    fpOptimalAux A B = Real.sqrt A / B :=
  (rfl)

/-- Completing-the-square identity for the FP quadratic transform: when `0 ≤ A` and `0 < B`,
`2 * s * √A - s^2 * B = A / B - B * (s - √A / B)^2`. -/
theorem fpQuadraticTransform_eq_sub_sq {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (s : ℝ) :
    fpQuadraticTransform A B s = A / B - B * (s - fpOptimalAux A B) ^ 2 := by
  rw [fpQuadraticTransform_apply, fpOptimalAux_apply]
  have hsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
  have hB_ne : B ≠ 0 := hB.ne'
  field_simp [hB_ne]
  nlinarith [hsq]

/-- At the optimal auxiliary update `s = fpOptimalAux A B`, `fpQuadraticTransform` recovers the
exact fraction `A / B`. -/
@[grind =]
theorem fpQuadraticTransform_optimal {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    fpQuadraticTransform A B (fpOptimalAux A B) = A / B := by
  rw [fpQuadraticTransform_eq_sub_sq hA hB]
  simp

/-- Global tight upper bound `fpQuadraticTransform A B s ≤ A / B` for all `s : ℝ` whenever
`0 ≤ A` and `0 < B`. -/
theorem fpQuadraticTransform_le_div {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (s : ℝ) :
    fpQuadraticTransform A B s ≤ A / B := by
  rw [fpQuadraticTransform_eq_sub_sq hA hB]
  have hnn : 0 ≤ B * (s - fpOptimalAux A B) ^ 2 := mul_nonneg hB.le (sq_nonneg _)
  linarith

/-- Strict uniqueness of the maximizer `fpOptimalAux A B`: for `0 ≤ A` and `0 < B`,
`fpQuadraticTransform A B s = A / B` holds if and only if `s = fpOptimalAux A B`. -/
theorem fpQuadraticTransform_eq_div_iff {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (s : ℝ) :
    fpQuadraticTransform A B s = A / B ↔ s = fpOptimalAux A B := by
  rw [fpQuadraticTransform_eq_sub_sq hA hB]
  constructor
  · intro heq
    have hzero : B * (s - fpOptimalAux A B) ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp hzero with hB0 | hsq0
    · linarith
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro rfl
    simp

/-- Strict inequality off the optimal auxiliary value: for `s ≠ fpOptimalAux A B`,
`fpQuadraticTransform A B s < A / B`. -/
theorem fpQuadraticTransform_lt_div_of_ne {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 < B)
    (hs : s ≠ fpOptimalAux A B) :
    fpQuadraticTransform A B s < A / B :=
  lt_of_le_of_ne (fpQuadraticTransform_le_div hA hB s)
    (mt (fpQuadraticTransform_eq_div_iff hA hB s).mp hs)

/-- Per-user FP quadratic surrogate term
$2 s_k \sqrt{|\langle \mathbf{h}_k, \mathbf{w}_k \rangle|^2} - s_k^2 (\sigma_k^2 + \sum_{j \ne k}
|\langle \mathbf{h}_k, \mathbf{w}_j \rangle|^2)$. -/
noncomputable def fpUserSurrogateSINR {U M : ℕ}
    (h w : Fin U → EuclideanSpace ℂ (Fin M)) (σSq s : Fin U → ℝ) (k : Fin U) : ℝ :=
  fpQuadraticTransform (‖⟪h k, w k⟫_ℂ‖ ^ 2)
    ((∑ j ∈ Finset.univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2) + σSq k) (s k)

/-- Definitional unfolding of `fpUserSurrogateSINR`. -/
theorem fpUserSurrogateSINR_def {U M : ℕ} :
    fpUserSurrogateSINR (U := U) (M := M) = fun h w σSq s k ↦
      fpQuadraticTransform (‖⟪h k, w k⟫_ℂ‖ ^ 2)
        ((∑ j ∈ Finset.univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2) + σSq k) (s k) :=
  (rfl)

/-- Evaluation formula for `fpUserSurrogateSINR`. -/
@[simp, grind =]
theorem fpUserSurrogateSINR_apply {U M : ℕ}
    (h w : Fin U → EuclideanSpace ℂ (Fin M)) (σSq s : Fin U → ℝ) (k : Fin U) :
    fpUserSurrogateSINR h w σSq s k =
      fpQuadraticTransform (‖⟪h k, w k⟫_ℂ‖ ^ 2)
        ((∑ j ∈ Finset.univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2) + σSq k) (s k) :=
  (rfl)

/-- Per-user optimal FP auxiliary update
$s_k^* = \sqrt{|\langle \mathbf{h}_k, \mathbf{w}_k \rangle|^2} /
(\sigma_k^2 + \sum_{j \ne k} |\langle \mathbf{h}_k, \mathbf{w}_j \rangle|^2)$. -/
noncomputable def fpUserOptimalAux {U M : ℕ}
    (h w : Fin U → EuclideanSpace ℂ (Fin M)) (σSq : Fin U → ℝ) (k : Fin U) : ℝ :=
  fpOptimalAux (‖⟪h k, w k⟫_ℂ‖ ^ 2)
    ((∑ j ∈ Finset.univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2) + σSq k)

/-- Definitional unfolding of `fpUserOptimalAux`. -/
theorem fpUserOptimalAux_def {U M : ℕ} :
    fpUserOptimalAux (U := U) (M := M) = fun h w σSq k ↦
      fpOptimalAux (‖⟪h k, w k⟫_ℂ‖ ^ 2)
        ((∑ j ∈ Finset.univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2) + σSq k) :=
  (rfl)

/-- Evaluation formula for `fpUserOptimalAux`. -/
@[simp, grind =]
theorem fpUserOptimalAux_apply {U M : ℕ}
    (h w : Fin U → EuclideanSpace ℂ (Fin M)) (σSq : Fin U → ℝ) (k : Fin U) :
    fpUserOptimalAux h w σSq k =
      fpOptimalAux (‖⟪h k, w k⟫_ℂ‖ ^ 2)
        ((∑ j ∈ Finset.univ.erase k, ‖⟪h k, w j⟫_ℂ‖ ^ 2) + σSq k) :=
  (rfl)

/-- Multi-user FP surrogate weighted sum rate objective
$\sum_{k=1}^U \alpha_k \log_2(1 + \text{fpUserSurrogateSINR}_k)$. -/
noncomputable def fpWSRSurrogateObj {U M : ℕ} (α : Fin U → ℝ)
    (h w : Fin U → EuclideanSpace ℂ (Fin M)) (σSq s : Fin U → ℝ) : ℝ :=
  ∑ k : Fin U, α k * Real.logb 2 (1 + fpUserSurrogateSINR h w σSq s k)

/-- Definitional unfolding of `fpWSRSurrogateObj`. -/
theorem fpWSRSurrogateObj_def {U M : ℕ} :
    fpWSRSurrogateObj (U := U) (M := M) = fun α h w σSq s ↦
      ∑ k : Fin U, α k * Real.logb 2 (1 + fpUserSurrogateSINR h w σSq s k) :=
  (rfl)

/-- Evaluation formula for `fpWSRSurrogateObj`. -/
@[simp, grind =]
theorem fpWSRSurrogateObj_apply {U M : ℕ} (α : Fin U → ℝ)
    (h w : Fin U → EuclideanSpace ℂ (Fin M)) (σSq s : Fin U → ℝ) :
    fpWSRSurrogateObj α h w σSq s =
      ∑ k : Fin U, α k * Real.logb 2 (1 + fpUserSurrogateSINR h w σSq s k) :=
  (rfl)

/-- Evaluating `fpUserSurrogateSINR` at `fpUserOptimalAux h w σSq` yields the exact `misoSINR`. -/
@[grind =]
theorem fpUserSurrogateSINR_optimal_eq {U M : ℕ}
    (h w : Fin U → EuclideanSpace ℂ (Fin M)) {σSq : Fin U → ℝ} {k : Fin U} (hσ : 0 < σSq k) :
    fpUserSurrogateSINR h w σSq (fpUserOptimalAux h w σSq) k = misoSINR h w σSq k := by
  rw [fpUserSurrogateSINR_apply, fpUserOptimalAux_apply,
    fpQuadraticTransform_optimal (sq_nonneg _) (misoDenom_pos h w hσ), misoSINR_apply]

/-- Evaluating the FP surrogate objective `fpWSRSurrogateObj` at `s = fpUserOptimalAux h w σSq`
recovers `misoWSRObjective` identically. -/
theorem fpWSRSurrogateObj_optimal_eq {U M : ℕ} (α : Fin U → ℝ)
    (h w : Fin U → EuclideanSpace ℂ (Fin M)) {σSq : Fin U → ℝ} (hσ : ∀ k, 0 < σSq k) :
    fpWSRSurrogateObj α h w σSq (fpUserOptimalAux h w σSq) =
      misoWSRObjective α h w σSq := by
  rw [fpWSRSurrogateObj_apply, misoWSRObjective_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fpUserSurrogateSINR_optimal_eq h w (hσ k)]

/-- Minorization bound for the FP WSR surrogate: for nonnegative user weights `0 ≤ α k`, positive
noise powers `0 < σSq k`, and domain-valid auxiliary variables `-1 < fpUserSurrogateSINR`, the FP
surrogate objective is globally bounded above by `misoWSRObjective`. -/
theorem fpWSRSurrogateObj_le_misoWSRObjective {U M : ℕ} {α : Fin U → ℝ}
    (hα : ∀ k, 0 ≤ α k) (h w : Fin U → EuclideanSpace ℂ (Fin M))
    {σSq s : Fin U → ℝ} (hσ : ∀ k, 0 < σSq k)
    (hdom : ∀ k, -1 < fpUserSurrogateSINR h w σSq s k) :
    fpWSRSurrogateObj α h w σSq s ≤ misoWSRObjective α h w σSq := by
  rw [fpWSRSurrogateObj_apply, misoWSRObjective_apply]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hle : fpUserSurrogateSINR h w σSq s k ≤ misoSINR h w σSq k := by
    rw [fpUserSurrogateSINR_apply, misoSINR_apply]
    exact fpQuadraticTransform_le_div (sq_nonneg _) (misoDenom_pos h w (hσ k)) (s k)
  have h1pos : 0 < 1 + fpUserSurrogateSINR h w σSq s k := by linarith [hdom k]
  have hlog : Real.logb 2 (1 + fpUserSurrogateSINR h w σSq s k) ≤
      Real.logb 2 (1 + misoSINR h w σSq k) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h1pos (by linarith)
  exact mul_le_mul_of_nonneg_left hlog (hα k)

/-- Exactness characterization of the FP WSR surrogate: for strictly positive user weights
`0 < α k`, positive noise powers `0 < σSq k`, and domain-valid auxiliary variables, the surrogate
objective equals `misoWSRObjective` if and only if `s k = fpUserOptimalAux h w σSq k` for every
user `k`. -/
theorem fpWSRSurrogateObj_eq_misoWSRObjective_iff {U M : ℕ} {α : Fin U → ℝ}
    (hα : ∀ k, 0 < α k) (h w : Fin U → EuclideanSpace ℂ (Fin M))
    {σSq s : Fin U → ℝ} (hσ : ∀ k, 0 < σSq k)
    (hdom : ∀ k, -1 < fpUserSurrogateSINR h w σSq s k) :
    fpWSRSurrogateObj α h w σSq s = misoWSRObjective α h w σSq ↔
      ∀ k, s k = fpUserOptimalAux h w σSq k := by
  constructor
  · intro heq k
    by_contra hne
    have hlt_sinr : fpUserSurrogateSINR h w σSq s k < misoSINR h w σSq k := by
      rw [fpUserSurrogateSINR_apply, misoSINR_apply]
      rw [fpUserOptimalAux_apply] at hne
      exact fpQuadraticTransform_lt_div_of_ne (sq_nonneg _) (misoDenom_pos h w (hσ k)) hne
    have h1pos : 0 < 1 + fpUserSurrogateSINR h w σSq s k := by linarith [hdom k]
    have hlt_term :
        α k * Real.logb 2 (1 + fpUserSurrogateSINR h w σSq s k) <
          α k * Real.logb 2 (1 + misoSINR h w σSq k) :=
      mul_lt_mul_of_pos_left
        (Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) h1pos (by linarith)) (hα k)
    have hle_all : ∀ j ∈ Finset.univ,
        α j * Real.logb 2 (1 + fpUserSurrogateSINR h w σSq s j) ≤
          α j * Real.logb 2 (1 + misoSINR h w σSq j) := by
      intro j _
      have hle_j : fpUserSurrogateSINR h w σSq s j ≤ misoSINR h w σSq j := by
        rw [fpUserSurrogateSINR_apply, misoSINR_apply]
        exact fpQuadraticTransform_le_div (sq_nonneg _) (misoDenom_pos h w (hσ j)) (s j)
      exact mul_le_mul_of_nonneg_left
        (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith [hdom j]) (by linarith))
        (hα j).le
    have hsum_lt : fpWSRSurrogateObj α h w σSq s < misoWSRObjective α h w σSq := by
      rw [fpWSRSurrogateObj_apply, misoWSRObjective_apply]
      exact Finset.sum_lt_sum hle_all ⟨k, Finset.mem_univ k, hlt_term⟩
    linarith
  · intro hs
    have hfun : s = fpUserOptimalAux h w σSq := funext hs
    rw [hfun, fpWSRSurrogateObj_optimal_eq α h w hσ]

end FractionalProgramming

end Papers.arxiv_2502_00304
