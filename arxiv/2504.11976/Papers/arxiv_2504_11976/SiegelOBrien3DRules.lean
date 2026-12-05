module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, "Stochastic
   Quadrature Rules for Solving PDEs using Neural Networks", arXiv:2504.11976,
   https://arxiv.org/abs/2504.11976v3. Original paper copyright (c) 2026 Jamie M. Taylor, David
   Pardo, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2504_11976.DeepRitz
public import Papers.arxiv_2504_11976.LiteratureRules
public import Papers.arxiv_2504_11976.SiegelOBrienRules
public import Papers.arxiv_2504_11976.TaylorZero

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# 3D 15-Point Siegel–O'Brien Rule $P_3^{\mathrm{3D}}$ and Mesh Convergence (`arXiv:2504.11976`)

Formalizes the three-dimensional 15-point order-3 Siegel–O'Brien tensor-product quadrature rule
$P_3^{\mathrm{3D}}$ on $[-1, 1]^3$ from Section 6.1 of Jamie M. Taylor and David Pardo,
*Stochastic Quadrature Rules for Solving PDEs using Neural Networks* (`arXiv:2504.11976`,
`UnbiasedLossV9.tex:571`), proved under standard Lean axioms:

1. **Definition and tensor-product algebra (`p3Rule3D`, `p3Density3D`, `p3Measure3D`)**:
   Combines `p3Rule1D t` (`Fin 3`) and `p3Rule2D z` (`Fin 5`) via `finProdFinEquiv`, proves
   tensor evaluation `p3Rule3D_eval` and product factorization `p3Rule3D_eval_mul`, defines the
   joint sampling density $\frac{9}{2} t^2 \|z\|^2$ on $(0, 1) \times (0, 1)^2$ and product
   probability measure `p3SampleMeasure3D`, and verifies `p3Measure3D` is a probability measure.
2. **Polynomial exactness, stochastic order 3, and unbiasedness**:
   `isExactOrder_p3Rule3D_three`, `isStochasticOrder_p3Measure3D`, and
   `isUnbiased_p3Measure3D_of_continuousOn` for every `ContinuousOn` integrand on $[-1, 1]^3$.
   We also record `not_isUnbiasedRule_p3Measure3D`: on general $L^1([-1, 1]^3)$ functions (which
   can blow up on the Lebesgue-null hyperplane $\{x_0 = 0\}$ where the center node of `p3Rule1D`
   evaluates), the full `L^1` unbiasedness predicate fails.
3. **Uniform $C^4([-1, 1]^3)$ master-element error bound (`p3Rule3D_master_c4_bound`)**:
   Using a two-stage Fubini and second-order integration-by-parts decomposition that reduces the
   $1 / (t^2 \|z\|^2)$ weight singularity directly to `p3Rule1D_master_error_bound`,
   `p3Rule2D_master_c4_bound`, and `p3Rule2D_master_c2_bound` with explicit uniform constant
   $8 / 45 + 16 / 9 + 8 / 9 = 128 / 45$.
4. **Uniform $m^3$ cubical mesh convergence (`uniformMesh3D`, `p3_3D_mesh_error_and_variance`)**:
   Global $O(N^{-4/3} |f|_{C^4})$ uniform deterministic error and $O(N^{-11/3} |f|_{C^4}^2)$
   variance on $(0, 1)^3$ with $N = 15 m^3$ quadrature points.

## Source correspondence

`UnbiasedLossV9.tex`:
* `P_3` in 3D (`UnbiasedLossV9.tex:571`): `p3Rule3D`, `p3Density3D`, `p3SampleMeasure3D`,
  `p3Measure3D`, `isExactOrder_p3Rule3D_three`, `isStochasticOrder_p3Measure3D`,
  `isUnbiased_p3Measure3D_of_continuousOn`, `not_isUnbiasedRule_p3Measure3D`,
  `p3Rule3D_master_c4_bound`.
* Uniform 3D cubical mesh convergence (`UnbiasedLossV9.tex:333,341,745`): `uniformMesh3D`,
  `p3_3D_mesh_error_and_variance`.
-/

public section

namespace Papers.arxiv_2504_11976

noncomputable section

open Set Function Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ContDiff ENNReal Pointwise

local notation "E^" d:70 => EuclideanSpace ℝ (Fin d)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. 3D 15-Point Siegel–O'Brien Rule $P_3^{\mathrm{3D}}$ on $[-1, 1]^3$ -/

private def lift3 (s : ℝ) (yz : E2) : E^3 := WithLp.toLp 2 ![s, yz 0, yz 1]

private lemma ext_e1 {x y : E^1} (h0 : x 0 = y 0) : x = y := by ext i; fin_cases i; exact h0
private lemma ext_e2 {x y : E2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption
private lemma ext_e3 {x y : E^3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i; fin_cases i <;> assumption

@[simp] private lemma lift3_apply_zero (s : ℝ) (yz : E2) : lift3 s yz 0 = s := rfl
@[simp] private lemma lift3_apply_one (s : ℝ) (yz : E2) : lift3 s yz 1 = yz 0 := rfl
@[simp] private lemma lift3_apply_two (s : ℝ) (yz : E2) : lift3 s yz 2 = yz 1 := rfl

private lemma lift3_mem_symmCube_iff {s : ℝ} {yz : E2} :
    lift3 s yz ∈ Quadrature.symmCube 3 ↔
      s ∈ Set.Icc (-1 : ℝ) 1 ∧ yz ∈ Quadrature.symmCube 2 := by
  simp only [Quadrature.mem_symmCube_iff]
  refine ⟨fun h ↦ ⟨h 0, fun i ↦ ?_⟩, fun ⟨hs, hyz⟩ i ↦ ?_⟩
  · fin_cases i <;> [exact h 1; exact h 2]
  · fin_cases i <;> [exact hs; exact hyz 0; exact hyz 1]

private lemma continuous_lift3 : Continuous (fun p : ℝ × E2 ↦ lift3 p.1 p.2) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun k ↦ by
    fin_cases k
    · exact continuous_fst
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp continuous_snd
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp continuous_snd)

private lemma norm_sq_e3 (x : E^3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_toLp1_eq_abs (s : E^1) : ‖s‖ = |s 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma norm_lift3_zero_eq (yz : E2) : ‖lift3 0 yz‖ = ‖yz‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_e3, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma norm_lift3_sub_zero_eq (s : E^1) : ‖lift3 (s 0) 0‖ = ‖s‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_e3, norm_toLp1_eq_abs]; simp [sq_abs]

private lemma Ioo01_subset_Icc_symm {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    t ∈ Set.Icc (-1 : ℝ) 1 :=
  (Set.Icc_subset_Icc (by norm_num) le_rfl) (Set.Ioo_subset_Icc_self ht)

private lemma unitSquareIoo_mem_symmCube {z : E2} (hz : z ∈ unitSquareIoo) :
    z ∈ Quadrature.symmCube 2 := by
  rw [mem_unitSquareIoo_iff] at hz
  intro c; fin_cases c <;> [exact Ioo01_subset_Icc_symm hz.1; exact Ioo01_subset_Icc_symm hz.2]

private lemma unitSquareIoo_ne_zero {z : E2} (hz : z ∈ unitSquareIoo) : z ≠ 0 := fun h0 ↦ by
  rw [mem_unitSquareIoo_iff, h0, PiLp.zero_apply] at hz; exact lt_irrefl (0 : ℝ) hz.1.1

private lemma p3Rule1D_node_zero_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (j : Fin 3) :
    ((p3Rule1D t).nodes j) 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [p3Rule1D_def]; fin_cases j
  · exact ht
  · change (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1; norm_num
  · change -t ∈ Set.Icc (-1 : ℝ) 1; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma p3Rule2D_node_mem_symmCube {z : E2} (hz : z ∈ Quadrature.symmCube 2) (k : Fin 5) :
    (p3Rule2D z).nodes k ∈ Quadrature.symmCube 2 := by
  rw [p3Rule2D_def]; fin_cases k
  · exact hz
  · intro c; fin_cases c
    · change -z 1 ∈ Set.Icc (-1 : ℝ) 1; exact ⟨by linarith [(hz 1).2], by linarith [(hz 1).1]⟩
    · exact hz 0
  · intro c; fin_cases c
    · exact hz 1
    · change -z 0 ∈ Set.Icc (-1 : ℝ) 1; exact ⟨by linarith [(hz 0).2], by linarith [(hz 0).1]⟩
  · exact Quadrature.neg_mem_symmCube_iff.mpr hz
  · exact zero_mem_symmCube 2

/-- The 15-point 3D Siegel–O'Brien $P_3^{\mathrm{3D}}$ tensor-product quadrature rule on
$[-1, 1]^3$ (`UnbiasedLossV9.tex:571`), combining `p3Rule1D t` and `p3Rule2D z`. -/
def p3Rule3D (t : ℝ) (z : E2) : Quadrature.QuadratureRule 3 15 :=
  ⟨fun i ↦
      let p := (finProdFinEquiv (m := 3) (n := 5)).symm i
      WithLp.toLp 2 ![((p3Rule1D t).nodes p.1) 0, ((p3Rule2D z).nodes p.2) 0,
        ((p3Rule2D z).nodes p.2) 1],
    fun i ↦
      let p := (finProdFinEquiv (m := 3) (n := 5)).symm i
      (p3Rule1D t).weights p.1 * (p3Rule2D z).weights p.2⟩

theorem p3Rule3D_def (t : ℝ) (z : E2) :
    p3Rule3D t z = ⟨fun i ↦
        let p := (finProdFinEquiv (m := 3) (n := 5)).symm i
        WithLp.toLp 2 ![((p3Rule1D t).nodes p.1) 0, ((p3Rule2D z).nodes p.2) 0,
          ((p3Rule2D z).nodes p.2) 1],
      fun i ↦ let p := (finProdFinEquiv (m := 3) (n := 5)).symm i
        (p3Rule1D t).weights p.1 * (p3Rule2D z).weights p.2⟩ := by rfl

/-- Tensor-product evaluation formula for `p3Rule3D`. -/
@[simp, grind =] theorem p3Rule3D_eval (t : ℝ) (z : E2) (f : E^3 → ℝ) :
    (p3Rule3D t z).eval f =
      (p3Rule1D t).eval fun s ↦ (p3Rule2D z).eval fun yz ↦
        f (WithLp.toLp 2 ![s 0, yz 0, yz 1]) := by
  rw [Quadrature.QuadratureRule.eval_def,
    ← (finProdFinEquiv (m := 3) (n := 5)).sum_comp, Fintype.sum_prod_type,
    Quadrature.QuadratureRule.eval_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Quadrature.QuadratureRule.eval_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by simp only [p3Rule3D, Equiv.symm_apply_apply, mul_assoc]

/-- Product-function factorization for `p3Rule3D`. -/
theorem p3Rule3D_eval_mul (t : ℝ) (z : E2) (g : E^1 → ℝ) (h : E2 → ℝ) :
    (p3Rule3D t z).eval
        (fun x ↦ g (WithLp.toLp 2 ![x 0]) * h (WithLp.toLp 2 ![x 1, x 2])) =
      (p3Rule1D t).eval g * (p3Rule2D z).eval h := by
  rw [p3Rule3D_eval]
  have hrow : ∀ s : E^1, ((p3Rule2D z).eval fun yz ↦
      g (WithLp.toLp 2 ![(WithLp.toLp 2 ![s 0, yz 0, yz 1]) 0]) *
        h (WithLp.toLp 2 ![(WithLp.toLp 2 ![s 0, yz 0, yz 1]) 1,
          (WithLp.toLp 2 ![s 0, yz 0, yz 1]) 2])) = ((p3Rule2D z).eval h) * g s := fun s ↦ by
    have heq : (fun yz : E2 ↦
        g (WithLp.toLp 2 ![(WithLp.toLp 2 ![s 0, yz 0, yz 1]) 0]) *
          h (WithLp.toLp 2 ![(WithLp.toLp 2 ![s 0, yz 0, yz 1]) 1,
            (WithLp.toLp 2 ![s 0, yz 0, yz 1]) 2])) = fun yz ↦ g s * h yz :=
      funext fun yz ↦ congrArg₂ (· * ·) (congrArg g (ext_e1 rfl)) (congrArg h (ext_e2 rfl rfl))
    rw [heq, Quadrature.QuadratureRule.eval_const_mul, mul_comm]
  simp_rw [hrow]; rw [Quadrature.QuadratureRule.eval_const_mul, mul_comm]

@[fun_prop] theorem measurable_p3Rule3D :
    Measurable (fun p : ℝ × E2 ↦ p3Rule3D p.1 p.2) := by
  refine Quadrature.QuadratureRule.measurable_mk (measurable_pi_iff.mpr fun i ↦ ?_)
    (measurable_pi_iff.mpr fun i ↦ ?_)
  · refine (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurable.comp (measurable_pi_iff.mpr fun k ↦ ?_)
    fin_cases k
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
        ((measurable_pi_apply _).comp (Quadrature.QuadratureRule.measurable_nodes.comp
          (measurable_p3Rule1D.comp measurable_fst))))
    all_goals exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) _).measurable.comp
      ((measurable_pi_apply _).comp (Quadrature.QuadratureRule.measurable_nodes.comp
        (measurable_p3Rule2D.comp measurable_snd))))
  · exact ((measurable_pi_apply _).comp (Quadrature.QuadratureRule.measurable_weights.comp
      (measurable_p3Rule1D.comp measurable_fst))).mul ((measurable_pi_apply _).comp
      (Quadrature.QuadratureRule.measurable_weights.comp (measurable_p3Rule2D.comp measurable_snd)))

private lemma measurableEmbedding_p3Rule3D :
    MeasurableEmbedding (fun p : ℝ × E2 ↦ p3Rule3D p.1 p.2) := by
  let i0 : Fin 15 := finProdFinEquiv (m := 3) (n := 5) (0, 0)
  let pr0 : Quadrature.QuadratureRule 3 15 → ℝ × E2 := fun ξ ↦
    ((ξ.nodes i0) 0, WithLp.toLp 2 ![(ξ.nodes i0) 1, (ξ.nodes i0) 2])
  have hpr0 : Measurable pr0 := Measurable.prodMk
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable.comp
      ((measurable_pi_apply i0).comp Quadrature.QuadratureRule.measurable_nodes))
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp (measurable_pi_iff.mpr fun k ↦ by
      fin_cases k <;> exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) _).measurable.comp
        ((measurable_pi_apply i0).comp Quadrature.QuadratureRule.measurable_nodes)))
  have hleft : ∀ p : ℝ × E2, pr0 (p3Rule3D p.1 p.2) = p := fun p ↦ Prod.ext
    (by simp only [pr0, p3Rule3D, i0, Equiv.symm_apply_apply, p3Rule1D_def]; rfl)
    (ext_e2 (by simp only [pr0, p3Rule3D, i0, Equiv.symm_apply_apply, p3Rule2D_def]; rfl)
      (by simp only [pr0, p3Rule3D, i0, Equiv.symm_apply_apply, p3Rule2D_def]; rfl))
  refine ⟨fun a b h ↦ by simpa [hleft] using congrArg pr0 h, measurable_p3Rule3D, fun s hs ↦ ?_⟩
  let rule3 : ℝ × E2 → Quadrature.QuadratureRule 3 15 := fun p ↦ p3Rule3D p.1 p.2
  rw [show rule3 '' s = ((fun ξ ↦ (rule3 (pr0 ξ), ξ)) ⁻¹' Set.diagonal _) ∩ (pr0 ⁻¹' s) from by
    ext ξ; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, Set.mem_diagonal_iff]
    exact ⟨fun ⟨p, hp, hξ⟩ ↦ ⟨by rw [← hξ, hleft p], by rw [← hξ, hleft p]; exact hp⟩,
      fun ⟨h1, h2⟩ ↦ ⟨pr0 ξ, h2, h1⟩⟩]
  exact (isClosed_diagonal.measurableSet.preimage
    ((measurable_p3Rule3D.comp hpr0).prodMk measurable_id)).inter (hs.preimage hpr0)

/-- For `t ∈ [-1, 1]` and `z ∈ [-1, 1]^2`, all 15 nodes of `p3Rule3D t z` lie in `[-1, 1]^3`. -/
theorem supportedIn_p3Rule3D {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    {z : E2} (hz : z ∈ Quadrature.symmCube 2) :
    (p3Rule3D t z).SupportedIn (Quadrature.symmCube 3) := fun i ↦ by
  rw [p3Rule3D]; dsimp only
  set p := (finProdFinEquiv (m := 3) (n := 5)).symm i
  exact lift3_mem_symmCube_iff.mpr
    ⟨p3Rule1D_node_zero_mem_Icc ht p.1, p3Rule2D_node_mem_symmCube hz p.2⟩

/-- Concrete negative-weight witness for `p3Rule3D` at $t = 1 / 2$ and $z = (1 / 2, 1 / 2)$. -/
theorem p3Rule3D_weight_neg_witness :
    let t : ℝ := 1 / 2
    let z : E2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
    let i : Fin 15 := finProdFinEquiv (m := 3) (n := 5) (0, 4)
    t ∈ Set.Ioo (0 : ℝ) 1 ∧ z ∈ unitSquareIoo ∧
      (p3Rule3D t z).weights i = -16 / 9 ∧ (p3Rule3D t z).weights i < 0 := by
  let t : ℝ := 1 / 2; let z : E2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let i : Fin 15 := finProdFinEquiv (m := 3) (n := 5) (0, 4)
  have hnorm2 : ‖z‖ ^ 2 = 1 / 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]; norm_num [z]
  have hw : (p3Rule3D t z).weights i = -16 / 9 := by
    simp only [p3Rule3D, i, Equiv.symm_apply_apply, p3Rule1D_def, p3Rule2D_def,
      Matrix.cons_val_zero, Matrix.cons_val_four]; rw [hnorm2]; norm_num [t]
  exact ⟨⟨by norm_num, by norm_num⟩,
    mem_unitSquareIoo_iff.mpr ⟨by norm_num [z], by norm_num [z]⟩, hw, by linarith⟩

/-! ### 2. 3D Sampling Density, Product Measure, Exactness, and Unbiasedness -/

/-- The joint 3D Siegel–O'Brien sampling density
$\mathcal{P}(t, z) = \frac{9}{2} t^2 \|z\|^2$ on $(0, 1) \times (0, 1)^2$. -/
def p3Density3D (p : ℝ × E2) : ℝ := (9 / 2 : ℝ) * p.1 ^ 2 * ‖p.2‖ ^ 2

theorem p3Density3D_def (p : ℝ × E2) :
    p3Density3D p = (9 / 2 : ℝ) * p.1 ^ 2 * ‖p.2‖ ^ 2 := by rfl

private lemma continuous_p3Density3D : Continuous p3Density3D := by
  rw [show p3Density3D = fun p : ℝ × E2 ↦ (9 / 2 : ℝ) * p.1 ^ 2 * ‖p.2‖ ^ 2 from
    funext p3Density3D_def]
  fun_prop

private lemma p3Density3D_nonneg (p : ℝ × E2) : 0 ≤ p3Density3D p := by
  rw [p3Density3D_def]; positivity

/-- The 3D sampling probability measure on $(0, 1) \times (0, 1)^2$, defined as the product
`p3SampleMeasure1D.prod p3SampleMeasure2D`. -/
def p3SampleMeasure3D : Measure (ℝ × E2) := p3SampleMeasure1D.prod p3SampleMeasure2D

theorem p3SampleMeasure3D_def : p3SampleMeasure3D = p3SampleMeasure1D.prod p3SampleMeasure2D := by
  rfl

instance instIsProbabilityMeasureP3SampleMeasure3D : IsProbabilityMeasure p3SampleMeasure3D := by
  rw [p3SampleMeasure3D_def]; infer_instance

private lemma measurableSet_unitSquareIoo : MeasurableSet unitSquareIoo := by
  rw [show unitSquareIoo = (EuclideanSpace.proj 0 ⁻¹' Set.Ioo (0 : ℝ) 1) ∩
      (EuclideanSpace.proj 1 ⁻¹' Set.Ioo (0 : ℝ) 1) from by ext z; rw [mem_unitSquareIoo_iff]; rfl]
  exact (measurableSet_Ioo.preimage (EuclideanSpace.proj 0).continuous.measurable).inter
    (measurableSet_Ioo.preimage (EuclideanSpace.proj 1).continuous.measurable)

/-- The 3D sampling measure `p3SampleMeasure3D` agrees with the `withDensity` measure for
`p3Density3D` on `(0, 1) ×ˢ unitSquareIoo`. -/
theorem p3SampleMeasure3D_eq_withDensity :
    p3SampleMeasure3D =
      (volume.restrict (Set.Ioo (0 : ℝ) 1 ×ˢ unitSquareIoo)).withDensity
        (fun p ↦ ENNReal.ofReal (p3Density3D p)) := by
  rw [p3SampleMeasure3D_def, p3SampleMeasure1D_def, p3SampleMeasure2D_def,
    show {z : E2 | z 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ z 1 ∈ Set.Ioo (0 : ℝ) 1} = unitSquareIoo from by
      ext z; rw [mem_unitSquareIoo_iff]; rfl]
  have hm1 : Measurable fun t : ℝ ↦ ENNReal.ofReal (3 * t ^ 2) :=
    (by fun_prop : Continuous fun t : ℝ ↦ 3 * t ^ 2).measurable.ennreal_ofReal
  have hc2 : Continuous p3Density2D := by
    rw [show p3Density2D = fun z : E2 ↦ (3 / 2 : ℝ) * ‖z‖ ^ 2 from funext p3Density2D_def]
    fun_prop
  rw [prod_withDensity hm1 hc2.measurable.ennreal_ofReal, Measure.prod_restrict]
  congr 2; ext p
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [p3Density3D_def, p3Density2D_def]; ring

/-- Induced probability measure `p3Measure3D` on 15-point 3D rules. -/
def p3Measure3D : Measure (Quadrature.QuadratureRule 3 15) :=
  p3SampleMeasure3D.map (fun p : ℝ × E2 ↦ p3Rule3D p.1 p.2)

theorem p3Measure3D_def :
    p3Measure3D = p3SampleMeasure3D.map (fun p : ℝ × E2 ↦ p3Rule3D p.1 p.2) := by rfl

instance instIsProbabilityMeasureP3Measure3D : IsProbabilityMeasure p3Measure3D :=
  ⟨by rw [p3Measure3D_def, Measure.map_apply measurable_p3Rule3D MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

private def split3Meas : E^3 ≃ᵐ ℝ × E2 :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))

private def split13Meas : E^3 ≃ᵐ E^1 × E2 :=
  split3Meas.trans
    (MeasurableEquiv.prodCongr
      ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)))
      (MeasurableEquiv.refl E2))

private lemma split13Meas_symm_apply (p : E^1 × E2) :
    split13Meas.symm p = lift3 (p.1 0) p.2 := by
  have hcons := MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons (β := ℝ) (n := 2)
  apply ext_e3 <;> [change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
      (p.1 0, WithLp.ofLp p.2)) 0 = p.1 0;
    change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
      (p.1 0, WithLp.ofLp p.2)) 1 = p.2 0;
    change ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
      (p.1 0, WithLp.ofLp p.2)) 2 = p.2 1] <;> rw [hcons] <;> rfl

private lemma measurePreserving_split13Meas :
    MeasurePreserving split13Meas (volume : Measure (E^3)) (volume.prod volume) := by
  have hpi : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0)
      volume (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have h3 : MeasurePreserving split3Meas (volume : Measure (E^3)) (volume.prod volume) :=
    ((MeasurePreserving.id (volume : Measure ℝ)).prod
      (PiLp.volume_preserving_toLp (ι := Fin 2))).comp
      (hpi.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)))
  exact (((PiLp.volume_preserving_toLp (ι := Fin 1)).comp
    ((volume_preserving_funUnique (Fin 1) ℝ).symm _)).prod
    (MeasurePreserving.id (volume : Measure E2))).comp h3

private lemma preimage_symmCube3_split13 :
    split13Meas.symm ⁻¹' Quadrature.symmCube 3 =
      Quadrature.symmCube 1 ×ˢ Quadrature.symmCube 2 := by
  ext p; rw [Set.mem_preimage, split13Meas_symm_apply, lift3_mem_symmCube_iff, Set.mem_prod]
  simp only [Quadrature.mem_symmCube_iff]
  exact and_congr ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩ Iff.rfl

private lemma integrable_split13_of_integrableOn {f : E^3 → ℝ}
    (hf : IntegrableOn f (Quadrature.symmCube 3) volume) :
    Integrable (fun p : E^1 × E2 ↦ f (lift3 (p.1 0) p.2))
      ((volume.restrict (Quadrature.symmCube 1)).prod
        (volume.restrict (Quadrature.symmCube 2))) := by
  have hmp := measurePreserving_split13Meas.symm split13Meas
  rw [Measure.prod_restrict, ← preimage_symmCube3_split13]
  exact ((hmp.integrableOn_comp_preimage split13Meas.symm.measurableEmbedding).mpr hf).congr_fun
    (fun p _ ↦ by simp [split13Meas_symm_apply])
    ((Quadrature.measurableSet_symmCube 3).preimage split13Meas.symm.measurable)

private lemma setIntegral_symmCube3_eq_iterated {f : E^3 → ℝ}
    (hf : IntegrableOn f (Quadrature.symmCube 3) volume) :
    (∫ x in Quadrature.symmCube 3, f x) =
        ∫ s in Quadrature.symmCube 1, ∫ yz in Quadrature.symmCube 2, f (lift3 (s 0) yz) ∧
      (∫ x in Quadrature.symmCube 3, f x) =
        ∫ yz in Quadrature.symmCube 2, ∫ s in Quadrature.symmCube 1, f (lift3 (s 0) yz) := by
  have hmp := measurePreserving_split13Meas.symm split13Meas
  have hint_prod := integrable_split13_of_integrableOn hf
  have hI : ∫ x in Quadrature.symmCube 3, f x =
      ∫ p : E^1 × E2 in Quadrature.symmCube 1 ×ˢ Quadrature.symmCube 2,
        f (lift3 (p.1 0) p.2) := by
    rw [← preimage_symmCube3_split13, ← hmp.setIntegral_preimage_emb
      split13Meas.symm.measurableEmbedding f (Quadrature.symmCube 3)]
    exact setIntegral_congr_fun
      ((Quadrature.measurableSet_symmCube 3).preimage split13Meas.symm.measurable)
      fun p _ ↦ by simp [split13Meas_symm_apply]
  refine ⟨?_, ?_⟩ <;> rw [hI, Measure.volume_eq_prod, ← Measure.prod_restrict]
  · exact MeasureTheory.integral_prod _ hint_prod
  · exact MeasureTheory.integral_prod_symm _ hint_prod

private lemma setIntegral_symmCube3_mul (g : E^1 → ℝ) (h : E2 → ℝ) :
    ∫ x in Quadrature.symmCube 3,
        g (WithLp.toLp 2 ![x 0]) * h (WithLp.toLp 2 ![x 1, x 2]) =
      (∫ s in Quadrature.symmCube 1, g s) * (∫ yz in Quadrature.symmCube 2, h yz) := by
  have hmp := measurePreserving_split13Meas.symm split13Meas
  rw [← hmp.setIntegral_preimage_emb split13Meas.symm.measurableEmbedding
    (fun x : E^3 ↦ g (WithLp.toLp 2 ![x 0]) * h (WithLp.toLp 2 ![x 1, x 2]))
    (Quadrature.symmCube 3), preimage_symmCube3_split13,
    show (fun p : E^1 × E2 ↦ g (WithLp.toLp 2 ![(split13Meas.symm p) 0]) *
        h (WithLp.toLp 2 ![(split13Meas.symm p) 1, (split13Meas.symm p) 2])) = fun p ↦ g p.1 * h p.2
      from funext fun p ↦ by
        rw [split13Meas_symm_apply, lift3_apply_zero, lift3_apply_one, lift3_apply_two,
          show (WithLp.toLp 2 ![p.1 0] : E^1) = p.1 from ext_e1 rfl,
          show (WithLp.toLp 2 ![p.2 0, p.2 1] : E2) = p.2 from ext_e2 rfl rfl],
    setIntegral_prod_mul]

/-- For every $t \neq 0$ and $z \neq 0$, `p3Rule3D t z` is exact of polynomial order $3$ on
$[-1, 1]^3$. -/
theorem isExactOrder_p3Rule3D_three {t : ℝ} (ht : t ≠ 0) {z : E2} (hz : z ≠ 0) :
    (p3Rule3D t z).IsExactOrder (Quadrature.symmCube 3) 3 := by
  intro P hP
  have hfun : Quadrature.evalMvPoly P = fun y ↦
      ∑ s ∈ P.support, Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) y := by
    ext y; conv_lhs => rw [P.as_sum]
    simp_rw [Quadrature.evalMvPoly_def]; exact map_sum (MvPolynomial.eval (WithLp.ofLp y)) _ _
  have hmono : ∀ s ∈ P.support,
      (p3Rule3D t z).eval (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s))) =
        ∫ y in Quadrature.symmCube 3,
          Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) y := fun s hs ↦ by
    have hdeg : s 0 + s 1 + s 2 ≤ 3 := by
      have hd1 : s.sum (fun _ e ↦ e) ≤ 3 := (Finset.le_sup hs).trans hP
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hd1; exact hd1
    let g : E^1 → ℝ := fun u ↦ P.coeff s * (u 0) ^ (s 0)
    let h : E2 → ℝ := fun v ↦ (v 0) ^ (s 1) * (v 1) ^ (s 2)
    let P1 : MvPolynomial (Fin 1) ℝ := MvPolynomial.monomial (Finsupp.single 0 (s 0)) (P.coeff s)
    let P2 : MvPolynomial (Fin 2) ℝ :=
      MvPolynomial.monomial (Finsupp.single 0 (s 1) + Finsupp.single 1 (s 2)) 1
    have hP1 : Quadrature.evalMvPoly P1 = g := by
      ext u; rw [Quadrature.evalMvPoly_def, MvPolynomial.eval_monomial]
      change P.coeff s * (Finsupp.single (0 : Fin 1) (s 0)).prod (fun n e ↦ u n ^ e) = g u
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_one]; simp [g]
    have hP2 : Quadrature.evalMvPoly P2 = h := by
      ext v; rw [Quadrature.evalMvPoly_def, MvPolynomial.eval_monomial]
      change 1 * (Finsupp.single (0 : Fin 2) (s 1) + Finsupp.single 1 (s 2)).prod
        (fun n e ↦ v n ^ e) = h v
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]; simp [h]
    have hdeg1 : P1.totalDegree ≤ 3 := (MvPolynomial.totalDegree_monomial_le _ _).trans
      (by rw [Finsupp.sum_single_index (by simp)]; simp only [id_eq]; omega)
    have hdeg2 : P2.totalDegree ≤ 3 := (MvPolynomial.totalDegree_monomial_le _ _).trans (by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, id_eq,
        Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
        Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)]; omega)
    rw [show Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) = fun x : E^3 ↦
        g (WithLp.toLp 2 ![x 0]) * h (WithLp.toLp 2 ![x 1, x 2]) from funext fun x ↦ by
          rw [Quadrature.evalMvPoly_def, MvPolynomial.eval_monomial]
          change P.coeff s * s.prod (fun n e ↦ x n ^ e) = _
          rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
          simp [g, h, mul_assoc],
      p3Rule3D_eval_mul, setIntegral_symmCube3_mul g h, ← hP1, ← hP2,
      isExactOrder_p3Rule1D_three ht P1 hdeg1, isExactOrder_p3Rule2D_three hz P2 hdeg2]
  rw [hfun, show (p3Rule3D t z).eval (fun y ↦ ∑ s ∈ P.support,
      Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) y) =
      ∑ s ∈ P.support, (p3Rule3D t z).eval
        (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s))) from by
      rw [Quadrature.QuadratureRule.eval_def]
      simp_rw [Finset.mul_sum, Quadrature.QuadratureRule.eval_def]; exact Finset.sum_comm,
    integral_finsetSum P.support fun _ _ ↦
      (Quadrature.continuous_evalMvPoly _).continuousOn.integrableOn_compact
        (Quadrature.isCompact_symmCube 3)]
  exact Finset.sum_congr rfl hmono

private lemma ae_mem_p3Measure3D_image :
    ∀ᵐ ξ ∂p3Measure3D,
      ξ ∈ (fun p : ℝ × E2 ↦ p3Rule3D p.1 p.2) '' (Set.Ioo (0 : ℝ) 1 ×ˢ unitSquareIoo) := by
  let S : Set (ℝ × E2) := Set.Ioo (0 : ℝ) 1 ×ˢ unitSquareIoo
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_unitSquareIoo
  rw [ae_iff, p3Measure3D_def]
  change (p3SampleMeasure3D.map (fun p : ℝ × E2 ↦ p3Rule3D p.1 p.2))
    ((fun p : ℝ × E2 ↦ p3Rule3D p.1 p.2) '' S)ᶜ = 0
  rw [Measure.map_apply measurable_p3Rule3D
    (measurableEmbedding_p3Rule3D.measurableSet_image.mpr hS_meas).compl,
    show (fun p : ℝ × E2 ↦ p3Rule3D p.1 p.2) ⁻¹'
      ((fun p : ℝ × E2 ↦ p3Rule3D p.1 p.2) '' S)ᶜ = Sᶜ from by
      ext p; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image]
      exact not_congr ⟨fun ⟨q, hq, hqp⟩ ↦ measurableEmbedding_p3Rule3D.injective hqp ▸ hq,
        fun hp ↦ ⟨p, hp, rfl⟩⟩,
    p3SampleMeasure3D_eq_withDensity, withDensity_apply _ hS_meas.compl,
    Measure.restrict_restrict hS_meas.compl, Set.compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure]

/-- Stochastic order 3 of `p3Measure3D` on $[-1, 1]^3$. -/
theorem isStochasticOrder_p3Measure3D :
    Quadrature.IsStochasticOrder p3Measure3D (Quadrature.symmCube 3) 3 := by
  rw [Quadrature.isStochasticOrder_iff]
  filter_upwards [ae_mem_p3Measure3D_image] with _ ⟨p, hp, hEq⟩
  exact hEq ▸ isExactOrder_p3Rule3D_three hp.1.1.ne' (unitSquareIoo_ne_zero hp.2)

private lemma abs_p3Rule1D_weights_mul_le {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (3 * t ^ 2) * ∑ j : Fin 3, |(p3Rule1D t).weights j| ≤ 6 := by
  have ht0 : 0 < 3 * t ^ 2 := by have := ht.1; positivity
  have hsum : ∑ j : Fin 3, |(p3Rule1D t).weights j| =
      |1 / (3 * t ^ 2)| + |2 - 2 / (3 * t ^ 2)| + |1 / (3 * t ^ 2)| := by
    rw [Fin.sum_univ_three, p3Rule1D_def]; rfl
  rw [hsum, abs_of_pos (one_div_pos.mpr ht0), mul_add, mul_add, mul_div_cancel₀ _ ht0.ne',
    ← abs_of_pos ht0, ← abs_mul, abs_of_pos ht0,
    show 3 * t ^ 2 * (2 - 2 / (3 * t ^ 2)) = 6 * t ^ 2 - 2 by
      have := ht.1.ne'; field_simp; ring]
  have h1 : |6 * t ^ 2 - 2| ≤ 4 := abs_le.mpr
    ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  linarith

private lemma abs_p3Rule2D_weights_mul_le {z : E2} (hz : z ∈ unitSquareIoo) :
    p3Density2D z * ∑ k : Fin 5, |(p3Rule2D z).weights k| ≤ 16 := by
  have hz_ne := unitSquareIoo_ne_zero hz
  have hz_norm : 0 < 3 * ‖z‖ ^ 2 := mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hz_ne) 2)
  have hnorm2 : ‖z‖ ^ 2 ≤ 2 := by
    rw [mem_unitSquareIoo_iff] at hz
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hd_pos : 0 < p3Density2D z := by
    rw [p3Density2D_def]; exact mul_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hz_ne) 2)
  have hsum : ∑ k : Fin 5, |(p3Rule2D z).weights k| =
      4 * |2 / (3 * ‖z‖ ^ 2)| + |4 - 8 / (3 * ‖z‖ ^ 2)| := by
    rw [Fin.sum_univ_five, p3Rule2D_def]; dsimp; ring
  have hmul1 : p3Density2D z * (2 / (3 * ‖z‖ ^ 2)) = 1 := by
    rw [p3Density2D_def]; field_simp [hz_norm.ne']
  have hmul4 : p3Density2D z * |4 - 8 / (3 * ‖z‖ ^ 2)| = |6 * ‖z‖ ^ 2 - 4| := by
    rw [← abs_of_pos hd_pos, ← abs_mul]
    congr 1; rw [p3Density2D_def]; field_simp [hz_norm.ne']; ring
  rw [hsum, abs_of_nonneg (by positivity : 0 ≤ 2 / (3 * ‖z‖ ^ 2)), mul_add, ← mul_assoc,
    mul_comm (p3Density2D z) 4, mul_assoc, hmul1, hmul4]
  have hbd : |6 * ‖z‖ ^ 2 - 4| ≤ 8 := abs_le.mpr ⟨by linarith [sq_nonneg ‖z‖], by linarith⟩
  linarith

private lemma continuousOn_p3Rule3D_eval_of_continuousOn {f : E^3 → ℝ}
    (hf : ContinuousOn f (Quadrature.symmCube 3)) :
    ContinuousOn (fun p : ℝ × E2 ↦ (p3Rule3D p.1 p.2).eval f)
      (Set.Ioo (0 : ℝ) 1 ×ˢ unitSquareIoo) := by
  let S : Set (ℝ × E2) := Set.Ioo (0 : ℝ) 1 ×ˢ unitSquareIoo
  have h2d : ∀ {u : ℝ × E2 → ℝ}, Continuous u → (∀ p ∈ S, u p ∈ Set.Icc (-1 : ℝ) 1) →
      ContinuousOn (fun p : ℝ × E2 ↦ (p3Rule2D p.2).eval fun yz ↦ f (lift3 (u p) yz)) S := by
    intro u hu huc
    have hcomp : ∀ {w : ℝ × E2 → E2}, Continuous w → (∀ p ∈ S, w p ∈ Quadrature.symmCube 2) →
        ContinuousOn (fun p : ℝ × E2 ↦ f (lift3 (u p) (w p))) S := fun hw hwc ↦
      hf.comp (continuous_lift3.comp (hu.prodMk hw)).continuousOn
        fun p hp ↦ lift3_mem_symmCube_iff.mpr ⟨huc p hp, hwc p hp⟩
    have hc1 := hcomp continuous_snd fun p hp ↦ unitSquareIoo_mem_symmCube hp.2
    have hc2 := hcomp (w := fun p ↦ WithLp.toLp 2 ![-p.2 1, p.2 0])
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k ↦ by
        fin_cases k
        · exact ((EuclideanSpace.proj 1).continuous.comp continuous_snd).neg
        · exact (EuclideanSpace.proj 0).continuous.comp continuous_snd))
      fun p hp ↦ by
        simpa [p3Rule2D_def] using p3Rule2D_node_mem_symmCube (unitSquareIoo_mem_symmCube hp.2) 1
    have hc3 := hcomp (w := fun p ↦ WithLp.toLp 2 ![p.2 1, -p.2 0])
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun k ↦ by
        fin_cases k
        · exact (EuclideanSpace.proj 1).continuous.comp continuous_snd
        · exact ((EuclideanSpace.proj 0).continuous.comp continuous_snd).neg))
      fun p hp ↦ by
        simpa [p3Rule2D_def] using p3Rule2D_node_mem_symmCube (unitSquareIoo_mem_symmCube hp.2) 2
    have hc4 := hcomp continuous_snd.neg fun p hp ↦
      Quadrature.neg_mem_symmCube_iff.mpr (unitSquareIoo_mem_symmCube hp.2)
    have hc5 := hcomp continuous_const fun _ _ ↦ zero_mem_symmCube 2
    simp_rw [p3Rule2D_eval]
    refine ContinuousOn.add (ContinuousOn.div ?_ ?_ fun p hp ↦ ?_) (continuousOn_const.mul hc5)
    · exact continuousOn_const.mul
        ((((hc1.add hc2).add hc3).add hc4).sub (continuousOn_const.mul hc5))
    · exact continuousOn_const.mul ((continuous_norm.comp continuous_snd).continuousOn.pow 2)
    · exact mul_ne_zero (by norm_num)
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (unitSquareIoo_ne_zero hp.2)))
  have hp1 := h2d continuous_fst fun p hp ↦ Ioo01_subset_Icc_symm hp.1
  have hp0 := h2d (u := fun _ ↦ 0) continuous_const fun _ _ ↦ by norm_num
  have hpm := h2d (u := fun p ↦ -p.1) continuous_fst.neg fun p hp ↦
    show (-p.1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 from
      ⟨by linarith [(Ioo01_subset_Icc_symm hp.1).2], by linarith [(Ioo01_subset_Icc_symm hp.1).1]⟩
  simp_rw [p3Rule3D_eval, p3Rule1D_eval]
  refine ContinuousOn.add (ContinuousOn.div ?_ ?_ fun p hp ↦ ?_) (continuousOn_const.mul hp0)
  · exact (hp1.sub (continuousOn_const.mul hp0)).add hpm
  · exact continuousOn_const.mul (continuous_fst.continuousOn.pow 2)
  · have := hp.1.1; positivity

/-- Unbiasedness of `p3Measure3D` on $[-1, 1]^3$ for every continuous function. -/
theorem isUnbiased_p3Measure3D_of_continuousOn {f : E^3 → ℝ}
    (hf : ContinuousOn f (Quadrature.symmCube 3)) :
    Integrable (fun ξ ↦ ξ.eval f) p3Measure3D ∧
      ∫ ξ, ξ.eval f ∂p3Measure3D = ∫ x in Quadrature.symmCube 3, f x := by
  have hemb := measurableEmbedding_p3Rule3D
  let S : Set (ℝ × E2) := Set.Ioo (0 : ℝ) 1 ×ˢ unitSquareIoo
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_unitSquareIoo
  have hsub_S : S ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Quadrature.symmCube 2 :=
    fun p hp ↦ ⟨Set.Ioo_subset_Icc_self hp.1, unitSquareIoo_mem_symmCube hp.2⟩
  have hS_fin : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsub_S).trans_lt
      (isCompact_Icc.prod (Quadrature.isCompact_symmCube 2)).measure_lt_top⟩
  have hdens_m : AEMeasurable (fun p : ℝ × E2 ↦ ENNReal.ofReal (p3Density3D p))
      (volume.restrict S) := continuous_p3Density3D.aemeasurable.ennreal_ofReal
  have hdens_top : ∀ᵐ p ∂(volume.restrict S), ENNReal.ofReal (p3Density3D p) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  obtain ⟨M, hM⟩ := (Quadrature.isCompact_symmCube 3).exists_bound_of_continuousOn hf
  have hM_nn : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0 (zero_mem_symmCube 3))
  have hcont_smul : ContinuousOn
      (fun p : ℝ × E2 ↦ (ENNReal.ofReal (p3Density3D p)).toReal • (p3Rule3D p.1 p.2).eval f) S :=
    (continuous_p3Density3D.continuousOn.congr fun p _ ↦
      ENNReal.toReal_ofReal (p3Density3D_nonneg p)).smul
      (continuousOn_p3Rule3D_eval_of_continuousOn hf)
  have hint_prod : Integrable (fun p : ℝ × E2 ↦ (p3Rule3D p.1 p.2).eval f) p3SampleMeasure3D := by
    rw [p3SampleMeasure3D_eq_withDensity,
      integrable_withDensity_iff_integrable_smul₀' hdens_m hdens_top]
    refine Integrable.of_bound (hcont_smul.aestronglyMeasurable hS_meas) (96 * M) ?_
    filter_upwards [ae_restrict_mem hS_meas] with p hp
    have hsupp := supportedIn_p3Rule3D
      (Ioo01_subset_Icc_symm hp.1) (unitSquareIoo_mem_symmCube hp.2)
    have heval_le : |(p3Rule3D p.1 p.2).eval f| ≤
        (∑ i : Fin 15, |(p3Rule3D p.1 p.2).weights i|) * M := by
      rw [Quadrature.QuadratureRule.eval_def, Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using hM _ (hsupp i)) (abs_nonneg _))
    have hsum_w : ∑ i : Fin 15, |(p3Rule3D p.1 p.2).weights i| =
        (∑ j : Fin 3, |(p3Rule1D p.1).weights j|) * (∑ k : Fin 5, |(p3Rule2D p.2).weights k|) := by
      rw [← (finProdFinEquiv (m := 3) (n := 5)).sum_comp, Fintype.sum_prod_type]
      simp_rw [p3Rule3D, Equiv.symm_apply_apply, abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.toReal_ofReal (p3Density3D_nonneg p)]
    refine (mul_le_mul_of_nonneg_left heval_le (p3Density3D_nonneg p)).trans ?_
    rw [hsum_w, show p3Density3D p *
        ((∑ j : Fin 3, |(p3Rule1D p.1).weights j|) *
          (∑ k : Fin 5, |(p3Rule2D p.2).weights k|) * M) =
        ((3 * p.1 ^ 2) * ∑ j : Fin 3, |(p3Rule1D p.1).weights j|) *
          (p3Density2D p.2 * ∑ k : Fin 5, |(p3Rule2D p.2).weights k|) * M by
      rw [p3Density3D_def, p3Density2D_def]; ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (abs_p3Rule1D_weights_mul_le hp.1)
      (abs_p3Rule2D_weights_mul_le hp.2) (mul_nonneg (by rw [p3Density2D_def]; positivity)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) (by norm_num)) hM_nn).trans_eq (by norm_num)
  refine ⟨by rwa [p3Measure3D_def, hemb.integrable_map_iff], ?_⟩
  rw [p3Measure3D_def, hemb.integral_map, p3SampleMeasure3D_def]
  rw [p3SampleMeasure3D_def] at hint_prod
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hslice : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      IntegrableOn (fun yz : E2 ↦ f (lift3 u yz)) (Quadrature.symmCube 2) volume := fun u hu ↦
    (hf.comp (continuous_lift3.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun yz hyz ↦ lift3_mem_symmCube_iff.mpr ⟨hu, hyz⟩).integrableOn_compact
      (Quadrature.isCompact_symmCube 2)
  have h1_mem : ∀ᵐ t ∂p3SampleMeasure1D, t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [p3SampleMeasure1D_def]
    refine (ae_withDensity_iff
      ((by fun_prop : Continuous fun t : ℝ ↦ 3 * t ^ 2).measurable.ennreal_ofReal)).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht _; exact ht
  have hinner_eq : ∀ᵐ t ∂p3SampleMeasure1D,
      (∫ z, (p3Rule3D t z).eval f ∂p3SampleMeasure2D) =
        (p3Rule1D t).eval fun s ↦ ∫ yz in Quadrature.symmCube 2, f (lift3 (s 0) yz) := by
    filter_upwards [h1_mem] with t ht
    have hterm_int : ∀ j : Fin 3, Integrable (fun z : E2 ↦ (p3Rule1D t).weights j *
        (p3Rule2D z).eval fun yz ↦ f (lift3 (((p3Rule1D t).nodes j) 0) yz)) p3SampleMeasure2D :=
      fun j ↦ by
        have hunb2 := (isUnbiasedRule_p3Measure2D _
          (hslice _ (p3Rule1D_node_zero_mem_Icc (Ioo01_subset_Icc_symm ht) j))).1
        rw [p3Measure2D_def] at hunb2
        exact ((integrable_map_measure hunb2.aestronglyMeasurable
          measurable_p3Rule2D.aemeasurable).mp hunb2).const_mul _
    rw [show (fun z : E2 ↦ (p3Rule3D t z).eval f) = fun z ↦ ∑ j : Fin 3, (p3Rule1D t).weights j *
          (p3Rule2D z).eval fun yz ↦ f (lift3 (((p3Rule1D t).nodes j) 0) yz) from
        funext fun z ↦ by rw [p3Rule3D_eval, Quadrature.QuadratureRule.eval_def]; rfl,
      integral_finsetSum Finset.univ fun j _ ↦ hterm_int j, Quadrature.QuadratureRule.eval_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    have hunb2 := isUnbiasedRule_p3Measure2D _
      (hslice _ (p3Rule1D_node_zero_mem_Icc (Ioo01_subset_Icc_symm ht) j))
    rw [p3Measure2D_def] at hunb2
    have hmap2 := (integral_map measurable_p3Rule2D.aemeasurable
      hunb2.1.aestronglyMeasurable).symm.trans hunb2.2
    change (p3Rule1D t).weights j * ∫ z, (p3Rule2D z).eval _ ∂p3SampleMeasure2D = _
    rw [hmap2]
  rw [integral_congr_ae hinner_eq]
  have hf_int3 : IntegrableOn f (Quadrature.symmCube 3) volume :=
    hf.integrableOn_compact (Quadrature.isCompact_symmCube 3)
  have hunb1 := isUnbiasedRule_p3Measure1D _
    ((integrable_split13_of_integrableOn hf_int3).integral_prod_left)
  rw [p3Measure1D_def] at hunb1
  have hmap1 := (integral_map measurable_p3Rule1D.aemeasurable
    hunb1.1.aestronglyMeasurable).symm.trans hunb1.2
  change (∫ t, (p3Rule1D t).eval (fun s ↦ ∫ yz in Quadrature.symmCube 2, f (lift3 (s 0) yz))
    ∂p3SampleMeasure1D) = _
  rw [hmap1, (setIntegral_symmCube3_eq_iterated hf_int3).1]

private lemma volume_coord_eq_zero_three (i : Fin 3) (c : ℝ) :
    volume {x : E^3 | x i = c} = 0 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i)
  have hpi : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i)
      volume (volume.prod volume) := by
    simpa [Measure.volume_eq_prod] using volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i
  have hmp : MeasurePreserving e (volume : Measure (E^3)) (volume.prod volume) :=
    hpi.comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))
  have hpre : {x : E^3 | x i = c} = e ⁻¹' (({c} : Set ℝ) ×ˢ Set.univ) := by ext x; simp [e]
  rw [hpre, hmp.measure_preimage
    ((MeasurableSet.singleton c).prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod]
  simp

/-- **Non-unbiasedness of `p3Measure3D` on general $L^1([-1, 1]^3)$ functions**: the witness
$f_0(x_0, x_1, x_2) = \mathbf{1}_{x_0 = 0,\; x_1, x_2 \in (0, 1)} \, x_1^{-1}$ vanishes
a.e. on $[-1, 1]^3$ (hence is integrable), yet $\xi \mapsto Q(\xi, f_0)$ fails to be
`p3Measure3D`-integrable because the center node of `p3Rule1D` samples the hyperplane
$\{x_0 = 0\}$. -/
theorem not_isUnbiasedRule_p3Measure3D :
    ¬ Quadrature.IsUnbiasedRule p3Measure3D (Quadrature.symmCube 3) := by
  intro hunb
  let f0 : E^3 → ℝ := fun x ↦
    if x 0 = 0 ∧ x 1 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 2 ∈ Set.Ioo (0 : ℝ) 1 then (x 1)⁻¹ else 0
  have hae0 : f0 =ᵐ[volume] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := {x : E^3 | x 0 = 0}) (fun x hx ↦ ?_)
      (volume_coord_eq_zero_three 0 0)
    by_contra hx0; apply hx; change f0 x = 0; dsimp only [f0]; rw [ite_eq_right_iff]
    intro h; exact absurd h.1 hx0
  have hint_eval := (hunb f0 ((integrableOn_zero (μ := volume)
    (s := Quadrature.symmCube 3)).congr_fun_ae (ae_restrict_of_ae hae0.symm))).1
  rw [p3Measure3D_def, measurableEmbedding_p3Rule3D.integrable_map_iff,
    p3SampleMeasure3D_eq_withDensity] at hint_eval
  let S : Set (ℝ × E2) := Set.Ioo (0 : ℝ) 1 ×ˢ unitSquareIoo
  rw [integrable_withDensity_iff_integrable_smul₀'
    continuous_p3Density3D.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint_eval
  have heq_eval : ∀ p ∈ S,
      (ENNReal.ofReal (p3Density3D p)).toReal • (p3Rule3D p.1 p.2).eval f0 =
        (6 * p.1 ^ 2 - 2) * (p.2 0)⁻¹ := by
    rintro ⟨t, z⟩ ⟨ht, hz⟩
    have ht_ne : t ≠ 0 := ht.1.ne'
    have hzm := mem_unitSquareIoo_iff.mp hz
    have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr (unitSquareIoo_ne_zero hz)
    have hkill0 : ∀ w : E2, ¬ (w 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ w 1 ∈ Set.Ioo (0 : ℝ) 1) →
        f0 (lift3 0 w) = 0 := fun w hw ↦ by
      dsimp only [f0]; rw [lift3_apply_zero, lift3_apply_one, lift3_apply_two, ite_eq_right_iff]
      intro h; exact absurd ⟨h.2.1, h.2.2⟩ hw
    have h2 : (p3Rule2D z).eval (fun w ↦ f0 (lift3 0 w)) = (2 / (3 * ‖z‖ ^ 2)) * (z 0)⁻¹ := by
      rw [p3Rule2D_eval]
      have hf_z : f0 (lift3 0 z) = (z 0)⁻¹ := by
        dsimp only [f0]; rw [lift3_apply_zero, lift3_apply_one, lift3_apply_two]
        exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, hzm.1, hzm.2⟩ h
      rw [hf_z,
        hkill0 _ (fun h ↦ by change (-z 1) ∈ Set.Ioo 0 1 ∧ z 0 ∈ Set.Ioo 0 1 at h
                             linarith [h.1.1, hzm.2.1]),
        hkill0 _ (fun h ↦ by change z 1 ∈ Set.Ioo 0 1 ∧ (-z 0) ∈ Set.Ioo 0 1 at h
                             linarith [h.2.1, hzm.1.1]),
        hkill0 _ (fun h ↦ by change (-z 0) ∈ Set.Ioo 0 1 ∧ (-z 1) ∈ Set.Ioo 0 1 at h
                             linarith [h.1.1, hzm.1.1]),
        hkill0 _ (fun h ↦ by change (0 : ℝ) ∈ Set.Ioo 0 1 ∧ (0 : ℝ) ∈ Set.Ioo 0 1 at h
                             linarith [h.1.1])]
      ring
    have h1_off : ∀ s : ℝ, s ≠ 0 → (p3Rule2D z).eval (fun w ↦ f0 (lift3 s w)) = 0 := fun s hs ↦ by
      rw [p3Rule2D_eval]; simp_rw [show ∀ w : E2, f0 (lift3 s w) = 0 from fun w ↦ by
        dsimp only [f0]; rw [lift3_apply_zero, ite_eq_right_iff]; exact fun h ↦ absurd h.1 hs]; ring
    have hev : (p3Rule3D t z).eval f0 =
        (2 - 2 / (3 * t ^ 2)) * (2 / (3 * ‖z‖ ^ 2) * (z 0)⁻¹) := by
      rw [p3Rule3D_eval, Quadrature.QuadratureRule.eval_def, Fin.sum_univ_three, p3Rule1D_def]
      change (1 / (3 * t ^ 2)) * (p3Rule2D z).eval (fun w ↦ f0 (lift3 t w)) +
        (2 - 2 / (3 * t ^ 2)) * (p3Rule2D z).eval (fun w ↦ f0 (lift3 0 w)) +
        (1 / (3 * t ^ 2)) * (p3Rule2D z).eval (fun w ↦ f0 (lift3 (-t) w)) = _
      rw [h1_off t ht_ne, h1_off (-t) (neg_ne_zero.mpr ht_ne), h2]; ring
    rw [ENNReal.toReal_ofReal (p3Density3D_nonneg (t, z)), smul_eq_mul, hev, p3Density3D_def]
    field_simp [ht_ne, hzn]; ring
  have hint_prod2 : Integrable (fun p : ℝ × E2 ↦ (6 * p.1 ^ 2 - 2) * (p.2 0)⁻¹)
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict unitSquareIoo)) := by
    rw [Measure.prod_restrict]
    exact hint_eval.congr (ae_restrict_of_forall_mem
      (measurableSet_Ioo.prod measurableSet_unitSquareIoo) heq_eval)
  have hae_z := (integrable_prod_iff hint_prod2.aestronglyMeasurable).mp hint_prod2 |>.1
  obtain ⟨t, ht, hint_z⟩ : ∃ t ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Integrable (fun z : E2 ↦ (6 * t ^ 2 - 2) * (z 0)⁻¹) (volume.restrict unitSquareIoo) := by
    by_contra hnone; push Not at hnone
    have hnull := measure_mono_null (fun t ht ↦ hnone t ht) (ae_iff.mp hae_z)
    rw [Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right (by norm_num)), Real.volume_Ioo] at hnull
    norm_num at hnull
  have hne : 6 * t ^ 2 - 2 ≠ 0 := by nlinarith [ht.1, ht.2]
  have hint_inv_e2 : IntegrableOn (fun z : E2 ↦ (z 0)⁻¹) unitSquareIoo volume :=
    (hint_z.const_mul (6 * t ^ 2 - 2)⁻¹).congr (ae_restrict_of_forall_mem
      measurableSet_unitSquareIoo fun z _ ↦ by simp [inv_mul_cancel_left₀ hne])
  let p2m : E2 ≃ᵐ ℝ × ℝ := (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hmp2 : MeasurePreserving p2m volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hpre2 : p2m.symm ⁻¹' unitSquareIoo = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
    ext q; simp [p2m, mem_unitSquareIoo_iff]
  have hint_p2 : Integrable (fun q : ℝ × ℝ ↦ q.1⁻¹)
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hpre2]
    exact (((hmp2.symm p2m).integrableOn_comp_preimage p2m.symm.measurableEmbedding).mpr
      hint_inv_e2).congr_fun (fun q _ ↦ by simp [p2m])
      (measurableSet_unitSquareIoo.preimage p2m.symm.measurable)
  have hint_x : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo 0 1) volume := by
    have : (ae (volume.restrict (Set.Ioo (0 : ℝ) 1))).NeBot :=
      ae_neBot.mpr (by simp [Real.volume_Ioo])
    exact ((integrable_prod_iff' hint_p2.aestronglyMeasurable).mp hint_p2 |>.1).exists.choose_spec
  have hnot_ii : ¬ IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 := by
    rw [intervalIntegrable_inv_iff]; push Not; exact ⟨zero_ne_one, by simp [Set.uIcc]⟩
  exact hnot_ii ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint_x)

/-! ### 3. Uniform $C^4([-1, 1]^3)$ Master-Element Error Bound -/

private lemma symmetric_second_diff_eq_integral {g g' g'' : ℝ → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hg' : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt g (g' u) (Set.Icc (-1) 1) u)
    (hg'' : ∀ u ∈ Set.Icc (-1 : ℝ) 1, HasDerivWithinAt g' (g'' u) (Set.Icc (-1) 1) u)
    (hc'' : ContinuousOn g'' (Set.Icc (-1 : ℝ) 1)) :
    g t - 2 * g 0 + g (-t) = ∫ u in (0 : ℝ)..t, (t - u) * (g'' u + g'' (-u)) := by
  have hsub_pos : Set.uIcc 0 t ⊆ Set.Icc (-1 : ℝ) 1 :=
    (Set.uIcc_of_le ht0).symm ▸ Set.Icc_subset_Icc (by norm_num) ht1
  have hc'_pos : ContinuousOn g' (Set.Icc (-1 : ℝ) 1) := fun u hu ↦ (hg'' u hu).continuousWithinAt
  have hftc_sub : ∀ {a b : ℝ}, a ≤ b → Set.Icc a b ⊆ Set.Icc (-1 : ℝ) 1 →
      ∫ u in a..b, g' u = g b - g a := fun {a b} hab hsub ↦
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
      (fun u hu ↦ (hg' u (hsub hu)).continuousWithinAt.mono hsub)
      (fun u hu ↦ (hg' u (hsub (Set.Ioo_subset_Icc_self hu))).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds
          (lt_of_le_of_lt (hsub ⟨le_rfl, hab⟩).1 hu.1)
          (lt_of_lt_of_le hu.2 (hsub ⟨hab, le_rfl⟩).2))))
      (ContinuousOn.intervalIntegrable ((Set.uIcc_of_le hab).symm ▸ hc'_pos.mono hsub))
  have hneg_map : MapsTo (fun s : ℝ ↦ -s) (Set.uIcc 0 t) (Set.Icc (-1) 1) :=
    fun s hs ↦ ⟨by linarith [(hsub_pos hs).2], by linarith [(hsub_pos hs).1]⟩
  have hcomp_neg : ∫ u in (0 : ℝ)..t, g' (-u) = g 0 - g (-t) := by
    rw [intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) (f := g'), neg_zero,
      hftc_sub (by linarith) (Set.Icc_subset_Icc (by linarith) (by norm_num))]
  have hv : ∀ u ∈ Set.uIcc 0 t,
      HasDerivWithinAt (fun s : ℝ ↦ g' s - g' (-s)) (g'' u + g'' (-u)) (Set.uIcc 0 t) u :=
    fun u hu ↦ (((hg'' u (hsub_pos hu)).mono hsub_pos).sub
      ((hg'' (-u) (hneg_map hu)).comp u (hasDerivAt_neg u).hasDerivWithinAt hneg_map)).congr_deriv
      (by ring)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun u _ ↦ ((hasDerivAt_id u).const_sub t).hasDerivWithinAt) hv intervalIntegrable_const
    (((hc''.mono hsub_pos).add (hc''.comp continuous_neg.continuousOn hneg_map)).intervalIntegrable)
  simp only [id_eq] at hibp
  rw [show (t - t) * (g' t - g' (-t)) - (t - 0) * (g' 0 - g' (-0)) = 0 by simp] at hibp
  have hint_diff : ∫ x in (0 : ℝ)..t, (-1) * (g' x - g' (-x)) = -(g t - 2 * g 0 + g (-t)) := by
    simp_rw [neg_one_mul, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_sub (hc'_pos.mono hsub_pos).intervalIntegrable
      (show IntervalIntegrable (fun u ↦ g' (-u)) volume 0 t from
        (hc'_pos.comp continuous_neg.continuousOn hneg_map).intervalIntegrable),
      hftc_sub ht0 (Set.Icc_subset_Icc (by norm_num) ht1), hcomp_neg]; ring
  linarith

private lemma derivSupNormOn_affine_comp_le {m k : ℕ} {f : E^3 → ℝ}
    (hf : ContDiffOn ℝ k f (Quadrature.symmCube 3)) {S_in : Set (E^m)}
    (hS_ne : (interior S_in).Nonempty) (hS_uniq : UniqueDiffOn ℝ S_in)
    (v : E^3) (L : E^m →L[ℝ] E^3) (hL_norm : ‖L‖ ≤ 1)
    (hpre : L ⁻¹' ((-v) +ᵥ Quadrature.symmCube 3) = S_in) :
    ContDiffOn ℝ k (fun x : E^m ↦ f (v + L x)) S_in ∧
      Quadrature.derivSupNormOn S_in k (fun x : E^m ↦ f (v + L x)) ≤
        Quadrature.derivSupNormOn (Quadrature.symmCube 3) k f := by
  let S₃ := Quadrature.symmCube 3
  let U : Set (E^3) := (-v) +ᵥ S₃
  have hU_int : (interior U).Nonempty := by
    have h0 : (-v) +ᵥ interior S₃ = interior U := (Homeomorph.addLeft (-v)).image_interior S₃
    obtain ⟨x, hx⟩ := interior_symmCube_nonempty 3; exact ⟨(-v) + x, h0 ▸ Set.mem_image_of_mem _ hx⟩
  have hU_uniq : UniqueDiffOn ℝ U :=
    uniqueDiffOn_convex ((Quadrature.convex_symmCube 3).vadd (-v)) hU_int
  have hshift_smooth : ContDiffOn ℝ k (fun u : E^3 ↦ f (v + u)) U :=
    hf.comp (contDiff_const.add contDiff_id).contDiffOn fun u hu ↦ by
      rwa [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add] at hu
  refine ⟨(by
    change ContDiffOn ℝ k ((fun u : E^3 ↦ f (v + u)) ∘ L) S_in
    rw [← hpre]; exact hshift_smooth.comp_continuousLinearMap L), ?_⟩
  have hbdd := Quadrature.bddAbove_norm_iteratedFDerivWithin_of_isCompact
    (Quadrature.isCompact_symmCube 3) (uniqueDiffOn_symmCube 3) hf
  rw [Quadrature.derivSupNormOn_def]
  refine csSup_le ((hS_ne.mono interior_subset).image _) ?_
  rintro _ ⟨x, hx, rfl⟩; dsimp only
  have hL_in : L x ∈ U := by rwa [← Set.mem_preimage, hpre]
  have hchain : iteratedFDerivWithin ℝ k (fun x : E^m ↦ f (v + L x)) S_in x =
      (iteratedFDerivWithin ℝ k f S₃ (v + L x)).compContinuousLinearMap fun _ ↦ L := by
    change iteratedFDerivWithin ℝ k ((fun u : E^3 ↦ f (v + u)) ∘ L) S_in x = _
    conv_lhs => rw [← hpre]
    rw [L.iteratedFDerivWithin_comp_right hshift_smooth hU_uniq (hpre.symm ▸ hS_uniq) hL_in le_rfl,
      iteratedFDerivWithin_comp_add_left,
      show v +ᵥ U = S₃ by ext z; simp [U]]
  rw [hchain]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_fin]
  have hs3 : v + L x ∈ S₃ := by
    simpa [U, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] using hL_in
  exact (mul_le_mul (Quadrature.norm_iteratedFDerivWithin_le_derivSupNormOn_of_bddAbove hbdd hs3)
    (pow_le_one₀ (norm_nonneg _) hL_norm) (pow_nonneg (norm_nonneg _) _)
    (Quadrature.derivSupNormOn_nonneg _ _ _)).trans_eq (mul_one _)

private lemma derivSupNormOn_lift_slice_le {f : E^3 → ℝ} {k : ℕ}
    (hf : ContDiffOn ℝ k f (Quadrature.symmCube 3)) {yz : E2} (hyz : yz ∈ Quadrature.symmCube 2) :
    ContDiffOn ℝ k (fun s : E^1 ↦ f (lift3 (s 0) yz)) (Quadrature.symmCube 1) ∧
      Quadrature.derivSupNormOn (Quadrature.symmCube 1) k (fun s : E^1 ↦ f (lift3 (s 0) yz)) ≤
        Quadrature.derivSupNormOn (Quadrature.symmCube 3) k f := by
  let L : E^1 →L[ℝ] E^3 :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 (1 : ℝ)) ∘L
      ((ContinuousLinearMap.proj (0 : Fin 1)).comp
        (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap)
  have hL_apply : ∀ s : E^1, L s = lift3 (s 0) 0 := fun s ↦ by apply ext_e3 <;> simp [L]
  have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ by
    rw [hL_apply, norm_lift3_sub_zero_eq, one_mul]
  have hpre : L ⁻¹' ((-lift3 0 yz) +ᵥ Quadrature.symmCube 3) = Quadrature.symmCube 1 := by
    ext s; rw [Set.mem_preimage, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, hL_apply]
    rw [show lift3 0 yz + lift3 (s 0) 0 = lift3 (s 0) yz by apply ext_e3 <;> simp,
      lift3_mem_symmCube_iff]
    simp only [hyz, and_true, Quadrature.mem_symmCube_iff, Set.mem_Icc]
    exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩
  have hres := derivSupNormOn_affine_comp_le hf (interior_symmCube_nonempty 1)
    (uniqueDiffOn_symmCube 1) (lift3 0 yz) L hL_norm hpre
  rwa [show (fun s : E^1 ↦ f (lift3 0 yz + L s)) = fun s ↦ f (lift3 (s 0) yz) by
    ext s; congr 1; rw [hL_apply]; apply ext_e3 <;> simp] at hres

private lemma derivSupNormOn_lift_plane_le {g : E^3 → ℝ} {k : ℕ}
    (hg : ContDiffOn ℝ k g (Quadrature.symmCube 3)) {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    ContDiffOn ℝ k (fun yz : E2 ↦ g (lift3 u yz)) (Quadrature.symmCube 2) ∧
      Quadrature.derivSupNormOn (Quadrature.symmCube 2) k (fun yz : E2 ↦ g (lift3 u yz)) ≤
        Quadrature.derivSupNormOn (Quadrature.symmCube 3) k g := by
  let L : E2 →L[ℝ] E^3 :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ∘L
      ((ContinuousLinearMap.proj (0 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)) +
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∘L
      ((ContinuousLinearMap.proj (1 : Fin 2)).comp
        (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap))
  have hL_apply : ∀ yz : E2, L yz = lift3 0 yz := fun yz ↦ by apply ext_e3 <;> simp [L]
  have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun yz ↦ by
    rw [hL_apply, norm_lift3_zero_eq, one_mul]
  have hpre : L ⁻¹' ((-lift3 u 0) +ᵥ Quadrature.symmCube 3) = Quadrature.symmCube 2 := by
    ext yz; rw [Set.mem_preimage, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, hL_apply]
    rw [show lift3 u 0 + lift3 0 yz = lift3 u yz by apply ext_e3 <;> simp, lift3_mem_symmCube_iff]
    exact and_iff_right hu
  have hres := derivSupNormOn_affine_comp_le hg (interior_symmCube_nonempty 2)
    (uniqueDiffOn_symmCube 2) (lift3 u 0) L hL_norm hpre
  rwa [show (fun yz : E2 ↦ g (lift3 u 0 + L yz)) = fun yz ↦ g (lift3 u yz) by
    ext yz; congr 1; rw [hL_apply]; apply ext_e3 <;> simp] at hres

/-- Uniform $C^4([-1, 1]^3)$ master-element error bound for `p3Rule3D t z` ($t \in (0, 1)$,
$z \in [-1, 1]^2 \setminus \{0\}$), avoiding the $1 / (t^2 \|z\|^2)$ singularity with explicit
constant $8 / 45 + 16 / 9 + 8 / 9 = 128 / 45$. -/
theorem p3Rule3D_master_c4_bound {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    {z : E2} (hz0 : z ≠ 0) (hz : z ∈ Quadrature.symmCube 2) {f : E^3 → ℝ}
    (hf : ContDiffOn ℝ 4 f (Quadrature.symmCube 3)) :
    |(p3Rule3D t z).eval f - ∫ x in Quadrature.symmCube 3, f x| ≤
      (128 / 45 : ℝ) * Quadrature.derivSupNormOn (Quadrature.symmCube 3) 4 f := by
  let S₁ := Quadrature.symmCube 1
  let S₂ := Quadrature.symmCube 2
  let S₃ := Quadrature.symmCube 3
  let M := Quadrature.derivSupNormOn S₃ 4 f
  have hU₃ : UniqueDiffOn ℝ S₃ := uniqueDiffOn_symmCube 3
  have hf_int : IntegrableOn f S₃ volume :=
    hf.continuousOn.integrableOn_compact (Quadrature.isCompact_symmCube 3)
  have hslice_int : ∀ (g : E^3 → ℝ), ContDiffOn ℝ 2 g S₃ → ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      IntegrableOn (fun yz : E2 ↦ g (lift3 u yz)) S₂ volume := fun g hg u hu ↦
    (hg.continuousOn.comp
      (continuous_lift3.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun yz hyz ↦ lift3_mem_symmCube_iff.mpr ⟨hu, hyz⟩).integrableOn_compact
      (Quadrature.isCompact_symmCube 2)
  let I₂ : ℝ → ℝ := fun s ↦ ∫ yz in S₂, f (lift3 s yz)
  let Φ : ℝ → ℝ := fun s ↦ (p3Rule2D z).eval (fun yz ↦ f (lift3 s yz)) - I₂ s
  have hsplit : (p3Rule3D t z).eval f - ∫ x in S₃, f x =
      (p3Rule1D t).eval (fun s ↦ Φ (s 0)) +
        ((p3Rule1D t).eval (fun s ↦ I₂ (s 0)) - ∫ x in S₃, f x) := by
    rw [p3Rule3D_eval]
    have hadd : (fun s : E^1 ↦ (p3Rule2D z).eval fun yz ↦
          f (WithLp.toLp 2 ![s 0, yz 0, yz 1])) =
        fun s : E^1 ↦ Φ (s 0) + I₂ (s 0) := by ext s; dsimp only [Φ, I₂, lift3]; ring
    rw [hadd, Quadrature.QuadratureRule.eval_add]; ring
  have hT2_bound : |(p3Rule1D t).eval (fun s ↦ I₂ (s 0)) - ∫ x in S₃, f x| ≤ (8 / 45 : ℝ) * M := by
    have hq_j : ∀ j : Fin 3, IntegrableOn (fun yz : E2 ↦
        (p3Rule1D t).weights j * f (lift3 (((p3Rule1D t).nodes j) 0) yz)) S₂ volume := fun j ↦
      (hslice_int f (hf.of_le (by norm_num)) _
        (p3Rule1D_node_zero_mem_Icc (Ioo01_subset_Icc_symm ht) j)).const_mul _
    have hq_swap : (p3Rule1D t).eval (fun s ↦ I₂ (s 0)) =
        ∫ yz in S₂, (p3Rule1D t).eval (fun s ↦ f (lift3 (s 0) yz)) := by
      rw [Quadrature.QuadratureRule.eval_def]; dsimp only [I₂]; simp_rw [← integral_const_mul]
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hq_j j]
      exact setIntegral_congr_fun (Quadrature.measurableSet_symmCube 2) fun yz _ ↦
        by rw [Quadrature.QuadratureRule.eval_def]
    have hint_p1 : IntegrableOn (fun yz : E2 ↦ (p3Rule1D t).eval (fun s ↦ f (lift3 (s 0) yz)))
        S₂ volume := by
      rw [show (fun yz : E2 ↦ (p3Rule1D t).eval (fun s ↦ f (lift3 (s 0) yz))) = fun yz ↦
          ∑ j : Fin 3, (p3Rule1D t).weights j * f (lift3 (((p3Rule1D t).nodes j) 0) yz) by
        ext yz; rw [Quadrature.QuadratureRule.eval_def]]
      exact integrable_finsetSum Finset.univ fun j _ ↦ hq_j j
    have hint_p2 : IntegrableOn (fun yz : E2 ↦ ∫ s in S₁, f (lift3 (s 0) yz)) S₂ volume :=
      (integrable_split13_of_integrableOn hf_int).integral_prod_right
    rw [hq_swap, (setIntegral_symmCube3_eq_iterated hf_int).2, ← integral_sub hint_p1 hint_p2,
      ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on (hint_p1.sub hint_p2).norm
      (integrableOn_const (C := (2 / 45 : ℝ) * M)
        (by rw [Quadrature.volume_symmCube]; exact ENNReal.ofReal_ne_top))
      (Quadrature.measurableSet_symmCube 2) fun yz hyz ↦ ?_).trans_eq ?_
    · rw [Real.norm_eq_abs]
      obtain ⟨hsmooth, hnorm_le⟩ := derivSupNormOn_lift_slice_le hf hyz
      exact (p3Rule1D_master_error_bound ht hsmooth).trans
        (mul_le_mul_of_nonneg_left hnorm_le (by norm_num))
    · rw [setIntegral_const, Measure.real, Quadrature.volume_symmCube_toReal, smul_eq_mul]; ring
  have hPhi0_bound : 2 * |Φ 0| ≤ (16 / 9 : ℝ) * M := by
    obtain ⟨hsmooth, hnorm_le⟩ :=
      derivSupNormOn_lift_plane_le hf (by norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1)
    have hbd := (p3Rule2D_master_c4_bound hz0 hz hsmooth).trans
      (mul_le_mul_of_nonneg_left hnorm_le (by norm_num))
    change 2 * |Φ 0| ≤ (16 / 9 : ℝ) * M; dsimp only [Φ, I₂] at hbd ⊢; linarith
  let e0 : E^3 := EuclideanSpace.single 0 1
  let df1 : E^3 → ℝ := fun x ↦ fderivWithin ℝ f S₃ x e0
  let df2 : E^3 → ℝ := fun x ↦ fderivWithin ℝ df1 S₃ x e0
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hdf1_smooth : ContDiffOn ℝ 3 df1 S₃ :=
    (ContinuousLinearMap.apply ℝ ℝ e0).contDiff.comp_contDiffOn
      (hf.fderivWithin hU₃ (by norm_num : (3 : ℕ∞ω) + 1 ≤ 4))
  have hdf2_smooth : ContDiffOn ℝ 2 df2 S₃ :=
    (ContinuousLinearMap.apply ℝ ℝ e0).contDiff.comp_contDiffOn
      (hdf1_smooth.fderivWithin hU₃ (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3))
  have hdf2_norm : Quadrature.derivSupNormOn S₃ 2 df2 ≤ M := by
    have hbdd := Quadrature.bddAbove_norm_iteratedFDerivWithin_of_isCompact
      (Quadrature.isCompact_symmCube 3) hU₃ hf
    rw [Quadrature.derivSupNormOn_def]
    refine csSup_le ((interior_symmCube_nonempty 3).mono interior_subset |>.image _) ?_
    rintro _ ⟨x, hx, rfl⟩; dsimp only
    have hf' := hf.fderivWithin hU₃ (by norm_num : (3 : ℕ∞ω) + 1 ≤ 4)
    have hdf1' := hdf1_smooth.fderivWithin hU₃ (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)
    calc ‖iteratedFDerivWithin ℝ 2 df2 S₃ x‖
        ≤ ‖e0‖ * ‖iteratedFDerivWithin ℝ 2 (fderivWithin ℝ df1 S₃) S₃ x‖ :=
          norm_iteratedFDerivWithin_clm_apply_const (n := 2) (c := e0) (hdf1' x hx) hU₃ hx
            (by norm_num)
      _ = ‖iteratedFDerivWithin ℝ 3 df1 S₃ x‖ := by
          rw [he0_norm, one_mul, norm_iteratedFDerivWithin_fderivWithin hU₃ hx]
      _ ≤ ‖e0‖ * ‖iteratedFDerivWithin ℝ 3 (fderivWithin ℝ f S₃) S₃ x‖ :=
          norm_iteratedFDerivWithin_clm_apply_const (n := 3) (c := e0) (hf' x hx) hU₃ hx
            (by norm_num)
      _ = ‖iteratedFDerivWithin ℝ 4 f S₃ x‖ := by
          rw [he0_norm, one_mul, norm_iteratedFDerivWithin_fderivWithin hU₃ hx]
      _ ≤ M := Quadrature.norm_iteratedFDerivWithin_le_derivSupNormOn_of_bddAbove hbdd hx
  have hdiff_id : ∀ yz ∈ S₂,
      f (lift3 t yz) - 2 * f (lift3 0 yz) + f (lift3 (-t) yz) =
        ∫ u in (0 : ℝ)..t, (t - u) * (df2 (lift3 u yz) + df2 (lift3 (-u) yz)) := fun yz hyz ↦ by
    have hmaps : MapsTo (fun u : ℝ ↦ lift3 u yz) (Set.Icc (-1) 1) S₃ :=
      fun u hu ↦ lift3_mem_symmCube_iff.mpr ⟨hu, hyz⟩
    have hγ : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ lift3 s yz) e0 u := fun u ↦ by
      rw [show (fun s : ℝ ↦ lift3 s yz) = fun s : ℝ ↦ lift3 0 yz + s • e0 by
        ext s k; fin_cases k <;> simp [e0]]
      simpa using ((hasDerivAt_id u).smul_const e0).const_add (lift3 0 yz)
    exact symmetric_second_diff_eq_integral ht.1.le ht.2.le
      (fun u hu ↦ ((hf.differentiableOn (by norm_num) _
        (hmaps hu)).hasFDerivWithinAt).comp_hasDerivWithinAt u (hγ u).hasDerivWithinAt hmaps)
      (fun u hu ↦ ((hdf1_smooth.differentiableOn (by norm_num) _
        (hmaps hu)).hasFDerivWithinAt).comp_hasDerivWithinAt u (hγ u).hasDerivWithinAt hmaps)
      (hdf2_smooth.continuousOn.comp
        (continuous_lift3.comp (continuous_id.prodMk continuous_const)).continuousOn hmaps)
  have hPhi_diff_eq : Φ t - 2 * Φ 0 + Φ (-t) =
      ∫ u in (0 : ℝ)..t, (t - u) *
        (((p3Rule2D z).eval (fun yz ↦ df2 (lift3 u yz)) - ∫ yz in S₂, df2 (lift3 u yz)) +
          ((p3Rule2D z).eval (fun yz ↦ df2 (lift3 (-u) yz)) -
            ∫ yz in S₂, df2 (lift3 (-u) yz))) := by
    have hz_nodes := p3Rule2D_node_mem_symmCube hz
    have hcont_rect : ContinuousOn (fun p : ℝ × E2 ↦ (t - p.1) *
        (df2 (lift3 p.1 p.2) + df2 (lift3 (-p.1) p.2))) (Set.Icc 0 t ×ˢ S₂) := by
      have hc1 := hdf2_smooth.continuousOn.comp continuous_lift3.continuousOn
        fun (p : ℝ × E2) (hp : p ∈ Set.Icc 0 t ×ˢ S₂) ↦ lift3_mem_symmCube_iff.mpr
          ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2, ht.2]⟩, hp.2⟩
      have hc2 := hdf2_smooth.continuousOn.comp
        (continuous_lift3.comp (continuous_fst.neg.prodMk continuous_snd)).continuousOn
        fun (p : ℝ × E2) (hp : p ∈ Set.Icc 0 t ×ˢ S₂) ↦ lift3_mem_symmCube_iff.mpr
          ⟨show (-p.1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 from
            ⟨by linarith [hp.1.2, ht.2], by linarith [hp.1.1]⟩, hp.2⟩
      exact (continuous_const.sub continuous_fst).continuousOn.mul (hc1.add hc2)
    have hnode_ii : ∀ k : Fin 5, IntervalIntegrable (fun u : ℝ ↦ (t - u) *
        (df2 (lift3 u ((p3Rule2D z).nodes k)) + df2 (lift3 (-u) ((p3Rule2D z).nodes k))))
        volume 0 t := fun k ↦ ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le ht.1.le]
      exact hcont_rect.comp (continuous_id.prodMk continuous_const).continuousOn
        fun u hu ↦ ⟨hu, hz_nodes k⟩)
    have hq_eq : (p3Rule2D z).eval (fun yz ↦ f (lift3 t yz)) -
          2 * (p3Rule2D z).eval (fun yz ↦ f (lift3 0 yz)) +
          (p3Rule2D z).eval (fun yz ↦ f (lift3 (-t) yz)) =
        ∫ u in (0 : ℝ)..t, (t - u) *
          ((p3Rule2D z).eval (fun yz ↦ df2 (lift3 u yz)) +
            (p3Rule2D z).eval (fun yz ↦ df2 (lift3 (-u) yz))) := by
      have hlin : (p3Rule2D z).eval (fun yz ↦ f (lift3 t yz)) -
            2 * (p3Rule2D z).eval (fun yz ↦ f (lift3 0 yz)) +
            (p3Rule2D z).eval (fun yz ↦ f (lift3 (-t) yz)) =
          (p3Rule2D z).eval (fun yz ↦ f (lift3 t yz) - 2 * f (lift3 0 yz) + f (lift3 (-t) yz)) := by
        simp only [Quadrature.QuadratureRule.eval_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hlin, Quadrature.QuadratureRule.eval_def, show (∑ k : Fin 5, (p3Rule2D z).weights k *
          (f (lift3 t ((p3Rule2D z).nodes k)) - 2 * f (lift3 0 ((p3Rule2D z).nodes k)) +
            f (lift3 (-t) ((p3Rule2D z).nodes k)))) = ∑ k : Fin 5, ∫ u in (0 : ℝ)..t,
          (p3Rule2D z).weights k * ((t - u) * (df2 (lift3 u ((p3Rule2D z).nodes k)) +
            df2 (lift3 (-u) ((p3Rule2D z).nodes k)))) from Finset.sum_congr rfl fun k _ ↦ by
          rw [hdiff_id _ (hz_nodes k), intervalIntegral.integral_const_mul]]
      simp_rw [intervalIntegral.integral_of_le ht.1.le]
      rw [← integral_finsetSum Finset.univ fun k _ ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp ((hnode_ii k).const_mul _)]
      congr 1; ext u; simp only [Quadrature.QuadratureRule.eval_def, mul_add, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hint_rect : Integrable (Function.uncurry fun u (yz : E2) ↦
          (t - u) * (df2 (lift3 u yz) + df2 (lift3 (-u) yz)))
        ((volume.restrict (Set.uIoc 0 t)).prod (volume.restrict S₂)) := by
      rw [Measure.prod_restrict]
      exact (hcont_rect.integrableOn_compact
        (isCompact_Icc.prod (Quadrature.isCompact_symmCube 2))).mono_set
        (Set.prod_mono (by rw [Set.uIoc_of_le ht.1.le]; exact Set.Ioc_subset_Icc_self) Subset.rfl)
    have ht_icc := Ioo01_subset_Icc_symm ht
    have hi := hslice_int f (hf.of_le (by norm_num))
    have hI_lin : I₂ t - 2 * I₂ 0 + I₂ (-t) =
        ∫ yz in S₂, (f (lift3 t yz) - 2 * f (lift3 0 yz) + f (lift3 (-t) yz)) := by
      have h12 : IntegrableOn (fun yz : E2 ↦ f (lift3 t yz) - 2 * f (lift3 0 yz)) S₂ volume :=
        (hi t ht_icc).sub ((hi 0 (by norm_num)).const_mul 2)
      dsimp only [I₂]
      rw [← integral_const_mul 2, show (∫ yz in S₂, f (lift3 t yz)) -
          ∫ yz in S₂, 2 * f (lift3 0 yz) = ∫ yz in S₂, (f (lift3 t yz) - 2 * f (lift3 0 yz)) from
        (integral_sub (hi t ht_icc) ((hi 0 (by norm_num)).const_mul 2)).symm,
        ← integral_add h12 (hi (-t) ⟨by linarith [ht_icc.2], by linarith [ht_icc.1]⟩)]
    have hswap_u : ∀ u ∈ Set.Icc (0 : ℝ) t,
        (∫ yz in S₂, (t - u) * (df2 (lift3 u yz) + df2 (lift3 (-u) yz))) =
          (t - u) * ((∫ yz in S₂, df2 (lift3 u yz)) + ∫ yz in S₂, df2 (lift3 (-u) yz)) :=
      fun u hu ↦ by rw [integral_const_mul, integral_add
        (hslice_int df2 hdf2_smooth u ⟨by linarith [hu.1], by linarith [hu.2, ht.2]⟩)
        (hslice_int df2 hdf2_smooth (-u) ⟨by linarith [hu.2, ht.2], by linarith [hu.1]⟩)]
    have hI_eq : I₂ t - 2 * I₂ 0 + I₂ (-t) = ∫ u in (0 : ℝ)..t, (t - u) *
        ((∫ yz in S₂, df2 (lift3 u yz)) + (∫ yz in S₂, df2 (lift3 (-u) yz))) := by
      rw [hI_lin, setIntegral_congr_fun (Quadrature.measurableSet_symmCube 2) hdiff_id,
        ← MeasureTheory.intervalIntegral_integral_swap hint_rect]
      exact intervalIntegral.integral_congr fun u hu ↦ hswap_u u ((Set.uIcc_of_le ht.1.le) ▸ hu)
    have hQ_ii : IntervalIntegrable (fun u : ℝ ↦ (t - u) *
        ((p3Rule2D z).eval (fun yz ↦ df2 (lift3 u yz)) +
          (p3Rule2D z).eval (fun yz ↦ df2 (lift3 (-u) yz)))) volume 0 t := by
      rw [show (fun u : ℝ ↦ (t - u) * ((p3Rule2D z).eval (fun yz ↦ df2 (lift3 u yz)) +
            (p3Rule2D z).eval (fun yz ↦ df2 (lift3 (-u) yz)))) = fun u ↦
          ∑ k : Fin 5, (p3Rule2D z).weights k * ((t - u) * (df2 (lift3 u ((p3Rule2D z).nodes k)) +
            df2 (lift3 (-u) ((p3Rule2D z).nodes k)))) from funext fun u ↦ by
        simp only [Quadrature.QuadratureRule.eval_def, mul_add, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring]
      exact IntervalIntegrable.sum Finset.univ fun k _ ↦ (hnode_ii k).const_mul _
    have hI_ii : IntervalIntegrable (fun u : ℝ ↦ (t - u) *
        ((∫ yz in S₂, df2 (lift3 u yz)) + (∫ yz in S₂, df2 (lift3 (-u) yz)))) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mpr
        (((Set.uIoc_of_le ht.1.le) ▸ hint_rect.integral_prod_left).congr
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
            hswap_u u (Set.Ioc_subset_Icc_self hu)))
    rw [show Φ t - 2 * Φ 0 + Φ (-t) = ((p3Rule2D z).eval (fun yz ↦ f (lift3 t yz)) -
          2 * (p3Rule2D z).eval (fun yz ↦ f (lift3 0 yz)) +
          (p3Rule2D z).eval (fun yz ↦ f (lift3 (-t) yz))) - (I₂ t - 2 * I₂ 0 + I₂ (-t)) by
        dsimp only [Φ]; ring, hq_eq, hI_eq, ← intervalIntegral.integral_sub hQ_ii hI_ii]
    congr 1; ext u; ring
  have hPhi_diff_bound : |Φ t - 2 * Φ 0 + Φ (-t)| / (3 * t ^ 2) ≤ (8 / 9 : ℝ) * M := by
    rw [hPhi_diff_eq]
    have hnorm_le : ∀ u ∈ Set.Ioc (0 : ℝ) t,
        ‖(t - u) * (((p3Rule2D z).eval (fun yz ↦ df2 (lift3 u yz)) -
              ∫ yz in S₂, df2 (lift3 u yz)) +
            ((p3Rule2D z).eval (fun yz ↦ df2 (lift3 (-u) yz)) -
              ∫ yz in S₂, df2 (lift3 (-u) yz)))‖ ≤ (t - u) * ((16 / 3 : ℝ) * M) := fun u hu ↦ by
      obtain ⟨hsm1, hn1⟩ := derivSupNormOn_lift_plane_le (u := u) hdf2_smooth
        ⟨by linarith [hu.1], by linarith [hu.2, ht.2]⟩
      obtain ⟨hsm2, hn2⟩ := derivSupNormOn_lift_plane_le (u := -u) hdf2_smooth
        ⟨by linarith [hu.2, ht.2], by linarith [hu.1]⟩
      have hb1 := (p3Rule2D_master_c2_bound hz0 hz hsm1).trans
        (mul_le_mul_of_nonneg_left (hn1.trans hdf2_norm) (by norm_num))
      have hb2 := (p3Rule2D_master_c2_bound hz0 hz hsm2).trans
        (mul_le_mul_of_nonneg_left (hn2.trans hdf2_norm) (by norm_num))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2)]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith)) (sub_nonneg.mpr hu.2)
    have hbd := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht.1.le
      (ae_of_all _ hnorm_le)
      (((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 t)
    have hint_t : ∫ u in (0 : ℝ)..t, (t - u) * ((16 / 3 : ℝ) * M) = (8 / 3 : ℝ) * t ^ 2 * M := by
      have hd : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ -((t - s) ^ 2 / 2)) (t - u) u := fun u ↦
        ((((hasDerivAt_id u).const_sub t).pow 2).div_const 2).neg.congr_deriv
          (by simp only [id_eq]; ring)
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hd u) ((continuous_const.sub continuous_id).intervalIntegrable 0 t)]; ring
    rw [Real.norm_eq_abs, hint_t] at hbd
    refine (div_le_div_of_nonneg_right (c := 3 * t ^ 2) hbd (by have := ht.1; positivity)).trans_eq
      (by field_simp [ht.1.ne']; ring)
  have hT1_bound : |(p3Rule1D t).eval (fun s ↦ Φ (s 0))| ≤ (16 / 9 : ℝ) * M + (8 / 9 : ℝ) * M := by
    rw [show (p3Rule1D t).eval (fun s ↦ Φ (s 0)) =
      (Φ t - 2 * Φ 0 + Φ (-t)) / (3 * t ^ 2) + 2 * Φ 0 from p3Rule1D_eval t _]
    have htri := abs_add_le ((Φ t - 2 * Φ 0 + Φ (-t)) / (3 * t ^ 2)) (2 * Φ 0)
    rw [abs_div, abs_of_pos (a := 3 * t ^ 2) (by have := ht.1; positivity),
      abs_mul, abs_of_pos (a := (2 : ℝ)) zero_lt_two] at htri; linarith
  rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)

/-! ### 4. Uniform $m^3$ Cubical Mesh Convergence in 3D -/

/-- Uniform $m \times m \times m$ cubical mesh of $[0, 1]^3$ mapped from
`Quadrature.symmCube 3 = [-1, 1]^3`. -/
def uniformMesh3D (m : ℕ) (hm : 0 < m) (n : Fin (m * m * m)) : Quadrature.AffineElement 3 :=
  let p := (finProdFinEquiv (m := m * m) (n := m)).symm n
  let q := (finProdFinEquiv (m := m) (n := m)).symm p.1
  unitGridElem m hm ![q.1, q.2, p.2]

theorem uniformMesh3D_def (m : ℕ) (hm : 0 < m) (n : Fin (m * m * m)) :
    uniformMesh3D m hm n = unitGridElem m hm
      ![((finProdFinEquiv (m := m) (n := m)).symm
            ((finProdFinEquiv (m := m * m) (n := m)).symm n).1).1,
        ((finProdFinEquiv (m := m) (n := m)).symm
            ((finProdFinEquiv (m := m * m) (n := m)).symm n).1).2,
        ((finProdFinEquiv (m := m * m) (n := m)).symm n).2] := by rfl

theorem uniformMesh3D_toMap (m : ℕ) (hm : 0 < m) (n : Fin (m * m * m)) (z : E^3) :
    (uniformMesh3D m hm n).toMap z 0 =
      (2 * (((finProdFinEquiv (m := m) (n := m)).symm
          ((finProdFinEquiv (m := m * m) (n := m)).symm n).1).1 : ℝ) + 1) / (2 * (m : ℝ)) +
        (1 / (2 * (m : ℝ))) * z 0 ∧
    (uniformMesh3D m hm n).toMap z 1 =
      (2 * (((finProdFinEquiv (m := m) (n := m)).symm
          ((finProdFinEquiv (m := m * m) (n := m)).symm n).1).2 : ℝ) + 1) / (2 * (m : ℝ)) +
        (1 / (2 * (m : ℝ))) * z 1 ∧
    (uniformMesh3D m hm n).toMap z 2 =
      (2 * (((finProdFinEquiv (m := m * m) (n := m)).symm n).2 : ℝ) + 1) / (2 * (m : ℝ)) +
        (1 / (2 * (m : ℝ))) * z 2 :=
  ⟨unitGridElem_toMap m hm _ z 0, unitGridElem_toMap m hm _ z 1, unitGridElem_toMap m hm _ z 2⟩

@[simp] theorem uniformMesh3D_det (m : ℕ) (hm : 0 < m) (n : Fin (m * m * m)) :
    (uniformMesh3D m hm n).det = (1 / (2 * (m : ℝ))) ^ 3 := by
  rw [uniformMesh3D_def, unitGridElem_det]

private lemma closure_unitCubeOpen_three :
    closure (unitCubeOpen 3 : Set (E^3)) = unitCubeClosed 3 := by
  let h3 : E^3 ≃ₜ (Fin 3 → ℝ) := (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  have hpre : (unitCubeOpen 3 : Set (E^3)) =
      h3 ⁻¹' Set.univ.pi (fun _ : Fin 3 ↦ Set.Ioo 0 1) := by
    ext x; simp only [coe_unitCubeOpen, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h i ↦ h i, fun h i ↦ h i⟩
  rw [hpre, ← h3.preimage_closure, closure_pi_set]
  ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, closure_Ioo zero_ne_one,
    mem_unitCubeClosed_iff]
  exact ⟨fun h i ↦ h i, fun h i ↦ h i⟩

private lemma convex_unitCubeClosed_three : Convex ℝ (unitCubeClosed 3) :=
  fun _ hx _ hy _ _ ha hb hab ↦ by
    rw [mem_unitCubeClosed_iff] at hx hy ⊢; intro i; exact convex_Icc 0 1 (hx i) (hy i) ha hb hab

private lemma diam_symmCube_three : Metric.diam (Quadrature.symmCube 3) = 2 * Real.sqrt 3 := by
  have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  refine le_antisymm (Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_) ?_
  · rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (x - y)), norm_sq_e3]
    have hc : ∀ i : Fin 3, ((x - y) i) ^ 2 ≤ 4 := fun i ↦ by
      simp only [PiLp.sub_apply]; nlinarith [(hx i).1, (hx i).2, (hy i).1, (hy i).2]
    exact (Real.sqrt_le_sqrt (by linarith [hc 0, hc 1, hc 2])).trans_eq h12
  · have hd : dist (WithLp.toLp 2 ![-1, -1, -1] : E^3) (WithLp.toLp 2 ![1, 1, 1]) =
        2 * Real.sqrt 3 := by
      rw [dist_eq_norm, show (WithLp.toLp 2 ![-1, -1, -1] : E^3) - WithLp.toLp 2 ![1, 1, 1] =
        WithLp.toLp 2 ![-2, -2, -2] by ext i; fin_cases i <;> norm_num,
        ← Real.sqrt_sq (norm_nonneg _), norm_sq_e3]
      norm_num; exact h12
    exact hd ▸ Metric.dist_le_diam_of_mem (Quadrature.isCompact_symmCube 3).isBounded
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)

private lemma aedisjoint_unitGridElem_of_coord_ne {m : ℕ} (hm : 0 < m)
    {k₁ k₂ : Fin 3 → Fin m} (c : Fin 3) (hne : k₁ c ≠ k₂ c) :
    AEDisjoint volume ((unitGridElem m hm k₁).region (Quadrature.symmCube 3))
      ((unitGridElem m hm k₂).region (Quadrature.symmCube 3)) :=
  measure_mono_null (t := {y : E^3 | y c = max (k₁ c : ℝ) (k₂ c : ℝ) / m}) (fun y ⟨ha, hb⟩ ↦ by
    rw [unitGridElem_region] at ha hb
    exact unitInterval_subinterval_overlap hm hne (ha c) (hb c)) (volume_coord_eq_zero_three c _)

/-- Global $O(N^{-4/3} |f|_{C^4})$ uniform error bound and $O(N^{-11/3} |f|_{C^4}^2)$ variance
for the 3D 15-point Siegel–O'Brien rule $P_3^{\mathrm{3D}}$ on a uniform $m^3$ cubical mesh of
$(0, 1)^3$ with $N_e = m^3$ elements and $N = 15 m^3$ total quadrature points. -/
theorem p3_3D_mesh_error_and_variance {m : ℕ} (hm : 0 < m) {f : E^3 → ℝ}
    (hf : ContDiffOn ℝ 4 f (closure (unitCubeOpen 3 : Set (E^3)))) :
    (∀ (t : Fin (m * m * m) → ℝ) (z : Fin (m * m * m) → E2),
      (∀ n, t n ∈ Set.Ioo (0 : ℝ) 1) → (∀ n, z n ∈ unitSquareIoo) →
      |Quadrature.meshEval (uniformMesh3D m hm) (fun n ↦ p3Rule3D (t n) (z n)) f -
          ∫ x in (unitCubeOpen 3 : Set (E^3)), f x| ≤
        (27 / 5 : ℝ) * (((15 * (m * m * m) : ℕ) : ℝ) ^ (-4 / 3 : ℝ)) *
          Quadrature.derivSupNormOn (closure (unitCubeOpen 3 : Set (E^3))) 4 f) ∧
    ProbabilityTheory.variance
        (fun ξ ↦ Quadrature.meshEval (uniformMesh3D m hm) ξ f)
        (Quadrature.meshSampleMeasure p3Measure3D (m * m * m)) ≤
      (6561 / 25 : ℝ) * (((15 * (m * m * m) : ℕ) : ℝ) ^ (-11 / 3 : ℝ)) *
        (Quadrature.derivSupNormOn (closure (unitCubeOpen 3 : Set (E^3))) 4 f) ^ 2 := by
  let Ω₀ := Quadrature.symmCube 3
  let Ω := (unitCubeOpen 3 : Set (E^3))
  let elems := uniformMesh3D m hm
  let N_e : ℕ := m * m * m
  have hNe : 0 < N_e := Nat.mul_pos (Nat.mul_pos hm hm) hm
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hΩ_bdd : Bornology.IsBounded Ω := isBounded_unitCubeOpen 3
  have hΩ_conv : Convex ℝ (closure Ω) := closure_unitCubeOpen_three ▸ convex_unitCubeClosed_three
  have hsub : ∀ n : Fin N_e, (elems n).region Ω₀ ⊆ closure Ω := fun n y hy ↦ by
    dsimp only [elems] at hy; rw [uniformMesh3D_def, unitGridElem_region] at hy
    rw [closure_unitCubeOpen_three, mem_unitCubeClosed_iff]
    let p := (finProdFinEquiv (m := m * m) (n := m)).symm n
    let q := (finProdFinEquiv (m := m) (n := m)).symm p.1
    let k : Fin 3 → Fin m := ![q.1, q.2, p.2]
    intro i; exact ⟨(by positivity : 0 ≤ (k i : ℝ) / m).trans (hy i).1,
      (hy i).2.trans ((div_le_one hm_r).mpr (by exact_mod_cast (k i).isLt))⟩
  have hdisj : Pairwise fun a b : Fin N_e ↦
      AEDisjoint volume ((elems a).region Ω₀) ((elems b).region Ω₀) := fun a b hab ↦ by
    let pa := (finProdFinEquiv (m := m * m) (n := m)).symm a
    let qa := (finProdFinEquiv (m := m) (n := m)).symm pa.1
    let pb := (finProdFinEquiv (m := m * m) (n := m)).symm b
    let qb := (finProdFinEquiv (m := m) (n := m)).symm pb.1
    have hij : pa ≠ pb := fun heq ↦ hab ((finProdFinEquiv (m := m * m) (n := m)).symm.injective heq)
    by_cases hk : pa.2 = pb.2
    · have hq : qa ≠ qb :=
        fun hqeq ↦ hij (Prod.ext ((finProdFinEquiv (m := m) (n := m)).symm.injective hqeq) hk)
      by_cases hi : qa.1 = qb.1
      · exact aedisjoint_unitGridElem_of_coord_ne hm 1 (fun h ↦ hq (Prod.ext hi h))
      · exact aedisjoint_unitGridElem_of_coord_ne hm 0 hi
    · exact aedisjoint_unitGridElem_of_coord_ne hm 2 hk
  have hcov : volume (symmDiff Ω (⋃ n, (elems n).region Ω₀)) = 0 := by
    have hU : (⋃ n, (elems n).region Ω₀) = closure Ω := by
      refine Subset.antisymm (Set.iUnion_subset hsub) fun y hy ↦ ?_
      rw [closure_unitCubeOpen_three, mem_unitCubeClosed_iff] at hy
      obtain ⟨i, hi⟩ := unitInterval_subinterval_exists hm (hy 0)
      obtain ⟨j, hj⟩ := unitInterval_subinterval_exists hm (hy 1)
      obtain ⟨k, hk⟩ := unitInterval_subinterval_exists hm (hy 2)
      refine Set.mem_iUnion.mpr ⟨finProdFinEquiv (m := m * m) (n := m)
        (finProdFinEquiv (m := m) (n := m) (i, j), k), ?_⟩
      dsimp only [elems]; rw [uniformMesh3D_def, unitGridElem_region]
      intro c; fin_cases c <;> simpa
    have hdiff : symmDiff Ω (closure Ω) ⊆
        ⋃ p : Fin 3 × Bool, {x : E^3 | x p.1 = if p.2 then 1 else 0} := fun x hx ↦ by
      rw [symmDiff_def, Set.sdiff_eq_empty.mpr subset_closure, Set.empty_union,
        closure_unitCubeOpen_three] at hx
      have hx1 := (mem_unitCubeClosed_iff).mp hx.1
      by_contra hmem; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hmem
      apply hx.2; rw [SetLike.mem_coe, mem_unitCubeOpen_iff]; intro c
      exact ⟨lt_of_le_of_ne (hx1 c).1 (Ne.symm (by simpa using hmem (c, false))),
        lt_of_le_of_ne (hx1 c).2 (by simpa using hmem (c, true))⟩
    rw [hU]
    exact measure_mono_null hdiff (measure_iUnion_null fun p ↦ volume_coord_eq_zero_three p.1 _)
  let h : ℝ := 1 / (m : ℝ)
  have hh : 0 < h := by positivity
  have hdiam : ∀ n : Fin N_e, Metric.diam ((elems n).region Ω₀) ≤ Real.sqrt 3 * h := fun n ↦ by
    dsimp only [elems, Ω₀]; rw [uniformMesh3D_def]
    exact (unitGridElem_diam_le (d := 3) m hm _).trans_eq (by simp [h])
  have hvol : ∀ n : Fin N_e, (volume ((elems n).region Ω₀)).toReal ≤ 1 * h ^ 3 := fun n ↦ by
    dsimp only [elems]; rw [uniformMesh3D_def, unitGridElem_vol_toReal]
  have hcond : ∀ n : Fin N_e, (elems n).condNumber ≤ 1 :=
    fun _ ↦ unitGridElem_condNumber_le_one m hm _
  have hNe_h : (N_e : ℝ) * h ^ 3 ≤ 3 := by
    dsimp [N_e, h]; push_cast
    rw [show (m : ℝ) * m * m * (1 / (m : ℝ)) ^ 3 = 1 by field_simp [hm_r.ne']]; norm_num
  have hh_N : h ≤ 3 * ((15 * N_e : ℕ) : ℝ) ^ (-(1 : ℝ) / ((3 : ℕ) : ℝ)) := by
    let N : ℝ := ((15 * N_e : ℕ) : ℝ); have hpos : 0 < N := by positivity
    have hN_le : N ≤ (3 * (m : ℝ)) ^ 3 := by dsimp [N, N_e]; push_cast; nlinarith [pow_pos hm_r 2]
    have hcube : N ^ (1 / 3 : ℝ) ≤ 3 * (m : ℝ) :=
      (Real.rpow_le_rpow hpos.le hN_le (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans_eq
        (by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num)
    rw [show -(1 : ℝ) / ((3 : ℕ) : ℝ) = -(1 / 3 : ℝ) by ring, Real.rpow_neg hpos.le,
      ← div_eq_mul_inv]
    dsimp [h]; exact (div_le_div_iff₀ hm_r (Real.rpow_pos_of_pos hpos _)).mpr (by linarith)
  have hsqrt3_4 : Real.sqrt 3 ^ (3 + 1) = 9 := by
    rw [show (3 + 1 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
  have hconst_ce : Quadrature.meshElementConst Ω₀ 3 (128 / 45) 1 1 (Real.sqrt 3) = 1 / 45 := by
    have hdiam4 : (2 * Real.sqrt 3) ^ (3 + 1) = 144 := by
      rw [show (3 + 1 : ℕ) = 4 by decide, mul_pow,
        show Real.sqrt 3 ^ 4 = Real.sqrt 3 ^ (3 + 1) by rfl, hsqrt3_4]; norm_num
    rw [Quadrature.meshElementConst_def, Quadrature.volume_symmCube_toReal, diam_symmCube_three,
      hdiam4, hsqrt3_4]; norm_num
  have hconst2 : (Quadrature.meshElementConst Ω₀ 3 (128 / 45) 1 1 (Real.sqrt 3)) ^ 2 *
      3 ^ (3 + 2 * 3 + 3) = 6561 / 25 := by rw [hconst_ce]; norm_num
  have hexp2 : -1 - (((2 * 3 + 2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = (-11 / 3 : ℝ) := by norm_num
  refine ⟨fun t z ht hz ↦ ?_, ?_⟩
  · have hbound := prop_appendixB3_uniform_error_bound (p := 3) (C_M := 128 / 45)
      (ξ := fun n ↦ p3Rule3D (t n) (z n)) (by decide) (by decide) hNe
      (Quadrature.convex_symmCube 3) (Quadrature.isCompact_symmCube 3).isBounded
      (interior_symmCube_nonempty 3) (Quadrature.measurableSet_symmCube 3) hΩ_bdd
      hΩ_conv hsub hdisj hcov (by norm_num) hh (by positivity) one_pos (by norm_num) hdiam hvol
      hcond hNe_h hh_N (fun n g hg ↦ by
        rw [(Quadrature.isClosed_symmCube 3).closure_eq]
        exact p3Rule3D_master_c4_bound (ht n) (unitSquareIoo_ne_zero (hz n))
          (unitSquareIoo_mem_symmCube (hz n)) ((Quadrature.isClosed_symmCube 3).closure_eq ▸ hg))
      hf
    rwa [hconst_ce, show (1 / 45 : ℝ) * 3 ^ (3 + 2) = 27 / 5 by norm_num,
      show -(((3 + 1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = (-4 / 3 : ℝ) by norm_num] at hbound
  · have hae_master : ∀ᵐ ξ ∂p3Measure3D, ∀ g : E^3 → ℝ, ContDiffOn ℝ 4 g (closure Ω₀) →
        |ξ.eval g - ∫ x in Ω₀, g x| ≤
          (128 / 45 : ℝ) * Quadrature.derivSupNormOn (closure Ω₀) 4 g :=
      ae_mem_p3Measure3D_image.mono fun _ ⟨p, hp, hEq⟩ g hg ↦ by
        rw [← hEq, (Quadrature.isClosed_symmCube 3).closure_eq]
        exact p3Rule3D_master_c4_bound hp.1 (unitSquareIoo_ne_zero hp.2)
          (unitSquareIoo_mem_symmCube hp.2) ((Quadrature.isClosed_symmCube 3).closure_eq ▸ hg)
    let B : ℝ := Quadrature.meshElementConst Ω₀ 3 (128 / 45) 1 1 (Real.sqrt 3) * h ^ (3 + 3 + 1) *
      Quadrature.derivSupNormOn (closure Ω) 4 f
    let Y : Fin N_e → Quadrature.QuadratureRule 3 15 → ℝ :=
      fun n ξ_n ↦ ((elems n).pushRule ξ_n).eval f
    have hY_ae : ∀ n : Fin N_e, ∀ᵐ ξ_n ∂p3Measure3D,
        |Y n ξ_n - ∫ x in (elems n).region Ω₀, f x| ≤ B := fun n ↦
      hae_master.mono fun ξ_n hξ_n ↦ by
        have hcl_sub : closure ((elems n).region Ω₀) ⊆ closure Ω :=
          closure_minimal (hsub n) isClosed_closure
        have hKE_int : (interior (closure ((elems n).region Ω₀))).Nonempty :=
          (((elems n).interior_region Ω₀).symm ▸ (interior_symmCube_nonempty 3).image _).mono
            (interior_mono subset_closure)
        have hmono := Quadrature.derivSupNormOn_mono hcl_sub
          (((elems n).closure_region Ω₀).symm ▸
            (elems n).convex_image_toMap (Quadrature.convex_symmCube 3).closure)
          hKE_int hΩ_conv (hKE_int.mono (interior_mono hcl_sub))
          (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩ_bdd.closure) hf
        have helem := Quadrature.abs_pushRule_eval_sub_setIntegral_le (by decide)
          (Quadrature.convex_symmCube 3) (Quadrature.isCompact_symmCube 3).isBounded
          (interior_symmCube_nonempty 3) (by norm_num : (0 : ℝ) ≤ 128 / 45) hξ_n
          (hcond n) (hf.mono hcl_sub)
        let pref : ℝ :=
          (128 / 45 : ℝ) * 1 ^ (3 + 1) / ((volume Ω₀).toReal * Metric.diam Ω₀ ^ (3 + 1))
        have hvd : (volume ((elems n).region Ω₀)).toReal *
              (Metric.diam ((elems n).region Ω₀)) ^ (3 + 1) ≤
            (1 * h ^ 3) * (Real.sqrt 3 * h) ^ (3 + 1) :=
          mul_le_mul (hvol n) (pow_le_pow_left₀ Metric.diam_nonneg (hdiam n) (3 + 1))
            (pow_nonneg Metric.diam_nonneg _) (by positivity)
        have helem' : |Y n ξ_n - ∫ x in (elems n).region Ω₀, f x| ≤
            pref * ((volume ((elems n).region Ω₀)).toReal *
              (Metric.diam ((elems n).region Ω₀)) ^ (3 + 1)) *
              Quadrature.derivSupNormOn (closure ((elems n).region Ω₀)) 4 f := by
          simpa only [Y, pref, mul_assoc] using helem
        refine helem'.trans ((mul_le_mul
          (mul_le_mul_of_nonneg_left hvd (by dsimp [pref]; positivity)) hmono
          (Quadrature.derivSupNormOn_nonneg _ _ _) (by positivity)).trans_eq ?_)
        dsimp only [B, pref]; rw [Quadrature.meshElementConst_def, mul_pow, pow_add]; ring
    have hY_exp : ∀ n : Fin N_e, Integrable (Y n) p3Measure3D ∧
        ∫ ξ_n, Y n ξ_n ∂p3Measure3D = ∫ x in (elems n).region Ω₀, f x := fun n ↦ by
      obtain ⟨h1, h2⟩ := isUnbiased_p3Measure3D_of_continuousOn
        (hf.continuousOn.comp (elems n).continuous_toMap.continuousOn fun z hz ↦
          hsub n (Set.mem_image_of_mem _ hz))
      refine ⟨by simp only [Y, Quadrature.AffineElement.pushRule_eval]; exact h1.const_mul _, ?_⟩
      simp only [Y, Quadrature.AffineElement.pushRule_eval]; rw [integral_const_mul]
      change (elems n).det * ∫ ξ, ξ.eval (f ∘ (elems n).toMap) ∂p3Measure3D =
        ∫ x in (elems n).region Ω₀, f x
      rw [h2]; exact ((elems n).setIntegral_region Ω₀ f).symm
    have hY_memLp : ∀ n : Fin N_e, MemLp (Y n) 2 p3Measure3D := fun n ↦
      MemLp.of_bound (hY_exp n).1.aestronglyMeasurable
        (|∫ x in (elems n).region Ω₀, f x| + |B|) ((hY_ae n).mono fun ξ_n hξ_n ↦ by
          rw [Real.norm_eq_abs]
          have htri := abs_add_le (Y n ξ_n - ∫ x in (elems n).region Ω₀, f x)
            (∫ x in (elems n).region Ω₀, f x)
          rw [sub_add_cancel] at htri; linarith [hξ_n.trans (le_abs_self B)])
    have hvar_h : ProbabilityTheory.variance (fun ξ ↦ Quadrature.meshEval elems ξ f)
          (Quadrature.meshSampleMeasure p3Measure3D N_e) ≤
        (N_e : ℝ) * (Quadrature.meshElementConst Ω₀ 3 (128 / 45) 1 1 (Real.sqrt 3)) ^ 2 *
          h ^ (2 * 3 + 2 * 3 + 2) * (Quadrature.derivSupNormOn (closure Ω) 4 f) ^ 2 := by
      rw [show (fun ξ : Fin N_e → Quadrature.QuadratureRule 3 15 ↦
            Quadrature.meshEval elems ξ f) = ∑ n : Fin N_e, fun ξ ↦ Y n (ξ n) from
          funext fun ξ ↦ by simp only [Quadrature.meshEval_def, Finset.sum_apply, Y]; rfl,
        Quadrature.meshSampleMeasure_def, ProbabilityTheory.variance_sum_pi hY_memLp]
      refine (Finset.sum_le_sum fun n _ ↦ by
        rw [ProbabilityTheory.variance_eq_integral (hY_memLp n).aemeasurable, (hY_exp n).2]
        exact (integral_mono_ae (((hY_memLp n).sub (memLp_const _)).integrable_sq)
          (integrable_const (B ^ 2)) ((hY_ae n).mono fun _ hξ_n ↦
            (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hξ_n 2))).trans_eq
          (by rw [integral_const, probReal_univ, one_smul]) :
        ∑ n : Fin N_e, ProbabilityTheory.variance (Y n) p3Measure3D ≤
          ∑ _ : Fin N_e, B ^ 2).trans_eq ?_
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; dsimp only [B]
      rw [mul_pow, mul_pow, ← pow_mul, (show (3 + 3 + 1) * 2 = 2 * 3 + 2 * 3 + 2 by omega)]; ring
    let N : ℝ := ((15 * N_e : ℕ) : ℝ); have hN_pos : 0 < N := by positivity
    have hscale : (N_e : ℝ) * h ^ (2 * 3 + 2 * 3 + 2) ≤
        3 ^ (3 + 2 * 3 + 3) * N ^ (-1 - (((2 * 3 + 2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))) := by
      have hrpow : (N ^ (-(1 : ℝ) / ((3 : ℕ) : ℝ))) ^ (3 + 2 * 3 + 2) =
          N ^ (-1 - (((2 * 3 + 2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
      rw [(show 2 * 3 + 2 * 3 + 2 = 3 + (3 + 2 * 3 + 2) by omega), pow_add, ← mul_assoc]
      exact (mul_le_mul hNe_h (pow_le_pow_left₀ hh.le hh_N (3 + 2 * 3 + 2))
        (pow_nonneg hh.le _) (by norm_num)).trans_eq
        (by rw [mul_pow, hrpow, (show 3 + 2 * 3 + 3 = (3 + 2 * 3 + 2) + 1 by omega), pow_succ]
            ring)
    refine hvar_h.trans ?_
    rw [show (N_e : ℝ) * (Quadrature.meshElementConst Ω₀ 3 (128 / 45) 1 1 (Real.sqrt 3)) ^ 2 *
        h ^ (2 * 3 + 2 * 3 + 2) * (Quadrature.derivSupNormOn (closure Ω) 4 f) ^ 2 =
        (Quadrature.meshElementConst Ω₀ 3 (128 / 45) 1 1 (Real.sqrt 3)) ^ 2 *
          ((N_e : ℝ) * h ^ (2 * 3 + 2 * 3 + 2)) *
          (Quadrature.derivSupNormOn (closure Ω) 4 f) ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale (sq_nonneg _))
      (sq_nonneg _)).trans_eq (by rw [← hconst2, ← hexp2]; dsimp [N, N_e]; ring)

end

end Papers.arxiv_2504_11976
