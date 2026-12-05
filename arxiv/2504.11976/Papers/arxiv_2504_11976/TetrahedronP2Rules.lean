module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, "Stochastic
   Quadrature Rules for Solving PDEs using Neural Networks", arXiv:2504.11976,
   https://arxiv.org/abs/2504.11976v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Papers.arxiv_2504_11976.LiteratureRules
public import Papers.arxiv_2504_11976.TetrahedronRules

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Tetrahedral Order-2 Rule $P_2^{\mathrm{tet}}$, $SO(3)$ Symmetry Group, and Rejection Sampler

Formalizes Section 6.2.4 (lines 689–736, Equations (25)–(30)) and Appendix A.2 (lines 1199–1237)
of Jamie M. Taylor and David Pardo, *Stochastic Quadrature Rules for Solving PDEs using Neural
Networks* (`arXiv:2504.11976`), proved under standard Lean axioms:

1. **Order-12 proper rotation symmetry group $G \subset SO(3)$**:
   `tetGenR2`, `tetGroupMatrix`, `tetGroup`, `tetGroupIso`, group closure (`mul`, `transpose`,
   `det = 1`, `mem_unitaryGroup`, injectivity), `refTetrahedron` invariance, zero-sum orbit
   identities, and quadratic orbit identities $\sum_{g} (R_g x)_i^2 = 4 \|x\|^2$ and
   $\sum_{g} (R_g x)_i (R_g x)_j = 0$ for $i \ne j$.
2. **13-point order-2 quadrature rule $P_2^{\mathrm{tet}}$**:
   `p2TetWeight`, `p2TetRule`, `p2TetDensity`, `p2TetSampleMeasure`, `p2TetMeasure`, order-2
   polynomial exactness for $x \ne 0$, stochastic order 2, unbiasedness on `refTetrahedron`,
   and witnesses for negative center weights and unbounded positive/negative weights.
3. **Spherical rejection sampler and source radius discrepancy**:
   `tetBallSample` with radius $R = \sqrt{3}$, exact weighted ball integral
   $\int_{B_{\sqrt{3}}(0)} \|x\|^2 = 36\sqrt{3}\pi / 5$, exact acceptance probability
   $2\sqrt{3} / (27\pi) \in (0, 1)$, conditional distribution equivalence with `p2TetSampleMeasure`,
   and `unscaledTetBallSample_misses_vertex_ball` witnessing that the unscaled formula
   $r = \sqrt[5]{u}$ (omitting $\sqrt{3}$ in `UnbiasedLossV9.tex:722`) lies inside the unit ball
   and assigns measure zero to `Metric.ball tetVertex0 (1 / 4) ∩ refTetrahedron`.
-/

public section

namespace Papers.arxiv_2504_11976

noncomputable section

open Set Function Filter MeasureTheory Quadrature
open scoped BigOperators Topology ContDiff ENNReal ProbabilityTheory Matrix

local notation3 "E³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Order-12 Proper Rotation Symmetry Group $G \subset SO(3)$ -/

private def vec3 (x y z : ℝ) : E³ := WithLp.toLp 2 ![x, y, z]

private lemma ext_fin3 {x y : E³} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i; fin_cases i <;> assumption

private lemma norm_sq_eq_coords (x : E³) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma sum_univ_twelve (f : Fin 12 → ℝ) :
    ∑ g : Fin 12, f g = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 := by
  simp [Fin.sum_univ_succ, add_assoc]

/-- Second generator $R_2$ of the order-12 tetrahedral proper rotation group
(`\label{subsub.p2.3d}`, Equation (25)). -/
def tetGenR2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]]

theorem tetGenR2_def :
    tetGenR2 = Matrix.of ![![-1, 0, 0], ![0, 1, 0], ![0, 0, -1]] := by rfl

/-- The 12 proper rotation matrices of the tetrahedral symmetry group $G \subset SO(3)$
(`\label{subsub.p2.3d}`, Equation (26)). -/
def tetGroupMatrix : Fin 12 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => 1
  | 1 => tetGenR1
  | 2 => tetGenR1 ^ 2
  | 3 => tetGenR2
  | 4 => tetGenR1 * tetGenR2
  | 5 => tetGenR2 * tetGenR1
  | 6 => tetGenR1 ^ 2 * tetGenR2
  | 7 => tetGenR2 * tetGenR1 ^ 2
  | 8 => tetGenR1 * tetGenR2 * tetGenR1 ^ 2
  | 9 => tetGenR1 ^ 2 * tetGenR2 * tetGenR1
  | 10 => tetGenR2 * tetGenR1 * tetGenR2
  | 11 => tetGenR2 * tetGenR1 ^ 2 * tetGenR2

theorem tetGroupMatrix_def (g : Fin 12) :
    tetGroupMatrix g = match g with
      | 0 => 1
      | 1 => tetGenR1
      | 2 => tetGenR1 ^ 2
      | 3 => tetGenR2
      | 4 => tetGenR1 * tetGenR2
      | 5 => tetGenR2 * tetGenR1
      | 6 => tetGenR1 ^ 2 * tetGenR2
      | 7 => tetGenR2 * tetGenR1 ^ 2
      | 8 => tetGenR1 * tetGenR2 * tetGenR1 ^ 2
      | 9 => tetGenR1 ^ 2 * tetGenR2 * tetGenR1
      | 10 => tetGenR2 * tetGenR1 * tetGenR2
      | 11 => tetGenR2 * tetGenR1 ^ 2 * tetGenR2 := by
  fin_cases g <;> rfl

private def tetShift : Fin 12 → Fin 3
  | 0 | 3 | 8 | 9 => 0
  | 1 | 4 | 5 | 10 => 1
  | 2 | 6 | 7 | 11 => 2

private def tetSign : Fin 12 → Fin 3 → ℤ
  | 0 | 1 | 2 => ![1, 1, 1]
  | 3 | 5 | 7 => ![-1, 1, -1]
  | 4 | 8 | 11 => ![1, -1, -1]
  | 6 | 9 | 10 => ![-1, -1, 1]

private def tetMatZ (g : Fin 12) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ if (i + tetShift g : Fin 3) = j then tetSign g i else 0

private lemma tetMatZ_inj : ∀ i j : Fin 12, tetMatZ i = tetMatZ j → i = j := by decide
private lemma tetMatZ_unitary : ∀ g : Fin 12, (tetMatZ g)ᵀ * tetMatZ g = 1 := by decide
private lemma tetMatZ_det : ∀ g : Fin 12, (tetMatZ g).det = 1 := by decide
private lemma tetMatZ_mul_closed :
    ∀ i j : Fin 12, ∃ k : Fin 12, tetMatZ i * tetMatZ j = tetMatZ k := by decide
private lemma tetMatZ_transpose_closed :
    ∀ i : Fin 12, ∃ k : Fin 12, (tetMatZ i)ᵀ = tetMatZ k := by decide
private lemma tetMatZ_sum : ∑ g : Fin 12, tetMatZ g = 0 := by decide

private lemma tetGroupMatrix_eq_map (g : Fin 12) :
    tetGroupMatrix g = (Int.castRingHom ℝ).mapMatrix (tetMatZ g) := by
  fin_cases g <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [tetGroupMatrix, tetGenR1_def, tetGenR2_def, pow_two, tetMatZ, tetShift, tetSign,
        Matrix.mul_apply, Fin.sum_univ_three])

/-- All 12 matrices in `tetGroupMatrix` are pairwise distinct. -/
theorem injective_tetGroupMatrix : Function.Injective tetGroupMatrix := by
  intro i j hij
  refine tetMatZ_inj i j (Matrix.ext fun r s ↦ Int.cast_injective (α := ℝ) ?_)
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M r s) hij
  simpa [tetGroupMatrix_eq_map] using h

/-- Every matrix in `tetGroupMatrix` is orthogonal (`∈ Matrix.unitaryGroup (Fin 3) ℝ`). -/
theorem tetGroupMatrix_mem_unitaryGroup (g : Fin 12) :
    tetGroupMatrix g ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff', tetGroupMatrix_eq_map, Matrix.star_eq_conjTranspose]
  have hT : (((Int.castRingHom ℝ).mapMatrix (tetMatZ g))ᴴ) =
      (Int.castRingHom ℝ).mapMatrix (tetMatZ g)ᵀ := by
    ext i j; simp
  rw [hT, ← map_mul, tetMatZ_unitary g, map_one]

/-- Every matrix in `tetGroupMatrix` has determinant $+1$, hence lies in $SO(3)$. -/
@[simp] theorem det_tetGroupMatrix (g : Fin 12) : (tetGroupMatrix g).det = 1 := by
  rw [tetGroupMatrix_eq_map, ← RingHom.map_det, tetMatZ_det, map_one]

/-- `tetGroupMatrix` is closed under matrix multiplication. -/
theorem tetGroupMatrix_mul_closed (i j : Fin 12) :
    ∃ k : Fin 12, tetGroupMatrix i * tetGroupMatrix j = tetGroupMatrix k := by
  obtain ⟨k, hk⟩ := tetMatZ_mul_closed i j
  exact ⟨k, by simp_rw [tetGroupMatrix_eq_map, ← map_mul, hk]⟩

/-- `tetGroupMatrix` is closed under matrix transpose / inversion. -/
theorem tetGroupMatrix_transpose_closed (i : Fin 12) :
    ∃ k : Fin 12, (tetGroupMatrix i)ᵀ = tetGroupMatrix k := by
  obtain ⟨k, hk⟩ := tetMatZ_transpose_closed i
  exact ⟨k, by simp_rw [tetGroupMatrix_eq_map, RingHom.mapMatrix_apply, ← Matrix.transpose_map, hk]⟩

/-- Zero-sum matrix identity $\sum_{R \in G} R = 0$ (Appendix A.2, `UnbiasedLossV9.tex:1212`). -/
theorem sum_tetGroupMatrix : ∑ g : Fin 12, tetGroupMatrix g = 0 := by
  simp_rw [tetGroupMatrix_eq_map]; rw [← map_sum, tetMatZ_sum, map_zero]

/-- The order-12 tetrahedral rotation subgroup $G \subset SO(3)$ as a `Subgroup` of
`Matrix.unitaryGroup (Fin 3) ℝ`. -/
def tetGroup : Subgroup (Matrix.unitaryGroup (Fin 3) ℝ) where
  carrier := {U | ∃ g : Fin 12, (U : Matrix (Fin 3) (Fin 3) ℝ) = tetGroupMatrix g}
  mul_mem' := by
    rintro U V ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨k, hk⟩ := tetGroupMatrix_mul_closed i j
    exact ⟨k, by rw [Submonoid.coe_mul, hi, hj, hk]⟩
  one_mem' := ⟨0, by simp [tetGroupMatrix]⟩
  inv_mem' := by
    rintro U ⟨i, hi⟩
    obtain ⟨k, hk⟩ := tetGroupMatrix_transpose_closed i
    refine ⟨k, ?_⟩
    change ((star U : Matrix.unitaryGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) = _
    simpa [Matrix.star_eq_conjTranspose, hi] using hk

theorem mem_tetGroup_iff {U : Matrix.unitaryGroup (Fin 3) ℝ} :
    U ∈ tetGroup ↔ ∃ g : Fin 12, (U : Matrix (Fin 3) (Fin 3) ℝ) = tetGroupMatrix g :=
  Iff.rfl

/-- Every element of `tetGroup` has determinant $+1$. -/
theorem det_mem_tetGroup {U : Matrix.unitaryGroup (Fin 3) ℝ} (hU : U ∈ tetGroup) :
    (U : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
  obtain ⟨g, hg⟩ := hU; rw [hg, det_tetGroupMatrix]

/-- `tetGroup` has exact cardinality $12$. -/
theorem nat_card_tetGroup : Nat.card tetGroup = 12 := by
  let e : Fin 12 ≃ tetGroup :=
    { toFun := fun g ↦ ⟨⟨tetGroupMatrix g, tetGroupMatrix_mem_unitaryGroup g⟩, g, rfl⟩
      invFun := fun U ↦ U.2.choose
      left_inv := fun g ↦ injective_tetGroupMatrix
        (⟨⟨tetGroupMatrix g, tetGroupMatrix_mem_unitaryGroup g⟩, g, rfl⟩ :
          tetGroup).2.choose_spec.symm
      right_inv := fun U ↦ Subtype.ext (Subtype.ext U.2.choose_spec.symm) }
  simpa [Nat.card_fin] using Nat.card_congr e.symm

/-- Linear isometries on $\mathbb{R}^3$ induced by the 12 rotations of `tetGroupMatrix`. -/
def tetGroupIso (g : Fin 12) : E³ ≃ₗᵢ[ℝ] E³ :=
  Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨tetGroupMatrix g, tetGroupMatrix_mem_unitaryGroup g⟩

private lemma tetGroupIso_apply_coord (g : Fin 12) (x : E³) (i : Fin 3) :
    tetGroupIso g x i = (tetSign g i : ℝ) * x (i + tetShift g) := by
  rw [tetGroupIso, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  have heq : ∀ j : Fin 3, tetGroupMatrix g i j =
      if (i + tetShift g : Fin 3) = j then (tetSign g i : ℝ) else 0 := fun j ↦ by
    rw [tetGroupMatrix_eq_map]; simp [tetMatZ]
  simp [Matrix.mulVec, dotProduct, heq]

@[simp] theorem tetGroupIso_zero (x : E³) : tetGroupIso 0 x = x :=
  ext_fin3 (by simp [tetGroupIso_apply_coord, tetShift, tetSign])
    (by simp [tetGroupIso_apply_coord, tetShift, tetSign])
    (by simp [tetGroupIso_apply_coord, tetShift, tetSign])

/-- Every rotation `tetGroupIso g` has determinant $+1$. -/
@[simp] theorem det_tetGroupIso (g : Fin 12) :
    LinearMap.det (tetGroupIso g).toLinearMap = 1 := by
  change LinearMap.det (Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨tetGroupMatrix g, tetGroupMatrix_mem_unitaryGroup g⟩).toLinearIsometry.toLinearMap = 1
  rw [Matrix.UnitaryGroup.det_toLinearIsometryEquiv, det_tetGroupMatrix]

/-- Every element of `tetGroupIso` leaves `refTetrahedron` invariant: $R_g^{-1}(T) = T$. -/
theorem tetGroupIso_preimage_refTetrahedron (g : Fin 12) :
    tetGroupIso g ⁻¹' refTetrahedron = refTetrahedron := by
  ext x
  simp only [Set.mem_preimage, mem_refTetrahedron_iff, tetGroupIso_apply_coord]
  fin_cases g <;>
    simp only [tetShift, tetSign, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_one, Int.cast_neg, one_mul, neg_mul] <;>
    norm_num <;>
    exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩,
      fun ⟨a, b, c, d⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Every element of `tetGroupIso` preserves `refTetrahedron`: $R_g(T) = T$. -/
@[simp] theorem tetGroupIso_image_refTetrahedron (g : Fin 12) :
    tetGroupIso g '' refTetrahedron = refTetrahedron := by
  have hpre := tetGroupIso_preimage_refTetrahedron g
  ext y
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (Set.ext_iff.mp hpre x).mpr hx,
    fun hy ↦ ⟨(tetGroupIso g).symm y,
      (Set.ext_iff.mp hpre ((tetGroupIso g).symm y)).mp (by simpa using hy),
      (tetGroupIso g).apply_symm_apply y⟩⟩

/-- Each `tetGroupIso g` preserves Lebesgue measure restricted to `refTetrahedron`. -/
theorem measurePreserving_tetGroupIso_refTetrahedron (g : Fin 12) :
    MeasurePreserving (tetGroupIso g) (volume.restrict refTetrahedron)
      (volume.restrict refTetrahedron) := by
  simpa [tetGroupIso_preimage_refTetrahedron g] using
    (tetGroupIso g).measurePreserving.restrict_preimage_emb
      (tetGroupIso g).toHomeomorph.toMeasurableEquiv.measurableEmbedding refTetrahedron

/-- Zero-sum orbit identity $\sum_{R \in G} R x = 0$ (Appendix A.2). -/
theorem sum_tetGroupIso_apply (x : E³) : ∑ g : Fin 12, tetGroupIso g x = 0 := by
  refine ext_fin3 ?_ ?_ ?_ <;>
    · rw [WithLp.ofLp_sum, Finset.sum_apply, sum_univ_twelve, PiLp.zero_apply]
      simp only [tetGroupIso_apply_coord, tetShift, tetSign, Fin.isValue]
      norm_num; ring

/-- Quadratic orbit identity $\sum_{R \in G} (R x)_i^2 = 4 \|x\|^2$ for every coordinate
$i \in \{0, 1, 2\}$ (Appendix A.2, `UnbiasedLossV9.tex:1226`). -/
theorem sum_sq_tetGroupIso_apply (x : E³) (i : Fin 3) :
    ∑ g : Fin 12, (tetGroupIso g x i) ^ 2 = 4 * ‖x‖ ^ 2 := by
  rw [norm_sq_eq_coords]
  fin_cases i <;>
    · rw [sum_univ_twelve]
      simp only [tetGroupIso_apply_coord, tetShift, tetSign, Fin.isValue]
      norm_num; ring

/-- Mixed quadratic orbit identity $\sum_{R \in G} (R x)_i (R x)_j = 0$ for $i \ne j$
(Appendix A.2, `UnbiasedLossV9.tex:1216`). -/
theorem sum_mul_tetGroupIso_apply (x : E³) {i j : Fin 3} (hij : i ≠ j) :
    ∑ g : Fin 12, tetGroupIso g x i * tetGroupIso g x j = 0 := by
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals
    · rw [sum_univ_twelve]
      simp only [tetGroupIso_apply_coord, tetShift, tetSign, Fin.isValue]
      norm_num; ring

/-! ### 2. 13-Point Order-2 Quadrature Rule $P_2^{\mathrm{tet}}$ (Appendix A.2) -/

/-- Outer quadrature node weight $w_1(x) = 2 / (15 \|x\|^2)$ for $P_2^{\mathrm{tet}}$
(Equation (28), `UnbiasedLossV9.tex:716`). -/
def p2TetWeight (x : E³) : ℝ := 2 / (15 * ‖x‖ ^ 2)

theorem p2TetWeight_def (x : E³) : p2TetWeight x = 2 / (15 * ‖x‖ ^ 2) := by rfl

theorem p2TetWeight_nonneg (x : E³) : 0 ≤ p2TetWeight x := by
  rw [p2TetWeight_def]; positivity

/-- 13-point order-2 quadrature rule $P_2^{\mathrm{tet}}$ on `refTetrahedron`, placing the 12
orbit points `tetGroupIso g x` with weight `p2TetWeight x` and the origin $0$ with weight
$8 / 3 - 8 / (5 \|x\|^2)$ (Equation (27), `UnbiasedLossV9.tex:712`). -/
def p2TetRule (x : E³) : Quadrature.QuadratureRule 3 13 :=
  ⟨Fin.snoc (fun g : Fin 12 ↦ tetGroupIso g x) 0,
    Fin.snoc (fun _ : Fin 12 ↦ p2TetWeight x) (8 / 3 - 8 / (5 * ‖x‖ ^ 2))⟩

theorem p2TetRule_def (x : E³) :
    p2TetRule x = ⟨Fin.snoc (fun g : Fin 12 ↦ tetGroupIso g x) 0,
      Fin.snoc (fun _ : Fin 12 ↦ p2TetWeight x) (8 / 3 - 8 / (5 * ‖x‖ ^ 2))⟩ := by rfl

@[simp, grind =] theorem p2TetRule_nodes_castSucc (x : E³) (g : Fin 12) :
    (p2TetRule x).nodes g.castSucc = tetGroupIso g x := by
  rw [p2TetRule_def]; dsimp; exact Fin.snoc_castSucc _ _ g

@[simp, grind =] theorem p2TetRule_nodes_last (x : E³) :
    (p2TetRule x).nodes (Fin.last 12) = 0 := by
  rw [p2TetRule_def]; dsimp; exact Fin.snoc_last _ _

@[simp, grind =] theorem p2TetRule_weights_castSucc (x : E³) (g : Fin 12) :
    (p2TetRule x).weights g.castSucc = p2TetWeight x := by
  rw [p2TetRule_def]; dsimp; exact Fin.snoc_castSucc _ _ g

@[simp, grind =] theorem p2TetRule_weights_last (x : E³) :
    (p2TetRule x).weights (Fin.last 12) = 8 / 3 - 8 / (5 * ‖x‖ ^ 2) := by
  rw [p2TetRule_def]; dsimp; exact Fin.snoc_last _ _

@[simp] theorem p2TetRule_nodes_zero (x : E³) : (p2TetRule x).nodes 0 = x := by
  change (p2TetRule x).nodes ((0 : Fin 12).castSucc) = x
  rw [p2TetRule_nodes_castSucc, tetGroupIso_zero]

/-- Evaluation formula for `p2TetRule` matching Equation (27) (`UnbiasedLossV9.tex:712`). -/
@[simp] theorem p2TetRule_eval (x : E³) (f : E³ → ℝ) :
    (p2TetRule x).eval f =
      p2TetWeight x * ((∑ g : Fin 12, f (tetGroupIso g x)) - 12 * f 0) + (8 / 3) * f 0 := by
  rw [Quadrature.QuadratureRule.eval_def, Fin.sum_univ_castSucc]
  simp only [p2TetRule_weights_castSucc, p2TetRule_nodes_castSucc,
    p2TetRule_weights_last, p2TetRule_nodes_last, ← Finset.mul_sum]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [p2TetWeight_def]
  · have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    rw [p2TetWeight_def]; field_simp [hn]; ring

@[fun_prop] theorem measurable_p2TetRule : Measurable p2TetRule := by
  refine Quadrature.QuadratureRule.measurable_mk (measurable_pi_iff.mpr fun j ↦ ?_)
    (measurable_pi_iff.mpr fun j ↦ ?_)
  · refine Fin.lastCases measurable_const (fun g ↦ ?_) j
    simp only [Fin.snoc_castSucc]; exact (tetGroupIso g).continuous.measurable
  · refine Fin.lastCases ?_ (fun g ↦ ?_) j
    · simp only [Fin.snoc_last]
      exact measurable_const.sub
        (measurable_const.div (measurable_const.mul (measurable_norm.pow_const 2)))
    · simp only [Fin.snoc_castSucc, p2TetWeight_def]
      exact measurable_const.div (measurable_const.mul (measurable_norm.pow_const 2))

private lemma measurableEmbedding_p2TetRule : MeasurableEmbedding p2TetRule := by
  let r : Quadrature.QuadratureRule 3 13 → E³ := fun ξ ↦ ξ.nodes 0
  have hr : Measurable r := (measurable_pi_apply 0).comp Quadrature.QuadratureRule.measurable_nodes
  have hleft : Function.LeftInverse r p2TetRule := p2TetRule_nodes_zero
  have hrange : MeasurableSet (Set.range p2TetRule) := by
    have heq : Set.range p2TetRule =
        (fun ξ ↦ (p2TetRule (r ξ), ξ)) ⁻¹' Set.diagonal (Quadrature.QuadratureRule 3 13) := by
      ext ξ; simp only [Set.mem_range, Set.mem_preimage, Set.mem_diagonal_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, hleft x], fun h ↦ ⟨r ξ, h⟩⟩
    exact heq ▸ ((measurable_p2TetRule.comp hr).prodMk measurable_id)
      isClosed_diagonal.measurableSet
  refine ⟨hleft.injective, measurable_p2TetRule, fun s hs ↦ ?_⟩
  have himg : p2TetRule '' s = Set.range p2TetRule ∩ r ⁻¹' s := by
    ext ξ; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, Set.mem_preimage]
    exact ⟨fun ⟨x, hx, hgx⟩ ↦ ⟨⟨x, hgx⟩, by simpa [← hgx, hleft x] using hx⟩,
      fun ⟨⟨x, hgx⟩, hrx⟩ ↦ ⟨x, by simpa [← hgx, hleft x] using hrx, hgx⟩⟩
  exact himg ▸ hrange.inter (hr hs)

/-- For $x \in T$, every node of `p2TetRule x` lies in `refTetrahedron`. -/
theorem supportedIn_p2TetRule {x : E³} (hx : x ∈ refTetrahedron) :
    (p2TetRule x).SupportedIn refTetrahedron := fun j ↦ by
  rcases Fin.eq_castSucc_or_eq_last j with ⟨g, rfl⟩ | rfl
  · rw [p2TetRule_nodes_castSucc]
    exact tetGroupIso_image_refTetrahedron g ▸ Set.mem_image_of_mem _ hx
  · rw [p2TetRule_nodes_last]; exact interior_subset zero_mem_interior_refTetrahedron

/-- Sampling probability density $\mathcal{P}(x) = \frac{5}{8} \|x\|^2$ on `refTetrahedron`
(Equation (29), `UnbiasedLossV9.tex:720`). -/
def p2TetDensity (x : E³) : ℝ := (5 / 8 : ℝ) * ‖x‖ ^ 2

theorem p2TetDensity_def (x : E³) : p2TetDensity x = (5 / 8 : ℝ) * ‖x‖ ^ 2 := by rfl

theorem p2TetDensity_nonneg (x : E³) : 0 ≤ p2TetDensity x := by
  rw [p2TetDensity_def]; positivity

/-- Exact integral normalization $\int_T \mathcal{P}(x)\,\mathrm{d}x = 1$. -/
@[simp] theorem setIntegral_p2TetDensity_refTetrahedron :
    ∫ x in refTetrahedron, p2TetDensity x = 1 := by
  simp_rw [p2TetDensity_def]
  rw [integral_const_mul, setIntegral_norm_sq_refTetrahedron]; norm_num

/-- Probability measure `p2TetSampleMeasure` on `refTetrahedron` with density
$\mathcal{P}(x) = \frac{5}{8} \|x\|^2$. -/
def p2TetSampleMeasure : Measure E³ :=
  (volume.restrict refTetrahedron).withDensity (fun x ↦ ENNReal.ofReal (p2TetDensity x))

theorem p2TetSampleMeasure_def :
    p2TetSampleMeasure =
      (volume.restrict refTetrahedron).withDensity (fun x ↦ ENNReal.ofReal (p2TetDensity x)) :=
  by rfl

theorem p2TetSampleMeasure_eq_importanceSamplingMeasure :
    p2TetSampleMeasure = Quadrature.importanceSamplingMeasure refTetrahedron p2TetDensity := by
  rw [p2TetSampleMeasure_def, Quadrature.importanceSamplingMeasure_def]

instance instIsProbabilityMeasureP2TetSampleMeasure :
    IsProbabilityMeasure p2TetSampleMeasure := by
  have hint : IntegrableOn p2TetDensity refTetrahedron volume :=
    ((continuous_norm.pow 2).const_mul (5 / 8 : ℝ)).continuousOn.integrableOn_compact
      isCompact_refTetrahedron
  rw [p2TetSampleMeasure_eq_importanceSamplingMeasure]
  exact Quadrature.isProbabilityMeasure_importanceSamplingMeasure measurableSet_refTetrahedron
    (fun x _ ↦ p2TetDensity_nonneg x) hint setIntegral_p2TetDensity_refTetrahedron

/-- Distribution `p2TetMeasure` of the 13-point random quadrature rule $P_2^{\mathrm{tet}}$
obtained by pushing forward `p2TetSampleMeasure` along `p2TetRule`. -/
def p2TetMeasure : Measure (Quadrature.QuadratureRule 3 13) :=
  p2TetSampleMeasure.map p2TetRule

theorem p2TetMeasure_def : p2TetMeasure = p2TetSampleMeasure.map p2TetRule := by rfl

instance instIsProbabilityMeasureP2TetMeasure : IsProbabilityMeasure p2TetMeasure :=
  ⟨by rw [p2TetMeasure_def, Measure.map_apply measurable_p2TetRule MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma isExactOrder_of_monomials {p J : ℕ} {ξ : Quadrature.QuadratureRule 3 J}
    (hm : ∀ e₀ e₁ e₂ : ℕ, e₀ + e₁ + e₂ ≤ p →
      ξ.eval (fun y ↦ y 0 ^ e₀ * y 1 ^ e₁ * y 2 ^ e₂) =
        ∫ y in refTetrahedron, y 0 ^ e₀ * y 1 ^ e₁ * y 2 ^ e₂) :
    ξ.IsExactOrder refTetrahedron p := by
  intro P hP
  have hfun : Quadrature.evalMvPoly P = fun y ↦
      ∑ s ∈ P.support, Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) y := by
    ext y; conv_lhs => rw [P.as_sum]
    simp_rw [Quadrature.evalMvPoly_def]
    exact map_sum (MvPolynomial.eval (WithLp.ofLp y)) _ P.support
  have hmono_int : ∀ s ∈ P.support,
      IntegrableOn (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)))
        refTetrahedron volume :=
    fun _ _ ↦ (Quadrature.continuous_evalMvPoly _).continuousOn.integrableOn_compact
      isCompact_refTetrahedron
  have heval_sum : ξ.eval (Quadrature.evalMvPoly P) =
      ∑ s ∈ P.support, ξ.eval (Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s))) := by
    rw [hfun, Quadrature.QuadratureRule.eval_def]
    simp_rw [Finset.mul_sum, Quadrature.QuadratureRule.eval_def]; exact Finset.sum_comm
  rw [heval_sum, hfun, integral_finsetSum P.support hmono_int]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s 0 + s 1 + s 2 ≤ p := by
    have h1 : (s.sum fun _ e ↦ e) ≤ p := (Finset.le_sup hs).trans hP
    have h2 : (s.sum fun _ e ↦ e) = s 0 + s 1 + s 2 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three, add_assoc]
    omega
  have hmono_fn : Quadrature.evalMvPoly (MvPolynomial.monomial s (P.coeff s)) =
      fun y ↦ P.coeff s * (y 0 ^ s 0 * y 1 ^ s 1 * y 2 ^ s 2) := by
    ext y
    rw [Quadrature.evalMvPoly_def, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
  rw [hmono_fn, ξ.eval_const_mul, integral_const_mul, hm (s 0) (s 1) (s 2) hs_le]

/-- **Deterministic order-2 exactness of $P_2^{\mathrm{tet}}$** (Appendix A.2): for every $x \ne 0$,
`p2TetRule x` integrates all polynomials of total degree $\le 2$ exactly over `refTetrahedron`. -/
theorem isExactOrder_p2TetRule_two {x : E³} (hx : x ≠ 0) :
    (p2TetRule x).IsExactOrder refTetrahedron 2 := by
  refine isExactOrder_of_monomials fun e₀ e₁ e₂ hdeg ↦ ?_
  have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hlin : ∀ i : Fin 3, (p2TetRule x).eval (fun y ↦ y i) = ∫ y in refTetrahedron, y i :=
    fun i ↦ by
      have horb := congrArg (fun z : E³ ↦ z i) (sum_tetGroupIso_apply x)
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply] at horb
      rw [p2TetRule_eval, PiLp.zero_apply, horb, setIntegral_coord_refTetrahedron]; ring
  have hsq : ∀ i : Fin 3,
      (p2TetRule x).eval (fun y ↦ y i ^ 2) = ∫ y in refTetrahedron, y i ^ 2 := fun i ↦ by
    rw [p2TetRule_eval, PiLp.zero_apply, zero_pow two_ne_zero, sum_sq_tetGroupIso_apply,
      setIntegral_sq_coord_refTetrahedron, p2TetWeight_def]
    field_simp [hn2]; ring
  have hmul : ∀ {i j : Fin 3}, i ≠ j →
      (p2TetRule x).eval (fun y ↦ y i * y j) = ∫ y in refTetrahedron, y i * y j := fun hij ↦ by
    rw [p2TetRule_eval, PiLp.zero_apply, zero_mul, sum_mul_tetGroupIso_apply x hij,
      setIntegral_mul_coord_refTetrahedron hij]; ring
  have hcases : (e₀ = 0 ∧ e₁ = 0 ∧ e₂ = 0) ∨ (e₀ = 1 ∧ e₁ = 0 ∧ e₂ = 0) ∨
      (e₀ = 0 ∧ e₁ = 1 ∧ e₂ = 0) ∨ (e₀ = 0 ∧ e₁ = 0 ∧ e₂ = 1) ∨
      (e₀ = 2 ∧ e₁ = 0 ∧ e₂ = 0) ∨ (e₀ = 0 ∧ e₁ = 2 ∧ e₂ = 0) ∨
      (e₀ = 0 ∧ e₁ = 0 ∧ e₂ = 2) ∨ (e₀ = 1 ∧ e₁ = 1 ∧ e₂ = 0) ∨
      (e₀ = 1 ∧ e₁ = 0 ∧ e₂ = 1) ∨ (e₀ = 0 ∧ e₁ = 1 ∧ e₂ = 1) := by omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [pow_zero, mul_one, p2TetRule_eval, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, setIntegral_const, Measure.real,
      volume_refTetrahedron_toReal, smul_eq_mul]; ring
  · simpa using hlin 0
  · simpa using hlin 1
  · simpa using hlin 2
  · simpa using hsq 0
  · simpa using hsq 1
  · simpa using hsq 2
  · simpa using hmul (by decide : (0 : Fin 3) ≠ 1)
  · simpa using hmul (by decide : (0 : Fin 3) ≠ 2)
  · simpa using hmul (by decide : (1 : Fin 3) ≠ 2)

/-- **Stochastic order-2 exactness of `p2TetMeasure`** (`UnbiasedLossV9.tex:727`, App A.2). -/
theorem isStochasticOrder_p2TetMeasure :
    Quadrature.IsStochasticOrder p2TetMeasure refTetrahedron 2 := by
  rw [Quadrature.isStochasticOrder_iff]
  have hae_x : p2TetSampleMeasure ({0} : Set E³) = 0 :=
    withDensity_absolutelyContinuous _ _
      (le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le)
  have hae_img : ∀ᵐ ξ ∂p2TetMeasure, ξ ∈ p2TetRule '' ({0}ᶜ : Set E³) := by
    rw [ae_iff, p2TetMeasure_def]
    change (p2TetSampleMeasure.map p2TetRule) (p2TetRule '' ({0}ᶜ : Set E³))ᶜ = 0
    rw [Measure.map_apply measurable_p2TetRule
      (measurableEmbedding_p2TetRule.measurableSet_image.mpr
        (measurableSet_singleton 0).compl).compl]
    have hpre : p2TetRule ⁻¹' (p2TetRule '' ({0}ᶜ : Set E³))ᶜ = ({0} : Set E³) := by
      ext x; simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun h ↦ by_contra fun hx ↦ h ⟨x, hx, rfl⟩,
        fun hx ⟨y, hy, hyx⟩ ↦ hy (measurableEmbedding_p2TetRule.injective hyx ▸ hx)⟩
    rwa [hpre]
  filter_upwards [hae_img] with ξ ⟨x, hx, hξ⟩
  exact hξ ▸ isExactOrder_p2TetRule_two hx

/-- **Unbiasedness of $P_2^{\mathrm{tet}}$** (Appendix A.2, `UnbiasedLossV9.tex:1229-1237`):
for every $f \in L^1(T)$, $\xi \mapsto \xi.\mathrm{eval}\,f$ is `p2TetMeasure`-integrable with
expectation $\int_T f$. -/
theorem isUnbiasedRule_p2TetMeasure :
    Quadrature.IsUnbiasedRule p2TetMeasure refTetrahedron := by
  intro f hf
  have hfg : ∀ g : Fin 12, IntegrableOn (fun x ↦ f (tetGroupIso g x)) refTetrahedron volume :=
    fun g ↦ ((measurePreserving_tetGroupIso_refTetrahedron g).integrable_comp_emb
      (tetGroupIso g).toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hf
  have hsum_int : IntegrableOn (fun x ↦ (1 / 12 : ℝ) * ∑ g : Fin 12, f (tetGroupIso g x))
      refTetrahedron volume :=
    (integrable_finsetSum Finset.univ fun g _ ↦ hfg g).const_mul _
  have hc_int : IntegrableOn
      (fun x ↦ (-1 + (8 / 3 : ℝ) * p2TetDensity x) * f 0) refTetrahedron volume :=
    ((continuous_const.add (continuous_const.mul ((continuous_norm.pow 2).const_mul _))).mul
      continuous_const).continuousOn.integrableOn_compact isCompact_refTetrahedron
  have hae_ne : ∀ᵐ x ∂(volume.restrict refTetrahedron), x ≠ 0 := by
    rw [ae_iff, show {a : E³ | ¬a ≠ 0} = {0} from by ext; simp]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le
  have hae_eq : (fun x : E³ ↦ (ENNReal.ofReal (p2TetDensity x)).toReal • (p2TetRule x).eval f)
      =ᵐ[volume.restrict refTetrahedron]
      fun x ↦ (1 / 12 : ℝ) * (∑ g : Fin 12, f (tetGroupIso g x)) +
        (-1 + (8 / 3 : ℝ) * p2TetDensity x) * f 0 := by
    filter_upwards [hae_ne] with x hx
    have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
    rw [ENNReal.toReal_ofReal (p2TetDensity_nonneg x), smul_eq_mul, p2TetRule_eval,
      p2TetWeight_def, p2TetDensity_def]
    field_simp [hn2]; ring
  have hdens_meas : AEMeasurable (fun x : E³ ↦ ENNReal.ofReal (p2TetDensity x))
      (volume.restrict refTetrahedron) :=
    ((continuous_norm.pow 2).const_mul _).aemeasurable.ennreal_ofReal
  refine ⟨?_, ?_⟩
  · rw [p2TetMeasure_def, measurableEmbedding_p2TetRule.integrable_map_iff, p2TetSampleMeasure_def,
      integrable_withDensity_iff_integrable_smul₀' hdens_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact (hsum_int.add hc_int).congr hae_eq.symm
  · rw [p2TetMeasure_def, measurableEmbedding_p2TetRule.integral_map, p2TetSampleMeasure_def,
      integral_withDensity_eq_integral_toReal_smul₀ hdens_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_congr_ae hae_eq, integral_add hsum_int hc_int, integral_const_mul,
      integral_finsetSum Finset.univ fun g _ ↦ hfg g]
    have hterm : ∀ g : Fin 12,
        (∫ x in refTetrahedron, f (tetGroupIso g x)) = ∫ y in refTetrahedron, f y := fun g ↦
      (measurePreserving_tetGroupIso_refTetrahedron g).integral_comp
        (tetGroupIso g).toHomeomorph.toMeasurableEquiv.measurableEmbedding f
    have hconst_term :
        (∫ x in refTetrahedron, (-1 + (8 / 3 : ℝ) * p2TetDensity x) * f 0) = 0 := by
      have hp_int : IntegrableOn p2TetDensity refTetrahedron volume :=
        ((continuous_norm.pow 2).const_mul _).continuousOn.integrableOn_compact
          isCompact_refTetrahedron
      rw [integral_mul_const,
        integral_add (integrableOn_const isBounded_refTetrahedron.measure_lt_top.ne)
          (hp_int.const_mul _),
        setIntegral_const, Measure.real, volume_refTetrahedron_toReal, smul_eq_mul,
        integral_const_mul, setIntegral_p2TetDensity_refTetrahedron]
      ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      hconst_term]
    ring

/-- **Negative center-weight witness**: for $0 < \|x\|^2 < 3/5$, the origin weight of
`p2TetRule x` is strictly negative. -/
theorem p2TetRule_center_weight_neg {x : E³} (hx0 : x ≠ 0) (hx : ‖x‖ ^ 2 < 3 / 5) :
    (p2TetRule x).weights (Fin.last 12) < 0 := by
  rw [p2TetRule_weights_last]
  have hn : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hlt : 8 / 3 < 8 / (5 * ‖x‖ ^ 2) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
  linarith

/-- **Unbounded weight witness**: for every $M \in \mathbb{R}$, there exists
$x \in T \setminus \{0\}$ whose outer node weight exceeds $M$ and whose center weight is below
$-M$. -/
theorem p2TetRule_weights_unbounded (M : ℝ) :
    ∃ x ∈ refTetrahedron, x ≠ 0 ∧
      M < (p2TetRule x).weights 0 ∧ (p2TetRule x).weights (Fin.last 12) < -M := by
  let K : ℝ := max M 1
  have hK1 : 1 ≤ K := le_max_right M 1
  let t : ℝ := 1 / (8 * K)
  have ht_pos : 0 < t := by positivity
  have ht_le1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let x : E³ := vec3 t 0 0
  have hx_mem : x ∈ refTetrahedron := by
    rw [mem_refTetrahedron_iff]; dsimp [x, vec3]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have := congrArg (fun z : E³ ↦ z 0) h0
    dsimp [x, vec3] at this; linarith
  have hnorm_sq : ‖x‖ ^ 2 = t ^ 2 := by rw [norm_sq_eq_coords]; dsimp [x, vec3]; ring
  have hK2 : K ≤ K ^ 2 := le_self_pow₀ hK1 (by decide)
  have hw0 : M < (p2TetRule x).weights 0 := by
    change M < (p2TetRule x).weights ((0 : Fin 12).castSucc)
    rw [p2TetRule_weights_castSucc, p2TetWeight_def, hnorm_sq,
      show 2 / (15 * t ^ 2) = 128 * K ^ 2 / 15 from by dsimp [t]; field_simp; ring]
    linarith [le_max_left M 1]
  have hw12 : (p2TetRule x).weights (Fin.last 12) < -M := by
    rw [p2TetRule_weights_last, hnorm_sq,
      show 8 / (5 * t ^ 2) = 512 * K ^ 2 / 5 from by dsimp [t]; field_simp; ring]
    linarith [le_max_left M 1]
  exact ⟨x, hx_mem, hx_ne, hw0, hw12⟩

/-! ### 3. Spherical Rejection Sampler and Printed Radius Discrepancy -/

/-- Corrected spherical rejection proposal map $(u, \theta) \mapsto (\sqrt{3} u^{1/5}) \theta$ on
$\mathbb{R} \times S^2 \to \mathbb{R}^3$ (`UnbiasedLossV9.tex:722`, restoring the missing
$\sqrt{3}$ circumradius factor). -/
def tetBallSample : ℝ × Metric.sphere (0 : E³) 1 → E³ :=
  fun p ↦ (Real.sqrt 3 * p.1 ^ (1 / 5 : ℝ)) • (p.2 : E³)

theorem tetBallSample_def (p : ℝ × Metric.sphere (0 : E³) 1) :
    tetBallSample p = (Real.sqrt 3 * p.1 ^ (1 / 5 : ℝ)) • (p.2 : E³) := by rfl

@[fun_prop] theorem continuous_tetBallSample : Continuous tetBallSample := by
  unfold tetBallSample
  exact (continuous_const.mul (continuous_fst.rpow_const fun _ ↦ Or.inr (by norm_num))).smul
    (continuous_subtype_val.comp continuous_snd)

@[fun_prop] theorem measurable_tetBallSample : Measurable tetBallSample :=
  continuous_tetBallSample.measurable

/-- Every sample `tetBallSample (u, θ)` with $u \in (0, 1)$ lies in the open ball
$B_{\sqrt{3}}(0)$. -/
theorem tetBallSample_mem_ball {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    (θ : Metric.sphere (0 : E³) 1) :
    tetBallSample (u, θ) ∈ Metric.ball (0 : E³) (Real.sqrt 3) := by
  rw [Metric.mem_ball, dist_zero_right, tetBallSample_def, norm_smul, norm_eq_of_mem_sphere θ,
    mul_one, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hu0.le _))]
  have hrpow : u ^ (1 / 5 : ℝ) < 1 := Real.rpow_lt_one hu0.le hu1 (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith

private lemma toSphere_univ_fin_three :
    (volume : Measure E³).toSphere Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_three]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [show (3 : ℕ) = ENNReal.ofReal 3 from by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

private lemma toSphere_real_univ_fin_three :
    (volume : Measure E³).toSphere.real Set.univ = 4 * Real.pi := by
  have h1 : (∫ s in Set.Ioo (0 : ℝ) 1, s ^ (Module.finrank ℝ E³ - 1)) *
      (volume : Measure E³).toSphere.real Set.univ =
      (volume : Measure E³).real (Metric.ball (0 : E³) 1) :=
    TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
  have hvol : (volume : Measure E³).real (Metric.ball (0 : E³) 1) = 4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]; ring
  have hint : ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (Module.finrank ℝ E³ - 1) = 1 / 3 := by
    rw [finrank_euclideanSpace_fin, show (3 : ℕ) - 1 = 2 by rfl, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow]; norm_num
  rw [hint, hvol] at h1; linarith

/-- Exact weighted ball integral $\int_{B_{\sqrt{3}}(0)} \|x\|^2\,\mathrm{d}x =
\frac{36 \sqrt{3} \pi}{5}$ (`UnbiasedLossV9.tex:725`). -/
theorem setIntegral_norm_sq_ball_sqrt_three :
    ∫ x in Metric.ball (0 : E³) (Real.sqrt 3), ‖x‖ ^ 2 = 36 * Real.sqrt 3 * Real.pi / 5 := by
  have hint : IntegrableOn (fun x : E³ ↦ ‖x‖ ^ 2) (Metric.ball (0 : E³) (Real.sqrt 3)) volume :=
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (Real.sqrt 3))).mono_set Metric.ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint, finrank_euclideanSpace_fin]
  have hinner : ∀ s ∈ Set.Ioo (0 : ℝ) (Real.sqrt 3),
      s ^ (3 - 1) • ∫ θ : Metric.sphere (0 : E³) 1, ‖s • (θ : E³)‖ ^ 2
        ∂(volume : Measure E³).toSphere = (4 * Real.pi) * s ^ 4 := fun s hs ↦ by
    have hnorm : ∀ θ : Metric.sphere (0 : E³) 1, ‖s • (θ : E³)‖ ^ 2 = s ^ 2 := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
    simp_rw [hnorm, integral_const, smul_eq_mul, toSphere_real_univ_fin_three]; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (Real.sqrt_nonneg 3),
    integral_pow, zero_pow (by decide), sub_zero]
  have hs3_pow5 : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 5 = (Real.sqrt 3 ^ 2) ^ 2 * Real.sqrt 3 := by ring
      _ = 9 * Real.sqrt 3 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [hs3_pow5]; ring

/-- **Exact spherical rejection acceptance probability** (Equation (30),
`UnbiasedLossV9.tex:725`):
$\frac{\int_T \|x\|^2\,\mathrm{d}x}{\int_{B_{\sqrt{3}}(0)} \|x\|^2\,\mathrm{d}x}
= \frac{2\sqrt{3}}{27\pi}$. -/
theorem tetRejectionAcceptanceProb_eq :
    (∫ x in refTetrahedron, ‖x‖ ^ 2) /
      (∫ x in Metric.ball (0 : E³) (Real.sqrt 3), ‖x‖ ^ 2) =
      2 * Real.sqrt 3 / (27 * Real.pi) := by
  rw [setIntegral_norm_sq_refTetrahedron, setIntegral_norm_sq_ball_sqrt_three]
  have hs3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp [hs3_ne, Real.pi_ne_zero]
  nlinarith [hs3_sq]

/-- The spherical rejection acceptance probability $2\sqrt{3} / (27\pi)$ lies in $(0, 1)$. -/
theorem tetRejectionAcceptanceProb_mem_Ioo :
    2 * Real.sqrt 3 / (27 * Real.pi) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs3_lt : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith [Real.pi_gt_three])⟩

/-- Normalized proposal distribution on $B_{\sqrt{3}}(0)$ with radial quadratic density
$\rho_B(x) = \frac{5}{36\sqrt{3}\pi} \|x\|^2$. -/
def tetBallProposalMeasure : Measure E³ :=
  (volume.restrict (Metric.ball (0 : E³) (Real.sqrt 3))).withDensity
    (fun x ↦ ENNReal.ofReal ((5 / (36 * Real.sqrt 3 * Real.pi)) * ‖x‖ ^ 2))

theorem tetBallProposalMeasure_def :
    tetBallProposalMeasure =
      (volume.restrict (Metric.ball (0 : E³) (Real.sqrt 3))).withDensity
        (fun x ↦ ENNReal.ofReal ((5 / (36 * Real.sqrt 3 * Real.pi)) * ‖x‖ ^ 2)) := by rfl

instance instIsProbabilityMeasureTetBallProposalMeasure :
    IsProbabilityMeasure tetBallProposalMeasure := by
  refine ⟨?_⟩
  have hint : IntegrableOn (fun x : E³ ↦ (5 / (36 * Real.sqrt 3 * Real.pi)) * ‖x‖ ^ 2)
      (Metric.ball (0 : E³) (Real.sqrt 3)) volume :=
    ((continuous_norm.pow 2).const_mul _).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (Real.sqrt 3)) |>.mono_set Metric.ball_subset_closedBall
  rw [tetBallProposalMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_ball fun _ _ ↦ by positivity),
    integral_const_mul, setIntegral_norm_sq_ball_sqrt_three]
  have hs3_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [show (5 / (36 * Real.sqrt 3 * Real.pi)) * (36 * Real.sqrt 3 * Real.pi / 5) = 1 from by
    field_simp [hs3_ne, Real.pi_ne_zero], ENNReal.ofReal_one]

/-- **Rejection proposal pushforward theorem**: pushing forward the product of uniform
$u \in (0, 1)$ and normalized uniform surface measure on $S^2$ along `tetBallSample` yields
`tetBallProposalMeasure`. -/
theorem map_tetBallSample_prod_toSphere :
    ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
      (((volume : Measure E³).toSphere Set.univ)⁻¹ • (volume : Measure E³).toSphere)).map
        tetBallSample =
      tetBallProposalMeasure := by
  let μU : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let μS : Measure (Metric.sphere (0 : E³) 1) :=
    ((volume : Measure E³).toSphere Set.univ)⁻¹ • (volume : Measure E³).toSphere
  have hμU_prob : IsProbabilityMeasure μU := ⟨by simp [μU, Real.volume_Ioo]⟩
  have hμS_prob : IsProbabilityMeasure μS := ⟨by
    simp only [μS, smul_apply, smul_eq_mul, toSphere_univ_fin_three]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      ENNReal.ofReal_ne_top⟩
  let R : ℝ := Real.sqrt 3
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by norm_num)
  let ψ : ℝ → ℝ := fun r ↦ (r / R) ^ 5
  let ψ' : ℝ → ℝ := fun r ↦ (5 / (9 * R)) * r ^ 4
  have hR2 : R ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hψ_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) R, HasDerivWithinAt ψ (ψ' r) (Set.Ioo 0 R) r :=
    fun r _ ↦ by
      have hd : HasDerivAt ψ (5 * (r / R) ^ 4 * (1 / R)) r := by
        simpa [ψ, Function.comp_def] using
          ((hasDerivAt_pow 5 (r / R)).comp r ((hasDerivAt_id r).div_const R))
      have heq : 5 * (r / R) ^ 4 * (1 / R) = ψ' r := by
        calc 5 * (r / R) ^ 4 * (1 / R) = 5 / ((R ^ 2) ^ 2 * R) * r ^ 4 := by ring
          _ = ψ' r := by dsimp [ψ']; rw [hR2]; norm_num
      exact (heq ▸ hd).hasDerivWithinAt
  have hψ_mono : MonotoneOn ψ (Set.Ioo 0 R) := fun a ha b hb hab ↦
    pow_le_pow_left₀ (div_nonneg ha.1.le hR_pos.le) (div_le_div_of_nonneg_right hab hR_pos.le) 5
  have hψ_img : ψ '' Set.Ioo 0 R = Set.Ioo 0 1 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioo, ψ]
    refine ⟨fun ⟨r, ⟨hr0, hrR⟩, hru⟩ ↦ hru ▸ ⟨pow_pos (div_pos hr0 hR_pos) 5,
      pow_lt_one₀ (div_nonneg hr0.le hR_pos.le) ((div_lt_one hR_pos).mpr hrR) (by decide)⟩,
      fun ⟨hu0, hu1⟩ ↦ ?_⟩
    have hrpow : u ^ (1 / 5 : ℝ) < 1 := Real.rpow_lt_one hu0.le hu1 (by norm_num)
    refine ⟨R * u ^ (1 / 5 : ℝ), ⟨mul_pos hR_pos (Real.rpow_pos_of_pos hu0 _), by nlinarith⟩, ?_⟩
    rw [mul_div_cancel_left₀ _ hR_pos.ne', ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  let cB : ℝ := 5 / (36 * R * Real.pi)
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.map_apply measurable_tetBallSample hA]
  change (μU.prod μS) (tetBallSample ⁻¹' A) = tetBallProposalMeasure A
  rw [← lintegral_indicator_one (measurable_tetBallSample hA),
    show (tetBallSample ⁻¹' A).indicator (1 : ℝ × Metric.sphere (0 : E³) 1 → ℝ≥0∞) =
      (A.indicator 1) ∘ tetBallSample from
        funext fun p ↦ by by_cases h : tetBallSample p ∈ A <;> simp [h],
    lintegral_prod_symm _
      (measurable_one.indicator hA |>.comp measurable_tetBallSample).aemeasurable]
  have hS_step : ∀ θ : Metric.sphere (0 : E³) 1,
      (∫⁻ u, ((A.indicator 1) ∘ tetBallSample) (u, θ) ∂μU) =
        ∫⁻ r in Set.Ioo 0 R, ENNReal.ofReal (ψ' r) * A.indicator 1 (r • (θ : E³)) := fun θ ↦ by
    change (∫⁻ u in Set.Ioo 0 1, A.indicator 1 ((R * u ^ (1 / 5 : ℝ)) • (θ : E³))) = _
    rw [← hψ_img, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
      hψ_deriv hψ_mono]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr_eq : R * ψ r ^ (1 / 5 : ℝ) = r := by
      dsimp [ψ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hr.1.le hR_pos.le)]
      norm_num; exact mul_div_cancel₀ r hR_pos.ne'
    rw [hr_eq]
  simp_rw [hS_step]
  have hinv_top : (ENNReal.ofReal (4 * Real.pi))⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [show μS = (ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure E³).toSphere from by
      dsimp [μS]; rw [toSphere_univ_fin_three],
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' (hr := hinv_top)]
  let fT : E³ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (cB * ‖x‖ ^ 2) * (Metric.ball (0 : E³) R ∩ A).indicator 1 x
  have hfT_meas : Measurable fT :=
    ((measurable_norm.pow_const 2).const_mul cB).ennreal_ofReal.mul
      (measurable_one.indicator (measurableSet_ball.inter hA))
  have hθ_eq : ∀ θ : Metric.sphere (0 : E³) 1,
      (ENNReal.ofReal (4 * Real.pi))⁻¹ *
          (∫⁻ r in Set.Ioo 0 R, ENNReal.ofReal (ψ' r) * A.indicator 1 (r • (θ : E³))) =
        ∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (Module.finrank ℝ E³ - 1)) * fT (r • (θ : E³)) := fun θ ↦ by
    rw [← lintegral_const_mul' (hr := hinv_top), ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr0 : 0 < r
    · by_cases hrR : r < R
      · have hmem : r • (θ : E³) ∈ Metric.ball (0 : E³) R := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
            Real.norm_of_nonneg hr0.le]; exact hrR
        rw [Set.indicator_of_mem (s := Set.Ioo 0 R) ⟨hr0, hrR⟩,
          Set.indicator_of_mem (s := Set.Ioi 0) hr0, finrank_euclideanSpace_fin,
          show (3 : ℕ) - 1 = 2 by rfl]
        dsimp [fT]
        by_cases hA_mem : r • (θ : E³) ∈ A
        · simp only [Set.indicator_of_mem (s := A) hA_mem,
            Set.indicator_of_mem (s := Metric.ball 0 R ∩ A) ⟨hmem, hA_mem⟩,
            Pi.one_apply, mul_one]
          have hnorm : ‖r • (θ : E³)‖ ^ 2 = r ^ 2 := by
            rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr0.le]
          rw [hnorm, ← ENNReal.ofReal_inv_of_pos (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [ψ', cB]; field_simp [hR_pos.ne', Real.pi_ne_zero]; ring
        · simp [hA_mem]
      · have hnot : r • (θ : E³) ∉ Metric.ball (0 : E³) R := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
            Real.norm_of_nonneg hr0.le]; exact hrR
        rw [Set.indicator_of_notMem (s := Set.Ioo 0 R) (fun h ↦ hrR h.2),
          Set.indicator_of_mem (s := Set.Ioi 0) hr0]
        dsimp [fT]
        rw [Set.indicator_of_notMem (s := Metric.ball 0 R ∩ A) (fun h ↦ hnot h.1),
          mul_zero, mul_zero]
    · rw [Set.indicator_of_notMem (s := Set.Ioo 0 R) (fun h ↦ hr0 h.1),
        Set.indicator_of_notMem (s := Set.Ioi 0) hr0]
  simp_rw [hθ_eq]
  rw [← TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hfT_meas, tetBallProposalMeasure_def,
    withDensity_apply _ hA, ← lintegral_indicator hA, ← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun x ↦ ?_
  by_cases hxB : x ∈ Metric.ball (0 : E³) (Real.sqrt 3) <;> by_cases hxA : x ∈ A <;>
    simp [fT, cB, R, hxB, hxA]

/-- **Conditional distribution theorem**: conditioning `tetBallSample` pushforward on
`refTetrahedron` recovers `p2TetSampleMeasure`. -/
theorem cond_map_tetBallSample_refTetrahedron :
    ProbabilityTheory.cond
      (((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (((volume : Measure E³).toSphere Set.univ)⁻¹ • (volume : Measure E³).toSphere)).map
          tetBallSample)
      refTetrahedron = p2TetSampleMeasure := by
  rw [map_tetBallSample_prod_toSphere, ProbabilityTheory.cond]
  let B : Set E³ := Metric.ball (0 : E³) (Real.sqrt 3)
  let cB : ℝ := 5 / (36 * Real.sqrt 3 * Real.pi)
  have hcB_pos : 0 < cB := by positivity
  have hdiff_null : volume (refTetrahedron \ B) = 0 := by
    have hsub : refTetrahedron \ B ⊆ Metric.closedBall (0 : E³) (Real.sqrt 3) \ B :=
      Set.sdiff_subset_sdiff_left fun x hx ↦ by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          norm_le_sqrt_three_of_mem_refTetrahedron hx
    refine measure_mono_null hsub ?_
    rw [measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]
  have hrest_eq : volume.restrict (B ∩ refTetrahedron) = volume.restrict refTetrahedron := by
    refine Measure.restrict_congr_set (measure_symmDiff_eq_zero_iff.mp ?_)
    rw [symmDiff_comm, symmDiff_of_ge Set.inter_subset_right,
      show refTetrahedron \ (B ∩ refTetrahedron) = refTetrahedron \ B from by
        ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff]; tauto]
    exact hdiff_null
  have hprop_rest : tetBallProposalMeasure.restrict refTetrahedron =
      (volume.restrict refTetrahedron).withDensity (fun x ↦ ENNReal.ofReal (cB * ‖x‖ ^ 2)) := by
    rw [tetBallProposalMeasure_def, restrict_withDensity measurableSet_refTetrahedron,
      Measure.restrict_restrict measurableSet_refTetrahedron, Set.inter_comm]
    change (volume.restrict (B ∩ refTetrahedron)).withDensity
        (fun x ↦ ENNReal.ofReal (cB * ‖x‖ ^ 2)) = _
    rw [hrest_eq]
  have hprop_tet : tetBallProposalMeasure refTetrahedron = ENNReal.ofReal (cB * (8 / 5)) := by
    have h1 := withDensity_apply (fun x : E³ ↦ ENNReal.ofReal (cB * ‖x‖ ^ 2)) MeasurableSet.univ
      (μ := volume.restrict refTetrahedron)
    rw [Measure.restrict_univ] at h1
    rw [← Measure.restrict_apply_univ, hprop_rest, h1]
    have hint : IntegrableOn (fun x : E³ ↦ cB * ‖x‖ ^ 2) refTetrahedron volume :=
      ((continuous_norm.pow 2).const_mul cB).continuousOn.integrableOn_compact
        isCompact_refTetrahedron
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_refTetrahedron fun _ _ ↦ by positivity),
      integral_const_mul, setIntegral_norm_sq_refTetrahedron]
  rw [hprop_tet, hprop_rest, p2TetSampleMeasure_def]
  refine Measure.ext fun E hE ↦ ?_
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hE, withDensity_apply _ hE,
    ← lintegral_const_mul _ (((measurable_norm.pow_const 2).const_mul cB).ennreal_ofReal)]
  refine lintegral_congr fun x ↦ ?_
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity),
    p2TetDensity_def]
  congr 1
  have hne : cB * (8 / 5) ≠ 0 := by positivity
  field_simp [hcB_pos.ne', hne]

/-- The unscaled radial map $(u, \theta) \mapsto u^{1/5} \theta$ printed in
`UnbiasedLossV9.tex:722` (omitting the $\sqrt{3}$ circumradius factor). -/
def unscaledTetBallSample : ℝ × Metric.sphere (0 : E³) 1 → E³ :=
  fun p ↦ (p.1 ^ (1 / 5 : ℝ)) • (p.2 : E³)

theorem unscaledTetBallSample_def (p : ℝ × Metric.sphere (0 : E³) 1) :
    unscaledTetBallSample p = (p.1 ^ (1 / 5 : ℝ)) • (p.2 : E³) := by rfl

@[fun_prop] theorem measurable_unscaledTetBallSample : Measurable unscaledTetBallSample := by
  unfold unscaledTetBallSample
  exact ((continuous_fst.rpow_const fun _ ↦ Or.inr (by norm_num)).smul
    (continuous_subtype_val.comp continuous_snd)).measurable

/-- **Compiled-source discrepancy witness (`UnbiasedLossV9.tex:722`)**: the unscaled radius
$r = \sqrt[5]{u}$ ($u \in (0, 1)$) maps every sample into the closed unit ball
$\overline{B_1(0)}$, assigning measure $0$ to the nonempty open-in-$T$ vertex neighborhood
`Metric.ball tetVertex0 (1 / 4) ∩ refTetrahedron` where `p2TetSampleMeasure` has strictly positive
mass. -/
theorem unscaledTetBallSample_misses_vertex_ball :
    (∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : Metric.sphere (0 : E³) 1,
      unscaledTetBallSample (u, θ) ∈ Metric.closedBall (0 : E³) 1) ∧
    (Metric.ball tetVertex0 (1 / 4) ∩ refTetrahedron).Nonempty ∧
    (((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
      (((volume : Measure E³).toSphere Set.univ)⁻¹ • (volume : Measure E³).toSphere)).map
        unscaledTetBallSample) (Metric.ball tetVertex0 (1 / 4) ∩ refTetrahedron) = 0 ∧
    0 < p2TetSampleMeasure (Metric.ball tetVertex0 (1 / 4) ∩ refTetrahedron) := by
  let U : Set E³ := Metric.ball tetVertex0 (1 / 4) ∩ refTetrahedron
  have hunit : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : Metric.sphere (0 : E³) 1,
      unscaledTetBallSample (u, θ) ∈ Metric.closedBall (0 : E³) 1 := fun u hu θ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, unscaledTetBallSample_def, norm_smul,
      norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg (Real.rpow_nonneg hu.1.le _)]
    exact Real.rpow_le_one hu.1.le hu.2.le (by norm_num)
  have htv_sq : ‖tetVertex0‖ ^ 2 = 3 := by
    rw [norm_sq_eq_coords]; simp; norm_num
  let p₀ : E³ := (7 / 8 : ℝ) • tetVertex0
  have hp₀_ball : p₀ ∈ Metric.ball tetVertex0 (1 / 4) := by
    rw [Metric.mem_ball, dist_eq_norm, show p₀ - tetVertex0 = (-1 / 8 : ℝ) • tetVertex0 from by
      dsimp [p₀]; module, norm_smul, Real.norm_of_nonpos (by norm_num)]
    nlinarith [norm_nonneg tetVertex0]
  have hp₀_tet : p₀ ∈ refTetrahedron := by
    rw [mem_refTetrahedron_iff]; simp [p₀]; norm_num
  have hU_meas : MeasurableSet U := measurableSet_ball.inter measurableSet_refTetrahedron
  have hnorm_gt_one : ∀ y ∈ U, 1 < ‖y‖ := fun y hy ↦ by
    have hdist : ‖tetVertex0 - y‖ < 1 / 4 := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hy.1
    have htv_gt : 5 / 4 < ‖tetVertex0‖ := by nlinarith [norm_nonneg tetVertex0]
    linarith [norm_le_norm_add_norm_sub' tetVertex0 y]
  have hmap_zero : (((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
      (((volume : Measure E³).toSphere Set.univ)⁻¹ • (volume : Measure E³).toSphere)).map
        unscaledTetBallSample) U = 0 := by
    let μS : Measure (Metric.sphere (0 : E³) 1) :=
      ((volume : Measure E³).toSphere Set.univ)⁻¹ • (volume : Measure E³).toSphere
    rw [Measure.map_apply measurable_unscaledTetBallSample hU_meas,
      show (volume.restrict (Set.Ioo (0 : ℝ) 1)).prod μS =
        ((volume.prod μS).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ)) from by
        rw [Measure.restrict_prod_eq_prod_univ],
      Measure.restrict_apply (measurable_unscaledTetBallSample hU_meas)]
    have hemp : unscaledTetBallSample ⁻¹' U ∩ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ) = ∅ := by
      ext ⟨u, θ⟩
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hy hu
      have h1 := hnorm_gt_one _ hy
      have h2 := hunit u hu θ
      rw [Metric.mem_closedBall, dist_zero_right] at h2; linarith
    rw [hemp, measure_empty]
  have hpos_p2 : 0 < p2TetSampleMeasure U := by
    let Uopen : Set E³ := Metric.ball p₀ (1 / 32)
    have hUopen_sub : Uopen ⊆ U := fun x hx ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hcoord : ∀ i : Fin 3, |x i - p₀ i| < 1 / 32 := fun i ↦ by
        have hle : |x i - p₀ i| ≤ ‖x - p₀‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - p₀) i
        exact hle.trans_lt hx
      have h0 := abs_lt.mp (hcoord 0)
      have h1 := abs_lt.mp (hcoord 1)
      have h2 := abs_lt.mp (hcoord 2)
      have hp_eq : ∀ i : Fin 3, p₀ i = 7 / 8 := fun i ↦ by
        fin_cases i <;> simp [p₀]
      rw [hp_eq 0] at h0; rw [hp_eq 1] at h1; rw [hp_eq 2] at h2
      have hball : x ∈ Metric.ball tetVertex0 (1 / 4) := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : x - tetVertex0 = (x - p₀) + (-1 / 8 : ℝ) • tetVertex0 := by
          dsimp [p₀]; module
        have hp_dist : ‖(-1 / 8 : ℝ) • tetVertex0‖ = (1 / 8) * ‖tetVertex0‖ := by
          rw [norm_smul, Real.norm_of_nonpos (by norm_num)]; ring
        have htv_lt : ‖tetVertex0‖ < 7 / 4 := by nlinarith [norm_nonneg tetVertex0]
        calc ‖x - tetVertex0‖ ≤ ‖x - p₀‖ + ‖(-1 / 8 : ℝ) • tetVertex0‖ :=
              hdiff ▸ norm_add_le _ _
          _ < 1 / 32 + (1 / 8) * (7 / 4) := by rw [hp_dist]; linarith
          _ = 1 / 4 := by norm_num
      have htet : x ∈ refTetrahedron := mem_refTetrahedron_iff.mpr
        ⟨by linarith, by linarith, by linarith, by linarith⟩
      exact ⟨hball, htet⟩
    have hvol_pos : 0 < volume Uopen :=
      Metric.isOpen_ball.measure_pos volume ⟨p₀, Metric.mem_ball_self (by norm_num)⟩
    have hlow : ENNReal.ofReal (5 / 8) * volume Uopen ≤ p2TetSampleMeasure U := by
      calc ENNReal.ofReal (5 / 8) * volume Uopen
          = ∫⁻ _x in Uopen, ENNReal.ofReal (5 / 8) ∂volume := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ x in Uopen, ENNReal.ofReal (p2TetDensity x) ∂volume :=
              setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet
                (Eventually.of_forall fun x hx ↦ ENNReal.ofReal_le_ofReal (by
                  have h1 := hnorm_gt_one x (hUopen_sub hx)
                  have hsq : 1 ≤ ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
                  rw [p2TetDensity_def]; linarith))
        _ = p2TetSampleMeasure Uopen := by
              rw [p2TetSampleMeasure_def, withDensity_apply _ Metric.isOpen_ball.measurableSet,
                Measure.restrict_restrict Metric.isOpen_ball.measurableSet,
                Set.inter_eq_left.mpr (hUopen_sub.trans Set.inter_subset_right)]
        _ ≤ p2TetSampleMeasure U := measure_mono hUopen_sub
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      hvol_pos.ne') hlow
  exact ⟨hunit, ⟨p₀, hp₀_ball, hp₀_tet⟩, hmap_zero, hpos_p2⟩

end

end Papers.arxiv_2504_11976
