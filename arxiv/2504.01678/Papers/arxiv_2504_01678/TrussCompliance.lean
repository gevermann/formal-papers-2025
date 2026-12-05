module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takumi Fujiyama, Yoshihiro Kanno,
   "Second-order cone programming for distributionally robust compliance optimization of trusses
   considering input distribution uncertainty", arXiv:2504.01678,
   https://arxiv.org/abs/2504.01678, DOI: https://doi.org/10.1007/s11081-025-10049-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Truss Compliance, Convexity, and Second-Order Cone Reformulation

This module formalizes the static truss compliance optimization setup, convexity of compliance,
and second-order cone programming (SOCP) equivalence from Fujiyama and Kanno (arXiv:2504.01678).
All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_01678.StructuralTruss`: truss geometry, Young modulus, and volume bound.
- `Papers.arxiv_2504_01678.StructuralTruss.IsWellPosed`: strict positivity of bar lengths,
  Young modulus, and volume bound.
- `Papers.arxiv_2504_01678.StructuralTruss.admissibleSet`,
  `Papers.arxiv_2504_01678.convex_admissibleSet`,
  `Papers.arxiv_2504_01678.zero_mem_admissibleSet`,
  `Papers.arxiv_2504_01678.isCompact_admissibleSet`: admissible cross-sectional areas.
- `Papers.arxiv_2504_01678.StructuralTruss.stiffnessQuadForm`,
  `Papers.arxiv_2504_01678.StructuralTruss.stiffnessMatrix`,
  `Papers.arxiv_2504_01678.stiffnessMatrix_isSymm`,
  `Papers.arxiv_2504_01678.dotProduct_stiffnessMatrix_mulVec`,
  `Papers.arxiv_2504_01678.stiffnessQuadForm_nonneg`,
  `Papers.arxiv_2504_01678.stiffnessMatrix_posSemidef`: stiffness matrix, positive
  semidefiniteness, and quadratic form.
- `Papers.arxiv_2504_01678.StructuralTruss.compliance`,
  `Papers.arxiv_2504_01678.compliance_nonneg`,
  `Papers.arxiv_2504_01678.convex_epigraph_compliance`,
  `Papers.arxiv_2504_01678.convexOn_compliance_toReal`: compliance definition and convexity.
- `Papers.arxiv_2504_01678.StructuralTruss.ComplianceSOCPConstraints`,
  `Papers.arxiv_2504_01678.complianceSOCP_mem_secondOrderCone_iff`,
  `Papers.arxiv_2504_01678.compliance_le_socp_sum`,
  `Papers.arxiv_2504_01678.exists_socp_eq_compliance`,
  `Papers.arxiv_2504_01678.compliance_finite_iff_mem_span`,
  `Papers.arxiv_2504_01678.compliance_eq_sInf_socp`,
  `Papers.arxiv_2504_01678.compliance_finite_min_iff_socp_min`,
  `Papers.arxiv_2504_01678.compliance_min_iff_socp_min`,
  `Papers.arxiv_2504_01678.sInf_compliance_eq_sInf_socp`: SOCP reformulation of truss compliance
  minimization.
-/

public section

namespace Papers.arxiv_2504_01678

open scoped Matrix

/-! ### Truss model and admissible design set -/

/-- A static truss structure with `m` bars in `d` displacement degrees of freedom, specified by
bar lengths, bar direction vectors, Young modulus, and total structural volume bound. -/
@[ext]
structure StructuralTruss (m d : ℕ) where
  /-- Positive lengths of the `m` truss bars. -/
  lengths : Fin m → ℝ
  /-- Bar stiffness direction vectors in `ℝ^d`. -/
  barVectors : Fin m → EuclideanSpace ℝ (Fin d)
  /-- Young modulus `E > 0`. -/
  youngModulus : ℝ
  /-- Upper bound on total structural volume. -/
  volumeBound : ℝ

namespace StructuralTruss

/-- Well-posedness predicate for a `StructuralTruss`: all bar lengths, Young modulus, and volume
bound are strictly positive. -/
def IsWellPosed {m d : ℕ} (T : StructuralTruss m d) : Prop :=
  (∀ j, 0 < T.lengths j) ∧ 0 < T.youngModulus ∧ 0 < T.volumeBound

/-- Definitional equality for `StructuralTruss.IsWellPosed`. -/
theorem isWellPosed_def {m d : ℕ} :
    (IsWellPosed : StructuralTruss m d → Prop) =
      fun T ↦ (∀ j, 0 < T.lengths j) ∧ 0 < T.youngModulus ∧ 0 < T.volumeBound := by rfl

/-- Characterization of `StructuralTruss.IsWellPosed`. -/
@[simp, grind =] theorem isWellPosed_iff {m d : ℕ} (T : StructuralTruss m d) :
    T.IsWellPosed ↔ (∀ j, 0 < T.lengths j) ∧ 0 < T.youngModulus ∧ 0 < T.volumeBound := by
  exact Iff.rfl

/-- Admissible set of member cross-sectional areas with non-negative components and total volume
at most `T.volumeBound`. -/
def admissibleSet {m d : ℕ} (T : StructuralTruss m d) : Set (Fin m → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ (∑ j, T.lengths j * x j) ≤ T.volumeBound}

/-- Definitional equality for `StructuralTruss.admissibleSet`. -/
theorem admissibleSet_def {m d : ℕ} :
    (admissibleSet : StructuralTruss m d → Set (Fin m → ℝ)) =
      fun T ↦ {x | (∀ j, 0 ≤ x j) ∧ (∑ j, T.lengths j * x j) ≤ T.volumeBound} := by rfl

/-- Membership characterization for `StructuralTruss.admissibleSet`. -/
@[simp, grind =] theorem mem_admissibleSet_iff {m d : ℕ} (T : StructuralTruss m d)
    (x : Fin m → ℝ) :
    x ∈ T.admissibleSet ↔ (∀ j, 0 ≤ x j) ∧ (∑ j, T.lengths j * x j) ≤ T.volumeBound := by
  exact Iff.rfl

/-- Stiffness quadratic form `u ↦ uᵀ K(x) u` of a truss at design `x`. -/
noncomputable def stiffnessQuadForm {m d : ℕ} (T : StructuralTruss m d) (x : Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j, (T.youngModulus * x j / T.lengths j) * (inner ℝ (T.barVectors j) u) ^ 2

/-- Definitional equality for `StructuralTruss.stiffnessQuadForm`. -/
theorem stiffnessQuadForm_def {m d : ℕ} (T : StructuralTruss m d) :
    T.stiffnessQuadForm =
      fun x u ↦ ∑ j, (T.youngModulus * x j / T.lengths j) *
        (inner ℝ (T.barVectors j) u) ^ 2 := by rfl

/-- Evaluation formula for `StructuralTruss.stiffnessQuadForm`. -/
@[simp, grind =] theorem stiffnessQuadForm_apply {m d : ℕ} (T : StructuralTruss m d)
    (x : Fin m → ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    T.stiffnessQuadForm x u =
      ∑ j, (T.youngModulus * x j / T.lengths j) * (inner ℝ (T.barVectors j) u) ^ 2 := by rfl

/-- Stiffness matrix `K(x) = ∑ j, (E * x_j / l_j) β_j β_jᵀ` of a truss at design `x`. -/
noncomputable def stiffnessMatrix {m d : ℕ} (T : StructuralTruss m d) (x : Fin m → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ∑ j, (T.youngModulus * x j / T.lengths j) •
    Matrix.vecMulVec (T.barVectors j).ofLp (T.barVectors j).ofLp

/-- Definitional equality for `StructuralTruss.stiffnessMatrix`. -/
theorem stiffnessMatrix_def {m d : ℕ} (T : StructuralTruss m d) :
    T.stiffnessMatrix =
      fun x ↦ ∑ j, (T.youngModulus * x j / T.lengths j) •
        Matrix.vecMulVec (T.barVectors j).ofLp (T.barVectors j).ofLp := by rfl

/-- Evaluation formula for `StructuralTruss.stiffnessMatrix`. -/
@[simp, grind =] theorem stiffnessMatrix_apply {m d : ℕ} (T : StructuralTruss m d)
    (x : Fin m → ℝ) :
    T.stiffnessMatrix x =
      ∑ j, (T.youngModulus * x j / T.lengths j) •
        Matrix.vecMulVec (T.barVectors j).ofLp (T.barVectors j).ofLp := by rfl

/-- Static compliance `π^c(x; ξ) = sup_u (2 ⟨ξ, u⟩ - uᵀ K(x) u)` in `EReal`. -/
noncomputable def compliance {m d : ℕ} (T : StructuralTruss m d) (x : Fin m → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : EReal :=
  ⨆ u : EuclideanSpace ℝ (Fin d), ((2 * inner ℝ ξ u - T.stiffnessQuadForm x u : ℝ) : EReal)

/-- Definitional equality for `StructuralTruss.compliance`. -/
theorem compliance_def {m d : ℕ} (T : StructuralTruss m d) :
    T.compliance =
      fun x ξ ↦ ⨆ u : EuclideanSpace ℝ (Fin d),
        ((2 * inner ℝ ξ u - T.stiffnessQuadForm x u : ℝ) : EReal) := by rfl

/-- Evaluation formula for `StructuralTruss.compliance`. -/
theorem compliance_apply {m d : ℕ} (T : StructuralTruss m d) (x : Fin m → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    T.compliance x ξ =
      ⨆ u : EuclideanSpace ℝ (Fin d),
        ((2 * inner ℝ ξ u - T.stiffnessQuadForm x u : ℝ) : EReal) := by rfl

/-- Second-order cone programming constraints for truss compliance minimization at design `x`,
auxiliary vectors `b`, `q`, and external load `ξ`. -/
def ComplianceSOCPConstraints {m d : ℕ} (T : StructuralTruss m d)
    (x b q : Fin m → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ j, WithLp.toLp 2 (b j + x j,
      (!₂[b j - x j, Real.sqrt (2 * T.lengths j / T.youngModulus) * q j] :
        EuclideanSpace ℝ (Fin 2))) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
    (∑ j, q j • T.barVectors j = ξ)

/-- Definitional equality for `StructuralTruss.ComplianceSOCPConstraints`. -/
theorem complianceSOCPConstraints_def {m d : ℕ} (T : StructuralTruss m d) :
    T.ComplianceSOCPConstraints =
      fun x b q ξ ↦
        (∀ j, WithLp.toLp 2 (b j + x j,
            (!₂[b j - x j, Real.sqrt (2 * T.lengths j / T.youngModulus) * q j] :
              EuclideanSpace ℝ (Fin 2))) ∈
            ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
          (∑ j, q j • T.barVectors j = ξ) := by rfl

/-- Characterization of `StructuralTruss.ComplianceSOCPConstraints`. -/
theorem complianceSOCPConstraints_iff {m d : ℕ} (T : StructuralTruss m d)
    (x b q : Fin m → ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    T.ComplianceSOCPConstraints x b q ξ ↔
      (∀ j, WithLp.toLp 2 (b j + x j,
          (!₂[b j - x j, Real.sqrt (2 * T.lengths j / T.youngModulus) * q j] :
            EuclideanSpace ℝ (Fin 2))) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) ∧
        (∑ j, q j • T.barVectors j = ξ) := by exact Iff.rfl

end StructuralTruss

section AdmissibleSet
variable {m d : ℕ}

/-- The admissible design set `T.admissibleSet` is convex. -/
theorem convex_admissibleSet (T : StructuralTruss m d) : Convex ℝ T.admissibleSet := by
  intro x hx y hy a b ha hb hab
  rw [StructuralTruss.mem_admissibleSet_iff] at hx hy ⊢
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  calc
    ∑ j, T.lengths j * (a • x + b • y) j
      = a * (∑ j, T.lengths j * x j) + b * (∑ j, T.lengths j * y j) := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ a * T.volumeBound + b * T.volumeBound :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = T.volumeBound := by rw [← add_mul, hab, one_mul]

/-- The zero vector belongs to `T.admissibleSet` when `T` is well-posed. -/
theorem zero_mem_admissibleSet {T : StructuralTruss m d} (hT : T.IsWellPosed) :
    0 ∈ T.admissibleSet := by
  rw [StructuralTruss.mem_admissibleSet_iff]
  exact ⟨fun _ ↦ le_rfl, by simp [hT.2.2.le]⟩

/-- The admissible design set `T.admissibleSet` is compact when `T` is well-posed. -/
theorem isCompact_admissibleSet {T : StructuralTruss m d} (hT : T.IsWellPosed) :
    IsCompact T.admissibleSet := by
  have hclosed : IsClosed T.admissibleSet := by
    have hset : T.admissibleSet =
        (⋂ j : Fin m, {x : Fin m → ℝ | 0 ≤ x j}) ∩
          {x : Fin m → ℝ | ∑ j, T.lengths j * x j ≤ T.volumeBound} := by
      ext x
      simp [StructuralTruss.mem_admissibleSet_iff]
    rw [hset]
    refine IsClosed.inter
      (isClosed_iInter fun j ↦ isClosed_le continuous_const (continuous_apply j))
      (isClosed_le ?_ continuous_const)
    fun_prop
  have hbound : Bornology.IsBounded T.admissibleSet := by
    let R : ℝ := ∑ j : Fin m, T.volumeBound / T.lengths j
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨R, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Finset.sum_nonneg
      fun j _ ↦ div_nonneg hT.2.2.le (hT.1 j).le)]
    intro j
    rw [StructuralTruss.mem_admissibleSet_iff] at hx
    have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ T.lengths k * x k :=
      fun k _ ↦ mul_nonneg (hT.1 k).le (hx.1 k)
    have hsingle : T.lengths j * x j ≤ T.volumeBound :=
      (Finset.single_le_sum hnonneg (Finset.mem_univ j)).trans hx.2
    have hxj_le : x j ≤ T.volumeBound / T.lengths j :=
      (le_div_iff₀' (hT.1 j)).mpr hsingle
    have hxj_abs : ‖x j‖ ≤ T.volumeBound / T.lengths j := by
      rw [Real.norm_of_nonneg (hx.1 j)]
      exact hxj_le
    exact hxj_abs.trans (Finset.single_le_sum (fun k _ ↦ div_nonneg hT.2.2.le (hT.1 k).le)
      (Finset.mem_univ j))
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbound

end AdmissibleSet

/-! ### Stiffness matrix, quadratic form, and compliance convexity -/

section StiffnessAndCompliance
variable {m d : ℕ}

/-- The stiffness matrix `T.stiffnessMatrix x` is symmetric. -/
theorem stiffnessMatrix_isSymm (T : StructuralTruss m d) (x : Fin m → ℝ) :
    (T.stiffnessMatrix x).IsSymm := by
  ext i k
  simp [StructuralTruss.stiffnessMatrix_apply, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, mul_comm]

/-- Quadratic-form identity `uᵀ K(x) u = T.stiffnessQuadForm x u`. -/
theorem dotProduct_stiffnessMatrix_mulVec (T : StructuralTruss m d) (x : Fin m → ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    u.ofLp ⬝ᵥ (T.stiffnessMatrix x *ᵥ u.ofLp) = T.stiffnessQuadForm x u := by
  rw [StructuralTruss.stiffnessMatrix_apply, StructuralTruss.stiffnessQuadForm_apply]
  simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, PiLp.inner_apply,
    RCLike.inner_apply, RCLike.conj_to_real]
  calc
    ∑ i, u.ofLp i * ∑ k, (T.barVectors j).ofLp i * (T.barVectors j).ofLp k * u.ofLp k
      = ∑ i, (u.ofLp i * (T.barVectors j).ofLp i) *
          ∑ k, (T.barVectors j).ofLp k * u.ofLp k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Finset.mul_sum, mul_assoc]
    _ = (∑ i, u.ofLp i * (T.barVectors j).ofLp i) *
          ∑ k, (T.barVectors j).ofLp k * u.ofLp k := (Finset.sum_mul _ _ _).symm
    _ = (∑ i, u.ofLp i * (T.barVectors j).ofLp i) ^ 2 := by
          rw [sq]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- The stiffness quadratic form is non-negative when `T` is well-posed and `x ≥ 0`. -/
theorem stiffnessQuadForm_nonneg {T : StructuralTruss m d} (hT : T.IsWellPosed)
    {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j) (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ T.stiffnessQuadForm x u := by
  rw [StructuralTruss.stiffnessQuadForm_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  exact mul_nonneg (div_nonneg (mul_nonneg hT.2.1.le (hx j)) (hT.1 j).le) (sq_nonneg _)

/-- The stiffness matrix `T.stiffnessMatrix x` is positive semidefinite when `T` is well-posed
and `x ≥ 0`. -/
theorem stiffnessMatrix_posSemidef {T : StructuralTruss m d} (hT : T.IsWellPosed)
    {x : Fin m → ℝ} (hx : ∀ j, 0 ≤ x j) :
    (T.stiffnessMatrix x).PosSemidef := by
  have hherm : (T.stiffnessMatrix x).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact stiffnessMatrix_isSymm T x
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, fun v ↦ ?_⟩
  rw [star_trivial]
  have hv : (WithLp.toLp 2 v).ofLp = v := rfl
  rw [← hv, dotProduct_stiffnessMatrix_mulVec]
  exact stiffnessQuadForm_nonneg hT hx (WithLp.toLp 2 v)

/-- Static compliance is always non-negative (testing at displacement `u = 0`). -/
theorem compliance_nonneg (T : StructuralTruss m d) (x : Fin m → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ T.compliance x ξ := by
  rw [StructuralTruss.compliance_apply]
  have h0 : ((2 * inner ℝ ξ 0 - T.stiffnessQuadForm x 0 : ℝ) : EReal) = 0 := by
    simp
  rw [← h0]
  exact le_iSup (fun u ↦ ((2 * inner ℝ ξ u - T.stiffnessQuadForm x u : ℝ) : EReal)) 0

private lemma stiffnessQuadForm_add_smul (T : StructuralTruss m d) (x y : Fin m → ℝ)
    (a b : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    T.stiffnessQuadForm (a • x + b • y) u =
      a * T.stiffnessQuadForm x u + b * T.stiffnessQuadForm y u := by
  simp only [StructuralTruss.stiffnessQuadForm_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Convexity of the unconstrained epigraph of static compliance `x ↦ T.compliance x ξ`. -/
theorem convex_epigraph_compliance_all (T : StructuralTruss m d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ {p : (Fin m → ℝ) × ℝ | T.compliance p.1 ξ ≤ (p.2 : EReal)} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  rw [StructuralTruss.compliance_apply]
  refine iSup_le fun u ↦ ?_
  rw [EReal.coe_le_coe_iff, stiffnessQuadForm_add_smul]
  have hpu : 2 * inner ℝ ξ u - T.stiffnessQuadForm p.1 u ≤ p.2 := by
    rw [← EReal.coe_le_coe_iff]
    exact (le_iSup (fun v ↦ ((2 * inner ℝ ξ v - T.stiffnessQuadForm p.1 v : ℝ) : EReal)) u).trans
      (by simpa [StructuralTruss.compliance_apply] using hp)
  have hqu : 2 * inner ℝ ξ u - T.stiffnessQuadForm q.1 u ≤ q.2 := by
    rw [← EReal.coe_le_coe_iff]
    exact (le_iSup (fun v ↦ ((2 * inner ℝ ξ v - T.stiffnessQuadForm q.1 v : ℝ) : EReal)) u).trans
      (by simpa [StructuralTruss.compliance_apply] using hq)
  have h1 := mul_le_mul_of_nonneg_left hpu ha
  have h2 := mul_le_mul_of_nonneg_left hqu hb
  calc
    2 * inner ℝ ξ u - (a * T.stiffnessQuadForm p.1 u + b * T.stiffnessQuadForm q.1 u)
      = (a + b) * (2 * inner ℝ ξ u) -
          (a * T.stiffnessQuadForm p.1 u + b * T.stiffnessQuadForm q.1 u) := by
          rw [hab, one_mul]
    _ = a * (2 * inner ℝ ξ u - T.stiffnessQuadForm p.1 u) +
          b * (2 * inner ℝ ξ u - T.stiffnessQuadForm q.1 u) := by ring
    _ ≤ a * p.2 + b * q.2 := add_le_add h1 h2

/-- Convexity of the epigraph of static compliance restricted to `T.admissibleSet`. -/
theorem convex_epigraph_compliance (T : StructuralTruss m d) (ξ : EuclideanSpace ℝ (Fin d)) :
    Convex ℝ {p : (Fin m → ℝ) × ℝ |
      p.1 ∈ T.admissibleSet ∧ T.compliance p.1 ξ ≤ (p.2 : EReal)} := by
  have hset :
      {p : (Fin m → ℝ) × ℝ | p.1 ∈ T.admissibleSet ∧ T.compliance p.1 ξ ≤ (p.2 : EReal)} =
        (T.admissibleSet ×ˢ Set.univ) ∩
          {p : (Fin m → ℝ) × ℝ | T.compliance p.1 ξ ≤ (p.2 : EReal)} := by
    ext p
    simp
  rw [hset]
  exact ((convex_admissibleSet T).prod convex_univ).inter (convex_epigraph_compliance_all T ξ)

/-- Real-valued compliance `x ↦ (T.compliance x ξ).toReal` is convex on its finite locus inside
`T.admissibleSet`. -/
theorem convexOn_compliance_toReal (T : StructuralTruss m d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ {x ∈ T.admissibleSet | T.compliance x ξ ≠ ⊤}
      (fun x ↦ (T.compliance x ξ).toReal) := by
  have hfin : ∀ ⦃x⦄, T.compliance x ξ ≠ ⊤ →
      ((T.compliance x ξ).toReal : EReal) = T.compliance x ξ := fun {x} hx ↦
    EReal.coe_toReal hx (ne_of_gt (lt_of_lt_of_le (by simp) (compliance_nonneg T x ξ)))
  refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, fun x hx y hy a b ha hb hab ↦ ?_⟩
  · have hmemx : (x, (T.compliance x ξ).toReal) ∈
        {p : (Fin m → ℝ) × ℝ | p.1 ∈ T.admissibleSet ∧ T.compliance p.1 ξ ≤ (p.2 : EReal)} :=
      ⟨hx.1, (hfin hx.2).ge⟩
    have hmemy : (y, (T.compliance y ξ).toReal) ∈
        {p : (Fin m → ℝ) × ℝ | p.1 ∈ T.admissibleSet ∧ T.compliance p.1 ξ ≤ (p.2 : EReal)} :=
      ⟨hy.1, (hfin hy.2).ge⟩
    have hep := (convex_epigraph_compliance T ξ) hmemx hmemy ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hep
    exact ⟨hep.1, ne_of_lt (lt_of_le_of_lt hep.2 (EReal.coe_lt_top _))⟩
  · have hmemx : (x, (T.compliance x ξ).toReal) ∈
        {p : (Fin m → ℝ) × ℝ | p.1 ∈ T.admissibleSet ∧ T.compliance p.1 ξ ≤ (p.2 : EReal)} :=
      ⟨hx.1, (hfin hx.2).ge⟩
    have hmemy : (y, (T.compliance y ξ).toReal) ∈
        {p : (Fin m → ℝ) × ℝ | p.1 ∈ T.admissibleSet ∧ T.compliance p.1 ξ ≤ (p.2 : EReal)} :=
      ⟨hy.1, (hfin hy.2).ge⟩
    have hep := (convex_epigraph_compliance T ξ) hmemx hmemy ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hep
    rw [← EReal.coe_le_coe_iff, hfin (ne_of_lt (lt_of_le_of_lt hep.2 (EReal.coe_lt_top _)))]
    exact hep.2

end StiffnessAndCompliance

/-! ### Second-order cone programming reformulation of compliance minimization -/

section SOCP
variable {m d : ℕ}

/-- Scalar-quadratic equivalence for each bar's Lorentz second-order cone constraint when `x_j ≥ 0`
and `T` is well-posed. -/
theorem complianceSOCP_mem_secondOrderCone_iff {T : StructuralTruss m d} (hT : T.IsWellPosed)
    {x b q : Fin m → ℝ} {j : Fin m} (hx : 0 ≤ x j) :
    WithLp.toLp 2 (b j + x j,
        (!₂[b j - x j, Real.sqrt (2 * T.lengths j / T.youngModulus) * q j] :
          EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      0 ≤ b j ∧ (x j = 0 → q j = 0) ∧
        (0 < x j → (T.lengths j / (2 * T.youngModulus * x j)) * q j ^ 2 ≤ b j) := by
  rw [ProperCone.mem_secondOrderCone_iff]
  simp only [WithLp.toLp_snd, WithLp.toLp_fst]
  have hlj : 0 < T.lengths j := hT.1 j
  have hE : 0 < T.youngModulus := hT.2.1
  have h2lE : 0 ≤ 2 * T.lengths j / T.youngModulus := by positivity
  have hnorm_sq :
      ‖(!₂[b j - x j, Real.sqrt (2 * T.lengths j / T.youngModulus) * q j] :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      (b j - x j) ^ 2 + (2 * T.lengths j / T.youngModulus) * q j ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt h2lE]
  have hdiff : (b j + x j) ^ 2 - (b j - x j) ^ 2 = 4 * b j * x j := by ring
  constructor
  · intro hle
    have hsum_nonneg : 0 ≤ b j + x j := (norm_nonneg _).trans hle
    have hsq :
        (b j - x j) ^ 2 + (2 * T.lengths j / T.youngModulus) * q j ^ 2 ≤ (b j + x j) ^ 2 := by
      rw [← hnorm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hquad : (2 * T.lengths j / T.youngModulus) * q j ^ 2 ≤ 4 * b j * x j := by linarith
    rcases eq_or_lt_of_le hx with hx0 | hxpos
    · rw [← hx0, add_zero] at hsum_nonneg
      rw [← hx0, mul_zero] at hquad
      have hq0 : q j = 0 := by
        have hle0 : (2 * T.lengths j / T.youngModulus) * q j ^ 2 ≤ 0 := hquad
        have hpos : 0 < 2 * T.lengths j / T.youngModulus := by positivity
        have hqsq0 : q j ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right hle0 hpos) (sq_nonneg _)
        exact sq_eq_zero_iff.mp hqsq0
      exact ⟨hsum_nonneg, fun _ ↦ hq0, fun hlt ↦ absurd hx0.symm hlt.ne'⟩
    · have hb_nonneg : 0 ≤ b j := by
        have h4x : 0 < 4 * x j := by positivity
        have h0 : 0 ≤ 4 * x j * b j := by
          calc
            0 ≤ (2 * T.lengths j / T.youngModulus) * q j ^ 2 := by positivity
            _ ≤ 4 * b j * x j := hquad
            _ = 4 * x j * b j := by ring
        exact nonneg_of_mul_nonneg_right h0 h4x
      refine ⟨hb_nonneg, fun h0 ↦ absurd h0 hxpos.ne', fun _ ↦ ?_⟩
      rw [show (T.lengths j / (2 * T.youngModulus * x j)) * q j ^ 2 =
          ((2 * T.lengths j / T.youngModulus) * q j ^ 2) / (4 * x j) by field_simp; ring]
      rw [div_le_iff₀ (by positivity)]
      linarith
  · rintro ⟨hb, h0, hpos⟩
    have hsum_nonneg : 0 ≤ b j + x j := add_nonneg hb hx
    have hquad : (2 * T.lengths j / T.youngModulus) * q j ^ 2 ≤ 4 * b j * x j := by
      rcases eq_or_lt_of_le hx with hx0 | hxpos
      · rw [h0 hx0.symm, ← hx0]
        simp
      · have h4x : 0 < 4 * x j := by positivity
        calc
          (2 * T.lengths j / T.youngModulus) * q j ^ 2
            = 4 * x j * ((T.lengths j / (2 * T.youngModulus * x j)) * q j ^ 2) := by
                field_simp; ring
          _ ≤ 4 * x j * b j := mul_le_mul_of_nonneg_left (hpos hxpos) h4x.le
          _ = 4 * b j * x j := by ring
    have hsq :
        ‖(!₂[b j - x j, Real.sqrt (2 * T.lengths j / T.youngModulus) * q j] :
          EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ (b j + x j) ^ 2 := by
      rw [hnorm_sq]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) hsum_nonneg).mp hsq

/-- Weak duality: every feasible SOCP tuple `(b, q)` upper-bounds static compliance
`T.compliance x ξ` by `∑ j, 2 * b j`. -/
theorem compliance_le_socp_sum {T : StructuralTruss m d} (hT : T.IsWellPosed)
    {x b q : Fin m → ℝ} {ξ : EuclideanSpace ℝ (Fin d)} (hx : ∀ j, 0 ≤ x j)
    (hsocp : T.ComplianceSOCPConstraints x b q ξ) :
    T.compliance x ξ ≤ ((∑ j, 2 * b j : ℝ) : EReal) := by
  rw [StructuralTruss.compliance_apply]
  refine iSup_le fun u ↦ ?_
  rw [EReal.coe_le_coe_iff]
  have hinner : inner ℝ ξ u = ∑ j, q j * inner ℝ (T.barVectors j) u := by
    rw [← hsocp.2, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left]
  rw [hinner, StructuralTruss.stiffnessQuadForm_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  obtain ⟨hb, hq0, hqpos⟩ :=
    (complianceSOCP_mem_secondOrderCone_iff hT (hx j)).mp (hsocp.1 j)
  rcases eq_or_lt_of_le (hx j) with hx0 | hxpos
  · rw [hq0 hx0.symm, ← hx0]
    simp only [zero_mul, mul_zero, zero_div, sub_self, mul_nonneg zero_le_two hb]
  · have hlj : 0 < T.lengths j := hT.1 j
    have hE : 0 < T.youngModulus := hT.2.1
    set c : ℝ := T.youngModulus * x j / T.lengths j
    have hc : 0 < c := by positivity
    set s : ℝ := inner ℝ (T.barVectors j) u
    have hq_bound : q j ^ 2 / c ≤ 2 * b j := by
      have h1 := hqpos hxpos
      have h2 : q j ^ 2 / c = 2 * ((T.lengths j / (2 * T.youngModulus * x j)) * q j ^ 2) := by
        dsimp [c]; field_simp
      linarith
    have hsq_term : 0 ≤ c * (s - q j / c) ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    have hid : 2 * (q j * s) - c * s ^ 2 = q j ^ 2 / c - c * (s - q j / c) ^ 2 := by
      field_simp; ring
    linarith

/-- Strong duality and attainment: whenever `T.compliance x ξ ≠ ⊤` at `x ≥ 0`, there exist `b, q`
satisfying `T.ComplianceSOCPConstraints x b q ξ` and attaining `∑ j, 2 * b j = T.compliance x ξ`. -/
theorem exists_socp_eq_compliance {T : StructuralTruss m d} (hT : T.IsWellPosed)
    {x : Fin m → ℝ} {ξ : EuclideanSpace ℝ (Fin d)} (hx : ∀ j, 0 ≤ x j)
    (htop : T.compliance x ξ ≠ ⊤) :
    ∃ b q, T.ComplianceSOCPConstraints x b q ξ ∧
      ((∑ j, 2 * b j : ℝ) : EReal) = T.compliance x ξ := by
  let coeff : Fin m → ℝ := fun j ↦
    if 0 < x j then Real.sqrt (T.youngModulus * x j / T.lengths j) else 0
  have hcoeff_sq : ∀ j, coeff j ^ 2 = T.youngModulus * x j / T.lengths j := fun j ↦ by
    rcases eq_or_lt_of_le (hx j) with hx0 | hxpos
    · simp [coeff, ← hx0]
    · simp only [coeff, ite_eq_left_iff.mpr fun h ↦ absurd hxpos h]
      exact Real.sq_sqrt (div_nonneg (mul_nonneg hT.2.1.le hxpos.le) (hT.1 j).le)
  let A : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ ∑ j, (coeff j * v j) • T.barVectors j
      map_add' := fun v w ↦ by
        simp only [PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]; ring_nf }
  have hadj_apply : ∀ u : EuclideanSpace ℝ (Fin d), ∀ j : Fin m,
      (A.adjoint u) j = coeff j * inner ℝ (T.barVectors j) u := fun u j ↦ by
    let ej : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
    have hinner_ej : ∀ w : EuclideanSpace ℝ (Fin m), inner ℝ ej w = w j := fun w ↦ by
      rw [PiLp.inner_apply]
      simp [ej, Pi.single_apply]
    have hAej : A ej = coeff j • T.barVectors j := by
      simp [A, ej]
    calc
      (A.adjoint u) j = inner ℝ ej (A.adjoint u) := (hinner_ej (A.adjoint u)).symm
      _ = inner ℝ (A ej) u := LinearMap.adjoint_inner_right A ej u
      _ = inner ℝ (coeff j • T.barVectors j) u := by rw [hAej]
      _ = coeff j * inner ℝ (T.barVectors j) u := real_inner_smul_left _ _ _
  have hquad_adj : ∀ u : EuclideanSpace ℝ (Fin d),
      T.stiffnessQuadForm x u = ‖A.adjoint u‖ ^ 2 := fun u ↦ by
    rw [StructuralTruss.stiffnessQuadForm_apply, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, hadj_apply u j, mul_pow, hcoeff_sq j]
  have hξ_mem : ξ ∈ LinearMap.range A := by
    by_contra hξ_not
    let R := LinearMap.range A
    let u₀ : EuclideanSpace ℝ (Fin d) := ξ - R.starProjection ξ
    have hu₀_orth : u₀ ∈ Rᗮ := Submodule.sub_starProjection_mem_orthogonal ξ
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦
      hξ_not (by rw [sub_eq_zero.mp h0]; exact R.starProjection_apply_mem ξ)
    have hadj_u₀ : A.adjoint u₀ = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [LinearMap.adjoint_inner_right]
      exact hu₀_orth (A (A.adjoint u₀)) ⟨A.adjoint u₀, rfl⟩
    have hinner_ξu₀ : inner ℝ ξ u₀ = ‖u₀‖ ^ 2 := by
      have hsplit : ξ = R.starProjection ξ + u₀ := by simp [u₀]
      conv_lhs => rw [hsplit]
      rw [inner_add_left, hu₀_orth _ (R.starProjection_apply_mem ξ), zero_add,
        real_inner_self_eq_norm_sq]
    have hu₀_norm_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)
    let r : ℝ := (T.compliance x ξ).toReal
    have hr_eq : (r : EReal) = T.compliance x ξ :=
      EReal.coe_toReal htop (ne_of_gt (lt_of_lt_of_le (by simp) (compliance_nonneg T x ξ)))
    let t : ℝ := (r + 1) / (2 * ‖u₀‖ ^ 2)
    have hquad_tu₀ : T.stiffnessQuadForm x (t • u₀) = 0 := by
      rw [hquad_adj, map_smul, hadj_u₀, smul_zero, norm_zero, sq, zero_mul]
    have hval : 2 * inner ℝ ξ (t • u₀) - T.stiffnessQuadForm x (t • u₀) = r + 1 := by
      rw [hquad_tu₀, sub_zero, real_inner_smul_right, hinner_ξu₀]
      dsimp [t]
      field_simp [hu₀_norm_pos.ne']
    have hle : ((r + 1 : ℝ) : EReal) ≤ (r : EReal) := by
      rw [← hval, hr_eq, StructuralTruss.compliance_apply]
      exact le_iSup (fun u ↦ ((2 * inner ℝ ξ u - T.stiffnessQuadForm x u : ℝ) : EReal)) (t • u₀)
    rw [EReal.coe_le_coe_iff] at hle
    linarith
  obtain ⟨v₀, hv₀⟩ := hξ_mem
  let K := LinearMap.ker A
  let vStar : EuclideanSpace ℝ (Fin m) := v₀ - K.starProjection v₀
  have hAvStar : A vStar = ξ := by
    have hK : A (K.starProjection v₀) = 0 :=
      LinearMap.mem_ker.mp (K.starProjection_apply_mem v₀)
    simp only [vStar, map_sub, hK, sub_zero, hv₀]
  have hvStar_orth : vStar ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal v₀
  have hvStar_range : vStar ∈ LinearMap.range A.adjoint := by
    rw [← LinearMap.orthogonal_ker]
    exact hvStar_orth
  obtain ⟨uStar, huStar⟩ := hvStar_range
  let b : Fin m → ℝ := fun j ↦ (vStar j) ^ 2 / 2
  let q : Fin m → ℝ := fun j ↦ coeff j * vStar j
  have hsocp : T.ComplianceSOCPConstraints x b q ξ := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [complianceSOCP_mem_secondOrderCone_iff hT (hx j)]
      refine ⟨by dsimp [b]; positivity, fun hx0 ↦ ?_, fun hxpos ↦ ?_⟩
      · simp [q, coeff, hx0]
      · simp only [b, q, mul_pow, hcoeff_sq j]
        have hlj : (T.lengths j) ≠ 0 := (hT.1 j).ne'
        have hE : T.youngModulus ≠ 0 := hT.2.1.ne'
        have hxne : x j ≠ 0 := hxpos.ne'
        field_simp
        ring_nf
        exact le_rfl
    · simpa [A, q] using hAvStar
  refine ⟨b, q, hsocp, le_antisymm ?_ (compliance_le_socp_sum hT hx hsocp)⟩
  have hsum_b : ∑ j, 2 * b j = ‖vStar‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [b, Real.norm_eq_abs, sq_abs]
    ring
  have hinner_uStar : inner ℝ ξ uStar = ‖vStar‖ ^ 2 := by
    rw [← hAvStar, ← LinearMap.adjoint_inner_right, huStar, real_inner_self_eq_norm_sq]
  have hquad_uStar : T.stiffnessQuadForm x uStar = ‖vStar‖ ^ 2 := by
    rw [hquad_adj, huStar]
  have hobj : 2 * inner ℝ ξ uStar - T.stiffnessQuadForm x uStar = ∑ j, 2 * b j := by
    rw [hinner_uStar, hquad_uStar, hsum_b]
    ring
  rw [← hobj, StructuralTruss.compliance_apply]
  exact le_iSup (fun u ↦ ((2 * inner ℝ ξ u - T.stiffnessQuadForm x u : ℝ) : EReal)) uStar

/-- Finite compliance feasibility over `T.admissibleSet` holds if and only if the load vector `ξ`
lies in the span of the bar direction vectors `T.barVectors`. -/
theorem compliance_finite_iff_mem_span {T : StructuralTruss m d} (hT : T.IsWellPosed)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    (∃ x ∈ T.admissibleSet, T.compliance x ξ ≠ ⊤) ↔
      ξ ∈ Submodule.span ℝ (Set.range T.barVectors) := by
  constructor
  · rintro ⟨x, hx, htop⟩
    have hx_nonneg : ∀ j, 0 ≤ x j := ((StructuralTruss.mem_admissibleSet_iff T x).mp hx).1
    obtain ⟨b, q, hsocp, _⟩ := exists_socp_eq_compliance hT hx_nonneg htop
    rw [Submodule.mem_span_range_iff_exists_fun]
    exact ⟨q, hsocp.2⟩
  · intro hξ
    rw [Submodule.mem_span_range_iff_exists_fun] at hξ
    obtain ⟨q, hq⟩ := hξ
    by_cases hm : m = 0
    · subst hm
      have hsocp : T.ComplianceSOCPConstraints 0 0 q ξ :=
        ⟨fun j ↦ Fin.elim0 j, hq⟩
      have hle : T.compliance 0 ξ ≤ ((∑ j : Fin 0, 2 * (0 : Fin 0 → ℝ) j : ℝ) : EReal) :=
        compliance_le_socp_sum hT (fun _ ↦ le_rfl) hsocp
      exact ⟨0, zero_mem_admissibleSet hT, ne_of_lt (lt_of_le_of_lt hle (EReal.coe_lt_top _))⟩
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have hm_cast_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      let x : Fin m → ℝ := fun j ↦ T.volumeBound / ((m : ℝ) * T.lengths j)
      let b : Fin m → ℝ := fun j ↦ (T.lengths j / (2 * T.youngModulus * x j)) * q j ^ 2
      have hx_pos : ∀ j, 0 < x j := fun j ↦ by
        have hlj : 0 < T.lengths j := hT.1 j
        have hV : 0 < T.volumeBound := hT.2.2
        dsimp [x]
        positivity
      have hx_nonneg : ∀ j, 0 ≤ x j := fun j ↦ (hx_pos j).le
      have hx_adm : x ∈ T.admissibleSet := by
        rw [StructuralTruss.mem_admissibleSet_iff]
        refine ⟨hx_nonneg, ?_⟩
        have hterm : ∀ j : Fin m, T.lengths j * x j = T.volumeBound / (m : ℝ) := fun j ↦ by
          have hlj : T.lengths j ≠ 0 := (hT.1 j).ne'
          dsimp [x]
          field_simp
        simp only [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ hm_ne, le_rfl]
      have hsocp : T.ComplianceSOCPConstraints x b q ξ := by
        refine ⟨fun j ↦ ?_, hq⟩
        rw [complianceSOCP_mem_secondOrderCone_iff hT (hx_nonneg j)]
        refine ⟨?_, fun hx0 ↦ absurd hx0 (hx_pos j).ne', fun _ ↦ le_rfl⟩
        have hlj : 0 < T.lengths j := hT.1 j
        have hE : 0 < T.youngModulus := hT.2.1
        have hxj : 0 < x j := hx_pos j
        dsimp [b]
        positivity
      have hle : T.compliance x ξ ≤ ((∑ j, 2 * b j : ℝ) : EReal) :=
        compliance_le_socp_sum hT hx_nonneg hsocp
      exact ⟨x, hx_adm, ne_of_lt (lt_of_le_of_lt hle (EReal.coe_lt_top _))⟩

/-- Infimal SOCP characterization of static compliance for every `x ≥ 0`. -/
theorem compliance_eq_sInf_socp {T : StructuralTruss m d} (hT : T.IsWellPosed)
    {x : Fin m → ℝ} (ξ : EuclideanSpace ℝ (Fin d)) (hx : ∀ j, 0 ≤ x j) :
    T.compliance x ξ =
      ⨅ (p : {p : (Fin m → ℝ) × (Fin m → ℝ) // T.ComplianceSOCPConstraints x p.1 p.2 ξ}),
        ((∑ j, 2 * p.1.1 j : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · exact le_iInf fun p ↦ compliance_le_socp_sum hT hx p.2
  · by_cases htop : T.compliance x ξ = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨b, q, hsocp, heq⟩ := exists_socp_eq_compliance hT hx htop
      rw [← heq]
      exact iInf_le
        (fun p : {p : (Fin m → ℝ) × (Fin m → ℝ) // T.ComplianceSOCPConstraints x p.1 p.2 ξ} ↦
          ((∑ j, 2 * p.1.1 j : ℝ) : EReal))
        ⟨(b, q), hsocp⟩

/-- Equivalence between finite-compliance minimization over `T.admissibleSet` and its
second-order cone programming reformulation (Proposition `Compliance_can_be_SOCP`). -/
theorem compliance_finite_min_iff_socp_min {T : StructuralTruss m d} (hT : T.IsWellPosed)
    (ξ : EuclideanSpace ℝ (Fin d)) (xStar : Fin m → ℝ) :
    (xStar ∈ T.admissibleSet ∧ T.compliance xStar ξ ≠ ⊤ ∧
        ∀ x ∈ T.admissibleSet, T.compliance xStar ξ ≤ T.compliance x ξ) ↔
      ∃ bStar qStar, xStar ∈ T.admissibleSet ∧ T.ComplianceSOCPConstraints xStar bStar qStar ξ ∧
        ∀ x b q, x ∈ T.admissibleSet → T.ComplianceSOCPConstraints x b q ξ →
          ∑ j, 2 * bStar j ≤ ∑ j, 2 * b j := by
  constructor
  · rintro ⟨hxStar, hxStar_top, hmin⟩
    have hxStar_nonneg : ∀ j, 0 ≤ xStar j :=
      ((StructuralTruss.mem_admissibleSet_iff T xStar).mp hxStar).1
    obtain ⟨bStar, qStar, hsocpStar, heqStar⟩ :=
      exists_socp_eq_compliance hT hxStar_nonneg hxStar_top
    refine ⟨bStar, qStar, hxStar, hsocpStar, fun x b q hx hsocp ↦ ?_⟩
    have hx_nonneg : ∀ j, 0 ≤ x j := ((StructuralTruss.mem_admissibleSet_iff T x).mp hx).1
    have hle_ereal : ((∑ j, 2 * bStar j : ℝ) : EReal) ≤ ((∑ j, 2 * b j : ℝ) : EReal) := by
      rw [heqStar]
      exact (hmin x hx).trans (compliance_le_socp_sum hT hx_nonneg hsocp)
    exact EReal.coe_le_coe_iff.mp hle_ereal
  · rintro ⟨bStar, qStar, hxStar, hsocpStar, hmin_socp⟩
    have hxStar_nonneg : ∀ j, 0 ≤ xStar j :=
      ((StructuralTruss.mem_admissibleSet_iff T xStar).mp hxStar).1
    have hupper : T.compliance xStar ξ ≤ ((∑ j, 2 * bStar j : ℝ) : EReal) :=
      compliance_le_socp_sum hT hxStar_nonneg hsocpStar
    have hxStar_top : T.compliance xStar ξ ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hupper (EReal.coe_lt_top _))
    refine ⟨hxStar, hxStar_top, fun x hx ↦ ?_⟩
    by_cases hx_top : T.compliance x ξ = ⊤
    · rw [hx_top]; exact le_top
    · have hx_nonneg : ∀ j, 0 ≤ x j := ((StructuralTruss.mem_admissibleSet_iff T x).mp hx).1
      obtain ⟨b, q, hsocp, heq⟩ := exists_socp_eq_compliance hT hx_nonneg hx_top
      rw [← heq]
      exact hupper.trans (EReal.coe_le_coe_iff.mpr (hmin_socp x b q hx hsocp))

/-- Equivalence between compliance minimization over `T.admissibleSet` and its second-order
cone programming reformulation (Proposition `Compliance_can_be_SOCP`). -/
theorem compliance_min_iff_socp_min {T : StructuralTruss m d} (hT : T.IsWellPosed)
    (ξ : EuclideanSpace ℝ (Fin d))
    (hfeas : ∃ x ∈ T.admissibleSet, T.compliance x ξ ≠ ⊤)
    (xStar : Fin m → ℝ) :
    (xStar ∈ T.admissibleSet ∧
        ∀ x ∈ T.admissibleSet, T.compliance xStar ξ ≤ T.compliance x ξ) ↔
      ∃ bStar qStar, xStar ∈ T.admissibleSet ∧ T.ComplianceSOCPConstraints xStar bStar qStar ξ ∧
        ∀ x b q, x ∈ T.admissibleSet → T.ComplianceSOCPConstraints x b q ξ →
          ∑ j, 2 * bStar j ≤ ∑ j, 2 * b j := by
  rw [← compliance_finite_min_iff_socp_min hT ξ xStar]
  refine ⟨fun ⟨hxStar, hmin⟩ ↦ ?_, fun ⟨hxStar, _, hmin⟩ ↦ ⟨hxStar, hmin⟩⟩
  obtain ⟨x₀, hx₀, hx₀_top⟩ := hfeas
  have hxStar_top : T.compliance xStar ξ ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (hmin x₀ hx₀) (lt_top_iff_ne_top.mpr hx₀_top))
  exact ⟨hxStar, hxStar_top, hmin⟩

/-- Optimal-value equality between compliance minimization over `T.admissibleSet` and its
second-order cone programming reformulation. -/
theorem sInf_compliance_eq_sInf_socp {T : StructuralTruss m d} (hT : T.IsWellPosed)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ⨅ (x : T.admissibleSet), T.compliance x.1 ξ =
      ⨅ (p : {p : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) //
          p.1 ∈ T.admissibleSet ∧ T.ComplianceSOCPConstraints p.1 p.2.1 p.2.2 ξ}),
        ((∑ j, 2 * p.1.2.1 j : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun p ↦ ?_
    have hx_nonneg : ∀ j, 0 ≤ p.1.1 j :=
      ((StructuralTruss.mem_admissibleSet_iff T p.1.1).mp p.2.1).1
    exact iInf_le_of_le ⟨p.1.1, p.2.1⟩ (compliance_le_socp_sum hT hx_nonneg p.2.2)
  · refine le_iInf fun x ↦ ?_
    have hx_nonneg : ∀ j, 0 ≤ x.1 j :=
      ((StructuralTruss.mem_admissibleSet_iff T x.1).mp x.2).1
    rw [compliance_eq_sInf_socp hT ξ hx_nonneg]
    refine le_iInf fun q ↦ ?_
    exact iInf_le
      (fun p : {p : (Fin m → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) //
          p.1 ∈ T.admissibleSet ∧ T.ComplianceSOCPConstraints p.1 p.2.1 p.2.2 ξ} ↦
        ((∑ j, 2 * p.1.2.1 j : ℝ) : EReal))
      ⟨(x.1, q.1.1, q.1.2), x.2, q.2⟩

end SOCP

end Papers.arxiv_2504_01678
