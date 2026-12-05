module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sean Molesky, Pengning Chao, Alessio Amaolo, and Alejandro W. Rodriguez,
"Inferring Structure via Duality for Photonic Inverse Design", arXiv:2504.14083 (staged source),
https://arxiv.org/abs/2504.14083. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2504_14083.Defs
public import Papers.arxiv_2504_14083.SchurComplement
public import PaperLib.Optimization.Conic.HermitianSemidefinite

import PaperLib.Optimization.Minimax.SionMinimax

/-!
# Homogeneous QCQP Reformulation, Schur-Complement LMI Dual, and Hermitian SDP Relaxation

Formalization of Appendix `\S Equivalence with Semi-Definite Relaxation` of `arXiv:2504.14083`
(*Inferring Structure via Duality for Photonic Inverse Design*), establishing the equivalence
between a compactly-regularized Hermitian QCQP, its homogenized rank-1 formulation, the
Schur-complement LMI dual, and the Hermitian semidefinite programming relaxation via Sion's minimax
theorem and Slater strong conic duality.

## Main declarations

- `Optimization.CompactQCQP.homogMatrix`, `Optimization.CompactQCQP.isHermitian_homogMatrix`,
  `Optimization.CompactQCQP.homogMatrix_zero`, `Optimization.CompactQCQP.homogMatrix_add`,
  `Optimization.CompactQCQP.homogMatrix_smul`,
  `Optimization.CompactQCQP.hermTraceInner_homogMatrix_vecMulVec`,
  `Optimization.CompactQCQP.hermTraceInner_homogMatrix_outerSelf`:
  homogenized `(n ⊕ Unit) × (n ⊕ Unit)` Hermitian block matrix of a `ComplexQuad n` and its exact
  quadratic-trace identity.
- `Optimization.CompactQCQP.homogPrimalVal`, `Optimization.CompactQCQP.homogUnitPrimalVal`,
  `Optimization.CompactQCQP.homogPrimalVal_eq_primalVal`,
  `Optimization.CompactQCQP.homogUnitPrimalVal_eq_primalVal`:
  exact equivalence between `P.primalVal` and the homogenized QCQPs under $\tilde{x}_{n+1}^2 = 1$
  and $|\tilde{x}_{n+1}|^2 = 1$.
- `Optimization.CompactQCQP.schurDualMatrix`, `Optimization.CompactQCQP.schurDualFeasible`,
  `Optimization.CompactQCQP.schurDualVal`,
  `Optimization.CompactQCQP.iSup_lagrangian_eq_of_strictDualCone`,
  `Optimization.CompactQCQP.mem_schurDualFeasible_iff_of_strictDualCone`,
  `Optimization.CompactQCQP.mem_schurDualFeasible_iff_iSup_lagrangian_of_strictDualCone`,
  `Optimization.CompactQCQP.dualVal_eq_schurDualVal`:
  Schur-complement LMI formulation of the dual program and equality `P.dualVal = P.schurDualVal`.
- `Optimization.CompactQCQP.sdpFeasible`, `Optimization.CompactQCQP.sdpVal`,
  `Optimization.CompactQCQP.toHermitianSDP`, `Optimization.CompactQCQP.isHermitian_toHermitianSDP`,
  `Optimization.CompactQCQP.isDualFeasible_toHermitianSDP_iff`,
  `Optimization.CompactQCQP.primalOptVal_toHermitianSDP_eq_neg_sdpVal`,
  `Optimization.CompactQCQP.dualOptVal_toHermitianSDP_eq_neg_schurDualVal`,
  `Optimization.CompactQCQP.sdpVal_eq_schurDualVal`, `Optimization.CompactQCQP.sdpVal_eq_dualVal`,
  `Optimization.CompactQCQP.exists_isMax_sdpVal`,
  `Optimization.CompactQCQP.isStronglyDual_of_rank_one_sdp`,
  `Optimization.CompactQCQP.primalVal_le_sdpVal`:
  canonical `HermitianSDP` realization of the SDP relaxation, dual-LMI involution, Slater strong
  duality, SDP primal attainment, and rank-one strong duality certificate.

## Source correspondence

- `arXiv:2504.14083` (`verlan.tex`), Appendix `\S Equivalence with Semi-Definite Relaxation`:
  - Homogenized matrix and quadratic-trace identity (lines 650–663):
    `Optimization.CompactQCQP.homogMatrix`,
    `Optimization.CompactQCQP.hermTraceInner_homogMatrix_outerSelf`.
  - Eq. `\label{homoForm}` (lines 664–673):
    `Optimization.CompactQCQP.homogPrimalVal`, `Optimization.CompactQCQP.homogUnitPrimalVal`,
    `Optimization.CompactQCQP.homogPrimalVal_eq_primalVal`,
    `Optimization.CompactQCQP.homogUnitPrimalVal_eq_primalVal`.
  - Eq. `\label{SchurDual}` (lines 675–687):
    `Optimization.CompactQCQP.schurDualMatrix`, `Optimization.CompactQCQP.schurDualFeasible`,
    `Optimization.CompactQCQP.schurDualVal`,
    `Optimization.CompactQCQP.mem_schurDualFeasible_iff_of_strictDualCone`,
    `Optimization.CompactQCQP.dualVal_eq_schurDualVal`.
  - Eq. `\label{dualDual}` (lines 688–717):
    `Optimization.CompactQCQP.sdpFeasible`, `Optimization.CompactQCQP.sdpVal`,
    `Optimization.CompactQCQP.toHermitianSDP`,
    `Optimization.CompactQCQP.isDualFeasible_toHermitianSDP_iff`,
    `Optimization.CompactQCQP.dualOptVal_toHermitianSDP_eq_neg_schurDualVal`,
    `Optimization.CompactQCQP.sdpVal_eq_schurDualVal`,
    `Optimization.CompactQCQP.exists_isMax_sdpVal`,
    `Optimization.CompactQCQP.isStronglyDual_of_rank_one_sdp`,
    `Optimization.CompactQCQP.primalVal_le_sdpVal`.

## Formalization Notes

- Statement discrepancy in `verlan.tex` line 672: the dehomogenization formula is printed as
  $\bm{x} = (\tilde{x}_1 / \tilde{x}_{n+1}, \tilde{x}_2 / \tilde{x}_{n+1}, \ldots, 1)$ with a
  trailing `, 1`, which would have dimension $n + 1$ rather than $n$; the dehomogenized vector in
  $\mathbb{C}^n$ is $(\tilde{x}_1 / \tilde{x}_{n+1}, \ldots, \tilde{x}_n / \tilde{x}_{n+1})$.
- Notation note on `verlan.tex` eq. `\label{homoForm}` (line 669): the homogenization constraint
  is written as $\tilde{x}_{n+1}^2 = 1$ (real sign normalization $\tilde{x}_{n+1} = \pm 1$),
  whereas general complex unit-modulus lifting uses $|\tilde{x}_{n+1}|^2 = 1$ (as in the rank-one
  factorization $B = \tilde{\bm{x}}\tilde{\bm{x}}^\dagger$ with $B_{n+1,n+1} = 1$). Both versions
  have the exact same optimal value `P.primalVal` (`homogPrimalVal_eq_primalVal` and
  `homogUnitPrimalVal_eq_primalVal`).
-/

@[expose] public section

namespace Papers.arxiv_2504_14083

open Filter Set Topology
open scoped ComplexOrder _root_.Matrix MatrixOrder

noncomputable section

namespace Optimization

namespace CompactQCQP

/-! ### Homogenized matrix and quadratic-trace identity -/

section HomogMatrix

variable {n : Type*} [Fintype n]

/-- Homogenized `(n ⊕ Unit) × (n ⊕ Unit)` Hermitian block matrix associated to `q : ComplexQuad n`:
`fromBlocks (-q.A) q.s q.sᴴ q.c`. -/
def homogMatrix (q : ComplexQuad n) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
  Matrix.fromBlocks (-q.A) (Matrix.of fun i _ ↦ q.s.ofLp i)
    (Matrix.of fun _ j ↦ star (q.s.ofLp j)) (Matrix.of fun _ _ ↦ (q.c : ℂ))

lemma homogMatrix_def (q : ComplexQuad n) :
    homogMatrix q = Matrix.fromBlocks (-q.A) (Matrix.of fun i _ ↦ q.s.ofLp i)
      (Matrix.of fun _ j ↦ star (q.s.ofLp j)) (Matrix.of fun _ _ ↦ (q.c : ℂ)) :=
  rfl

@[simp, grind =]
lemma homogMatrix_inl_inl (q : ComplexQuad n) (i j : n) :
    homogMatrix q (Sum.inl i) (Sum.inl j) = -q.A i j := rfl

@[simp, grind =]
lemma homogMatrix_inl_inr (q : ComplexQuad n) (i : n) (u : Unit) :
    homogMatrix q (Sum.inl i) (Sum.inr u) = q.s.ofLp i := rfl

@[simp, grind =]
lemma homogMatrix_inr_inl (q : ComplexQuad n) (u : Unit) (j : n) :
    homogMatrix q (Sum.inr u) (Sum.inl j) = star (q.s.ofLp j) := rfl

@[simp, grind =]
lemma homogMatrix_inr_inr (q : ComplexQuad n) (u v : Unit) :
    homogMatrix q (Sum.inr u) (Sum.inr v) = (q.c : ℂ) := rfl

/-- The homogenized matrix `homogMatrix q` is Hermitian for every `q : ComplexQuad n`. -/
@[simp]
theorem isHermitian_homogMatrix (q : ComplexQuad n) : (homogMatrix q).IsHermitian := by
  rw [homogMatrix_def, Matrix.isHermitian_fromBlocks_iff]
  refine ⟨q.isHermitian.neg, ?_, ?_, ?_⟩
  · ext i _; simp
  · ext _ j; simp
  · ext _ _; simp

@[simp, grind =]
lemma homogMatrix_zero : homogMatrix (0 : ComplexQuad n) = 0 := by
  ext (i | _) (j | _) <;> simp

@[simp, grind =]
lemma homogMatrix_add (p q : ComplexQuad n) :
    homogMatrix (p + q) = homogMatrix p + homogMatrix q := by
  ext (i | _) (j | _) <;> simp; ring

@[simp, grind =]
lemma homogMatrix_neg (q : ComplexQuad n) :
    homogMatrix (-q) = -homogMatrix q := by
  ext (i | _) (j | _) <;> simp

@[simp, grind =]
lemma homogMatrix_sub (p q : ComplexQuad n) :
    homogMatrix (p - q) = homogMatrix p - homogMatrix q := by
  ext (i | _) (j | _) <;> simp; ring

@[simp, grind =]
lemma homogMatrix_smul (r : ℝ) (q : ComplexQuad n) :
    homogMatrix (r • q) = r • homogMatrix q := by
  ext (i | _) (j | _) <;> simp [Complex.real_smul]

@[simp, grind =]
lemma homogMatrix_sum {ι : Type*} (s : Finset ι) (f : ι → ComplexQuad n) :
    homogMatrix (∑ i ∈ s, f i) = ∑ i ∈ s, homogMatrix (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma hermTraceInner_vecMulVec {m : Type*} [Fintype m]
    (M : Matrix m m ℂ) (v : m → ℂ) :
    Matrix.hermTraceInner M (Matrix.vecMulVec v (star v)) = (star v ⬝ᵥ M *ᵥ v).re := by
  rw [Matrix.hermTraceInner_def]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma star_dotProduct_comm (u v : n → ℂ) :
    (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
  have hconj : star u ⬝ᵥ v = star (star v ⬝ᵥ u) := by
    simp only [dotProduct, star_sum, star_mul']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hconj, Complex.star_def, Complex.conj_re]

/-- Quadratic-trace identity for rank-one `vecMulVec` matrices: for any `x : EuclideanSpace ℂ n`
and `z : ℂ` with `‖z‖ = 1`, `Matrix.hermTraceInner (homogMatrix q) (vecMulVec xh (star xh))`
equals `q.eval x` where `xh = Sum.elim (z • x.ofLp) (fun _ ↦ z)`. -/
theorem hermTraceInner_homogMatrix_vecMulVec (q : ComplexQuad n) (x : EuclideanSpace ℂ n)
    {z : ℂ} (hz : ‖z‖ = 1) :
    Matrix.hermTraceInner (homogMatrix q)
        (Matrix.vecMulVec (Sum.elim (z • x.ofLp) (fun _ ↦ z))
          (star (Sum.elim (z • x.ofLp) (fun _ ↦ z)))) =
      q.eval x := by
  have hzz : star z * z = 1 := by
    have hmul : z * star z = 1 := by
      simp [Complex.mul_conj', hz]
    rwa [mul_comm] at hmul
  rw [hermTraceInner_vecMulVec]
  let v : n ⊕ Unit → ℂ := Sum.elim (z • x.ofLp) (fun _ ↦ z)
  have h11 : (∑ i : n, ∑ j : n, star (z * x.ofLp i) * (-q.A i j * (z * x.ofLp j))) =
      -(star x.ofLp ⬝ᵥ q.A *ᵥ x.ofLp) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_mul', Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show star z * star (x.ofLp i) * (-q.A i j * (z * x.ofLp j)) =
      (star z * z) * -(star (x.ofLp i) * (q.A i j * x.ofLp j)) by ring, hzz, one_mul]
  have h12 : (∑ i : n, star (z * x.ofLp i) * (q.s.ofLp i * z)) =
      star x.ofLp ⬝ᵥ q.s.ofLp := by
    simp only [dotProduct, Pi.star_apply, star_mul']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show star z * star (x.ofLp i) * (q.s.ofLp i * z) =
      (star z * z) * (star (x.ofLp i) * q.s.ofLp i) by ring, hzz, one_mul]
  have h21 : (∑ j : n, star z * (star (q.s.ofLp j) * (z * x.ofLp j))) =
      star q.s.ofLp ⬝ᵥ x.ofLp := by
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show star z * (star (q.s.ofLp j) * (z * x.ofLp j)) =
      (star z * z) * (star (q.s.ofLp j) * x.ofLp j) by ring, hzz, one_mul]
  have h22 : star z * ((q.c : ℂ) * z) = (q.c : ℂ) := by
    rw [show star z * ((q.c : ℂ) * z) = (star z * z) * (q.c : ℂ) by ring, hzz, one_mul]
  have hdot : star v ⬝ᵥ homogMatrix q *ᵥ v =
      -(star x.ofLp ⬝ᵥ q.A *ᵥ x.ofLp) + (star x.ofLp ⬝ᵥ q.s.ofLp) +
        (star q.s.ofLp ⬝ᵥ x.ofLp) + (q.c : ℂ) := by
    dsimp only [v]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, PUnit.default_eq_unit, Pi.star_apply, Sum.elim_inl, Sum.elim_inr,
      Pi.smul_apply, smul_eq_mul, homogMatrix_inl_inl, homogMatrix_inl_inr,
      homogMatrix_inr_inl, homogMatrix_inr_inr, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [h11, h12, h21, h22]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    ring
  change (star v ⬝ᵥ homogMatrix q *ᵥ v).re = q.eval x
  rw [hdot, ComplexQuad.eval_def, Complex.add_re, Complex.add_re, Complex.add_re,
    Complex.neg_re, Complex.ofReal_re, star_dotProduct_comm x.ofLp q.s.ofLp]
  ring

/-- Quadratic-trace identity on `Matrix.HermFrobenius.outerSelf`: for `x : EuclideanSpace ℂ n`
and `z : ℂ` with `‖z‖ = 1`, lifting `xh = WithLp.toLp 2 (Sum.elim (z • x.ofLp) (fun _ ↦ z))`
yields `Matrix.hermTraceInner (homogMatrix q) (Matrix.HermFrobenius.outerSelf xh).toMatrix =
q.eval x`. -/
theorem hermTraceInner_homogMatrix_outerSelf (q : ComplexQuad n) (x : EuclideanSpace ℂ n)
    {z : ℂ} (hz : ‖z‖ = 1) :
    Matrix.hermTraceInner (homogMatrix q)
        (Matrix.HermFrobenius.outerSelf
          (WithLp.toLp 2 (Sum.elim (z • x.ofLp) (fun _ ↦ z)))).toMatrix =
      q.eval x := by
  rw [Matrix.HermFrobenius.toMatrix_outerSelf, WithLp.ofLp_toLp]
  exact hermTraceInner_homogMatrix_vecMulVec q x hz

end HomogMatrix

/-! ### Homogeneous QCQP equivalence -/

section HomogPrimal

variable {J n : Type*} [Fintype J] [Fintype n] (P : CompactQCQP J n)

/-- Optimal value in `EReal` of the homogenized QCQP with sign constraint
$\tilde{x}_{n+1}^2 = 1$. -/
def homogPrimalVal : EReal :=
  ⨆ xh ∈ {xh : n ⊕ Unit → ℂ |
      (∀ j, 0 ≤ Matrix.hermTraceInner (homogMatrix (P.con j)) (Matrix.vecMulVec xh (star xh))) ∧
        (xh (Sum.inr ())) ^ 2 = 1},
    (Matrix.hermTraceInner (homogMatrix P.obj) (Matrix.vecMulVec xh (star xh)) : EReal)

lemma homogPrimalVal_def :
    P.homogPrimalVal = ⨆ xh ∈ {xh : n ⊕ Unit → ℂ |
        (∀ j, 0 ≤ Matrix.hermTraceInner (homogMatrix (P.con j)) (Matrix.vecMulVec xh (star xh))) ∧
          (xh (Sum.inr ())) ^ 2 = 1},
      (Matrix.hermTraceInner (homogMatrix P.obj) (Matrix.vecMulVec xh (star xh)) : EReal) :=
  rfl

/-- Optimal value in `EReal` of the homogenized QCQP with complex unit-modulus constraint
$|\tilde{x}_{n+1}|^2 = 1$. -/
def homogUnitPrimalVal : EReal :=
  ⨆ xh ∈ {xh : n ⊕ Unit → ℂ |
      (∀ j, 0 ≤ Matrix.hermTraceInner (homogMatrix (P.con j)) (Matrix.vecMulVec xh (star xh))) ∧
        Complex.normSq (xh (Sum.inr ())) = 1},
    (Matrix.hermTraceInner (homogMatrix P.obj) (Matrix.vecMulVec xh (star xh)) : EReal)

lemma homogUnitPrimalVal_def :
    P.homogUnitPrimalVal = ⨆ xh ∈ {xh : n ⊕ Unit → ℂ |
        (∀ j, 0 ≤ Matrix.hermTraceInner (homogMatrix (P.con j)) (Matrix.vecMulVec xh (star xh))) ∧
          Complex.normSq (xh (Sum.inr ())) = 1},
      (Matrix.hermTraceInner (homogMatrix P.obj) (Matrix.vecMulVec xh (star xh)) : EReal) :=
  rfl

private lemma norm_eq_one_of_normSq_eq_one {z : ℂ} (hz : Complex.normSq z = 1) : ‖z‖ = 1 := by
  have hsq : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, hz]
  nlinarith [norm_nonneg z]

omit [Fintype n] in
private lemma elim_eq_of_normSq_eq_one (xh : n ⊕ Unit → ℂ)
    (hz : Complex.normSq (xh (Sum.inr ())) = 1) :
    let z : ℂ := xh (Sum.inr ())
    let x : EuclideanSpace ℂ n := WithLp.toLp 2 (z⁻¹ • (xh ∘ Sum.inl))
    ‖z‖ = 1 ∧ Sum.elim (z • x.ofLp) (fun _ ↦ z) = xh := by
  intro z x
  have hznorm : ‖z‖ = 1 := norm_eq_one_of_normSq_eq_one hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨hznorm, funext fun a ↦ ?_⟩
  cases a with
  | inl i =>
    simp only [Sum.elim_inl, Pi.smul_apply, smul_eq_mul, x, Function.comp_apply]
    exact mul_inv_cancel_left₀ hz_ne _
  | inr u =>
    cases u
    rfl

private lemma homogUnitPrimalVal_le_primalVal : P.homogUnitPrimalVal ≤ P.primalVal := by
  rw [homogUnitPrimalVal_def, primalVal_def]
  refine iSup₂_le fun xh ⟨hcon, hnsq⟩ ↦ ?_
  obtain ⟨hznorm, heq⟩ := elim_eq_of_normSq_eq_one xh hnsq
  let z : ℂ := xh (Sum.inr ())
  let x : EuclideanSpace ℂ n := WithLp.toLp 2 (z⁻¹ • (xh ∘ Sum.inl))
  have hxfeas : x ∈ P.feasibleSet := (P.mem_feasibleSet_iff x).mpr fun j ↦ by
    have hid := hermTraceInner_homogMatrix_vecMulVec (P.con j) x hznorm
    rw [heq] at hid
    rw [← hid]
    exact hcon j
  have hobj : Matrix.hermTraceInner (homogMatrix P.obj) (Matrix.vecMulVec xh (star xh)) =
      P.obj.eval x := by
    have hid := hermTraceInner_homogMatrix_vecMulVec P.obj x hznorm
    rwa [heq] at hid
  rw [hobj]
  exact le_iSup₂_of_le x hxfeas le_rfl

private lemma homogPrimalVal_le_homogUnitPrimalVal :
    P.homogPrimalVal ≤ P.homogUnitPrimalVal := by
  rw [homogPrimalVal_def, homogUnitPrimalVal_def]
  refine iSup₂_le fun xh ⟨hcon, hsq⟩ ↦ ?_
  have hnsq : Complex.normSq (xh (Sum.inr ())) = 1 := by
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  exact le_iSup₂_of_le xh ⟨hcon, hnsq⟩ le_rfl

/-- Equivalence between `P.primalVal` and `P.homogPrimalVal` (`\tilde{x}_{n+1}^2 = 1`). -/
theorem homogPrimalVal_eq_primalVal : P.homogPrimalVal = P.primalVal := by
  have h1 : P.primalVal ≤ P.homogPrimalVal := by
    rw [primalVal_def, homogPrimalVal_def]
    refine iSup₂_le fun x hx ↦ ?_
    let xh : n ⊕ Unit → ℂ := Sum.elim ((1 : ℂ) • x.ofLp) (fun _ ↦ 1)
    have hcon : ∀ j, 0 ≤ Matrix.hermTraceInner (homogMatrix (P.con j))
        (Matrix.vecMulVec xh (star xh)) := fun j ↦ by
      rw [hermTraceInner_homogMatrix_vecMulVec (P.con j) x norm_one]
      exact (P.mem_feasibleSet_iff x).mp hx j
    have hunit : (xh (Sum.inr ())) ^ 2 = 1 := by simp [xh]
    have hobj : Matrix.hermTraceInner (homogMatrix P.obj) (Matrix.vecMulVec xh (star xh)) =
        P.obj.eval x :=
      hermTraceInner_homogMatrix_vecMulVec P.obj x norm_one
    rw [← hobj]
    exact le_iSup₂_of_le xh ⟨hcon, hunit⟩ le_rfl
  exact le_antisymm (P.homogPrimalVal_le_homogUnitPrimalVal.trans P.homogUnitPrimalVal_le_primalVal)
    h1

/-- Equivalence between `P.primalVal` and `P.homogUnitPrimalVal` (`|\tilde{x}_{n+1}|^2 = 1`). -/
theorem homogUnitPrimalVal_eq_primalVal : P.homogUnitPrimalVal = P.primalVal :=
  le_antisymm P.homogUnitPrimalVal_le_primalVal
    (P.homogPrimalVal_eq_primalVal.symm.le.trans P.homogPrimalVal_le_homogUnitPrimalVal)

end HomogPrimal

/-! ### Schur-complement LMI dual -/

section SchurDual

variable {J n : Type*} [Fintype J] [Fintype n] (P : CompactQCQP J n)

/-- Schur-complement dual LMI matrix `H_ψ^α = H_ψ - diag(0, α)` associated to `φ` and `α`. -/
def schurDualMatrix (φ : J → ℝ) (α : ℝ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
  homogMatrix (P.obj + P.compositeQuad φ) -
    Matrix.fromBlocks 0 0 0 (Matrix.of fun _ _ ↦ (α : ℂ))

lemma schurDualMatrix_def (φ : J → ℝ) (α : ℝ) :
    P.schurDualMatrix φ α =
      homogMatrix (P.obj + P.compositeQuad φ) -
        Matrix.fromBlocks 0 0 0 (Matrix.of fun _ _ ↦ (α : ℂ)) :=
  rfl

/-- Block-matrix expansion of `P.schurDualMatrix φ α`. -/
lemma schurDualMatrix_eq_fromBlocks (φ : J → ℝ) (α : ℝ) :
    P.schurDualMatrix φ α =
      Matrix.fromBlocks (-(P.obj + P.compositeQuad φ).A)
        (Matrix.of fun i _ ↦ (P.obj + P.compositeQuad φ).s.ofLp i)
        (Matrix.of fun i _ ↦ (P.obj + P.compositeQuad φ).s.ofLp i)ᴴ
        (Matrix.of fun _ _ ↦ (((P.obj + P.compositeQuad φ).c - α : ℝ) : ℂ)) := by
  rw [schurDualMatrix_def, homogMatrix_def]
  ext (i | _) (j | _) <;> simp

/-- `P.schurDualMatrix φ α` is Hermitian for all `φ` and `α`. -/
@[simp]
theorem isHermitian_schurDualMatrix (φ : J → ℝ) (α : ℝ) :
    (P.schurDualMatrix φ α).IsHermitian := by
  rw [schurDualMatrix_eq_fromBlocks, Matrix.isHermitian_fromBlocks_iff]
  refine ⟨(P.obj + P.compositeQuad φ).isHermitian.neg, rfl, ?_, ?_⟩
  · simp
  · ext _ _; simp

/-- Feasible `(α, φ)` pairs for the Schur-complement LMI dual. -/
def schurDualFeasible : Set (ℝ × (J → ℝ)) :=
  {p | (∀ j, 0 ≤ p.2 j) ∧ P.schurDualMatrix p.2 p.1 ≤ 0}

lemma schurDualFeasible_def :
    P.schurDualFeasible = {p | (∀ j, 0 ≤ p.2 j) ∧ P.schurDualMatrix p.2 p.1 ≤ 0} := rfl

@[simp, grind =]
lemma mem_schurDualFeasible_iff (p : ℝ × (J → ℝ)) :
    p ∈ P.schurDualFeasible ↔ (∀ j, 0 ≤ p.2 j) ∧ P.schurDualMatrix p.2 p.1 ≤ 0 := .rfl

/-- Optimal value in `EReal` of the Schur-complement LMI dual. -/
def schurDualVal : EReal :=
  ⨅ p ∈ P.schurDualFeasible, (p.1 : EReal)

lemma schurDualVal_def : P.schurDualVal = ⨅ p ∈ P.schurDualFeasible, (p.1 : EReal) := rfl

private lemma posSemidef_unit_ofReal_iff (r : ℝ) :
    (Matrix.of fun (_ _ : Unit) ↦ (r : ℂ)).PosSemidef ↔ 0 ≤ r := by
  let M : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (r : ℂ)
  refine ⟨fun h ↦ ?_, fun hr ↦ Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_⟩
  · exact (RCLike.nonneg_iff.mp (h.diag_nonneg (i := ()))).1
  · ext _ _; simp
  · have hquad : star u ⬝ᵥ M *ᵥ u = ((Complex.normSq (u ()) * r : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Finset.sum_singleton,
        PUnit.default_eq_unit, Pi.star_apply, M, Matrix.of_apply]
      calc
        star (u ()) * ((r : ℂ) * u ()) = (u () * star (u ())) * (r : ℂ) := by ring
        _ = ((Complex.normSq (u ()) * r : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj', Complex.normSq_eq_norm_sq, Complex.ofReal_mul,
            Complex.ofReal_pow]
    rw [hquad]
    exact RCLike.nonneg_iff.mpr ⟨mul_nonneg (Complex.normSq_nonneg _) hr, by simp⟩

private lemma posDef_unit_ofReal_iff (r : ℝ) :
    (Matrix.of fun (_ _ : Unit) ↦ (r : ℂ)).PosDef ↔ 0 < r := by
  let M : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ (r : ℂ)
  refine ⟨fun h ↦ ?_, fun hr ↦ Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_⟩
  · have hpos := h.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℂ))
      (fun h0 ↦ one_ne_zero (congrFun h0 ()))
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit, mul_one, Matrix.of_apply] at hpos
    simpa using (RCLike.pos_iff.mp hpos).1
  · ext _ _; simp
  · have hu0 : u () ≠ 0 := fun h0 ↦ hu (funext fun v ↦ by cases v; exact h0)
    have hquad : star u ⬝ᵥ M *ᵥ u = ((Complex.normSq (u ()) * r : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Finset.sum_singleton,
        PUnit.default_eq_unit, Pi.star_apply, M, Matrix.of_apply]
      calc
        star (u ()) * ((r : ℂ) * u ()) = (u () * star (u ())) * (r : ℂ) := by ring
        _ = ((Complex.normSq (u ()) * r : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj', Complex.normSq_eq_norm_sq, Complex.ofReal_mul,
            Complex.ofReal_pow]
    rw [hquad]
    exact RCLike.pos_iff.mpr ⟨mul_pos (Complex.normSq_pos.mpr hu0) hr, by simp⟩

private lemma schur_complement_unit_eq [DecidableEq n] (ψ : ComplexQuad n) (α : ℝ) :
    -(Matrix.of (fun (_ _ : Unit) ↦ ((ψ.c - α : ℝ) : ℂ)) +
        (Matrix.of fun i _ ↦ ψ.s.ofLp i)ᴴ * ψ.A⁻¹ * Matrix.of fun i _ ↦ ψ.s.ofLp i) =
      Matrix.of fun _ _ ↦
        ((α - ((star ψ.s.ofLp ⬝ᵥ ψ.A⁻¹ *ᵥ ψ.s.ofLp).re + ψ.c) : ℝ) : ℂ) := by
  have him : (star ψ.s.ofLp ⬝ᵥ ψ.A⁻¹ *ᵥ ψ.s.ofLp).im = 0 :=
    ψ.isHermitian.inv.im_star_dotProduct_mulVec_self ψ.s.ofLp
  have hreal : star ψ.s.ofLp ⬝ᵥ ψ.A⁻¹ *ᵥ ψ.s.ofLp =
      ((star ψ.s.ofLp ⬝ᵥ ψ.A⁻¹ *ᵥ ψ.s.ofLp).re : ℂ) :=
    Complex.ext rfl him
  ext u v
  cases u; cases v
  simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply]
  have hmul : (∑ x : n, (∑ x_1 : n, star (ψ.s.ofLp x_1) * ψ.A⁻¹ x_1 x) * ψ.s.ofLp x) =
      star ψ.s.ofLp ⬝ᵥ ψ.A⁻¹ *ᵥ ψ.s.ofLp := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  conv_lhs => rw [hmul, hreal]
  push_cast
  ring

/-- On `P.strictDualCone`, the unconstrained supremum of `P.lagrangian φ` over
`EuclideanSpace ℂ n` equals `(star s_ψ ⬝ᵥ A_ψ⁻¹ *ᵥ s_ψ).re + c_ψ` and is attained at
`WithLp.toLp 2 (A_ψ⁻¹ *ᵥ s_ψ)`. -/
theorem iSup_lagrangian_eq_of_strictDualCone [DecidableEq n] {φ : J → ℝ}
    (hφ : φ ∈ P.strictDualCone) :
    (⨆ x : EuclideanSpace ℂ n, P.lagrangian φ x) =
      (star (P.obj + P.compositeQuad φ).s.ofLp ⬝ᵥ
          (P.obj + P.compositeQuad φ).A⁻¹ *ᵥ (P.obj + P.compositeQuad φ).s.ofLp).re +
        (P.obj + P.compositeQuad φ).c := by
  let ψ := P.obj + P.compositeQuad φ
  have hA : ψ.A.PosDef := by
    have hmem := (P.mem_strictDualCone_iff φ).mp hφ
    simpa [ψ] using hmem.2
  have hAdet : IsUnit ψ.A.det := (Matrix.isUnit_iff_isUnit_det ψ.A).mp hA.isUnit
  have hmul_inv : ψ.A * ψ.A⁻¹ = 1 := Matrix.mul_nonsing_inv ψ.A hAdet
  have hinv_mul : ψ.A⁻¹ * ψ.A = 1 := Matrix.nonsing_inv_mul ψ.A hAdet
  let xStar : EuclideanSpace ℂ n := WithLp.toLp 2 (ψ.A⁻¹ *ᵥ ψ.s.ofLp)
  have hAxStar : ψ.A *ᵥ xStar.ofLp = ψ.s.ofLp := by
    change ψ.A *ᵥ (ψ.A⁻¹ *ᵥ ψ.s.ofLp) = ψ.s.ofLp
    rw [Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec]
  have hquad_id (x : EuclideanSpace ℂ n) :
      P.lagrangian φ x = (star ψ.s.ofLp ⬝ᵥ ψ.A⁻¹ *ᵥ ψ.s.ofLp).re + ψ.c -
        (star (x - xStar).ofLp ⬝ᵥ ψ.A *ᵥ (x - xStar).ofLp).re := by
    have hx₁ : star xStar.ofLp ⬝ᵥ ψ.A *ᵥ x.ofLp = star ψ.s.ofLp ⬝ᵥ x.ofLp := by
      change star (ψ.A⁻¹ *ᵥ ψ.s.ofLp) ⬝ᵥ ψ.A *ᵥ x.ofLp = star ψ.s.ofLp ⬝ᵥ x.ofLp
      rw [Matrix.star_mulVec, ψ.isHermitian.inv.eq, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, hinv_mul, Matrix.vecMul_one]
    have hx₂ : (star x.ofLp ⬝ᵥ ψ.A *ᵥ xStar.ofLp).re = (star ψ.s.ofLp ⬝ᵥ x.ofLp).re := by
      rw [hAxStar, star_dotProduct_comm]
    have hx₃ : (star xStar.ofLp ⬝ᵥ ψ.A *ᵥ xStar.ofLp).re =
        (star ψ.s.ofLp ⬝ᵥ ψ.A⁻¹ *ᵥ ψ.s.ofLp).re := by
      rw [hAxStar, star_dotProduct_comm]
    have hdiff : (star (x - xStar).ofLp ⬝ᵥ ψ.A *ᵥ (x - xStar).ofLp).re =
        (star x.ofLp ⬝ᵥ ψ.A *ᵥ x.ofLp).re - 2 * (star ψ.s.ofLp ⬝ᵥ x.ofLp).re +
          (star ψ.s.ofLp ⬝ᵥ ψ.A⁻¹ *ᵥ ψ.s.ofLp).re := by
      rw [WithLp.ofLp_sub, star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
        dotProduct_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re, hx₁, hx₂, hx₃]
      ring
    rw [P.lagrangian_eq_eval φ x, ComplexQuad.eval_def]
    change 2 * (star ψ.s.ofLp ⬝ᵥ x.ofLp).re - (star x.ofLp ⬝ᵥ ψ.A *ᵥ x.ofLp).re + ψ.c = _
    rw [hdiff]
    ring
  have hle (x : EuclideanSpace ℂ n) :
      P.lagrangian φ x ≤ (star ψ.s.ofLp ⬝ᵥ ψ.A⁻¹ *ᵥ ψ.s.ofLp).re + ψ.c := by
    have hnn : 0 ≤ (star (x - xStar).ofLp ⬝ᵥ ψ.A *ᵥ (x - xStar).ofLp).re :=
      hA.posSemidef.re_dotProduct_nonneg (x - xStar).ofLp
    rw [hquad_id x]
    linarith
  have hmax : P.lagrangian φ xStar = (star ψ.s.ofLp ⬝ᵥ ψ.A⁻¹ *ᵥ ψ.s.ofLp).re + ψ.c := by
    rw [hquad_id xStar, sub_self, WithLp.ofLp_zero, star_zero, Matrix.mulVec_zero,
      dotProduct_zero, Complex.zero_re, sub_zero]
  refine le_antisymm (ciSup_le hle) ?_
  rw [← hmax]
  exact le_ciSup ⟨(star ψ.s.ofLp ⬝ᵥ ψ.A⁻¹ *ᵥ ψ.s.ofLp).re + ψ.c,
    Set.forall_mem_range.mpr hle⟩ xStar

/-- Schur-complement feasibility characterization on `P.strictDualCone`: for `φ ∈ P.strictDualCone`,
`(α, φ) ∈ P.schurDualFeasible` if and only if `(star s_ψ ⬝ᵥ A_ψ⁻¹ *ᵥ s_ψ).re + c_ψ ≤ α`. -/
theorem mem_schurDualFeasible_iff_of_strictDualCone [DecidableEq n] {φ : J → ℝ}
    (hφ : φ ∈ P.strictDualCone) (α : ℝ) :
    (α, φ) ∈ P.schurDualFeasible ↔
      (star (P.obj + P.compositeQuad φ).s.ofLp ⬝ᵥ
          (P.obj + P.compositeQuad φ).A⁻¹ *ᵥ (P.obj + P.compositeQuad φ).s.ofLp).re +
        (P.obj + P.compositeQuad φ).c ≤ α := by
  let ψ := P.obj + P.compositeQuad φ
  have hmem := (P.mem_strictDualCone_iff φ).mp hφ
  have hA : ψ.A.PosDef := by simpa [ψ] using hmem.2
  rw [mem_schurDualFeasible_iff, and_iff_right hmem.1, schurDualMatrix_eq_fromBlocks,
    Matrix.le_iff, zero_sub, Matrix.neg_posSemidef_fromBlocks_iff_schur₁₁ hA,
    schur_complement_unit_eq, posSemidef_unit_ofReal_iff]
  simp only [sub_nonneg]

/-- Schur-complement feasibility characterization in terms of the unconstrained Lagrangian
supremum: for `φ ∈ P.strictDualCone`, `(α, φ) ∈ P.schurDualFeasible` if and only if
`⨆ x : EuclideanSpace ℂ n, P.lagrangian φ x ≤ α`. -/
theorem mem_schurDualFeasible_iff_iSup_lagrangian_of_strictDualCone {φ : J → ℝ}
    (hφ : φ ∈ P.strictDualCone) (α : ℝ) :
    (α, φ) ∈ P.schurDualFeasible ↔ (⨆ x : EuclideanSpace ℂ n, P.lagrangian φ x) ≤ α := by
  classical
  rw [P.mem_schurDualFeasible_iff_of_strictDualCone hφ α,
    P.iSup_lagrangian_eq_of_strictDualCone hφ]

private lemma neg_schurDualMatrix_posDef_iff [DecidableEq n] {φ : J → ℝ}
    (hφ : φ ∈ P.strictDualCone) (α : ℝ) :
    (-P.schurDualMatrix φ α).PosDef ↔
      (star (P.obj + P.compositeQuad φ).s.ofLp ⬝ᵥ
          (P.obj + P.compositeQuad φ).A⁻¹ *ᵥ (P.obj + P.compositeQuad φ).s.ofLp).re +
        (P.obj + P.compositeQuad φ).c < α := by
  let ψ := P.obj + P.compositeQuad φ
  have hA : ψ.A.PosDef := by
    have hmem := (P.mem_strictDualCone_iff φ).mp hφ
    simpa [ψ] using hmem.2
  rw [schurDualMatrix_eq_fromBlocks, Matrix.neg_posDef_fromBlocks_iff_schur₁₁ hA,
    schur_complement_unit_eq, posDef_unit_ofReal_iff, sub_pos]

private lemma hermTraceInner_schurDualMatrix_vecMulVec (φ : J → ℝ) (α : ℝ)
    (x : EuclideanSpace ℂ n) :
    let xh : n ⊕ Unit → ℂ := Sum.elim ((1 : ℂ) • x.ofLp) (fun _ ↦ 1)
    Matrix.hermTraceInner (P.schurDualMatrix φ α) (Matrix.vecMulVec xh (star xh)) =
      P.lagrangian φ x - α := by
  intro xh
  rw [schurDualMatrix_def, Matrix.hermTraceInner_sub_left,
    hermTraceInner_homogMatrix_vecMulVec (P.obj + P.compositeQuad φ) x norm_one,
    ← P.lagrangian_eq_eval φ x]
  congr 1
  rw [hermTraceInner_vecMulVec]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, xh]

private lemma dualVal_le_schurDualVal : P.dualVal ≤ P.schurDualVal := by
  rw [schurDualVal_def]
  refine le_iInf₂ fun p hp ↦ ?_
  rcases p with ⟨α, φ⟩
  have hnonneg : ∀ j, 0 ≤ φ j := ((P.mem_schurDualFeasible_iff (α, φ)).mp hp).1
  have hle0 : P.schurDualMatrix φ α ≤ 0 := ((P.mem_schurDualFeasible_iff (α, φ)).mp hp).2
  have hneg_psd : (-P.schurDualMatrix φ α).PosSemidef := by
    rwa [Matrix.le_iff, zero_sub] at hle0
  have hA_psd : (P.obj.A + (P.compositeQuad φ).A).PosSemidef := by
    have hsub := hneg_psd.submatrix (Sum.inl : n → n ⊕ Unit)
    have heq : (-P.schurDualMatrix φ α).submatrix Sum.inl Sum.inl =
        P.obj.A + (P.compositeQuad φ).A := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.neg_apply, schurDualMatrix_eq_fromBlocks]
      simp
    rwa [heq] at hsub
  have hφ_dual : φ ∈ P.dualCone := (P.mem_dualCone_iff φ).mpr ⟨hnonneg, hA_psd⟩
  have hfun_le : (P.dualFun φ : EReal) ≤ (α : EReal) := by
    rw [P.dualFun_coe_eq_iSup_lagrangian]
    refine iSup₂_le fun x _ ↦ EReal.coe_le_coe_iff.mpr ?_
    let xh : n ⊕ Unit → ℂ := Sum.elim ((1 : ℂ) • x.ofLp) (fun _ ↦ 1)
    have hpsd_xh : (Matrix.vecMulVec xh (star xh)).PosSemidef :=
      Matrix.posSemidef_vecMulVec_self_star xh
    have hnonneg_tr : 0 ≤ Matrix.hermTraceInner (-P.schurDualMatrix φ α)
        (Matrix.vecMulVec xh (star xh)) :=
      hneg_psd.hermTraceInner_nonneg hpsd_xh
    rw [Matrix.hermTraceInner_neg_left, P.hermTraceInner_schurDualMatrix_vecMulVec φ α x,
      neg_sub, sub_nonneg] at hnonneg_tr
    exact hnonneg_tr
  dsimp only
  exact (iInf₂_le_of_le φ hφ_dual le_rfl).trans hfun_le

private lemma add_smul_kappa_mem_strictDualCone {φ : J → ℝ} (hφ : φ ∈ P.dualCone)
    {t : ℝ} (ht : 0 < t) :
    φ + t • P.κ ∈ P.strictDualCone := by
  have hmem := (P.mem_dualCone_iff φ).mp hφ
  refine (P.mem_strictDualCone_iff (φ + t • P.κ)).mpr ⟨fun j ↦ ?_, ?_⟩
  · exact add_nonneg (hmem.1 j) (mul_nonneg ht.le (P.κ_nonneg j))
  · rw [P.compositeQuad_add, P.compositeQuad_smul, ComplexQuad.A_add, ComplexQuad.A_smul,
      ← add_assoc, ← P.kappaQuad_def]
    exact (P.posDef_kappaMatrix.smul ht).posSemidef_add hmem.2

private lemma schurDualVal_le_add_kappa_iSup {φ : J → ℝ} (hφ : φ ∈ P.dualCone)
    {t : ℝ} (ht : 0 < t) :
    P.schurDualVal ≤
      ((⨆ x : EuclideanSpace ℂ n, P.lagrangian (φ + t • P.κ) x : ℝ) : EReal) := by
  have hst := P.add_smul_kappa_mem_strictDualCone hφ ht
  let α : ℝ := ⨆ x : EuclideanSpace ℂ n, P.lagrangian (φ + t • P.κ) x
  have hfeas : (α, φ + t • P.κ) ∈ P.schurDualFeasible :=
    (P.mem_schurDualFeasible_iff_iSup_lagrangian_of_strictDualCone hst α).mpr le_rfl
  rw [schurDualVal_def]
  exact iInf₂_le_of_le (α, φ + t • P.κ) hfeas le_rfl

private lemma ereal_le_of_forall_pos_le_add {a : EReal} {r M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t : ℝ, 0 < t → a ≤ ((r + t * M : ℝ) : EReal)) :
    a ≤ (r : EReal) := by
  by_contra! hgt
  cases a using EReal.rec with
  | bot => exact absurd hgt (not_lt_of_ge bot_le)
  | top => exact absurd (h 1 zero_lt_one) (not_le_of_gt (EReal.coe_lt_top _))
  | coe s =>
    have hrs : r < s := EReal.coe_lt_coe_iff.mp hgt
    let t : ℝ := (s - r) / (2 * (M + 1))
    have ht : 0 < t := div_pos (sub_pos.mpr hrs) (by positivity)
    have hle := EReal.coe_le_coe_iff.mp (h t ht)
    have htm : t * M < s - r := by
      calc
        t * M ≤ t * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.le
        _ = (s - r) / 2 := by
          have hden : M + 1 ≠ 0 := by positivity
          dsimp [t]; field_simp
        _ < s - r := half_lt_self (sub_pos.mpr hrs)
    linarith

private lemma schurDualVal_le_dualFun {φ : J → ℝ} (hφ : φ ∈ P.dualCone) :
    P.schurDualVal ≤ (P.dualFun φ : EReal) := by
  classical
  obtain ⟨xM, hxM_mem, hxM_max⟩ := P.isCompact_kappaSet.exists_isMaxOn P.kappaSet_nonempty
    P.kappaQuad.continuous_eval.continuousOn
  let M : ℝ := P.kappaQuad.eval xM
  have hM_nonneg : 0 ≤ M := (P.mem_kappaSet_iff xM).mp hxM_mem
  have hM_bound : ∀ x ∈ P.kappaSet, P.kappaQuad.eval x ≤ M := fun x hx ↦ hxM_max hx
  refine ereal_le_of_forall_pos_le_add hM_nonneg fun t₀ ht₀ ↦ ?_
  have hst₀ := P.add_smul_kappa_mem_strictDualCone hφ ht₀
  let ψ₀ := P.obj + P.compositeQuad (φ + t₀ • P.κ)
  have hA₀ : ψ₀.A.PosDef := ((P.mem_strictDualCone_iff (φ + t₀ • P.κ)).mp hst₀).2
  obtain ⟨R₁, hR₁⟩ := P.isCompact_kappaSet.isBounded.exists_norm_le
  let q_sub : ComplexQuad n := ⟨ψ₀.s, ψ₀.A, ψ₀.isHermitian, ψ₀.c - ψ₀.eval xM⟩
  have hsub_comp : IsCompact q_sub.feasibleSet :=
    ComplexQuad.isCompact_feasibleSet_of_posDef hA₀
  obtain ⟨R₂, hR₂⟩ := hsub_comp.isBounded.exists_norm_le
  let R : ℝ := max R₁ (max R₂ 0)
  let B : Set (EuclideanSpace ℂ n) := Metric.closedBall (0 : EuclideanSpace ℂ n) R
  have hxM_B : xM ∈ B := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR₁ xM hxM_mem).trans (le_max_left _ _)
  have hB_ne : B.Nonempty := ⟨xM, hxM_B⟩
  have hB_conv : Convex ℝ B := convex_closedBall 0 R
  have hB_comp : IsCompact B := isCompact_closedBall 0 R
  let L : ℝ → EuclideanSpace ℂ n → ℝ := fun t x ↦ P.lagrangian (φ + t • P.κ) x
  have hL_eq (t : ℝ) (x : EuclideanSpace ℂ n) :
      L t x = P.lagrangian φ x + t * P.kappaQuad.eval x := by
    simp only [L, P.lagrangian_eq_eval, P.compositeQuad_add, P.compositeQuad_smul,
      ComplexQuad.eval_add, ComplexQuad.eval_smul, ← P.kappaQuad_def]
    ring
  have hL_cont_t : ∀ x ∈ B, ContinuousOn (fun t ↦ L t x) (Set.Ici t₀) := fun x _ ↦ by
    have heq : (fun t ↦ L t x) = fun t ↦ P.lagrangian φ x + t * P.kappaQuad.eval x :=
      funext fun t ↦ hL_eq t x
    rw [heq]
    exact (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
  have hL_conv_t : ∀ x ∈ B, ConvexOn ℝ (Set.Ici t₀) (fun t ↦ L t x) := fun x _ ↦ by
    have heq : (fun t ↦ L t x) = fun t ↦ P.lagrangian φ x + t * P.kappaQuad.eval x :=
      funext fun t ↦ hL_eq t x
    rw [heq]
    exact (convexOn_const _ (convex_Ici t₀)).add
      (((LinearMap.mul ℝ ℝ).flip (P.kappaQuad.eval x)).convexOn (convex_Ici t₀))
  have hL_cont_x : ∀ t ∈ Set.Ici t₀, ContinuousOn (fun x ↦ L t x) B := fun t _ ↦ by
    have hcont : Continuous (fun x ↦ L t x) :=
      P.continuous_lagrangian.comp (continuous_const.prodMk continuous_id)
    exact hcont.continuousOn
  have hL_conc_x : ∀ t ∈ Set.Ici t₀, ConcaveOn ℝ B (fun x ↦ L t x) := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
    have hmem_dual :=
      P.strictDualCone_subset_dualCone (P.add_smul_kappa_mem_strictDualCone hφ ht_pos)
    exact (P.concaveOn_lagrangian hmem_dual).subset (Set.subset_univ _) hB_conv
  have hsion :
      (⨆ x ∈ B, ⨅ t ∈ Set.Ici t₀, (L t x : EReal)) =
        ⨅ t ∈ Set.Ici t₀, ⨆ x ∈ B, (L t x : EReal) :=
    _root_.Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn hB_ne hB_conv hB_comp
      (fun x hx ↦ hL_cont_t x hx) (fun x hx ↦ hL_conv_t x hx)
      (fun t ht ↦ hL_cont_x t ht) (fun t ht ↦ hL_conc_x t ht)
  have hstep1 : P.schurDualVal ≤ ⨅ t ∈ Set.Ici t₀, ⨆ x ∈ B, (L t x : EReal) := by
    refine le_iInf₂ fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
    have hle_sup := P.schurDualVal_le_add_kappa_iSup hφ ht_pos
    obtain ⟨xB, hxB_mem, hxB_max⟩ := hB_comp.exists_isMaxOn hB_ne (hL_cont_x t ht)
    have hψ₀_eq (y : EuclideanSpace ℂ n) : ψ₀.eval y = L t₀ y :=
      (P.lagrangian_eq_eval (φ + t₀ • P.κ) y).symm
    have hL_le_B (x : EuclideanSpace ℂ n) : L t x ≤ L t xB := by
      by_cases hxB : x ∈ B
      · exact hxB_max hxB
      · have hnorm_gt : R < ‖x‖ := by
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxB
          exact hxB
        have hx_not_kappa : x ∉ P.kappaSet := by
          intro hxk
          have h1 : ‖x‖ ≤ R := (hR₁ x hxk).trans (le_max_left _ _)
          linarith
        have hkap_neg : P.kappaQuad.eval x < 0 := by
          rwa [P.mem_kappaSet_iff x, not_le] at hx_not_kappa
        have hx_not_sub : x ∉ q_sub.feasibleSet := by
          intro hxs
          have h2 : ‖x‖ ≤ R :=
            (hR₂ x hxs).trans ((le_max_left _ _).trans (le_max_right _ _))
          linarith
        have hψ_lt : ψ₀.eval x < ψ₀.eval xM := by
          have hns : ¬ 0 ≤ q_sub.eval x := by
            simpa [ComplexQuad.feasibleSet_def] using hx_not_sub
          rw [ComplexQuad.eval_def] at hns
          change ¬ 0 ≤ 2 * (star ψ₀.s.ofLp ⬝ᵥ x.ofLp).re -
            (star x.ofLp ⬝ᵥ ψ₀.A *ᵥ x.ofLp).re + (ψ₀.c - ψ₀.eval xM) at hns
          rw [ComplexQuad.eval_def]
          linarith
        have hLt_x : L t x ≤ ψ₀.eval x := by
          have hdiff : L t x = ψ₀.eval x + (t - t₀) * P.kappaQuad.eval x := by
            rw [hψ₀_eq x, hL_eq t x, hL_eq t₀ x]
            ring
          nlinarith [sub_nonneg.mpr ht]
        have hLt_xM : ψ₀.eval xM ≤ L t xM := by
          have hdiff : L t xM = ψ₀.eval xM + (t - t₀) * P.kappaQuad.eval xM := by
            rw [hψ₀_eq xM, hL_eq t xM, hL_eq t₀ xM]
            ring
          nlinarith [sub_nonneg.mpr ht]
        exact (hLt_x.trans hψ_lt.le).trans (hLt_xM.trans (hxB_max hxM_B))
    have hsup_le : (⨆ x : EuclideanSpace ℂ n, L t x) ≤ L t xB := ciSup_le hL_le_B
    exact hle_sup.trans
      ((EReal.coe_le_coe_iff.mpr hsup_le).trans (le_iSup₂_of_le xB hxB_mem le_rfl))
  have hstep2 : (⨆ x ∈ B, ⨅ t ∈ Set.Ici t₀, (L t x : EReal)) ≤
      ((P.dualFun φ + t₀ * M : ℝ) : EReal) := by
    refine iSup₂_le fun x _ ↦ ?_
    by_cases hxk : x ∈ P.kappaSet
    · refine iInf₂_le_of_le t₀ le_rfl (EReal.coe_le_coe_iff.mpr ?_)
      rw [hL_eq t₀ x]
      exact add_le_add (P.le_dualFun φ hxk) (mul_le_mul_of_nonneg_left (hM_bound x hxk) ht₀.le)
    · have hkap_neg : P.kappaQuad.eval x < 0 := by
        rwa [P.mem_kappaSet_iff x, not_le] at hxk
      have hpos_neg : 0 < -P.kappaQuad.eval x := neg_pos.mpr hkap_neg
      let t₁ : ℝ := max t₀ ((P.lagrangian φ x - (P.dualFun φ + t₀ * M)) / (-P.kappaQuad.eval x))
      refine iInf₂_le_of_le t₁ (le_max_left _ _) (EReal.coe_le_coe_iff.mpr ?_)
      have hmul : P.lagrangian φ x - (P.dualFun φ + t₀ * M) ≤ t₁ * (-P.kappaQuad.eval x) :=
        (div_le_iff₀ hpos_neg).mp (le_max_right _ _)
      rw [hL_eq t₁ x]
      linarith
  exact hstep1.trans (hsion.symm.le.trans hstep2)

/-- Equality between the Lagrangian dual optimal value `P.dualVal` and the Schur-complement LMI
dual value `P.schurDualVal`. -/
theorem dualVal_eq_schurDualVal : P.dualVal = P.schurDualVal := by
  refine le_antisymm P.dualVal_le_schurDualVal ?_
  rw [dualVal_def]
  exact le_iInf₂ fun φ hφ ↦ P.schurDualVal_le_dualFun hφ

end SchurDual

/-! ### Hermitian SDP relaxation and Slater strong duality -/

section SDPRelaxation

variable {J n : Type*} [Fintype J] [Fintype n] (P : CompactQCQP J n)

/-- Feasible set of the Hermitian SDP relaxation: positive semidefinite matrices `B` satisfying
`0 ≤ Matrix.hermTraceInner (homogMatrix (P.con j)) B` for all `j` and
`B (Sum.inr ()) (Sum.inr ()) = 1`. -/
def sdpFeasible : Set (Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) :=
  {B | B.PosSemidef ∧
    (∀ j, 0 ≤ Matrix.hermTraceInner (homogMatrix (P.con j)) B) ∧
    B (Sum.inr ()) (Sum.inr ()) = 1}

lemma sdpFeasible_def :
    P.sdpFeasible = {B | B.PosSemidef ∧
      (∀ j, 0 ≤ Matrix.hermTraceInner (homogMatrix (P.con j)) B) ∧
      B (Sum.inr ()) (Sum.inr ()) = 1} := rfl

@[simp, grind =]
lemma mem_sdpFeasible_iff (B : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ) :
    B ∈ P.sdpFeasible ↔ B.PosSemidef ∧
      (∀ j, 0 ≤ Matrix.hermTraceInner (homogMatrix (P.con j)) B) ∧
      B (Sum.inr ()) (Sum.inr ()) = 1 := .rfl

/-- Optimal value in `EReal` of the Hermitian SDP relaxation. -/
def sdpVal : EReal :=
  ⨆ B ∈ P.sdpFeasible, (Matrix.hermTraceInner (homogMatrix P.obj) B : EReal)

lemma sdpVal_def :
    P.sdpVal = ⨆ B ∈ P.sdpFeasible, (Matrix.hermTraceInner (homogMatrix P.obj) B : EReal) :=
  rfl

/-- Canonical `HermitianSDP (Option J) ((n ⊕ Unit) ⊕ J)` representing the SDP relaxation of `P`,
encoding the inequality constraints `0 ≤ Matrix.hermTraceInner (homogMatrix (P.con j)) B` via
diagonal slack variables on the `J` block. -/
def toHermitianSDP : HermitianSDP (Option J) ((n ⊕ Unit) ⊕ J) where
  cost := Matrix.fromBlocks (-homogMatrix P.obj) 0 0 0
  constraint
    | none => Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix n n ℂ) 0 0 1) 0 0 0
    | some j => Matrix.fromBlocks (homogMatrix (P.con j)) 0 0
        (by classical exact Matrix.of fun k l ↦ if k = j ∧ l = j then (-1 : ℂ) else 0)
  rhs
    | none => 1
    | some _ => 0

lemma toHermitianSDP_cost :
    P.toHermitianSDP.cost = Matrix.fromBlocks (-homogMatrix P.obj) 0 0 0 := rfl

lemma toHermitianSDP_constraint_none :
    P.toHermitianSDP.constraint none =
      Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix n n ℂ) 0 0 1) 0 0 0 := rfl

lemma toHermitianSDP_constraint_some (j : J) :
    P.toHermitianSDP.constraint (some j) =
      Matrix.fromBlocks (homogMatrix (P.con j)) 0 0
        (by classical exact Matrix.of fun k l ↦ if k = j ∧ l = j then (-1 : ℂ) else 0) :=
  rfl

lemma toHermitianSDP_rhs_none : P.toHermitianSDP.rhs none = 1 := rfl

lemma toHermitianSDP_rhs_some (j : J) : P.toHermitianSDP.rhs (some j) = 0 := rfl

private lemma toHermitianSDP_constraint_some_inr_inr_self (j : J) :
    P.toHermitianSDP.constraint (some j) (Sum.inr j) (Sum.inr j) = -1 := by
  rw [toHermitianSDP_constraint_some]
  simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply, and_self, ite_true]

private lemma toHermitianSDP_constraint_some_inr_inr_ne {j k l : J} (h : k ≠ j ∨ l ≠ j) :
    P.toHermitianSDP.constraint (some j) (Sum.inr k) (Sum.inr l) = 0 := by
  rw [toHermitianSDP_constraint_some]
  simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
  split_ifs with hkl
  · exact absurd hkl (fun ⟨hk, hl⟩ ↦ h.elim (fun h' ↦ h' hk) (fun h' ↦ h' hl))
  · rfl

/-- All cost and constraint matrices of `P.toHermitianSDP` are Hermitian. -/
theorem isHermitian_toHermitianSDP : P.toHermitianSDP.IsHermitian := by
  classical
  rw [HermitianSDP.isHermitian_iff]
  refine ⟨?_, ?_⟩
  · rw [toHermitianSDP_cost, Matrix.isHermitian_fromBlocks_iff]
    exact ⟨(isHermitian_homogMatrix P.obj).neg, by simp, by simp, Matrix.isHermitian_zero⟩
  · intro l
    cases l with
    | none =>
      rw [toHermitianSDP_constraint_none, Matrix.isHermitian_fromBlocks_iff]
      refine ⟨Matrix.isHermitian_fromBlocks_iff.mpr
        ⟨Matrix.isHermitian_zero, by simp, by simp, Matrix.isHermitian_one⟩,
        by simp, by simp, Matrix.isHermitian_zero⟩
    | some j =>
      rw [Matrix.IsHermitian]
      ext (a | k) (b | l)
      · have hh := isHermitian_homogMatrix (P.con j)
        simpa [toHermitianSDP_constraint_some] using congrFun (congrFun hh a) b
      · simp [toHermitianSDP_constraint_some]
      · simp [toHermitianSDP_constraint_some]
      · rw [Matrix.conjTranspose_apply]
        by_cases hk : k = j
        · by_cases hl : l = j
          · subst hk hl
            rw [P.toHermitianSDP_constraint_some_inr_inr_self]
            simp
          · rw [P.toHermitianSDP_constraint_some_inr_inr_ne (Or.inr hl),
              P.toHermitianSDP_constraint_some_inr_inr_ne (Or.inl hl), star_zero]
        · rw [P.toHermitianSDP_constraint_some_inr_inr_ne (Or.inl hk),
            P.toHermitianSDP_constraint_some_inr_inr_ne (Or.inr hk), star_zero]

private lemma hermTraceInner_constraint_none (X : Matrix ((n ⊕ Unit) ⊕ J) ((n ⊕ Unit) ⊕ J) ℂ) :
    Matrix.hermTraceInner (P.toHermitianSDP.constraint none) X =
      (X (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ()))).re := by
  rw [Matrix.hermTraceInner_def, toHermitianSDP_constraint_none]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, Matrix.one_apply]
  simp [Finset.univ_unique]

private lemma hermTraceInner_constraint_some (j : J)
    (X : Matrix ((n ⊕ Unit) ⊕ J) ((n ⊕ Unit) ⊕ J) ℂ) :
    Matrix.hermTraceInner (P.toHermitianSDP.constraint (some j)) X =
      Matrix.hermTraceInner (homogMatrix (P.con j)) (X.submatrix Sum.inl Sum.inl) -
        (X (Sum.inr j) (Sum.inr j)).re := by
  rw [Matrix.hermTraceInner_def, Matrix.hermTraceInner_def]
  have htr : (P.toHermitianSDP.constraint (some j) * X).trace =
      (homogMatrix (P.con j) * X.submatrix Sum.inl Sum.inl).trace -
        X (Sum.inr j) (Sum.inr j) := by
    have h11 (a b : n ⊕ Unit) :
        P.toHermitianSDP.constraint (some j) (Sum.inl a) (Sum.inl b) =
          homogMatrix (P.con j) a b := by
      simp [toHermitianSDP_constraint_some]
    have h12 (a : n ⊕ Unit) (k : J) :
        P.toHermitianSDP.constraint (some j) (Sum.inl a) (Sum.inr k) = 0 := by
      simp [toHermitianSDP_constraint_some]
    have h21 (k : J) (b : n ⊕ Unit) :
        P.toHermitianSDP.constraint (some j) (Sum.inr k) (Sum.inl b) = 0 := by
      simp [toHermitianSDP_constraint_some]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      h11, h12, h21, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Matrix.submatrix_apply]
    have hj : (∑ x : J, ∑ x_1 : J,
        P.toHermitianSDP.constraint (some j) (Sum.inr x) (Sum.inr x_1) *
          X (Sum.inr x_1) (Sum.inr x)) = -X (Sum.inr j) (Sum.inr j) := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single j]
        · rw [P.toHermitianSDP_constraint_some_inr_inr_self, neg_one_mul]
        · intro k _ hkj
          rw [P.toHermitianSDP_constraint_some_inr_inr_ne (Or.inr hkj), zero_mul]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro k _ hkj
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [P.toHermitianSDP_constraint_some_inr_inr_ne (Or.inl hkj), zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hj, sub_eq_add_neg]
  rw [htr, Complex.sub_re]

private lemma primalObjective_toHermitianSDP (X : Matrix ((n ⊕ Unit) ⊕ J) ((n ⊕ Unit) ⊕ J) ℂ) :
    P.toHermitianSDP.primalObjective X =
      -Matrix.hermTraceInner (homogMatrix P.obj) (X.submatrix Sum.inl Sum.inl) := by
  rw [HermitianSDP.primalObjective_def, Matrix.hermTraceInner_def, Matrix.hermTraceInner_def,
    toHermitianSDP_cost]
  have htr : ((Matrix.fromBlocks (-homogMatrix P.obj) 0 0 (0 : Matrix J J ℂ) * X).trace) =
      -(homogMatrix P.obj * X.submatrix Sum.inl Sum.inl).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.neg_apply, Matrix.submatrix_apply, neg_mul, ← neg_add, Finset.sum_neg_distrib]
  rw [htr, Complex.neg_re]

private lemma dualObjective_toHermitianSDP (y : Option J → ℝ) :
    P.toHermitianSDP.dualObjective y = y none := by
  rw [HermitianSDP.dualObjective_def, Fintype.sum_option, toHermitianSDP_rhs_none]
  simp [toHermitianSDP_rhs_some]

private lemma dualSlack_toHermitianSDP [DecidableEq J] (y : Option J → ℝ) :
    P.toHermitianSDP.dualSlack y =
      Matrix.fromBlocks (-P.schurDualMatrix (fun j ↦ y (some j)) (-y none)) 0 0
        (Matrix.diagonal fun j ↦ (y (some j) : ℂ)) := by
  rw [HermitianSDP.dualSlack_def, Fintype.sum_option, toHermitianSDP_cost,
    toHermitianSDP_constraint_none]
  ext (a | k) (b | l)
  · simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul, Matrix.fromBlocks_apply₁₁, Matrix.neg_apply, schurDualMatrix_def,
      toHermitianSDP_constraint_some, homogMatrix_add, P.compositeQuad_def, homogMatrix_sum,
      homogMatrix_smul]
    (cases a <;> cases b <;> simp); all_goals ring
  · simp [toHermitianSDP_constraint_some, Matrix.sum_apply]
  · simp [toHermitianSDP_constraint_some, Matrix.sum_apply]
  · have hnone' : (Matrix.fromBlocks (Matrix.fromBlocks (0 : Matrix n n ℂ) 0 0
        (1 : Matrix Unit Unit ℂ)) 0 0 (0 : Matrix J J ℂ)) (Sum.inr k) (Sum.inr l) = 0 := rfl
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, hnone', mul_zero,
      zero_add, zero_sub, Matrix.diagonal_apply]
    by_cases hkl : k = l
    · subst hkl
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single k]
      · rw [P.toHermitianSDP_constraint_some_inr_inr_self]
        ring
      · intro j _ hjk
        rw [P.toHermitianSDP_constraint_some_inr_inr_ne (Or.inl hjk.symm), mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkl, Finset.sum_eq_zero]
      · simp
      · intro j _
        by_cases hkj : k = j
        · have hlj : l ≠ j := fun h ↦ hkl (hkj.trans h.symm)
          rw [P.toHermitianSDP_constraint_some_inr_inr_ne (Or.inr hlj), mul_zero]
        · rw [P.toHermitianSDP_constraint_some_inr_inr_ne (Or.inl hkj), mul_zero]

private lemma posSemidef_fromBlocks_zero_iff {m k : Type*} [Finite m] [Finite k]
    {A : Matrix m m ℂ} {D : Matrix k k ℂ} :
    (Matrix.fromBlocks A 0 0 D).PosSemidef ↔ A.PosSemidef ∧ D.PosSemidef := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite k
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hA, hD⟩ ↦
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_⟩
  · convert h.submatrix Sum.inl
    ext i j; simp
  · convert h.submatrix Sum.inr
    ext i j; simp
  · exact Matrix.isHermitian_fromBlocks_iff.mpr ⟨hA.isHermitian, by simp, by simp, hD.isHermitian⟩
  · have hsum :
        star z ⬝ᵥ (Matrix.fromBlocks A 0 0 D) *ᵥ z =
          star (z ∘ Sum.inl) ⬝ᵥ A *ᵥ (z ∘ Sum.inl) +
            star (z ∘ Sum.inr) ⬝ᵥ D *ᵥ (z ∘ Sum.inr) := by
      simp only [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block, Matrix.zero_mulVec, add_zero,
        zero_add]
      rfl
    rw [hsum]
    exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

private lemma posDef_fromBlocks_zero_of {m k : Type*} [Finite m] [Finite k]
    {A : Matrix m m ℂ} {D : Matrix k k ℂ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite k
  have hswap : Matrix.fromBlocks A (0 : Matrix m k ℂ) 0 D =
      Matrix.fromBlocks A (0 : Matrix m k ℂ) (0 : Matrix m k ℂ)ᴴ D := by simp
  rw [hswap, Matrix.posDef_fromBlocks_iff_schur₁₁ hA]
  simpa using hD

private lemma exists_primalFeasible_toHermitianSDP :
    ∃ X₀ : Matrix ((n ⊕ Unit) ⊕ J) ((n ⊕ Unit) ⊕ J) ℂ, P.toHermitianSDP.IsPrimalFeasible X₀ := by
  classical
  obtain ⟨x₀, hx₀⟩ := P.feasibleSet_nonempty
  let xh₀ : EuclideanSpace ℂ (n ⊕ Unit) := WithLp.toLp 2 (Sum.elim ((1 : ℂ) • x₀.ofLp) (fun _ ↦ 1))
  let B₀ : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ := (Matrix.HermFrobenius.outerSelf xh₀).toMatrix
  have hB₀_psd : B₀.PosSemidef := Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf xh₀
  have hB₀_con : ∀ j, 0 ≤ Matrix.hermTraceInner (homogMatrix (P.con j)) B₀ := fun j ↦ by
    rw [hermTraceInner_homogMatrix_outerSelf (P.con j) x₀ norm_one]
    exact (P.mem_feasibleSet_iff x₀).mp hx₀ j
  have hB₀_unit : B₀ (Sum.inr ()) (Sum.inr ()) = 1 := by
    simp [B₀, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply, xh₀]
  let X₀ : Matrix ((n ⊕ Unit) ⊕ J) ((n ⊕ Unit) ⊕ J) ℂ :=
    Matrix.fromBlocks B₀ 0 0 (Matrix.diagonal fun j ↦
      (Matrix.hermTraceInner (homogMatrix (P.con j)) B₀ : ℂ))
  refine ⟨X₀, (HermitianSDP.isPrimalFeasible_iff).mpr ⟨?_, ?_⟩⟩
  · rw [posSemidef_fromBlocks_zero_iff]
    refine ⟨hB₀_psd, Matrix.PosSemidef.diagonal fun j ↦ ?_⟩
    exact RCLike.nonneg_iff.mpr ⟨hB₀_con j, by simp⟩
  · intro l
    cases l with
    | none =>
      rw [hermTraceInner_constraint_none, toHermitianSDP_rhs_none]
      simp [X₀, hB₀_unit]
    | some j =>
      rw [hermTraceInner_constraint_some, toHermitianSDP_rhs_some]
      have hsub : X₀.submatrix Sum.inl Sum.inl = B₀ := by
        ext a b; simp [X₀]
      rw [hsub]
      simp [X₀]

private lemma exists_strictlyDualFeasible_toHermitianSDP :
    ∃ y₀ : Option J → ℝ, P.toHermitianSDP.IsStrictlyDualFeasible y₀ := by
  classical
  let ones : J → ℝ := fun _ ↦ 1
  let P' : CompactQCQP J n :=
    { obj := P.obj + P.compositeQuad ones
      con := P.con
      κ := P.κ
      κ_nonneg := P.κ_nonneg
      feasible_nonempty := P.feasible_nonempty
      compact_kappa := P.compact_kappa }
  obtain ⟨φ₁, hφ₁⟩ := P'.strictDualCone_nonempty
  have hφ₁_mem := (P'.mem_strictDualCone_iff φ₁).mp hφ₁
  let φ₀ : J → ℝ := ones + φ₁
  have hφ₀_pos : ∀ j, 0 < φ₀ j := fun j ↦ by
    have h1 := hφ₁_mem.1 j
    change 0 < 1 + φ₁ j
    linarith
  have hA₀_posDef : (P.obj.A + (P.compositeQuad φ₀).A).PosDef := by
    have heq : P.obj.A + (P.compositeQuad φ₀).A = P'.obj.A + (P'.compositeQuad φ₁).A := by
      change P.obj.A + (P.compositeQuad (ones + φ₁)).A =
        (P.obj + P.compositeQuad ones).A + (P.compositeQuad φ₁).A
      rw [P.compositeQuad_add, ComplexQuad.A_add, ComplexQuad.A_add, add_assoc]
    rw [heq]
    exact hφ₁_mem.2
  have hφ₀_strict : φ₀ ∈ P.strictDualCone :=
    (P.mem_strictDualCone_iff φ₀).mpr ⟨fun j ↦ (hφ₀_pos j).le, hA₀_posDef⟩
  let ψ₀ := P.obj + P.compositeQuad φ₀
  let α₀ : ℝ := (star ψ₀.s.ofLp ⬝ᵥ ψ₀.A⁻¹ *ᵥ ψ₀.s.ofLp).re + ψ₀.c + 1
  let y₀ : Option J → ℝ
    | none => -α₀
    | some j => φ₀ j
  refine ⟨y₀, (HermitianSDP.isStrictlyDualFeasible_iff).mpr ?_⟩
  rw [dualSlack_toHermitianSDP]
  have hφ_eq : (fun j ↦ y₀ (some j)) = φ₀ := rfl
  have hα_eq : -y₀ none = α₀ := by simp [y₀]
  have h11 : (-P.schurDualMatrix (fun j ↦ y₀ (some j)) (-y₀ none)).PosDef := by
    rw [hφ_eq, hα_eq, P.neg_schurDualMatrix_posDef_iff hφ₀_strict α₀]
    dsimp [α₀, ψ₀]
    linarith
  have h22 : (Matrix.diagonal fun j ↦ (y₀ (some j) : ℂ)).PosDef := by
    dsimp only [y₀]
    refine Matrix.PosDef.diagonal fun j ↦ ?_
    exact RCLike.pos_iff.mpr ⟨hφ₀_pos j, by simp⟩
  exact posDef_fromBlocks_zero_of h11 h22

/-- Equivalence between the primal optimal value of `P.toHermitianSDP` and `-P.sdpVal`. -/
theorem primalOptVal_toHermitianSDP_eq_neg_sdpVal :
    P.toHermitianSDP.primalOptVal = -P.sdpVal := by
  classical
  rw [HermitianSDP.primalOptVal_def, sdpVal_def]
  refine le_antisymm ?_ ?_
  · rw [← EReal.neg_le_neg_iff, neg_neg]
    refine iSup₂_le fun B hB ↦ ?_
    let X : Matrix ((n ⊕ Unit) ⊕ J) ((n ⊕ Unit) ⊕ J) ℂ :=
      Matrix.fromBlocks B 0 0 (Matrix.diagonal fun j ↦
        (Matrix.hermTraceInner (homogMatrix (P.con j)) B : ℂ))
    have hX_feas : P.toHermitianSDP.IsPrimalFeasible X := by
      refine (HermitianSDP.isPrimalFeasible_iff).mpr ⟨?_, ?_⟩
      · rw [posSemidef_fromBlocks_zero_iff]
        refine ⟨hB.1, Matrix.PosSemidef.diagonal fun j ↦ ?_⟩
        exact RCLike.nonneg_iff.mpr ⟨hB.2.1 j, by simp⟩
      · intro l
        cases l with
        | none =>
          rw [hermTraceInner_constraint_none, toHermitianSDP_rhs_none]
          simp [X, hB.2.2]
        | some j =>
          rw [hermTraceInner_constraint_some, toHermitianSDP_rhs_some]
          have hsub : X.submatrix Sum.inl Sum.inl = B := by ext a b; simp [X]
          rw [hsub]
          simp [X]
    have hobj : P.toHermitianSDP.primalObjective X =
        -Matrix.hermTraceInner (homogMatrix P.obj) B := by
      rw [primalObjective_toHermitianSDP]
      have hsub : X.submatrix Sum.inl Sum.inl = B := by ext a b; simp [X]
      rw [hsub]
    have hsInf : sInf ((fun r : ℝ ↦ (r : EReal)) '' P.toHermitianSDP.primalObjectiveSet) ≤
        (P.toHermitianSDP.primalObjective X : EReal) :=
      sInf_le ⟨P.toHermitianSDP.primalObjective X, ⟨X, hX_feas, rfl⟩, rfl⟩
    rw [hobj] at hsInf
    rw [← EReal.neg_le_neg_iff]
    simpa using hsInf
  · refine le_sInf ?_
    rintro _ ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    have hX_psd := ((HermitianSDP.isPrimalFeasible_iff).mp hX).1
    have hX_con := ((HermitianSDP.isPrimalFeasible_iff).mp hX).2
    let B : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ := X.submatrix Sum.inl Sum.inl
    have hB_psd : B.PosSemidef := hX_psd.submatrix Sum.inl
    have hB_unit : B (Sum.inr ()) (Sum.inr ()) = 1 := by
      have hnone := hX_con none
      rw [hermTraceInner_constraint_none, toHermitianSDP_rhs_none] at hnone
      have him : (X (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ()))).im = 0 :=
        (RCLike.nonneg_iff.mp (hX_psd.diag_nonneg (i := Sum.inl (Sum.inr ())))).2
      exact Complex.ext hnone him
    have hB_con : ∀ j, 0 ≤ Matrix.hermTraceInner (homogMatrix (P.con j)) B := fun j ↦ by
      have hsome := hX_con (some j)
      rw [hermTraceInner_constraint_some, toHermitianSDP_rhs_some] at hsome
      have hj_nonneg : 0 ≤ (X (Sum.inr j) (Sum.inr j)).re :=
        (RCLike.nonneg_iff.mp (hX_psd.diag_nonneg (i := Sum.inr j))).1
      linarith
    have hB_mem : B ∈ P.sdpFeasible := (P.mem_sdpFeasible_iff B).mpr ⟨hB_psd, hB_con, hB_unit⟩
    have hle : (Matrix.hermTraceInner (homogMatrix P.obj) B : EReal) ≤
        ⨆ B' ∈ P.sdpFeasible, (Matrix.hermTraceInner (homogMatrix P.obj) B' : EReal) :=
      le_iSup₂_of_le B hB_mem le_rfl
    rw [primalObjective_toHermitianSDP, ← EReal.neg_le_neg_iff, neg_neg]
    simpa using hle

/-- Characterization of dual feasibility for `P.toHermitianSDP` via `P.schurDualFeasible`
(involution returning from the SDP relaxation to the Schur-complement LMI dual). -/
theorem isDualFeasible_toHermitianSDP_iff (y : Option J → ℝ) :
    P.toHermitianSDP.IsDualFeasible y ↔
      (-y none, fun j ↦ y (some j)) ∈ P.schurDualFeasible := by
  classical
  rw [HermitianSDP.isDualFeasible_iff, dualSlack_toHermitianSDP, posSemidef_fromBlocks_zero_iff,
    mem_schurDualFeasible_iff]
  refine ⟨fun ⟨hschur, hdiag⟩ ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨hnonneg, hle⟩ ↦ ⟨?_, ?_⟩⟩
  · simpa using (RCLike.nonneg_iff.mp (hdiag.diag_nonneg (i := j))).1
  · rwa [Matrix.le_iff, zero_sub]
  · rwa [Matrix.le_iff, zero_sub] at hle
  · exact Matrix.PosSemidef.diagonal fun j ↦ RCLike.nonneg_iff.mpr ⟨hnonneg j, by simp⟩

/-- Equivalence between the dual optimal value of `P.toHermitianSDP` and `-P.schurDualVal`,
formalizing the SDP-to-Schur-LMI duality involution. -/
theorem dualOptVal_toHermitianSDP_eq_neg_schurDualVal :
    P.toHermitianSDP.dualOptVal = -P.schurDualVal := by
  classical
  rw [HermitianSDP.dualOptVal_def, schurDualVal_def]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hfeas : (-y none, fun j ↦ y (some j)) ∈ P.schurDualFeasible :=
      (P.isDualFeasible_toHermitianSDP_iff y).mp hy
    have hle : ⨅ p ∈ P.schurDualFeasible, (p.1 : EReal) ≤ (-y none : EReal) :=
      iInf₂_le_of_le (-y none, fun j ↦ y (some j)) hfeas le_rfl
    rw [dualObjective_toHermitianSDP, ← EReal.neg_le_neg_iff, neg_neg]
    simpa using hle
  · rw [← EReal.neg_le_neg_iff, neg_neg]
    refine le_iInf₂ fun p hp ↦ ?_
    rcases p with ⟨α, φ⟩
    let y : Option J → ℝ
      | none => -α
      | some j => φ j
    have hy_feas : P.toHermitianSDP.IsDualFeasible y :=
      (P.isDualFeasible_toHermitianSDP_iff y).mpr (by simpa [y] using hp)
    have hsup : (P.toHermitianSDP.dualObjective y : EReal) ≤
        sSup ((fun r : ℝ ↦ (r : EReal)) '' P.toHermitianSDP.dualObjectiveSet) :=
      le_sSup ⟨P.toHermitianSDP.dualObjective y, ⟨y, hy_feas, rfl⟩, rfl⟩
    rw [dualObjective_toHermitianSDP] at hsup
    rw [← EReal.neg_le_neg_iff]
    simpa [y] using hsup

/-- Equivalence between the Hermitian SDP relaxation optimal value `P.sdpVal` and the
Schur-complement LMI dual optimal value `P.schurDualVal`, proved via Slater strong conic duality on
`P.toHermitianSDP`. -/
theorem sdpVal_eq_schurDualVal : P.sdpVal = P.schurDualVal := by
  obtain ⟨y₀, hy₀⟩ := P.exists_strictlyDualFeasible_toHermitianSDP
  have hslater :=
    HermitianSDP.dualOptVal_eq_primalOptVal_of_slater P.isHermitian_toHermitianSDP hy₀
  rw [P.dualOptVal_toHermitianSDP_eq_neg_schurDualVal,
    P.primalOptVal_toHermitianSDP_eq_neg_sdpVal] at hslater
  exact (neg_inj.mp hslater).symm

/-- Equivalence between the Hermitian SDP relaxation optimal value `P.sdpVal` and the Lagrangian
dual optimal value `P.dualVal`. -/
theorem sdpVal_eq_dualVal : P.sdpVal = P.dualVal :=
  P.sdpVal_eq_schurDualVal.trans P.dualVal_eq_schurDualVal.symm

/-- Primal attainment for the Hermitian SDP relaxation: there exists `B ∈ P.sdpFeasible` attaining
`P.sdpVal`. -/
theorem exists_isMax_sdpVal :
    ∃ B ∈ P.sdpFeasible, (Matrix.hermTraceInner (homogMatrix P.obj) B : EReal) = P.sdpVal := by
  obtain ⟨X₀, hX₀⟩ := P.exists_primalFeasible_toHermitianSDP
  obtain ⟨y₀, hy₀⟩ := P.exists_strictlyDualFeasible_toHermitianSDP
  have hfin : P.toHermitianSDP.dualOptVal < ⊤ := by
    have hle : P.toHermitianSDP.dualOptVal ≤ (P.toHermitianSDP.primalObjective X₀ : EReal) :=
      sSup_le <| by
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact EReal.coe_le_coe_iff.mpr (HermitianSDP.weak_duality hX₀ hy)
    exact lt_of_le_of_lt hle (EReal.coe_lt_top _)
  obtain ⟨X, hX_feas, _, hX_eq⟩ :=
    HermitianSDP.exists_primalOptimal_of_slater P.isHermitian_toHermitianSDP hy₀ hfin
  have hX_psd := ((HermitianSDP.isPrimalFeasible_iff).mp hX_feas).1
  have hX_con := ((HermitianSDP.isPrimalFeasible_iff).mp hX_feas).2
  let B : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ := X.submatrix Sum.inl Sum.inl
  have hB_psd : B.PosSemidef := hX_psd.submatrix Sum.inl
  have hB_unit : B (Sum.inr ()) (Sum.inr ()) = 1 := by
    have hnone := hX_con none
    rw [hermTraceInner_constraint_none, toHermitianSDP_rhs_none] at hnone
    have him : (X (Sum.inl (Sum.inr ())) (Sum.inl (Sum.inr ()))).im = 0 :=
      (RCLike.nonneg_iff.mp (hX_psd.diag_nonneg (i := Sum.inl (Sum.inr ())))).2
    exact Complex.ext hnone him
  have hB_con : ∀ j, 0 ≤ Matrix.hermTraceInner (homogMatrix (P.con j)) B := fun j ↦ by
    have hsome := hX_con (some j)
    rw [hermTraceInner_constraint_some, toHermitianSDP_rhs_some] at hsome
    have hj_nonneg : 0 ≤ (X (Sum.inr j) (Sum.inr j)).re :=
      (RCLike.nonneg_iff.mp (hX_psd.diag_nonneg (i := Sum.inr j))).1
    linarith
  refine ⟨B, (P.mem_sdpFeasible_iff B).mpr ⟨hB_psd, hB_con, hB_unit⟩, ?_⟩
  have hobj_eq : (P.toHermitianSDP.primalObjective X : EReal) = -P.sdpVal := by
    calc
      (P.toHermitianSDP.primalObjective X : EReal) = P.toHermitianSDP.dualOptVal := hX_eq
      _ = P.toHermitianSDP.primalOptVal :=
        HermitianSDP.dualOptVal_eq_primalOptVal_of_slater P.isHermitian_toHermitianSDP hy₀
      _ = -P.sdpVal := P.primalOptVal_toHermitianSDP_eq_neg_sdpVal
  rw [primalObjective_toHermitianSDP] at hobj_eq
  have hneg : -(Matrix.hermTraceInner (homogMatrix P.obj) B : EReal) = -P.sdpVal := by
    simpa using hobj_eq
  exact neg_inj.mp hneg

/-- Rank-one SDP optimality implies strong duality for `P`: if an SDP-feasible optimal matrix
`B ∈ P.sdpFeasible` has rank one (`B = Matrix.vecMulVec xh (star xh)`), then `P.IsStronglyDual`. -/
theorem isStronglyDual_of_rank_one_sdp {B : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ}
    (hB : B ∈ P.sdpFeasible)
    (hmax : (Matrix.hermTraceInner (homogMatrix P.obj) B : EReal) = P.sdpVal)
    {xh : n ⊕ Unit → ℂ} (hrank : B = Matrix.vecMulVec xh (star xh)) :
    P.IsStronglyDual := by
  have hB_mem := (P.mem_sdpFeasible_iff B).mp hB
  have hnsq : Complex.normSq (xh (Sum.inr ())) = 1 := by
    have hunit : B (Sum.inr ()) (Sum.inr ()) = 1 := hB_mem.2.2
    rw [hrank, Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj'] at hunit
    rw [Complex.normSq_eq_norm_sq]
    exact_mod_cast hunit
  have hcon : ∀ j, 0 ≤ Matrix.hermTraceInner (homogMatrix (P.con j))
      (Matrix.vecMulVec xh (star xh)) := fun j ↦ by
    rw [← hrank]
    exact hB_mem.2.1 j
  have hsdp_le_homog : P.sdpVal ≤ P.homogUnitPrimalVal := by
    rw [← hmax, hrank, homogUnitPrimalVal_def]
    exact le_iSup₂_of_le xh ⟨hcon, hnsq⟩ le_rfl
  have hsdp_le_primal : P.sdpVal ≤ P.primalVal :=
    hsdp_le_homog.trans P.homogUnitPrimalVal_eq_primalVal.le
  rw [P.isStronglyDual_iff]
  exact le_antisymm (P.sdpVal_eq_dualVal.symm.trans_le hsdp_le_primal) P.primalVal_le_dualVal

/-- Weak SDP relaxation bound: `P.primalVal ≤ P.sdpVal`. -/
theorem primalVal_le_sdpVal : P.primalVal ≤ P.sdpVal :=
  P.primalVal_le_dualVal.trans_eq P.sdpVal_eq_dualVal.symm

end SDPRelaxation

end CompactQCQP

end Optimization

end

end Papers.arxiv_2504_14083
