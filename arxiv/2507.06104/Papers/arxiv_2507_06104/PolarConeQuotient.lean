module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bruno, Gabriele Peluso, "Moduli
   space of spin connections on three-dimensional homogeneous spaces", arXiv:2507.06104 (v1),
   https://arxiv.org/abs/2507.06104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Real.Sign
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Polar
public import TauCeti.Analysis.Matrix.Spectrum
import Mathlib.Tactic.Group
import TauCeti.Analysis.InnerProductSpace.Polar.Finite
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.BlockSucc
/-!
# Polar Cone Quotient for $M(3, \mathbb{R}) / \mathrm{SO}(3)$
Formalizes the polar decomposition, rank-by-rank $\mathrm{SO}(3)$-orbit/stabilizer analysis, and
signed semidefinite cone quotient of $M(3, \mathbb{R}) / \mathrm{SO}(3)$ under standard Lean axioms.
## Main declarations
* `specialOrthogonalGroup_smul_matrix`, `continuousSMul_specialOrthogonalGroup_matrix`,
  `MatrixQuotientSO3`, `SignedConeQuotient`, `posSqrtMulSelf`, `polarConeQuotientEquiv`.
## Source correspondence
`arXiv:2507.06104v1`, Section 3 (`paper.tex`, lines 269–289).
## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2507_06104
open Matrix
open scoped MatrixOrder RealInnerProductSpace
private abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ
private abbrev O3 := Matrix.orthogonalGroup (Fin 3) ℝ
private abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ
/-! ### 1. Left $\mathrm{SO}(3)$-action on $M(3, \mathbb{R})$ -/
/-- The left action of $\mathrm{SO}(3)$ on $M(3, \mathbb{R})$ acts by left multiplication. -/
theorem specialOrthogonalGroup_smul_matrix (O : specialOrthogonalGroup (Fin 3) ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) : O • M = (O : Matrix (Fin 3) (Fin 3) ℝ) * M := by rfl
/-- Continuity of the left $\mathrm{SO}(3)$-action on $M(3, \mathbb{R})$. -/
theorem continuousSMul_specialOrthogonalGroup_matrix :
    ContinuousSMul (specialOrthogonalGroup (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ) := inferInstance
/-- The left $\mathrm{SO}(3)$-action on $M(3, \mathbb{R})$ is not free on nonzero matrices. -/
theorem exists_ne_one_smul_eq_self : ∃ (O : specialOrthogonalGroup (Fin 3) ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ), M ≠ 0 ∧ O ≠ 1 ∧ O • M = M := by
  let Omat : M3 := diagonal ![-1, -1, 1]; have hO : Omat ∈ SO3 := by
    rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨?_, by simp [Omat, det_diagonal, Fin.prod_univ_three]⟩
    rw [diagonal_transpose, diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨⟨Omat, hO⟩, diagonal ![0, 0, 1],
    fun h0 ↦ by simpa [diagonal] using congrFun (congrFun h0 2) 2, fun h1 ↦ by
      have h0 := congrFun (congrFun (congrArg (·.1) h1) 0) 0; norm_num [Omat, diagonal] at h0, ?_⟩
  change Omat * _ = _; rw [diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
/-- The orbit quotient $M(3, \mathbb{R}) / \mathrm{SO}(3)$ under left multiplication. -/
abbrev MatrixQuotientSO3 : Type :=
  MulAction.orbitRel.Quotient (specialOrthogonalGroup (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
private lemma det_neg_fin_three (A : M3) : (-A).det = -A.det := by simp [det_neg]; ring
private lemma coe_det_so {k} (O : specialOrthogonalGroup (Fin k) ℝ) : O.1.det = 1 := O.2.2
private lemma det_smul_specialOrthogonal (O : SO3) (M : M3) : (O • M).det = M.det := by
  rw [specialOrthogonalGroup_smul_matrix, det_mul, coe_det_so O, one_mul]
/-- Left multiplication by $\mathrm{SO}(3)$ preserves matrix rank. -/
theorem rank_smul_specialOrthogonal (O : specialOrthogonalGroup (Fin 3) ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) : (O • M).rank = M.rank :=
  rank_mul_eq_right_of_isUnit_det _ M (by rw [coe_det_so O]; exact isUnit_one)
/-! ### 2. Semidefinite cones and singular boundary relation -/
/-- The cone $\mathcal{C}_+$ of positive semidefinite $3 \times 3$ real matrices. -/
def posSemidefCone3 : Set (Matrix (Fin 3) (Fin 3) ℝ) := {P | P.PosSemidef}
theorem posSemidefCone3_def : posSemidefCone3 = {P | P.PosSemidef} := by rfl
@[simp, grind =] theorem mem_posSemidefCone3_iff {P : Matrix (Fin 3) (Fin 3) ℝ} :
    P ∈ posSemidefCone3 ↔ P.PosSemidef := by rfl
/-- The cone $\mathcal{C}_-$ of negative semidefinite $3 \times 3$ real matrices. -/
def negSemidefCone3 : Set (Matrix (Fin 3) (Fin 3) ℝ) := {P | (-P).PosSemidef}
theorem negSemidefCone3_def : negSemidefCone3 = {P | (-P).PosSemidef} := by rfl
@[simp, grind =] theorem mem_negSemidefCone3_iff {P : Matrix (Fin 3) (Fin 3) ℝ} :
    P ∈ negSemidefCone3 ↔ (-P).PosSemidef := by rfl
private lemma isSymm_of_posCone {P : M3} (hP : P ∈ posSemidefCone3) : P.IsSymm :=
  isHermitian_iff_isSymm.mp hP.isHermitian
private lemma isSymm_of_negCone {P : M3} (hP : P ∈ negSemidefCone3) : P.IsSymm := by
  simpa [IsSymm] using neg_inj.mp (by simpa [IsSymm] using isHermitian_iff_isSymm.mp hP.isHermitian)
private lemma det_nonpos_of_negCone {P : M3} (hP : P ∈ negSemidefCone3) : P.det ≤ 0 := by
  have h := hP.det_nonneg; rw [det_neg_fin_three] at h; linarith
private lemma posDef_iff_cone_det {P : M3} : P.PosDef ↔ P ∈ posSemidefCone3 ∧ P.det ≠ 0 :=
  ⟨fun hP ↦ ⟨hP.posSemidef, hP.det_pos.ne'⟩, fun ⟨hP, hdet⟩ ↦
    hP.posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det P).mpr (isUnit_iff_ne_zero.mpr hdet))⟩
/-- Convexity of the positive semidefinite cone $\mathcal{C}_+$. -/
theorem convex_posSemidefCone3 : Convex ℝ posSemidefCone3 :=
  fun _ hP _ hQ _ _ ha hb _ ↦ (hP.smul ha).add (hQ.smul hb)
/-- Convexity of the negative semidefinite cone $\mathcal{C}_-$. -/
theorem convex_negSemidefCone3 : Convex ℝ negSemidefCone3 := fun _ hP _ hQ _ _ ha hb _ ↦ by
  rw [mem_negSemidefCone3_iff, neg_add, ← smul_neg, ← smul_neg]; exact (hP.smul ha).add (hQ.smul hb)
/-- In $\mathrm{Sym}(3, \mathbb{R})$, $\partial \mathcal{C}_+$ consists of singular PSD matrices. -/
theorem frontier_posSemidefCone3_selfAdjoint :
    frontier {A : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ) | A.1 ∈ posSemidefCone3} =
      {A : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ) | A.1 ∈ posSemidefCone3 ∧ A.1.det = 0} := by
  let S : Set (selfAdjoint M3) := {A | A.1 ∈ posSemidefCone3}
  have hclosed : IsClosed S := isClosed_setOfPred_posSemidef.preimage continuous_subtype_val
  have hint : interior S = {A : selfAdjoint M3 | A.1.PosDef} := by
    refine Set.Subset.antisymm (fun A hA ↦ ?_)
      (isOpen_setOfPred_posDef_selfAdjoint.subset_interior_iff.mpr fun _ h ↦ h.posSemidef)
    let f : ℝ → selfAdjoint M3 := fun t ↦ ⟨A.1 - t • 1, (A - t • 1 : selfAdjoint M3).2⟩
    have hf : Continuous f :=
      Continuous.subtype_mk (continuous_const.sub (continuous_id.smul continuous_const)) _
    have hf0 : f 0 ∈ interior S := by convert hA; ext1; simp [f]
    obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.mp (hf.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hf0))
    have hAE : (f (ε / 2)).1.PosSemidef := hball <| by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; linarith
    rw [Set.mem_ofPred_eq, show A.1 = (ε / 2) • 1 + (f (ε / 2)).1 by simp [f]]
    exact (PosDef.one.smul (half_pos hε)).add_posSemidef hAE
  change frontier S = _; rw [frontier, hclosed.closure_eq, hint]; ext A
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, S, posDef_iff_cone_det]; tauto
/-- In $\mathrm{Sym}(3, \mathbb{R})$, $\partial \mathcal{C}_-$ consists of singular NSD matrices. -/
theorem frontier_negSemidefCone3_selfAdjoint :
    frontier {A : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ) | A.1 ∈ negSemidefCone3} =
      {A : selfAdjoint (Matrix (Fin 3) (Fin 3) ℝ) | A.1 ∈ negSemidefCone3 ∧ A.1.det = 0} := by
  let e := Homeomorph.neg (selfAdjoint M3)
  have hpre : e ⁻¹' {A | A.1 ∈ posSemidefCone3} = {A | A.1 ∈ negSemidefCone3} := by ext A; simp [e]
  rw [← hpre, ← e.preimage_frontier, frontier_posSemidefCone3_selfAdjoint]; ext A
  simp [e, det_neg_fin_three]
/-- The union $\mathcal{C}_+ \cup \mathcal{C}_-$ of semidefinite $3 \times 3$ real matrices. -/
abbrev SignedSemidefCone : Type :=
  {P : Matrix (Fin 3) (Fin 3) ℝ // P ∈ posSemidefCone3 ∨ P ∈ negSemidefCone3}
/-- Boundary gluing on $\mathcal{C}_+ \cup \mathcal{C}_-$: $P \sim -P$ when $\det P = 0$. -/
instance signedConeSetoid : Setoid SignedSemidefCone where
  r P Q := P.1 = Q.1 ∨ (P.1.det = 0 ∧ P.1 = -Q.1)
  iseqv := { refl _ := Or.inl rfl
             symm {_ Q} h := h.elim (Or.inl ∘ Eq.symm) fun ⟨hd, hn⟩ ↦ Or.inr
               ⟨by have hQ : (-Q.1).det = 0 := hn ▸ hd; rwa [det_neg_fin_three, neg_eq_zero] at hQ,
                 by rw [hn, neg_neg]⟩
             trans {_ _ _} h1 h2 := h1.elim
               (fun hPQ ↦ h2.elim (fun hQR ↦ Or.inl (hPQ.trans hQR))
                 fun ⟨hQd, hQR⟩ ↦ Or.inr ⟨hPQ.symm ▸ hQd, hPQ.trans hQR⟩)
               fun ⟨hd, hPQ⟩ ↦ h2.elim (fun hQR ↦ Or.inr ⟨hd, by rw [hPQ, hQR]⟩)
                 fun ⟨_, hQR⟩ ↦ Or.inl (by rw [hPQ, hQR, neg_neg]) }
@[simp, grind =] theorem signedCone_equiv_iff {P Q : SignedSemidefCone} :
    P ≈ Q ↔ P.1 = Q.1 ∨ (P.1.det = 0 ∧ P.1 = -Q.1) := by rfl
/-- Quotient $(\mathcal{C}_+ \cup \mathcal{C}_-) / {\sim}$ modulo antipodal boundary gluing. -/
abbrev SignedConeQuotient : Type := Quotient signedConeSetoid
/-! ### 3. Polar decomposition and rank-by-rank orbit analysis -/
/-- The positive semidefinite square root $\sqrt{M^{\mathsf{T}} M}$ of $M \in M(3, \mathbb{R})$. -/
noncomputable def posSqrtMulSelf (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  CFC.sqrt (Mᵀ * M)
theorem posSqrtMulSelf_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    posSqrtMulSelf M = CFC.sqrt (Mᵀ * M) := by rfl
/-- $\sqrt{M^{\mathsf{T}} M}$ is positive semidefinite. -/
theorem posSemidef_posSqrtMulSelf (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (posSqrtMulSelf M).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Mᵀ * M))
/-- $\sqrt{M^{\mathsf{T}} M}$ belongs to $\mathcal{C}_+$. -/
theorem posSqrtMulSelf_mem_posSemidefCone3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    posSqrtMulSelf M ∈ posSemidefCone3 := posSemidef_posSqrtMulSelf M
/-- $-\sqrt{M^{\mathsf{T}} M}$ belongs to $\mathcal{C}_-$. -/
theorem neg_posSqrtMulSelf_mem_negSemidefCone3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    -posSqrtMulSelf M ∈ negSemidefCone3 := by simpa using posSemidef_posSqrtMulSelf M
/-- $\sqrt{M^{\mathsf{T}} M}$ is symmetric. -/
theorem isSymm_posSqrtMulSelf (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (posSqrtMulSelf M).IsSymm := isHermitian_iff_isSymm.mp (posSemidef_posSqrtMulSelf M).isHermitian
@[simp] theorem posSqrtMulSelf_mul_self (M : Matrix (Fin 3) (Fin 3) ℝ) :
    posSqrtMulSelf M * posSqrtMulSelf M = Mᵀ * M := by
  have h := (posSemidef_conjTranspose_mul_self M).nonneg
  exact CFC.sqrt_mul_sqrt_self _ (by simpa [conjTranspose_eq_transpose_of_trivial] using h)
/-- Uniqueness of the positive semidefinite square root of $M^{\mathsf{T}} M$. -/
theorem posSqrtMulSelf_unique {M P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.PosSemidef)
    (hsq : P * P = Mᵀ * M) : P = posSqrtMulSelf M := (CFC.sqrt_unique hsq hP.nonneg).symm
@[simp] theorem det_posSqrtMulSelf (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (posSqrtMulSelf M).det = |M.det| := by
  simpa [posSqrtMulSelf_def, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    det_transpose, Real.norm_eq_abs] using det_sqrt_mul_star Mᵀ
@[simp] theorem posSqrtMulSelf_zero : posSqrtMulSelf 0 = 0 := by simp [posSqrtMulSelf_def]
@[simp] theorem posSqrtMulSelf_neg (M : Matrix (Fin 3) (Fin 3) ℝ) :
    posSqrtMulSelf (-M) = posSqrtMulSelf M := by simp [posSqrtMulSelf_def]
private lemma posSqrt_of_posCone {P : M3} (hP : P ∈ posSemidefCone3) : posSqrtMulSelf P = P :=
  (posSqrtMulSelf_unique hP (by rw [(isSymm_of_posCone hP).eq])).symm
private lemma posSqrt_of_negCone {P : M3} (hP : P ∈ negSemidefCone3) : posSqrtMulSelf P = -P := by
  rw [← posSqrtMulSelf_neg]; exact posSqrt_of_posCone hP
private lemma posSqrt_orth {U M} (hU : U ∈ O3) : posSqrtMulSelf (U * M) = posSqrtMulSelf M := by
  rw [mem_orthogonalGroup_iff'] at hU
  have h : (U * M)ᵀ * (U * M) = Mᵀ * (Uᵀ * U) * M := by simp [transpose_mul, Matrix.mul_assoc]
  rw [posSqrtMulSelf_def, h, hU, Matrix.mul_one, ← posSqrtMulSelf_def]
@[simp] theorem posSqrtMulSelf_smul (O : specialOrthogonalGroup (Fin 3) ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
  posSqrtMulSelf (O • M) = posSqrtMulSelf M := posSqrt_orth O.2.1
private lemma mulVec_zero_of_tmul {C : M3} {v} (h : (Cᵀ * C) *ᵥ v = 0) : C *ᵥ v = 0 := by
  refine dotProduct_self_eq_zero.mp ?_; nth_rw 1 [← transpose_transpose C]
  rw [← vecMul_transpose, ← dotProduct_mulVec, transpose_transpose, mulVec_mulVec, h]; simp
private lemma posSqrt_mulVec_zero (M : M3) (v) : posSqrtMulSelf M *ᵥ v = 0 ↔ M *ᵥ v = 0 :=
  ⟨fun hv ↦ mulVec_zero_of_tmul (by
      rw [← posSqrtMulSelf_mul_self, ← mulVec_mulVec, hv, mulVec_zero]),
    fun hv ↦ mulVec_zero_of_tmul (by
      rw [(isSymm_posSqrtMulSelf M).eq, posSqrtMulSelf_mul_self, ← mulVec_mulVec, hv, mulVec_zero])⟩
@[simp] theorem rank_posSqrtMulSelf (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (posSqrtMulSelf M).rank = M.rank := by
  have hker : LinearMap.ker (posSqrtMulSelf M).mulVecLin = LinearMap.ker M.mulVecLin := by
    ext v; exact posSqrt_mulVec_zero M v
  have h1 := LinearMap.finrank_range_add_finrank_ker (posSqrtMulSelf M).mulVecLin; rw [hker] at h1
  exact Nat.add_right_cancel (h1.trans (LinearMap.finrank_range_add_finrank_ker M.mulVecLin).symm)
@[simp] theorem posSqrtMulSelf_eq_zero_iff {M : Matrix (Fin 3) (Fin 3) ℝ} :
    posSqrtMulSelf M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h ↦ h ▸ posSqrtMulSelf_zero⟩
  have hv := congrFun ((posSqrt_mulVec_zero M (Pi.single j 1)).mp (by rw [h, zero_mulVec])) i
  rwa [mulVec_single_one, col_apply, Pi.zero_apply] at hv
/-- Polar factorization $M = U \sqrt{M^{\mathsf{T}} M}$ with $U \in \mathrm{O}(3)$. -/
theorem exists_orthogonal_mul_posSqrtMulSelf (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ∃ U ∈ orthogonalGroup (Fin 3) ℝ, M = U * posSqrtMulSelf M := by
  let T := M.toEuclideanLin; have hPabs : (posSqrtMulSelf M).toEuclideanLin = T.operatorAbs := by
    refine (isPositive_toEuclideanLin_iff.mpr (posSemidef_posSqrtMulSelf M)).eq_operatorAbs ?_
    rw [toEuclideanLin, ← toLpLin_mul_same, posSqrtMulSelf_mul_self, toLpLin_mul_same]
    change Mᵀ.toEuclideanLin ∘ₗ T = T.adjoint ∘ₗ T
    rw [← conjTranspose_eq_transpose_of_trivial, toEuclideanLin_conjTranspose_eq_adjoint]
  obtain ⟨e, he⟩ := LinearMap.exists_linearIsometryEquiv_eqOn_polarFactor T rfl
  obtain ⟨U, hU⟩ := UnitaryGroup.toLinearIsometryEquiv_surjective e
  refine ⟨U.1, U.2, toEuclideanLin.injective (LinearMap.ext fun x ↦ ?_)⟩
  have hx_mem : T.operatorAbs x ∈ T.kerᗮ := by
    rw [Submodule.mem_orthogonal]; intro y hy
    have hy' : M *ᵥ y.ofLp = 0 := by
      simpa [T, toEuclideanLin, toLpLin_apply] using congrArg WithLp.ofLp hy
    have hPy : (posSqrtMulSelf M).toEuclideanLin y = 0 := by
      simpa [toEuclideanLin, toLpLin_apply] using congrArg (WithLp.toLp 2)
        ((posSqrt_mulVec_zero M y.ofLp).mpr hy')
    rw [← T.isPositive_operatorAbs.isSymmetric y x, ← hPabs, hPy, inner_zero_left]
  have hU_apply : U.1.toEuclideanLin ((posSqrtMulSelf M).toEuclideanLin x) = T x := by
    rw [hPabs, ← LinearMap.polarFactor_operatorAbs_apply T x, ← he hx_mem, ← hU]
    simp [UnitaryGroup.toLinearIsometryEquiv_apply, toEuclideanLin, toLpLin_apply]
  exact hU_apply.symm.trans (by simp [toEuclideanLin, toLpLin_mul_same])
private lemma coe_inv_mul (V : O3) : (V⁻¹ : O3).1 * V.1 = 1 := congrArg (·.1) (inv_mul_cancel V)
private lemma coe_mul_inv (V : O3) : V.1 * (V⁻¹ : O3).1 = 1 := congrArg (·.1) (mul_inv_cancel V)
private lemma det_conj (Q X : O3) : (Q * X * Q⁻¹).1.det = X.1.det := by
  have h1 : (Q⁻¹ : O3).1.det * Q.1.det = 1 := by rw [← det_mul, coe_inv_mul Q, det_one]
  calc (Q * X * Q⁻¹).1.det = X.1.det * ((Q⁻¹ : O3).1.det * Q.1.det) := by simp [det_mul]; ring
    _ = X.1.det := by rw [h1, mul_one]
private lemma exists_orth_refl {P : M3} (hP : P.IsSymm) (hdet : P.det = 0) :
    ∃ R ∈ O3, R.det = -1 ∧ R * P = P := by
  have hH := isHermitian_iff_isSymm.mpr hP; let V : O3 := hH.eigenvectorUnitary
  obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp
    (by simpa [hH.det_eq_prod_eigenvalues] using hdet : ∏ i : Fin 3, hH.eigenvalues i = 0)
  let D : O3 := TauCeti.orthogonalDiagonalReflection ℝ i₀; let R : O3 := V * D * V⁻¹
  have hspec : P = V.1 * diagonal hH.eigenvalues * (V⁻¹ : O3).1 := by
    simpa [V, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hDdiag : D.1 * diagonal hH.eigenvalues = diagonal hH.eigenvalues := by
    rw [TauCeti.coe_orthogonalDiagonalReflection, diagonal_mul_diagonal]; congr 1; ext j
    exact (eq_or_ne j i₀).elim (by rintro rfl; simp [hi₀]) fun h ↦ by simp [Function.update_of_ne h]
  refine ⟨R.1, R.2, by rw [det_conj V D, TauCeti.det_orthogonalDiagonalReflection], ?_⟩
  calc R.1 * P = V.1 * D.1 * ((V⁻¹ : O3).1 * V.1) * diagonal hH.eigenvalues * (V⁻¹ : O3).1 := by
        nth_rw 1 [hspec]; simp only [R, Submonoid.coe_mul, Matrix.mul_assoc]
    _ = P := by rw [coe_inv_mul V, Matrix.mul_one, Matrix.mul_assoc V.1, hDdiag, ← hspec]
/-- Singular symmetric $3 \times 3$ matrices lie in the same $\mathrm{SO}(3)$-orbit as $-P$. -/
theorem exists_specialOrthogonal_smul_eq_neg_of_det_eq_zero {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P.IsSymm) (hdet : P.det = 0) : ∃ O : specialOrthogonalGroup (Fin 3) ℝ, O • P = -P := by
  obtain ⟨R, hR, hRdet, hRP⟩ := exists_orth_refl hP hdet; rw [mem_orthogonalGroup_iff] at hR
  have hRO : -R ∈ SO3 := mem_specialOrthogonalGroup_iff.mpr ⟨by
    rw [mem_orthogonalGroup_iff]; rwa [transpose_neg, neg_mul_neg],
    by rw [det_neg_fin_three, hRdet, neg_neg]⟩
  exact ⟨⟨-R, hRO⟩, by change (-R) * P = -P; rw [Matrix.neg_mul, hRP]⟩
/-- When $\det M \ge 0$, $M = O \sqrt{M^{\mathsf{T}} M}$ for some $O \in \mathrm{SO}(3)$. -/
theorem exists_specialOrthogonal_mul_posSqrtMulSelf {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : 0 ≤ M.det) : ∃ O ∈ specialOrthogonalGroup (Fin 3) ℝ, M = O * posSqrtMulSelf M := by
  obtain ⟨U, hU, hM⟩ := exists_orthogonal_mul_posSqrtMulSelf M
  rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hU with hU1 | hUneg
  · exact ⟨U, ⟨hU, hU1⟩, hM⟩
  · have h := congrArg Matrix.det hM; rw [det_mul, hUneg, det_posSqrtMulSelf] at h
    have hMdet0 : M.det = 0 := by linarith [abs_nonneg M.det]
    obtain ⟨R, hR, hRdet, hRP⟩ := exists_orth_refl (isSymm_posSqrtMulSelf M) (by simp [hMdet0])
    exact ⟨U * R, mem_specialOrthogonalGroup_iff.mpr
      ⟨mul_mem hU hR, by rw [det_mul, hUneg, hRdet]; norm_num⟩, by rw [Matrix.mul_assoc, hRP, ← hM]⟩
/-- When $\det M \le 0$, $M = O (-\sqrt{M^{\mathsf{T}} M})$ for some $O \in \mathrm{SO}(3)$. -/
theorem exists_specialOrthogonal_mul_neg_posSqrtMulSelf {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : M.det ≤ 0) : ∃ O ∈ specialOrthogonalGroup (Fin 3) ℝ, M = O * (-posSqrtMulSelf M) := by
  obtain ⟨O, hO, hM⟩ := exists_specialOrthogonal_mul_posSqrtMulSelf
    (M := -M) (by rw [det_neg_fin_three]; linarith)
  rw [posSqrtMulSelf_neg] at hM; exact ⟨O, hO, by rw [Matrix.mul_neg, ← hM, neg_neg]⟩
/-- For invertible $M$ ($\det M \neq 0$), the $\mathrm{SO}(3)$-stabilizer of $M$ is trivial. -/
theorem stabilizer_eq_bot_of_det_ne_zero {M : Matrix (Fin 3) (Fin 3) ℝ} (hdet : M.det ≠ 0) :
    MulAction.stabilizer (specialOrthogonalGroup (Fin 3) ℝ) M = ⊥ :=
  eq_bot_iff.mpr fun _ hO ↦ Subtype.ext <| ((isUnit_iff_isUnit_det M).mpr
    (isUnit_iff_ne_zero.mpr hdet)).mul_right_cancel <| by
      simpa [MulAction.mem_stabilizer_iff, specialOrthogonalGroup_smul_matrix] using hO
theorem mem_signedCone_and_mem_orbit_iff_of_det_ne_zero {M P : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : M.det ≠ 0) : ((P ∈ posSemidefCone3 ∨ P ∈ negSemidefCone3) ∧
      P ∈ MulAction.orbit (specialOrthogonalGroup (Fin 3) ℝ) M) ↔
      P = Real.sign M.det • posSqrtMulSelf M := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hpos | hneg, ⟨O, rfl⟩⟩
    · have h0 := lt_of_le_of_ne (det_smul_specialOrthogonal O M ▸ hpos.det_nonneg) hdet.symm
      rw [Real.sign_of_pos h0, one_smul, ← posSqrtMulSelf_smul O M, posSqrt_of_posCone hpos]
    · have h0 := lt_of_le_of_ne (det_smul_specialOrthogonal O M ▸ det_nonpos_of_negCone hneg) hdet
      rw [Real.sign_of_neg h0, neg_one_smul, ← posSqrtMulSelf_smul O M, posSqrt_of_negCone hneg,
        neg_neg]
  · rintro rfl; rcases lt_trichotomy M.det 0 with hneg | hzero | hpos
    · obtain ⟨O, hO, hM⟩ := exists_specialOrthogonal_mul_neg_posSqrtMulSelf hneg.le
      rw [Real.sign_of_neg hneg, neg_one_smul]
      exact ⟨Or.inr (neg_posSqrtMulSelf_mem_negSemidefCone3 M), ⟨O, hO⟩⁻¹, inv_smul_eq_iff.mpr hM⟩
    · exact absurd hzero hdet
    · obtain ⟨O, hO, hM⟩ := exists_specialOrthogonal_mul_posSqrtMulSelf hpos.le
      rw [Real.sign_of_pos hpos, one_smul]
      exact ⟨Or.inl (posSqrtMulSelf_mem_posSemidefCone3 M), ⟨O, hO⟩⁻¹, inv_smul_eq_iff.mpr hM⟩
/-- Unique signed cone representative in the $\mathrm{SO}(3)$-orbit when $\det M \neq 0$. -/
theorem existsUnique_mem_signedCone_orbit_of_det_ne_zero {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : M.det ≠ 0) : ∃! P : Matrix (Fin 3) (Fin 3) ℝ,
      (P ∈ posSemidefCone3 ∨ P ∈ negSemidefCone3) ∧
        P ∈ MulAction.orbit (specialOrthogonalGroup (Fin 3) ℝ) M := by
  simp_rw [mem_signedCone_and_mem_orbit_iff_of_det_ne_zero hdet]; exact ⟨_, rfl, fun _ h ↦ h⟩
private lemma det_eq_zero_of_rank_lt_three {M : M3} (hrank : M.rank < 3) : M.det = 0 := by
  by_contra hdet; have hr := rank_of_isUnit M ((isUnit_iff_isUnit_det M).mpr (by simp [hdet]))
  simp at hr; omega
private lemma exists_orth_conj_diag {P : M3} (hP : P.IsSymm) :
    ∃ (V : O3) (d : Fin 3 → ℝ), P = V.1 * diagonal d * (V⁻¹ : O3).1 ∧
      (Finset.univ.filter fun i : Fin 3 ↦ d i ≠ 0).card = P.rank := by
  have hH := isHermitian_iff_isSymm.mpr hP
  exact ⟨hH.eigenvectorUnitary, hH.eigenvalues, by simpa [Unitary.conjStarAlgAut_apply] using
    hH.spectral_theorem, by rw [hH.rank_eq_rank_diagonal, rank_diagonal, Fintype.card_subtype]⟩
private lemma exists_orth_stab_diag {M : M3} (hdet : M.det = 0) {V : O3} {d}
    (hspec : posSqrtMulSelf M = V.1 * diagonal d * (V⁻¹ : O3).1) (i₀ : Fin 3) :
    ∃ Q : O3, ∀ O : SO3, O ∈ MulAction.stabilizer SO3 M ↔
      (Q⁻¹ * ⟨O.1, O.2.1⟩ * Q).1 * diagonal (d ∘ Equiv.swap i₀ 2) =
        diagonal (d ∘ Equiv.swap i₀ 2) := by
  obtain ⟨O₀, hO₀, hM⟩ := exists_specialOrthogonal_mul_posSqrtMulSelf hdet.ge
  let σ := Equiv.swap i₀ 2; let Smat : M3 := (1 : M3).submatrix σ (Equiv.refl (Fin 3))
  have hS : Smat ∈ O3 := by
    rw [mem_orthogonalGroup_iff, transpose_submatrix, transpose_one]
    change Smat * (1 : M3).submatrix (Equiv.refl _) σ = 1
    rw [submatrix_mul_equiv, Matrix.mul_one, submatrix_one_equiv]
  let S : O3 := ⟨Smat, hS⟩; let R : O3 := V * S; let Q : O3 := ⟨O₀, hO₀.1⟩ * R
  have hSinv : (S⁻¹ : O3).1 = (1 : M3).submatrix (Equiv.refl _) σ := by
    change star Smat = _; simp [Smat, star_eq_conjTranspose]
  have hSconj : S.1 * diagonal (d ∘ σ) * (S⁻¹ : O3).1 = diagonal d := by
    rw [hSinv, Matrix.mul_assoc, show diagonal (d ∘ σ) * (1 : M3).submatrix (Equiv.refl _) σ =
      (diagonal (d ∘ σ)).submatrix id σ by
      simpa using submatrix_mul_equiv (diagonal (d ∘ σ)) (1 : M3) id (Equiv.refl _) σ,
      show Smat * (diagonal (d ∘ σ)).submatrix id σ = (diagonal (d ∘ σ)).submatrix σ σ by
      simpa [Smat] using submatrix_mul_equiv (1 : M3) (diagonal (d ∘ σ)) σ (Equiv.refl _) σ,
      submatrix_diagonal_equiv]; congr 1; ext j; simp [σ]
  have hMdecomp : M = Q.1 * diagonal (d ∘ σ) * (R⁻¹ : O3).1 := by
    rw [hM, hspec, ← hSconj]; simp [Q, R, _root_.mul_inv_rev, Matrix.mul_assoc]
  have hMR : M * R.1 = Q.1 * diagonal (d ∘ σ) := by
    rw [hMdecomp, Matrix.mul_assoc, coe_inv_mul R, Matrix.mul_one]
  refine ⟨Q, fun O ↦ ?_⟩; rw [MulAction.mem_stabilizer_iff, specialOrthogonalGroup_smul_matrix]
  constructor <;> intro h
  · calc (Q⁻¹ * ⟨O.1, O.2.1⟩ * Q).1 * diagonal (d ∘ σ)
        = (Q⁻¹ : O3).1 * (O.1 * (Q.1 * diagonal (d ∘ σ))) := by simp [Matrix.mul_assoc]
      _ = (Q⁻¹ : O3).1 * (M * R.1) := by rw [← hMR, ← Matrix.mul_assoc O.1 M, h]
      _ = diagonal (d ∘ σ) := by rw [hMR, ← Matrix.mul_assoc, coe_inv_mul Q, Matrix.one_mul]
  · calc O.1 * M = O.1 * (Q.1 * diagonal (d ∘ σ) * (R⁻¹ : O3).1) := by nth_rw 1 [hMdecomp]
      _ = Q.1 * ((Q⁻¹ * ⟨O.1, O.2.1⟩ * Q).1 * diagonal (d ∘ σ)) * (R⁻¹ : O3).1 := by
            simp only [Submonoid.coe_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Q.1 (Q⁻¹ : O3).1, coe_mul_inv Q, Matrix.one_mul]
      _ = M := by rw [h, ← hMdecomp]
/-- For $\mathrm{rk}(M) = 2$, the $\mathrm{SO}(3)$-stabilizer of $M$ is trivial. -/
theorem stabilizer_eq_bot_of_rank_eq_two {M : Matrix (Fin 3) (Fin 3) ℝ} (hrank : M.rank = 2) :
    MulAction.stabilizer (specialOrthogonalGroup (Fin 3) ℝ) M = ⊥ := by
  have hdet : M.det = 0 := det_eq_zero_of_rank_lt_three (by omega)
  obtain ⟨V, d, hspec, hcard⟩ := exists_orth_conj_diag (isSymm_posSqrtMulSelf M)
  rw [rank_posSqrtMulSelf, hrank] at hcard
  let Z := Finset.univ.filter fun i : Fin 3 ↦ d i = 0
  have hcard0 : Z.card = 1 := by
    rw [show (Finset.univ.filter fun i ↦ d i ≠ 0) = Zᶜ by ext i; simp [Z], Finset.card_compl,
      Fintype.card_fin] at hcard
    have hle := Finset.card_le_univ Z; simp at hle; omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard0; let d' : Fin 3 → ℝ := d ∘ Equiv.swap i₀ 2
  obtain ⟨Q, hQstab⟩ := exists_orth_stab_diag hdet hspec i₀
  have hd' : ∀ j : Fin 2, d' j.castSucc ≠ 0 := fun j h0 ↦ (Fin.castSucc_lt_last j).ne <|
    (Equiv.swap i₀ 2).injective <| (Finset.mem_singleton.mp (hi₀ ▸ show _ ∈ Z by
      simp [d'] at h0; simp [Z, h0])).trans (Equiv.swap_apply_right i₀ 2).symm
  rw [eq_bot_iff]; intro O hO; let C : O3 := Q⁻¹ * ⟨O.1, O.2.1⟩ * Q
  have hCdiag : C.1 * diagonal d' = diagonal d' := (hQstab O).mp hO
  have hcol : ∀ (j : Fin 2) (i : Fin 3), C.1 i j.castSucc = (1 : M3) i j.castSucc := fun j i ↦ by
    have h := congrFun (congrFun hCdiag i) j.castSucc; rw [mul_diagonal] at h
    by_cases hi : i = j.castSucc
    · subst hi; rw [diagonal_apply_eq] at h; rw [one_apply_eq]
      exact mul_right_cancel₀ (hd' j) (h.trans (one_mul _).symm)
    · rw [diagonal_apply_ne _ hi] at h; rw [one_apply_ne hi]
      exact (mul_eq_zero.mp h).resolve_right (hd' j)
  have hc0 : ∀ i : Fin 3, C.1 i 0 = (1 : M3) i 0 := hcol 0
  have hc1 : ∀ i : Fin 3, C.1 i 1 = (1 : M3) i 1 := hcol 1
  have hdot := col_dotProduct_col_of_mem_orthogonalGroup C.2
  have h02 : C.1 0 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three, hc0] using hdot 0 2
  have h12 : C.1 1 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three, hc1] using hdot 1 2
  have hCdet : C.1.det = 1 := by simpa [C, coe_det_so O] using det_conj Q⁻¹ ⟨O.1, O.2.1⟩
  have h22 : C.1 2 2 = 1 := by rw [det_fin_three] at hCdet; simpa [hc0, hc1, h02, h12] using hCdet
  have hC1 : C = 1 := Subtype.ext (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hc0, hc1, h02, h12, h22])
  have hO1 : (⟨O.1, O.2.1⟩ : O3) = Q * C * Q⁻¹ := by dsimp only [C]; group
  rw [hC1, mul_one, mul_inv_cancel] at hO1; exact Subtype.ext (congrArg (fun X : O3 ↦ X.1) hO1)
private lemma ne_neg_and_same_orbit {M : M3} (h0 : 0 < M.rank) (h3 : M.rank < 3) :
    posSqrtMulSelf M ≠ -posSqrtMulSelf M ∧
      MulAction.orbit SO3 (posSqrtMulSelf M) = MulAction.orbit SO3 (-posSqrtMulSelf M) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h2 : (2 : ℝ) • posSqrtMulSelf M = 0 := by rw [two_smul]; nth_rw 2 [h]; simp
    rw [posSqrtMulSelf_eq_zero_iff.mp ((smul_eq_zero.mp h2).resolve_left two_ne_zero),
      rank_zero] at h0; omega
  · obtain ⟨O, hO⟩ := exists_specialOrthogonal_smul_eq_neg_of_det_eq_zero
      (isSymm_posSqrtMulSelf M) (by simp [det_eq_zero_of_rank_lt_three h3])
    exact (MulAction.orbit_eq_iff.mpr ⟨O, hO⟩).symm
/-- For $\mathrm{rk}(M) = 2$, $\pm \sqrt{M^{\mathsf{T}} M}$ are distinct and share an orbit. -/
theorem posSqrtMulSelf_ne_neg_and_same_orbit_of_rank_eq_two {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hrank : M.rank = 2) : posSqrtMulSelf M ≠ -posSqrtMulSelf M ∧
      MulAction.orbit (specialOrthogonalGroup (Fin 3) ℝ) (posSqrtMulSelf M) =
        MulAction.orbit (specialOrthogonalGroup (Fin 3) ℝ) (-posSqrtMulSelf M) :=
  ne_neg_and_same_orbit (by omega) (by omega)
/-- Unique $(O_+, P_+) \in \mathrm{SO}(3) \times \mathcal{C}_+$ with $M = O_+ P_+$ for rank $2$. -/
theorem existsUnique_specialOrthogonal_posSemidef_of_rank_eq_two {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hrank : M.rank = 2) : ∃! OP : specialOrthogonalGroup (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ,
      OP.2 ∈ posSemidefCone3 ∧ M = OP.1 • OP.2 := by
  obtain ⟨O, hO, hM⟩ := exists_specialOrthogonal_mul_posSqrtMulSelf
    (det_eq_zero_of_rank_lt_three (by omega : M.rank < 3)).ge
  refine ⟨(⟨O, hO⟩, posSqrtMulSelf M), ⟨posSqrtMulSelf_mem_posSemidefCone3 M, hM⟩, ?_⟩
  rintro ⟨O', P'⟩ ⟨hP', hM'⟩; have hPeq : P' = posSqrtMulSelf M := by
    have h := congrArg posSqrtMulSelf hM'; rw [posSqrtMulSelf_smul, posSqrt_of_posCone hP'] at h
    exact h.symm
  subst hPeq; refine Prod.ext ?_ rfl
  have hstab : (⟨O, hO⟩⁻¹ * O') ∈ MulAction.stabilizer SO3 (posSqrtMulSelf M) := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, ← hM']; exact hM
  rw [stabilizer_eq_bot_of_rank_eq_two (by rwa [rank_posSqrtMulSelf]),
    Subgroup.mem_bot, inv_mul_eq_one] at hstab; exact hstab.symm
/-- Unique $(O_-, P_-) \in \mathrm{SO}(3) \times \mathcal{C}_-$ with $M = O_- P_-$ for rank $2$. -/
theorem existsUnique_specialOrthogonal_negSemidef_of_rank_eq_two {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hrank : M.rank = 2) : ∃! OP : specialOrthogonalGroup (Fin 3) ℝ × Matrix (Fin 3) (Fin 3) ℝ,
      OP.2 ∈ negSemidefCone3 ∧ M = OP.1 • OP.2 := by
  have hrneg : (-M).rank = 2 := by
    rw [show -M = (-1 : M3) * M by simp, rank_mul_eq_right_of_isUnit_det _ _
      (by rw [det_neg_fin_three, det_one]; exact isUnit_neg_one), hrank]
  obtain ⟨⟨O, P⟩, ⟨hP, hM⟩, huniq⟩ := existsUnique_specialOrthogonal_posSemidef_of_rank_eq_two hrneg
  refine ⟨(O, -P), ⟨by simpa using hP, by rw [smul_neg, ← hM, neg_neg]⟩, ?_⟩
  rintro ⟨O', P'⟩ ⟨hP', hM'⟩
  rcases Prod.mk.inj (huniq (O', -P') ⟨hP', by rw [smul_neg, ← hM']⟩) with ⟨rfl, hsnd⟩
  exact Prod.ext rfl (neg_eq_iff_eq_neg.mp hsnd)
/-- For $\mathrm{rk}(M) = 1$, $\pm \sqrt{M^{\mathsf{T}} M}$ are distinct and share an orbit. -/
theorem posSqrtMulSelf_ne_neg_and_same_orbit_of_rank_eq_one {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hrank : M.rank = 1) : posSqrtMulSelf M ≠ -posSqrtMulSelf M ∧
      MulAction.orbit (specialOrthogonalGroup (Fin 3) ℝ) (posSqrtMulSelf M) =
        MulAction.orbit (specialOrthogonalGroup (Fin 3) ℝ) (-posSqrtMulSelf M) :=
  ne_neg_and_same_orbit (by omega) (by omega)
/-- For rank-$1$ $M$, the $\mathrm{SO}(3)$-stabilizer of $M$ is isomorphic to $\mathrm{SO}(2)$. -/
theorem stabilizer_mulEquiv_specialOrthogonal_fin_two_of_rank_eq_one {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hrank : M.rank = 1) : Nonempty (MulAction.stabilizer (specialOrthogonalGroup (Fin 3) ℝ) M ≃*
      specialOrthogonalGroup (Fin 2) ℝ) := by
  have hdet : M.det = 0 := det_eq_zero_of_rank_lt_three (by omega)
  obtain ⟨V, d, hspec, hcard⟩ := exists_orth_conj_diag (isSymm_posSqrtMulSelf M)
  rw [rank_posSqrtMulSelf, hrank] at hcard
  let NZ := Finset.univ.filter fun i : Fin 3 ↦ d i ≠ 0
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hcard : NZ.card = 1)
  obtain ⟨Q, hQstab⟩ := exists_orth_stab_diag hdet hspec i₀; let d' := d ∘ Equiv.swap i₀ 2
  have hd'2 : d' 2 ≠ 0 := by
    have hmem : i₀ ∈ NZ := by rw [show NZ = {i₀} from hi₀]; simp
    simpa [d', NZ] using (Finset.mem_filter.mp hmem).2
  have hd'01 : ∀ j : Fin 2, d' j.castSucc = 0 := fun j ↦ by
    by_contra hne; exact (Fin.castSucc_lt_last j).ne <| (Equiv.swap i₀ 2).injective <|
      (Finset.mem_singleton.mp (hi₀ ▸ show _ ∈ NZ by simp [d'] at hne; simp [NZ, hne])).trans
        (Equiv.swap_apply_right i₀ 2).symm
  let l := Fin.last 2
  have hdiag_iff : ∀ C : O3, C.1 * diagonal d' = diagonal d' ↔
      C.1 *ᵥ Pi.single l (1 : ℝ) = Pi.single l (1 : ℝ) := fun C ↦ by
    constructor <;> intro h
    · ext i; have hi := congrFun (congrFun h i) l; rw [mul_diagonal] at hi
      rw [mulVec_single_one, col_apply]; by_cases hi2 : i = l
      · subst hi2; rw [diagonal_apply_eq] at hi; rw [Pi.single_eq_same]
        exact mul_right_cancel₀ hd'2 (hi.trans (one_mul _).symm)
      · rw [diagonal_apply_ne _ hi2] at hi; rw [Pi.single_eq_of_ne hi2]
        exact (mul_eq_zero.mp hi).resolve_right hd'2
    · ext i j; rw [mul_diagonal]; induction j using Fin.lastCases with
      | last => have hi := congrFun h i; rw [mulVec_single_one, col_apply] at hi; rw [hi]
                by_cases hi2 : i = l; · subst hi2; simp [l, diagonal]
                · rw [Pi.single_eq_of_ne hi2, zero_mul, diagonal_apply_ne _ hi2]
      | cast j => rw [hd'01 j, mul_zero]; by_cases hij : i = j.castSucc
                  · subst hij; rw [diagonal_apply_eq, hd'01 j]
                  · rw [diagonal_apply_ne _ hij]
  let B2 (g : specialOrthogonalGroup (Fin 2) ℝ) : O3 := TauCeti.orthogonalBlockSucc ℝ 2 ⟨g.1, g.2.1⟩
  let φ : specialOrthogonalGroup (Fin 2) ℝ →* MulAction.stabilizer SO3 M := {
    toFun g := ⟨⟨(Q * B2 g * Q⁻¹).1, (Q * B2 g * Q⁻¹).2, by
        change (Q * B2 g * Q⁻¹).1.det = 1; rw [det_conj Q, TauCeti.coe_orthogonalBlockSucc,
          det_blockSucc, coe_det_so g]⟩, by
      refine ((hQstab _).trans (hdiag_iff _)).mpr ?_
      have hconj : Q⁻¹ * (Q * B2 g * Q⁻¹) * Q = B2 g := by group
      rw [hconj]; exact (TauCeti.exists_orthogonalBlockSucc_eq_iff_mulVec_single ℝ 2 _).mp
        ⟨⟨g.1, g.2.1⟩, rfl⟩⟩
    map_one' := by ext1; ext1; simp [B2]
    map_mul' g₁ g₂ := by
      apply Subtype.ext; apply Subtype.ext
      have hmul := (TauCeti.orthogonalBlockSucc ℝ 2).map_mul ⟨g₁.1, g₁.2.1⟩ ⟨g₂.1, g₂.2.1⟩
      have hgrp : Q * (B2 g₁ * B2 g₂) * Q⁻¹ = (Q * B2 g₁ * Q⁻¹) * (Q * B2 g₂ * Q⁻¹) := by group
      exact congrArg (fun X : O3 ↦ (X : M3)) ((congrArg (fun X ↦ Q * X * Q⁻¹) hmul).trans hgrp) }
  refine Nonempty.intro (MulEquiv.ofBijective φ ⟨fun g₁ g₂ h ↦ ?_, fun ⟨O, hO⟩ ↦ ?_⟩).symm
  · have hconj : Q * B2 g₁ * Q⁻¹ = Q * B2 g₂ * Q⁻¹ := Subtype.ext (congrArg (fun x ↦ x.1.1) h)
    have hB := TauCeti.orthogonalBlockSucc_injective ℝ 2 (mul_left_cancel (mul_right_cancel hconj))
    exact Subtype.ext (congrArg (fun x : orthogonalGroup (Fin 2) ℝ ↦ x.1) hB)
  · let C : O3 := Q⁻¹ * ⟨O.1, O.2.1⟩ * Q
    obtain ⟨h, hh⟩ := (TauCeti.exists_orthogonalBlockSucc_eq_iff_mulVec_single ℝ 2 C).mpr
      (((hQstab O).trans (hdiag_iff C)).mp hO)
    have hhdet : h.1.det = 1 := by
      rw [← det_blockSucc, ← TauCeti.coe_orthogonalBlockSucc, hh]
      simpa [C, coe_det_so O] using det_conj Q⁻¹ ⟨O.1, O.2.1⟩
    refine ⟨⟨h.1, h.2, hhdet⟩, Subtype.ext (Subtype.ext ?_)⟩
    have hOC : Q * C * Q⁻¹ = ⟨O.1, O.2.1⟩ := by dsimp only [C]; group
    exact congrArg (fun X : O3 ↦ (X : M3)) ((congrArg (fun X ↦ Q * X * Q⁻¹) hh).trans hOC)
/-- For $M = 0$ ($\mathrm{rk}(M) = 0$), the $\mathrm{SO}(3)$-orbit is $\{0\}$. -/
theorem orbit_zero_specialOrthogonalGroup :
    MulAction.orbit (specialOrthogonalGroup (Fin 3) ℝ) (0 : Matrix (Fin 3) (Fin 3) ℝ) =
      {0} ∧ posSqrtMulSelf 0 = 0 ∧ -posSqrtMulSelf 0 = 0 :=
  ⟨by ext M; simp [MulAction.mem_orbit_iff, eq_comm], posSqrtMulSelf_zero, by simp⟩
/-! ### 4. Cone Quotient Bijection -/
/-- Inverse map sending $M \in M(3, \mathbb{R})$ to $[\pm\sqrt{M^{\mathsf{T}} M}]$ by $\det M$. -/
noncomputable def matrixToSignedConeQuotient (M : Matrix (Fin 3) (Fin 3) ℝ) : SignedConeQuotient :=
  if 0 ≤ M.det then ⟦⟨posSqrtMulSelf M, Or.inl (posSqrtMulSelf_mem_posSemidefCone3 M)⟩⟧
  else ⟦⟨-posSqrtMulSelf M, Or.inr (neg_posSqrtMulSelf_mem_negSemidefCone3 M)⟩⟧
theorem matrixToSignedConeQuotient_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    matrixToSignedConeQuotient M =
      if 0 ≤ M.det then ⟦⟨posSqrtMulSelf M, Or.inl (posSqrtMulSelf_mem_posSemidefCone3 M)⟩⟧
      else ⟦⟨-posSqrtMulSelf M, Or.inr (neg_posSqrtMulSelf_mem_negSemidefCone3 M)⟩⟧ := by rfl
@[simp] theorem matrixToSignedConeQuotient_smul (O : specialOrthogonalGroup (Fin 3) ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
  matrixToSignedConeQuotient (O • M) = matrixToSignedConeQuotient M := by
  simp [matrixToSignedConeQuotient_def, det_smul_specialOrthogonal]
/-- Bijection $(\mathcal{C}_+ \cup \mathcal{C}_-)/{\sim} \simeq M(3, \mathbb{R})/\mathrm{SO}(3)$. -/
noncomputable def polarConeQuotientEquiv : SignedConeQuotient ≃ MatrixQuotientSO3 where
  toFun := Quotient.lift (fun P : SignedSemidefCone ↦ (⟦P.1⟧ : MatrixQuotientSO3)) <| by
    rintro P Q (h | ⟨hPdet, hPQ⟩); · exact congrArg Quotient.mk'' h
    have h : (-Q.1).det = 0 := hPQ ▸ hPdet; rw [det_neg_fin_three, neg_eq_zero] at h
    obtain ⟨O, hO⟩ := exists_specialOrthogonal_smul_eq_neg_of_det_eq_zero
      (Q.2.elim isSymm_of_posCone isSymm_of_negCone) h
    exact Quotient.sound ⟨O, by dsimp only; rw [hO, hPQ]⟩
  invFun := Quotient.lift matrixToSignedConeQuotient fun _ M ⟨O, h⟩ ↦
    h ▸ matrixToSignedConeQuotient_smul O M
  left_inv := Quotient.ind fun P ↦ by
    change matrixToSignedConeQuotient P.1 = ⟦P⟧; rw [matrixToSignedConeQuotient_def]
    rcases P.2 with hpos | hneg
    · have hdet : 0 ≤ P.1.det := hpos.det_nonneg; split_ifs
      congr 1; exact Subtype.ext (posSqrt_of_posCone hpos)
    · have hdet := det_nonpos_of_negCone hneg; split_ifs with h0
      · exact Quotient.sound (Or.inr ⟨by simp [le_antisymm hdet h0], posSqrt_of_negCone hneg⟩)
      · congr 1; exact Subtype.ext (by simp [posSqrt_of_negCone hneg])
  right_inv := Quotient.ind fun M ↦ by
    change Quotient.lift _ _ (matrixToSignedConeQuotient M) = (⟦M⟧ : MatrixQuotientSO3)
    rw [matrixToSignedConeQuotient_def]; split_ifs with hdet
    · obtain ⟨O, hO, hM⟩ := exists_specialOrthogonal_mul_posSqrtMulSelf hdet
      exact Quotient.sound ⟨⟨O, hO⟩⁻¹, by dsimp only; rw [inv_smul_eq_iff]; exact hM⟩
    · obtain ⟨O, hO, hM⟩ := exists_specialOrthogonal_mul_neg_posSqrtMulSelf (le_of_not_ge hdet)
      exact Quotient.sound ⟨⟨O, hO⟩⁻¹, by dsimp only; rw [inv_smul_eq_iff]; exact hM⟩
@[simp] theorem polarConeQuotientEquiv_mk (P : SignedSemidefCone) :
    polarConeQuotientEquiv ⟦P⟧ = ⟦P.1⟧ := by rfl
@[simp] theorem polarConeQuotientEquiv_symm_mk (M : Matrix (Fin 3) (Fin 3) ℝ) :
    polarConeQuotientEquiv.symm ⟦M⟧ = matrixToSignedConeQuotient M := by rfl
end Papers.arxiv_2507_06104
