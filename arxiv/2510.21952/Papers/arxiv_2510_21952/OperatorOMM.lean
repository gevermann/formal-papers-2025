module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Samuel Zhou, Gregory W.
   Wornell, "Revisiting Orbital Minimization Method for Neural Operator Decomposition",
   arXiv:2510.21952 (v1), https://arxiv.org/abs/2510.21952. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21952.Defs
public import PaperLib.Analysis.Approximation.L2SamplingWidth.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Operator OMM and Spectral-Gap Consistency

This module formalizes the operator-level theory of the orbital minimization method (OMM) under
standard Lean axioms:

1. Specialization of `opOmmObj` to `p = 1` (`opOmmOneObj`), reduction to the matrix binomial
   objective `ommBinomialObj`, and the isometric equivalence between `L^2(count)` on `Fin d` and
   `EuclideanSpace ℝ (Fin d)` via `MeasureTheory.euclideanSpaceLpTwoCountLI`.
2. Infinite-dimensional operator OMM-`p` spectral-gap consistency (`opOmmObj_spectralGap_ge`,
   `opOmmObj_spectralGap_apply_eigenbasis`, `opOmmObj_spectralGap_eq_iff`) together with a
   non-vacuity witness on `ℓ²(ℕ, ℝ)` (`exists_infDim_operator_omm_witness`).

## Source correspondence

Formalizes Sections 2.3 of `neurips_2025.tex`
(`arXiv:2510.21952v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_21952

open Matrix Finset InnerProductSpace
open scoped InnerProductSpace

/-! ### 1. Operator OMM-1 Specialization and Matrix / L^2(count) Equivalence -/

section SpecializationAndEquiv

/-- For `p = 1`, the general operator OMM-`p` objective specializes to `opOmmOneObj`. -/
theorem opOmmObj_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (T : H →ₗ[ℝ] H) (f : κ → H) :
    opOmmObj T 1 f = opOmmOneObj T f := by
  rw [opOmmObj_def, opOmmOneObj_def]
  have hsum :
      (∑ j ∈ Finset.Icc 1 (2 * 1),
        ((-1 : ℝ) ^ j * (Nat.choose (2 * 1) j : ℝ)) • (secondMoment f f) ^ (j - 1)) =
      (-2 : ℝ) • (1 : Matrix κ κ ℝ) + secondMoment f f := by
    have hIcc : Finset.Icc 1 (2 * 1) = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide)]
    norm_num
  rw [hsum, add_mul, smul_mul_assoc, one_mul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul]

private lemma secondMoment_toLp_col {ι κ : Type*} [Fintype ι]
    (V W : Matrix ι κ ℝ) :
    secondMoment (fun i ↦ WithLp.toLp 2 (fun r ↦ V r i))
      (fun j ↦ WithLp.toLp 2 (fun r ↦ W r j)) = Vᵀ * W := by
  ext i j
  simp [secondMoment_apply, PiLp.inner_apply, Matrix.mul_apply, mul_comm]

private lemma toEuclideanLin_toLp_col {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) (j : κ) :
    Matrix.toEuclideanLin A (WithLp.toLp 2 (fun r ↦ V r j)) =
      WithLp.toLp 2 (fun r ↦ (A * V) r j) := by
  ext r
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.mul_apply,
    dotProduct]

/-- On `EuclideanSpace ℝ ι` with a linear map induced by `A : Matrix ι ι ℝ` and column vectors
of `V : Matrix ι κ ℝ`, the operator OMM-`p` objective equals `ommBinomialObj p A V`. -/
theorem opOmmObj_matrix_eq_ommBinomialObj {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ℕ) (A : Matrix ι ι ℝ) (V : Matrix ι κ ℝ) :
    opOmmObj (Matrix.toEuclideanLin A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
      p (fun i ↦ WithLp.toLp 2 (fun r ↦ V r i)) = ommBinomialObj p A V := by
  rw [opOmmObj_def, ommBinomialObj_def]
  have hcomp :
      (Matrix.toEuclideanLin A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) ∘
        (fun i ↦ WithLp.toLp 2 (fun r ↦ V r i)) =
      fun j ↦ WithLp.toLp 2 (fun r ↦ (A * V) r j) := by
    funext j
    exact toEuclideanLin_toLp_col A V j
  rw [hcomp, secondMoment_toLp_col V V, secondMoment_toLp_col V (A * V), Matrix.mul_assoc]

/-- Conjugating an operator and tuple by a linear isometric equivalence preserves `opOmmObj`. -/
theorem opOmmObj_linearIsometryEquiv_conj {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : H₁ ≃ₗᵢ[ℝ] H₂) (T : H₂ →ₗ[ℝ] H₂) (p : ℕ) (f : κ → H₂) :
    opOmmObj (e.symm.toLinearMap ∘ₗ T ∘ₗ e.toLinearMap) p (e.symm ∘ f) = opOmmObj T p f := by
  rw [opOmmObj_def, opOmmObj_def]
  have hM : secondMoment (e.symm ∘ f) (e.symm ∘ f) = secondMoment f f := by
    ext i j
    simp [secondMoment_apply, LinearIsometryEquiv.inner_map_map]
  have hN :
      secondMoment (e.symm ∘ f)
        ((e.symm.toLinearMap ∘ₗ T ∘ₗ e.toLinearMap) ∘ (e.symm ∘ f)) =
      secondMoment f (T ∘ f) := by
    ext i j
    simp [secondMoment_apply, LinearIsometryEquiv.inner_map_map]
  rw [hM, hN]

/-- Under `MeasureTheory.euclideanSpaceLpTwoCountLI ℝ d`, the operator OMM-`p` objective on
`L^2(Fin d, count)` equals `ommBinomialObj p A V`. -/
theorem opOmmObj_lp_count_eq {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (p : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (V : Matrix (Fin d) κ ℝ) :
    opOmmObj
      ((MeasureTheory.euclideanSpaceLpTwoCountLI ℝ d).toLinearMap ∘ₗ
        (Matrix.toEuclideanLin A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ∘ₗ
        (MeasureTheory.euclideanSpaceLpTwoCountLI ℝ d).symm.toLinearMap)
      p (fun i ↦ MeasureTheory.euclideanSpaceLpTwoCountLI ℝ d
        (WithLp.toLp 2 (fun r ↦ V r i))) =
      ommBinomialObj p A V := by
  simpa [Function.comp_def] using
    (opOmmObj_linearIsometryEquiv_conj (MeasureTheory.euclideanSpaceLpTwoCountLI ℝ d).symm
      (Matrix.toEuclideanLin A) p (fun i ↦ WithLp.toLp 2 (fun r ↦ V r i))).trans
      (opOmmObj_matrix_eq_ommBinomialObj p A V)

end SpecializationAndEquiv

/-! ### 2. Infinite-Dimensional Operator OMM-p Spectral-Gap Consistency -/

section SpectralGapConsistency

/-- Trace of `(M[f, f] ^ r) * M[f, g]` equals `∑ i, ⟪(F ^ r) (f i), g i⟫_ℝ`, where `F` is the
sum of rank-one operators `rankOne ℝ (f i) (f i)`. -/
theorem pow_secondMoment_mul_trace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℕ}
    (f g : Fin k → H) (r : ℕ) :
    let F : H →L[ℝ] H := ∑ i : Fin k, InnerProductSpace.rankOne ℝ (f i) (f i)
    ((secondMoment f f) ^ r * secondMoment f g).trace =
      ∑ i : Fin k, ⟪(F ^ r) (f i), g i⟫_ℝ := by
  intro F
  suffices h : ∀ i j : Fin k,
      ((secondMoment f f) ^ r * secondMoment f g) i j = ⟪(F ^ r) (f i), g j⟫_ℝ by
    simp [Matrix.trace, Matrix.diag, h]
  induction r with
  | zero =>
    intro i j
    simp [secondMoment_apply]
  | succ r ih =>
    intro i j
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [ih, secondMoment_apply]
    have hF_apply : F (f i) = ∑ l : Fin k, ⟪f i, f l⟫_ℝ • f l := by
      simp [F, InnerProductSpace.rankOne_apply, real_inner_comm]
    rw [pow_succ, mul_apply_eq_comp, hF_apply, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, inner_smul_left]
    simp

/-- Expresses `∑ i, ⟪f i, Q (f i)⟫_ℝ` in terms of an orthonormal eigenbasis `u` with eigenvalues
`μ` for `∑ i, ⟪f i, ·⟫_ℝ • f i` that spans `f`. -/
theorem sum_inner_apply_self_eq_eigen {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k m : ℕ} (f : Fin k → H) (u : Fin m → H) (μ : Fin m → ℝ)
    (hu_orth : Orthonormal ℝ u)
    (hu_eig : ∀ b : Fin m, (∑ i : Fin k, ⟪f i, u b⟫_ℝ • f i) = μ b • u b)
    (hf_exp : ∀ i : Fin k, f i = ∑ a : Fin m, ⟪u a, f i⟫_ℝ • u a)
    (Q : H →L[ℝ] H) :
    ∑ i : Fin k, ⟪f i, Q (f i)⟫_ℝ = ∑ a : Fin m, μ a * ⟪u a, Q (u a)⟫_ℝ := by
  classical
  have hgram : ∀ a b : Fin m,
      (∑ i : Fin k, ⟪u a, f i⟫_ℝ * ⟪u b, f i⟫_ℝ) = if a = b then μ a else 0 := by
    intro a b
    have h1 : (∑ i : Fin k, ⟪u a, f i⟫_ℝ * ⟪u b, f i⟫_ℝ) =
        ⟪u a, ∑ i : Fin k, ⟪f i, u b⟫_ℝ • f i⟫_ℝ := by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, real_inner_comm (u b) (f i), mul_comm]
    rw [h1, hu_eig b, inner_smul_right, orthonormal_iff_ite.mp hu_orth a b]
    split_ifs with hab
    · simp [hab]
    · simp
  calc
    ∑ i : Fin k, ⟪f i, Q (f i)⟫_ℝ
      = ∑ i : Fin k, ⟪∑ a : Fin m, ⟪u a, f i⟫_ℝ • u a,
          Q (∑ b : Fin m, ⟪u b, f i⟫_ℝ • u b)⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => rw [hf_exp i]
    _ = ∑ i : Fin k, ∑ a : Fin m, ∑ b : Fin m,
          (⟪u a, f i⟫_ℝ * ⟪u b, f i⟫_ℝ) * ⟪u a, Q (u b)⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sum_inner]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_sum, inner_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [inner_smul_left, map_smul, inner_smul_right, starRingEnd_apply, star_trivial]
        ring
    _ = ∑ a : Fin m, ∑ b : Fin m,
          (∑ i : Fin k, ⟪u a, f i⟫_ℝ * ⟪u b, f i⟫_ℝ) * ⟪u a, Q (u b)⟫_ℝ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_mul]
    _ = ∑ a : Fin m, μ a * ⟪u a, Q (u a)⟫_ℝ := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp_rw [hgram]
        simp

/-- Diagonalizes the finite rank-one sum `∑ i, rankOne ℝ (f i) (f i)` on
`Submodule.span ℝ (Set.range f)` via a finite orthonormal eigenbasis `u` of length `m ≤ k` with
nonnegative eigenvalues `μ`. -/
theorem exists_diag_span {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℕ} (f : Fin k → H) :
    ∃ (m : ℕ) (_hm : m ≤ k) (u : Fin m → H) (μ : Fin m → ℝ),
      Orthonormal ℝ u ∧ (∀ a, u a ∈ Submodule.span ℝ (Set.range f)) ∧ (∀ a, 0 ≤ μ a) ∧
      (∀ a, (∑ i : Fin k, InnerProductSpace.rankOne ℝ (f i) (f i)) (u a) = μ a • u a) ∧
      (∀ i : Fin k, f i = ∑ a : Fin m, ⟪u a, f i⟫_ℝ • u a) ∧
      (∀ w ∈ Submodule.span ℝ (Set.range f), w = ∑ a : Fin m, ⟪u a, w⟫_ℝ • u a) := by
  classical
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range f)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  have hle : Module.finrank ℝ S ≤ k := by
    have h1 := finrank_span_le_card (R := ℝ) (Set.range f)
    have h2 : (Set.range f).toFinset.card ≤ k := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans_eq (Fintype.card_fin k)
    exact h1.trans h2
  let F : H →L[ℝ] H := ∑ i : Fin k, InnerProductSpace.rankOne ℝ (f i) (f i)
  have hF_mem : ∀ x ∈ S, F x ∈ S := fun x _ ↦ by
    simp only [F, sum_apply, InnerProductSpace.rankOne_apply]
    exact Submodule.sum_mem S fun i _ ↦
      Submodule.smul_mem S _ (Submodule.subset_span ⟨i, rfl⟩)
  let F_S : S →ₗ[ℝ] S := F.toLinearMap.restrict hF_mem
  have hFS_symm : F_S.IsSymmetric := fun x y ↦ by
    simp only [Submodule.coe_inner, F_S, LinearMap.restrict_apply,
      ContinuousLinearMap.coe_coe, F, sum_apply, InnerProductSpace.rankOne_apply,
      inner_sum, sum_inner, inner_smul_right, inner_smul_left,
      starRingEnd_apply, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm (x : H) (f i), mul_comm]
  have hFS_pos : F_S.IsPositive := ⟨hFS_symm, fun x ↦ by
    simp only [RCLike.re_to_real, Submodule.coe_inner, F_S, LinearMap.restrict_apply,
      ContinuousLinearMap.coe_coe, F, sum_apply, InnerProductSpace.rankOne_apply,
      sum_inner, inner_smul_left, starRingEnd_apply, star_trivial]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _⟩
  let m := Module.finrank ℝ S
  let u₀ : OrthonormalBasis (Fin m) ℝ S := hFS_symm.eigenvectorBasis rfl
  let μ : Fin m → ℝ := hFS_symm.eigenvalues rfl
  refine ⟨m, hle, fun a ↦ (u₀ a : H), μ, S.subtypeₗᵢ.orthonormal_comp_iff.mpr u₀.orthonormal,
    fun a ↦ (u₀ a).2, fun a ↦ hFS_pos.nonneg_eigenvalues rfl a,
    fun a ↦ ?_, fun i ↦ ?_, fun w hw ↦ ?_⟩
  · have h := congrArg Subtype.val (hFS_symm.apply_eigenvectorBasis rfl a)
    simpa only [u₀, μ, F_S, F, LinearMap.restrict_apply, ContinuousLinearMap.coe_coe,
      Submodule.coe_smul_of_tower, RCLike.ofReal_real_eq_id, id_eq] using h
  · have h := congrArg Subtype.val
      (u₀.sum_repr' ⟨f i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simpa using h.symm
  · have h := congrArg Subtype.val (u₀.sum_repr' ⟨w, hw⟩)
    simpa using h.symm

/-- Evaluates `opOmmObj T p f` in terms of an orthonormal eigenbasis `u` with eigenvalues `μ` of
the rank-one sum `∑ i, rankOne ℝ (f i) (f i)` spanning `f`. -/
theorem opOmmObj_eq_sum_eigen {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {k m : ℕ} (T : H →L[ℝ] H)
    (hT_sa : IsSelfAdjoint T) (p : ℕ) (f : Fin k → H) (u : Fin m → H) (μ : Fin m → ℝ)
    (hu_orth : Orthonormal ℝ u)
    (hu_eig : ∀ a, (∑ i : Fin k, InnerProductSpace.rankOne ℝ (f i) (f i)) (u a) = μ a • u a)
    (hf_exp : ∀ i : Fin k, f i = ∑ a : Fin m, ⟪u a, f i⟫_ℝ • u a) :
    opOmmObj (T : H →ₗ[ℝ] H) p f =
      ∑ a : Fin m, ((1 - μ a) ^ (2 * p) - 1) * ⟪u a, T (u a)⟫_ℝ := by
  let F : H →L[ℝ] H := ∑ i : Fin k, InnerProductSpace.rankOne ℝ (f i) (f i)
  have hu_pow : ∀ (r : ℕ) (a : Fin m), (F ^ r) (u a) = (μ a ^ r) • u a := by
    intro r a
    induction r with
    | zero => simp
    | succ r ih =>
      have hFu : F (u a) = μ a • u a := hu_eig a
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hFu, smul_smul, mul_comm, ← pow_succ']
  have hF_apply : ∀ a : Fin m, (∑ i : Fin k, ⟪f i, u a⟫_ℝ • f i) = μ a • u a := by
    intro a
    simpa [F, sum_apply, InnerProductSpace.rankOne_apply] using hu_eig a
  have htr : ∀ r : ℕ,
      ((secondMoment f f) ^ r * secondMoment f ((T : H →ₗ[ℝ] H) ∘ f)).trace =
        ∑ a : Fin m, μ a ^ (r + 1) * ⟪u a, T (u a)⟫_ℝ := by
    intro r
    rw [pow_secondMoment_mul_trace f ((T : H →ₗ[ℝ] H) ∘ f) r]
    have h1 : ∀ i : Fin k,
        ⟪(F ^ r) (f i), ((T : H →ₗ[ℝ] H) ∘ f) i⟫_ℝ = ⟪f i, (T ∘L F ^ r) (f i)⟫_ℝ := by
      intro i
      change ⟪(F ^ r) (f i), T (f i)⟫_ℝ = ⟪f i, T ((F ^ r) (f i))⟫_ℝ
      have hsym : ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := hT_sa.isSymmetric
      rw [← hsym ((F ^ r) (f i)) (f i), real_inner_comm]
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
    rw [sum_inner_apply_self_eq_eigen f u μ hu_orth hF_apply hf_exp (T ∘L F ^ r)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, hu_pow r a, map_smul, inner_smul_right,
      ← mul_assoc, ← pow_succ']
  rw [opOmmObj_def, Finset.sum_mul, Matrix.trace_sum]
  simp_rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpow : ∀ j ∈ Finset.Icc 1 (2 * p),
      (-1 : ℝ) ^ j * (Nat.choose (2 * p) j : ℝ) * (μ a ^ (j - 1 + 1) * ⟪u a, T (u a)⟫_ℝ) =
      ((-1 : ℝ) ^ j * (Nat.choose (2 * p) j : ℝ) * μ a ^ j) * ⟪u a, T (u a)⟫_ℝ := by
    intro j hj
    rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1]
    ring
  rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul]
  congr 1
  have hbin := add_pow (-(μ a)) (1 : ℝ) (2 * p)
  have hsum : ∑ j ∈ Finset.range (2 * p + 1), (-μ a) ^ j * (Nat.choose (2 * p) j : ℝ) =
      (1 - μ a) ^ (2 * p) := by
    simpa [add_comm, sub_eq_add_neg, mul_comm, one_pow] using hbin.symm
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (2 * p)),
    zero_add, Nat.succ_eq_add_one, ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc] at hsum
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hsum
  have hshift :
      ∑ j ∈ Finset.Icc 1 (2 * p),
        (-1 : ℝ) ^ j * (Nat.choose (2 * p) j : ℝ) * μ a ^ j =
      ∑ j ∈ Finset.Icc 1 (2 * p), (-μ a) ^ j * (Nat.choose (2 * p) j : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  rw [hshift]
  linarith

/-- Any element `w` in the span of a finite orthonormal family `φ` equals its Fourier expansion
`∑ i, ⟪φ i, w⟫_ℝ • φ i`. -/
theorem span_mem_eq_sum_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {k : ℕ} {φ : Fin k → H} (hφ : Orthonormal ℝ φ) {w : H}
    (hw : w ∈ Submodule.span ℝ (Set.range φ)) :
    w = ∑ i : Fin k, ⟪φ i, w⟫_ℝ • φ i := by
  set x_par : H := ∑ i : Fin k, ⟪φ i, w⟫_ℝ • φ i
  have hx_par_mem : x_par ∈ Submodule.span ℝ (Set.range φ) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hz_mem : w - x_par ∈ Submodule.span ℝ (Set.range φ) :=
    Submodule.sub_mem _ hw hx_par_mem
  have hz_orth : w - x_par ∈ (Submodule.span ℝ (Set.range φ))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      simp [x_par, inner_sub_right, inner_sum, inner_smul_right, orthonormal_iff_ite.mp hφ j]
    | zero => simp
    | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]
  have hzz : ⟪w - x_par, w - x_par⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal hz_mem hz_orth
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzz)

/-- Spectral-gap upper bound on the Rayleigh quotient `⟪u a, T (u a)⟫_ℝ` for unit vectors `u a`
in terms of projections onto eigenvectors `φ`. -/
theorem inner_self_decomp_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {k m : ℕ}
    (T : H →L[ℝ] H) (hT_sa : IsSelfAdjoint T)
    (φ : Fin k → H) (hφ : Orthonormal ℝ φ) (lam : Fin k → ℝ)
    (hlam_eig : ∀ i, T (φ i) = lam i • φ i)
    (Λ : ℝ) (h_orth_le : ∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, T y⟫_ℝ ≤ Λ * ‖y‖ ^ 2)
    (u : Fin m → H) (hu_orth : Orthonormal ℝ u) :
    ∀ a : Fin m,
      ⟪u a, T (u a)⟫_ℝ ≤
        ∑ i : Fin k, lam i * ⟪φ i, u a⟫_ℝ ^ 2 +
          Λ * (1 - ∑ i : Fin k, ⟪φ i, u a⟫_ℝ ^ 2) := by
  intro a
  let V := Submodule.span ℝ (Set.range φ)
  let x_par : H := ∑ i : Fin k, ⟪φ i, u a⟫_ℝ • φ i
  let x_perp : H := u a - x_par
  have hx_par_mem : x_par ∈ V := Submodule.sum_mem V fun i _ ↦
    Submodule.smul_mem V _ (Submodule.subset_span ⟨i, rfl⟩)
  have hTx_par : T x_par = ∑ i : Fin k, (lam i * ⟪φ i, u a⟫_ℝ) • φ i := by
    simp only [x_par, map_sum, map_smul, hlam_eig, smul_smul, mul_comm]
  have hTx_par_mem : T x_par ∈ V := by
    rw [hTx_par]
    exact Submodule.sum_mem V fun i _ ↦
      Submodule.smul_mem V _ (Submodule.subset_span ⟨i, rfl⟩)
  have hx_perp_mem : x_perp ∈ Vᗮ := by
    rw [Submodule.mem_orthogonal]
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      simp [x_perp, x_par, inner_sub_right, inner_sum, inner_smul_right,
        orthonormal_iff_ite.mp hφ i]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have h_orth1 : ⟪x_perp, T x_par⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal hTx_par_mem hx_perp_mem
  have h_orth2 : ⟪x_par, T x_perp⟫_ℝ = 0 := by
    have hsym : ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := hT_sa.isSymmetric
    rw [← hsym x_par x_perp, real_inner_comm]
    exact h_orth1
  have hx_split : u a = x_par + x_perp := by simp [x_perp]
  have hT_split : ⟪u a, T (u a)⟫_ℝ = ⟪x_par, T x_par⟫_ℝ + ⟪x_perp, T x_perp⟫_ℝ := by
    conv_lhs => rw [hx_split, map_add, inner_add_left, inner_add_right, inner_add_right,
      h_orth1, h_orth2]
    ring
  have h_par_val : ⟪x_par, T x_par⟫_ℝ = ∑ i : Fin k, lam i * ⟪φ i, u a⟫_ℝ ^ 2 := by
    rw [hTx_par, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, inner_sum]
    simp_rw [inner_smul_right, orthonormal_iff_ite.mp hφ i]
    simp [sq, mul_left_comm]
  have h_perp_norm : ‖x_perp‖ ^ 2 = 1 - ∑ i : Fin k, ⟪φ i, u a⟫_ℝ ^ 2 := by
    have h_orth_par_perp : ⟪x_par, x_perp⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hx_par_mem hx_perp_mem
    have h_par_norm : ‖x_par‖ ^ 2 = ∑ i : Fin k, ⟪φ i, u a⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, inner_sum]
      simp_rw [inner_smul_right, orthonormal_iff_ite.mp hφ i]
      simp [sq]
    have hpyth : ‖u a‖ ^ 2 = ‖x_par‖ ^ 2 + ‖x_perp‖ ^ 2 := by
      conv_lhs => rw [hx_split]
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real h_orth_par_perp
    rw [hu_orth.norm_eq_one a, one_pow, h_par_norm] at hpyth
    linarith
  have h_perp_le := h_orth_le x_perp hx_perp_mem
  rw [h_perp_norm] at h_perp_le
  linarith

private lemma sum_u_inner_T_le_decomp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {k m : ℕ}
    (T : H →L[ℝ] H) (hT_sa : IsSelfAdjoint T)
    (φ : Fin k → H) (hφ : Orthonormal ℝ φ) (lam : Fin k → ℝ)
    (hlam_eig : ∀ i, T (φ i) = lam i • φ i)
    (Λ : ℝ) (h_orth_le : ∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, T y⟫_ℝ ≤ Λ * ‖y‖ ^ 2)
    (u : Fin m → H) (hu_orth : Orthonormal ℝ u) :
    ∑ a : Fin m, ⟪u a, T (u a)⟫_ℝ ≤
      ∑ i : Fin k, (lam i - Λ) * (∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2) + Λ * (m : ℝ) := by
  have h1 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
    inner_self_decomp_le T hT_sa φ hφ lam hlam_eig Λ h_orth_le u hu_orth a
  have h_rearrange :
      ∑ a : Fin m, (∑ i : Fin k, lam i * ⟪φ i, u a⟫_ℝ ^ 2 +
          Λ * (1 - ∑ i : Fin k, ⟪φ i, u a⟫_ℝ ^ 2)) =
      ∑ i : Fin k, (lam i - Λ) * (∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2) + Λ * (m : ℝ) := by
    calc
      ∑ a : Fin m, (∑ i : Fin k, lam i * ⟪φ i, u a⟫_ℝ ^ 2 +
          Λ * (1 - ∑ i : Fin k, ⟪φ i, u a⟫_ℝ ^ 2))
        = (∑ a : Fin m, ∑ i : Fin k, lam i * ⟪φ i, u a⟫_ℝ ^ 2) +
            Λ * ((m : ℝ) - ∑ a : Fin m, ∑ i : Fin k, ⟪φ i, u a⟫_ℝ ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ = (∑ i : Fin k, lam i * ∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2) +
            Λ * ((m : ℝ) - ∑ i : Fin k, ∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2) := by
            congr 1
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
            · rw [Finset.sum_comm]
      _ = ∑ i : Fin k, (lam i - Λ) * (∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2) + Λ * (m : ℝ) := by
            simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
            ring
  exact h1.trans_eq h_rearrange

/-- Ky Fan-type spectral-gap upper bound `∑ a, ⟪u a, T (u a)⟫_ℝ ≤ ∑ i, lam i` for any `m ≤ k`
orthonormal vectors `u`. -/
theorem sum_u_inner_T_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {k m : ℕ} (hm : m ≤ k)
    (T : H →L[ℝ] H) (hT_sa : IsSelfAdjoint T)
    (φ : Fin k → H) (hφ : Orthonormal ℝ φ) (lam : Fin k → ℝ)
    (hlam_eig : ∀ i, T (φ i) = lam i • φ i)
    (Λ : ℝ) (hΛ_nonneg : 0 ≤ Λ) (hlam_gap : ∀ i, Λ ≤ lam i)
    (h_orth_le : ∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, T y⟫_ℝ ≤ Λ * ‖y‖ ^ 2)
    (u : Fin m → H) (hu_orth : Orthonormal ℝ u) :
    ∑ a : Fin m, ⟪u a, T (u a)⟫_ℝ ≤ ∑ i : Fin k, lam i := by
  have h1 := sum_u_inner_T_le_decomp T hT_sa φ hφ lam hlam_eig Λ h_orth_le u hu_orth
  have hs_le : ∀ i : Fin k, ∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2 ≤ 1 := by
    intro i
    have hbes := hu_orth.sum_inner_products_le (φ i) (s := Finset.univ)
    simpa [real_inner_comm, hφ.norm_eq_one i] using hbes
  have h2 :
      ∑ i : Fin k, (lam i - Λ) * (∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2) + Λ * (m : ℝ) ≤
      ∑ i : Fin k, (lam i - Λ) * 1 + Λ * (k : ℝ) := by
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_
    · exact mul_le_mul_of_nonneg_left (hs_le i) (sub_nonneg.mpr (hlam_gap i))
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hΛ_nonneg
  have h3 : ∑ i : Fin k, (lam i - Λ) * 1 + Λ * (k : ℝ) = ∑ i : Fin k, lam i := by
    simp [mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    ring
  exact h1.trans (h2.trans_eq h3)

/-- Global lower bound of the infinite-dimensional operator OMM-`p` objective under a spectral
gap above `Λ`: for all `1 ≤ p` and all `f : Fin k → H`, `-(∑ i, lam i) ≤ opOmmObj T p f`. -/
theorem opOmmObj_spectralGap_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {k : ℕ} (T : H →L[ℝ] H) (hT_sa : IsSelfAdjoint T)
    (hT_pos : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) (φ : Fin k → H) (hφ : Orthonormal ℝ φ)
    (lam : Fin k → ℝ) (hlam_eig : ∀ i, T (φ i) = lam i • φ i)
    (Λ : ℝ) (hΛ_nonneg : 0 ≤ Λ) (hlam_gap : ∀ i, Λ < lam i)
    (h_orth_le : ∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, T y⟫_ℝ ≤ Λ * ‖y‖ ^ 2)
    {p : ℕ} (_hp : 1 ≤ p) (f : Fin k → H) :
    -(∑ i : Fin k, lam i) ≤ opOmmObj (T : H →ₗ[ℝ] H) p f := by
  obtain ⟨m, hm, u, μ, hu_orth, _, _, hu_eig, hf_exp, _⟩ := exists_diag_span f
  rw [opOmmObj_eq_sum_eigen T hT_sa p f u μ hu_orth hu_eig hf_exp]
  have h_ge : -(∑ a : Fin m, ⟪u a, T (u a)⟫_ℝ) ≤
      ∑ a : Fin m, ((1 - μ a) ^ (2 * p) - 1) * ⟪u a, T (u a)⟫_ℝ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hnonneg : 0 ≤ (1 - μ a) ^ (2 * p) := Even.pow_nonneg (even_two_mul p) _
    have hTu : 0 ≤ ⟪u a, T (u a)⟫_ℝ := hT_pos (u a)
    nlinarith
  have h_top := sum_u_inner_T_le hm T hT_sa φ hφ lam hlam_eig Λ hΛ_nonneg
    (fun i ↦ (hlam_gap i).le) h_orth_le u hu_orth
  linarith

/-- On an orthonormal eigenbasis `φ`, the operator OMM-`p` objective achieves `-(∑ i, lam i)`
for every `1 ≤ p`. -/
theorem opOmmObj_spectralGap_apply_eigenbasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℕ} (T : H →ₗ[ℝ] H) (φ : Fin k → H) (hφ : Orthonormal ℝ φ)
    (lam : Fin k → ℝ) (hlam_eig : ∀ i, T (φ i) = lam i • φ i) {p : ℕ} (hp : 1 ≤ p) :
    opOmmObj T p φ = -(∑ i : Fin k, lam i) := by
  classical
  rw [opOmmObj_def]
  have hM : secondMoment φ φ = 1 := by
    ext i j
    simp [secondMoment_apply, orthonormal_iff_ite.mp hφ i j, Matrix.one_apply]
  have hN : secondMoment φ (T ∘ φ) = Matrix.diagonal lam := by
    ext i j
    simp only [secondMoment_apply, Function.comp_apply, hlam_eig, inner_smul_right,
      orthonormal_iff_ite.mp hφ i j, Matrix.diagonal_apply]
    split_ifs with h <;> simp [h]
  rw [hM]
  simp_rw [one_pow, ← Finset.sum_smul]
  rw [smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul, hN, Matrix.trace_diagonal]
  have hbin := add_pow (-1 : ℝ) (1 : ℝ) (2 * p)
  have hp0 : 2 * p ≠ 0 := by omega
  have hzero : (-1 + 1 : ℝ) ^ (2 * p) = 0 := by simp [hp0]
  rw [hzero, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (2 * p)),
    zero_add, Nat.succ_eq_add_one, ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc] at hbin
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_pow] at hbin
  have hcoef :
      ∑ j ∈ Finset.Icc 1 (2 * p), (-1 : ℝ) ^ j * (Nat.choose (2 * p) j : ℝ) = -1 := by
    linarith
  rw [hcoef, neg_one_mul]

/-- Characterization of global minimizers of the infinite-dimensional operator OMM-`p` objective:
under the spectral gap, `opOmmObj T p f = -(∑ i, lam i)` iff the rank-1 sum of `f` equals
the orthogonal projection onto `span (Set.range φ)`. -/
theorem opOmmObj_spectralGap_eq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {k : ℕ} (T : H →L[ℝ] H) (hT_sa : IsSelfAdjoint T)
    (hT_pos : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ) (φ : Fin k → H) (hφ : Orthonormal ℝ φ)
    (lam : Fin k → ℝ) (hlam_eig : ∀ i, T (φ i) = lam i • φ i)
    (Λ : ℝ) (hΛ_nonneg : 0 ≤ Λ) (hlam_gap : ∀ i, Λ < lam i)
    (h_orth_le : ∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, T y⟫_ℝ ≤ Λ * ‖y‖ ^ 2)
    {p : ℕ} (hp : 1 ≤ p) (f : Fin k → H) :
    opOmmObj (T : H →ₗ[ℝ] H) p f = -(∑ i : Fin k, lam i) ↔
      ∑ i : Fin k, InnerProductSpace.rankOne ℝ (f i) (f i) =
        ∑ i : Fin k, InnerProductSpace.rankOne ℝ (φ i) (φ i) := by
  classical
  let F : H →L[ℝ] H := ∑ i : Fin k, InnerProductSpace.rankOne ℝ (f i) (f i)
  let Pφ : H →L[ℝ] H := ∑ i : Fin k, InnerProductSpace.rankOne ℝ (φ i) (φ i)
  constructor
  · intro heq
    obtain ⟨m, hm, u, μ, hu_orth, hu_mem, _, hu_eig, hf_exp, hw_exp⟩ := exists_diag_span f
    have heval := opOmmObj_eq_sum_eigen T hT_sa p f u μ hu_orth hu_eig hf_exp
    have h_ge : -(∑ a : Fin m, ⟪u a, T (u a)⟫_ℝ) ≤ opOmmObj (T : H →ₗ[ℝ] H) p f := by
      rw [heval, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have hnonneg : 0 ≤ (1 - μ a) ^ (2 * p) := Even.pow_nonneg (even_two_mul p) _
      have hTu : 0 ≤ ⟪u a, T (u a)⟫_ℝ := hT_pos (u a)
      nlinarith
    have h_u_top := sum_u_inner_T_le hm T hT_sa φ hφ lam hlam_eig Λ hΛ_nonneg
      (fun i ↦ (hlam_gap i).le) h_orth_le u hu_orth
    have h_eq1 : opOmmObj (T : H →ₗ[ℝ] H) p f = -(∑ a : Fin m, ⟪u a, T (u a)⟫_ℝ) := by
      linarith
    have h_eq2 : ∑ a : Fin m, ⟪u a, T (u a)⟫_ℝ = ∑ i : Fin k, lam i := by linarith
    have hs_eq : ∀ i : Fin k, ∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2 = 1 := by
      have h_le_chain :=
        sum_u_inner_T_le_decomp T hT_sa φ hφ lam hlam_eig Λ h_orth_le u hu_orth
      have h_diff :
          ∑ i : Fin k, (lam i - Λ) * (1 - ∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2) +
            Λ * ((k : ℝ) - m) ≤ 0 := by
        have h_ident :
            ∑ i : Fin k, (lam i - Λ) * (1 - ∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2) +
              Λ * ((k : ℝ) - m) =
            (∑ i : Fin k, lam i) -
              (∑ i : Fin k, (lam i - Λ) * (∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2) + Λ * (m : ℝ)) := by
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        linarith
      have h_term_nonneg : ∀ i : Fin k,
          0 ≤ (lam i - Λ) * (1 - ∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2) := by
        intro i
        have hbes : ∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2 ≤ 1 := by
          simpa [real_inner_comm, hφ.norm_eq_one i] using
            hu_orth.sum_inner_products_le (φ i) (s := Finset.univ)
        exact mul_nonneg (sub_nonneg.mpr (hlam_gap i).le) (sub_nonneg.mpr hbes)
      have h_k_m_nonneg : 0 ≤ Λ * ((k : ℝ) - m) :=
        mul_nonneg hΛ_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hm))
      have h_sum_zero :
          ∑ i : Fin k, (lam i - Λ) * (1 - ∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2) = 0 := by
        have hsum_nonneg : 0 ≤ ∑ i : Fin k,
            (lam i - Λ) * (1 - ∑ a : Fin m, ⟪φ i, u a⟫_ℝ ^ 2) :=
          Finset.sum_nonneg fun i _ ↦ h_term_nonneg i
        linarith
      intro i
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ h_term_nonneg j).mp
        h_sum_zero i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi0 with hgap0 | hs0
      · linarith [hlam_gap i]
      · linarith
    have hφ_mem : ∀ i : Fin k, φ i ∈ Submodule.span ℝ (Set.range f) := by
      intro i
      have h_norm_zero : ‖φ i - ∑ a : Fin m, ⟪u a, φ i⟫_ℝ • u a‖ ^ 2 = 0 := by
        have hcross : ⟪φ i, ∑ a : Fin m, ⟪u a, φ i⟫_ℝ • u a⟫_ℝ =
            ∑ a : Fin m, ⟪u a, φ i⟫_ℝ ^ 2 := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [inner_smul_right, real_inner_comm (u a) (φ i), sq]
        have hnorm_sum : ‖∑ a : Fin m, ⟪u a, φ i⟫_ℝ • u a‖ ^ 2 =
            ∑ a : Fin m, ⟪u a, φ i⟫_ℝ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_sum]
          simp_rw [inner_smul_right, orthonormal_iff_ite.mp hu_orth a]
          simp [sq]
        have hexp : ‖φ i - ∑ a : Fin m, ⟪u a, φ i⟫_ℝ • u a‖ ^ 2 =
            ‖φ i‖ ^ 2 - 2 * ∑ a : Fin m, ⟪u a, φ i⟫_ℝ ^ 2 +
              ∑ a : Fin m, ⟪u a, φ i⟫_ℝ ^ 2 := by
          rw [norm_sub_sq_real, hcross, hnorm_sum]
        rw [hexp, hφ.norm_eq_one i]
        have hcomm : ∀ a : Fin m, ⟪u a, φ i⟫_ℝ = ⟪φ i, u a⟫_ℝ := fun a ↦ real_inner_comm _ _
        simp_rw [hcomm, hs_eq i]
        ring
      have hsub0 : φ i - ∑ a : Fin m, ⟪u a, φ i⟫_ℝ • u a = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp h_norm_zero)
      rw [sub_eq_zero.mp hsub0]
      exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hu_mem a)
    have h_span_eq : Submodule.span ℝ (Set.range f) = Submodule.span ℝ (Set.range φ) := by
      have h_le : Submodule.span ℝ (Set.range φ) ≤ Submodule.span ℝ (Set.range f) :=
        Submodule.span_le.mpr (Set.range_subset_iff.mpr hφ_mem)
      have hfin_u : FiniteDimensional ℝ (Submodule.span ℝ (Set.range f)) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
      have h_span_u : Submodule.span ℝ (Set.range f) = Submodule.span ℝ (Set.range u) := by
        refine le_antisymm ?_ (Submodule.span_le.mpr (Set.range_subset_iff.mpr hu_mem))
        refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
        rw [hf_exp i]
        exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      have hm_eq : Module.finrank ℝ (Submodule.span ℝ (Set.range f)) = m := by
        rw [h_span_u, finrank_span_eq_card hu_orth.linearIndependent, Fintype.card_fin]
      have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range φ)) = k := by
        rw [finrank_span_eq_card hφ.linearIndependent, Fintype.card_fin]
      refine (Submodule.eq_of_le_of_finrank_le h_le ?_).symm
      omega
    have hTu_pos : ∀ a : Fin m, 0 < ⟪u a, T (u a)⟫_ℝ := by
      intro a
      have hu_in_phi : u a ∈ Submodule.span ℝ (Set.range φ) := by
        rw [← h_span_eq]
        exact hu_mem a
      have h_par : u a = ∑ i : Fin k, ⟪φ i, u a⟫_ℝ • φ i :=
        span_mem_eq_sum_inner hφ hu_in_phi
      have hTu_val : ⟪u a, T (u a)⟫_ℝ = ∑ i : Fin k, lam i * ⟪φ i, u a⟫_ℝ ^ 2 := by
        have hTua : T (u a) = ∑ i : Fin k, (lam i * ⟪φ i, u a⟫_ℝ) • φ i := by
          conv_lhs => rw [h_par]
          simp only [map_sum, map_smul, hlam_eig, smul_smul, mul_comm]
        rw [hTua, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_right, real_inner_comm (u a) (φ i), sq]
        ring
      have hnorm_sum : ∑ i : Fin k, ⟪φ i, u a⟫_ℝ ^ 2 = 1 := by
        have h1 : ⟪u a, u a⟫_ℝ = ∑ i : Fin k, ⟪φ i, u a⟫_ℝ ^ 2 := by
          conv_lhs => rhs; rw [h_par]
          rw [inner_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_smul_right, real_inner_comm (u a) (φ i), sq]
        have h2 : ⟪u a, u a⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, hu_orth.norm_eq_one a, one_pow]
        linarith
      have h_nonneg : 0 ≤ ⟪u a, T (u a)⟫_ℝ := hT_pos (u a)
      refine lt_of_le_of_ne h_nonneg (fun hzero ↦ ?_)
      rw [hTu_val] at hzero
      have hterm_nonneg : ∀ i ∈ Finset.univ, 0 ≤ lam i * ⟪φ i, u a⟫_ℝ ^ 2 := fun i _ ↦
        mul_nonneg (le_trans hΛ_nonneg (hlam_gap i).le) (sq_nonneg _)
      have hterm_zero : ∀ i : Fin k, ⟪φ i, u a⟫_ℝ ^ 2 = 0 := fun i ↦ by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hzero.symm i
          (Finset.mem_univ i)
        rcases mul_eq_zero.mp hi with hlam0 | hsq0
        · linarith [hlam_gap i]
        · exact hsq0
      have hsum0 : ∑ i : Fin k, ⟪φ i, u a⟫_ℝ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ hterm_zero i
      linarith
    have hμ_eq : ∀ a : Fin m, μ a = 1 := by
      have hsum_diff : ∑ a : Fin m, (1 - μ a) ^ (2 * p) * ⟪u a, T (u a)⟫_ℝ = 0 := by
        have hsub : ∑ a : Fin m, ((1 - μ a) ^ (2 * p) - 1) * ⟪u a, T (u a)⟫_ℝ +
            ∑ a : Fin m, ⟪u a, T (u a)⟫_ℝ = 0 := by linarith
        rw [← Finset.sum_add_distrib] at hsub
        convert hsub using 2 with a _
        ring
      have hterm_nonneg : ∀ a ∈ Finset.univ, 0 ≤ (1 - μ a) ^ (2 * p) * ⟪u a, T (u a)⟫_ℝ :=
        fun a _ ↦ mul_nonneg (Even.pow_nonneg (even_two_mul p) _) (hTu_pos a).le
      intro a
      have ha0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_diff a
        (Finset.mem_univ a)
      rcases mul_eq_zero.mp ha0 with hpow0 | hTu0
      · have h1μ : 1 - μ a = 0 := eq_zero_of_pow_eq_zero hpow0
        linarith
      · linarith [hTu_pos a]
    ext x
    let x_par : H := ∑ a : Fin m, ⟪u a, x⟫_ℝ • u a
    let x_perp : H := x - x_par
    have hx_par_mem : x_par ∈ Submodule.span ℝ (Set.range f) :=
      Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hu_mem a)
    have hx_perp_orth : x_perp ∈ (Submodule.span ℝ (Set.range f))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [hw_exp w hw, sum_inner]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [inner_smul_left, starRingEnd_apply, star_trivial]
      have hua : ⟪u a, x_perp⟫_ℝ = 0 := by
        simp [x_perp, x_par, inner_sub_right, inner_sum, inner_smul_right,
          orthonormal_iff_ite.mp hu_orth a]
      rw [hua, mul_zero]
    have hx_split : x = x_par + x_perp := by simp [x_perp]
    have hFx_par : F x_par = x_par := by
      have hFu : ∀ a : Fin m, F (u a) = u a := fun a ↦ by
        have h := hu_eig a
        rw [hμ_eq a, one_smul] at h
        exact h
      simp only [x_par, map_sum, map_smul, hFu]
    have hFx_perp : F x_perp = 0 := by
      simp only [F, sum_apply, InnerProductSpace.rankOne_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hfi : ⟪f i, x_perp⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self i)) hx_perp_orth
      simp [hfi]
    have hPφx_par : Pφ x_par = x_par := by
      have hx_par_phi : x_par ∈ Submodule.span ℝ (Set.range φ) := by
        rw [← h_span_eq]
        exact hx_par_mem
      have h_exp := span_mem_eq_sum_inner hφ hx_par_phi
      simpa [Pφ, sum_apply, InnerProductSpace.rankOne_apply] using h_exp.symm
    have hPφx_perp : Pφ x_perp = 0 := by
      have hx_perp_phi : x_perp ∈ (Submodule.span ℝ (Set.range φ))ᗮ := by
        rw [← h_span_eq]
        exact hx_perp_orth
      simp only [Pφ, sum_apply, InnerProductSpace.rankOne_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hφi : ⟪φ i, x_perp⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self i)) hx_perp_phi
      simp [hφi]
    calc
      F x = F (x_par + x_perp) := by rw [← hx_split]
      _ = F x_par + F x_perp := map_add F x_par x_perp
      _ = x_par := by rw [hFx_par, hFx_perp, add_zero]
      _ = Pφ x_par + Pφ x_perp := by rw [hPφx_par, hPφx_perp, add_zero]
      _ = Pφ (x_par + x_perp) := (map_add Pφ x_par x_perp).symm
      _ = Pφ x := by rw [← hx_split]
  · intro hF_eq
    have hF_eq' : F = Pφ := hF_eq
    have hF_eig : ∀ j : Fin k, F (φ j) = (1 : ℝ) • φ j := by
      intro j
      rw [hF_eq']
      simp [Pφ, sum_apply, InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp hφ, one_smul]
    have hf_exp : ∀ i : Fin k, f i = ∑ j : Fin k, ⟪φ j, f i⟫_ℝ • φ j := by
      intro i
      set x_par : H := ∑ j : Fin k, ⟪φ j, f i⟫_ℝ • φ j
      set y : H := f i - x_par
      have hx_par_mem : x_par ∈ Submodule.span ℝ (Set.range φ) :=
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hy_orth : y ∈ (Submodule.span ℝ (Set.range φ))ᗮ := by
        rw [Submodule.mem_orthogonal]
        intro v hv
        induction hv using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨j, rfl⟩ := hx
          simp [y, x_par, inner_sub_right, inner_sum, inner_smul_right,
            orthonormal_iff_ite.mp hφ j]
        | zero => simp
        | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
        | smul _ _ _ hx => rw [inner_smul_left, hx, mul_zero]
      have hPy : Pφ y = 0 := by
        simp only [Pφ, sum_apply, InnerProductSpace.rankOne_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hφj : ⟪φ j, y⟫_ℝ = 0 :=
          Submodule.inner_right_of_mem_orthogonal
            (Submodule.subset_span (Set.mem_range_self j)) hy_orth
        simp [hφj]
      have hyFy : ⟪y, F y⟫_ℝ = 0 := by
        rw [hF_eq', hPy, inner_zero_right]
      have hsum_sq : ∑ l : Fin k, ⟪f l, y⟫_ℝ ^ 2 = 0 := by
        have h_inner : ⟪y, F y⟫_ℝ = ∑ l : Fin k, ⟪f l, y⟫_ℝ ^ 2 := by
          simp only [F, sum_apply, InnerProductSpace.rankOne_apply, inner_sum,
            inner_smul_right, real_inner_comm y (f _), sq]
        linarith
      have hfi_y : ⟪f i, y⟫_ℝ = 0 := by
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg (⟪f l, y⟫_ℝ)).mp
          hsum_sq i (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hi
      have hx_par_y : ⟪x_par, y⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal hx_par_mem hy_orth
      have hyy : ⟪y, y⟫_ℝ = 0 := by
        calc
          ⟪y, y⟫_ℝ = ⟪f i - x_par, y⟫_ℝ := rfl
          _ = ⟪f i, y⟫_ℝ - ⟪x_par, y⟫_ℝ := inner_sub_left (f i) x_par y
          _ = 0 := by rw [hfi_y, hx_par_y, sub_zero]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hyy)
    rw [opOmmObj_eq_sum_eigen T hT_sa p f φ (fun _ ↦ 1) hφ hF_eig hf_exp]
    have hp0 : 2 * p ≠ 0 := by omega
    simp only [sub_self, zero_pow hp0, zero_sub, neg_one_mul]
    have hlam_inner : ∀ j : Fin k, ⟪φ j, T (φ j)⟫_ℝ = lam j := fun j ↦ by
      rw [hlam_eig j, inner_smul_right, real_inner_self_eq_norm_sq, hφ.norm_eq_one j,
        one_pow, mul_one]
    simp_rw [hlam_inner, Finset.sum_neg_distrib]

/-- The sequence Hilbert space `ℓ²(ℕ, ℝ)` is infinite-dimensional. -/
theorem lp_nat_real_not_finiteDimensional :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hfin
  let n : ℕ := Module.finrank ℝ (lp (fun _ : ℕ ↦ ℝ) 2) + 1
  let e : Fin n → lp (fun _ : ℕ ↦ ℝ) 2 := fun i ↦ lp.single 2 (i : ℕ) (1 : ℝ)
  have he_orth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left, lp.coeFn_single]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp [hij, Pi.single_eq_of_ne hne]
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range e)) = n := by
    rw [finrank_span_eq_card he_orth.linearIndependent, Fintype.card_fin]
  have hle := Submodule.finrank_le (Submodule.span ℝ (Set.range e))
  omega

/-- Non-vacuity witness on `ℓ²(ℕ, ℝ)`: `lp (fun _ : ℕ ↦ ℝ) 2` is infinite-dimensional, and
for every `k : ℕ`, there exist a bounded self-adjoint positive semidefinite operator `T`, an
orthonormal `k`-tuple `φ` of eigenvectors, eigenvalues `lam`, and a spectral-gap threshold
`Λ ≥ 0` satisfying all hypotheses of `opOmmObj_spectralGap_ge` and
`opOmmObj_spectralGap_eq_iff`. -/
theorem exists_infDim_operator_omm_witness (k : ℕ) :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ∃ (T : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2)
      (φ : Fin k → lp (fun _ : ℕ ↦ ℝ) 2) (lam : Fin k → ℝ) (Λ : ℝ),
      IsSelfAdjoint T ∧
      (∀ x : lp (fun _ : ℕ ↦ ℝ) 2, 0 ≤ ⟪x, T x⟫_ℝ) ∧
      Orthonormal ℝ φ ∧
      (∀ i : Fin k, T (φ i) = lam i • φ i) ∧
      0 ≤ Λ ∧
      (∀ i : Fin k, Λ < lam i) ∧
      (∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, T y⟫_ℝ ≤ Λ * ‖y‖ ^ 2) ∧
      (∀ p : ℕ, 1 ≤ p → opOmmObj (T : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) p φ =
        -(∑ i : Fin k, lam i)) := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let φ : Fin k → H := fun i ↦ lp.single 2 (i : ℕ) (1 : ℝ)
  let Pφ : H →L[ℝ] H := ∑ i : Fin k, InnerProductSpace.rankOne ℝ (φ i) (φ i)
  let T : H →L[ℝ] H := ContinuousLinearMap.id ℝ H + Pφ
  let lam : Fin k → ℝ := fun _ ↦ 2
  let Λ : ℝ := 1
  have hφ : Orthonormal ℝ φ := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left, lp.coeFn_single]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      simp [hij, Pi.single_eq_of_ne hne]
  have hT_apply : ∀ x : H, T x = x + ∑ i : Fin k, ⟪φ i, x⟫_ℝ • φ i := fun x ↦ by
    simp [T, Pφ, InnerProductSpace.rankOne_apply]
  have hT_sa : IsSelfAdjoint T := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ
    rw [hT_apply x, hT_apply y, inner_add_left, inner_add_right, sum_inner, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, starRingEnd_apply, star_trivial, inner_smul_right,
      real_inner_comm (φ i) x, mul_comm]
  have hT_pos : ∀ x : H, 0 ≤ ⟪x, T x⟫_ℝ := fun x ↦ by
    rw [hT_apply x, inner_add_right, inner_sum]
    refine add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun i _ ↦ ?_)
    rw [inner_smul_right, real_inner_comm x (φ i), ← sq]
    exact sq_nonneg _
  have hlam_eig : ∀ i : Fin k, T (φ i) = lam i • φ i := fun i ↦ by
    rw [hT_apply (φ i)]
    have hsum : ∑ j : Fin k, ⟪φ j, φ i⟫_ℝ • φ j = φ i := by
      simp [orthonormal_iff_ite.mp hφ]
    rw [hsum, ← two_smul ℝ (φ i)]
  have h_orth_le : ∀ y ∈ (Submodule.span ℝ (Set.range φ))ᗮ, ⟪y, T y⟫_ℝ ≤ Λ * ‖y‖ ^ 2 := by
    intro y hy
    have hTy : T y = y := by
      rw [hT_apply y]
      have h0 : ∑ i : Fin k, ⟪φ i, y⟫_ℝ • φ i = 0 := Finset.sum_eq_zero fun i _ ↦ by
        have hφi : ⟪φ i, y⟫_ℝ = 0 :=
          Submodule.inner_right_of_mem_orthogonal
            (Submodule.subset_span (Set.mem_range_self i)) hy
        simp [hφi]
      rw [h0, add_zero]
    rw [hTy, real_inner_self_eq_norm_sq]
    simp [Λ]
  refine ⟨lp_nat_real_not_finiteDimensional, T, φ, lam, Λ, hT_sa, hT_pos, hφ, hlam_eig,
    by norm_num [Λ], fun _ ↦ by norm_num [Λ, lam], h_orth_le, fun _ hp ↦ ?_⟩
  exact opOmmObj_spectralGap_apply_eigenbasis (T : H →ₗ[ℝ] H) φ hφ lam hlam_eig hp

end SpectralGapConsistency

end Papers.arxiv_2510_21952
