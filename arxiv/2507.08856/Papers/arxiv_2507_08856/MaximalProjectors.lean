module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octave Mestoudjian, Pablo Arrighi, "A
   self-contained proof of the Artin-Wedderburn theorem in the case of finite-dimensional Von
   Neumann algebras", arXiv:2507.08856, https://arxiv.org/abs/2507.08856. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Lagrange

/-!
# Maximal Orthogonal Projector Families and Scalar Corners

Formalization (in Lean with standard axioms) of maximal families of nonzero pairwise orthogonal
star projections inside a concrete von Neumann algebra on a finite-dimensional complex Hilbert
space, completeness (`∑ i, P i = 1`), and the scalar-corner property (`P j * A * P j = ℂ • P j`).

## Main declarations

* `Papers.arxiv_2507_08856.projAlgebraSpan`, `Papers.arxiv_2507_08856.projAlgebraSpan_def`:
  complex linear span of a family of projectors.
* `Papers.arxiv_2507_08856.IsOrthogonalProjFamily`,
  `Papers.arxiv_2507_08856.isOrthogonalProjFamily_def`,
  `Papers.arxiv_2507_08856.isOrthogonalProjFamily_iff`: finite family of nonzero pairwise
  orthogonal star projections in a concrete von Neumann algebra `A`.
* `Papers.arxiv_2507_08856.IsMaximalOrthogonalProjFamily`,
  `Papers.arxiv_2507_08856.isMaximalOrthogonalProjFamily_def`,
  `Papers.arxiv_2507_08856.isMaximalOrthogonalProjFamily_iff`: maximality with respect to strict
  inclusion of spanned algebras `projAlgebraSpan`.
* `Papers.arxiv_2507_08856.exists_maximal_orthogonalProjFamily`: existence of a maximal family on
  any finite-dimensional Hilbert space (with `p = 0` when `H` is subsingleton).
* `Papers.arxiv_2507_08856.IsMaximalOrthogonalProjFamily.sum_eq_one`: completeness `∑ i, P i = 1`.
* `Papers.arxiv_2507_08856.IsMaximalOrthogonalProjFamily.corner_eq_scalars`,
  `Papers.arxiv_2507_08856.IsMaximalOrthogonalProjFamily.corner_set_eq`: every corner `P j * A *
  P j` collapses to scalar multiples of `P j`.
* `Papers.arxiv_2507_08856.liftCornerOp_starProjection_eigenspace_mem`,
  `Papers.arxiv_2507_08856.spectral_projector_unnormalized_ne`: repaired Lagrange polynomial
  formula for corner spectral projections and counterexample to the unnormalized product.

## Source correspondence

* Source file: `AW.tex` (`arXiv:2507.08856`, lines 149–170).
* Setup and conditions `(i)`–`(iii)` (lines 149–160): `IsOrthogonalProjFamily`,
  `IsMaximalOrthogonalProjFamily`, `exists_maximal_orthogonalProjFamily`,
  `IsMaximalOrthogonalProjFamily.sum_eq_one`.
* `\textsc{First}` and Eq. (2) (lines 164–170):
  `IsMaximalOrthogonalProjFamily.corner_eq_scalars`,
  `IsMaximalOrthogonalProjFamily.corner_set_eq`.

## Formalization notes

* At line 169 of `AW.tex` (`arXiv:2507.08856`), the spectral
  projector formula `Q_k = (1 / λ_k) H ∏_{l ≠ k} (H - λ_l P_j)` omits the normalization
  denominator `∏_{l ≠ k} (λ_k - λ_l)` (already failing for two nonzero eigenvalues `λ₁ = 1`,
  `λ₂ = 2`, where it produces `-Q₁ ≠ Q₁`, see `spectral_projector_unnormalized_ne`). The proof
  here repairs this by evaluating the `Lagrange.basis` polynomial on `compressOp (P j) H` and
  lifting via `liftCornerOp (P j)` (which handles all eigenvalues uniformly, including `0`).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2507_08856

section OrthogonalProjFamilies

/-- Complex linear span of a finite family of continuous linear operators. -/
def projAlgebraSpan {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p : ℕ} (P : Fin p → (H →L[ℂ] H)) : Submodule ℂ (H →L[ℂ] H) :=
  Submodule.span ℂ (Set.range P)

/-- Definitional unfolding of `projAlgebraSpan`. -/
theorem projAlgebraSpan_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {p : ℕ} (P : Fin p → (H →L[ℂ] H)) :
    projAlgebraSpan P = Submodule.span ℂ (Set.range P) :=
  rfl

/-- A finite family of nonzero, pairwise orthogonal star projections lying in a concrete von Neumann
algebra `A`. -/
def IsOrthogonalProjFamily {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : VonNeumannAlgebra H) {p : ℕ} (P : Fin p → (H →L[ℂ] H)) : Prop :=
  (∀ i, P i ∈ A ∧ IsStarProjection (P i) ∧ P i ≠ 0) ∧ (∀ i j, i ≠ j → P i * P j = 0)

/-- Definitional unfolding of `IsOrthogonalProjFamily`. -/
theorem isOrthogonalProjFamily_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : VonNeumannAlgebra H) {p : ℕ} (P : Fin p → (H →L[ℂ] H)) :
    IsOrthogonalProjFamily A P =
      ((∀ i, P i ∈ A ∧ IsStarProjection (P i) ∧ P i ≠ 0) ∧
        (∀ i j, i ≠ j → P i * P j = 0)) :=
  rfl

/-- Membership characterization for `IsOrthogonalProjFamily`. -/
@[simp, grind =]
theorem isOrthogonalProjFamily_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : VonNeumannAlgebra H} {p : ℕ} {P : Fin p → (H →L[ℂ] H)} :
    IsOrthogonalProjFamily A P ↔
      (∀ i, P i ∈ A ∧ IsStarProjection (P i) ∧ P i ≠ 0) ∧ (∀ i j, i ≠ j → P i * P j = 0) :=
  Iff.rfl

section BasicAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {A : VonNeumannAlgebra H} {p : ℕ} {P : Fin p → (H →L[ℂ] H)}

/-- Each projection in an orthogonal projector family belongs to `A`. -/
theorem IsOrthogonalProjFamily.mem (hP : IsOrthogonalProjFamily A P) (i : Fin p) :
    P i ∈ A :=
  (hP.1 i).1

/-- Each element of an orthogonal projector family is a star projection. -/
theorem IsOrthogonalProjFamily.isStarProjection (hP : IsOrthogonalProjFamily A P) (i : Fin p) :
    IsStarProjection (P i) :=
  (hP.1 i).2.1

/-- Each projection in an orthogonal projector family is nonzero. -/
theorem IsOrthogonalProjFamily.ne_zero (hP : IsOrthogonalProjFamily A P) (i : Fin p) :
    P i ≠ 0 :=
  (hP.1 i).2.2

/-- Distinct projections in an orthogonal projector family have zero product. -/
theorem IsOrthogonalProjFamily.mul_eq_zero (hP : IsOrthogonalProjFamily A P) {i j : Fin p}
    (hij : i ≠ j) : P i * P j = 0 :=
  hP.2 i j hij

/-- Product formula `P i * P j = δ_{ij} P i` for an orthogonal projector family. -/
theorem IsOrthogonalProjFamily.mul_eq_ite (hP : IsOrthogonalProjFamily A P) (i j : Fin p) :
    P i * P j = if i = j then P i else 0 := by
  split_ifs with hij
  · subst hij; exact (hP.isStarProjection i).isIdempotentElem.eq
  · exact hP.mul_eq_zero hij

/-- Any partial sum of an orthogonal projector family is a star projection. -/
theorem IsOrthogonalProjFamily.isStarProjection_sum_finset (hP : IsOrthogonalProjFamily A P)
    (s : Finset (Fin p)) : IsStarProjection (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (hP.isStarProjection a).add ih ?_
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun i hi ↦ hP.mul_eq_zero (fun h ↦ ha (h ▸ hi))

/-- The total sum of an orthogonal projector family is a star projection. -/
theorem IsOrthogonalProjFamily.isStarProjection_sum (hP : IsOrthogonalProjFamily A P) :
    IsStarProjection (∑ i, P i) :=
  hP.isStarProjection_sum_finset Finset.univ

/-- The total sum of an orthogonal projector family lies in `A`. -/
theorem IsOrthogonalProjFamily.sum_mem (hP : IsOrthogonalProjFamily A P) :
    (∑ i, P i) ∈ A :=
  _root_.sum_mem fun i _ ↦ hP.mem i

/-- An orthogonal projector family is linearly independent over `ℂ`. -/
theorem IsOrthogonalProjFamily.linearIndependent (hP : IsOrthogonalProjFamily A P) :
    LinearIndependent ℂ P := by
  refine Fintype.linearIndependent_iff.mpr fun c hc j ↦ ?_
  have hj := congrArg (fun T ↦ P j * T) hc
  simp only [Finset.mul_sum, mul_smul_comm, mul_zero] at hj
  have hsum : (∑ i : Fin p, c i • (P j * P i)) = c j • (P j * P j) :=
    Finset.sum_eq_single j (fun i _ hij ↦ by rw [hP.mul_eq_zero hij.symm, smul_zero])
      (fun h ↦ absurd (Finset.mem_univ j) h)
  rw [hsum, (hP.isStarProjection j).isIdempotentElem.eq, smul_eq_zero] at hj
  exact hj.resolve_right (hP.ne_zero j)

end BasicAPI

/-- An orthogonal projector family `P` in `A` is maximal if no orthogonal projector family `Q`
in `A` spans a strictly larger subspace. -/
def IsMaximalOrthogonalProjFamily {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : VonNeumannAlgebra H) {p : ℕ} (P : Fin p → (H →L[ℂ] H)) : Prop :=
  IsOrthogonalProjFamily A P ∧
    ¬ ∃ (q : ℕ) (Q : Fin q → (H →L[ℂ] H)),
      IsOrthogonalProjFamily A Q ∧ projAlgebraSpan P < projAlgebraSpan Q

/-- Definitional unfolding of `IsMaximalOrthogonalProjFamily`. -/
theorem isMaximalOrthogonalProjFamily_def {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : VonNeumannAlgebra H) {p : ℕ}
    (P : Fin p → (H →L[ℂ] H)) :
    IsMaximalOrthogonalProjFamily A P =
      (IsOrthogonalProjFamily A P ∧
        ¬ ∃ (q : ℕ) (Q : Fin q → (H →L[ℂ] H)),
          IsOrthogonalProjFamily A Q ∧ projAlgebraSpan P < projAlgebraSpan Q) :=
  rfl

/-- Equivalence characterization for `IsMaximalOrthogonalProjFamily`. -/
@[simp, grind =]
theorem isMaximalOrthogonalProjFamily_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : VonNeumannAlgebra H} {p : ℕ}
    {P : Fin p → (H →L[ℂ] H)} :
    IsMaximalOrthogonalProjFamily A P ↔
      IsOrthogonalProjFamily A P ∧
        ¬ ∃ (q : ℕ) (Q : Fin q → (H →L[ℂ] H)),
          IsOrthogonalProjFamily A Q ∧ projAlgebraSpan P < projAlgebraSpan Q :=
  Iff.rfl

/-- Every maximal orthogonal projector family is an orthogonal projector family. -/
theorem IsMaximalOrthogonalProjFamily.isOrthogonalProjFamily {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : VonNeumannAlgebra H} {p : ℕ}
    {P : Fin p → (H →L[ℂ] H)} (hP : IsMaximalOrthogonalProjFamily A P) :
    IsOrthogonalProjFamily A P :=
  hP.1

/-- No orthogonal projector family in `A` spans a strictly larger subspace than a maximal one. -/
theorem IsMaximalOrthogonalProjFamily.not_exists_gt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : VonNeumannAlgebra H} {p : ℕ}
    {P : Fin p → (H →L[ℂ] H)} (hP : IsMaximalOrthogonalProjFamily A P) :
    ¬ ∃ (q : ℕ) (Q : Fin q → (H →L[ℂ] H)),
      IsOrthogonalProjFamily A Q ∧ projAlgebraSpan P < projAlgebraSpan Q :=
  hP.2

end OrthogonalProjFamilies

section ExistenceAndCompleteness

private lemma finrank_projAlgebraSpan_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : VonNeumannAlgebra H} {p : ℕ}
    {P : Fin p → (H →L[ℂ] H)} (hP : IsOrthogonalProjFamily A P) :
    Module.finrank ℂ (projAlgebraSpan P) = p := by
  have hb := Module.Basis.span hP.linearIndependent
  have heq : Submodule.span ℂ (Set.range P) = projAlgebraSpan P := rfl
  simpa [Fintype.card_fin] using Module.finrank_eq_card_basis (hb.map (LinearEquiv.ofEq _ _ heq))

/-- Any concrete von Neumann algebra on a finite-dimensional Hilbert space admits a maximal
orthogonal projector family (with `p = 0` when `H` is subsingleton). -/
theorem exists_maximal_orthogonalProjFamily {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (A : VonNeumannAlgebra H) :
    ∃ (p : ℕ) (P : Fin p → (H →L[ℂ] H)), IsMaximalOrthogonalProjFamily A P := by
  have : FiniteDimensional ℂ (H →L[ℂ] H) :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := H) (F' := H)).finiteDimensional
  let S : Set ℕ :=
    {q : ℕ | ∃ Q : Fin q → (H →L[ℂ] H), IsOrthogonalProjFamily A Q}
  have hS_ne : S.Nonempty := ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hS_bdd : BddAbove S := by
    refine ⟨Module.finrank ℂ (H →L[ℂ] H), ?_⟩
    rintro q ⟨Q, hQ⟩
    simpa [Fintype.card_fin] using hQ.linearIndependent.fintype_card_le_finrank
  have hmax := Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨P, hP⟩ := hmax
  refine ⟨sSup S, P, hP, ?_⟩
  rintro ⟨q, Q, hQ, hlt⟩
  have hdim_lt : Module.finrank ℂ (projAlgebraSpan P) < Module.finrank ℂ (projAlgebraSpan Q) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_projAlgebraSpan_eq hP, finrank_projAlgebraSpan_eq hQ] at hdim_lt
  exact hdim_lt.not_ge (le_csSup hS_bdd ⟨Q, hQ⟩)

/-- A maximal orthogonal projector family in `A` sums to the identity operator. -/
theorem IsMaximalOrthogonalProjFamily.sum_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : VonNeumannAlgebra H} {p : ℕ}
    {P : Fin p → (H →L[ℂ] H)} (hP : IsMaximalOrthogonalProjFamily A P) :
    ∑ i, P i = 1 := by
  by_contra hne
  let S : H →L[ℂ] H := ∑ i, P i
  let R : H →L[ℂ] H := 1 - S
  have hR_mem : R ∈ A := sub_mem A.one_mem hP.isOrthogonalProjFamily.sum_mem
  have hR_proj : IsStarProjection R := hP.isOrthogonalProjFamily.isStarProjection_sum.one_sub
  have hR_ne : R ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hPR (i : Fin p) : P i * R = 0 := by
    have hPiS : P i * S = P i * P i := by
      simp only [S, Finset.mul_sum]
      exact Finset.sum_eq_single i (fun j _ hj ↦ hP.isOrthogonalProjFamily.mul_eq_zero hj.symm)
        (fun h ↦ absurd (Finset.mem_univ i) h)
    rw [mul_sub, mul_one, hPiS, (hP.isOrthogonalProjFamily.isStarProjection i).isIdempotentElem.eq,
      sub_self]
  have hRP (i : Fin p) : R * P i = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection
      (hP.isOrthogonalProjFamily.isStarProjection i) hR_proj (hPR i)
  let Q : Fin (p + 1) → (H →L[ℂ] H) := Fin.cons R P
  have hQ_fam : IsOrthogonalProjFamily A Q := by
    refine ⟨fun k ↦ ?_, fun k l hkl ↦ ?_⟩
    · refine Fin.cases ⟨hR_mem, hR_proj, hR_ne⟩ (fun i ↦ ?_) k
      exact ⟨hP.isOrthogonalProjFamily.mem i, hP.isOrthogonalProjFamily.isStarProjection i,
        hP.isOrthogonalProjFamily.ne_zero i⟩
    · refine Fin.cases (fun l hkl ↦ ?_) (fun i l hkl ↦ ?_) k l hkl
      · refine Fin.cases (fun h ↦ absurd rfl h) (fun j _ ↦ hRP j) l hkl
      · refine Fin.cases (fun _ ↦ hPR i)
          (fun j hij ↦ hP.isOrthogonalProjFamily.mul_eq_zero fun h ↦
            hij (congrArg Fin.succ h)) l hkl
  have hle : projAlgebraSpan P ≤ projAlgebraSpan Q := by
    rw [projAlgebraSpan_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.succ, rfl⟩
  have hR_in_Q : R ∈ projAlgebraSpan Q := Submodule.subset_span ⟨0, rfl⟩
  have hR_not_in_P : R ∉ projAlgebraSpan P := by
    intro hR_span
    rw [projAlgebraSpan_def, Submodule.mem_span_range_iff_exists_fun] at hR_span
    obtain ⟨c, hc⟩ := hR_span
    have hRR := congrArg (fun T ↦ R * T) hc
    simp only [Finset.mul_sum, mul_smul_comm, hRP, smul_zero, Finset.sum_const_zero] at hRR
    rw [hR_proj.isIdempotentElem.eq] at hRR
    exact hR_ne hRR.symm
  exact hP.not_exists_gt ⟨p + 1, Q, hQ_fam, lt_of_le_not_ge hle fun hge ↦ hR_not_in_P (hge hR_in_Q)⟩

end ExistenceAndCompleteness

section ScalarCorners

private lemma compressOp_isSymmetric {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (p : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    (VonNeumannAlgebra.compressOp p T).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪(VonNeumannAlgebra.cornerSubspace p).orthogonalProjectionOnto (T x.1), y⟫_ℂ =
    ⟪x, (VonNeumannAlgebra.cornerSubspace p).orthogonalProjectionOnto (T y.1)⟫_ℂ
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  exact hT.isSymmetric x.1 y.1

private lemma toLinearMap_aeval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (g : Polynomial ℂ) :
    (Polynomial.aeval T g : E →L[ℂ] E).toLinearMap = Polynomial.aeval T.toLinearMap g := by
  refine Polynomial.induction_on g (fun a ↦ ?_) (fun p₁ p₂ hp₁ hp₂ ↦ ?_) (fun n a hn ↦ ?_)
  · rw [Polynomial.aeval_C, Polynomial.aeval_C]
    ext x
    simp [Algebra.algebraMap_eq_smul_one]
  · rw [map_add, map_add, ContinuousLinearMap.toLinearMap_add, hp₁, hp₂]
  · rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval T),
      map_mul (Polynomial.aeval T.toLinearMap), Polynomial.aeval_X, Polynomial.aeval_X,
      ContinuousLinearMap.toLinearMap_mul, hn]

private lemma liftCornerOp_aeval_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : VonNeumannAlgebra H} {p T : H →L[ℂ] H}
    (hpM : p ∈ A) (hp : IsStarProjection p) (hT : T ∈ A) (hpTp : p * T * p = T)
    (g : Polynomial ℂ) :
    VonNeumannAlgebra.liftCornerOp p (Polynomial.aeval (VonNeumannAlgebra.compressOp p T) g) ∈
      A := by
  refine Polynomial.induction_on g (fun a ↦ ?_) (fun f₁ f₂ hf₁ hf₂ ↦ ?_) (fun n a hn ↦ ?_)
  · rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, VonNeumannAlgebra.liftCornerOp_smul,
      VonNeumannAlgebra.liftCornerOp_one hp]
    exact SMulMemClass.smul_mem a hpM
  · rw [map_add, VonNeumannAlgebra.liftCornerOp_add]
    exact add_mem hf₁ hf₂
  · rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, VonNeumannAlgebra.liftCornerOp_mul,
      VonNeumannAlgebra.liftCornerOp_compressOp hp, hpTp]
    exact mul_mem hn hT

private lemma aeval_lagrangeBasis_eq_starProjection_eigenspace {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (T : E →L[ℂ] E) (hL : T.toLinearMap.IsSymmetric)
    [DecidableEq (Module.End.Eigenvalues (T.toLinearMap : Module.End ℂ E))]
    (μ : Module.End.Eigenvalues (T.toLinearMap : Module.End ℂ E)) :
    Polynomial.aeval T
        (Lagrange.basis
          (Finset.univ : Finset (Module.End.Eigenvalues (T.toLinearMap : Module.End ℂ E)))
          (fun ν : Module.End.Eigenvalues (T.toLinearMap : Module.End ℂ E) ↦ (ν : ℂ)) μ) =
      (Module.End.eigenspace (T.toLinearMap : Module.End ℂ E) μ).starProjection := by
  let L : Module.End ℂ E := T.toLinearMap
  have hsup : (⨆ ν : L.Eigenvalues, L.eigenspace ν) = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp hL.orthogonalComplement_iSup_eigenspaces_eq_bot'
  have hinj : Set.InjOn (fun ν : L.Eigenvalues ↦ (ν : ℂ)) (Finset.univ : Finset L.Eigenvalues) :=
    fun _ _ _ _ h ↦ Subtype.ext h
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hxsum : (∑ ν : L.Eigenvalues, (L.eigenspace ν).starProjection x) = x :=
    hL.orthogonalFamily_eigenspaces'.sum_projection_of_mem_iSup x (hsup.ge Submodule.mem_top)
  change (Polynomial.aeval T (Lagrange.basis
    (Finset.univ : Finset L.Eigenvalues) (fun ν : L.Eigenvalues ↦ (ν : ℂ)) μ)).toLinearMap x =
    (L.eigenspace μ).starProjection x
  rw [toLinearMap_aeval]
  conv_lhs => rw [← hxsum]
  rw [map_sum]
  have hsingle : (∑ ν : L.Eigenvalues,
      Polynomial.aeval L (Lagrange.basis (Finset.univ : Finset L.Eigenvalues)
        (fun ν : L.Eigenvalues ↦ (ν : ℂ)) μ) ((L.eigenspace ν).starProjection x)) =
      Polynomial.aeval L (Lagrange.basis (Finset.univ : Finset L.Eigenvalues)
        (fun ν : L.Eigenvalues ↦ (ν : ℂ)) μ) ((L.eigenspace μ).starProjection x) := by
    refine Finset.sum_eq_single_of_mem μ (Finset.mem_univ μ) fun ν _ hνμ ↦ ?_
    have hmem : (L.eigenspace ν).starProjection x ∈ L.eigenspace ν :=
      Submodule.starProjection_apply_mem _ _
    rw [Module.End.aeval_apply_of_mem_apply_eq_smul (Module.End.mem_eigenspace_iff.mp hmem),
      Lagrange.eval_basis_of_ne hνμ.symm (Finset.mem_univ ν), zero_smul]
  rw [hsingle]
  have hmem : (L.eigenspace μ).starProjection x ∈ L.eigenspace μ :=
    Submodule.starProjection_apply_mem _ _
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (Module.End.mem_eigenspace_iff.mp hmem),
    Lagrange.eval_basis_self hinj (Finset.mem_univ μ), one_smul]

/-- Repaired spectral projector membership: for any self-adjoint element `T ∈ A` supported on a
star projection `p ∈ A` (`p * T * p = T`), the lifted orthogonal projection onto any eigenspace of
the compressed operator `compressOp p T` equals the lift of the `Lagrange.basis` polynomial
evaluation in `compressOp p T`, and therefore belongs to `A`. -/
theorem liftCornerOp_starProjection_eigenspace_mem {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    {A : VonNeumannAlgebra H} {p T : H →L[ℂ] H}
    (hpM : p ∈ A) (hp : IsStarProjection p) (hT : T ∈ A) (hTsa : IsSelfAdjoint T)
    (hpTp : p * T * p = T)
    (μ : Module.End.Eigenvalues ((VonNeumannAlgebra.compressOp p T).toLinearMap :
      Module.End ℂ (VonNeumannAlgebra.cornerSubspace p))) :
    VonNeumannAlgebra.liftCornerOp p
      (Module.End.eigenspace ((VonNeumannAlgebra.compressOp p T).toLinearMap :
        Module.End ℂ (VonNeumannAlgebra.cornerSubspace p)) μ).starProjection ∈ A := by
  classical
  let Tj := VonNeumannAlgebra.compressOp p T
  have hL : Tj.toLinearMap.IsSymmetric := compressOp_isSymmetric p hTsa
  rw [← aeval_lagrangeBasis_eq_starProjection_eigenspace Tj hL μ]
  exact liftCornerOp_aeval_mem hpM hp hT hpTp _

private lemma corner_selfAdjoint_eq_scalar {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    {A : VonNeumannAlgebra H} {p : ℕ} {P : Fin p → (H →L[ℂ] H)}
    (hP : IsMaximalOrthogonalProjFamily A P) (j : Fin p)
    {T : H →L[ℂ] H} (hT : T ∈ A) (hTsa : IsSelfAdjoint T) (hpTp : P j * T * P j = T) :
    ∃ c : ℂ, T = c • P j := by
  classical
  let hpj : IsStarProjection (P j) := hP.isOrthogonalProjFamily.isStarProjection j
  let hpjM : P j ∈ A := hP.isOrthogonalProjFamily.mem j
  let E := VonNeumannAlgebra.cornerSubspace (P j)
  let Tj : E →L[ℂ] E := VonNeumannAlgebra.compressOp (P j) T
  let L : Module.End ℂ E := Tj.toLinearMap
  have hL : L.IsSymmetric := compressOp_isSymmetric (P j) hTsa
  have hsup : (⨆ ν : L.Eigenvalues, L.eigenspace ν) = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp hL.orthogonalComplement_iSup_eigenspaces_eq_bot'
  have hne_E : Nontrivial E := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    apply hP.isOrthogonalProjFamily.ne_zero j
    rw [← VonNeumannAlgebra.liftCornerOp_one hpj,
      show (1 : E →L[ℂ] E) = 0 from Subsingleton.elim _ _, VonNeumannAlgebra.liftCornerOp_zero]
  have hne_eig : Nonempty L.Eigenvalues := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    obtain ⟨y, hy0⟩ := exists_ne (0 : E)
    have hsum : (∑ ν : L.Eigenvalues, (L.eigenspace ν).starProjection y) = y :=
      hL.orthogonalFamily_eigenspaces'.sum_projection_of_mem_iSup y (hsup.ge Submodule.mem_top)
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact hy0 hsum.symm
  by_cases htwo : ∃ μ₁ μ₂ : L.Eigenvalues, μ₁ ≠ μ₂
  · exfalso
    obtain ⟨μ₁, μ₂, hμ₁₂⟩ := htwo
    let Qμ : L.Eigenvalues → (H →L[ℂ] H) := fun μ ↦
      VonNeumannAlgebra.liftCornerOp (P j) (L.eigenspace μ).starProjection
    have hQ_mem (μ : L.Eigenvalues) : Qμ μ ∈ A :=
      liftCornerOp_starProjection_eigenspace_mem hpjM hpj hT hTsa hpTp μ
    have hQ_proj (μ : L.Eigenvalues) : IsStarProjection (Qμ μ) := by
      have hs : IsStarProjection (L.eigenspace μ).starProjection := isStarProjection_starProjection
      refine ⟨?_, ?_⟩
      · change Qμ μ * Qμ μ = Qμ μ
        rw [← VonNeumannAlgebra.liftCornerOp_mul, hs.isIdempotentElem.eq]
      · change star (Qμ μ) = Qμ μ
        rw [← VonNeumannAlgebra.liftCornerOp_star, hs.isSelfAdjoint.star_eq]
    have hQ_ne (μ : L.Eigenvalues) : Qμ μ ≠ 0 := by
      intro h0
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot μ.property
      have hproj_ne : (L.eigenspace μ).starProjection ≠ 0 := by
        intro hp0
        have hvv : (L.eigenspace μ).starProjection v = v :=
          Submodule.starProjection_eq_self_iff.mpr hv_mem
        rw [hp0, zero_apply] at hvv
        exact hv_ne hvv.symm
      apply hproj_ne
      rw [← VonNeumannAlgebra.compressOp_liftCornerOp (P j) (L.eigenspace μ).starProjection]
      change VonNeumannAlgebra.compressOp (P j) (Qμ μ) = 0
      rw [h0]
      exact ContinuousLinearMap.ext fun y ↦ by simp
    have hQ_orth {μ ν : L.Eigenvalues} (hμν : μ ≠ ν) : Qμ μ * Qμ ν = 0 := by
      have horth : (L.eigenspace μ).starProjection ∘L (L.eigenspace ν).starProjection = 0 :=
        Submodule.starProjection_comp_starProjection_eq_zero_iff.mpr
          (hL.orthogonalFamily_eigenspaces'.isOrtho hμν)
      change VonNeumannAlgebra.liftCornerOp (P j) _ * VonNeumannAlgebra.liftCornerOp (P j) _ = 0
      rw [← VonNeumannAlgebra.liftCornerOp_mul, ContinuousLinearMap.mul_def, horth,
        VonNeumannAlgebra.liftCornerOp_zero]
    have hQP (i : Fin p) (hij : i ≠ j) (μ : L.Eigenvalues) : Qμ μ * P i = 0 := by
      have hQPj : Qμ μ * P j = Qμ μ :=
        (VonNeumannAlgebra.mul_liftCornerOp_eq hpj (L.eigenspace μ).starProjection).2
      rw [← hQPj, mul_assoc, hP.isOrthogonalProjFamily.mul_eq_zero hij.symm, mul_zero]
    have hPQ (i : Fin p) (hij : i ≠ j) (μ : L.Eigenvalues) : P i * Qμ μ = 0 :=
      StarProjection.mul_eq_zero_symm_of_isStarProjection (hQ_proj μ)
        (hP.isOrthogonalProjFamily.isStarProjection i) (hQP i hij μ)
    have hQ_sum : (∑ μ : L.Eigenvalues, Qμ μ) = P j := by
      have h1 : (∑ μ : L.Eigenvalues, (L.eigenspace μ).starProjection) = 1 := by
        refine ContinuousLinearMap.ext fun x ↦ ?_
        simp only [FunLike.coe_sum, Finset.sum_apply, one_apply_eq_self]
        exact hL.orthogonalFamily_eigenspaces'.sum_projection_of_mem_iSup x
          (hsup.ge Submodule.mem_top)
      have hlin (s : Finset L.Eigenvalues) : (∑ μ ∈ s, Qμ μ) =
          VonNeumannAlgebra.liftCornerOp (P j) (∑ μ ∈ s, (L.eigenspace μ).starProjection) := by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            simp only [Finset.sum_insert ha, VonNeumannAlgebra.liftCornerOp_add, ih]
            rfl
      rw [hlin Finset.univ, h1, VonNeumannAlgebra.liftCornerOp_one hpj]
    let ι := {i : Fin p // i ≠ j} ⊕ L.Eigenvalues
    let q := Fintype.card ι
    let σ : Fin q ≃ ι := (Fintype.equivFin ι).symm
    let Q : Fin q → (H →L[ℂ] H) := Sum.elim (fun i ↦ P i.1) Qμ ∘ σ
    have hQ_fam : IsOrthogonalProjFamily A Q := by
      refine ⟨fun r ↦ ?_, fun r s hrs ↦ ?_⟩
      · cases hσ : σ r with
        | inl i =>
            simp only [Q, Function.comp_apply, hσ, Sum.elim_inl]
            exact ⟨hP.isOrthogonalProjFamily.mem i.1,
              hP.isOrthogonalProjFamily.isStarProjection i.1,
              hP.isOrthogonalProjFamily.ne_zero i.1⟩
        | inr μ =>
            simp only [Q, Function.comp_apply, hσ, Sum.elim_inr]
            exact ⟨hQ_mem μ, hQ_proj μ, hQ_ne μ⟩
      · have hσrs : σ r ≠ σ s := fun h ↦ hrs (σ.injective h)
        simp only [Q, Function.comp_apply]
        cases hσr : σ r <;> cases hσs : σ s
        · rename_i i₁ i₂
          simp only [Sum.elim_inl]
          refine hP.isOrthogonalProjFamily.mul_eq_zero fun h ↦ hσrs ?_
          rw [hσr, hσs]
          exact congrArg Sum.inl (Subtype.ext h)
        · rename_i i μ
          simpa only [Sum.elim_inl, Sum.elim_inr] using hPQ i.1 i.2 μ
        · rename_i μ i
          simpa only [Sum.elim_inr, Sum.elim_inl] using hQP i.1 i.2 μ
        · rename_i μ₁ μ₂
          simp only [Sum.elim_inr]
          refine hQ_orth fun h ↦ hσrs ?_
          rw [hσr, hσs, h]
    have hle : projAlgebraSpan P ≤ projAlgebraSpan Q := by
      rw [projAlgebraSpan_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hij : i = j
      · subst hij
        rw [← hQ_sum]
        refine Submodule.sum_mem _ fun μ _ ↦ Submodule.subset_span ⟨σ.symm (Sum.inr μ), ?_⟩
        simp [Q]
      · refine Submodule.subset_span ⟨σ.symm (Sum.inl ⟨i, hij⟩), ?_⟩
        simp [Q]
    have hQμ₁_in : Qμ μ₁ ∈ projAlgebraSpan Q := by
      refine Submodule.subset_span ⟨σ.symm (Sum.inr μ₁), ?_⟩
      simp [Q]
    have hQμ₁_not : Qμ μ₁ ∉ projAlgebraSpan P := by
      intro hmem
      rw [projAlgebraSpan_def, Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hsum_QP (μ : L.Eigenvalues) : (∑ i : Fin p, c i • (Qμ μ * P i)) = c j • Qμ μ := by
        have h1 : (∑ i : Fin p, c i • (Qμ μ * P i)) = c j • (Qμ μ * P j) :=
          Finset.sum_eq_single j (fun i _ hij ↦ by rw [hQP i hij μ, smul_zero])
            (fun h ↦ absurd (Finset.mem_univ j) h)
        rw [h1, (VonNeumannAlgebra.mul_liftCornerOp_eq hpj (L.eigenspace μ).starProjection).2]
      have hmul2 := congrArg (fun S ↦ Qμ μ₂ * S) hc
      simp only [Finset.mul_sum, mul_smul_comm] at hmul2
      rw [hQ_orth hμ₁₂.symm, hsum_QP μ₂] at hmul2
      have hcj : c j = 0 := (smul_eq_zero.mp hmul2).resolve_right (hQ_ne μ₂)
      have hmul1 := congrArg (fun S ↦ Qμ μ₁ * S) hc
      simp only [Finset.mul_sum, mul_smul_comm] at hmul1
      rw [(hQ_proj μ₁).isIdempotentElem.eq, hsum_QP μ₁, hcj, zero_smul] at hmul1
      exact hQ_ne μ₁ hmul1.symm
    exact hP.not_exists_gt ⟨q, Q, hQ_fam, lt_of_le_not_ge hle fun hge ↦ hQμ₁_not (hge hQμ₁_in)⟩
  · push Not at htwo
    obtain ⟨μ₀⟩ := hne_eig
    have hTj_eq : Tj = (μ₀ : ℂ) • 1 := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hsum : (∑ ν : L.Eigenvalues, (L.eigenspace ν).starProjection x) = x :=
        hL.orthogonalFamily_eigenspaces'.sum_projection_of_mem_iSup x (hsup.ge Submodule.mem_top)
      have hsingle : (∑ ν : L.Eigenvalues, (L.eigenspace ν).starProjection x) =
          (L.eigenspace μ₀).starProjection x :=
        Finset.sum_eq_single μ₀ (fun ν _ hν ↦ absurd (htwo ν μ₀) hν)
          (fun h ↦ absurd (Finset.mem_univ μ₀) h)
      rw [hsingle] at hsum
      have hx_mem : x ∈ L.eigenspace μ₀ := by
        rw [← hsum]
        exact Submodule.starProjection_apply_mem _ _
      exact Module.End.mem_eigenspace_iff.mp hx_mem
    refine ⟨μ₀, ?_⟩
    rw [← hpTp, ← VonNeumannAlgebra.liftCornerOp_compressOp hpj T]
    change VonNeumannAlgebra.liftCornerOp (P j) Tj = (μ₀ : ℂ) • P j
    rw [hTj_eq, VonNeumannAlgebra.liftCornerOp_smul, VonNeumannAlgebra.liftCornerOp_one hpj]

/-- Every corner `P j * M * P j` of an element `M ∈ A` at a projection `P j` of a maximal
orthogonal projector family is a scalar multiple of `P j`. -/
theorem IsMaximalOrthogonalProjFamily.corner_eq_scalars {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    {A : VonNeumannAlgebra H} {p : ℕ} {P : Fin p → (H →L[ℂ] H)}
    (hP : IsMaximalOrthogonalProjFamily A P) (j : Fin p) {M : H →L[ℂ] H} (hM : M ∈ A) :
    ∃ c : ℂ, P j * M * P j = c • P j := by
  have hpj : IsStarProjection (P j) := hP.isOrthogonalProjFamily.isStarProjection j
  have hpjM : P j ∈ A := hP.isOrthogonalProjFamily.mem j
  have hpj_star : star (P j) = P j := hpj.isSelfAdjoint.star_eq
  have hpj_idem : P j * P j = P j := hpj.isIdempotentElem.eq
  let T₁ : H →L[ℂ] H := P j * (M + star M) * P j
  let T₂ : H →L[ℂ] H := Complex.I • (P j * (M - star M) * P j)
  have hT₁_mem : T₁ ∈ A := mul_mem (mul_mem hpjM (add_mem hM (star_mem hM))) hpjM
  have hT₂_mem : T₂ ∈ A :=
    SMulMemClass.smul_mem Complex.I (mul_mem (mul_mem hpjM (sub_mem hM (star_mem hM))) hpjM)
  have hT₁_sa : IsSelfAdjoint T₁ := by
    change star T₁ = T₁
    simp only [T₁, star_mul, star_add, star_star, hpj_star, mul_assoc]
    rw [add_comm (star M) M]
  have hT₂_sa : IsSelfAdjoint T₂ := by
    change star T₂ = T₂
    simp only [T₂, star_smul, star_mul, star_sub, star_star, hpj_star, Complex.star_def,
      Complex.conj_I, neg_smul, mul_assoc]
    rw [← smul_neg, ← mul_neg, ← neg_mul, neg_sub]
  have hT₁_supp : P j * T₁ * P j = T₁ := by
    simp only [T₁, mul_assoc, hpj_idem]
    rw [← mul_assoc (P j) (P j), hpj_idem]
  have hT₂_supp : P j * T₂ * P j = T₂ := by
    simp only [T₂, mul_smul_comm, smul_mul_assoc, mul_assoc, hpj_idem]
    rw [← mul_assoc (P j) (P j), hpj_idem]
  obtain ⟨c₁, hc₁⟩ := corner_selfAdjoint_eq_scalar hP j hT₁_mem hT₁_sa hT₁_supp
  obtain ⟨c₂, hc₂⟩ := corner_selfAdjoint_eq_scalar hP j hT₂_mem hT₂_sa hT₂_supp
  refine ⟨(2 : ℂ)⁻¹ * (c₁ - Complex.I * c₂), ?_⟩
  have hcomb : T₁ - Complex.I • T₂ = (2 : ℂ) • (P j * M * P j) := by
    have hII : Complex.I • T₂ = -(P j * (M - star M) * P j) := by
      simp only [T₂, smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [hII, sub_neg_eq_add]
    simp only [T₁, mul_add, add_mul, mul_sub, sub_mul, two_smul]
    abel
  have hRHS : T₁ - Complex.I • T₂ = (c₁ - Complex.I * c₂) • P j := by
    rw [hc₁, hc₂, smul_smul, ← sub_smul]
  have heq : (2 : ℂ) • (P j * M * P j) = (c₁ - Complex.I * c₂) • P j := hcomb.symm.trans hRHS
  have heq2 := congrArg (fun X ↦ (2 : ℂ)⁻¹ • X) heq
  simpa [smul_smul] using heq2

/-- The corner algebra `P j * A * P j` equals the scalar multiples `ℂ • P j`. -/
theorem IsMaximalOrthogonalProjFamily.corner_set_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    {A : VonNeumannAlgebra H} {p : ℕ} {P : Fin p → (H →L[ℂ] H)}
    (hP : IsMaximalOrthogonalProjFamily A P) (j : Fin p) :
    {T | ∃ M ∈ A, T = P j * M * P j} = {T | ∃ c : ℂ, T = c • P j} := by
  ext T
  refine ⟨fun ⟨M, hM, hT⟩ ↦ ?_, fun ⟨c, hT⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hP.corner_eq_scalars j hM
    exact ⟨c, hT.trans hc⟩
  · refine ⟨c • P j, SMulMemClass.smul_mem c (hP.isOrthogonalProjFamily.mem j), ?_⟩
    rw [hT, mul_smul_comm, smul_mul_assoc,
      (hP.isOrthogonalProjFamily.isStarProjection j).isIdempotentElem.eq,
      (hP.isOrthogonalProjFamily.isStarProjection j).isIdempotentElem.eq]

end ScalarCorners

section SourceErrataExample

/-- Counterexample on `ℂ²` showing that the unnormalized product `(1 / λ₁) • H * (H - λ₂ • P_j)`
fails to recover the spectral projector `Q₁` when `H = 1 • Q₁ + 2 • Q₂` with `P_j = Q₁ + Q₂ = 1`,
whereas the normalized Lagrange divisor `(λ₁ - λ₂)⁻¹ • (H - λ₂ • P_j)` recovers `Q₁`. -/
theorem spectral_projector_unnormalized_ne :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    let Q₀ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      InnerProductSpace.rankOne ℂ e₀ e₀
    let Q₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      InnerProductSpace.rankOne ℂ e₁ e₁
    let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (1 : ℂ) • Q₀ + (2 : ℂ) • Q₁
    IsStarProjection Q₀ ∧ IsStarProjection Q₁ ∧ Q₀ * Q₁ = 0 ∧ Q₀ + Q₁ = 1 ∧ IsSelfAdjoint T ∧
      (1 : ℂ)⁻¹ • T * (T - (2 : ℂ) • 1) ≠ Q₀ ∧
      (1 - 2 : ℂ)⁻¹ • (T - (2 : ℂ) • 1) = Q₀ := by
  intro e₀ e₁ Q₀ Q₁ T
  have horth : Orthonormal ℂ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℂ)) :=
    EuclideanSpace.orthonormal_single
  have he₀_norm : ‖e₀‖ = 1 := horth.1 0
  have he₁_norm : ‖e₁‖ = 1 := horth.1 1
  have hQ₀ : IsStarProjection Q₀ := InnerProductSpace.isStarProjection_rankOne_self he₀_norm
  have hQ₁ : IsStarProjection Q₁ := InnerProductSpace.isStarProjection_rankOne_self he₁_norm
  have hinner01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have hinner10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have hQ₀Q₁ : Q₀ * Q₁ = 0 := by
    ext x
    simp [Q₀, Q₁, InnerProductSpace.rankOne_apply, hinner01]
  have hQ₁Q₀ : Q₁ * Q₀ = 0 := by
    ext x
    simp [Q₀, Q₁, InnerProductSpace.rankOne_apply, hinner10]
  have hsum : Q₀ + Q₁ = 1 := by
    ext x i
    rw [add_apply, one_apply_eq_self]
    dsimp only [Q₀, Q₁, InnerProductSpace.rankOne_apply, e₀, e₁]
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_left]
    fin_cases i <;> simp
  have hTsa : IsSelfAdjoint T := by
    change star T = T
    simp only [T, star_add, star_smul, Complex.star_def, map_one, map_ofNat,
      hQ₀.isSelfAdjoint.star_eq, hQ₁.isSelfAdjoint.star_eq]
  have hT_sub : T - (2 : ℂ) • 1 = -Q₀ := by
    rw [← hsum]
    simp only [T, one_smul, smul_add]
    module
  have hT_mul : (1 : ℂ)⁻¹ • T * (T - (2 : ℂ) • 1) = -Q₀ := by
    rw [inv_one, one_smul, hT_sub]
    simp only [T, one_smul, add_mul, mul_neg, smul_mul_assoc, hQ₀.isIdempotentElem.eq,
      hQ₁Q₀, smul_zero, add_zero]
  have hne : -Q₀ ≠ Q₀ := by
    intro heq
    have hval := DFunLike.congr_fun heq e₀
    have hQ₀e₀ : Q₀ e₀ = e₀ := by
      rw [show Q₀ e₀ = ⟪e₀, e₀⟫_ℂ • e₀ from rfl, inner_self_eq_norm_sq_to_K, he₀_norm]
      simp
    rw [neg_apply, hQ₀e₀, ← add_eq_zero_iff_neg_eq, ← two_smul ℂ e₀] at hval
    have he0 : e₀ = 0 := (smul_eq_zero.mp hval).resolve_left two_ne_zero
    have : (1 : ℂ) = 0 := by
      simpa [e₀] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) he0
    exact one_ne_zero this
  have hgood : (1 - 2 : ℂ)⁻¹ • (T - (2 : ℂ) • 1) = Q₀ := by
    rw [hT_sub, show (1 - 2 : ℂ)⁻¹ = -1 by norm_num, neg_smul, one_smul, neg_neg]
  exact ⟨hQ₀, hQ₁, hQ₀Q₁, hsum, hTsa, by rw [hT_mul]; exact hne, hgood⟩

end SourceErrataExample

end Papers.arxiv_2507_08856
