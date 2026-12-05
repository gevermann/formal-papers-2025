module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Xuan Vu, "Computing Polynomial
   Representation in Subrings of Multivariate Polynomial Rings", arXiv:2504.21708 (v1),
   https://arxiv.org/abs/2504.21708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import TauCeti.RingTheory.KrullDimension.Polynomial
public import TauCeti.RingTheory.MvPolynomial.Dominant
public import PaperLib.RingTheory.Jacobian.PolyImageDim
public import PaperLib.RingTheory.Jacobian.PolyMap
public import Papers.arxiv_2504_21708.NewtonHensel
public import Papers.arxiv_2504_21708.NewtonHenselCircuit
public import Papers.arxiv_2504_21708.StraightLineProgram

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial Representation Algorithm in Subrings of Multivariate Polynomial Rings

Formalizes Section 3 and Theorem 1.1 of Thi Xuan Vu,
*Computing Polynomial Representation in Subrings of Multivariate Polynomial Rings*
(`arXiv:2504.21708v1`); worked examples live in `Papers.«arxiv-2504.21708».RepresentationExamples`.
Given algebraically independent $g = (g_1, \dots, g_n) \in K[x_1, \dots, x_n]^n$ ($\mathrm{char}\, K
= 0$) and $h \in K[g_1, \dots, g_n]$: (1) pick $\alpha$ in `fullRankLocus g` ($\det \mathrm{Jac}(g)
(\alpha) \neq 0$, nonempty by the Jacobian criterion); (2) form $\mathcal{Q} = (g_i - u_i -
g_i(\alpha))$; (3) lift $\mathcal{Q}(\mathbf{v}, \mathbf{u}) = \mathbf{0}$ up to degree $\Delta \ge
\deg(f)$ and truncate $h(\mathbf{v})$ to $\ell(\mathbf{u}) = f(\mathbf{u} + g(\alpha))$; (4) apply
$u_i \leftarrow u_i - g_i(\alpha)$ to recover the unique $f$ with $f(g) = h$.

## Main declarations

- Jacobian criterion & shifted locus: `Papers.«arxiv-2504.21708».mapMatrix_eval_jacobianMatrix`,
  `eval_det_jacobianMatrix`, `rank_jacobiMatrixAt_eq_iff_det_ne_zero`,
  `algebraicIndependent_iff_exists_det_jacobiMatrixAt_ne_zero`,
  `algebraicIndependent_iff_det_jacobianMatrix_ne_zero`, `shiftedOriginPolySystem`,
  `eval_shiftedOriginPolySystem_self`, `pderiv_shiftedOriginPolySystem`,
  `jacobiMatrixAt_shiftedOriginPolySystem`, `fullRankLocus`, `fullRankLocus_eq_compl_zeroLocus`,
  `nonempty_fullRankLocus_of_algebraicIndependent`, `lemma_3_1_shifted_fullRank`,
  `lemma_3_1_shifted_fullRank_extension`, `errata_lemma3_1_dependent_empty_fullRankLocus`.
- Algorithm 2 & correctness: `Papers.«arxiv-2504.21708».shiftedPolySystem`,
  `specZeroU_shiftedPolySystem`, `evalAtZeroU_shiftedPolySystem_self`,
  `jacobianXAtZero_shiftedPolySystem`, `shiftedPowerSeriesSol`,
  `aeval_shiftedPowerSeriesSol_generator`, `aeval_shiftedPowerSeriesSol_aeval`,
  `representationShiftedPoly`, `representationShiftedPoly_eq_aeval_add`, `representationAlg`,
  `representationAlg_aeval_eq`, `aeval_representationAlg_eq`,
  `representationAlg_eq_representationPoly`, `representationAlgPlusSign`,
  `representationAlgPlusSign_aeval_eq`, `errata_alg2_step5_plus_sign_mismatch`.
- Monte Carlo, circuits, doubling, & Theorems 1.1 / 3.4:
  `Papers.«arxiv-2504.21708».schwartz_zippel_compl_fullRankLocus`, `card_compl_fullRankLocus_le`,
  `two_mul_card_compl_fullRankLocus_lt`, `card_grid_lt_two_mul_card_fullRankLocus`,
  `error_prob_pow_le_inv_two_pow`, `exists_pow_lt_of_two_mul_le_one`, `representationTotalCost`,
  `representationCircuitTotalCost`, `representationCircuitTotalCost_le_mul`,
  `representationCircuitTotalCost_le_mul_log`, `isSoftONat_representationCircuitTotalCost`,
  `representationTotalCost_le_of_monotone`, `representationTotalCost_le_nine_mul_log`,
  `isSoftONat_representationTotalCost`, `representationDoublingCost`,
  `representationCircuitDoublingCost`, `representationDoublingCost_le_of_monotone`,
  `isSoftONat_representationDoublingCost_of_two_mul`, `isSoftONat_representationDoublingCost`,
  `isSoftONat_representationDoublingCost_kronecker`, `isSoftONat_representationCircuitDoublingCost`,
  `representationAlg_doubling_termination`, `theorem_1_1_and_3_4`, `representationFamilyAlg`,
  `theorem_1_1_and_3_4_family`, `computesPoly_representationShiftedPoly_translate`,
  `computesPoly_representationAlg_of_computesPoly_shifted`, `representationAlg_doubling_eq`.

## Source correspondence (`main.tex`)

- Line 112 (family extension): `representationFamilyAlg`, `theorem_1_1_and_3_4_family`.
- Lines 242–252, 643–711 (Theorems 1.1 & 3.4, Algorithm 2): `shiftedPolySystem`,
  `shiftedPowerSeriesSol`, `representationShiftedPoly`, `representationAlg`,
  `representationAlg_aeval_eq`, `aeval_representationAlg_eq`,
  `representationAlg_eq_representationPoly`, `representationTotalCost`,
  `representationCircuitTotalCost`, `representationTotalCost_le_of_monotone`,
  `representationTotalCost_le_nine_mul_log`, `isSoftONat_representationTotalCost`,
  `isSoftONat_representationCircuitTotalCost`, `theorem_1_1_and_3_4`,
  `computesPoly_representationShiftedPoly_translate`,
  `computesPoly_representationAlg_of_computesPoly_shifted`.
- Lines 512–520, 567–568 (Lemma 3.1 & Jacobian criterion): `shiftedOriginPolySystem`,
  `fullRankLocus`, `fullRankLocus_eq_compl_zeroLocus`,
  `nonempty_fullRankLocus_of_algebraicIndependent`, `lemma_3_1_shifted_fullRank`,
  `lemma_3_1_shifted_fullRank_extension`, `algebraicIndependent_iff_det_jacobianMatrix_ne_zero`,
  `algebraicIndependent_iff_exists_det_jacobiMatrixAt_ne_zero`.
- Lines 715–720 (Monte Carlo & adaptive doubling): `schwartz_zippel_compl_fullRankLocus`,
  `card_compl_fullRankLocus_le`, `two_mul_card_compl_fullRankLocus_lt`,
  `card_grid_lt_two_mul_card_fullRankLocus`, `error_prob_pow_le_inv_two_pow`,
  `exists_pow_lt_of_two_mul_le_one`, `representationDoublingCost`,
  `representationCircuitDoublingCost`, `isSoftONat_representationDoublingCost`,
  `representationAlg_doubling_eq`, `representationAlg_doubling_termination`.

## Formalization notes

1. **Lemma 3.1 (lines 512–520) requires algebraic independence**: without the
   standing Section 3 assumption (line 501), $\mathcal{P} = (x_1, x_1)$ has $\mathscr{U} =
   \emptyset$ (`errata_lemma3_1_dependent_empty_fullRankLocus`).
2. **Step 5 translation sign (line 673 vs. Appendix A, line 968)**: $g_i(\mathbf{v}) = u_i +
   g_i(\alpha)$ gives $\ell(\mathbf{u}) = f(\mathbf{u} + g(\alpha))$, so recovering $f$ requires the
   inverse shift $\ell(\mathbf{u} - g(\alpha))$ (`representationAlgPlusSign_aeval_eq`,
   `errata_alg2_step5_plus_sign_mismatch`).
-/

public section

namespace Papers.arxiv_2504_21708

open Matrix

/-! ### 1. Characteristic-Zero Jacobian Criterion for Algebraic Independence -/

section JacobianCriterion

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Evaluating the formal polynomial Jacobian matrix `MvPolynomial.jacobianMatrix p` entrywise at a
point $\alpha \in K^n$ produces the pointwise Jacobian matrix `TauCeti.jacobiMatrixAt p α`. -/
theorem mapMatrix_eval_jacobianMatrix (p : Fin n → MvPolynomial (Fin n) K) (α : Fin n → K) :
    (MvPolynomial.eval α).mapMatrix (MvPolynomial.jacobianMatrix p) =
      TauCeti.jacobiMatrixAt p α := by
  ext i j; simp

/-- Evaluating the formal Jacobian determinant `(MvPolynomial.jacobianMatrix p).det` at
$\alpha \in K^n$ yields `(TauCeti.jacobiMatrixAt p α).det`. -/
theorem eval_det_jacobianMatrix (p : Fin n → MvPolynomial (Fin n) K) (α : Fin n → K) :
    MvPolynomial.eval α (MvPolynomial.jacobianMatrix p).det =
      (TauCeti.jacobiMatrixAt p α).det := by
  rw [RingHom.map_det, mapMatrix_eval_jacobianMatrix]

/-- Over a field $F$, an $n \times n$ matrix $A$ has full rank $n$ if and only if its determinant
is nonzero. -/
theorem rank_eq_iff_det_ne_zero {F : Type*} [Field F] (A : Matrix (Fin n) (Fin n) F) :
    A.rank = n ↔ A.det ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, fun h ↦ (A.rank_of_det_ne_zero h).trans (Fintype.card_fin n)⟩
  have hsurj : A.mulVec.Surjective :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (h.trans (Fintype.card_fin n).symm)
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hsurj
  have hd := congrArg Matrix.det hB
  rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
  exact zero_ne_one hd

/-- Over a field $F$, the pointwise Jacobian matrix `TauCeti.jacobiMatrixAt p α` has full rank $n$
if and only if its determinant is nonzero. -/
theorem rank_jacobiMatrixAt_eq_iff_det_ne_zero {F : Type*} [Field F]
    (p : Fin n → MvPolynomial (Fin n) F) (α : Fin n → F) :
    (TauCeti.jacobiMatrixAt p α).rank = n ↔ (TauCeti.jacobiMatrixAt p α).det ≠ 0 :=
  rank_eq_iff_det_ne_zero (TauCeti.jacobiMatrixAt p α)

/-- Over any commutative ring $K$, if there exists a point $\alpha \in K^n$ at which
$\det \mathrm{Jac}_{\mathbf{x}}(p)(\alpha)$ is a unit in $K$, then $p_1, \dots, p_n$ are
algebraically independent over $K$. -/
theorem algebraicIndependent_of_isUnit_det_jacobiMatrixAt
    {p : Fin n → MvPolynomial (Fin n) K} {α : Fin n → K}
    (hα : IsUnit (TauCeti.jacobiMatrixAt p α).det) :
    AlgebraicIndependent K p := by
  refine TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt (v := α) ?_
  intro y
  refine ⟨(TauCeti.jacobiMatrixAt p α)⁻¹.mulVec y, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hα, Matrix.one_mulVec]

/-- **Pointwise Jacobian criterion in characteristic zero**: over a field $F$ of characteristic
zero, $n$ polynomials $p_1, \dots, p_n \in F[x_1, \dots, x_n]$ are algebraically independent over
$F$ if and only if there exists $\alpha \in F^n$ such that
$\det \mathrm{Jac}_{\mathbf{x}}(p)(\alpha) \neq 0$. -/
theorem algebraicIndependent_iff_exists_det_jacobiMatrixAt_ne_zero
    {F : Type*} [Field F] [CharZero F] (p : Fin n → MvPolynomial (Fin n) F) :
    AlgebraicIndependent F p ↔ ∃ α : Fin n → F, (TauCeti.jacobiMatrixAt p α).det ≠ 0 := by
  refine ⟨fun hp ↦ ?_, fun ⟨α, hα⟩ ↦
    algebraicIndependent_of_isUnit_det_jacobiMatrixAt (isUnit_iff_ne_zero.mpr hα)⟩
  have hker : RingHom.ker (MvPolynomial.aeval p :
      MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) F).toRingHom = ⊥ := by
    ext f
    simp only [RingHom.mem_ker, Submodule.mem_bot, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact ⟨fun hf ↦ algebraicIndependent_iff_injective_aeval.mp hp (by simpa using hf),
      fun hf ↦ by simp [hf]⟩
  have hvan : MvPolynomial.vanishingIdeal F (MvPolynomial.polyImage p) = ⊥ := by
    rw [MvPolynomial.vanishingIdeal_polyImage_eq_ker_aeval, hker]
  let eqv : (MvPolynomial (Fin n) F ⧸
      MvPolynomial.vanishingIdeal F (MvPolynomial.polyImage p)) ≃+* MvPolynomial (Fin n) F :=
    (Ideal.quotEquivOfEq hvan).trans (RingEquiv.quotientBot (MvPolynomial (Fin n) F))
  have hdim := MvPolynomial.ringKrullDim_quotient_vanishingIdeal_polyImage_eq_maxJacobianRank p
  rw [ringKrullDim_eq_of_ringEquiv eqv, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin] at hdim
  have hmax : MvPolynomial.maxJacobianRank p = n := by exact_mod_cast hdim.symm
  obtain ⟨α, hα⟩ := MvPolynomial.exists_rank_jacobiMatrixAt_eq_maxJacobianRank p
  exact ⟨α, (rank_jacobiMatrixAt_eq_iff_det_ne_zero p α).mp (hα.trans hmax)⟩

/-- **Formal Jacobian criterion in characteristic zero**: over a field $F$ of characteristic zero,
$n$ polynomials $p_1, \dots, p_n \in F[x_1, \dots, x_n]$ are algebraically independent over $F$ if
and only if their formal Jacobian determinant `(MvPolynomial.jacobianMatrix p).det` is nonzero in
$F[x_1, \dots, x_n]$. -/
theorem algebraicIndependent_iff_det_jacobianMatrix_ne_zero
    {F : Type*} [Field F] [CharZero F] (p : Fin n → MvPolynomial (Fin n) F) :
    AlgebraicIndependent F p ↔ (MvPolynomial.jacobianMatrix p).det ≠ 0 := by
  rw [algebraicIndependent_iff_exists_det_jacobiMatrixAt_ne_zero]
  refine ⟨fun ⟨α, hα⟩ h0 ↦ hα (by rw [← eval_det_jacobianMatrix, h0, map_zero]), fun hne ↦ ?_⟩
  by_contra h
  push Not at h
  exact hne (MvPolynomial.funext fun α ↦ by rw [map_zero, eval_det_jacobianMatrix, h α])

end JacobianCriterion

/-! ### 2. Origin-Shifted Polynomial System, Full-Rank Locus, and Errata Witness -/

section ShiftedOriginAndFullRankLocus

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The origin-shifted polynomial system $\mathcal{Q}_0 = (p_1 - p_1(\alpha), \dots,
p_n - p_n(\alpha))$ in $K[x_1, \dots, x_n]^n$ attached to a polynomial system
$p = (p_1, \dots, p_n)$ and a point $\alpha \in K^n$. -/
noncomputable def shiftedOriginPolySystem (p : Fin n → MvPolynomial (Fin n) K) (α : Fin n → K) :
    Fin n → MvPolynomial (Fin n) K :=
  fun i ↦ p i - MvPolynomial.C (MvPolynomial.eval α (p i))

/-- Definitional expansion of `shiftedOriginPolySystem`. -/
theorem shiftedOriginPolySystem_def (p : Fin n → MvPolynomial (Fin n) K) (α : Fin n → K) :
    shiftedOriginPolySystem p α =
      fun i ↦ p i - MvPolynomial.C (MvPolynomial.eval α (p i)) := by rfl

/-- Componentwise formula for `shiftedOriginPolySystem`. -/
@[simp, grind =] theorem shiftedOriginPolySystem_apply (p : Fin n → MvPolynomial (Fin n) K)
    (α : Fin n → K) (i : Fin n) :
    shiftedOriginPolySystem p α i = p i - MvPolynomial.C (MvPolynomial.eval α (p i)) := by rfl

/-- The point $\alpha$ is a common root of `shiftedOriginPolySystem p α`. -/
theorem eval_shiftedOriginPolySystem_self (p : Fin n → MvPolynomial (Fin n) K)
    (α : Fin n → K) (i : Fin n) :
    MvPolynomial.eval α (shiftedOriginPolySystem p α i) = 0 := by
  simp [shiftedOriginPolySystem]

/-- Partial differentiation is invariant under subtracting constant evaluations in
`shiftedOriginPolySystem`. -/
theorem pderiv_shiftedOriginPolySystem (p : Fin n → MvPolynomial (Fin n) K)
    (α : Fin n → K) (i j : Fin n) :
    MvPolynomial.pderiv j (shiftedOriginPolySystem p α i) = MvPolynomial.pderiv j (p i) := by
  simp [shiftedOriginPolySystem]

/-- The formal Jacobian matrix of `shiftedOriginPolySystem p α` equals that of `p`. -/
@[simp] theorem jacobianMatrix_shiftedOriginPolySystem (p : Fin n → MvPolynomial (Fin n) K)
    (α : Fin n → K) :
    MvPolynomial.jacobianMatrix (shiftedOriginPolySystem p α) = MvPolynomial.jacobianMatrix p := by
  ext i j; simp

/-- The pointwise Jacobian matrix of `shiftedOriginPolySystem p α` at any point $x \in K^n$ equals
that of `p` at $x$. -/
@[simp] theorem jacobiMatrixAt_shiftedOriginPolySystem (p : Fin n → MvPolynomial (Fin n) K)
    (α x : Fin n → K) :
    TauCeti.jacobiMatrixAt (shiftedOriginPolySystem p α) x = TauCeti.jacobiMatrixAt p x := by
  ext i j; simp

/-- The principal Zariski open locus $\mathscr{U} = \{\alpha \in K^n \mid
\det \mathrm{Jac}_{\mathbf{x}}(p)(\alpha) \neq 0\}$ of points where the Jacobian matrix of $p$ has
nonzero determinant. -/
def fullRankLocus (p : Fin n → MvPolynomial (Fin n) K) : Set (Fin n → K) :=
  {α : Fin n → K | (TauCeti.jacobiMatrixAt p α).det ≠ 0}

/-- Definitional expansion of `fullRankLocus`. -/
theorem fullRankLocus_def (p : Fin n → MvPolynomial (Fin n) K) :
    fullRankLocus p = {α : Fin n → K | (TauCeti.jacobiMatrixAt p α).det ≠ 0} := by rfl

/-- Membership characterization for `fullRankLocus`. -/
@[simp, grind =] theorem mem_fullRankLocus_iff {p : Fin n → MvPolynomial (Fin n) K}
    {α : Fin n → K} :
    α ∈ fullRankLocus p ↔ (TauCeti.jacobiMatrixAt p α).det ≠ 0 := Iff.rfl

/-- Decidability of membership in `fullRankLocus p` when equality in $K$ is decidable. -/
noncomputable instance instDecidablePredMemFullRankLocus [DecidableEq K]
    (p : Fin n → MvPolynomial (Fin n) K) :
    DecidablePred (· ∈ fullRankLocus p) :=
  fun α ↦ inferInstanceAs (Decidable ((TauCeti.jacobiMatrixAt p α).det ≠ 0))

/-- A point $\alpha \in K^n$ belongs to `fullRankLocus p` if and only if the formal Jacobian
determinant `(MvPolynomial.jacobianMatrix p).det` does not vanish at $\alpha$. -/
theorem mem_fullRankLocus_iff_eval_det_ne_zero {p : Fin n → MvPolynomial (Fin n) K}
    {α : Fin n → K} :
    α ∈ fullRankLocus p ↔ MvPolynomial.eval α (MvPolynomial.jacobianMatrix p).det ≠ 0 := by
  rw [mem_fullRankLocus_iff, eval_det_jacobianMatrix]

/-- `fullRankLocus p` is the complement of the affine zero locus of the principal ideal generated by
`(MvPolynomial.jacobianMatrix p).det`. -/
theorem fullRankLocus_eq_compl_affineZeroLocus (p : Fin n → MvPolynomial (Fin n) K) :
    fullRankLocus p =
      (Ideal.affineZeroLocus (Ideal.span {(MvPolynomial.jacobianMatrix p).det}))ᶜ := by
  ext α
  simp [Ideal.affineZeroLocus_span, eval_det_jacobianMatrix]

/-- Over a field $F$, `fullRankLocus p` is the complement of the Zariski zero locus
`MvPolynomial.zeroLocus F (Ideal.span {(MvPolynomial.jacobianMatrix p).det})`. -/
theorem fullRankLocus_eq_compl_zeroLocus {F : Type*} [Field F]
    (p : Fin n → MvPolynomial (Fin n) F) :
    fullRankLocus p =
      (MvPolynomial.zeroLocus F (Ideal.span {(MvPolynomial.jacobianMatrix p).det}))ᶜ := by
  rw [← Ideal.affineZeroLocus_eq_zeroLocus, fullRankLocus_eq_compl_affineZeroLocus]

/-- Over a field $F$, at every point $\alpha \in \mathrm{fullRankLocus}\, p$, the Jacobian
determinant `(TauCeti.jacobiMatrixAt p α).det` is a unit in $F$. -/
theorem isUnit_det_jacobiMatrixAt_of_mem_fullRankLocus {F : Type*} [Field F]
    {p : Fin n → MvPolynomial (Fin n) F} {α : Fin n → F} (hα : α ∈ fullRankLocus p) :
    IsUnit (TauCeti.jacobiMatrixAt p α).det :=
  isUnit_iff_ne_zero.mpr hα

/-- Over a field $F$ of characteristic zero, if $p_1, \dots, p_n \in F[x_1, \dots, x_n]$ are
algebraically independent over $F$, then `fullRankLocus p` is nonempty. -/
theorem nonempty_fullRankLocus_of_algebraicIndependent {F : Type*} [Field F] [CharZero F]
    {p : Fin n → MvPolynomial (Fin n) F} (hp : AlgebraicIndependent F p) :
    (fullRankLocus p).Nonempty :=
  (algebraicIndependent_iff_exists_det_jacobiMatrixAt_ne_zero p).mp hp

/-- **Shifted Full-Rank Jacobian Lemma**: over a field $F$ of characteristic zero, if
$p_1, \dots, p_n \in F[x_1, \dots, x_n]$ are algebraically independent over $F$, then the principal
Zariski open set `fullRankLocus p` is nonempty, and for every $\alpha \in \mathrm{fullRankLocus}\,
p$, $\alpha$ is a common root of $\mathcal{Q}_0 = (p_1 - p_1(\alpha), \dots, p_n - p_n(\alpha))$ at
which the Jacobian matrix $\mathrm{Jac}_{\mathbf{x}}(\mathcal{Q}_0)(\alpha)$ has full rank $n$ and
invertible determinant. -/
theorem lemma_3_1_shifted_fullRank {F : Type*} [Field F] [CharZero F]
    {p : Fin n → MvPolynomial (Fin n) F} (hp : AlgebraicIndependent F p) :
    (fullRankLocus p).Nonempty ∧
      ∀ α ∈ fullRankLocus p,
        (∀ i : Fin n, MvPolynomial.eval α (shiftedOriginPolySystem p α i) = 0) ∧
        (TauCeti.jacobiMatrixAt (shiftedOriginPolySystem p α) α).rank = n ∧
        IsUnit (TauCeti.jacobiMatrixAt (shiftedOriginPolySystem p α) α).det := by
  refine ⟨nonempty_fullRankLocus_of_algebraicIndependent hp, fun α hα ↦ ?_⟩
  rw [jacobiMatrixAt_shiftedOriginPolySystem]
  exact ⟨eval_shiftedOriginPolySystem_self p α,
    (rank_jacobiMatrixAt_eq_iff_det_ne_zero p α).mpr hα,
    isUnit_det_jacobiMatrixAt_of_mem_fullRankLocus hα⟩

/-- **Shifted Full-Rank Jacobian Lemma over any field extension $E / F$ (covering $\overline{F}$,
Lemma 3.1, `main.tex:512–520`)**: if $p_1, \dots, p_n \in F[x_1, \dots, x_n]$ are algebraically
independent over a characteristic-zero field $F$, then for any field extension $E / F$ (in
particular $E = \overline{F}$), writing $p_E$ for the base-change of $p$ to $E[x_1, \dots, x_n]$:
1. $p_E$ is algebraically independent over $E$;
2. `fullRankLocus p_E` is the complement of the principal Zariski closed locus
   `MvPolynomial.zeroLocus E (Ideal.span {(MvPolynomial.jacobianMatrix p_E).det})`;
3. `fullRankLocus p_E` is nonempty; and
4. for every $\alpha \in \mathrm{fullRankLocus}\, p_E$, $\alpha$ is a root of
   $\mathcal{Q}_0 = (p_{E,1} - p_{E,1}(\alpha), \dots, p_{E,n} - p_{E,n}(\alpha))$ with full
   Jacobian rank $n$ and invertible determinant. -/
theorem lemma_3_1_shifted_fullRank_extension {F E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] {n : ℕ} {p : Fin n → MvPolynomial (Fin n) F}
    (hp : AlgebraicIndependent F p) :
    let p_E : Fin n → MvPolynomial (Fin n) E := fun i ↦ MvPolynomial.map (algebraMap F E) (p i)
    AlgebraicIndependent E p_E ∧
      fullRankLocus p_E =
        (MvPolynomial.zeroLocus E (Ideal.span {(MvPolynomial.jacobianMatrix p_E).det}))ᶜ ∧
      (fullRankLocus p_E).Nonempty ∧
      ∀ α ∈ fullRankLocus p_E,
        (∀ i : Fin n, MvPolynomial.eval α (shiftedOriginPolySystem p_E α i) = 0) ∧
        (TauCeti.jacobiMatrixAt (shiftedOriginPolySystem p_E α) α).rank = n ∧
        IsUnit (TauCeti.jacobiMatrixAt (shiftedOriginPolySystem p_E α) α).det := by
  intro p_E
  have hinj : Function.Injective (algebraMap F E) := (algebraMap F E).injective
  have : CharZero E := charZero_of_injective_algebraMap hinj
  have hdet_F := (algebraicIndependent_iff_det_jacobianMatrix_ne_zero p).mp hp
  have hjac_map : MvPolynomial.jacobianMatrix p_E =
      (MvPolynomial.map (algebraMap F E)).mapMatrix (MvPolynomial.jacobianMatrix p) := by
    ext i j; simp [p_E, MvPolynomial.pderiv_map]
  have hdet_E : (MvPolynomial.jacobianMatrix p_E).det ≠ 0 := by
    rw [hjac_map, ← RingHom.map_det]; intro h0
    exact hdet_F (MvPolynomial.map_injective (algebraMap F E) hinj (by rwa [map_zero]))
  have hp_E := (algebraicIndependent_iff_det_jacobianMatrix_ne_zero p_E).mpr hdet_E
  exact ⟨hp_E, fullRankLocus_eq_compl_zeroLocus p_E, lemma_3_1_shifted_fullRank hp_E⟩

/-- **Source erratum witness for omitted algebraic independence in the shifted full-rank lemma**:
for the algebraically dependent pair $p = (x_1, x_1) \in F[x_1, x_2]^2$ over any field $F$, at
every point $\alpha \in F^2$ the shifted system $\mathcal{Q}_0 = (x_1 - \alpha_1, x_1 - \alpha_1)$
has Jacobian determinant $0$ and rank $< 2$, so `fullRankLocus ![X 0, X 0] = ∅`. -/
theorem errata_lemma3_1_dependent_empty_fullRankLocus {F : Type*} [Field F] :
    let p : Fin 2 → MvPolynomial (Fin 2) F := ![MvPolynomial.X 0, MvPolynomial.X 0]
    ¬ AlgebraicIndependent F p ∧
      (∀ α : Fin 2 → F,
        (TauCeti.jacobiMatrixAt (shiftedOriginPolySystem p α) α).det = 0 ∧
        (TauCeti.jacobiMatrixAt (shiftedOriginPolySystem p α) α).rank < 2) ∧
      fullRankLocus p = ∅ := by
  intro p
  have hdet : ∀ α : Fin 2 → F, (TauCeti.jacobiMatrixAt p α).det = 0 := fun α ↦ by
    rw [Matrix.det_fin_two]; simp [TauCeti.jacobiMatrixAt_apply, p, MvPolynomial.pderiv_X]
  have hnot_ind : ¬ AlgebraicIndependent F p := fun hp ↦
    Fin.zero_ne_one (hp.injective rfl : (0 : Fin 2) = 1)
  refine ⟨hnot_ind, fun α ↦ ?_, by ext α; simp [mem_fullRankLocus_iff, hdet α]⟩
  rw [jacobiMatrixAt_shiftedOriginPolySystem]
  refine ⟨hdet α, ?_⟩
  have hle := (TauCeti.jacobiMatrixAt p α).rank_le_width
  have hne : (TauCeti.jacobiMatrixAt p α).rank ≠ 2 := fun hr ↦
    (rank_jacobiMatrixAt_eq_iff_det_ne_zero p α).mp hr (hdet α)
  omega

end ShiftedOriginAndFullRankLocus

/-! ### 3. Algorithm 2, Theorem 1.1, Theorem 3.4, and Step 5 Translation Sign Erratum -/

section RepresentationAlgorithm

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The shifted polynomial system
$\mathcal{Q} = (g_1 - u_1 - g_1(\alpha), \dots, g_n - u_n - g_n(\alpha))$ in
$K[x_1, \dots, x_n, u_1, \dots, u_n]^n$ used in Step 2 of the polynomial representation
algorithm. -/
noncomputable def shiftedPolySystem (g : Fin n → MvPolynomial (Fin n) K) (α : Fin n → K) :
    Fin n → MvPolynomial (Fin n ⊕ Fin n) K :=
  fun i ↦ MvPolynomial.rename Sum.inl (g i) - MvPolynomial.X (Sum.inr i) -
    MvPolynomial.C (MvPolynomial.eval α (g i))

/-- Definitional expansion of `shiftedPolySystem`. -/
theorem shiftedPolySystem_def (g : Fin n → MvPolynomial (Fin n) K) (α : Fin n → K) :
    shiftedPolySystem g α = fun i ↦ MvPolynomial.rename Sum.inl (g i) - MvPolynomial.X (Sum.inr i) -
      MvPolynomial.C (MvPolynomial.eval α (g i)) := by rfl

/-- Componentwise formula for `shiftedPolySystem`. -/
@[simp, grind =] theorem shiftedPolySystem_apply (g : Fin n → MvPolynomial (Fin n) K)
    (α : Fin n → K) (i : Fin n) :
    shiftedPolySystem g α i = MvPolynomial.rename Sum.inl (g i) - MvPolynomial.X (Sum.inr i) -
      MvPolynomial.C (MvPolynomial.eval α (g i)) := by rfl

/-- Specializing `MvPolynomial.rename Sum.inl p` at $\mathbf{u} = \mathbf{0}$ recovers $p$. -/
@[simp] theorem specZeroU_rename_inl {m : ℕ} (p : MvPolynomial (Fin n) K) :
    specZeroU (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m) p) = p := by
  rw [specZeroU_def, MvPolynomial.aeval_rename]; simp [Function.comp_def]

/-- Evaluating `MvPolynomial.rename Sum.inl p` in formal power series via `evalSeries` coincides
with `MvPolynomial.aeval v p`. -/
theorem evalSeries_rename_inl {m : ℕ} (p : MvPolynomial (Fin n) K)
    (v : Fin n → MvPowerSeries (Fin m) K) :
    evalSeries (MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin m) p) v =
      MvPolynomial.aeval v p := by
  rw [evalSeries_def, MvPolynomial.aeval_rename]; simp [Function.comp_def]

/-- Specializing `shiftedPolySystem g α i` at $\mathbf{u} = \mathbf{0}$ yields the origin-shifted
polynomial `shiftedOriginPolySystem g α i`. -/
theorem specZeroU_shiftedPolySystem (g : Fin n → MvPolynomial (Fin n) K)
    (α : Fin n → K) (i : Fin n) :
    specZeroU (shiftedPolySystem g α i) = shiftedOriginPolySystem g α i := by
  simp [shiftedPolySystem, shiftedOriginPolySystem]

/-- The point $\alpha$ is a root of `shiftedPolySystem g α` at $\mathbf{u} = \mathbf{0}$. -/
theorem evalAtZeroU_shiftedPolySystem_self (g : Fin n → MvPolynomial (Fin n) K)
    (α : Fin n → K) (i : Fin n) :
    evalAtZeroU (shiftedPolySystem g α i) α = 0 := by
  rw [evalAtZeroU_eq_eval_specZeroU, specZeroU_shiftedPolySystem, eval_shiftedOriginPolySystem_self]

/-- The partial Jacobian matrix $\mathrm{Jac}_{\mathbf{x}}(\mathcal{Q})(\alpha, \mathbf{0})$ of
`shiftedPolySystem g α` equals `TauCeti.jacobiMatrixAt g α`. -/
@[simp] theorem jacobianXAtZero_shiftedPolySystem (g : Fin n → MvPolynomial (Fin n) K)
    (α : Fin n → K) : jacobianXAtZero (shiftedPolySystem g α) α = TauCeti.jacobiMatrixAt g α := by
  rw [jacobianXAtZero_eq_jacobiMatrixAt_specZeroU]
  simp only [specZeroU_shiftedPolySystem]
  exact jacobiMatrixAt_shiftedOriginPolySystem g α α

/-- The formal power series solution $\mathbf{v} = (v_1, \dots, v_n) \in K[[u_1, \dots, u_n]]^n$ of
the shifted system $\mathcal{Q}(\mathbf{v}, \mathbf{u}) = \mathbf{0}$ around $\alpha$. -/
noncomputable def shiftedPowerSeriesSol (g : Fin n → MvPolynomial (Fin n) K) (α : Fin n → K) :
    Fin n → MvPowerSeries (Fin n) K :=
  newtonPowerSeriesSol (shiftedPolySystem g α) α

/-- Definitional expansion of `shiftedPowerSeriesSol`. -/
theorem shiftedPowerSeriesSol_def (g : Fin n → MvPolynomial (Fin n) K) (α : Fin n → K) :
    shiftedPowerSeriesSol g α = newtonPowerSeriesSol (shiftedPolySystem g α) α := by rfl

/-- Embedding a multivariate polynomial $p \in K[u_1, \dots, u_n]$ into $K[[u_1, \dots, u_n]]$
coincides with evaluating $p$ at the power series variables `MvPowerSeries.X`. -/
theorem coe_mvPolynomial_eq_aeval_X (p : MvPolynomial (Fin n) K) :
    (p : MvPowerSeries (Fin n) K) = MvPolynomial.aeval MvPowerSeries.X p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp; rfl
  | add p q ihp ihq => push_cast; rw [map_add, ihp, ihq]
  | mul_X p i ih => push_cast; rw [map_mul, MvPolynomial.aeval_X, ih]

/-- Substituting $u_i \mapsto u_i + c_i$ into a polynomial $f \in K[u_1, \dots, u_n]$ and coercing
to $K[[u_1, \dots, u_n]]$ agrees with evaluating $f$ at the shifted power series variables
$u_i + c_i \in K[[u_1, \dots, u_n]]$. -/
theorem coe_aeval_X_add_C (c : Fin n → K) (f : MvPolynomial (Fin n) K) :
    ((MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i)) f :
      MvPolynomial (Fin n) K) : MvPowerSeries (Fin n) K) =
      MvPolynomial.aeval (fun i ↦ MvPowerSeries.X i + MvPowerSeries.C (c i)) f := by
  rw [coe_mvPolynomial_eq_aeval_X, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2; funext i; simp; rfl

/-- If every polynomial $p_i$ in a family $p : \mathrm{Fin}\, n \to K[u_1, \dots, u_n]$ has total
degree at most $1$, then substituting $p$ into $f$ does not increase total degree:
$\deg(f(p_1, \dots, p_n)) \le \deg(f)$. -/
theorem totalDegree_aeval_le_of_totalDegree_le_one
    {p : Fin n → MvPolynomial (Fin n) K} (hp : ∀ i, (p i).totalDegree ≤ 1)
    (f : MvPolynomial (Fin n) K) : (MvPolynomial.aeval p f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.bind₁_monomial]
  calc (MvPolynomial.C (f.coeff d) * ∏ i ∈ d.support, p i ^ d i).totalDegree
    _ ≤ (MvPolynomial.C (f.coeff d)).totalDegree + (∏ i ∈ d.support, p i ^ d i).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + ∑ i ∈ d.support, (p i ^ d i).totalDegree := by
        rw [MvPolynomial.totalDegree_C]
        exact Nat.add_le_add_left (MvPolynomial.totalDegree_finsetProd d.support _) 0
    _ ≤ ∑ i ∈ d.support, d i * (p i).totalDegree := by
        rw [zero_add]; exact Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow (p i) (d i)
    _ ≤ ∑ i ∈ d.support, d i * 1 := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (d i) (hp i)
    _ = d.sum (fun _ e ↦ e) := by simp [Finsupp.sum]
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hd

/-- Every coordinate variable $X_i \in K[u_1, \dots, u_n]$ has total degree at most $1$. -/
theorem totalDegree_X_le_one (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) K).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · rw [Subsingleton.elim (MvPolynomial.X i : MvPolynomial (Fin n) K) 0]; simp
  · simp

/-- Each affine coordinate shift $X_i + C(c_i)$ has total degree at most $1$. -/
theorem totalDegree_X_add_C_le_one (c : K) (i : Fin n) :
    (MvPolynomial.X i + MvPolynomial.C c : MvPolynomial (Fin n) K).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le_one i) ?_)
  rw [MvPolynomial.totalDegree_C]; omega

/-- Affine coordinate translation $u_i \mapsto u_i + c_i$ preserves any upper bound on total
degree. -/
theorem totalDegree_aeval_X_add_C_le (c : Fin n → K) (f : MvPolynomial (Fin n) K) :
    (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i)) f).totalDegree ≤
      f.totalDegree :=
  totalDegree_aeval_le_of_totalDegree_le_one (fun i ↦ totalDegree_X_add_C_le_one (c i) i) f

/-- Composing the forward translation $u_i \mapsto u_i + c_i$ with the inverse translation
$u_i \mapsto u_i - c_i$ is the identity on $K[u_1, \dots, u_n]$. -/
theorem aeval_X_sub_C_aeval_X_add_C (c : Fin n → K) (f : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (fun i ↦ MvPolynomial.X i - MvPolynomial.C (c i))
      (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i)) f) = f := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hfun : (fun i : Fin n ↦ MvPolynomial.aeval
      (fun j ↦ MvPolynomial.X j - MvPolynomial.C (c j))
      (MvPolynomial.X i + MvPolynomial.C (c i))) = MvPolynomial.X := by funext i; simp
  rw [hfun, MvPolynomial.aeval_X_left, AlgHom.id_apply]

/-- Composing the forward translation $u_i \mapsto u_i + c_i$ with itself translates by $2 c_i$:
$u_i \mapsto u_i + 2 c_i$. -/
private theorem aeval_X_add_C_aeval_X_add_C (c : Fin n → K) (f : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i))
      (MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (c i)) f) =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (2 * c i)) f := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]; congr 2; funext i; simp [two_mul, add_assoc]

/-- Steps 3 and 4 of Algorithm 2: compute the Newton-Hensel lifted
power series iterate $\mathbf{v}^{(\lceil \log_2(\Delta + 1) \rceil)}$ for
`shiftedPolySystem g α`, evaluate $h$ at this iterate, and truncate to total degree $\le \Delta$
(via `MvPowerSeries.truncTotal (Δ + 1)`), producing the intermediate polynomial $\ell$. -/
noncomputable def representationShiftedPoly (g : Fin n → MvPolynomial (Fin n) K)
    (h : MvPolynomial (Fin n) K) (α : Fin n → K) (Δ : ℕ) : MvPolynomial (Fin n) K :=
  MvPowerSeries.truncTotal (Δ + 1)
    (MvPolynomial.aeval
      (newtonLiftSeq (shiftedPolySystem g α) α (Nat.clog 2 (Δ + 1))) h)

/-- Definitional expansion of `representationShiftedPoly`. -/
theorem representationShiftedPoly_def (g : Fin n → MvPolynomial (Fin n) K)
    (h : MvPolynomial (Fin n) K) (α : Fin n → K) (Δ : ℕ) :
    representationShiftedPoly g h α Δ =
      MvPowerSeries.truncTotal (Δ + 1)
        (MvPolynomial.aeval
          (newtonLiftSeq (shiftedPolySystem g α) α (Nat.clog 2 (Δ + 1))) h) := by rfl

/-- **Algorithm 2**: the polynomial representation algorithm,
obtained by applying the inverse translation $u_i \leftarrow u_i - g_i(\alpha)$ (as in Appendix A,
line 968) to the truncated shifted polynomial `representationShiftedPoly g h α Δ`. -/
noncomputable def representationAlg (g : Fin n → MvPolynomial (Fin n) K)
    (h : MvPolynomial (Fin n) K) (α : Fin n → K) (Δ : ℕ) : MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval α (g i)))
    (representationShiftedPoly g h α Δ)

/-- Definitional expansion of `representationAlg`. -/
theorem representationAlg_def (g : Fin n → MvPolynomial (Fin n) K)
    (h : MvPolynomial (Fin n) K) (α : Fin n → K) (Δ : ℕ) :
    representationAlg g h α Δ =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.X i - MvPolynomial.C (MvPolynomial.eval α (g i)))
        (representationShiftedPoly g h α Δ) := by rfl

/-- The literal `+` translation formula $\ell(u_1 + g_1(\alpha), \dots, u_n + g_n(\alpha))$ printed
in Step 5 of Algorithm 2 (line 673). -/
noncomputable def representationAlgPlusSign (g : Fin n → MvPolynomial (Fin n) K)
    (h : MvPolynomial (Fin n) K) (α : Fin n → K) (Δ : ℕ) : MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (MvPolynomial.eval α (g i)))
    (representationShiftedPoly g h α Δ)

/-- Definitional expansion of `representationAlgPlusSign`. -/
theorem representationAlgPlusSign_def (g : Fin n → MvPolynomial (Fin n) K)
    (h : MvPolynomial (Fin n) K) (α : Fin n → K) (Δ : ℕ) :
    representationAlgPlusSign g h α Δ =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (MvPolynomial.eval α (g i)))
        (representationShiftedPoly g h α Δ) := by rfl

end RepresentationAlgorithm

section RepresentationCorrectness

variable {K : Type*} [Field K] {n : ℕ}

/-- For $\alpha \in \mathrm{fullRankLocus}\, g$, the constant coefficient vector of
`shiftedPowerSeriesSol g α` is $\alpha$. -/
theorem constantCoeff_shiftedPowerSeriesSol {g : Fin n → MvPolynomial (Fin n) K}
    {α : Fin n → K} (hα : α ∈ fullRankLocus g) (i : Fin n) :
    MvPowerSeries.constantCoeff (shiftedPowerSeriesSol g α i) = α i := by
  refine constantCoeff_newtonPowerSeriesSol (evalAtZeroU_shiftedPolySystem_self g α) ?_ i
  rw [jacobianXAtZero_shiftedPolySystem]
  exact isUnit_det_jacobiMatrixAt_of_mem_fullRankLocus hα

/-- For $\alpha \in \mathrm{fullRankLocus}\, g$, `shiftedPowerSeriesSol g α` is an exact power
series root of `shiftedPolySystem g α`. -/
theorem evalSeries_shiftedPolySystem_shiftedPowerSeriesSol
    {g : Fin n → MvPolynomial (Fin n) K} {α : Fin n → K} (hα : α ∈ fullRankLocus g) (i : Fin n) :
    evalSeries (shiftedPolySystem g α i) (shiftedPowerSeriesSol g α) = 0 := by
  refine evalSeries_newtonPowerSeriesSol (evalAtZeroU_shiftedPolySystem_self g α) ?_ i
  rw [jacobianXAtZero_shiftedPolySystem]
  exact isUnit_det_jacobiMatrixAt_of_mem_fullRankLocus hα

/-- **Elimination identity on generators**: for $\alpha \in \mathrm{fullRankLocus}\, g$, evaluating
each generator $g_i$ at `shiftedPowerSeriesSol g α` yields $u_i + g_i(\alpha)$ in
$K[[u_1, \dots, u_n]]$. -/
theorem aeval_shiftedPowerSeriesSol_generator
    {g : Fin n → MvPolynomial (Fin n) K} {α : Fin n → K} (hα : α ∈ fullRankLocus g) (i : Fin n) :
    MvPolynomial.aeval (shiftedPowerSeriesSol g α) (g i) =
      MvPowerSeries.X i + MvPowerSeries.C (MvPolynomial.eval α (g i)) := by
  have h0 := evalSeries_shiftedPolySystem_shiftedPowerSeriesSol hα i
  simp only [shiftedPolySystem_apply, evalSeries_sub, evalSeries_rename_inl,
    evalSeries_X_inr, evalSeries_C] at h0
  linear_combination h0

/-- **Elimination identity on composed polynomials**: for $\alpha \in \mathrm{fullRankLocus}\, g$
and any polynomial $f \in K[u_1, \dots, u_n]$, evaluating $h = f(g_1, \dots, g_n)$ at
`shiftedPowerSeriesSol g α` yields the shifted polynomial
$f(u_1 + g_1(\alpha), \dots, u_n + g_n(\alpha))$ coerced into $K[[u_1, \dots, u_n]]$. -/
theorem aeval_shiftedPowerSeriesSol_aeval
    {g : Fin n → MvPolynomial (Fin n) K} {α : Fin n → K} (hα : α ∈ fullRankLocus g)
    (f : MvPolynomial (Fin n) K) :
    MvPolynomial.aeval (shiftedPowerSeriesSol g α) (MvPolynomial.aeval g f) =
      ((MvPolynomial.aeval
        (fun i ↦ MvPolynomial.X i + MvPolynomial.C (MvPolynomial.eval α (g i))) f :
          MvPolynomial (Fin n) K) : MvPowerSeries (Fin n) K) := by
  rw [coe_aeval_X_add_C, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 2; funext i
  exact aeval_shiftedPowerSeriesSol_generator hα i

/-- For $\alpha \in \mathrm{fullRankLocus}\, g$ and any polynomial $h \in K[x_1, \dots, x_n]$, the
degree-$\le \Delta$ truncation `representationShiftedPoly g h α Δ` using the Newton-Hensel iterate
at step $\lceil \log_2(\Delta + 1) \rceil$ coincides with the degree-$\le \Delta$ truncation of
$h(\mathbf{v})$ evaluated at the exact power series solution $\mathbf{v} =
\mathrm{shiftedPowerSeriesSol}\, g\, \alpha$. -/
theorem representationShiftedPoly_eq_truncTotal_sol
    {g : Fin n → MvPolynomial (Fin n) K} {α : Fin n → K} (hα : α ∈ fullRankLocus g)
    (h : MvPolynomial (Fin n) K) (Δ : ℕ) :
    representationShiftedPoly g h α Δ =
      MvPowerSeries.truncTotal (Δ + 1) (MvPolynomial.aeval (shiftedPowerSeriesSol g α) h) := by
  set k := Nat.clog 2 (Δ + 1); set vk := newtonLiftSeq (shiftedPolySystem g α) α k
  set v := shiftedPowerSeriesSol g α
  have hdet : IsUnit (jacobianXAtZero (shiftedPolySystem g α) α).det := by
    rw [jacobianXAtZero_shiftedPolySystem]; exact isUnit_det_jacobiMatrixAt_of_mem_fullRankLocus hα
  have hord_vec :=
    two_pow_le_order_newtonLiftSeq_sub_sol (evalAtZeroU_shiftedPolySystem_self g α) hdet k
  have hord_h : (2 ^ k : ℕ∞) ≤ (MvPolynomial.aeval vk h - MvPolynomial.aeval v h).order := by
    rw [← evalSeries_rename_inl (m := n) h vk, ← evalSeries_rename_inl (m := n) h v]
    exact le_order_evalSeries_sub hord_vec (MvPolynomial.rename Sum.inl h)
  have hk : Δ + 1 ≤ 2 ^ k := Nat.le_pow_clog (by omega) (Δ + 1)
  ext e
  rw [representationShiftedPoly_def, MvPowerSeries.coeff_truncTotal_eq_ite,
    MvPowerSeries.coeff_truncTotal_eq_ite]
  split_ifs with he
  · have h0 := MvPowerSeries.coeff_of_lt_order
      (lt_of_lt_of_le (by exact_mod_cast lt_of_lt_of_le he hk) hord_h)
    rwa [map_sub, sub_eq_zero] at h0
  · rfl

/-- **Exact evaluation of Steps 3–4 (`representationShiftedPoly`)**: for
$\alpha \in \mathrm{fullRankLocus}\, g$ and $f \in K[u_1, \dots, u_n]$ with $\deg(f) \le \Delta$,
`representationShiftedPoly g (MvPolynomial.aeval g f) α Δ` equals the shifted polynomial
$\ell(\mathbf{u}) = f(u_1 + g_1(\alpha), \dots, u_n + g_n(\alpha))$. -/
theorem representationShiftedPoly_eq_aeval_add
    {g : Fin n → MvPolynomial (Fin n) K} {α : Fin n → K} (hα : α ∈ fullRankLocus g)
    {f : MvPolynomial (Fin n) K} {Δ : ℕ} (hf : f.totalDegree ≤ Δ) :
    representationShiftedPoly g (MvPolynomial.aeval g f) α Δ =
      MvPolynomial.aeval
        (fun i ↦ MvPolynomial.X i + MvPolynomial.C (MvPolynomial.eval α (g i))) f := by
  rw [representationShiftedPoly_eq_truncTotal_sol hα, aeval_shiftedPowerSeriesSol_aeval hα]
  exact (MvPowerSeries.truncTotal_coe_eq_self_iff _ (Nat.succ_ne_zero Δ)).mpr
    (Nat.lt_succ_of_le ((totalDegree_aeval_X_add_C_le _ f).trans hf))

/-- **Correctness of Algorithm 2 on `aeval g f`**: for $\alpha \in \mathrm{fullRankLocus}\, g$ and
any polynomial $f \in K[u_1, \dots, u_n]$ of total degree at most $\Delta$,
`representationAlg g (MvPolynomial.aeval g f) α Δ = f`. -/
theorem representationAlg_aeval_eq
    {g : Fin n → MvPolynomial (Fin n) K} {α : Fin n → K} (hα : α ∈ fullRankLocus g)
    {f : MvPolynomial (Fin n) K} {Δ : ℕ} (hf : f.totalDegree ≤ Δ) :
    representationAlg g (MvPolynomial.aeval g f) α Δ = f := by
  rw [representationAlg_def, representationShiftedPoly_eq_aeval_add hα hf,
    aeval_X_sub_C_aeval_X_add_C]

/-- **Reconstruction identity for Algorithm 2**: if $h = f(g_1, \dots, g_n)$ for some polynomial
$f \in K[u_1, \dots, u_n]$ of total degree at most $\Delta$ and
$\alpha \in \mathrm{fullRankLocus}\, g$, then evaluating the output `representationAlg g h α Δ` at
$g = (g_1, \dots, g_n)$ recovers $h$. -/
theorem aeval_representationAlg_eq
    {g : Fin n → MvPolynomial (Fin n) K} {α : Fin n → K} (hα : α ∈ fullRankLocus g)
    {h : MvPolynomial (Fin n) K} {Δ : ℕ}
    (hh : ∃ f : MvPolynomial (Fin n) K, f.totalDegree ≤ Δ ∧ MvPolynomial.aeval g f = h) :
    MvPolynomial.aeval g (representationAlg g h α Δ) = h := by
  rcases hh with ⟨f, hf, rfl⟩; rw [representationAlg_aeval_eq hα hf]

/-- **Main Representation Correctness Theorem**: if $g = (g_1, \dots, g_n)$ are algebraically
independent over $K$, $\alpha \in \mathrm{fullRankLocus}\, g$, $h \in K[g_1, \dots, g_n]$, and
$\Delta \ge \deg(\mathrm{representationPoly}\, hg\, h)$, then `representationAlg g h.1 α Δ` equals
the unique representing polynomial `representationPoly hg h`. -/
theorem representationAlg_eq_representationPoly
    {g : Fin n → MvPolynomial (Fin n) K} (hg : AlgebraicIndependent K g)
    {α : Fin n → K} (hα : α ∈ fullRankLocus g)
    (h : generatedSubalgebra g) {Δ : ℕ}
    (hΔ : (representationPoly hg h).totalDegree ≤ Δ) :
    representationAlg g (h : MvPolynomial (Fin n) K) α Δ = representationPoly hg h := by
  conv_lhs => rw [← aeval_representationPoly hg h]
  exact representationAlg_aeval_eq hα hΔ

/-- **Effect of the literal `+` translation sign in Step 5 of Algorithm 2**: for
$\alpha \in \mathrm{fullRankLocus}\, g$ and $\deg(f) \le \Delta$, applying the `+` shift
`representationAlgPlusSign` produces $f(u_1 + 2 g_1(\alpha), \dots, u_n + 2 g_n(\alpha))$ rather
than $f(u_1, \dots, u_n)$. -/
theorem representationAlgPlusSign_aeval_eq
    {g : Fin n → MvPolynomial (Fin n) K} {α : Fin n → K} (hα : α ∈ fullRankLocus g)
    {f : MvPolynomial (Fin n) K} {Δ : ℕ} (hf : f.totalDegree ≤ Δ) :
    representationAlgPlusSign g (MvPolynomial.aeval g f) α Δ =
      MvPolynomial.aeval
        (fun i ↦ MvPolynomial.X i + MvPolynomial.C (2 * MvPolynomial.eval α (g i))) f := by
  rw [representationAlgPlusSign_def, representationShiftedPoly_eq_aeval_add hα hf,
    aeval_X_add_C_aeval_X_add_C]

/-- **Source erratum witness for Step 5 translation sign**: for $K = \mathbb{Q}$, $n = 1$,
$g = (x_1)$, $f = u_1$, $h = x_1$, $\alpha = (1)$, and $\Delta = 1$, we have
$\alpha \in \mathrm{fullRankLocus}\, g$, `representationAlg g h α 1 = u_1 = f`, whereas the literal
`+` formula `representationAlgPlusSign g h α 1` returns $u_1 + 2 \neq u_1$. -/
theorem errata_alg2_step5_plus_sign_mismatch :
    let g : Fin 1 → MvPolynomial (Fin 1) ℚ := ![MvPolynomial.X 0]
    let f : MvPolynomial (Fin 1) ℚ := MvPolynomial.X 0
    let α : Fin 1 → ℚ := ![1]
    α ∈ fullRankLocus g ∧ MvPolynomial.aeval g f = f ∧ representationAlg g f α 1 = f ∧
      representationAlgPlusSign g f α 1 = MvPolynomial.X 0 + MvPolynomial.C 2 ∧
      representationAlgPlusSign g f α 1 ≠ f := by
  intro g f α
  have hα : α ∈ fullRankLocus g := by
    rw [mem_fullRankLocus_iff, Matrix.det_fin_one]
    simp [TauCeti.jacobiMatrixAt_apply, g, MvPolynomial.pderiv_X]
  have haeval : MvPolynomial.aeval g f = f := by simp [g, f]
  have hf_deg : f.totalDegree ≤ 1 := totalDegree_X_le_one 0
  have halg : representationAlg g f α 1 = f := by
    conv_lhs => rw [← haeval]; exact representationAlg_aeval_eq hα hf_deg
  have hplus : representationAlgPlusSign g f α 1 = MvPolynomial.X 0 + MvPolynomial.C 2 := by
    conv_lhs => rw [← haeval]; rw [representationAlgPlusSign_aeval_eq hα hf_deg]; simp [f, g, α]
  refine ⟨hα, haeval, halg, hplus, fun heq ↦ ?_⟩
  have hev := congrArg (MvPolynomial.eval (0 : Fin 1 → ℚ)) heq
  simp [hplus, f] at hev

end RepresentationCorrectness

/-! ### 5. Schwartz-Zippel Monte Carlo Bound, Complexity, and Adaptive Degree-Doubling -/

section SchwartzZippelAndComplexity

/-- **Schwartz-Zippel probability bound for the complement of `fullRankLocus`**: over a field $K$ of
characteristic zero, if $g = (g_1, \dots, g_n)$ are algebraically independent over $K$, then for any
finite sampling set $S \subseteq K$, the fraction of points in $S^n$ falling outside
`fullRankLocus g` is at most $\deg(\det \mathrm{Jac}_{\mathbf{x}}(g)) / |S|$. -/
theorem schwartz_zippel_compl_fullRankLocus {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {n : ℕ} {g : Fin n → MvPolynomial (Fin n) K} (hg : AlgebraicIndependent K g) (S : Finset K) :
    (((Fintype.piFinset fun _ : Fin n ↦ S).filter (fun α ↦ α ∉ fullRankLocus g)).card : ℚ≥0) /
      (S.card ^ n : ℚ≥0) ≤
      ((MvPolynomial.jacobianMatrix g).det.totalDegree : ℚ≥0) / (S.card : ℚ≥0) := by
  have hdet_ne : (MvPolynomial.jacobianMatrix g).det ≠ 0 :=
    (algebraicIndependent_iff_det_jacobianMatrix_ne_zero g).mp hg
  have hfilter :
      (Fintype.piFinset fun _ : Fin n ↦ S).filter (fun α ↦ α ∉ fullRankLocus g) =
        (Fintype.piFinset fun _ : Fin n ↦ S).filter
          (fun α ↦ MvPolynomial.eval α (MvPolynomial.jacobianMatrix g).det = 0) := by
    ext α; simp [eval_det_jacobianMatrix]
  rw [hfilter]; exact MvPolynomial.schwartz_zippel_totalDegree hdet_ne S

private theorem card_filter_univ_pi_eq_card_filter_piFinset {K : Type*}
    {n : ℕ} (S : Finset K) (P : (Fin n → K) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun α : Fin n → S ↦ P (fun i ↦ (α i : K)))).card =
      ((Fintype.piFinset fun _ : Fin n ↦ S).filter P).card := by
  classical
  let emb : (Fin n → S) ↪ (Fin n → K) :=
    ⟨fun α i ↦ (α i : K), fun α₁ α₂ h ↦ funext fun i ↦ Subtype.ext (congrFun h i)⟩
  have hmap : Finset.map emb
      (Finset.univ.filter (fun α : Fin n → S ↦ P (fun i ↦ (α i : K)))) =
      (Fintype.piFinset fun _ : Fin n ↦ S).filter P := by
    ext β
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fintype.mem_piFinset, emb]
    exact ⟨by rintro ⟨α, hP, rfl⟩; exact ⟨fun i ↦ (α i).2, hP⟩,
      fun ⟨hβ, hP⟩ ↦ ⟨fun i ↦ ⟨β i, hβ i⟩, hP, rfl⟩⟩
  rw [← hmap, Finset.card_map]

/-- **Schwartz-Zippel cardinality bound on `Fin n → S`**: over a field $K$ of characteristic zero,
if $g = (g_1, \dots, g_n)$ are algebraically independent over $K$, then for any finite subset
$S \subseteq K$, the number of grid points $\alpha \in S^n$ with $\alpha \notin
\mathrm{fullRankLocus}\, g$ is at most $\deg(\det \mathrm{Jac}_{\mathbf{x}}(g)) \cdot |S|^{n-1}$. -/
theorem card_compl_fullRankLocus_le {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {n : ℕ} {g : Fin n → MvPolynomial (Fin n) K} (hg : AlgebraicIndependent K g) (S : Finset K) :
    (Finset.univ.filter (fun α : Fin n → S ↦ (fun i ↦ (α i : K)) ∉ fullRankLocus g)).card ≤
      (MvPolynomial.jacobianMatrix g).det.totalDegree * S.card ^ (n - 1) := by
  rw [card_filter_univ_pi_eq_card_filter_piFinset S (fun β ↦ β ∉ fullRankLocus g)]
  have hdet_ne := (algebraicIndependent_iff_det_jacobianMatrix_ne_zero g).mp hg
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : ((Fintype.piFinset fun _ : Fin 0 ↦ S).filter
        (fun α ↦ α ∉ fullRankLocus g)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro α _
      rw [not_not, mem_fullRankLocus_iff_eval_det_ne_zero]
      rw [(MvPolynomial.jacobianMatrix g).det.eq_C_of_isEmpty] at hdet_ne ⊢; simp
    rw [hempty]; exact Nat.zero_le _
  · rcases Nat.eq_zero_or_pos S.card with hS0 | hSpos
    · have hpi : (Fintype.piFinset fun _ : Fin n ↦ S) = ∅ := by
        rw [← Finset.card_eq_zero, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, hS0, zero_pow hn.ne']
      simp [hpi]
    · have hsz := schwartz_zippel_compl_fullRankLocus hg S
      have hSn_pos : (0 : ℚ≥0) < (S.card ^ n : ℚ≥0) := by positivity
      have hS_ne : (S.card : ℚ≥0) ≠ 0 := by positivity
      rw [div_le_iff₀ hSn_pos] at hsz
      have hpow : (S.card ^ n : ℚ≥0) = (S.card : ℚ≥0) * (S.card ^ (n - 1) : ℚ≥0) := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      rw [hpow, ← mul_assoc, div_mul_cancel₀ _ hS_ne] at hsz; exact_mod_cast hsz

/-- When $n > 0$ and $|S| > 2 \deg(\det \mathrm{Jac}_{\mathbf{x}}(g))$, strictly fewer than half of
the points in $S^n$ lie outside `fullRankLocus g` (error probability $< 1/2$). -/
theorem two_mul_card_compl_fullRankLocus_lt {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {n : ℕ} {g : Fin n → MvPolynomial (Fin n) K} (hg : AlgebraicIndependent K g) (S : Finset K)
    (hn : 0 < n) (hS : 2 * (MvPolynomial.jacobianMatrix g).det.totalDegree < S.card) :
    2 * (Finset.univ.filter (fun α : Fin n → S ↦ (fun i ↦ (α i : K)) ∉ fullRankLocus g)).card <
      S.card ^ n := by
  have hSpos : 0 < S.card := by omega
  calc 2 * (Finset.univ.filter (fun α : Fin n → S ↦ (fun i ↦ (α i : K)) ∉ fullRankLocus g)).card
    _ ≤ 2 * ((MvPolynomial.jacobianMatrix g).det.totalDegree * S.card ^ (n - 1)) :=
        Nat.mul_le_mul_left 2 (card_compl_fullRankLocus_le hg S)
    _ = (2 * (MvPolynomial.jacobianMatrix g).det.totalDegree) * S.card ^ (n - 1) := by ring
    _ < S.card * S.card ^ (n - 1) := Nat.mul_lt_mul_of_pos_right hS (Nat.pow_pos hSpos)
    _ = S.card ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]

/-- **Monte Carlo success probability $> 1/2$**: when $n > 0$ and
$|S| > 2 \deg(\det \mathrm{Jac}_{\mathbf{x}}(g))$, strictly more than half of the grid points in
$S^n$ belong to `fullRankLocus g`. -/
theorem card_grid_lt_two_mul_card_fullRankLocus {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {n : ℕ} {g : Fin n → MvPolynomial (Fin n) K} (hg : AlgebraicIndependent K g) (S : Finset K)
    (hn : 0 < n) (hS : 2 * (MvPolynomial.jacobianMatrix g).det.totalDegree < S.card) :
    S.card ^ n <
      2 * (Finset.univ.filter
        (fun α : Fin n → S ↦ (fun i ↦ (α i : K)) ∈ fullRankLocus g)).card := by
  have hsum :
      (Finset.univ.filter (fun α : Fin n → S ↦ (fun i ↦ (α i : K)) ∈ fullRankLocus g)).card +
        (Finset.univ.filter (fun α : Fin n → S ↦ (fun i ↦ (α i : K)) ∉ fullRankLocus g)).card =
        S.card ^ n := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_coe]
  have hlt := two_mul_card_compl_fullRankLocus_lt hg S hn hS; omega

/-- **Monte Carlo repetition error amplification (`main.tex:716`)**: if a single trial has error
probability $0 \le p$ with $2 p \le 1$, then $r$ independent trials fail with probability
$p^r \le (1 / 2)^r$. -/
theorem error_prob_pow_le_inv_two_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1) (r : ℕ) :
    p ^ r ≤ (1 / 2 : ℝ) ^ r :=
  pow_le_pow_left₀ hp0 (by linarith) r

/-- For any single-trial error probability $0 \le p$ with $2 p \le 1$ and any $\varepsilon > 0$,
there exists $r \in \mathbb{N}$ such that $p^r < \varepsilon$. -/
theorem exists_pow_lt_of_two_mul_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : 2 * p ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ r : ℕ, p ^ r < ε := by
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨r, (error_prob_pow_le_inv_two_pow hp0 hp1 r).trans_lt hr⟩

/-- Total arithmetic operation count bound for Algorithm 2 (
lines 681–710): evaluating $g(\alpha)$, Newton-Hensel lifting, evaluating $h$ at the lifted
series, and translating/evaluating $\ell$. -/
def representationTotalCost (n L₁ L₂ : ℕ) (M : ℕ → ℕ → ℕ) (Δ : ℕ) : ℕ :=
  L₁ + liftingTruncatedCost n L₁ n M Δ + L₂ * M (max 1 Δ) n + 2 * (L₁ + n + L₂)

/-- Definitional expansion of `representationTotalCost`. -/
theorem representationTotalCost_def (n L₁ L₂ : ℕ) (M : ℕ → ℕ → ℕ) (Δ : ℕ) :
    representationTotalCost n L₁ L₂ M Δ =
      L₁ + liftingTruncatedCost n L₁ n M Δ + L₂ * M (max 1 Δ) n + 2 * (L₁ + n + L₂) := by rfl

/-- Concrete circuit arithmetic operation count for Algorithm 2 using a Newton-Hensel step SLP of
length `L_step`. -/
def representationCircuitTotalCost (n L_step L₁ L₂ : ℕ) (M : ℕ → ℕ → ℕ) (Δ : ℕ) : ℕ :=
  L₁ + liftingCircuitTruncatedCost L_step n M Δ + L₂ * M (max 1 Δ) n + 2 * (L₁ + n + L₂)

/-- Definitional expansion of `representationCircuitTotalCost`. -/
@[simp] theorem representationCircuitTotalCost_def (n L_step L₁ L₂ : ℕ)
    (M : ℕ → ℕ → ℕ) (Δ : ℕ) :
    representationCircuitTotalCost n L_step L₁ L₂ M Δ =
      L₁ + liftingCircuitTruncatedCost L_step n M Δ +
        L₂ * M (max 1 Δ) n + 2 * (L₁ + n + L₂) := by rfl

/-- When `1 ≤ c` and `L_step ≤ c * (n * L₁ + n ^ 4)`, the concrete circuit cost
`representationCircuitTotalCost` is at most `c * representationTotalCost`. -/
theorem representationCircuitTotalCost_le_mul {c n L_step L₁ L₂ : ℕ}
    (hc : 1 ≤ c) (hL : L_step ≤ c * (n * L₁ + n ^ 4)) (M : ℕ → ℕ → ℕ) (Δ : ℕ) :
    representationCircuitTotalCost n L_step L₁ L₂ M Δ ≤
      c * representationTotalCost n L₁ L₂ M Δ := by
  rw [representationCircuitTotalCost_def, representationTotalCost_def]
  have h1 := liftingCircuitTruncatedCost_le_mul (m := n) hL M Δ
  have h2 := Nat.le_mul_of_pos_left L₁ hc
  have h3 := Nat.le_mul_of_pos_left (L₂ * M (max 1 Δ) n) hc
  have h4 := Nat.le_mul_of_pos_left (2 * (L₁ + n + L₂)) hc
  calc L₁ + liftingCircuitTruncatedCost L_step n M Δ + L₂ * M (max 1 Δ) n + 2 * (L₁ + n + L₂)
    _ ≤ c * L₁ + c * liftingTruncatedCost n L₁ n M Δ + c * (L₂ * M (max 1 Δ) n) +
          c * (2 * (L₁ + n + L₂)) := by omega
    _ = c * (L₁ + liftingTruncatedCost n L₁ n M Δ + L₂ * M (max 1 Δ) n +
          2 * (L₁ + n + L₂)) := by ring

/-- **Complexity bound of Theorems 1.1 and 3.4**: when $n > 0$ and $\mathcal{M}(\cdot, n)$ is
monotone, `representationTotalCost n L₁ L₂ M Δ` is at most $(\lceil \log_2(\Delta + 1) \rceil + 4)
(n L_1 + n^4 + L_2 + n + 1) \max(1, \mathcal{M}(\max(1, \Delta), n))$. -/
theorem representationTotalCost_le_of_monotone (n L₁ L₂ : ℕ) (M : ℕ → ℕ → ℕ) (Δ : ℕ)
    (hn : 0 < n) (hM : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ n ≤ M d₂ n) :
    representationTotalCost n L₁ L₂ M Δ ≤
      (Nat.clog 2 (Δ + 1) + 4) *
        ((n * L₁ + n ^ 4 + L₂ + n + 1) * max 1 (M (max 1 Δ) n)) := by
  set K_steps := Nat.clog 2 (Δ + 1); set M_max := max 1 (M (max 1 Δ) n)
  have h1_le_M : 1 ≤ M_max := le_max_left 1 _
  have hM_top : M (max 1 Δ) n ≤ M_max := le_max_right 1 _
  have hL1_le : L₁ ≤ n * L₁ := by simpa using Nat.mul_le_mul_right L₁ hn
  have hlift : liftingTruncatedCost n L₁ n M Δ ≤
      (K_steps + 1) * ((n * L₁ + n ^ 4 + L₂ + n + 1) * M_max) :=
    (liftingTruncatedCost_le_of_monotone n L₁ n M Δ hM).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hM_top))
  have hL2 : L₂ * M (max 1 Δ) n ≤ L₂ * M_max := Nat.mul_le_mul_left L₂ hM_top
  have hrem : L₁ + 2 * (L₁ + n + L₂) ≤ (3 * (n * L₁) + 2 * L₂ + 2 * n) * M_max :=
    (by omega : L₁ + 2 * (L₁ + n + L₂) ≤ (3 * (n * L₁) + 2 * L₂ + 2 * n) * 1).trans
      (Nat.mul_le_mul_left _ h1_le_M)
  have htail : L₂ * M (max 1 Δ) n + (L₁ + 2 * (L₁ + n + L₂)) ≤
      3 * ((n * L₁ + n ^ 4 + L₂ + n + 1) * M_max) := by
    calc L₂ * M (max 1 Δ) n + (L₁ + 2 * (L₁ + n + L₂))
      _ ≤ L₂ * M_max + (3 * (n * L₁) + 2 * L₂ + 2 * n) * M_max := Nat.add_le_add hL2 hrem
      _ = (3 * (n * L₁) + 3 * L₂ + 2 * n) * M_max := by ring
      _ ≤ (3 * (n * L₁ + n ^ 4 + L₂ + n + 1)) * M_max := Nat.mul_le_mul_right M_max (by omega)
      _ = 3 * ((n * L₁ + n ^ 4 + L₂ + n + 1) * M_max) := by ring
  rw [representationTotalCost_def]
  calc L₁ + liftingTruncatedCost n L₁ n M Δ + L₂ * M (max 1 Δ) n + 2 * (L₁ + n + L₂)
    _ = liftingTruncatedCost n L₁ n M Δ + (L₂ * M (max 1 Δ) n + (L₁ + 2 * (L₁ + n + L₂))) := by
        ring
    _ ≤ (K_steps + 1) * ((n * L₁ + n ^ 4 + L₂ + n + 1) * M_max) +
          3 * ((n * L₁ + n ^ 4 + L₂ + n + 1) * M_max) := Nat.add_le_add hlift htail
    _ = (K_steps + 4) * ((n * L₁ + n ^ 4 + L₂ + n + 1) * M_max) := by ring

/-- **Straight-Line Program translation for Step 5 of Algorithm 2**: if a straight-line program
$\gamma$ of length $L$ computes $\ell = \mathrm{representationShiftedPoly}\, g\, h\, \alpha\,
\Delta$,
then `γ.translate (fun i ↦ -MvPolynomial.eval α (g i))` computes `representationAlg g h α Δ`. -/
theorem computesPoly_representationAlg_of_computesPoly_shifted
    {K : Type*} [CommRing K] {n L : ℕ} (g : Fin n → MvPolynomial (Fin n) K)
    (h : MvPolynomial (Fin n) K) (α : Fin n → K) (Δ : ℕ) (γ : StraightLineProgram K n L)
    (hγ : γ.ComputesPoly (representationShiftedPoly g h α Δ)) :
    (γ.translate (fun i ↦ -MvPolynomial.eval α (g i))).ComputesPoly
      (representationAlg g h α Δ) := by
  have htr := γ.computesPoly_translate (fun i ↦ -MvPolynomial.eval α (g i)) hγ
  have heq : MvPolynomial.aeval
        (fun i ↦ MvPolynomial.X i + MvPolynomial.C (-MvPolynomial.eval α (g i)))
        (representationShiftedPoly g h α Δ) = representationAlg g h α Δ := by
    rw [representationAlg_def]; congr 2; funext i; rw [map_neg, sub_eq_add_neg]
  rwa [heq] at htr

/-- **SLP forward-translation lemma (`main.tex:696–704`)**: if `γ_f` computes `f`,
`α ∈ fullRankLocus g`, and `f.totalDegree ≤ Δ`, then translating `γ_f` by `g_i(α)` computes
`representationShiftedPoly g (MvPolynomial.aeval g f) α Δ`. -/
theorem computesPoly_representationShiftedPoly_translate
    {K : Type*} [Field K] {n L_f : ℕ} {g : Fin n → MvPolynomial (Fin n) K} {α : Fin n → K}
    (hα : α ∈ fullRankLocus g) {f : MvPolynomial (Fin n) K} {Δ : ℕ} (hf : f.totalDegree ≤ Δ)
    (γ_f : StraightLineProgram K n L_f) (hγ_f : γ_f.ComputesPoly f) :
    (γ_f.translate (fun i ↦ MvPolynomial.eval α (g i))).ComputesPoly
      (representationShiftedPoly g (MvPolynomial.aeval g f) α Δ) := by
  rw [representationShiftedPoly_eq_aeval_add hα hf]
  exact γ_f.computesPoly_translate (fun i ↦ MvPolynomial.eval α (g i)) hγ_f

/-- **Adaptive degree-doubling correctness**: for $\deg(f) \le 2^k$ and
$\alpha \in \mathrm{fullRankLocus}\, g$, `representationAlg` at $\Delta = 2^k$ recovers $f$. -/
theorem representationAlg_doubling_eq {K : Type*} [Field K] {n : ℕ}
    {g : Fin n → MvPolynomial (Fin n) K} {α : Fin n → K} (hα : α ∈ fullRankLocus g)
    {f : MvPolynomial (Fin n) K} {k : ℕ} (hf : f.totalDegree ≤ 2 ^ k) :
    representationAlg g (MvPolynomial.aeval g f) α (2 ^ k) = f ∧
      MvPolynomial.aeval g (representationAlg g (MvPolynomial.aeval g f) α (2 ^ k)) =
        MvPolynomial.aeval g f :=
  ⟨representationAlg_aeval_eq hα hf, by rw [representationAlg_aeval_eq hα hf]⟩

/-- **Explicit deterministic log-factor bound for Algorithm 2 (Theorems 1.1 & 3.4)**: for $n > 0$
and monotone, at-least-linear $\mathcal{M}(\cdot, n)$, `representationTotalCost n L₁ L₂ M Δ` is at
most $9 B (\lfloor \log_2 B \rfloor + 2)$ where $B = (n L_1 + n^4 + L_2) \mathcal{M}(\max(1,
\Delta), n)$. -/
theorem representationTotalCost_le_nine_mul_log (n L₁ L₂ Δ : ℕ) (M : ℕ → ℕ → ℕ)
    (hn : 0 < n) (hmono : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ n ≤ M d₂ n) (hlin : ∀ d : ℕ, d ≤ M d n) :
    let B := (n * L₁ + n ^ 4 + L₂) * M (max 1 Δ) n
    representationTotalCost n L₁ L₂ M Δ ≤ 9 * B * (Nat.log 2 B + 2) := by
  intro B; set Δ' := max 1 Δ
  have hn1 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
  have hnn : n ≤ n ^ 4 := (pow_one n).symm.trans_le (Nat.pow_le_pow_right hn (by omega))
  have hlin_coef : n * L₁ + n ^ 4 + L₂ + n + 1 ≤ 3 * (n * L₁ + n ^ 4 + L₂) := by omega
  have hM_max_eq : max 1 (M Δ' n) = M Δ' n := max_eq_right ((le_max_left 1 Δ).trans (hlin Δ'))
  have hΔ'_le_B : Δ' ≤ B := (hlin Δ').trans (Nat.le_mul_of_pos_left _ (by omega))
  have hclog_le : Nat.clog 2 (Δ + 1) + 4 ≤ 3 * (Nat.log 2 B + 2) := by
    have h1 := Nat.clog_mono_right 2 (by omega : Δ + 1 ≤ 2 * Δ')
    have h2 : Nat.clog 2 (2 * Δ') ≤ Nat.log 2 (2 * Δ') + 1 :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_pow_succ_log_self one_lt_two _).le
    have h3 : Nat.log 2 (2 * Δ') = Nat.log 2 Δ' + 1 := by
      rw [mul_comm, Nat.log_mul_base one_lt_two (by omega : Δ' ≠ 0)]
    have h4 : Nat.log 2 Δ' ≤ Nat.log 2 B := Nat.log_mono_right hΔ'_le_B
    omega
  calc representationTotalCost n L₁ L₂ M Δ
    _ ≤ (Nat.clog 2 (Δ + 1) + 4) * ((n * L₁ + n ^ 4 + L₂ + n + 1) * max 1 (M Δ' n)) :=
        representationTotalCost_le_of_monotone n L₁ L₂ M Δ hn hmono
    _ = (Nat.clog 2 (Δ + 1) + 4) * ((n * L₁ + n ^ 4 + L₂ + n + 1) * M Δ' n) := by rw [hM_max_eq]
    _ ≤ (3 * (Nat.log 2 B + 2)) * ((3 * (n * L₁ + n ^ 4 + L₂)) * M Δ' n) :=
        Nat.mul_le_mul hclog_le (Nat.mul_le_mul_right _ hlin_coef)
    _ = 9 * B * (Nat.log 2 B + 2) := by simp only [B]; ring

/-- **Uniform soft-O asymptotic complexity bound for Algorithm 2 (Theorems 1.1 & 3.4,
`main.tex:246, 646`)**: `representationTotalCost n L₁ L₂ M Δ` lies in
$\tilde{O}((n L_1 + n^4 + L_2) \mathcal{M}(\max(1, \Delta), n))$ uniformly over $n > 0$
(constant `9`, exponent `1`). -/
theorem isSoftONat_representationTotalCost (M : ℕ → ℕ → ℕ)
    (hmono : ∀ (n : ℕ) {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ n ≤ M d₂ n)
    (hlin : ∀ d n : ℕ, 0 < n → d ≤ M d n) :
    IsSoftONat
      (fun p : ℕ+ × ℕ × ℕ × ℕ ↦ representationTotalCost p.1.val p.2.1 p.2.2.1 M p.2.2.2)
      (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
        (p.1.val * p.2.1 + p.1.val ^ 4 + p.2.2.1) * M (max 1 p.2.2.2) p.1.val) := by
  rw [isSoftONat_def]; refine ⟨9, 1, by positivity, ?_⟩; rintro ⟨n, L₁, L₂, Δ⟩
  simpa only [pow_one] using representationTotalCost_le_nine_mul_log n.val L₁ L₂ Δ M n.pos
    (hmono n.val) (fun d ↦ hlin d n.val n.pos)

/-- **Explicit deterministic log-factor bound for concrete circuit Algorithm 2**: for `0 < c`,
`0 < n`, `L_step ≤ c * (n * L₁ + n ^ 4)`, `representationCircuitTotalCost` is at most
`(9 * c) * B * (Nat.log 2 B + 2)` where `B = (n * L₁ + n ^ 4 + L₂) * M (max 1 Δ) n`. -/
theorem representationCircuitTotalCost_le_mul_log {c n L_step L₁ L₂ Δ : ℕ}
    (hc : 0 < c) (hn : 0 < n) (hL : L_step ≤ c * (n * L₁ + n ^ 4))
    (M : ℕ → ℕ → ℕ) (hmono : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ n ≤ M d₂ n) (hlin : ∀ d : ℕ, d ≤ M d n) :
    let B := (n * L₁ + n ^ 4 + L₂) * M (max 1 Δ) n
    representationCircuitTotalCost n L_step L₁ L₂ M Δ ≤ (9 * c) * B * (Nat.log 2 B + 2) := by
  intro B
  calc representationCircuitTotalCost n L_step L₁ L₂ M Δ
    _ ≤ c * representationTotalCost n L₁ L₂ M Δ := representationCircuitTotalCost_le_mul hc hL M Δ
    _ ≤ c * (9 * B * (Nat.log 2 B + 2)) :=
        Nat.mul_le_mul_left c (representationTotalCost_le_nine_mul_log n L₁ L₂ Δ M hn hmono hlin)
    _ = (9 * c) * B * (Nat.log 2 B + 2) := by ring

/-- **Uniform soft-O bound for concrete circuit Algorithm 2** (constant `9 * c`, exponent `1`). -/
theorem isSoftONat_representationCircuitTotalCost (c : ℕ) (hc : 0 < c) (M : ℕ → ℕ → ℕ)
    (hmono : ∀ (n : ℕ) {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ n ≤ M d₂ n)
    (hlin : ∀ d n : ℕ, 0 < n → d ≤ M d n) :
    IsSoftONat
      (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ c * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
        representationCircuitTotalCost p.1.1.val p.1.2.2.2.1 p.1.2.1 p.1.2.2.1 M p.1.2.2.2.2)
      (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ c * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
        (p.1.1.val * p.1.2.1 + p.1.1.val ^ 4 + p.1.2.2.1) * M (max 1 p.1.2.2.2.2) p.1.1.val) := by
  rw [isSoftONat_def]; refine ⟨9 * c, 1, by positivity, ?_⟩
  rintro ⟨⟨n, L₁, L₂, L_step, Δ⟩, hL⟩
  simpa only [pow_one] using representationCircuitTotalCost_le_mul_log hc n.pos hL M
    (hmono n.val) (fun d ↦ hlin d n.val n.pos)

/-- Symbolic operation count of adaptive degree-doubling (`main.tex:720`). -/
def representationDoublingCost (n L₁ L₂ : ℕ) (M : ℕ → ℕ → ℕ) (Δ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (Nat.clog 2 (max 2 Δ)), representationTotalCost n L₁ L₂ M (2 ^ (j + 1))

/-- Definitional expansion of `representationDoublingCost`. -/
theorem representationDoublingCost_def (n L₁ L₂ : ℕ) (M : ℕ → ℕ → ℕ) (Δ : ℕ) :
    representationDoublingCost n L₁ L₂ M Δ =
      ∑ j ∈ Finset.range (Nat.clog 2 (max 2 Δ)),
        representationTotalCost n L₁ L₂ M (2 ^ (j + 1)) := by rfl

/-- Concrete circuit operation count of adaptive degree-doubling (`main.tex:720`). -/
def representationCircuitDoublingCost (n L_step L₁ L₂ : ℕ) (M : ℕ → ℕ → ℕ) (Δ : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (Nat.clog 2 (max 2 Δ)),
    representationCircuitTotalCost n L_step L₁ L₂ M (2 ^ (j + 1))

/-- Definitional expansion of `representationCircuitDoublingCost`. -/
theorem representationCircuitDoublingCost_def (n L_step L₁ L₂ : ℕ) (M : ℕ → ℕ → ℕ) (Δ : ℕ) :
    representationCircuitDoublingCost n L_step L₁ L₂ M Δ =
      ∑ j ∈ Finset.range (Nat.clog 2 (max 2 Δ)),
        representationCircuitTotalCost n L_step L₁ L₂ M (2 ^ (j + 1)) := by rfl

private theorem two_pow_clog_two_max_two_le (Δ : ℕ) :
    2 ^ Nat.clog 2 (max 2 Δ) ≤ 2 * max 1 Δ := by
  have hpos : 0 < Nat.clog 2 (max 2 Δ) :=
    lt_of_lt_of_le (by decide : 0 < Nat.clog 2 2) (Nat.clog_mono_right 2 (le_max_left 2 Δ))
  set k := Nat.clog 2 (max 2 Δ) - 1
  have hk : Nat.clog 2 (max 2 Δ) = k + 1 := (Nat.sub_add_cancel hpos).symm
  have hlt : 2 ^ k < max 2 Δ := by
    by_contra hle; push Not at hle; have := (Nat.clog_le_iff_le_pow one_lt_two).mpr hle; omega
  rw [hk, pow_succ']; omega

private theorem representationTotalCost_mono_deg (n L₁ L₂ : ℕ) (M : ℕ → ℕ → ℕ)
    (hmono : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ n ≤ M d₂ n) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    representationTotalCost n L₁ L₂ M d₁ ≤ representationTotalCost n L₁ L₂ M d₂ := by
  rw [representationTotalCost_def, representationTotalCost_def]
  have hclog := Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.add_le_add_right hd 1)) 1
  have hsum : ∑ k ∈ Finset.range (Nat.clog 2 (d₁ + 1) + 1), M (min (2 ^ (k + 1)) (max 1 d₁)) n ≤
      ∑ k ∈ Finset.range (Nat.clog 2 (d₂ + 1) + 1), M (min (2 ^ (k + 1)) (max 1 d₂)) n :=
    (Finset.sum_le_sum fun k _ ↦ hmono (min_le_min_left (2 ^ (k + 1)) (by omega))).trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono hclog))
  have hlift : liftingTruncatedCost n L₁ n M d₁ ≤ liftingTruncatedCost n L₁ n M d₂ := by
    rw [liftingTruncatedCost_def, liftingTruncatedCost_def]; exact Nat.mul_le_mul_left _ hsum
  have hL2 := Nat.mul_le_mul_left L₂ (hmono (by omega : max 1 d₁ ≤ max 1 d₂))
  omega

/-- Monotonicity bound for adaptive degree-doubling: `representationDoublingCost` is at most
`Nat.clog 2 (max 2 Δ) * representationTotalCost n L₁ L₂ M (2 * max 1 Δ)`. -/
theorem representationDoublingCost_le_of_monotone (n L₁ L₂ : ℕ) (M : ℕ → ℕ → ℕ) (Δ : ℕ)
    (_hn : 0 < n) (hmono : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ n ≤ M d₂ n) :
    representationDoublingCost n L₁ L₂ M Δ ≤
      Nat.clog 2 (max 2 Δ) * representationTotalCost n L₁ L₂ M (2 * max 1 Δ) := by
  rw [representationDoublingCost_def]
  calc ∑ j ∈ Finset.range (Nat.clog 2 (max 2 Δ)), representationTotalCost n L₁ L₂ M (2 ^ (j + 1))
    _ ≤ ∑ _j ∈ Finset.range (Nat.clog 2 (max 2 Δ)),
          representationTotalCost n L₁ L₂ M (2 * max 1 Δ) := by
        refine Finset.sum_le_sum fun j hj ↦ representationTotalCost_mono_deg n L₁ L₂ M hmono ?_
        rw [Finset.mem_range] at hj
        exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj).trans (two_pow_clog_two_max_two_le Δ)
    _ = Nat.clog 2 (max 2 Δ) * representationTotalCost n L₁ L₂ M (2 * max 1 Δ) := by simp

/-- Without any doubling hypothesis on `M`, `representationDoublingCost` lies in
$\tilde{O}((n L_1 + n^4 + L_2) \mathcal{M}(2 \max(1, \Delta), n))$ with exponent `2`. -/
theorem isSoftONat_representationDoublingCost_of_two_mul (M : ℕ → ℕ → ℕ)
    (hmono : ∀ (n : ℕ) {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ n ≤ M d₂ n)
    (hlin : ∀ d n : ℕ, 0 < n → d ≤ M d n) :
    IsSoftONat
      (fun p : ℕ+ × ℕ × ℕ × ℕ ↦ representationDoublingCost p.1.val p.2.1 p.2.2.1 M p.2.2.2)
      (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
        (p.1.val * p.2.1 + p.1.val ^ 4 + p.2.2.1) * M (2 * max 1 p.2.2.2) p.1.val) := by
  rw [isSoftONat_def]; refine ⟨9, 2, by positivity, ?_⟩; rintro ⟨n, L₁, L₂, Δ⟩
  set Δ₂ := 2 * max 1 Δ; set B := (n.val * L₁ + n.val ^ 4 + L₂) * M Δ₂ n.val
  have h1 : 1 ≤ n.val * L₁ + n.val ^ 4 + L₂ :=
    le_trans (Nat.one_le_pow 4 n.val n.pos) (by omega)
  have hΔ_le_B : max 2 Δ ≤ B :=
    (le_trans (by omega) (hlin Δ₂ n.val n.pos)).trans (Nat.le_mul_of_pos_left _ h1)
  have hclog : Nat.clog 2 (max 2 Δ) ≤ Nat.log 2 B + 2 := by
    have hle := Nat.clog_mono_right 2 hΔ_le_B
    have hcl : Nat.clog 2 B ≤ Nat.log 2 B + 1 :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_pow_succ_log_self one_lt_two B).le
    omega
  have hstep := representationTotalCost_le_nine_mul_log n.val L₁ L₂ Δ₂ M n.pos
    (hmono n.val) (fun d ↦ hlin d n.val n.pos)
  dsimp only at hstep; rw [show max 1 Δ₂ = Δ₂ by omega] at hstep
  calc representationDoublingCost n.val L₁ L₂ M Δ
    _ ≤ Nat.clog 2 (max 2 Δ) * representationTotalCost n.val L₁ L₂ M Δ₂ :=
        representationDoublingCost_le_of_monotone n.val L₁ L₂ M Δ n.pos (hmono n.val)
    _ ≤ (Nat.log 2 B + 2) * (9 * B * (Nat.log 2 B + 2)) := Nat.mul_le_mul hclog hstep
    _ = 9 * B * (Nat.log 2 B + 2) ^ 2 := by ring

private theorem representationDoublingCost_le_mul_log (C_M n L₁ L₂ Δ : ℕ) (M : ℕ → ℕ → ℕ)
    (hn : 0 < n) (hmono : ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ n ≤ M d₂ n)
    (hlin : ∀ d : ℕ, d ≤ M d n) (hdoub : ∀ d : ℕ, M (2 * d) n ≤ C_M * M d n) :
    let B := (n * L₁ + n ^ 4 + L₂) * M (max 1 Δ) n
    representationDoublingCost n L₁ L₂ M Δ ≤ (12 * C_M) * B * (Nat.log 2 B + 2) ^ 2 := by
  intro B; set Δ' := max 1 Δ
  have hn1 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
  have hnn : n ≤ n ^ 4 := (pow_one n).symm.trans_le (Nat.pow_le_pow_right hn (by omega))
  have hcoef : n * L₁ + n ^ 4 + L₂ + n + 1 ≤ 3 * (n * L₁ + n ^ 4 + L₂) := by omega
  have hlog_le : Nat.log 2 Δ' ≤ Nat.log 2 B :=
    Nat.log_mono_right ((hlin Δ').trans (Nat.le_mul_of_pos_left _ (by omega : 0 < n * L₁ + n ^ 4 +
      L₂)))
  have hclog1 : Nat.clog 2 (max 2 Δ) ≤ Nat.log 2 B + 2 := by
    have h1 := Nat.clog_mono_right 2 (by omega : max 2 Δ ≤ 2 * Δ')
    have h2 : Nat.clog 2 (2 * Δ') ≤ Nat.log 2 (2 * Δ') + 1 :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_pow_succ_log_self one_lt_two _).le
    have h3 : Nat.log 2 (2 * Δ') = Nat.log 2 Δ' + 1 := by
      rw [mul_comm, Nat.log_mul_base one_lt_two (by omega : Δ' ≠ 0)]
    omega
  have hclog2 : Nat.clog 2 (2 * Δ' + 1) + 4 ≤ 4 * (Nat.log 2 B + 2) := by
    have h1 := Nat.clog_mono_right 2 (by omega : 2 * Δ' + 1 ≤ 2 * (2 * Δ'))
    have h2 : Nat.clog 2 (2 * (2 * Δ')) ≤ Nat.log 2 (2 * (2 * Δ')) + 1 :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_pow_succ_log_self one_lt_two _).le
    have h3 : Nat.log 2 (2 * (2 * Δ')) = Nat.log 2 Δ' + 2 := by
      rw [mul_comm 2 (2 * Δ'), Nat.log_mul_base one_lt_two (by omega : 2 * Δ' ≠ 0),
        mul_comm 2 Δ', Nat.log_mul_base one_lt_two (by omega : Δ' ≠ 0)]
    omega
  have hM_max : max 1 (M (max 1 (2 * Δ')) n) ≤ C_M * M Δ' n := by
    rw [show max 1 (2 * Δ') = 2 * Δ' by omega, max_eq_right (le_trans (by omega) (hlin (2 * Δ')))]
    exact hdoub Δ'
  calc representationDoublingCost n L₁ L₂ M Δ
    _ ≤ Nat.clog 2 (max 2 Δ) * representationTotalCost n L₁ L₂ M (2 * Δ') :=
        representationDoublingCost_le_of_monotone n L₁ L₂ M Δ hn hmono
    _ ≤ (Nat.log 2 B + 2) * ((Nat.clog 2 (2 * Δ' + 1) + 4) *
          ((n * L₁ + n ^ 4 + L₂ + n + 1) * max 1 (M (max 1 (2 * Δ')) n))) :=
        Nat.mul_le_mul hclog1 (representationTotalCost_le_of_monotone n L₁ L₂ M (2 * Δ') hn hmono)
    _ ≤ (Nat.log 2 B + 2) * ((4 * (Nat.log 2 B + 2)) *
          ((3 * (n * L₁ + n ^ 4 + L₂)) * (C_M * M Δ' n))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hclog2 (Nat.mul_le_mul hcoef hM_max))
    _ = (12 * C_M) * B * (Nat.log 2 B + 2) ^ 2 := by simp only [B]; ring

/-- **Uniform soft-O bound for adaptive degree-doubling (`main.tex:720`)**: under
`M (2 * d) n ≤ C_M * M d n` (`1 ≤ C_M`), `representationDoublingCost` lies in
$\tilde{O}((n L_1 + n^4 + L_2) \mathcal{M}(\max(1, \Delta), n))$ with constant `12 * C_M`. -/
theorem isSoftONat_representationDoublingCost (C_M : ℕ) (hC_M : 1 ≤ C_M) (M : ℕ → ℕ → ℕ)
    (hmono : ∀ (n : ℕ) {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ n ≤ M d₂ n)
    (hlin : ∀ d n : ℕ, 0 < n → d ≤ M d n) (hdoub : ∀ d n : ℕ, 0 < n → M (2 * d) n ≤ C_M * M d n) :
    IsSoftONat
      (fun p : ℕ+ × ℕ × ℕ × ℕ ↦ representationDoublingCost p.1.val p.2.1 p.2.2.1 M p.2.2.2)
      (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
        (p.1.val * p.2.1 + p.1.val ^ 4 + p.2.2.1) * M (max 1 p.2.2.2) p.1.val) := by
  rw [isSoftONat_def]; refine ⟨12 * C_M, 2, by omega, ?_⟩; rintro ⟨n, L₁, L₂, Δ⟩
  exact representationDoublingCost_le_mul_log C_M n.val L₁ L₂ Δ M n.pos (hmono n.val)
    (fun d ↦ hlin d n.val n.pos) (fun d ↦ hdoub d n.val n.pos)

/-- **Kronecker adaptive degree-doubling soft-O bound**: for fixed `n : ℕ+`,
`representationDoublingCost` with `kroneckerSeriesMulCostModel` lies in $\tilde{O}$ with constant
`12 * 2 ^ n` and exponent `2`. -/
theorem isSoftONat_representationDoublingCost_kronecker (n : ℕ+) :
    IsSoftONat
      (fun p : ℕ × ℕ × ℕ ↦
        representationDoublingCost n.val p.1 p.2.1 kroneckerSeriesMulCostModel.M p.2.2)
      (fun p : ℕ × ℕ × ℕ ↦ (n.val * p.1 + n.val ^ 4 + p.2.1) *
        kroneckerSeriesMulCostModel.M (max 1 p.2.2) n.val) := by
  rw [isSoftONat_def]; refine ⟨12 * 2 ^ n.val, 2, by positivity, ?_⟩; rintro ⟨L₁, L₂, Δ⟩
  exact representationDoublingCost_le_mul_log (2 ^ n.val) n.val L₁ L₂ Δ
    kroneckerSeriesMulCostModel.M n.pos (fun hd ↦ kroneckerSeriesMulCostModel.mono_deg n.val hd)
    (fun d ↦ kroneckerSeriesMulCostModel_ge_deg d n.val n.pos)
    (fun d ↦ kroneckerSeriesMulCostModel_doubling d n.val)

/-- **Concrete circuit adaptive degree-doubling soft-O bound** (`12 * c * C_M`, exp `2`). -/
theorem isSoftONat_representationCircuitDoublingCost (c C_M : ℕ) (hc : 0 < c) (hC_M : 1 ≤ C_M)
    (M : ℕ → ℕ → ℕ) (hmono : ∀ (n : ℕ) {d₁ d₂ : ℕ}, d₁ ≤ d₂ → M d₁ n ≤ M d₂ n)
    (hlin : ∀ d n : ℕ, 0 < n → d ≤ M d n) (hdoub : ∀ d n : ℕ, 0 < n → M (2 * d) n ≤ C_M * M d n) :
    IsSoftONat
      (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ c * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
        representationCircuitDoublingCost
          p.1.1.val p.1.2.2.2.1 p.1.2.1 p.1.2.2.1 M p.1.2.2.2.2)
      (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ c * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
        (p.1.1.val * p.1.2.1 + p.1.1.val ^ 4 + p.1.2.2.1) * M (max 1 p.1.2.2.2.2) p.1.1.val) := by
  rw [isSoftONat_def]; refine ⟨12 * c * C_M, 2, by positivity, ?_⟩
  rintro ⟨⟨n, L₁, L₂, L_step, Δ⟩, hL⟩
  have hmul : representationCircuitDoublingCost n.val L_step L₁ L₂ M Δ ≤
      c * representationDoublingCost n.val L₁ L₂ M Δ := by
    rw [representationCircuitDoublingCost_def, representationDoublingCost_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ representationCircuitTotalCost_le_mul hc hL M (2 ^ (j + 1))
  have hdoub_log := representationDoublingCost_le_mul_log C_M n.val L₁ L₂ Δ M n.pos (hmono n.val)
    (fun d ↦ hlin d n.val n.pos) (fun d ↦ hdoub d n.val n.pos)
  dsimp only at hdoub_log
  calc representationCircuitDoublingCost n.val L_step L₁ L₂ M Δ
    _ ≤ c * representationDoublingCost n.val L₁ L₂ M Δ := hmul
    _ ≤ c * ((12 * C_M) * ((n.val * L₁ + n.val ^ 4 + L₂) * M (max 1 Δ) n.val) *
          (Nat.log 2 ((n.val * L₁ + n.val ^ 4 + L₂) * M (max 1 Δ) n.val) + 2) ^ 2) :=
        Nat.mul_le_mul_left c hdoub_log
    _ = (12 * c * C_M) * ((n.val * L₁ + n.val ^ 4 + L₂) * M (max 1 Δ) n.val) *
          (Nat.log 2 ((n.val * L₁ + n.val ^ 4 + L₂) * M (max 1 Δ) n.val) + 2) ^ 2 := by ring

/-- **Adaptive degree-doubling termination (`main.tex:720`)**: at step
`j := Nat.clog 2 (max 2 f.totalDegree) - 1`, `f.totalDegree ≤ 2 ^ (j + 1) ≤ 2 * max 1 f.totalDegree`
and `representationAlg` recovers `f`. -/
theorem representationAlg_doubling_termination {K : Type*} [Field K] {n : ℕ}
    {g : Fin n → MvPolynomial (Fin n) K} {α : Fin n → K} (hα : α ∈ fullRankLocus g)
    (f : MvPolynomial (Fin n) K) :
    let j := Nat.clog 2 (max 2 f.totalDegree) - 1
    j < Nat.clog 2 (max 2 f.totalDegree) ∧ f.totalDegree ≤ 2 ^ (j + 1) ∧
      2 ^ (j + 1) ≤ 2 * max 1 f.totalDegree ∧
      representationAlg g (MvPolynomial.aeval g f) α (2 ^ (j + 1)) = f ∧
      MvPolynomial.aeval g (representationAlg g (MvPolynomial.aeval g f) α (2 ^ (j + 1))) =
        MvPolynomial.aeval g f := by
  intro j
  have hpos := lt_of_lt_of_le (by decide : 0 < Nat.clog 2 2)
    (Nat.clog_mono_right 2 (le_max_left 2 f.totalDegree))
  have hj1 : j + 1 = Nat.clog 2 (max 2 f.totalDegree) := Nat.sub_add_cancel hpos
  have hf : f.totalDegree ≤ 2 ^ (j + 1) :=
    hj1 ▸ (le_max_right 2 f.totalDegree).trans (Nat.le_pow_clog one_lt_two _)
  exact ⟨by omega, hf, by rw [hj1]; exact two_pow_clog_two_max_two_le f.totalDegree,
    representationAlg_doubling_eq hα hf⟩

/-- **Theorems 1.1 and 3.4 (`main.tex:242–252,
643–718`)**: given algebraically independent `g` (SLP `γ₁` of length `L₁`) and `h ∈ K[g]` (SLP
`γ₂` of length `L₂`) with `deg(f) ≤ Δ`, `fullRankLocus g` is nonempty with Monte Carlo success
probability `> 1/2`, Algorithm 2 and a concrete Newton-Hensel step SLP (`L_step ≤ 22 * (n * L₁ +
n ^ 4)`) recover `f` on every `α ∈ fullRankLocus g`, and both `representationTotalCost` and
`representationCircuitTotalCost` (`c = 22`) lie in $\tilde{O}$. -/
theorem theorem_1_1_and_3_4 {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {n L₁ L₂ : ℕ} (hn : 0 < n) {g : Fin n → MvPolynomial (Fin n) K}
    (hg : AlgebraicIndependent K g) {h : MvPolynomial (Fin n) K} (hh : h ∈ generatedSubalgebra g)
    {Δ : ℕ} (hΔ : (representationPoly hg ⟨h, hh⟩).totalDegree ≤ Δ)
    {γ₁ : StraightLineProgram K n L₁} (hγ₁ : γ₁.ComputesFamily g)
    {γ₂ : StraightLineProgram K n L₂} (hγ₂ : γ₂.ComputesPoly h)
    (model : SeriesMulCostModel) (hlin : ∀ d n' : ℕ, 0 < n' → d ≤ model.M d n') :
    (fullRankLocus g).Nonempty ∧
      (∀ S : Finset K, 2 * (MvPolynomial.jacobianMatrix g).det.totalDegree < S.card → S.card ^ n <
        2 * (Finset.univ.filter (fun α : Fin n → S ↦
          (fun i ↦ (α i : K)) ∈ fullRankLocus g)).card) ∧
      (∀ (α : Fin n → K) (hα : α ∈ fullRankLocus g),
        (∀ i : Fin n, ∃ idx₁ : Fin (n + L₁), γ₁.evalNodes α idx₁ = MvPolynomial.eval α (g i)) ∧
        (∃ idx₂ : Fin (n + L₂), MvPowerSeries.truncTotal (Δ + 1) (γ₂.evalNodes
          (newtonLiftSeq (shiftedPolySystem g α) α (Nat.clog 2 (Δ + 1))) idx₂) =
            representationShiftedPoly g h α Δ) ∧
        representationAlg g h α Δ = representationPoly hg ⟨h, hh⟩ ∧
        MvPolynomial.aeval g (representationAlg g h α Δ) = h ∧
        (∀ f' : MvPolynomial (Fin n) K, MvPolynomial.aeval g f' = h →
          f' = representationAlg g h α Δ) ∧
        (∃ (L_step : ℕ) (_ : L_step ≤ 22 * (n * L₁ + n ^ 4))
          (γ_step : StraightLineProgram K (n + n) L_step) (detIdx : Fin (n + n + L_step))
          (adjMulIdx : Fin n → Fin (n + n + L_step)),
          (∀ w : Fin n → MvPowerSeries (Fin n) K,
            γ_step.evalNodes (seriesInputVec w) detIdx =
              (jacobianXSeries (shiftedPolySystem g α) w).det ∧
            (∀ i : Fin n, γ_step.evalNodes (seriesInputVec w) (adjMulIdx i) =
              ((jacobianXSeries (shiftedPolySystem g α) w).adjugate *ᵥ
                evalSeriesVec (shiftedPolySystem g α) w) i) ∧
            (∀ (hUnit : IsUnit (jacobianXSeries (shiftedPolySystem g α) w).det) (i : Fin n),
              newtonHenselStep (shiftedPolySystem g α) w i = w i -
                ((hUnit.unit⁻¹ : (MvPowerSeries (Fin n) K)ˣ) : MvPowerSeries (Fin n) K) *
                  γ_step.evalNodes (seriesInputVec w) (adjMulIdx i))) ∧
          (∀ k : ℕ, IsUnit (jacobianXSeries (shiftedPolySystem g α)
            (newtonLiftSeq (shiftedPolySystem g α) α k)).det) ∧
          (∀ (k : ℕ) (i : Fin n),
            let hUnit : IsUnit (jacobianXSeries (shiftedPolySystem g α)
                (newtonLiftSeq (shiftedPolySystem g α) α k)).det :=
              isUnit_det_jacobianXSeries_newtonLiftSeq (evalAtZeroU_shiftedPolySystem_self g α)
                (by rw [jacobianXAtZero_shiftedPolySystem]
                    exact isUnit_det_jacobiMatrixAt_of_mem_fullRankLocus hα) k
            newtonLiftSeq (shiftedPolySystem g α) α (k + 1) i =
              newtonLiftSeq (shiftedPolySystem g α) α k i -
                ((hUnit.unit⁻¹ : (MvPowerSeries (Fin n) K)ˣ) : MvPowerSeries (Fin n) K) *
                  γ_step.evalNodes (seriesInputVec (newtonLiftSeq (shiftedPolySystem g α) α k))
                    (adjMulIdx i)) ∧
          representationCircuitTotalCost n L_step L₁ L₂ model.M Δ ≤
            22 * representationTotalCost n L₁ L₂ model.M Δ)) ∧
      IsSoftONat
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦ representationTotalCost p.1.val p.2.1 p.2.2.1 model.M p.2.2.2)
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
          (p.1.val * p.2.1 + p.1.val ^ 4 + p.2.2.1) * model.M (max 1 p.2.2.2) p.1.val) ∧
      IsSoftONat
        (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ 22 * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
          representationCircuitTotalCost p.1.1.val p.1.2.2.2.1 p.1.2.1 p.1.2.2.1 model.M
            p.1.2.2.2.2)
        (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ 22 * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
          (p.1.1.val * p.1.2.1 + p.1.1.val ^ 4 + p.1.2.2.1) *
            model.M (max 1 p.1.2.2.2.2) p.1.1.val) := by
  refine ⟨nonempty_fullRankLocus_of_algebraicIndependent hg,
    fun S hS ↦ card_grid_lt_two_mul_card_fullRankLocus hg S hn hS, fun α hα ↦ ?_,
    isSoftONat_representationTotalCost model.M (fun n' {_ _} hd ↦ model.mono_deg n' hd) hlin,
    isSoftONat_representationCircuitTotalCost 22 (by positivity) model.M
      (fun n' {_ _} hd ↦ model.mono_deg n' hd) hlin⟩
  have halg := representationAlg_eq_representationPoly hg hα ⟨h, hh⟩ hΔ
  have hdet0 : IsUnit (jacobianXAtZero (shiftedPolySystem g α) α).det := by
    rw [jacobianXAtZero_shiftedPolySystem]; exact isUnit_det_jacobiMatrixAt_of_mem_fullRankLocus hα
  obtain ⟨L_step, hL_step, γ_step, detIdx, adjMulIdx, _, _, heval, hunit, hsucc⟩ :=
    exists_slp_newtonHenselStep_shiftedSystem_eval hn g α γ₁ hγ₁ hdet0 model
  refine ⟨fun i ↦ ?_, ?_, halg, by rw [halg, aeval_representationPoly], fun f' hf' ↦ ?_,
    ⟨L_step, hL_step, γ_step, detIdx, adjMulIdx, heval, hunit, hsucc,
      representationCircuitTotalCost_le_mul (by omega) hL_step model.M Δ⟩⟩
  · obtain ⟨idx₁, hidx₁⟩ := (γ₁.computesPoly_iff (g i)).mp ((γ₁.computesFamily_iff g).mp hγ₁ i)
    exact ⟨idx₁, by rw [γ₁.evalNodes_eq_eval_polyNodes, hidx₁]⟩
  · obtain ⟨idx₂, hidx₂⟩ := (γ₂.computesPoly_iff h).mp hγ₂
    exact ⟨idx₂, by rw [γ₂.evalNodes_eq_aeval_polyNodes, hidx₂, representationShiftedPoly_def]⟩
  · rw [halg]; exact (eq_representationPoly_iff hg ⟨h, hh⟩ f').mpr hf'

/-- Multi-polynomial extension of Algorithm 2 (`main.tex:112`): apply `representationAlg` to each
component of a family `H : Fin m → MvPolynomial (Fin n) K`. -/
noncomputable def representationFamilyAlg {K : Type*} [CommRing K] {n m : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K) (H : Fin m → MvPolynomial (Fin n) K)
    (α : Fin n → K) (Δ : ℕ) : Fin m → MvPolynomial (Fin n) K :=
  fun j ↦ representationAlg g (H j) α Δ

/-- Definitional expansion of `representationFamilyAlg`. -/
theorem representationFamilyAlg_def {K : Type*} [CommRing K] {n m : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K) (H : Fin m → MvPolynomial (Fin n) K)
    (α : Fin n → K) (Δ : ℕ) :
    representationFamilyAlg g H α Δ = fun j ↦ representationAlg g (H j) α Δ := by rfl

/-- Componentwise evaluation of `representationFamilyAlg`. -/
@[simp, grind =] theorem representationFamilyAlg_apply {K : Type*} [CommRing K] {n m : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K) (H : Fin m → MvPolynomial (Fin n) K)
    (α : Fin n → K) (Δ : ℕ) (j : Fin m) :
    representationFamilyAlg g H α Δ j = representationAlg g (H j) α Δ := by rfl

private theorem isSoftONat_mul_left_comp {α β : Type*} {a b : β → ℕ} (m : α → ℕ) (f : α → β)
    (h : IsSoftONat a b) : IsSoftONat (fun x ↦ m x * a (f x)) (fun x ↦ m x * b (f x)) := by
  rw [isSoftONat_def] at h ⊢; rcases h with ⟨C, k, hC, h⟩; refine ⟨C, k, hC, fun x ↦ ?_⟩
  rcases Nat.eq_zero_or_pos (m x) with hm0 | hmpos
  · simp [hm0]
  · have hlog : Nat.log 2 (b (f x)) + 2 ≤ Nat.log 2 (m x * b (f x)) + 2 :=
      Nat.add_le_add_right (Nat.log_mono_right (Nat.le_mul_of_pos_left (b (f x)) hmpos)) 2
    calc m x * a (f x)
      _ ≤ m x * (C * b (f x) * (Nat.log 2 (b (f x)) + 2) ^ k) := Nat.mul_le_mul_left _ (h (f x))
      _ = C * (m x * b (f x)) * (Nat.log 2 (b (f x)) + 2) ^ k := by ring
      _ ≤ C * (m x * b (f x)) * (Nat.log 2 (m x * b (f x)) + 2) ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog k)

/-- **Multi-polynomial extension of Theorems 1.1 and 3.4 (`main.tex:112`)**: extends
`theorem_1_1_and_3_4` to a family `H : Fin m → MvPolynomial (Fin n) K` computed by `γ₂`, sharing
one Newton-Hensel step SLP across all `m` components with uniform `IsSoftONat` bounds. -/
theorem theorem_1_1_and_3_4_family {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {n m L₁ L₂ : ℕ} (hn : 0 < n) {g : Fin n → MvPolynomial (Fin n) K}
    (hg : AlgebraicIndependent K g) {H : Fin m → MvPolynomial (Fin n) K}
    (hH : ∀ j : Fin m, H j ∈ generatedSubalgebra g)
    {Δ : ℕ} (hΔ : ∀ j : Fin m, (representationPoly hg ⟨H j, hH j⟩).totalDegree ≤ Δ)
    {γ₁ : StraightLineProgram K n L₁} (hγ₁ : γ₁.ComputesFamily g)
    {γ₂ : StraightLineProgram K n L₂} (hγ₂ : γ₂.ComputesFamily H)
    (model : SeriesMulCostModel) (hlin : ∀ d n' : ℕ, 0 < n' → d ≤ model.M d n') :
    (fullRankLocus g).Nonempty ∧
      (∀ S : Finset K, 2 * (MvPolynomial.jacobianMatrix g).det.totalDegree < S.card → S.card ^ n <
        2 * (Finset.univ.filter (fun α : Fin n → S ↦
          (fun i ↦ (α i : K)) ∈ fullRankLocus g)).card) ∧
      (∀ (α : Fin n → K) (hα : α ∈ fullRankLocus g),
        (∀ i : Fin n, ∃ idx₁ : Fin (n + L₁), γ₁.evalNodes α idx₁ = MvPolynomial.eval α (g i)) ∧
        (∀ j : Fin m, ∃ idx₂ : Fin (n + L₂), MvPowerSeries.truncTotal (Δ + 1) (γ₂.evalNodes
          (newtonLiftSeq (shiftedPolySystem g α) α (Nat.clog 2 (Δ + 1))) idx₂) =
            representationShiftedPoly g (H j) α Δ) ∧
        (∀ j : Fin m, representationFamilyAlg g H α Δ j = representationPoly hg ⟨H j, hH j⟩) ∧
        (∀ j : Fin m, MvPolynomial.aeval g (representationFamilyAlg g H α Δ j) = H j) ∧
        (∀ (j : Fin m) (f' : MvPolynomial (Fin n) K),
          MvPolynomial.aeval g f' = H j → f' = representationFamilyAlg g H α Δ j) ∧
        (∃ (L_step : ℕ) (_ : L_step ≤ 22 * (n * L₁ + n ^ 4))
          (γ_step : StraightLineProgram K (n + n) L_step) (detIdx : Fin (n + n + L_step))
          (adjMulIdx : Fin n → Fin (n + n + L_step)),
          (∀ w : Fin n → MvPowerSeries (Fin n) K,
            γ_step.evalNodes (seriesInputVec w) detIdx =
              (jacobianXSeries (shiftedPolySystem g α) w).det ∧
            (∀ i : Fin n, γ_step.evalNodes (seriesInputVec w) (adjMulIdx i) =
              ((jacobianXSeries (shiftedPolySystem g α) w).adjugate *ᵥ
                evalSeriesVec (shiftedPolySystem g α) w) i) ∧
            (∀ (hUnit : IsUnit (jacobianXSeries (shiftedPolySystem g α) w).det) (i : Fin n),
              newtonHenselStep (shiftedPolySystem g α) w i = w i -
                ((hUnit.unit⁻¹ : (MvPowerSeries (Fin n) K)ˣ) : MvPowerSeries (Fin n) K) *
                  γ_step.evalNodes (seriesInputVec w) (adjMulIdx i))) ∧
          (∀ k : ℕ, IsUnit (jacobianXSeries (shiftedPolySystem g α)
            (newtonLiftSeq (shiftedPolySystem g α) α k)).det) ∧
          (∀ (k : ℕ) (i : Fin n),
            let hUnit : IsUnit (jacobianXSeries (shiftedPolySystem g α)
                (newtonLiftSeq (shiftedPolySystem g α) α k)).det :=
              isUnit_det_jacobianXSeries_newtonLiftSeq (evalAtZeroU_shiftedPolySystem_self g α)
                (by rw [jacobianXAtZero_shiftedPolySystem]
                    exact isUnit_det_jacobiMatrixAt_of_mem_fullRankLocus hα) k
            newtonLiftSeq (shiftedPolySystem g α) α (k + 1) i =
              newtonLiftSeq (shiftedPolySystem g α) α k i -
                ((hUnit.unit⁻¹ : (MvPowerSeries (Fin n) K)ˣ) : MvPowerSeries (Fin n) K) *
                  γ_step.evalNodes (seriesInputVec (newtonLiftSeq (shiftedPolySystem g α) α k))
                    (adjMulIdx i)) ∧
          m * representationCircuitTotalCost n L_step L₁ L₂ model.M Δ ≤
            22 * (m * representationTotalCost n L₁ L₂ model.M Δ))) ∧
      IsSoftONat (fun p : ℕ × ℕ+ × ℕ × ℕ × ℕ ↦
          p.1 * representationTotalCost p.2.1.val p.2.2.1 p.2.2.2.1 model.M p.2.2.2.2)
        (fun p : ℕ × ℕ+ × ℕ × ℕ × ℕ ↦
          p.1 * (p.2.1.val * p.2.2.1 + p.2.1.val ^ 4 + p.2.2.2.1) *
            model.M (max 1 p.2.2.2.2) p.2.1.val) ∧
      IsSoftONat (fun p : { q : ℕ × ℕ+ × ℕ × ℕ × ℕ × ℕ //
            q.2.2.2.2.1 ≤ 22 * (q.2.1.val * q.2.2.1 + q.2.1.val ^ 4) } ↦
          p.1.1 * representationCircuitTotalCost
            p.1.2.1.val p.1.2.2.2.2.1 p.1.2.2.1 p.1.2.2.2.1 model.M p.1.2.2.2.2.2)
        (fun p : { q : ℕ × ℕ+ × ℕ × ℕ × ℕ × ℕ //
            q.2.2.2.2.1 ≤ 22 * (q.2.1.val * q.2.2.1 + q.2.1.val ^ 4) } ↦
          p.1.1 * (p.1.2.1.val * p.1.2.2.1 + p.1.2.1.val ^ 4 + p.1.2.2.2.1) *
            model.M (max 1 p.1.2.2.2.2.2) p.1.2.1.val) := by
  have hsoft_base := isSoftONat_mul_left_comp (fun p : ℕ × ℕ+ × ℕ × ℕ × ℕ ↦ p.1) (fun p ↦ p.2)
    (isSoftONat_representationTotalCost model.M (fun n' {_ _} hd ↦ model.mono_deg n' hd) hlin)
  have hsoft_circ := isSoftONat_mul_left_comp
    (fun p : { q : ℕ × ℕ+ × ℕ × ℕ × ℕ × ℕ //
      q.2.2.2.2.1 ≤ 22 * (q.2.1.val * q.2.2.1 + q.2.1.val ^ 4) } ↦ p.1.1)
    (fun p ↦ ⟨p.1.2, p.2⟩)
    (isSoftONat_representationCircuitTotalCost 22 (by positivity) model.M
      (fun n' {_ _} hd ↦ model.mono_deg n' hd) hlin)
  refine ⟨nonempty_fullRankLocus_of_algebraicIndependent hg,
    fun S hS ↦ card_grid_lt_two_mul_card_fullRankLocus hg S hn hS, fun α hα ↦ ?_,
    by simpa only [mul_assoc] using hsoft_base, by simpa only [mul_assoc] using hsoft_circ⟩
  have hdet0 : IsUnit (jacobianXAtZero (shiftedPolySystem g α) α).det := by
    rw [jacobianXAtZero_shiftedPolySystem]; exact isUnit_det_jacobiMatrixAt_of_mem_fullRankLocus hα
  obtain ⟨L_step, hL_step, γ_step, detIdx, adjMulIdx, _, _, heval, hunit, hsucc⟩ :=
    exists_slp_newtonHenselStep_shiftedSystem_eval hn g α γ₁ hγ₁ hdet0 model
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j f' hf' ↦ ?_,
    ⟨L_step, hL_step, γ_step, detIdx, adjMulIdx, heval, hunit, hsucc, ?_⟩⟩
  · obtain ⟨idx₁, hidx₁⟩ := (γ₁.computesPoly_iff (g i)).mp ((γ₁.computesFamily_iff g).mp hγ₁ i)
    exact ⟨idx₁, by rw [γ₁.evalNodes_eq_eval_polyNodes, hidx₁]⟩
  · obtain ⟨idx₂, hidx₂⟩ := (γ₂.computesPoly_iff (H j)).mp ((γ₂.computesFamily_iff H).mp hγ₂ j)
    exact ⟨idx₂, by rw [γ₂.evalNodes_eq_aeval_polyNodes, hidx₂, representationShiftedPoly_def]⟩
  · exact representationAlg_eq_representationPoly hg hα ⟨H j, hH j⟩ (hΔ j)
  · rw [representationFamilyAlg_apply,
      representationAlg_eq_representationPoly hg hα ⟨H j, hH j⟩ (hΔ j), aeval_representationPoly]
  · rw [representationFamilyAlg_apply,
      representationAlg_eq_representationPoly hg hα ⟨H j, hH j⟩ (hΔ j)]
    exact (eq_representationPoly_iff hg ⟨H j, hH j⟩ f').mpr hf'
  · calc m * representationCircuitTotalCost n L_step L₁ L₂ model.M Δ
      _ ≤ m * (22 * representationTotalCost n L₁ L₂ model.M Δ) :=
          Nat.mul_le_mul_left m (representationCircuitTotalCost_le_mul (by omega) hL_step model.M Δ)
      _ = 22 * (m * representationTotalCost n L₁ L₂ model.M Δ) := by ring

end SchwartzZippelAndComplexity

end Papers.arxiv_2504_21708
