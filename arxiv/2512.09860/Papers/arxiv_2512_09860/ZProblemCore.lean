module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Welters, "Effective Operators in the
   Theory of Composites: Hilbert Space Framework", arXiv:2512.09860 (v1),
   https://arxiv.org/abs/2512.09860. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.OrthogonalSum

import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Abstract Theory of Composites: Z-Problems, Effective Operators, and Duality

Formalizes Sections 1–2 (`DefZProbMain` through `cor:AbstractKellerDykhneMendelsonDuality`) of
Aaron Welters, *Effective Operators in the Theory of Composites: Hilbert Space Framework*
(`arXiv:2512.09860v1`).

## Main declarations

* `OrthogonalTriple`: orthogonal triple decomposition `H = U ⊕⊥ E ⊕⊥ J` into closed subspaces,
  its dual decomposition `OrthogonalTriple.dual` (`H = U ⊕⊥ J ⊕⊥ E`), block operators `blockIJ`,
  and unitary equivalence `OrthogonalTriple.equiv`.
* `IsZSolution`, `IsEffectiveOperator`, `effectiveOp`: abstract $Z$-problem `(H, U, E, J, L)` and
  its Schur-complement effective operator `L_* = L₀₀ - L₀₁ L₁₁⁻¹ L₁₀`.
* `HypH0`, `HypH1`, `HypH2`, `HypLM`: invertibility, self-adjoint positivity, strict positivity,
  and Lax–Milgram coercivity hypotheses, together with `(H2) ⇒ (H1) ⇒ (H0)` and `(LM) ⇒ (H0)`.
* `thm_mainClassicalZProbEffOp`: unique solvability and effective operator formula under `(H0)`.
* `cor_fundThmOnDualityZProbs`: fundamental duality `(L⁻¹)_{*'} = (L_*)⁻¹` under `(LM)`.
* `cor_abstractKellerDykhneMendelsonDuality`: abstract Keller–Dykhne–Mendelson duality under a
  skew-adjoint orthogonal involution `R`.

## Source correspondence

Cites `AWeltersEffectiveOperatorsTheoryCompositesHilbertSpaceFramework.tex` (`arXiv:2512.09860v1`):
* `DefZProbMain` (`L131–153`), `3b3BlockOpReprOfSigma` (`L157–176`):
  `OrthogonalTriple`, `IsZSolution`, `IsEffectiveOperator`, `effectiveOp`,
  `isZSolution_iff_blocks`.
* `(H0)`–`(H2)`, `(LM)` (`L180–202`): `HypH0`, `HypH1`, `HypH2`, `HypLM`, `hypH1_of_hypH2`,
  `hypH0_of_hypH1`, `hypH0_of_hypLM`.
* `ThmMainClassicalZProbEffOp` (`L224–226`): `thm_mainClassicalZProbEffOp`.
* `DefDualZProb` (`L229–232`), `cor:FundThmOnDualityZProbs` (`L236–243`):
  `OrthogonalTriple.dual`, `cor_fundThmOnDualityZProbs`.
* `cor:AbstractKellerDykhneMendelsonDuality` (`L257–274`):
  `cor_abstractKellerDykhneMendelsonDuality`.

## Formalization notes

None in this module (the dual-minimizer correction in `ThmClassicalThomMinPrin` is formalized in
`Papers/arxiv-2512.09860/VariationalPrinciples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2512_09860

open ContinuousLinearMap Submodule
open scoped InnerProductSpace

/-! ### 1. Orthogonal Triple Decompositions and 3 × 3 Block Operators -/

section TripleDecomposition

/-- An orthogonal triple decomposition `H = U ⊕⊥ E ⊕⊥ J` of a complete Hilbert space `H` over
`𝕜` (`[RCLike 𝕜]`) into closed pairwise orthogonal subspaces `U`, `E`, `J`. -/
@[ext]
structure OrthogonalTriple (𝕜 H : Type*) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] where
  /-- Uniform / average subspace `U`. -/
  U : Submodule 𝕜 H
  /-- Mean-zero curl-free / potential gradient subspace `E`. -/
  E : Submodule 𝕜 H
  /-- Mean-zero divergence-free / solenoidal subspace `J`. -/
  J : Submodule 𝕜 H
  /-- Closedness of `U`. -/
  isClosedU : IsClosed (U : Set H)
  /-- Closedness of `E`. -/
  isClosedE : IsClosed (E : Set H)
  /-- Closedness of `J`. -/
  isClosedJ : IsClosed (J : Set H)
  /-- Orthogonality `U ⊥ E`. -/
  orthoUE : U.IsOrtho E
  /-- Orthogonality `U ⊥ J`. -/
  orthoUJ : U.IsOrtho J
  /-- Orthogonality `E ⊥ J`. -/
  orthoEJ : E.IsOrtho J
  /-- Completeness `U ⊔ E ⊔ J = ⊤`. -/
  sup_eq_top : U ⊔ E ⊔ J = ⊤

namespace OrthogonalTriple

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Complete space instance on `↥T.U` inherited from closedness. -/
instance instCompleteSpaceU (T : OrthogonalTriple 𝕜 H) : CompleteSpace T.U :=
  T.isClosedU.completeSpace_coe

/-- Complete space instance on `↥T.E` inherited from closedness. -/
instance instCompleteSpaceE (T : OrthogonalTriple 𝕜 H) : CompleteSpace T.E :=
  T.isClosedE.completeSpace_coe

/-- Complete space instance on `↥T.J` inherited from closedness. -/
instance instCompleteSpaceJ (T : OrthogonalTriple 𝕜 H) : CompleteSpace T.J :=
  T.isClosedJ.completeSpace_coe

/-- Dual orthogonal triple decomposition `(H, U, J, E)` swapping `E` and `J` (`DefDualZProb`). -/
@[expose] def dual (T : OrthogonalTriple 𝕜 H) : OrthogonalTriple 𝕜 H where
  U := T.U
  E := T.J
  J := T.E
  isClosedU := T.isClosedU
  isClosedE := T.isClosedJ
  isClosedJ := T.isClosedE
  orthoUE := T.orthoUJ
  orthoUJ := T.orthoUE
  orthoEJ := T.orthoEJ.symm
  sup_eq_top := by
    rw [sup_assoc, sup_comm T.J T.E, ← sup_assoc, T.sup_eq_top]

@[simp, grind =]
theorem dual_U (T : OrthogonalTriple 𝕜 H) : T.dual.U = T.U := rfl

@[simp, grind =]
theorem dual_E (T : OrthogonalTriple 𝕜 H) : T.dual.E = T.J := rfl

@[simp, grind =]
theorem dual_J (T : OrthogonalTriple 𝕜 H) : T.dual.J = T.E := rfl

@[simp, grind =]
theorem dual_dual (T : OrthogonalTriple 𝕜 H) : T.dual.dual = T := by
  cases T; rfl

/-- Orthogonal projection `Γ₀ : H →L[𝕜] H` onto `T.U`. -/
def projU (T : OrthogonalTriple 𝕜 H) : H →L[𝕜] H := T.U.starProjection

/-- Orthogonal projection `Γ₁ : H →L[𝕜] H` onto `T.E`. -/
def projE (T : OrthogonalTriple 𝕜 H) : H →L[𝕜] H := T.E.starProjection

/-- Orthogonal projection `Γ₂ : H →L[𝕜] H` onto `T.J`. -/
def projJ (T : OrthogonalTriple 𝕜 H) : H →L[𝕜] H := T.J.starProjection

theorem projU_def (T : OrthogonalTriple 𝕜 H) : T.projU = T.U.starProjection := by rfl
theorem projE_def (T : OrthogonalTriple 𝕜 H) : T.projE = T.E.starProjection := by rfl
theorem projJ_def (T : OrthogonalTriple 𝕜 H) : T.projJ = T.J.starProjection := by rfl

/-- The three orthogonal projections `Γ₀ + Γ₁ + Γ₂` sum to `1` on `H`. -/
theorem projU_add_projE_add_projJ (T : OrthogonalTriple 𝕜 H) :
    T.projU + T.projE + T.projJ = 1 := by
  have hUEJ : (T.U ⊔ T.E).IsOrtho T.J :=
    Submodule.isOrtho_iff_le.mpr
      (sup_le (Submodule.isOrtho_iff_le.mp T.orthoUJ) (Submodule.isOrtho_iff_le.mp T.orthoEJ))
  have _ : (T.U ⊔ T.E).HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_sup_of_isOrtho T.orthoUE
  have _ : (T.U ⊔ T.E ⊔ T.J).HasOrthogonalProjection :=
    Submodule.hasOrthogonalProjection_sup_of_isOrtho hUEJ
  have h1 := Submodule.starProjection_sup_of_isOrtho T.orthoUE
  have h2 := Submodule.starProjection_sup_of_isOrtho hUEJ
  ext x
  rw [add_apply, add_apply, projU_def, projE_def, projJ_def,
    ← add_apply T.U.starProjection T.E.starProjection x, ← h1,
    ← add_apply (T.U ⊔ T.E).starProjection T.J.starProjection x, ← h2]
  exact Submodule.starProjection_eq_self_iff.mpr (by rw [T.sup_eq_top]; trivial)

/-- Canonical unitary equivalence `H ≃ₗᵢ[𝕜] WithLp 2 (↥T.U × WithLp 2 (↥T.E × ↥T.J))`. -/
def equiv (T : OrthogonalTriple 𝕜 H) :
    H ≃ₗᵢ[𝕜] WithLp 2 (↥T.U × WithLp 2 (↥T.E × ↥T.J)) :=
  Submodule.orthogonalSumThreeEquiv T.U T.E T.J T.orthoUE T.orthoUJ T.orthoEJ T.sup_eq_top

theorem equiv_def (T : OrthogonalTriple 𝕜 H) :
    T.equiv =
      Submodule.orthogonalSumThreeEquiv T.U T.E T.J T.orthoUE T.orthoUJ T.orthoEJ T.sup_eq_top :=
  by rfl

/-- `(0, 0)` block `L₀₀ = Γ₀ L Γ₀|_U : U →L[𝕜] U`. -/
def block00 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) : ↥T.U →L[𝕜] ↥T.U :=
  T.U.subtypeL.adjoint ∘L L ∘L T.U.subtypeL

/-- `(0, 1)` block `L₀₁ = Γ₀ L Γ₁|_E : E →L[𝕜] U`. -/
def block01 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) : ↥T.E →L[𝕜] ↥T.U :=
  T.U.subtypeL.adjoint ∘L L ∘L T.E.subtypeL

/-- `(0, 2)` block `L₀₂ = Γ₀ L Γ₂|_J : J →L[𝕜] U`. -/
def block02 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) : ↥T.J →L[𝕜] ↥T.U :=
  T.U.subtypeL.adjoint ∘L L ∘L T.J.subtypeL

/-- `(1, 0)` block `L₁₀ = Γ₁ L Γ₀|_U : U →L[𝕜] E`. -/
def block10 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) : ↥T.U →L[𝕜] ↥T.E :=
  T.E.subtypeL.adjoint ∘L L ∘L T.U.subtypeL

/-- `(1, 1)` block `L₁₁ = Γ₁ L Γ₁|_E : E →L[𝕜] E`. -/
def block11 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) : ↥T.E →L[𝕜] ↥T.E :=
  T.E.subtypeL.adjoint ∘L L ∘L T.E.subtypeL

/-- `(1, 2)` block `L₁₂ = Γ₁ L Γ₂|_J : J →L[𝕜] E`. -/
def block12 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) : ↥T.J →L[𝕜] ↥T.E :=
  T.E.subtypeL.adjoint ∘L L ∘L T.J.subtypeL

/-- `(2, 0)` block `L₂₀ = Γ₂ L Γ₀|_U : U →L[𝕜] J`. -/
def block20 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) : ↥T.U →L[𝕜] ↥T.J :=
  T.J.subtypeL.adjoint ∘L L ∘L T.U.subtypeL

/-- `(2, 1)` block `L₂₁ = Γ₂ L Γ₁|_E : E →L[𝕜] J`. -/
def block21 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) : ↥T.E →L[𝕜] ↥T.J :=
  T.J.subtypeL.adjoint ∘L L ∘L T.E.subtypeL

/-- `(2, 2)` block `L₂₂ = Γ₂ L Γ₂|_J : J →L[𝕜] J`. -/
def block22 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) : ↥T.J →L[𝕜] ↥T.J :=
  T.J.subtypeL.adjoint ∘L L ∘L T.J.subtypeL

theorem block00_def (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.block00 L = T.U.subtypeL.adjoint ∘L L ∘L T.U.subtypeL := by rfl
theorem block01_def (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.block01 L = T.U.subtypeL.adjoint ∘L L ∘L T.E.subtypeL := by rfl
theorem block02_def (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.block02 L = T.U.subtypeL.adjoint ∘L L ∘L T.J.subtypeL := by rfl
theorem block10_def (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.block10 L = T.E.subtypeL.adjoint ∘L L ∘L T.U.subtypeL := by rfl
theorem block11_def (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.block11 L = T.E.subtypeL.adjoint ∘L L ∘L T.E.subtypeL := by rfl
theorem block12_def (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.block12 L = T.E.subtypeL.adjoint ∘L L ∘L T.J.subtypeL := by rfl
theorem block20_def (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.block20 L = T.J.subtypeL.adjoint ∘L L ∘L T.U.subtypeL := by rfl
theorem block21_def (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.block21 L = T.J.subtypeL.adjoint ∘L L ∘L T.E.subtypeL := by rfl
theorem block22_def (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.block22 L = T.J.subtypeL.adjoint ∘L L ∘L T.J.subtypeL := by rfl

@[simp, grind =] theorem block00_apply (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) (u : T.U) :
    T.block00 L u = T.U.orthogonalProjectionOnto (L u) := by
  simp [block00_def, Submodule.adjoint_subtypeL]
@[simp, grind =] theorem block01_apply (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) (e : T.E) :
    T.block01 L e = T.U.orthogonalProjectionOnto (L e) := by
  simp [block01_def, Submodule.adjoint_subtypeL]
@[simp, grind =] theorem block02_apply (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) (j : T.J) :
    T.block02 L j = T.U.orthogonalProjectionOnto (L j) := by
  simp [block02_def, Submodule.adjoint_subtypeL]
@[simp, grind =] theorem block10_apply (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) (u : T.U) :
    T.block10 L u = T.E.orthogonalProjectionOnto (L u) := by
  simp [block10_def, Submodule.adjoint_subtypeL]
@[simp, grind =] theorem block11_apply (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) (e : T.E) :
    T.block11 L e = T.E.orthogonalProjectionOnto (L e) := by
  simp [block11_def, Submodule.adjoint_subtypeL]
@[simp, grind =] theorem block12_apply (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) (j : T.J) :
    T.block12 L j = T.E.orthogonalProjectionOnto (L j) := by
  simp [block12_def, Submodule.adjoint_subtypeL]
@[simp, grind =] theorem block20_apply (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) (u : T.U) :
    T.block20 L u = T.J.orthogonalProjectionOnto (L u) := by
  simp [block20_def, Submodule.adjoint_subtypeL]
@[simp, grind =] theorem block21_apply (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) (e : T.E) :
    T.block21 L e = T.J.orthogonalProjectionOnto (L e) := by
  simp [block21_def, Submodule.adjoint_subtypeL]
@[simp, grind =] theorem block22_apply (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) (j : T.J) :
    T.block22 L j = T.J.orthogonalProjectionOnto (L j) := by
  simp [block22_def, Submodule.adjoint_subtypeL]

@[simp, grind =] theorem dual_block00 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.dual.block00 L = T.block00 L := by rfl
@[simp, grind =] theorem dual_block01 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.dual.block01 L = T.block02 L := by rfl
@[simp, grind =] theorem dual_block02 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.dual.block02 L = T.block01 L := by rfl
@[simp, grind =] theorem dual_block10 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.dual.block10 L = T.block20 L := by rfl
@[simp, grind =] theorem dual_block11 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.dual.block11 L = T.block22 L := by rfl
@[simp, grind =] theorem dual_block12 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.dual.block12 L = T.block21 L := by rfl
@[simp, grind =] theorem dual_block20 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.dual.block20 L = T.block10 L := by rfl
@[simp, grind =] theorem dual_block21 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.dual.block21 L = T.block12 L := by rfl
@[simp, grind =] theorem dual_block22 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    T.dual.block22 L = T.block11 L := by rfl

@[simp, grind =] theorem adjoint_block00 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    (T.block00 L).adjoint = T.block00 L.adjoint := by
  rw [block00_def, block00_def, adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc]

@[simp, grind =] theorem adjoint_block01 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    (T.block01 L).adjoint = T.block10 L.adjoint := by
  rw [block01_def, block10_def, adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc]

@[simp, grind =] theorem adjoint_block10 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    (T.block10 L).adjoint = T.block01 L.adjoint := by
  rw [block10_def, block01_def, adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc]

@[simp, grind =] theorem adjoint_block11 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    (T.block11 L).adjoint = T.block11 L.adjoint := by
  rw [block11_def, block11_def, adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc]

@[simp, grind =] theorem adjoint_block22 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    (T.block22 L).adjoint = T.block22 L.adjoint := by
  rw [block22_def, block22_def, adjoint_comp, adjoint_comp, adjoint_adjoint, comp_assoc]

/-- Conjugating `L` by `T.equiv` recovers the `3 × 3` block operator matrix `(Lᵢⱼ)`. -/
theorem conj_equiv_eq_blockOp3 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    (T.equiv : H →L[𝕜] WithLp 2 (↥T.U × WithLp 2 (↥T.E × ↥T.J))) ∘L L ∘L
        ((T.equiv.symm : WithLp 2 (↥T.U × WithLp 2 (↥T.E × ↥T.J)) →L[𝕜] H)) =
      blockOp3 (T.block00 L) (T.block01 L) (T.block02 L)
        (T.block10 L) (T.block11 L) (T.block12 L)
        (T.block20 L) (T.block21 L) (T.block22 L) := by
  rw [equiv_def, block00_def, block01_def, block02_def, block10_def, block11_def, block12_def,
    block20_def, block21_def, block22_def]
  exact conj_orthogonalSumThreeEquiv_eq_blockOp3 L T.U T.E T.J T.orthoUE T.orthoUJ T.orthoEJ
    T.sup_eq_top

end OrthogonalTriple

end TripleDecomposition

/-! ### 2. Abstract Z-Problem, Effective Operators, and Hypotheses (H0)–(H2), (LM) -/

section ZProblemDefs

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Solution predicate for the abstract $Z$-problem `(H, U, E, J, L)` at `E₀ ∈ U`
(`DefZProbMain`): `(J₀, E, J) ∈ U × E × J` satisfies `J₀ + J = L (E₀ + E)`. -/
def IsZSolution (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H)
    (E₀ J₀ : T.U) (E : T.E) (J : T.J) : Prop :=
  (J₀ : H) + (J : H) = L ((E₀ : H) + (E : H))

theorem isZSolution_def (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H)
    (E₀ J₀ : T.U) (E : T.E) (J : T.J) :
    IsZSolution T L E₀ J₀ E J ↔ (J₀ : H) + (J : H) = L ((E₀ : H) + (E : H)) :=
  by rfl

/-- Effective operator predicate (`DefZProbMain`): `Lstar ∈ L(U)` satisfies `J₀ = Lstar E₀`
whenever `(J₀, E, J)` solves the $Z$-problem at `E₀ ∈ U`. -/
def IsEffectiveOperator (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H)
    (Lstar : ↥T.U →L[𝕜] ↥T.U) : Prop :=
  ∀ (E₀ J₀ : T.U) (E : T.E) (J : T.J), IsZSolution T L E₀ J₀ E J → J₀ = Lstar E₀

theorem isEffectiveOperator_def (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H)
    (Lstar : ↥T.U →L[𝕜] ↥T.U) :
    IsEffectiveOperator T L Lstar ↔
      ∀ (E₀ J₀ : T.U) (E : T.E) (J : T.J), IsZSolution T L E₀ J₀ E J → J₀ = Lstar E₀ :=
  by rfl

/-- Explicit Schur-complement candidate `L_* = L₀₀ - L₀₁ L₁₁⁻¹ L₁₀` for the effective operator of
the $Z$-problem `(T, L)`. -/
def effectiveOp (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) : ↥T.U →L[𝕜] ↥T.U :=
  opSchurComplement22 (T.block00 L) (T.block01 L) (T.block10 L) (Ring.inverse (T.block11 L))

theorem effectiveOp_def (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    effectiveOp T L =
      opSchurComplement22 (T.block00 L) (T.block01 L) (T.block10 L) (Ring.inverse (T.block11 L)) :=
  by rfl

@[simp, grind =]
theorem effectiveOp_apply (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) (E₀ : T.U) :
    effectiveOp T L E₀ =
      T.block00 L E₀ - T.block01 L (Ring.inverse (T.block11 L) (T.block10 L E₀)) := by
  rw [effectiveOp_def, opSchurComplement22_apply]

private theorem equiv_sum_triple (T : OrthogonalTriple 𝕜 H) (u : T.U) (e : T.E) (j : T.J) :
    T.equiv ((u : H) + (e : H) + (j : H)) = WithLp.toLp 2 (u, WithLp.toLp 2 (e, j)) := by
  have h1 : ((u : H) + (e : H) + (j : H)) =
      T.equiv.symm (WithLp.toLp 2 (u, WithLp.toLp 2 (e, j))) := by
    rw [T.equiv_def, Submodule.orthogonalSumThreeEquiv_symm_apply]
    simp
  rw [h1, LinearIsometryEquiv.apply_symm_apply]

/-- Block-system equivalence (`ZProbEquivFormPart1`–`ZProbEquivFormPart3`) for `IsZSolution`. -/
theorem isZSolution_iff_blocks (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H)
    (E₀ J₀ : T.U) (E : T.E) (J : T.J) :
    IsZSolution T L E₀ J₀ E J ↔
      T.block00 L E₀ + T.block01 L E = J₀ ∧
      T.block10 L E₀ + T.block11 L E = 0 ∧
      T.block20 L E₀ + T.block21 L E = J := by
  have hL : T.equiv ((J₀ : H) + (J : H)) = WithLp.toLp 2 (J₀, WithLp.toLp 2 ((0 : T.E), J)) := by
    rw [show (J₀ : H) + (J : H) = (J₀ : H) + ((0 : T.E) : H) + (J : H) by simp]
    exact equiv_sum_triple T J₀ 0 J
  have hR_arg : (E₀ : H) + (E : H) =
      T.equiv.symm (WithLp.toLp 2 (E₀, WithLp.toLp 2 (E, (0 : T.J)))) := by
    rw [T.equiv_def, Submodule.orthogonalSumThreeEquiv_symm_apply]
    simp
  have hR : T.equiv (L ((E₀ : H) + (E : H))) =
      ((T.equiv : H →L[𝕜] WithLp 2 (↥T.U × WithLp 2 (↥T.E × ↥T.J))) ∘L L ∘L
        (T.equiv.symm : WithLp 2 (↥T.U × WithLp 2 (↥T.E × ↥T.J)) →L[𝕜] H))
          (WithLp.toLp 2 (E₀, WithLp.toLp 2 (E, (0 : T.J)))) := by
    rw [hR_arg]; rfl
  rw [isZSolution_def]
  constructor
  · intro h
    have hT := congrArg T.equiv h
    change T.equiv ((J₀ : H) + (J : H)) = T.equiv (L ((E₀ : H) + (E : H))) at hT
    rw [hL, hR, T.conj_equiv_eq_blockOp3 L] at hT
    have hfst := congrArg WithLp.fst hT
    have hsnd1 := congrArg (fun p ↦ p.snd.fst) hT
    have hsnd2 := congrArg (fun p ↦ p.snd.snd) hT
    simp only [blockOp3_apply_fst, blockOp3_apply_snd_fst, blockOp3_apply_snd_snd,
      WithLp.toLp_fst, WithLp.toLp_snd, map_zero, add_zero] at hfst hsnd1 hsnd2
    exact ⟨hfst.symm, hsnd1.symm, hsnd2.symm⟩
  · rintro ⟨h0, h1', h2'⟩
    apply T.equiv.injective
    rw [hL, hR, T.conj_equiv_eq_blockOp3 L]
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
    · change J₀ = WithLp.fst (blockOp3 (T.block00 L) (T.block01 L) (T.block02 L)
        (T.block10 L) (T.block11 L) (T.block12 L)
        (T.block20 L) (T.block21 L) (T.block22 L)
        (WithLp.toLp 2 (E₀, WithLp.toLp 2 (E, (0 : T.J)))))
      rw [blockOp3_apply_fst]
      change J₀ = T.block00 L E₀ + T.block01 L E + T.block02 L (0 : T.J)
      rw [map_zero, add_zero, h0]
    · change (0 : T.E) = (blockOp3 (T.block00 L) (T.block01 L) (T.block02 L)
        (T.block10 L) (T.block11 L) (T.block12 L)
        (T.block20 L) (T.block21 L) (T.block22 L)
        (WithLp.toLp 2 (E₀, WithLp.toLp 2 (E, (0 : T.J))))).snd.fst
      rw [blockOp3_apply_snd_fst]
      change (0 : T.E) = T.block10 L E₀ + T.block11 L E + T.block12 L (0 : T.J)
      rw [map_zero, add_zero, h1']
    · change J = (blockOp3 (T.block00 L) (T.block01 L) (T.block02 L)
        (T.block10 L) (T.block11 L) (T.block12 L)
        (T.block20 L) (T.block21 L) (T.block22 L)
        (WithLp.toLp 2 (E₀, WithLp.toLp 2 (E, (0 : T.J))))).snd.snd
      rw [blockOp3_apply_snd_snd]
      change J = T.block20 L E₀ + T.block21 L E + T.block22 L (0 : T.J)
      rw [map_zero, add_zero, h2']

/-- Dual $Z$-problem equivalence when `L` is invertible: `(J₀, E, J)` solves `(T, L)` at `E₀` iff
`(E₀, J, E)` solves `(T.dual, L⁻¹)` at `J₀`. -/
theorem isZSolution_dual_iff (T : OrthogonalTriple 𝕜 H) {L : H →L[𝕜] H} (hL : IsUnit L)
    (E₀ J₀ : T.U) (E : T.E) (J : T.J) :
    IsZSolution T L E₀ J₀ E J ↔ IsZSolution T.dual (Ring.inverse L) J₀ E₀ J E := by
  rw [isZSolution_def]
  refine Iff.trans ?_ (isZSolution_def T.dual (Ring.inverse L) J₀ E₀ J E).symm
  have hLL : L ∘L Ring.inverse L = 1 := by
    rw [← ContinuousLinearMap.mul_def]; exact Ring.mul_inverse_cancel L hL
  have hLL' : Ring.inverse L ∘L L = 1 := by
    rw [← ContinuousLinearMap.mul_def]; exact Ring.inverse_mul_cancel L hL
  constructor <;> intro h
  · have hstep := congrArg (fun x ↦ Ring.inverse L x) h
    have hinv : Ring.inverse L (L ((E₀ : H) + (E : H))) = (E₀ : H) + (E : H) :=
      DFunLike.congr_fun hLL' ((E₀ : H) + (E : H))
    rw [hinv] at hstep; exact hstep.symm
  · have hstep := congrArg L h
    have hmul : L (Ring.inverse L ((J₀ : H) + (J : H))) = (J₀ : H) + (J : H) :=
      DFunLike.congr_fun hLL ((J₀ : H) + (J : H))
    rw [hmul] at hstep; exact hstep.symm

/-- Hypothesis `(H0)`: the `(1, 1)` compression `L₁₁` on `E` is invertible. -/
def HypH0 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) : Prop :=
  IsUnit (T.block11 L)

theorem hypH0_def (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    HypH0 T L ↔ IsUnit (T.block11 L) := by rfl

/-- Hypothesis `(H1)`: `L` is self-adjoint, `L₁₁ ≥ 0`, and `L₁₁` is invertible. -/
def HypH1 (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) : Prop :=
  IsSelfAdjoint L ∧ 0 ≤ T.block11 L ∧ IsUnit (T.block11 L)

theorem hypH1_def (T : OrthogonalTriple 𝕜 H) (L : H →L[𝕜] H) :
    HypH1 T L ↔ IsSelfAdjoint L ∧ 0 ≤ T.block11 L ∧ IsUnit (T.block11 L) := by rfl

/-- Hypothesis `(H2)`: `L` is self-adjoint, positive semidefinite, and invertible (`L ∈ L(H)₊₊`). -/
def HypH2 (L : H →L[𝕜] H) : Prop :=
  IsSelfAdjoint L ∧ 0 ≤ L ∧ IsUnit L

theorem hypH2_def (L : H →L[𝕜] H) : HypH2 L ↔ IsSelfAdjoint L ∧ 0 ≤ L ∧ IsUnit L := by rfl

/-- `HypH2 L` is equivalent to `IsStrictlyPositive L`. -/
theorem hypH2_iff_isStrictlyPositive (L : H →L[𝕜] H) :
    HypH2 L ↔ IsStrictlyPositive L := by
  rw [hypH2_def, IsStrictlyPositive.iff_of_unital]
  exact ⟨fun ⟨_, h0, hu⟩ ↦ ⟨h0, hu⟩,
    fun ⟨h0, hu⟩ ↦ ⟨(nonneg_iff_isPositive.mp h0).isSelfAdjoint, h0, hu⟩⟩

/-- Self-adjoint part `Re A = 2⁻¹ • (A + A*)` of a bounded operator `A : H →L[𝕜] H`. -/
def opRe (A : H →L[𝕜] H) : H →L[𝕜] H :=
  (2⁻¹ : 𝕜) • (A + A.adjoint)

theorem opRe_def (A : H →L[𝕜] H) : opRe A = (2⁻¹ : 𝕜) • (A + A.adjoint) := by rfl

@[simp]
theorem isSelfAdjoint_opRe (A : H →L[𝕜] H) : IsSelfAdjoint (opRe A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', opRe_def, map_smulₛₗ, map_add, adjoint_adjoint,
    map_inv₀, map_ofNat, add_comm]

theorem re_inner_opRe_eq (A : H →L[𝕜] H) (x : H) :
    RCLike.re ⟪x, opRe A x⟫_𝕜 = RCLike.re ⟪x, A x⟫_𝕜 := by
  rw [opRe_def, smul_apply, add_apply, inner_smul_right, inner_add_right, adjoint_inner_right]
  have h2 : (2⁻¹ : 𝕜) = ((2⁻¹ : ℝ) : 𝕜) := by push_cast; rfl
  rw [h2, RCLike.re_ofReal_mul, map_add, inner_re_symm (x := A x) (y := x)]
  ring

theorem re_inner_opRe_smul_eq (lam : 𝕜) (A : H →L[𝕜] H) (x : H) :
    RCLike.re ⟪x, opRe (lam • A) x⟫_𝕜 = RCLike.re (lam * ⟪x, A x⟫_𝕜) := by
  rw [re_inner_opRe_eq, smul_apply, inner_smul_right]

/-- Coercivity hypothesis `(LM)`: there exist `lam ∈ 𝕜 \ {0}` and `δ > 0` such that
`Re(lam • L) ≥ δ • 1`. -/
def HypLM (L : H →L[𝕜] H) : Prop :=
  ∃ (lam : 𝕜) (δ : ℝ), lam ≠ 0 ∧ 0 < δ ∧ (δ : 𝕜) • (1 : H →L[𝕜] H) ≤ opRe (lam • L)

theorem hypLM_def (L : H →L[𝕜] H) :
    HypLM L ↔
      ∃ (lam : 𝕜) (δ : ℝ), lam ≠ 0 ∧ 0 < δ ∧ (δ : 𝕜) • (1 : H →L[𝕜] H) ≤ opRe (lam • L) :=
  by rfl

/-- Quadratic-form characterization of `(LM)`: `∃ lam ≠ 0, δ > 0` with
`δ * ‖x‖^2 ≤ Re (lam * ⟪x, L x⟫_𝕜)` for all `x : H`. -/
theorem hypLM_iff_coercive (L : H →L[𝕜] H) :
    HypLM L ↔
      ∃ (lam : 𝕜) (δ : ℝ),
        lam ≠ 0 ∧ 0 < δ ∧ ∀ x : H, δ * ‖x‖ ^ 2 ≤ RCLike.re (lam * ⟪x, L x⟫_𝕜) := by
  rw [hypLM_def]
  refine exists_congr fun lam ↦ exists_congr fun δ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ ?_
  have hsa : IsSelfAdjoint (opRe (lam • L) - (δ : 𝕜) • (1 : H →L[𝕜] H)) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', map_sub, (isSelfAdjoint_opRe _).adjoint_eq,
      map_smulₛₗ, adjoint_one, RCLike.conj_ofReal]
  rw [ContinuousLinearMap.le_def, isPositive_def', and_iff_right hsa]
  refine forall_congr' fun x ↦ ?_
  rw [reApplyInnerSelf, sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
    inner_smul_left, RCLike.conj_ofReal, map_sub, RCLike.re_ofReal_mul, inner_self_eq_norm_sq,
    inner_re_symm, re_inner_opRe_smul_eq, sub_nonneg]

/-- `(H2)` implies `(H1)`. -/
theorem hypH1_of_hypH2 (T : OrthogonalTriple 𝕜 H) {L : H →L[𝕜] H} (h : HypH2 L) :
    HypH1 T L := by
  have hsp : IsStrictlyPositive L := (hypH2_iff_isStrictlyPositive L).mp h
  obtain ⟨hLsa, c, hc, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hsp
  have h11sp : IsStrictlyPositive (T.block11 L) := by
    refine isStrictlyPositive_iff_exists_coercive.mpr ⟨?_, c, hc, fun e ↦ ?_⟩
    · rw [isSelfAdjoint_iff', T.adjoint_block11, hLsa.adjoint_eq]
    · simpa [T.block11_def, adjoint_inner_right, Submodule.coe_subtypeL] using hcoer (e : H)
  exact (hypH1_def T L).mpr ⟨hLsa, h11sp.nonneg, h11sp.isUnit⟩

/-- `(H1)` implies `(H0)`. -/
theorem hypH0_of_hypH1 (T : OrthogonalTriple 𝕜 H) {L : H →L[𝕜] H} (h : HypH1 T L) : HypH0 T L :=
  ((hypH1_def T L).mp h).2.2

/-- Every operator satisfying `(LM)` is invertible (`IsUnit L`). -/
theorem isUnit_of_hypLM {L : H →L[𝕜] H} (h : HypLM L) : IsUnit L := by
  obtain ⟨lam, δ, hlam, hδ, hcoer⟩ := (hypLM_iff_coercive L).mp h
  have hunit : IsUnit (lam • L) := by
    refine isUnit_of_coercive (lam • L) hδ fun x ↦ ?_
    rw [inner_re_symm, smul_apply, inner_smul_right]
    exact hcoer x
  obtain ⟨u, hu⟩ := hunit
  refine isUnit_iff_exists.mpr ⟨lam • (↑u⁻¹ : H →L[𝕜] H), ?_, ?_⟩
  · have hu' : (u : H →L[𝕜] H) = lam • L := hu
    calc
      L ∘L (lam • (↑u⁻¹ : H →L[𝕜] H)) = (lam • L) ∘L (↑u⁻¹ : H →L[𝕜] H) := by
        ext x; simp [smul_apply]
      _ = 1 := by rw [← hu', ← ContinuousLinearMap.mul_def]; exact u.mul_inv
  · have hu' : (u : H →L[𝕜] H) = lam • L := hu
    calc
      (lam • (↑u⁻¹ : H →L[𝕜] H)) ∘L L = (↑u⁻¹ : H →L[𝕜] H) ∘L (lam • L) := by
        ext x; simp [smul_apply]
      _ = 1 := by rw [← hu', ← ContinuousLinearMap.mul_def]; exact u.inv_mul

/-- Compressing an operator satisfying `(LM)` onto any closed subspace preserves `(LM)`. -/
theorem hypLM_compress {M : Submodule 𝕜 H} [CompleteSpace M] {L : H →L[𝕜] H} (h : HypLM L) :
    HypLM (M.subtypeL.adjoint ∘L L ∘L M.subtypeL) := by
  obtain ⟨lam, δ, hlam, hδ, hcoer⟩ := (hypLM_iff_coercive L).mp h
  refine (hypLM_iff_coercive _).mpr ⟨lam, δ, hlam, hδ, fun x ↦ ?_⟩
  simpa [comp_apply, adjoint_inner_right, Submodule.coe_subtypeL, Submodule.norm_coe] using
    hcoer (x : H)

/-- `(LM)` implies `(H0)`. -/
theorem hypH0_of_hypLM (T : OrthogonalTriple 𝕜 H) {L : H →L[𝕜] H} (h : HypLM L) : HypH0 T L := by
  rw [hypH0_def, T.block11_def]
  exact isUnit_of_hypLM (hypLM_compress (M := T.E) h)

/-- `(H2)` implies `(LM)` with `lam = 1`. -/
theorem hypLM_of_hypH2 {L : H →L[𝕜] H} (h : HypH2 L) : HypLM L := by
  obtain ⟨_, c, hc, hcoer⟩ :=
    isStrictlyPositive_iff_exists_coercive.mp ((hypH2_iff_isStrictlyPositive L).mp h)
  refine (hypLM_iff_coercive L).mpr ⟨1, c, one_ne_zero, hc, fun x ↦ ?_⟩
  simpa using hcoer x

end ZProblemDefs

/-! ### 3. Main Solvability Theorem and Duality Corollaries -/

section SolvabilityAndDuality

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private theorem mul_inverse_cancel_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {A : E →L[𝕜] E} (hA : IsUnit A) (x : E) :
    A (Ring.inverse A x) = x := by
  have h := DFunLike.congr_fun (Ring.mul_inverse_cancel A hA) x
  change (A * Ring.inverse A) x = (1 : E →L[𝕜] E) x at h
  rw [ContinuousLinearMap.mul_def] at h
  exact h

private theorem inverse_mul_cancel_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {A : E →L[𝕜] E} (hA : IsUnit A) (x : E) :
    Ring.inverse A (A x) = x := by
  have h := DFunLike.congr_fun (Ring.inverse_mul_cancel A hA) x
  change (Ring.inverse A * A) x = (1 : E →L[𝕜] E) x at h
  rw [ContinuousLinearMap.mul_def] at h
  exact h

/-- Under `(H0)`, `(J₀, E, J)` solves the $Z$-problem at `E₀` iff it matches the Schur-complement
formulas (`ClassicSolnZProb`, `ClassicEffOperFormula`). -/
theorem isZSolution_iff_eq_effectiveOp_of_hypH0 (T : OrthogonalTriple 𝕜 H) {L : H →L[𝕜] H}
    (h0 : HypH0 T L) (E₀ J₀ : T.U) (E : T.E) (J : T.J) :
    IsZSolution T L E₀ J₀ E J ↔
      J₀ = effectiveOp T L E₀ ∧
      E = -(Ring.inverse (T.block11 L) (T.block10 L E₀)) ∧
      J = T.block20 L E₀ + T.block21 L E := by
  have h11 : Ring.inverse (T.block11 L) ∘L T.block11 L = 1 := by
    rw [← ContinuousLinearMap.mul_def]
    exact Ring.inverse_mul_cancel (T.block11 L) ((hypH0_def T L).mp h0)
  have h11' : T.block11 L ∘L Ring.inverse (T.block11 L) = 1 := by
    rw [← ContinuousLinearMap.mul_def]
    exact Ring.mul_inverse_cancel (T.block11 L) ((hypH0_def T L).mp h0)
  rw [isZSolution_iff_blocks]
  constructor
  · rintro ⟨hA, hB, hC⟩
    have hE : E = -(Ring.inverse (T.block11 L) (T.block10 L E₀)) := by
      have happ : Ring.inverse (T.block11 L) (T.block11 L E) = E :=
        inverse_mul_cancel_apply ((hypH0_def T L).mp h0) E
      have hB' := congrArg (fun x ↦ Ring.inverse (T.block11 L) x) hB
      rw [map_add, map_zero, happ] at hB'
      exact eq_neg_of_add_eq_zero_right hB'
    have hJ0 : J₀ = effectiveOp T L E₀ := by
      rw [← hA, hE, map_neg, effectiveOp_apply, sub_eq_add_neg]
    exact ⟨hJ0, hE, hC.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, rfl⟩
    · simp [effectiveOp_apply, sub_eq_add_neg]
    · have happ : T.block11 L (Ring.inverse (T.block11 L) (T.block10 L E₀)) = T.block10 L E₀ :=
        DFunLike.congr_fun h11' (T.block10 L E₀)
      rw [map_neg, happ, add_neg_cancel]

/-- **Main Theorem on $Z$-Problems and Effective Operators** (`ThmMainClassicalZProbEffOp`): under
`(H0)`, for each `E₀ ∈ U`, the $Z$-problem `(H, U, E, J, L)` has a unique solution `(J₀, E, J)`
given by `J₀ = L_* E₀`, `E = -L₁₁⁻¹ L₁₀ E₀`, `J = L₂₀ E₀ + L₂₁ E`, and the effective operator
exists, is unique, and equals `L_* = L₀₀ - L₀₁ L₁₁⁻¹ L₁₀`. -/
theorem thm_mainClassicalZProbEffOp (T : OrthogonalTriple 𝕜 H) {L : H →L[𝕜] H}
    (h0 : HypH0 T L) :
    ((∀ E₀ : T.U, ∃! sol : T.U × T.E × T.J, IsZSolution T L E₀ sol.1 sol.2.1 sol.2.2) ∧
      (∀ (E₀ J₀ : T.U) (E : T.E) (J : T.J),
        IsZSolution T L E₀ J₀ E J ↔
          J₀ = effectiveOp T L E₀ ∧
          E = -(Ring.inverse (T.block11 L) (T.block10 L E₀)) ∧
          J = T.block20 L E₀ + T.block21 L E)) ∧
    (IsEffectiveOperator T L (effectiveOp T L) ∧
      ∀ M : ↥T.U →L[𝕜] ↥T.U, IsEffectiveOperator T L M → M = effectiveOp T L) := by
  refine ⟨⟨fun E₀ ↦ ?_, fun E₀ J₀ E J ↦ isZSolution_iff_eq_effectiveOp_of_hypH0 T h0 E₀ J₀ E J⟩,
    ?_⟩
  · let E : T.E := -(Ring.inverse (T.block11 L) (T.block10 L E₀))
    refine ⟨⟨effectiveOp T L E₀, E, T.block20 L E₀ + T.block21 L E⟩, ?_, ?_⟩
    · exact (isZSolution_iff_eq_effectiveOp_of_hypH0 T h0 E₀ _ _ _).mpr ⟨rfl, rfl, rfl⟩
    · rintro ⟨J₀, E', J'⟩ hsol
      obtain ⟨rfl, rfl, rfl⟩ :=
        (isZSolution_iff_eq_effectiveOp_of_hypH0 T h0 E₀ J₀ E' J').mp hsol
      rfl
  · refine ⟨fun E₀ J₀ E J hsol ↦
      ((isZSolution_iff_eq_effectiveOp_of_hypH0 T h0 E₀ J₀ E J).mp hsol).1, fun M hM ↦ ?_⟩
    ext E₀ : 1
    let E : T.E := -(Ring.inverse (T.block11 L) (T.block10 L E₀))
    have hsol : IsZSolution T L E₀ (effectiveOp T L E₀) E (T.block20 L E₀ + T.block21 L E) :=
      (isZSolution_iff_eq_effectiveOp_of_hypH0 T h0 E₀ _ _ _).mpr ⟨rfl, rfl, rfl⟩
    exact (hM E₀ _ _ _ hsol).symm

/-- **Fundamental Theorem on Duality of $Z$-Problems** (`cor:FundThmOnDualityZProbs`): if `L`
satisfies `(LM)`, then `L` is invertible, `L⁻¹` satisfies `(LM)`, `L_*` satisfies `(LM)` and is
invertible, and the effective operator of the dual $Z$-problem `(H, U, J, E, L⁻¹)` equals `(L_*)⁻¹`.
-/
theorem cor_fundThmOnDualityZProbs (T : OrthogonalTriple 𝕜 H) {L : H →L[𝕜] H}
    (hLM : HypLM L) :
    IsUnit L ∧ HypLM (Ring.inverse L) ∧ HypLM (effectiveOp T L) ∧
      IsUnit (effectiveOp T L) ∧
      effectiveOp T.dual (Ring.inverse L) = Ring.inverse (effectiveOp T L) := by
  have hLunit : IsUnit L := isUnit_of_hypLM hLM
  obtain ⟨lam, δ, hlam, hδ, hcoer⟩ := (hypLM_iff_coercive L).mp hLM
  have hInvLM : HypLM (Ring.inverse L) := by
    refine (hypLM_iff_coercive (Ring.inverse L)).mpr
      ⟨star lam, δ / (‖L‖ + 1) ^ 2, star_ne_zero.mpr hlam, by positivity, fun y ↦ ?_⟩
    set x : H := Ring.inverse L y
    have hLx : L x = y := mul_inverse_cancel_apply hLunit y
    have hyx : ‖y‖ ≤ (‖L‖ + 1) * ‖x‖ := by
      rw [← hLx]
      exact (L.le_opNorm x).trans (by nlinarith [norm_nonneg x])
    have hyx2 : ‖y‖ ^ 2 ≤ (‖L‖ + 1) ^ 2 * ‖x‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg y) hyx 2
    have hinner : RCLike.re (star lam * ⟪y, x⟫_𝕜) = RCLike.re (lam * ⟪x, L x⟫_𝕜) := by
      conv_lhs => rw [← hLx, ← inner_conj_symm, RCLike.star_def, ← map_mul, RCLike.conj_re]
    calc
      δ / (‖L‖ + 1) ^ 2 * ‖y‖ ^ 2 ≤ δ / (‖L‖ + 1) ^ 2 * ((‖L‖ + 1) ^ 2 * ‖x‖ ^ 2) := by
        gcongr
      _ = δ * ‖x‖ ^ 2 := by field_simp
      _ ≤ RCLike.re (lam * ⟪x, L x⟫_𝕜) := hcoer x
      _ = RCLike.re (star lam * ⟪y, Ring.inverse L y⟫_𝕜) := hinner.symm
  have h0 : HypH0 T L := hypH0_of_hypLM T hLM
  have hLstarLM : HypLM (effectiveOp T L) := by
    refine (hypLM_iff_coercive (effectiveOp T L)).mpr ⟨lam, δ, hlam, hδ, fun E₀ ↦ ?_⟩
    let E : T.E := -(Ring.inverse (T.block11 L) (T.block10 L E₀))
    let J : T.J := T.block20 L E₀ + T.block21 L E
    have hsol : IsZSolution T L E₀ (effectiveOp T L E₀) E J :=
      (isZSolution_iff_eq_effectiveOp_of_hypH0 T h0 E₀ _ _ _).mpr ⟨rfl, rfl, rfl⟩
    have hEJ_orth : ⟪(E₀ : H) + (E : H), (effectiveOp T L E₀ : H) + (J : H)⟫_𝕜 =
        ⟪E₀, effectiveOp T L E₀⟫_𝕜 := by
      have h0j : ⟪(E₀ : H), (J : H)⟫_𝕜 = 0 := T.orthoUJ.inner_eq E₀.2 J.2
      have he0 : ⟪(E : H), ((effectiveOp T L E₀ : T.U) : H)⟫_𝕜 = 0 :=
        T.orthoUE.symm.inner_eq E.2 (effectiveOp T L E₀).2
      have hej : ⟪(E : H), (J : H)⟫_𝕜 = 0 := T.orthoEJ.inner_eq E.2 J.2
      rw [inner_add_left, inner_add_right, inner_add_right, h0j, he0, hej]
      simp [Submodule.coe_inner]
    have hnorm : ‖E₀‖ ^ 2 ≤ ‖(E₀ : H) + (E : H)‖ ^ 2 := by
      have h0e : ⟪(E₀ : H), (E : H)⟫_𝕜 = 0 := T.orthoUE.inner_eq E₀.2 E.2
      rw [sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (E₀ : H) (E : H) h0e,
        ← sq, ← sq, Submodule.norm_coe]
      linarith [sq_nonneg ‖(E : H)‖]
    have hsol' : (effectiveOp T L E₀ : H) + (J : H) = ((E₀ : H) + (E : H) |> L) :=
      ((isZSolution_def T L E₀ (effectiveOp T L E₀) E J).mp hsol)
    rw [← hEJ_orth, hsol']
    exact (mul_le_mul_of_nonneg_left hnorm hδ.le).trans (hcoer ((E₀ : H) + (E : H)))
  have hLstarUnit : IsUnit (effectiveOp T L) := isUnit_of_hypLM hLstarLM
  have hDual0 : HypH0 T.dual (Ring.inverse L) := hypH0_of_hypLM T.dual hInvLM
  refine ⟨hLunit, hInvLM, hLstarLM, hLstarUnit, ?_⟩
  ext J₀ : 1
  set E₀ : T.U := Ring.inverse (effectiveOp T L) J₀
  have hE₀ : effectiveOp T L E₀ = J₀ := mul_inverse_cancel_apply hLstarUnit J₀
  let E : T.E := -(Ring.inverse (T.block11 L) (T.block10 L E₀))
  let J : T.J := T.block20 L E₀ + T.block21 L E
  have hsol : IsZSolution T L E₀ J₀ E J :=
    (isZSolution_iff_eq_effectiveOp_of_hypH0 T h0 E₀ _ _ _).mpr ⟨hE₀.symm, rfl, rfl⟩
  have hdual : IsZSolution T.dual (Ring.inverse L) J₀ E₀ J E :=
    (isZSolution_dual_iff T hLunit E₀ J₀ E J).mp hsol
  exact ((thm_mainClassicalZProbEffOp T.dual hDual0).2.1 J₀ E₀ J E hdual).symm

/-- **Abstract Keller–Dykhne–Mendelson Duality** (`cor:AbstractKellerDykhneMendelsonDuality`):
for an orthogonal involution/skew-adjoint rotation `R` with `R* = R⁻¹ = -R`, `R U ⊆ U`, `R E ⊆ J`,
and `R J ⊆ E`, equality holds in all three inclusions and for every `L` satisfying `(LM)`,
`L_* = R_U ∘L [(R⁻¹ L⁻¹ R)_*]⁻¹ ∘L R_U⁻¹`. -/
theorem cor_abstractKellerDykhneMendelsonDuality (T : OrthogonalTriple 𝕜 H)
    {R : H →L[𝕜] H} (hR_unit : IsUnit R) (hR_adj : R.adjoint = Ring.inverse R)
    (hR_neg : Ring.inverse R = -R)
    (hRU : ∀ x ∈ T.U, R x ∈ T.U) (hRE : ∀ x ∈ T.E, R x ∈ T.J) (hRJ : ∀ x ∈ T.J, R x ∈ T.E) :
    (R '' (T.U : Set H) = (T.U : Set H) ∧
      R '' (T.E : Set H) = (T.J : Set H) ∧
      R '' (T.J : Set H) = (T.E : Set H)) ∧
    ∀ {L : H →L[𝕜] H}, HypLM L →
      let Lconj : H →L[𝕜] H := Ring.inverse R ∘L Ring.inverse L ∘L R
      let RU : ↥T.U →L[𝕜] ↥T.U := R.restrict hRU
      IsUnit RU ∧ HypLM Lconj ∧ IsUnit (effectiveOp T Lconj) ∧
        effectiveOp T L = RU ∘L Ring.inverse (effectiveOp T Lconj) ∘L Ring.inverse RU := by
  have hRR : R ∘L R = -1 := by
    have h1 : R ∘L (-R) = 1 := by
      simpa only [ContinuousLinearMap.mul_def, hR_neg] using Ring.mul_inverse_cancel R hR_unit
    rw [comp_neg] at h1
    exact neg_eq_iff_eq_neg.mp h1
  have hRR_apply (x : H) : R (R x) = -x := by
    have h := DFunLike.congr_fun hRR x
    simp only [comp_apply, neg_apply, one_apply_eq_self] at h
    exact h
  have himgU : R '' (T.U : Set H) = (T.U : Set H) := by
    refine Set.Subset.antisymm (fun y ⟨x, hx, hy⟩ ↦ hy ▸ hRU x hx) (fun y hy ↦ ⟨-R y, ?_, ?_⟩)
    · exact T.U.neg_mem (hRU y hy)
    · rw [map_neg, hRR_apply, neg_neg]
  have himgE : R '' (T.E : Set H) = (T.J : Set H) := by
    refine Set.Subset.antisymm (fun y ⟨x, hx, hy⟩ ↦ hy ▸ hRE x hx) (fun y hy ↦ ⟨-R y, ?_, ?_⟩)
    · exact T.E.neg_mem (hRJ y hy)
    · rw [map_neg, hRR_apply, neg_neg]
  have himgJ : R '' (T.J : Set H) = (T.E : Set H) := by
    refine Set.Subset.antisymm (fun y ⟨x, hx, hy⟩ ↦ hy ▸ hRJ x hx) (fun y hy ↦ ⟨-R y, ?_, ?_⟩)
    · exact T.J.neg_mem (hRE y hy)
    · rw [map_neg, hRR_apply, neg_neg]
  refine ⟨⟨himgU, himgE, himgJ⟩, fun {L} hLM ↦ ?_⟩
  have hRU_neg : ∀ x ∈ T.U, (-R) x ∈ T.U := fun x hx ↦ T.U.neg_mem (hRU x hx)
  let RU : ↥T.U →L[𝕜] ↥T.U := R.restrict hRU
  let RUinv : ↥T.U →L[𝕜] ↥T.U := (-R).restrict hRU_neg
  have hRU_unit : IsUnit RU := by
    refine isUnit_iff_exists.mpr ⟨RUinv, ?_, ?_⟩ <;>
    · ext x; simp [ContinuousLinearMap.mul_def, RU, RUinv, hRR_apply]
  have hRUinv_eq : Ring.inverse RU = RUinv := by
    have h1 : RU ∘L Ring.inverse RU = 1 := by
      simpa only [ContinuousLinearMap.mul_def] using Ring.mul_inverse_cancel RU hRU_unit
    have h2 : RUinv ∘L RU = 1 := by ext x; simp [RU, RUinv, hRR_apply]
    calc
      Ring.inverse RU = (RUinv ∘L RU) ∘L Ring.inverse RU := by rw [h2, one_def, id_comp]
      _ = RUinv := by rw [comp_assoc, h1, one_def, comp_id]
  obtain ⟨hLunit, hInvLM, _, _, _⟩ := cor_fundThmOnDualityZProbs T hLM
  have hR_inv_R : Ring.inverse R = R.adjoint := hR_adj.symm
  let Lconj : H →L[𝕜] H := Ring.inverse R ∘L Ring.inverse L ∘L R
  have hConjLM : HypLM Lconj := by
    obtain ⟨lam, δ, hlam, hδ, hcoer⟩ := (hypLM_iff_coercive (Ring.inverse L)).mp hInvLM
    refine (hypLM_iff_coercive Lconj).mpr ⟨lam, δ, hlam, hδ, fun x ↦ ?_⟩
    have hnorm : ‖R x‖ = ‖x‖ := by
      have hsq : ‖R x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜),
          InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜), ← adjoint_inner_left, hR_adj,
          inverse_mul_cancel_apply hR_unit x]
      nlinarith [norm_nonneg (R x), norm_nonneg x]
    have hinner : ⟪x, Lconj x⟫_𝕜 = ⟪R x, Ring.inverse L (R x)⟫_𝕜 := by
      change ⟪x, Ring.inverse R (Ring.inverse L (R x))⟫_𝕜 = _
      rw [hR_inv_R, adjoint_inner_right]
    rw [hinner, ← hnorm]
    exact hcoer (R x)
  obtain ⟨_, _, _, hConjStarUnit, _⟩ := cor_fundThmOnDualityZProbs T hConjLM
  have h0 : HypH0 T L := hypH0_of_hypLM T hLM
  have h0conj : HypH0 T Lconj := hypH0_of_hypLM T hConjLM
  refine ⟨hRU_unit, hConjLM, hConjStarUnit, ?_⟩
  ext E₀ : 1
  set J₀ : T.U := effectiveOp T L E₀
  let E : T.E := -(Ring.inverse (T.block11 L) (T.block10 L E₀))
  let J : T.J := T.block20 L E₀ + T.block21 L E
  have hsol : IsZSolution T L E₀ J₀ E J :=
    (isZSolution_iff_eq_effectiveOp_of_hypH0 T h0 E₀ J₀ E J).mpr ⟨rfl, rfl, rfl⟩
  let E₀' : T.U := ⟨Ring.inverse R (J₀ : H), by rw [hR_neg]; exact hRU_neg _ J₀.2⟩
  let J₀' : T.U := ⟨Ring.inverse R (E₀ : H), by rw [hR_neg]; exact hRU_neg _ E₀.2⟩
  let E' : T.E := ⟨Ring.inverse R (J : H), by
    rw [hR_neg, neg_apply]; exact T.E.neg_mem (hRJ _ J.2)⟩
  let J' : T.J := ⟨Ring.inverse R (E : H), by
    rw [hR_neg, neg_apply]; exact T.J.neg_mem (hRE _ E.2)⟩
  have hsol' : IsZSolution T Lconj E₀' J₀' E' J' := by
    rw [isZSolution_def]
    have hdual : Ring.inverse L ((J₀ : H) + (J : H)) = (E₀ : H) + (E : H) :=
      ((isZSolution_def T.dual (Ring.inverse L) J₀ E₀ J E).mp
        ((isZSolution_dual_iff T hLunit E₀ J₀ E J).mp hsol)).symm
    have hRinv (z : H) : R (Ring.inverse R z) = z := mul_inverse_cancel_apply hR_unit z
    have hLHS : (J₀' : H) + (J' : H) = Ring.inverse R ((E₀ : H) + (E : H)) := by
      simp only [J₀', J', map_add]
    have hRHS : Lconj ((E₀' : H) + (E' : H)) =
        Ring.inverse R (Ring.inverse L ((J₀ : H) + (J : H))) := by
      simp only [Lconj, E₀', E', comp_apply, ← map_add, hRinv]
    rw [hLHS, hRHS, hdual]
  have hEff' : J₀' = effectiveOp T Lconj E₀' :=
    (thm_mainClassicalZProbEffOp T h0conj).2.1 E₀' J₀' E' J' hsol'
  have hJ₀' : Ring.inverse (effectiveOp T Lconj) J₀' = E₀' := by
    rw [hEff']
    exact inverse_mul_cancel_apply hConjStarUnit E₀'
  have hRU_E₀' : RU E₀' = J₀ := by
    apply Subtype.ext
    simpa only [RU, restrict_apply, E₀'] using mul_inverse_cancel_apply hR_unit (J₀ : H)
  have hRUinv_E₀ : Ring.inverse RU E₀ = J₀' := by
    rw [hRUinv_eq]
    apply Subtype.ext
    simp [RUinv, J₀', hR_neg]
  change effectiveOp T L E₀ = RU (Ring.inverse (effectiveOp T Lconj) (Ring.inverse RU E₀))
  rw [hRUinv_E₀, hJ₀', hRU_E₀']

end SolvabilityAndDuality

end Papers.arxiv_2512_09860

end
