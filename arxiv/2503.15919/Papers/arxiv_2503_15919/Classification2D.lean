module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, "Ternary associator,
   ternary commutator and ternary Lie algebra at cube roots of unity", arXiv:2503.15919,
   https://arxiv.org/abs/2503.15919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15919.TwoDimModels

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Classification of Two-Dimensional Ternary Lie Algebras at Cube Roots of Unity

This file formalizes the second half of Section 5 (`abramov.tex`, lines 615–638 & 757–829,
Theorem 2 `\label{theorem classification}`, Eqs. (49)–(53)) of Viktor Abramov's paper
*Ternary associator, ternary commutator and ternary Lie algebra at cube roots of unity*
(`arXiv:2503.15919`):

1. **Canonical model parameter vectors (`abramov.tex`, lines 620–633, Eqs. (49), (52))**:
   - Type I (`modelParamsI = ![0, 0, 0, 0]`): Abelian 2-dimensional ternary `ω`-Lie algebra.
   - Type II (`modelParamsII = ![0, 1, 1, 0]`): Simple algebra `ℒ₂ ≅ 𝔐_{1,2} ≅ 𝔗_2`.
   - Type III (`modelParamsIII = ![0, 1, 0, 0]`): Non-simple algebra with 1-dimensional ideal
     `ℂ e₂` (Eq. (52)).
   - Type IV (`modelParamsIV = ![1, 0, 0, -1]`): Simple algebra spanned by `𝒱` (Eq. (49)).
   - Type V (`modelParamsV κ = ![1, 1, κ, -1]`, `κ : ℂ`): One-parameter family of mixed-coset
     algebras in `ℂ^4 \ (𝒲 ∪ 𝒱)`.
2. **Simplicity and pairwise non-isomorphism (`abramov.tex`, lines 778–828)**:
   - Simplicity of Types II, IV, and V (`κ ≠ -1`), and non-simplicity of Types I and III, via
     `modelI_not_isSimple`, `modelII_isSimple`, `modelIII_not_isSimple`, `modelIV_isSimple`, and
     `modelV_isSimple`.
   - Extraction of the `GL_2(ℂ)` basis-change matrix from any isomorphism
     (`twoDimBracket_equiv_implies_gl2`), the relative invariant `quadInvW` on `𝒲`, and pairwise
     non-isomorphism of Types I–IV (`model_not_equiv_I_II`, `model_not_equiv_I_III`,
     `model_not_equiv_I_IV`, `model_not_equiv_II_III`, `model_not_equiv_II_IV`,
     `model_not_equiv_III_IV`).
3. **Restricted classification on `𝒲 ∪ 𝒱`, counterexample to Theorem 2, and complete 5-family
   classification**:
   - `classification_2d_on_W_union_V` proves Abramov's 4-type classification on the union of
     invariant subspaces `𝒲 ∪ 𝒱` (Eqs. (49)–(53)).
    - `modelV_zero_not_equiv_I_II_III_IV` proves that `twoDimBracket ω (modelParamsV 0)` (with
      `c = (1, 1, 0, -1) ∈ ℂ^4 \ (𝒲 ∪ 𝒱)`) is a simple 2-dimensional ternary `ω`-Lie algebra not
      isomorphic to any of Types I–IV, demonstrating that Theorem 2 omits mixed cosets `w + v`
      (`w ∈ 𝒲 \ {0}`,
      `v ∈ 𝒱 \ {0}`).
    - `modelV_equiv_iff` and `classification_2d_complete` establish the complete classification of
      all 2-dimensional ternary `ω`-Lie algebras over `ℂ` into Types I–IV plus the one-parameter
      family Type V (`κ ∈ ℂ`).

## Source correspondence

Compiled source `abramov.tex` (`arXiv:2503.15919`):
- Section 5 (`abramov.tex`, lines 615–638 & 757–829, Theorem 2 `\label{theorem classification}`,
  Eqs. (49)–(53)):
  `modelParamsI`, `modelParamsII`, `modelParamsIII`, `modelParamsIV`, `modelParamsV`,
  `modelI_not_isSimple`, `modelII_isSimple`, `modelIII_not_isSimple`, `modelIV_isSimple`,
  `modelV_isSimple`, `twoDimBracket_equiv_implies_gl2`, `quadInvW`, `quadInvW_gl2TransformParams`,
  `model_not_equiv_I_II`, `model_not_equiv_I_III`, `model_not_equiv_I_IV`,
  `model_not_equiv_II_III`, `model_not_equiv_II_IV`, `model_not_equiv_III_IV`,
  `classification_2d_on_W_union_V`, `modelV_zero_not_equiv_I_II_III_IV`, `modelV_equiv_iff`,
  `classification_2d_complete`.

## Formalization Notes

See `README.md#formalization-notes` for Theorem 2 (`\label{theorem classification}`,
`abramov.tex`, lines 615–638): in `ℂ^4 = 𝒲 ⊕ 𝒱`, the classification proof (lines 757–827) analyzes
the two invariant subspaces `𝒲` and `𝒱` separately but omits mixed sums `w + v` with `w ∈ 𝒲 \ {0}`
and `v ∈ 𝒱 \ {0}` (`modelV_zero_not_equiv_I_II_III_IV` and `classification_2d_complete`).
-/

@[expose] public section

namespace Papers.arxiv_2503_15919

open scoped Ternar

/-! ### 1. Canonical Models I–IV and Mixed-Coset Family V -/

section CanonicalModels

/-- Table Type I (`abramov.tex`, line 625): Abelian 2-dimensional ternary `ω`-Lie algebra with
structure constants `(0, 0, 0, 0)`. -/
def modelParamsI : Fin 4 → ℂ := ![0, 0, 0, 0]

/-- Table Type II (`abramov.tex`, line 627): simple algebra `ℒ₂ ≅ 𝔐_{1,2} ≅ 𝔗_2` with structure
constants `(0, 1, 1, 0)`. -/
def modelParamsII : Fin 4 → ℂ := ![0, 1, 1, 0]

/-- Table Type III (`abramov.tex`, line 629, Eq. (52)): non-simple algebra with structure constants
`(0, 1, 0, 0)` (`[e₁, e₂, e₁] = e₂`, `[e₂, e₁, e₂] = 0`). -/
def modelParamsIII : Fin 4 → ℂ := ![0, 1, 0, 0]

/-- Table Type IV (`abramov.tex`, line 631, Eq. (49)): simple algebra spanned by `𝒱` with structure
constants `(1, 0, 0, -1)` (`[e₁, e₂, e₁] = e₁`, `[e₂, e₁, e₂] = -e₂`). -/
def modelParamsIV : Fin 4 → ℂ := ![1, 0, 0, -1]

/-- One-parameter mixed-coset family Type V (`κ ∈ ℂ`) in `ℂ^4 \ (𝒲 ∪ 𝒱)` with structure constants
`(1, 1, κ, -1)` (`[e₁, e₂, e₁] = e₁ + e₂`, `[e₂, e₁, e₂] = κ e₁ - e₂`). -/
def modelParamsV (κ : ℂ) : Fin 4 → ℂ := ![1, 1, κ, -1]

end CanonicalModels

/-! ### 2. Simplicity and Non-Simplicity of Models I–V (`abramov.tex`, line 828) -/

section Simplicity

private theorem twoDimBracket_e010 (ω : ℂ) (c : Fin 4 → ℂ) :
    twoDimBracket ω c (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1) = ![c 0, c 1] :=
  (twoDimBracket_basis_eval ω c).1

private theorem twoDimBracket_e101 (ω : ℂ) (c : Fin 4 → ℂ) :
    twoDimBracket ω c (Pi.single 1 1) (Pi.single 0 1) (Pi.single 1 1) = ![c 2, c 3] :=
  (twoDimBracket_basis_eval ω c).2

private theorem twoDimBracket_e011 {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (c : Fin 4 → ℂ) :
    twoDimBracket ω c (Pi.single 0 1) (Pi.single 1 1) (Pi.single 1 1) =
      star ω • ![c 2, c 3] := by
  have hsk := twoDimBracket_skew hω c (Pi.single 0 1) (Pi.single 1 1) (Pi.single 1 1)
  have hsk2 := twoDimBracket_skew hω c (Pi.single 1 1) (Pi.single 1 1) (Pi.single 0 1)
  rw [hsk, hsk2, smul_smul, ← sq, hω.sq_eq_star, twoDimBracket_e101]

private theorem twoDimBracket_e100 {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (c : Fin 4 → ℂ) :
    twoDimBracket ω c (Pi.single 1 1) (Pi.single 0 1) (Pi.single 0 1) =
      star ω • ![c 0, c 1] := by
  have hsk := twoDimBracket_skew hω c (Pi.single 1 1) (Pi.single 0 1) (Pi.single 0 1)
  have hsk2 := twoDimBracket_skew hω c (Pi.single 0 1) (Pi.single 0 1) (Pi.single 1 1)
  rw [hsk, hsk2, smul_smul, ← sq, hω.sq_eq_star, twoDimBracket_e010]

private theorem fin2_eq_span_of_mem {I : Submodule ℂ (Fin 2 → ℂ)}
    (h0 : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ I)
    (h1 : (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ∈ I) : I = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = v 0 • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
      v 1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) := by
    ext i; fin_cases i <;> simp
  rw [hv]
  exact I.add_mem (I.smul_mem (v 0) h0) (I.smul_mem (v 1) h1)

/-- Type I (`modelParamsI = ![0, 0, 0, 0]`) is Abelian and hence not simple (`abramov.tex`,
line 828). -/
theorem modelI_not_isSimple (ω : ℂ) :
    ¬ @IsSimpleTernaryLie ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω modelParamsI⟩
      (twoDimBracket_ternaryAlgebra ω modelParamsI) := by
  let instT : Ternar (Fin 2 → ℂ) := ⟨twoDimBracket ω modelParamsI⟩
  let instTA : TernaryAlgebra (Fin 2 → ℂ) := twoDimBracket_ternaryAlgebra ω modelParamsI
  intro hsim
  let I : @TernaryLieIdeal ω (Fin 2 → ℂ) _ _ instT :=
    { toSubmodule := Submodule.span ℂ ({(Pi.single 0 (1 : ℂ) : Fin 2 → ℂ)} : Set (Fin 2 → ℂ))
      br_mem_left' := fun {x} _ y z ↦ by
        have hzero : twoDimBracket ω modelParamsI x y z = 0 := by
          ext m; fin_cases m <;> simp [twoDimBracket_def, twoDimStructConst_def, modelParamsI]
        change twoDimBracket ω modelParamsI x y z ∈ _
        rw [hzero]; exact Submodule.zero_mem _ }
  have htop : I = ⊤ := by
    rcases hsim.2 I with hbot | htop
    · exfalso
      have hx := SetLike.ext_iff.mp hbot (Pi.single 0 1)
      rw [TernaryLieIdeal.mem_bot] at hx
      exact one_ne_zero (congrFun (hx.mp (Submodule.subset_span (Set.mem_singleton _))) 0)
    · exact htop
  have h1mem : (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule := by
    change (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ∈ I
    rw [htop]
    exact TernaryLieIdeal.mem_top
  rw [Submodule.mem_span_singleton] at h1mem
  rcases h1mem with ⟨a, ha⟩
  have h1 := congrFun ha 1
  simp at h1

private theorem isSimple_of_nonzero_ideal_eq_top {ω : ℂ} {𝒯 : Type*} [AddCommGroup 𝒯]
    [Module ℂ 𝒯] [Ternar 𝒯] [TernaryAlgebra 𝒯] (hnt : Nontrivial 𝒯)
    (htop : ∀ I : TernaryLieIdeal ω 𝒯, ∀ v ∈ I.toSubmodule, v ≠ 0 → I = ⊤) :
    IsSimpleTernaryLie ω 𝒯 := by
  refine ⟨hnt, fun I ↦ ?_⟩
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    have hIsub : I.toSubmodule ≠ ⊥ := fun h ↦
      hI (TernaryLieIdeal.ext fun x ↦ by
        change x ∈ I.toSubmodule ↔ x ∈ (⊥ : Submodule ℂ 𝒯)
        rw [h])
    obtain ⟨⟨v, hvI⟩, hvne⟩ := Submodule.nonzero_mem_of_bot_lt (bot_lt_iff_ne_bot.mpr hIsub)
    exact htop I v hvI (fun h ↦ hvne (Subtype.ext h))

private theorem isSimple_twoDim_of_nonzero_ideal_eq_top {ω : ℂ} (c : Fin 4 → ℂ)
    (instT : Ternar (Fin 2 → ℂ)) (hinst : instT = ⟨twoDimBracket ω c⟩)
    (htop : ∀ I : @TernaryLieIdeal ω (Fin 2 → ℂ) _ _ instT,
      ∀ v ∈ I.toSubmodule, v ≠ 0 →
        v = v 0 • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
          v 1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) →
        I = ⊤) :
    @IsSimpleTernaryLie ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩
      (twoDimBracket_ternaryAlgebra ω c) := by
  subst hinst
  refine @isSimple_of_nonzero_ideal_eq_top ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω c⟩
    (twoDimBracket_ternaryAlgebra ω c)
    ⟨Pi.single 0 1, Pi.single 1 1, fun h ↦ one_ne_zero (congrFun h 0)⟩
    fun I v hvI hvne' ↦ ?_
  have hvexp : v = v 0 • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
      v 1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) := by
    ext i; fin_cases i <;> simp
  exact htop I v hvI hvne' hvexp

private theorem twoDimBracket_left_e11 {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (c : Fin 4 → ℂ)
    (v : Fin 2 → ℂ) (hvexp : v = v 0 • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
      v 1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ)) :
    twoDimBracket ω c v (Pi.single 1 1) (Pi.single 1 1) =
      v 0 • twoDimBracket ω c (Pi.single 0 1) (Pi.single 1 1) (Pi.single 1 1) := by
  let instT : Ternar (Fin 2 → ℂ) := ⟨twoDimBracket ω c⟩
  let instTA : TernaryAlgebra (Fin 2 → ℂ) := twoDimBracket_ternaryAlgebra ω c
  let instTL : TernaryLieAlgebra ω (Fin 2 → ℂ) := twoDimLieAlgebra hω c
  change instT.br v _ _ = _
  rw [hvexp, @add_br (Fin 2 → ℂ) _ _ instT instTA,
    @smul_br (Fin 2 → ℂ) _ _ instT instTA, @smul_br (Fin 2 → ℂ) _ _ instT instTA,
    @TernaryLieAlgebra.br_self ω (Fin 2 → ℂ) _ _ instT instTA instTL hω,
    smul_zero, add_zero]
  simp; rfl

private theorem twoDimBracket_left_e00 {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (c : Fin 4 → ℂ)
    (v : Fin 2 → ℂ) (hvexp : v = v 0 • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
      v 1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ)) :
    twoDimBracket ω c v (Pi.single 0 1) (Pi.single 0 1) =
      v 1 • twoDimBracket ω c (Pi.single 1 1) (Pi.single 0 1) (Pi.single 0 1) := by
  let instT : Ternar (Fin 2 → ℂ) := ⟨twoDimBracket ω c⟩
  let instTA : TernaryAlgebra (Fin 2 → ℂ) := twoDimBracket_ternaryAlgebra ω c
  let instTL : TernaryLieAlgebra ω (Fin 2 → ℂ) := twoDimLieAlgebra hω c
  change instT.br v _ _ = _
  rw [hvexp, @add_br (Fin 2 → ℂ) _ _ instT instTA,
    @smul_br (Fin 2 → ℂ) _ _ instT instTA, @smul_br (Fin 2 → ℂ) _ _ instT instTA,
    @TernaryLieAlgebra.br_self ω (Fin 2 → ℂ) _ _ instT instTA instTL hω,
    smul_zero, zero_add]
  simp; rfl

/-- Type II (`modelParamsII = ![0, 1, 1, 0]`, `ℒ₂`) is a simple ternary `ω`-Lie algebra
(`abramov.tex`, line 828). -/
theorem modelII_isSimple {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    @IsSimpleTernaryLie ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω modelParamsII⟩
      (twoDimBracket_ternaryAlgebra ω modelParamsII) := by
  let instT : Ternar (Fin 2 → ℂ) := ⟨twoDimBracket ω modelParamsII⟩
  refine isSimple_twoDim_of_nonzero_ideal_eq_top modelParamsII instT rfl
    fun I v hvI hvne' hvexp ↦ ?_
  have he0_from_1 : (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule →
      (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule := by
    intro h1
    have hbr := @TernaryLieIdeal.br_mem_left ω (Fin 2 → ℂ) _ _ instT I _ h1
      (Pi.single 0 1) (Pi.single 1 1)
    have heq : twoDimBracket ω modelParamsII (Pi.single 1 1) (Pi.single 0 1) (Pi.single 1 1) =
        Pi.single 0 1 := by
      rw [twoDimBracket_e101]; ext i; fin_cases i <;> simp [modelParamsII]
    change twoDimBracket ω modelParamsII _ _ _ ∈ I.toSubmodule at hbr
    rwa [heq] at hbr
  have he1_from_0 : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule →
      (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule := by
    intro h0
    have hbr := @TernaryLieIdeal.br_mem_left ω (Fin 2 → ℂ) _ _ instT I _ h0
      (Pi.single 1 1) (Pi.single 0 1)
    have heq : twoDimBracket ω modelParamsII (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1) =
        Pi.single 1 1 := by
      rw [twoDimBracket_e010]; ext i; fin_cases i <;> simp [modelParamsII]
    change twoDimBracket ω modelParamsII _ _ _ ∈ I.toSubmodule at hbr
    rwa [heq] at hbr
  by_cases hv0 : v 0 ≠ 0
  · have hbr := @TernaryLieIdeal.br_mem_left ω (Fin 2 → ℂ) _ _ instT I _ hvI
      (Pi.single 1 1) (Pi.single 1 1)
    change twoDimBracket ω modelParamsII v (Pi.single 1 1) (Pi.single 1 1) ∈ I.toSubmodule at hbr
    have heq : twoDimBracket ω modelParamsII v (Pi.single 1 1) (Pi.single 1 1) =
        (v 0 * star ω) • Pi.single 0 1 := by
      rw [twoDimBracket_left_e11 hω _ v hvexp, twoDimBracket_e011 hω, smul_smul]
      ext i; fin_cases i <;> simp [modelParamsII]
    rw [heq] at hbr
    have h0 : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule := by
      have hmem := I.toSubmodule.smul_mem (v 0 * star ω)⁻¹ hbr
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hv0 hω.star_ne_zero), one_smul] at hmem
    exact TernaryLieIdeal.ext fun x ↦
      ⟨fun _ ↦ TernaryLieIdeal.mem_top, fun _ ↦ by
        change x ∈ I.toSubmodule; rw [fin2_eq_span_of_mem h0 (he1_from_0 h0)]; trivial⟩
  · push Not at hv0
    have hv1 : v 1 ≠ 0 := by
      intro hv1; apply hvne'; ext i; fin_cases i <;> simp [hv0, hv1]
    have hbr := @TernaryLieIdeal.br_mem_left ω (Fin 2 → ℂ) _ _ instT I _ hvI
      (Pi.single 0 1) (Pi.single 0 1)
    change twoDimBracket ω modelParamsII v (Pi.single 0 1) (Pi.single 0 1) ∈ I.toSubmodule at hbr
    have heq : twoDimBracket ω modelParamsII v (Pi.single 0 1) (Pi.single 0 1) =
        (v 1 * star ω) • Pi.single 1 1 := by
      rw [twoDimBracket_left_e00 hω _ v hvexp, twoDimBracket_e100 hω, smul_smul]
      ext i; fin_cases i <;> simp [modelParamsII]
    rw [heq] at hbr
    have h1 : (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule := by
      have hmem := I.toSubmodule.smul_mem (v 1 * star ω)⁻¹ hbr
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hv1 hω.star_ne_zero), one_smul] at hmem
    exact TernaryLieIdeal.ext fun x ↦
      ⟨fun _ ↦ TernaryLieIdeal.mem_top, fun _ ↦ by
        change x ∈ I.toSubmodule; rw [fin2_eq_span_of_mem (he0_from_1 h1) h1]; trivial⟩

/-- Type III (`modelParamsIII = ![0, 1, 0, 0]`) possesses the proper non-zero ideal `ℂ e₂` and is
therefore not simple (`abramov.tex`, line 828). -/
theorem modelIII_not_isSimple (ω : ℂ) :
    ¬ @IsSimpleTernaryLie ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω modelParamsIII⟩
      (twoDimBracket_ternaryAlgebra ω modelParamsIII) := by
  let instT : Ternar (Fin 2 → ℂ) := ⟨twoDimBracket ω modelParamsIII⟩
  let instTA : TernaryAlgebra (Fin 2 → ℂ) := twoDimBracket_ternaryAlgebra ω modelParamsIII
  intro hsim
  let I : @TernaryLieIdeal ω (Fin 2 → ℂ) _ _ instT :=
    { toSubmodule := Submodule.span ℂ ({(Pi.single 1 (1 : ℂ) : Fin 2 → ℂ)} : Set (Fin 2 → ℂ))
      br_mem_left' := fun {x} hx y z ↦ by
        change x ∈ Submodule.span ℂ _ at hx
        change twoDimBracket ω modelParamsIII x y z ∈ Submodule.span ℂ _
        rw [Submodule.mem_span_singleton] at hx ⊢
        rcases hx with ⟨a, rfl⟩
        refine ⟨a * (y 0 * z 0 * star ω), ?_⟩
        ext m; fin_cases m <;>
          simp [twoDimBracket_def, twoDimStructConst_def, modelParamsIII, Fin.sum_univ_two,
            Pi.single_apply]; ring }
  have htop : I = ⊤ := by
    rcases hsim.2 I with hbot | htop
    · exfalso
      have hx := SetLike.ext_iff.mp hbot (Pi.single 1 1)
      rw [TernaryLieIdeal.mem_bot] at hx
      exact one_ne_zero (congrFun (hx.mp (Submodule.subset_span (Set.mem_singleton _))) 1)
    · exact htop
  have h0mem : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule := by
    change (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ I
    rw [htop]
    exact TernaryLieIdeal.mem_top
  rw [Submodule.mem_span_singleton] at h0mem
  rcases h0mem with ⟨a, ha⟩
  have h0 := congrFun ha 0
  simp at h0

/-- Type IV (`modelParamsIV = ![1, 0, 0, -1]`) is a simple ternary `ω`-Lie algebra (`abramov.tex`,
line 828). -/
theorem modelIV_isSimple {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    @IsSimpleTernaryLie ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω modelParamsIV⟩
      (twoDimBracket_ternaryAlgebra ω modelParamsIV) := by
  let instT : Ternar (Fin 2 → ℂ) := ⟨twoDimBracket ω modelParamsIV⟩
  let instTA : TernaryAlgebra (Fin 2 → ℂ) := twoDimBracket_ternaryAlgebra ω modelParamsIV
  let instTL : TernaryLieAlgebra ω (Fin 2 → ℂ) := twoDimLieAlgebra hω modelParamsIV
  refine isSimple_twoDim_of_nonzero_ideal_eq_top modelParamsIV instT rfl
    fun I v hvI hvne' hvexp ↦ ?_
  have he0_from_1 : (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule →
      (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule := by
    intro h1
    have hbr := @TernaryLieIdeal.br_mem_mid ω (Fin 2 → ℂ) _ _ instT instTA instTL I
      _ h1 (Pi.single 0 1) (Pi.single 0 1)
    have heq : twoDimBracket ω modelParamsIV (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1) =
        Pi.single 0 1 := by
      rw [twoDimBracket_e010]; ext i; fin_cases i <;> simp [modelParamsIV]
    change twoDimBracket ω modelParamsIV _ _ _ ∈ I.toSubmodule at hbr
    rwa [heq] at hbr
  have he1_from_0 : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule →
      (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule := by
    intro h0
    have hbr := @TernaryLieIdeal.br_mem_mid ω (Fin 2 → ℂ) _ _ instT instTA instTL I
      _ h0 (Pi.single 1 1) (Pi.single 1 1)
    have heq : twoDimBracket ω modelParamsIV (Pi.single 1 1) (Pi.single 0 1) (Pi.single 1 1) =
        -(Pi.single 1 1) := by
      rw [twoDimBracket_e101]; ext i; fin_cases i <;> simp [modelParamsIV]
    change twoDimBracket ω modelParamsIV _ _ _ ∈ I.toSubmodule at hbr
    rw [heq] at hbr
    simpa using I.toSubmodule.neg_mem hbr
  by_cases hv0 : v 0 ≠ 0
  · have hbr := @TernaryLieIdeal.br_mem_left ω (Fin 2 → ℂ) _ _ instT I _ hvI
      (Pi.single 1 1) (Pi.single 1 1)
    change twoDimBracket ω modelParamsIV v (Pi.single 1 1) (Pi.single 1 1) ∈ I.toSubmodule at hbr
    have heq : twoDimBracket ω modelParamsIV v (Pi.single 1 1) (Pi.single 1 1) =
        (-(v 0 * star ω)) • Pi.single 1 1 := by
      rw [twoDimBracket_left_e11 hω _ v hvexp, twoDimBracket_e011 hω, smul_smul]
      ext i; fin_cases i <;> simp [modelParamsIV]
    rw [heq] at hbr
    have hne0 : -(v 0 * star ω) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hv0 hω.star_ne_zero)
    have h1 : (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule := by
      have hmem := I.toSubmodule.smul_mem (-(v 0 * star ω))⁻¹ hbr
      rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul] at hmem
    exact TernaryLieIdeal.ext fun x ↦
      ⟨fun _ ↦ TernaryLieIdeal.mem_top, fun _ ↦ by
        change x ∈ I.toSubmodule; rw [fin2_eq_span_of_mem (he0_from_1 h1) h1]; trivial⟩
  · push Not at hv0
    have hv1 : v 1 ≠ 0 := by
      intro hv1; apply hvne'; ext i; fin_cases i <;> simp [hv0, hv1]
    have hbr := @TernaryLieIdeal.br_mem_left ω (Fin 2 → ℂ) _ _ instT I _ hvI
      (Pi.single 0 1) (Pi.single 0 1)
    change twoDimBracket ω modelParamsIV v (Pi.single 0 1) (Pi.single 0 1) ∈ I.toSubmodule at hbr
    have heq : twoDimBracket ω modelParamsIV v (Pi.single 0 1) (Pi.single 0 1) =
        (v 1 * star ω) • Pi.single 0 1 := by
      rw [twoDimBracket_left_e00 hω _ v hvexp, twoDimBracket_e100 hω, smul_smul]
      ext i; fin_cases i <;> simp [modelParamsIV]
    rw [heq] at hbr
    have h0 : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule := by
      have hmem := I.toSubmodule.smul_mem (v 1 * star ω)⁻¹ hbr
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hv1 hω.star_ne_zero), one_smul] at hmem
    exact TernaryLieIdeal.ext fun x ↦
      ⟨fun _ ↦ TernaryLieIdeal.mem_top, fun _ ↦ by
        change x ∈ I.toSubmodule; rw [fin2_eq_span_of_mem h0 (he1_from_0 h0)]; trivial⟩

/-- Every mixed-coset algebra `modelParamsV κ = ![1, 1, κ, -1]` with `κ ≠ -1` (in particular
`κ = 0`) is simple. -/
theorem modelV_isSimple {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) {κ : ℂ} (hκ : κ ≠ -1) :
    @IsSimpleTernaryLie ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω (modelParamsV κ)⟩
      (twoDimBracket_ternaryAlgebra ω (modelParamsV κ)) := by
  let instT : Ternar (Fin 2 → ℂ) := ⟨twoDimBracket ω (modelParamsV κ)⟩
  let instTA : TernaryAlgebra (Fin 2 → ℂ) := twoDimBracket_ternaryAlgebra ω (modelParamsV κ)
  let instTL : TernaryLieAlgebra ω (Fin 2 → ℂ) := twoDimLieAlgebra hω (modelParamsV κ)
  refine isSimple_twoDim_of_nonzero_ideal_eq_top (modelParamsV κ) instT rfl
    fun I v hvI hvne' hvexp ↦ ?_
  have hκ1 : κ + 1 ≠ 0 := by
    intro h; apply hκ; linear_combination h
  have hspan_of_w : (![1, 1] : Fin 2 → ℂ) ∈ I.toSubmodule →
      (![κ, -1] : Fin 2 → ℂ) ∈ I.toSubmodule → I = ⊤ := by
    intro hw1 hw2
    have hcomb : (![1, 1] : Fin 2 → ℂ) + (![κ, -1] : Fin 2 → ℂ) =
        (κ + 1) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) := by
      ext i; fin_cases i <;> simp [add_comm]
    have hsum_mem : (![1, 1] : Fin 2 → ℂ) + (![κ, -1] : Fin 2 → ℂ) ∈ I.toSubmodule :=
      I.toSubmodule.add_mem hw1 hw2
    rw [hcomb] at hsum_mem
    have h0 : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule := by
      have hmem := I.toSubmodule.smul_mem (κ + 1)⁻¹ hsum_mem
      rwa [smul_smul, inv_mul_cancel₀ hκ1, one_smul] at hmem
    have h1 : (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) ∈ I.toSubmodule := by
      have heq : (![1, 1] : Fin 2 → ℂ) - Pi.single 0 1 = Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      rw [← heq]
      exact I.toSubmodule.sub_mem hw1 h0
    exact TernaryLieIdeal.ext fun x ↦
      ⟨fun _ ↦ TernaryLieIdeal.mem_top, fun _ ↦ by
        change x ∈ I.toSubmodule; rw [fin2_eq_span_of_mem h0 h1]; trivial⟩
  by_cases hv0 : v 0 ≠ 0
  · have hbr := @TernaryLieIdeal.br_mem_left ω (Fin 2 → ℂ) _ _ instT I _ hvI
      (Pi.single 1 1) (Pi.single 1 1)
    change twoDimBracket ω (modelParamsV κ) v (Pi.single 1 1) (Pi.single 1 1) ∈
      I.toSubmodule at hbr
    have heq : twoDimBracket ω (modelParamsV κ) v (Pi.single 1 1) (Pi.single 1 1) =
        (v 0 * star ω) • ![κ, -1] := by
      rw [twoDimBracket_left_e11 hω _ v hvexp, twoDimBracket_e011 hω, smul_smul]
      ext i; fin_cases i <;> simp [modelParamsV]
    rw [heq] at hbr
    have hw2 : (![κ, -1] : Fin 2 → ℂ) ∈ I.toSubmodule := by
      have hmem := I.toSubmodule.smul_mem (v 0 * star ω)⁻¹ hbr
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hv0 hω.star_ne_zero), one_smul] at hmem
    have hbr2 := @TernaryLieIdeal.br_mem_mid ω (Fin 2 → ℂ) _ _ instT instTA instTL I
      _ hw2 (Pi.single 0 1) (Pi.single 0 1)
    change twoDimBracket ω (modelParamsV κ) (Pi.single 0 1) (![κ, -1] : Fin 2 → ℂ)
        (Pi.single 0 1) ∈ I.toSubmodule at hbr2
    have heq2 : twoDimBracket ω (modelParamsV κ) (Pi.single 0 1) (![κ, -1] : Fin 2 → ℂ)
        (Pi.single 0 1) = (-(1 : ℂ)) • ![1, 1] := by
      have hw2exp : (![κ, -1] : Fin 2 → ℂ) =
          κ • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) + (-1 : ℂ) • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      change instT.br _ _ _ = _
      rw [hw2exp, @br_add_mid (Fin 2 → ℂ) _ _ instT instTA,
        @br_smul_mid (Fin 2 → ℂ) _ _ instT instTA, @br_smul_mid (Fin 2 → ℂ) _ _ instT instTA,
        @TernaryLieAlgebra.br_self ω (Fin 2 → ℂ) _ _ instT instTA instTL hω,
        smul_zero, zero_add]
      change (-1 : ℂ) • twoDimBracket ω (modelParamsV κ) (Pi.single 0 1) (Pi.single 1 1)
          (Pi.single 0 1) = _
      rw [twoDimBracket_e010]
      rfl
    rw [heq2] at hbr2
    have hw1 : (![1, 1] : Fin 2 → ℂ) ∈ I.toSubmodule := by
      simpa using I.toSubmodule.neg_mem hbr2
    exact hspan_of_w hw1 hw2
  · push Not at hv0
    have hv1 : v 1 ≠ 0 := by
      intro hv1; apply hvne'; ext i; fin_cases i <;> simp [hv0, hv1]
    have hbr := @TernaryLieIdeal.br_mem_left ω (Fin 2 → ℂ) _ _ instT I _ hvI
      (Pi.single 0 1) (Pi.single 0 1)
    change twoDimBracket ω (modelParamsV κ) v (Pi.single 0 1) (Pi.single 0 1) ∈
      I.toSubmodule at hbr
    have heq : twoDimBracket ω (modelParamsV κ) v (Pi.single 0 1) (Pi.single 0 1) =
        (v 1 * star ω) • ![1, 1] := by
      rw [twoDimBracket_left_e00 hω _ v hvexp, twoDimBracket_e100 hω, smul_smul]
      ext i; fin_cases i <;> simp [modelParamsV]
    rw [heq] at hbr
    have hw1 : (![1, 1] : Fin 2 → ℂ) ∈ I.toSubmodule := by
      have hmem := I.toSubmodule.smul_mem (v 1 * star ω)⁻¹ hbr
      rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hv1 hω.star_ne_zero), one_smul] at hmem
    have hbr2 := @TernaryLieIdeal.br_mem_mid ω (Fin 2 → ℂ) _ _ instT instTA instTL I
      _ hw1 (Pi.single 1 1) (Pi.single 1 1)
    change twoDimBracket ω (modelParamsV κ) (Pi.single 1 1) (![1, 1] : Fin 2 → ℂ)
        (Pi.single 1 1) ∈ I.toSubmodule at hbr2
    have heq2 : twoDimBracket ω (modelParamsV κ) (Pi.single 1 1) (![1, 1] : Fin 2 → ℂ)
        (Pi.single 1 1) = ![κ, -1] := by
      have hw1exp : (![1, 1] : Fin 2 → ℂ) =
          (1 : ℂ) • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) + (1 : ℂ) • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      change instT.br _ _ _ = _
      rw [hw1exp, @br_add_mid (Fin 2 → ℂ) _ _ instT instTA,
        @br_smul_mid (Fin 2 → ℂ) _ _ instT instTA, @br_smul_mid (Fin 2 → ℂ) _ _ instT instTA,
        @TernaryLieAlgebra.br_self ω (Fin 2 → ℂ) _ _ instT instTA instTL hω,
        smul_zero, add_zero, one_smul]
      change twoDimBracket ω (modelParamsV κ) (Pi.single 1 1) (Pi.single 0 1) (Pi.single 1 1) = _
      rw [twoDimBracket_e101]
      rfl
    rw [heq2] at hbr2
    exact hspan_of_w hw1 hbr2

end Simplicity

/-! ### 3. Orbit Characterization, Non-Isomorphism, and Complete Classification -/

section Classification

/-- Every isomorphism between two 2-dimensional models `twoDimBracket ω c₁` and
`twoDimBracket ω c₂` arises from a `GL_2(ℂ)` basis-change transformation `gl2TransformParams A`. -/
theorem twoDimBracket_equiv_implies_gl2 {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    {c₁ c₂ : Fin 4 → ℂ}
    (h : Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω c₁⟩ _ _ ⟨twoDimBracket ω c₂⟩)) :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ, A.det ≠ 0 ∧ c₂ = gl2TransformParams A c₁ := by
  rcases h with ⟨e⟩
  let instT1 : Ternar (Fin 2 → ℂ) := ⟨twoDimBracket ω c₁⟩
  let instT2 : Ternar (Fin 2 → ℂ) := ⟨twoDimBracket ω c₂⟩
  let f : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    @TernaryLieEquiv.toLinearEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _ instT1 _ _ instT2 e
  let A : Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦ f (Pi.single j 1) i
  have he_mulVec : ∀ v : Fin 2 → ℂ, f v = A.mulVec v := by
    intro v
    have hv : v = v 0 • (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) +
        v 1 • (Pi.single 1 (1 : ℂ) : Fin 2 → ℂ) := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hA : A.det ≠ 0 := by
    intro hdet
    have hlin : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by simpa [Matrix.det_fin_two] using hdet
    have hv_ker : f ![A 1 1, -A 1 0] = 0 := by
      rw [he_mulVec]
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination hlin
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hw_ker : f ![-A 0 1, A 0 0] = 0 := by
      rw [he_mulVec]
      ext i; fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination hlin
    have hv0 : (![A 1 1, -A 1 0] : Fin 2 → ℂ) = 0 :=
      f.injective (by simpa using hv_ker)
    have hw0 : (![-A 0 1, A 0 0] : Fin 2 → ℂ) = 0 :=
      f.injective (by simpa using hw_ker)
    have h11 : A 1 1 = 0 := congrFun hv0 0
    have h10 : A 1 0 = 0 := neg_eq_zero.mp (congrFun hv0 1)
    have h01 : A 0 1 = 0 := neg_eq_zero.mp (congrFun hw0 0)
    have h00 : A 0 0 = 0 := congrFun hw0 1
    have he0 : f (Pi.single 0 1) = 0 := by
      ext i; fin_cases i <;> simp [A, h00, h10]
    have hsingle0 : (Pi.single 0 (1 : ℂ) : Fin 2 → ℂ) = 0 :=
      f.injective (he0.trans (map_zero f).symm)
    exact one_ne_zero (congrFun hsingle0 0)
  let φ := gl2TransformParams_equiv hω A hA c₁
  let instT1' : Ternar (Fin 2 → ℂ) := ⟨twoDimBracket ω (gl2TransformParams A c₁)⟩
  let g : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    @TernaryLieEquiv.toLinearEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _ instT1 _ _ instT1' φ
  have hg_apply : ∀ w : Fin 2 → ℂ, g w = A.mulVec w := fun _ ↦ rfl
  have hφ_eq : ∀ v : Fin 2 → ℂ, g v = f v := by
    intro v
    rw [he_mulVec, hg_apply]
  have hbr_eq : ∀ x y z : Fin 2 → ℂ,
      twoDimBracket ω c₂ x y z = twoDimBracket ω (gl2TransformParams A c₁) x y z := by
    intro x y z
    obtain ⟨x', rfl⟩ := f.surjective x
    obtain ⟨y', rfl⟩ := f.surjective y
    obtain ⟨z', rfl⟩ := f.surjective z
    have he_br : e (instT1.br x' y' z') = instT2.br (e x') (e y') (e z') :=
      @TernaryLieEquiv.map_br' ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _ instT1 _ _ instT2 e x' y' z'
    have hφ_br : φ (instT1.br x' y' z') = instT1'.br (φ x') (φ y') (φ z') :=
      @TernaryLieEquiv.map_br' ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _ instT1 _ _ instT1' φ x' y' z'
    have he_f : ∀ w : Fin 2 → ℂ, e w = f w := fun _ ↦ rfl
    have hφ_g : ∀ w : Fin 2 → ℂ, φ w = g w := fun _ ↦ rfl
    simp only [he_f, hφ_g] at he_br hφ_br
    change instT2.br (f x') (f y') (f z') = instT1'.br (f x') (f y') (f z')
    rw [← he_br, ← hφ_eq x', ← hφ_eq y', ← hφ_eq z', ← hφ_br, hφ_eq]
  refine ⟨A, hA, ?_⟩
  have h1 := hbr_eq (Pi.single 0 1) (Pi.single 1 1) (Pi.single 0 1)
  have h2 := hbr_eq (Pi.single 1 1) (Pi.single 0 1) (Pi.single 1 1)
  rw [twoDimBracket_e010, twoDimBracket_e010] at h1
  rw [twoDimBracket_e101, twoDimBracket_e101] at h2
  ext i
  fin_cases i
  · exact congrFun h1 0
  · exact congrFun h1 1
  · exact congrFun h2 0
  · exact congrFun h2 1

private theorem vec4_zero (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 0 = a := rfl
private theorem vec4_one (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 1 = b := rfl
private theorem vec4_two (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 2 = c := rfl
private theorem vec4_three (a b c d : ℂ) : (![a, b, c, d] : Fin 4 → ℂ) 3 = d := rfl

private theorem fin4_ext {u v : Fin 4 → ℂ}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  ext i; fin_cases i <;> assumption

/-- Relative `GL_2(ℂ)`-invariant `c 0 * c 3 - c 1 * c 2` on `𝒲` (`abramov.tex`, line 796). -/
def quadInvW (c : Fin 4 → ℂ) : ℂ :=
  c 0 * c 3 - c 1 * c 2

/-- Transformation law `quadInvW (gl2TransformParams A c) = (A.det)⁻² * quadInvW c` on `𝒲`
(`abramov.tex`, line 796). -/
theorem quadInvW_gl2TransformParams (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.det ≠ 0)
    {c : Fin 4 → ℂ} (hc : c ∈ subspaceW) :
    quadInvW (gl2TransformParams A c) = ((A.det) ^ 2)⁻¹ * quadInvW c := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using hA
  have hc03 : c 0 = c 3 := hc
  rw [quadInvW, quadInvW, gl2TransformParams_def]
  simp only [Matrix.det_fin_two, Pi.smul_apply, smul_eq_mul,
    vec4_zero, vec4_one, vec4_two, vec4_three, hc03]
  field_simp [hd]
  ring

private theorem not_equiv_of_ne_W {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    {cW cNotW : Fin 4 → ℂ} (hW : cW ∈ subspaceW) (hNotW : cNotW ∉ subspaceW) :
    ¬ Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω cW⟩ _ _ ⟨twoDimBracket ω cNotW⟩) := by
  intro h
  rcases twoDimBracket_equiv_implies_gl2 hω h with ⟨A, _, rfl⟩
  exact hNotW (gl2TransformParams_mem_W A hW)

/-- Types I and II are not isomorphic (`abramov.tex`, line 757). -/
theorem model_not_equiv_I_II {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    ¬ Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω modelParamsI⟩ _ _ ⟨twoDimBracket ω modelParamsII⟩) := by
  intro h
  rcases twoDimBracket_equiv_implies_gl2 hω h with ⟨A, _, hc⟩
  have h1 := congrFun hc 1
  simp [modelParamsI, modelParamsII, gl2TransformParams_def] at h1

/-- Types I and III are not isomorphic (`abramov.tex`, line 757). -/
theorem model_not_equiv_I_III {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    ¬ Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω modelParamsI⟩ _ _ ⟨twoDimBracket ω modelParamsIII⟩) := by
  intro h
  rcases twoDimBracket_equiv_implies_gl2 hω h with ⟨A, _, hc⟩
  have h1 := congrFun hc 1
  simp [modelParamsI, modelParamsIII, gl2TransformParams_def] at h1

/-- Types I and IV are not isomorphic (`abramov.tex`, line 761). -/
theorem model_not_equiv_I_IV {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    ¬ Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω modelParamsI⟩ _ _ ⟨twoDimBracket ω modelParamsIV⟩) :=
  not_equiv_of_ne_W hω rfl (by simp [subspaceW_iff, modelParamsIV]; norm_num)

/-- Types II and III are not isomorphic (`abramov.tex`, lines 778–803). -/
theorem model_not_equiv_II_III {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    ¬ Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω modelParamsII⟩ _ _ ⟨twoDimBracket ω modelParamsIII⟩) := by
  intro h
  rcases twoDimBracket_equiv_implies_gl2 hω h with ⟨A, hA, hc⟩
  have hinv := congrArg quadInvW hc
  rw [quadInvW_gl2TransformParams A hA rfl] at hinv
  have hII : quadInvW modelParamsII = -1 := by simp [quadInvW, modelParamsII]
  have hIII : quadInvW modelParamsIII = 0 := by simp [quadInvW, modelParamsIII]
  rw [hII, hIII] at hinv
  have hd2 : ((A.det) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hA)
  exact hd2 (by linear_combination hinv)

/-- Types II and IV are not isomorphic (`abramov.tex`, line 821). -/
theorem model_not_equiv_II_IV {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    ¬ Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω modelParamsII⟩ _ _ ⟨twoDimBracket ω modelParamsIV⟩) :=
  not_equiv_of_ne_W hω rfl (by simp [subspaceW_iff, modelParamsIV]; norm_num)

/-- Types III and IV are not isomorphic (`abramov.tex`, line 821). -/
theorem model_not_equiv_III_IV {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    ¬ Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω modelParamsIII⟩ _ _ ⟨twoDimBracket ω modelParamsIV⟩) :=
  not_equiv_of_ne_W hω rfl (by simp [subspaceW_iff, modelParamsIV]; norm_num)

private theorem complex_exists_sqrt (z : ℂ) : ∃ s : ℂ, s * s = z := by
  let r : ℝ := Real.sqrt (z.re ^ 2 + z.im ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = z.re ^ 2 + z.im ^ 2 := Real.sq_sqrt (by positivity)
  have hx_le : |z.re| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z.im])
  have hrx_nonneg : 0 ≤ (r + z.re) / 2 := by
    linarith [(abs_le.mp hx_le).1]
  have hry_nonneg : 0 ≤ (r - z.re) / 2 := by
    linarith [(abs_le.mp hx_le).2]
  let u : ℝ := Real.sqrt ((r + z.re) / 2)
  let v0 : ℝ := Real.sqrt ((r - z.re) / 2)
  have hu_nonneg : 0 ≤ u := Real.sqrt_nonneg _
  have hv0_nonneg : 0 ≤ v0 := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = (r + z.re) / 2 := Real.sq_sqrt hrx_nonneg
  have hv0_sq : v0 ^ 2 = (r - z.re) / 2 := Real.sq_sqrt hry_nonneg
  have huv_sq : (2 * u * v0) ^ 2 = z.im ^ 2 := by
    calc (2 * u * v0) ^ 2 = 4 * u ^ 2 * v0 ^ 2 := by ring
      _ = 4 * ((r + z.re) / 2) * ((r - z.re) / 2) := by rw [hu_sq, hv0_sq]
      _ = r ^ 2 - z.re ^ 2 := by ring
      _ = z.im ^ 2 := by linarith
  by_cases him : 0 ≤ z.im
  · refine ⟨⟨u, v0⟩, ?_⟩
    have huv : 2 * u * v0 = z.im := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp huv_sq with h | h
      · exact h
      · have hnonneg : 0 ≤ 2 * u * v0 := by positivity
        linarith
    apply Complex.ext
    · simp only [Complex.mul_re]
      calc u * u - v0 * v0 = u ^ 2 - v0 ^ 2 := by ring
        _ = (r + z.re) / 2 - (r - z.re) / 2 := by rw [hu_sq, hv0_sq]
        _ = z.re := by ring
    · simp only [Complex.mul_im]
      calc u * v0 + v0 * u = 2 * u * v0 := by ring
        _ = z.im := huv
  · push Not at him
    refine ⟨⟨u, -v0⟩, ?_⟩
    have huv : 2 * u * v0 = -z.im := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp huv_sq with h | h
      · have hnonneg : 0 ≤ 2 * u * v0 := by positivity
        linarith
      · exact h
    apply Complex.ext
    · simp only [Complex.mul_re]
      calc u * u - (-v0) * (-v0) = u ^ 2 - v0 ^ 2 := by ring
        _ = (r + z.re) / 2 - (r - z.re) / 2 := by rw [hu_sq, hv0_sq]
        _ = z.re := by ring
    · simp only [Complex.mul_im]
      calc u * (-v0) + (-v0) * u = -(2 * u * v0) := by ring
        _ = z.im := by linarith

private def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; c, d]
private theorem mat2_00 (a b c d : ℂ) : mat2 a b c d 0 0 = a := rfl
private theorem mat2_01 (a b c d : ℂ) : mat2 a b c d 0 1 = b := rfl
private theorem mat2_10 (a b c d : ℂ) : mat2 a b c d 1 0 = c := rfl
private theorem mat2_11 (a b c d : ℂ) : mat2 a b c d 1 1 = d := rfl

private theorem orbit_W_det_eq_zero {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) {c : Fin 4 → ℂ}
    (hcW : c ∈ subspaceW) (hc0 : c ≠ 0) (hdet : c 0 ^ 2 = c 1 * c 2) :
    Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω modelParamsIII⟩ _ _ ⟨twoDimBracket ω c⟩) := by
  have hc03 : c 0 = c 3 := hcW
  by_cases hb : c 1 ≠ 0
  · obtain ⟨sb, hsb⟩ := complex_exists_sqrt (c 1)
    obtain ⟨sc, hsc⟩ := complex_exists_sqrt (c 2)
    have hsb_sq : sb ^ 2 = c 1 := by simpa [sq] using hsb
    have hsc_sq : sc ^ 2 = c 2 := by simpa [sq] using hsc
    have hsb_ne : sb ≠ 0 := fun h ↦ hb (by rw [← hsb, h, mul_zero])
    have hprod_sq : (sb * sc) ^ 2 = (c 0) ^ 2 := by
      calc (sb * sc) ^ 2 = sb ^ 2 * sc ^ 2 := by ring
        _ = c 1 * c 2 := by rw [hsb_sq, hsc_sq]
        _ = (c 0) ^ 2 := hdet.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hprod_sq with hp | hp
    · let A : Matrix (Fin 2) (Fin 2) ℂ := mat2 sb⁻¹ (sc * sb⁻¹) 0 1
      have hA : A.det ≠ 0 := by
        simp [A, Matrix.det_fin_two, mat2_00, mat2_01, mat2_10, mat2_11, hsb_ne]
      have htr : gl2TransformParams A modelParamsIII = c := by
        refine fin4_ext ?_ ?_ ?_ ?_
        · simp [gl2TransformParams_def, modelParamsIII, A, Matrix.det_fin_two,
            mat2_00, mat2_01, mat2_10, mat2_11]
          field_simp [hsb_ne]
          exact hp
        · simp [gl2TransformParams_def, modelParamsIII, A, Matrix.det_fin_two,
            mat2_00, mat2_01, mat2_10, mat2_11]
          field_simp [hsb_ne]
          exact hsb_sq
        · simp [gl2TransformParams_def, modelParamsIII, A, Matrix.det_fin_two,
            mat2_00, mat2_01, mat2_10, mat2_11]
          field_simp [hsb_ne]
          exact hsc_sq
        · simp [gl2TransformParams_def, modelParamsIII, A, Matrix.det_fin_two,
            mat2_00, mat2_01, mat2_10, mat2_11]
          field_simp [hsb_ne]
          exact hp.trans hc03
      exact ⟨htr ▸ gl2TransformParams_equiv hω A hA modelParamsIII⟩
    · let A : Matrix (Fin 2) (Fin 2) ℂ := mat2 sb⁻¹ ((-sc) * sb⁻¹) 0 1
      have hA : A.det ≠ 0 := by
        simp [A, Matrix.det_fin_two, mat2_00, mat2_01, mat2_10, mat2_11, hsb_ne]
      have htr : gl2TransformParams A modelParamsIII = c := by
        refine fin4_ext ?_ ?_ ?_ ?_
        · simp [gl2TransformParams_def, modelParamsIII, A, Matrix.det_fin_two,
            mat2_00, mat2_01, mat2_10, mat2_11]
          field_simp [hsb_ne]
          linear_combination -hp
        · simp [gl2TransformParams_def, modelParamsIII, A, Matrix.det_fin_two,
            mat2_00, mat2_01, mat2_10, mat2_11]
          field_simp [hsb_ne]
          exact hsb_sq
        · simp [gl2TransformParams_def, modelParamsIII, A, Matrix.det_fin_two,
            mat2_00, mat2_01, mat2_10, mat2_11]
          field_simp [hsb_ne]
          exact hsc_sq
        · simp [gl2TransformParams_def, modelParamsIII, A, Matrix.det_fin_two,
            mat2_00, mat2_01, mat2_10, mat2_11]
          field_simp [hsb_ne]
          rw [← hc03]
          linear_combination -hp
      exact ⟨htr ▸ gl2TransformParams_equiv hω A hA modelParamsIII⟩
  · push Not at hb
    have ha0 : c 0 = 0 := by
      have hsq0 : c 0 ^ 2 = 0 := by rw [hdet, hb, zero_mul]
      exact sq_eq_zero_iff.mp hsq0
    have hc2_ne : c 2 ≠ 0 := by
      intro hc2
      apply hc0
      ext i; fin_cases i <;> simp [ha0, hb, hc2, ← hc03]
    obtain ⟨sc, hsc⟩ := complex_exists_sqrt (c 2)
    have hsc_sq : sc ^ 2 = c 2 := by simpa [sq] using hsc
    have hsc_ne : sc ≠ 0 := fun h ↦ hc2_ne (by rw [← hsc, h, mul_zero])
    let A : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 1 sc⁻¹ 0
    have hA : A.det ≠ 0 := by
      simp [A, Matrix.det_fin_two, mat2_00, mat2_01, mat2_10, mat2_11, hsc_ne]
    have htr : gl2TransformParams A modelParamsIII = c := by
      refine fin4_ext ?_ ?_ ?_ ?_
      · simp [gl2TransformParams_def, modelParamsIII, A, Matrix.det_fin_two,
          mat2_00, mat2_01, mat2_10, mat2_11, ha0]
      · simp [gl2TransformParams_def, modelParamsIII, A, Matrix.det_fin_two,
          mat2_00, mat2_01, mat2_10, mat2_11, hb]
      · simp [gl2TransformParams_def, modelParamsIII, A, Matrix.det_fin_two,
          mat2_00, mat2_01, mat2_10, mat2_11]
        field_simp [hsc_ne]
        exact hsc_sq
      · simp [gl2TransformParams_def, modelParamsIII, A, Matrix.det_fin_two,
          mat2_00, mat2_01, mat2_10, mat2_11, ← hc03, ha0]
    exact ⟨htr ▸ gl2TransformParams_equiv hω A hA modelParamsIII⟩

private theorem orbit_W_det_ne_zero {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) {c : Fin 4 → ℂ}
    (hcW : c ∈ subspaceW) (hdet : c 0 ^ 2 ≠ c 1 * c 2) :
    Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω modelParamsII⟩ _ _ ⟨twoDimBracket ω c⟩) := by
  have hc03 : c 0 = c 3 := hcW
  have hdiff : c 0 ^ 2 - c 1 * c 2 ≠ 0 := sub_ne_zero.mpr hdet
  by_cases hb : c 1 ≠ 0
  · obtain ⟨sb, hsb⟩ := complex_exists_sqrt (c 1)
    have hsb_sq : sb ^ 2 = c 1 := by simpa [sq] using hsb
    have hsb_ne : sb ≠ 0 := fun h ↦ hb (by rw [← hsb, h, mul_zero])
    obtain ⟨sr, hsr⟩ := complex_exists_sqrt (c 1 * c 2 - c 0 ^ 2)
    have hsr_sq : sr ^ 2 = c 1 * c 2 - c 0 ^ 2 := by simpa [sq] using hsr
    have hsr_ne : sr ≠ 0 := by
      intro h
      apply hdiff
      have h0 : c 1 * c 2 - c 0 ^ 2 = 0 := by rw [← hsr, h, mul_zero]
      linear_combination -h0
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      mat2 (c 0 / (sb * sr)) sb⁻¹ (sb / sr) 0
    have hA : A.det ≠ 0 := by
      have hd : A.det = -sr⁻¹ := by
        simp [A, Matrix.det_fin_two, mat2_00, mat2_01, mat2_10, mat2_11]
        field_simp [hsb_ne, hsr_ne]
      rw [hd]
      exact neg_ne_zero.mpr (inv_ne_zero hsr_ne)
    have htr : gl2TransformParams A modelParamsII = c := by
      refine fin4_ext ?_ ?_ ?_ ?_
      · simp [gl2TransformParams_def, modelParamsII, A, Matrix.det_fin_two,
          mat2_00, mat2_01, mat2_10, mat2_11]
        field_simp [hsb_ne, hsr_ne]
      · simp [gl2TransformParams_def, modelParamsII, A, Matrix.det_fin_two,
          mat2_00, mat2_01, mat2_10, mat2_11]
        field_simp [hsb_ne, hsr_ne]
        exact hsb_sq
      · simp [gl2TransformParams_def, modelParamsII, A, Matrix.det_fin_two,
          mat2_00, mat2_01, mat2_10, mat2_11]
        field_simp [hsb_ne, hsr_ne]
        rw [hsr_sq, hsb_sq]; ring
      · simp [gl2TransformParams_def, modelParamsII, A, Matrix.det_fin_two,
          mat2_00, mat2_01, mat2_10, mat2_11]
        field_simp [hsb_ne, hsr_ne]
        exact hc03
    exact ⟨htr ▸ gl2TransformParams_equiv hω A hA modelParamsII⟩
  · push Not at hb
    have ha_ne : c 0 ≠ 0 := by
      intro ha
      apply hdiff
      rw [ha, hb]; ring
    let u : ℂ := -1 / c 0
    let v : ℂ := c 2 / c 0
    let p : ℂ := (u + v) / 2
    let q : ℂ := -(u - v) * Complex.I / 2
    let A : Matrix (Fin 2) (Fin 2) ℂ := mat2 p q 1 Complex.I
    have hdetA : A.det = -Complex.I / c 0 := by
      simp only [A, Matrix.det_fin_two, mat2_00, mat2_01, mat2_10, mat2_11, p, q, u, v]
      field_simp [ha_ne]
      ring
    have hA : A.det ≠ 0 := by
      rw [hdetA]
      exact div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ha_ne
    have htr : gl2TransformParams A modelParamsII = c := by
      refine fin4_ext ?_ ?_ ?_ ?_
      · rw [gl2TransformParams_def, hdetA]
        simp [modelParamsII, mat2_00, mat2_01, mat2_10, mat2_11, A, p, q, u, v]
        field_simp [ha_ne, Complex.I_ne_zero]
        rw [Complex.I_sq]; ring
      · rw [gl2TransformParams_def, hdetA]
        simp [modelParamsII, mat2_00, mat2_01, mat2_10, mat2_11, A, hb]
      · rw [gl2TransformParams_def, hdetA]
        simp [modelParamsII, mat2_00, mat2_01, mat2_10, mat2_11, A, p, q, u, v]
        field_simp [ha_ne, Complex.I_ne_zero]
        rw [Complex.I_sq]; ring
      · rw [gl2TransformParams_def, hdetA]
        simp [modelParamsII, mat2_00, mat2_01, mat2_10, mat2_11, A, p, q, u, v, ← hc03]
        field_simp [ha_ne, Complex.I_ne_zero]
        rw [Complex.I_sq]; ring
    exact ⟨htr ▸ gl2TransformParams_equiv hω A hA modelParamsII⟩

private theorem orbit_V_nonzero {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) {c : Fin 4 → ℂ}
    (hcV : c ∈ subspaceV) (hc0 : c ≠ 0) :
    Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω modelParamsIV⟩ _ _ ⟨twoDimBracket ω c⟩) := by
  rw [subspaceV_def, Submodule.mem_span_singleton] at hcV
  rcases hcV with ⟨t, rfl⟩
  have ht : t ≠ 0 := fun h ↦ hc0 (by simp [h])
  let A : Matrix (Fin 2) (Fin 2) ℂ := mat2 t⁻¹ 0 0 1
  have hA : A.det ≠ 0 := by
    simp [A, Matrix.det_fin_two, mat2_00, mat2_01, mat2_10, mat2_11, ht]
  have htr : gl2TransformParams A modelParamsIV = t • (![1, 0, 0, -1] : Fin 4 → ℂ) := by
    change gl2TransformParams A ![1, 0, 0, -1] = _
    rw [gl2TransformParams_V_vec A hA]
    have hd : (A.det)⁻¹ = t := by
      simp [A, Matrix.det_fin_two, mat2_00, mat2_01, mat2_10, mat2_11]
    rw [hd]
  exact ⟨htr ▸ gl2TransformParams_equiv hω A hA modelParamsIV⟩

/-- **Restricted 4-type classification on `𝒲 ∪ 𝒱` (`abramov.tex`, lines 615–638 & 757–827,
Eqs. (49)–(53))**: every 2-dimensional ternary `ω`-Lie algebra whose parameter vector lies in the
union of the two invariant subspaces `𝒲 ∪ 𝒱` is isomorphic to exactly one of Types I, II, III, or
IV. -/
theorem classification_2d_on_W_union_V {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) {c : Fin 4 → ℂ}
    (hc : c ∈ subspaceW ∨ c ∈ subspaceV) :
    Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω modelParamsI⟩ _ _ ⟨twoDimBracket ω c⟩) ∨
    Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω modelParamsII⟩ _ _ ⟨twoDimBracket ω c⟩) ∨
    Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω modelParamsIII⟩ _ _ ⟨twoDimBracket ω c⟩) ∨
    Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω modelParamsIV⟩ _ _ ⟨twoDimBracket ω c⟩) := by
  by_cases hc0 : c = 0
  · left; subst hc0
    exact ⟨@TernaryLieEquiv.refl ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω modelParamsI⟩⟩
  · rcases hc with hcW | hcV
    · by_cases hdet : c 0 ^ 2 = c 1 * c 2
      · right; right; left; exact orbit_W_det_eq_zero hω hcW hc0 hdet
      · right; left; exact orbit_W_det_ne_zero hω hcW hdet
    · right; right; right; exact orbit_V_nonzero hω hcV hc0

/-- **Counterexample to Theorem 2 (`\label{theorem classification}`, `abramov.tex`,
lines 615–638)**: the mixed-coset algebra `twoDimBracket ω (modelParamsV 0)` with structure
constants `(1, 1, 0, -1) = (0, 1, 0, 0) + (1, 0, 0, -1) ∈ (𝒲 \ {0}) + (𝒱 \ {0})` is a genuine
simple 2-dimensional ternary `ω`-Lie algebra (`modelV_isSimple`) that is not isomorphic to any of
the four types I–IV in Theorem 2. -/
theorem modelV_zero_not_equiv_I_II_III_IV {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) :
    ¬ Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
        ⟨twoDimBracket ω modelParamsI⟩ _ _ ⟨twoDimBracket ω (modelParamsV 0)⟩) ∧
    ¬ Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
        ⟨twoDimBracket ω modelParamsII⟩ _ _ ⟨twoDimBracket ω (modelParamsV 0)⟩) ∧
    ¬ Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
        ⟨twoDimBracket ω modelParamsIII⟩ _ _ ⟨twoDimBracket ω (modelParamsV 0)⟩) ∧
    ¬ Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
        ⟨twoDimBracket ω modelParamsIV⟩ _ _ ⟨twoDimBracket ω (modelParamsV 0)⟩) := by
  have hnotW : modelParamsV 0 ∉ subspaceW := by
    simp [subspaceW_iff, modelParamsV]; norm_num
  refine ⟨?_, not_equiv_of_ne_W hω rfl hnotW, not_equiv_of_ne_W hω rfl hnotW, ?_⟩
  · intro h
    rcases twoDimBracket_equiv_implies_gl2 hω h with ⟨A, _, hc⟩
    have h0 := congrFun hc 0
    simp [modelParamsI, modelParamsV, gl2TransformParams_def] at h0
  · intro h
    rcases twoDimBracket_equiv_implies_gl2 hω h with ⟨A, hA, hc⟩
    have hV : modelParamsIV = (![1, 0, 0, -1] : Fin 4 → ℂ) := rfl
    rw [hV, gl2TransformParams_V_vec A hA] at hc
    have h1 := congrFun hc 1
    simp [modelParamsV] at h1

/-- Two mixed-coset models `modelParamsV κ₁` and `modelParamsV κ₂` are isomorphic if and only if
`κ₁ = κ₂`. -/
theorem modelV_equiv_iff {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) (κ₁ κ₂ : ℂ) :
    Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω (modelParamsV κ₁)⟩ _ _ ⟨twoDimBracket ω (modelParamsV κ₂)⟩) ↔
    κ₁ = κ₂ := by
  constructor
  · intro h
    rcases twoDimBracket_equiv_implies_gl2 hω h with ⟨A, hA, hc⟩
    have hdiff : modelParamsV κ₁ 0 ≠ modelParamsV κ₁ 3 := by
      simp [modelParamsV]; norm_num
    have hinv := congrArg discriminantRatio hc
    rw [discriminantRatio_gl2TransformParams A hA hdiff] at hinv
    have hr1 : discriminantRatio (modelParamsV κ₁) = -κ₁ := by
      simp [discriminantRatio_def, modelParamsV]; ring
    have hr2 : discriminantRatio (modelParamsV κ₂) = -κ₂ := by
      simp [discriminantRatio_def, modelParamsV]; ring
    rw [hr1, hr2] at hinv
    linear_combination hinv
  · rintro rfl
    exact ⟨@TernaryLieEquiv.refl ω (Fin 2 → ℂ) _ _ ⟨twoDimBracket ω (modelParamsV κ₁)⟩⟩

private def symmBracket {ω : ℂ} {c₁ c₂ : Fin 4 → ℂ}
    (e : @TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω c₁⟩ _ _ ⟨twoDimBracket ω c₂⟩) :
    @TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω c₂⟩ _ _ ⟨twoDimBracket ω c₁⟩ :=
  @TernaryLieEquiv.symm ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
    ⟨twoDimBracket ω c₁⟩ _ _ ⟨twoDimBracket ω c₂⟩ e

private def symmBracketF {ω : ℂ} {ℱ : Type*} [AddCommGroup ℱ] [Module ℂ ℱ] [Ternar ℱ]
    {c : Fin 4 → ℂ}
    (e : @TernaryLieEquiv ω ℱ (Fin 2 → ℂ) _ _ ‹Ternar ℱ› _ _ ⟨twoDimBracket ω c⟩) :
    @TernaryLieEquiv ω (Fin 2 → ℂ) ℱ _ _ ⟨twoDimBracket ω c⟩ _ _ ‹Ternar ℱ› :=
  @TernaryLieEquiv.symm ω ℱ (Fin 2 → ℂ) _ _ ‹Ternar ℱ› _ _ ⟨twoDimBracket ω c⟩ e

private def transBracket {ω : ℂ} {c₁ c₂ c₃ : Fin 4 → ℂ}
    (e₁ : @TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω c₁⟩ _ _ ⟨twoDimBracket ω c₂⟩)
    (e₂ : @TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω c₂⟩ _ _ ⟨twoDimBracket ω c₃⟩) :
    @TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω c₁⟩ _ _ ⟨twoDimBracket ω c₃⟩ :=
  @TernaryLieEquiv.trans ω (Fin 2 → ℂ) (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
    ⟨twoDimBracket ω c₁⟩ _ _ ⟨twoDimBracket ω c₂⟩ _ _ ⟨twoDimBracket ω c₃⟩ e₁ e₂

private def transBracketF {ω : ℂ} {ℱ : Type*} [AddCommGroup ℱ] [Module ℂ ℱ] [Ternar ℱ]
    {c₁ c₂ : Fin 4 → ℂ}
    (e₁ : @TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω c₁⟩ _ _ ⟨twoDimBracket ω c₂⟩)
    (e₂ : @TernaryLieEquiv ω (Fin 2 → ℂ) ℱ _ _ ⟨twoDimBracket ω c₂⟩ _ _ ‹Ternar ℱ›) :
    @TernaryLieEquiv ω (Fin 2 → ℂ) ℱ _ _ ⟨twoDimBracket ω c₁⟩ _ _ ‹Ternar ℱ› :=
  @TernaryLieEquiv.trans ω (Fin 2 → ℂ) (Fin 2 → ℂ) ℱ _ _
    ⟨twoDimBracket ω c₁⟩ _ _ ⟨twoDimBracket ω c₂⟩ _ _ ‹Ternar ℱ› e₁ e₂

private theorem orbit_outside_W_union_V_of_c1_ne_zero {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    {c : Fin 4 → ℂ} (hcW : c ∉ subspaceW) (hc1 : c 1 ≠ 0) :
    ∃ κ : ℂ, Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω (modelParamsV κ)⟩ _ _ ⟨twoDimBracket ω c⟩) := by
  have hdiff : c 0 - c 3 ≠ 0 := sub_ne_zero.mpr hcW
  obtain ⟨s1, hs1⟩ := complex_exists_sqrt (c 1)
  have hs1_sq : s1 ^ 2 = c 1 := by simpa [sq] using hs1
  have hs1_ne : s1 ≠ 0 := fun h ↦ hc1 (by rw [← hs1, h, mul_zero])
  let d : ℂ := 2 / (c 0 - c 3)
  have hd_ne : d ≠ 0 := div_ne_zero (by norm_num) hdiff
  let κ : ℂ := (4 * c 1 * c 2 - (c 0 + c 3) ^ 2) / (c 0 - c 3) ^ 2
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    mat2 s1⁻¹ ((c 0 + c 3) * d / (2 * s1)) 0 (d * s1)
  have hA : A.det ≠ 0 := by
    have hd : A.det = d := by
      simp [A, Matrix.det_fin_two, mat2_00, mat2_01, mat2_10, mat2_11]
      field_simp [hs1_ne]
    rw [hd]; exact hd_ne
  have htr : gl2TransformParams A (modelParamsV κ) = c := by
    refine fin4_ext ?_ ?_ ?_ ?_
    · simp [gl2TransformParams_def, modelParamsV, A, Matrix.det_fin_two,
        mat2_00, mat2_01, mat2_10, mat2_11, d, κ]
      field_simp [hdiff, hs1_ne]
      ring
    · simp [gl2TransformParams_def, modelParamsV, A, Matrix.det_fin_two,
        mat2_00, mat2_01, mat2_10, mat2_11, d, κ]
      field_simp [hdiff, hs1_ne]
      rw [hs1_sq]
    · simp [gl2TransformParams_def, modelParamsV, A, Matrix.det_fin_two,
        mat2_00, mat2_01, mat2_10, mat2_11, d, κ]
      field_simp [hdiff, hs1_ne]
      rw [hs1_sq]; ring
    · simp [gl2TransformParams_def, modelParamsV, A, Matrix.det_fin_two,
        mat2_00, mat2_01, mat2_10, mat2_11, d, κ]
      field_simp [hdiff, hs1_ne]
      ring
  exact ⟨κ, ⟨htr ▸ gl2TransformParams_equiv hω A hA (modelParamsV κ)⟩⟩

private theorem orbit_outside_W_union_V {ω : ℂ} (hω : IsPrimitiveCubeRoot ω) {c : Fin 4 → ℂ}
    (hcW : c ∉ subspaceW) (hcV : c ∉ subspaceV) :
    ∃ κ : ℂ, Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) (Fin 2 → ℂ) _ _
      ⟨twoDimBracket ω (modelParamsV κ)⟩ _ _ ⟨twoDimBracket ω c⟩) := by
  by_cases hc1 : c 1 ≠ 0
  · exact orbit_outside_W_union_V_of_c1_ne_zero hω hcW hc1
  · push Not at hc1
    by_cases hc2 : c 2 ≠ 0
    · let J : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 1 1 0
      have hJ : J.det ≠ 0 := by
        simp [J, Matrix.det_fin_two, mat2_00, mat2_01, mat2_10, mat2_11]
      let c' := gl2TransformParams J c
      have hc'W : c' ∉ subspaceW := fun h ↦ hcW (by
        have h03 : c' 0 = c' 3 := h
        simp [c', gl2TransformParams_def, J, Matrix.det_fin_two,
          mat2_00, mat2_01, mat2_10, mat2_11] at h03
        exact h03.symm)
      have hc'1 : c' 1 ≠ 0 := by
        have h1 : c' 1 = c 2 := by
          simp [c', gl2TransformParams_def, J, Matrix.det_fin_two,
            mat2_00, mat2_01, mat2_10, mat2_11]
        rwa [h1]
      rcases orbit_outside_W_union_V_of_c1_ne_zero hω hc'W hc'1 with ⟨κ, ⟨e⟩⟩
      exact ⟨κ, ⟨transBracket e (symmBracket (gl2TransformParams_equiv hω J hJ c))⟩⟩
    · push Not at hc2
      have hsum : c 0 + c 3 ≠ 0 := by
        intro h03
        apply hcV
        rw [subspaceV_def, Submodule.mem_span_singleton]
        refine ⟨c 0, ?_⟩
        ext i; fin_cases i
        · simp
        · simp [hc1]
        · simp [hc2]
        · simp only [Fin.isValue, Fin.reduceFinMk, Pi.smul_apply, Matrix.cons_val,
            smul_eq_mul, mul_neg, mul_one]
          exact (eq_neg_of_add_eq_zero_right h03).symm
      let S : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 1 0 1
      have hS : S.det ≠ 0 := by
        simp [S, Matrix.det_fin_two, mat2_00, mat2_01, mat2_10, mat2_11]
      let c' := gl2TransformParams S c
      have hc'W : c' ∉ subspaceW := fun h ↦ hcW (by
        have h03 : c' 0 = c' 3 := h
        have h03' : c 0 = c 3 := by
          simpa [c', gl2TransformParams_def, S, Matrix.det_fin_two,
            mat2_00, mat2_01, mat2_10, mat2_11, hc1] using h03
        exact h03')
      have hc'2 : c' 2 ≠ 0 := by
        have h2 : c' 2 = c 0 + c 3 := by
          simp [c', gl2TransformParams_def, S, Matrix.det_fin_two,
            mat2_00, mat2_01, mat2_10, mat2_11, hc1, hc2]
        rwa [h2]
      let J : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 1 1 0
      have hJ : J.det ≠ 0 := by
        simp [J, Matrix.det_fin_two, mat2_00, mat2_01, mat2_10, mat2_11]
      let c'' := gl2TransformParams J c'
      have hc''W : c'' ∉ subspaceW := fun h ↦ hc'W (by
        have h03 : c'' 0 = c'' 3 := h
        have h03' : c' 3 = c' 0 := by
          simpa [c'', gl2TransformParams_def, J, Matrix.det_fin_two,
            mat2_00, mat2_01, mat2_10, mat2_11] using h03
        exact h03'.symm)
      have hc''1 : c'' 1 ≠ 0 := by
        have h1 : c'' 1 = c' 2 := by
          simp [c'', gl2TransformParams_def, J, Matrix.det_fin_two,
            mat2_00, mat2_01, mat2_10, mat2_11]
        rwa [h1]
      rcases orbit_outside_W_union_V_of_c1_ne_zero hω hc''W hc''1 with ⟨κ, ⟨e⟩⟩
      exact ⟨κ, ⟨transBracket e (transBracket
        (symmBracket (gl2TransformParams_equiv hω J hJ c'))
        (symmBracket (gl2TransformParams_equiv hω S hS c)))⟩⟩

/-- **Complete classification of 2-dimensional ternary `ω`-Lie algebras over `ℂ`**: every
2-dimensional ternary `ω`-Lie algebra `(ℱ, br)` is isomorphic to one of the four canonical
models I, II, III, IV in `𝒲 ∪ 𝒱` or to a unique member `modelParamsV κ` (`κ ∈ ℂ`) of the
mixed-coset family V in `ℂ^4 \ (𝒲 ∪ 𝒱)`. -/
theorem classification_2d_complete {ω : ℂ} (hω : IsPrimitiveCubeRoot ω)
    {ℱ : Type*} [AddCommGroup ℱ] [Module ℂ ℱ] [Ternar ℱ] [TernaryAlgebra ℱ]
    [TernaryLieAlgebra ω ℱ] (hdim : Module.finrank ℂ ℱ = 2) :
    Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) ℱ _ _
      ⟨twoDimBracket ω modelParamsI⟩ _ _ ‹Ternar ℱ›) ∨
    Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) ℱ _ _
      ⟨twoDimBracket ω modelParamsII⟩ _ _ ‹Ternar ℱ›) ∨
    Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) ℱ _ _
      ⟨twoDimBracket ω modelParamsIII⟩ _ _ ‹Ternar ℱ›) ∨
    Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) ℱ _ _
      ⟨twoDimBracket ω modelParamsIV⟩ _ _ ‹Ternar ℱ›) ∨
    ∃ κ : ℂ, Nonempty (@TernaryLieEquiv ω (Fin 2 → ℂ) ℱ _ _
      ⟨twoDimBracket ω (modelParamsV κ)⟩ _ _ ‹Ternar ℱ›) := by
  rcases exists_twoDimBracket_equiv hω hdim with ⟨c, ⟨eF⟩⟩
  by_cases hc : c ∈ subspaceW ∨ c ∈ subspaceV
  · rcases classification_2d_on_W_union_V hω hc with h1 | h2 | h3 | h4
    · rcases h1 with ⟨e⟩
      exact Or.inl ⟨transBracketF e (symmBracketF eF)⟩
    · rcases h2 with ⟨e⟩
      exact Or.inr (Or.inl ⟨transBracketF e (symmBracketF eF)⟩)
    · rcases h3 with ⟨e⟩
      exact Or.inr (Or.inr (Or.inl ⟨transBracketF e (symmBracketF eF)⟩))
    · rcases h4 with ⟨e⟩
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨transBracketF e (symmBracketF eF)⟩)))
  · push Not at hc
    rcases orbit_outside_W_union_V hω hc.1 hc.2 with ⟨κ, ⟨e⟩⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨κ, ⟨transBracketF e (symmBracketF eF)⟩⟩)))

end Classification

end Papers.arxiv_2503_15919
