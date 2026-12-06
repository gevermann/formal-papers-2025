module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronick Arutyunov, Oleg Muravev,
   "Description of the structure of DG--algebras via characters on a groupoid",
   arXiv:2503.21784, https://arxiv.org/abs/2503.21784, DOI: https://doi.org/10.46298/cm.15775.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.DifferentialGraded.Derivation.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.GroupTheory.Finiteness
public import Papers.arxiv_2503_21784.Groupoid

import Mathlib.GroupTheory.Perm.Fin

/-!
# Groupoid Characters, Graded Derivations, and the Character Lie Bracket

This module formalizes Definitions 2.5–2.7, Proposition 2.8, Theorem 2.9, and Section 2.2
(Proposition 2.10 and the Lie algebra isomorphism) of Arutyunov and Muravev, *"Description of the
structure of DG--algebras via characters on a groupoid"* (`arXiv:2503.21784v6`, `cimart.tex`),
together with standing-assumption-compliant sharpness counterexamples.

## Main declarations

- **Graded derivations**: `Papers.«arxiv-2503.21784».IsPaperGradedDerivation`,
  `Papers.«arxiv-2503.21784».isPaperGradedDerivation_iff_homogeneous_left`,
  `Papers.«arxiv-2503.21784».isPaperGradedDerivation_iff_single`,
  `Papers.«arxiv-2503.21784».isGradedDerivation_one_iff_isPaperGradedDerivation`,
  `Papers.«arxiv-2503.21784».paperGradedDerivationSubmodule`.
- **Characters on `Γ`**: `Papers.«arxiv-2503.21784».GammaCharacter`,
  `Papers.«arxiv-2503.21784».GammaCharacter.evalPair`,
  `Papers.«arxiv-2503.21784».GammaCharacter.ofEvalPair`,
  `Papers.«arxiv-2503.21784».IsLocallyFiniteCharacter`, `Papers.«arxiv-2503.21784».IsAltCharacter`,
  `Papers.«arxiv-2503.21784».LocallyFiniteAltCharacter`.
- **Derivation–character correspondence**: `Papers.«arxiv-2503.21784».charOfDerivation`,
  `Papers.«arxiv-2503.21784».derivationOfCharacter`,
  `Papers.«arxiv-2503.21784».derivationEquivCharacter`,
  `Papers.«arxiv-2503.21784».derivation_eq_sum_character`,
  `Papers.«arxiv-2503.21784».existsUnique_locallyFiniteAltCharacter_of_derivation`,
  `Papers.«arxiv-2503.21784».coboundaryGammaChar`,
  `Papers.«arxiv-2503.21784».not_unique_locallyFiniteCharacter_for_derivation`.
- **Character Lie bracket and even-grading Lie algebra**: `Papers.«arxiv-2503.21784».charBracket`,
  `Papers.«arxiv-2503.21784».coeff_commutator_eq_charBracket`,
  `Papers.«arxiv-2503.21784».commutator_mem_paperGradedDerivationSubmodule_of_even`,
  `Papers.«arxiv-2503.21784».paperGradedDerivationLieSubalgebra`,
  `Papers.«arxiv-2503.21784».charBracketCharacter`, `Papers.«arxiv-2503.21784».EvenAltCharacter`,
  `Papers.«arxiv-2503.21784».derivationLieEquivCharacter`,
  `Papers.«arxiv-2503.21784».commutator_not_isPaperGradedDerivation_witness`,
  `Papers.«arxiv-2503.21784».group_fg_perm3_prod_int`,
  `Papers.«arxiv-2503.21784».commutator_not_isPaperGradedDerivation_on_fg_group`.

## Source correspondence

- Definition 2.5: `IsPaperGradedDerivation`, `isPaperGradedDerivation_iff_homogeneous_left`,
  `isPaperGradedDerivation_iff_single`, `isGradedDerivation_one_iff_isPaperGradedDerivation`,
  `paperGradedDerivationSubmodule`.
- Definitions 2.6–2.7: `GammaCharacter`, `GammaCharacter.evalPair`, `IsLocallyFiniteCharacter`,
  `IsAltCharacter`, `LocallyFiniteAltCharacter`.
- Proposition 2.8 and Theorem 2.9: `charOfDerivation`,
  `derivationOfCharacter`, `derivationEquivCharacter`, `derivation_eq_sum_character`,
  `existsUnique_locallyFiniteAltCharacter_of_derivation`.
- Section 2.2 and Proposition 2.10: `charBracket`,
  `charBracket_pos_pos`, `coeff_commutator_eq_charBracket`,
  `commutator_mem_paperGradedDerivationSubmodule_of_even`, `paperGradedDerivationLieSubalgebra`,
  `charBracketCharacter`, `EvenAltCharacter`, `derivationLieEquivCharacter`.

## Formalization notes

- **Uniqueness in Theorem 2.9 and sign alternation**: In the proof of Proposition 2.8, `χ`
  alternates in sign on `±G` (`χ(-h, g) = -d_g^h`), whereas Definitions 2.6–2.7 omit sign
  alternation. While `χ(-u, -v) = χ(u, v)` holds automatically when `2` is torsion-free
  (`GammaCharacter.evalPair_negSign_both`), a coboundary character (`coboundaryGammaChar`) on
  `Equiv.Perm (Fin 3)` yields a nonzero locally finite character whose Theorem 2.9 expansion is `0`
  (`not_unique_locallyFiniteCharacter_for_derivation`); `IsAltCharacter` restores uniqueness.
- **Commutator bracket in Section 2.2 for non-even gradings**: Section 2.2 defines `{χ₁, χ₂}` via
  the ordinary commutator `[d₁, d₂] = d₁ ∘ d₂ - d₂ ∘ d₁` rather than the graded supercommutator.
  The coefficient formula (`coeff_commutator_eq_charBracket`) holds unconditionally and `[d₁, d₂]`
  closes on `paperGradedDerivationSubmodule` when all group elements have even degree, whereas on
  `Equiv.Perm (Fin 3) × ℤ` over any `CharZero` ring (including `ℂ`) two odd inner graded derivations
  have a commutator failing `IsPaperGradedDerivation`
  (`commutator_not_isPaperGradedDerivation_witness`,
  `commutator_not_isPaperGradedDerivation_on_fg_group`).
-/

public section

open DirectSum CategoryTheory MonoidAlgebra

namespace Papers.arxiv_2503_21784

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma units_smul_coeff {K G : Type*} [Ring K] (u : ℤˣ) (x : MonoidAlgebra K G) (g : G) :
    (u • x).coeff g = u • x.coeff g := by rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma coeff_finsum {K G ι : Type*} [Semiring K] (f : ι → MonoidAlgebra K G)
    (hf : Function.HasFiniteSupport f) (g : G) :
    (∑ᶠ i : ι, f i).coeff g = ∑ᶠ i : ι, (f i).coeff g := by
  classical
  have hsub : (fun i ↦ (f i).coeff g).support ⊆ hf.toFinset := fun i hi ↦
    hf.mem_toFinset.mpr fun h0 ↦ hi (by simp [h0])
  rw [finsum_eq_sum f hf, coeff_sum, Finset.sum_apply', finsum_eq_sum_of_support_subset _ hsub]

/-! ### 1. Graded derivations on graded group algebras -/

section GradedDerivations
variable {K : Type*} [CommRing K] {G : Type*} [Group G]

variable (K) in
/-- A `K`-linear operator `d` on `MonoidAlgebra K G` satisfies the graded Leibniz rule along `deg`
if `d (u * v) = d u * v + (-1)^i • (u * d v)` for all homogeneous `u ∈ A_i` and `v ∈ A_j`. -/
@[expose] def IsPaperGradedDerivation (deg : G →* Multiplicative ℤ)
    (d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G) : Prop :=
  ∀ ⦃i j : ℤ⦄ ⦃u v : MonoidAlgebra K G⦄,
    u ∈ gradeByDeg K deg i → v ∈ gradeByDeg K deg j →
      d (u * v) = d u * v + i.negOnePow • (u * d v)

theorem isPaperGradedDerivation_def (deg : G →* Multiplicative ℤ)
    (d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G) :
    IsPaperGradedDerivation K deg d ↔ ∀ ⦃i j : ℤ⦄ ⦃u v : MonoidAlgebra K G⦄,
      u ∈ gradeByDeg K deg i → v ∈ gradeByDeg K deg j →
        d (u * v) = d u * v + i.negOnePow • (u * d v) := Iff.rfl

/-- `IsPaperGradedDerivation` is equivalent to the graded Leibniz rule for homogeneous left factors
and arbitrary right factors. -/
theorem isPaperGradedDerivation_iff_homogeneous_left {deg : G →* Multiplicative ℤ}
    {d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G} :
    IsPaperGradedDerivation K deg d ↔ ∀ ⦃i : ℤ⦄ ⦃u : MonoidAlgebra K G⦄,
      u ∈ gradeByDeg K deg i → ∀ v : MonoidAlgebra K G,
        d (u * v) = d u * v + i.negOnePow • (u * d v) := by
  refine ⟨fun hd _ _ hu v ↦ ?_, fun hd _ _ _ v hu _ ↦ hd hu v⟩
  induction v using DirectSum.Decomposition.inductionOn (gradeByDeg K deg) with
  | zero => simp
  | add _ _ hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add, mul_add, smul_add]; abel
  | homogeneous x => exact hd hu x.2

/-- `IsPaperGradedDerivation` is equivalent to the graded Leibniz rule on group basis elements. -/
theorem isPaperGradedDerivation_iff_single {deg : G →* Multiplicative ℤ}
    {d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G} :
    IsPaperGradedDerivation K deg d ↔ ∀ g₂ g₁ : G,
      d (single (g₂ * g₁) 1) = d (single g₂ 1) * single g₁ 1 +
        (degVal deg g₂).negOnePow • (single g₂ 1 * d (single g₁ 1)) := by
  refine ⟨fun hd g₂ g₁ ↦ ?_,
    fun h ↦ isPaperGradedDerivation_iff_homogeneous_left.mpr fun i u hu v ↦ ?_⟩
  · simpa [single_mul_single] using
      hd (single_mem_gradeByDeg deg g₂ 1) (single_mem_gradeByDeg deg g₁ 1)
  · classical
    have hsum : u = ∑ g ∈ u.coeff.support.attach, u.coeff g.1 • single g.1 (1 : K) := by
      simp_rw [smul_single, smul_eq_mul, mul_one,
        Finset.sum_attach (f := fun g ↦ single g (u.coeff g))]
      exact (coeff_injective <| by rw [coeff_sum]; exact Finsupp.sum_single u.coeff).symm
    have hlin (g₂ : G) : d (single g₂ 1 * v) =
        d (single g₂ 1) * v + (degVal deg g₂).negOnePow • (single g₂ 1 * d v) := by
      induction v using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add, mul_add, smul_add]; abel
      | single g₁ r =>
        have hr : single g₁ r = r • single g₁ (1 : K) := by simp [smul_single]
        rw [hr, mul_smul_comm, map_smul, map_smul, mul_smul_comm, mul_smul_comm,
          smul_comm (degVal deg g₂).negOnePow r, ← smul_add, single_mul_single, one_mul, h g₂ g₁]
    conv_lhs => rw [hsum]
    conv_rhs => rw [hsum]
    simp only [Finset.sum_mul, map_sum, LinearMap.map_smul, smul_mul_assoc, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by
      rw [hlin g.1, (mem_gradeByDeg_iff deg i u).mp hu g.1 g.2, smul_add,
        smul_comm (u.coeff g.1) i.negOnePow]

/-- Every graded derivation annihilates `1 : MonoidAlgebra K G`. -/
theorem IsPaperGradedDerivation.map_one {deg : G →* Multiplicative ℤ}
    {d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G} (hd : IsPaperGradedDerivation K deg d) :
    d 1 = 0 := by
  have key := isPaperGradedDerivation_iff_single.mp hd 1 1
  simp only [mul_one, degVal_one, Int.negOnePow_zero, one_smul, ← MonoidAlgebra.one_def,
    one_mul] at key
  exact left_eq_add.mp key

/-- Homogeneous degree-`1` derivations `TauCeti.IsGradedDerivation (gradeByDeg K deg) 1 d` are
precisely paper graded derivations shifting homogeneous degrees by `+1`. -/
theorem isGradedDerivation_one_iff_isPaperGradedDerivation {deg : G →* Multiplicative ℤ}
    {d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G} :
    TauCeti.IsGradedDerivation (gradeByDeg K deg) 1 d ↔
      IsPaperGradedDerivation K deg d ∧ ∀ ⦃i : ℤ⦄ ⦃u : MonoidAlgebra K G⦄,
        u ∈ gradeByDeg K deg i → d u ∈ gradeByDeg K deg (i + 1) := by
  rw [TauCeti.isGradedDerivation_iff, isPaperGradedDerivation_iff_homogeneous_left, and_comm]
  exact and_congr_left' <| forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
    forall_congr' fun _ ↦ by rw [one_mul]

variable (K) in
/-- The `K`-submodule of `End_K(K[G])` consisting of operators satisfying
`IsPaperGradedDerivation`. -/
@[expose] def paperGradedDerivationSubmodule (deg : G →* Multiplicative ℤ) :
    Submodule K (MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G) where
  carrier := { d | IsPaperGradedDerivation K deg d }
  zero_mem' {_ _ _ _} _ _ := by simp
  add_mem' {d₁ d₂} h₁ h₂ {_ _ _ _} hu hv := by
    simp only [LinearMap.add_apply, h₁ hu hv, h₂ hu hv, add_mul, mul_add, smul_add]; abel
  smul_mem' r d hd {i _ _ _} hu hv := by
    simp only [LinearMap.smul_apply, hd hu hv, smul_add, smul_mul_assoc, mul_smul_comm]
    rcases Int.units_eq_one_or i.negOnePow with h | h <;> simp [h]

theorem paperGradedDerivationSubmodule_def (deg : G →* Multiplicative ℤ) :
    (paperGradedDerivationSubmodule K deg : Set (MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G)) =
      { d | IsPaperGradedDerivation K deg d } := by rfl

@[simp, grind =] theorem mem_paperGradedDerivationSubmodule {deg : G →* Multiplicative ℤ}
    {d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G} :
    d ∈ paperGradedDerivationSubmodule K deg ↔ IsPaperGradedDerivation K deg d := Iff.rfl
end GradedDerivations

/-! ### 2. Characters on the groupoid `Γ` -/

section Characters
variable {G : Type*} [Group G]

/-- An additive character on the morphisms of `Γ` taking values in `K`, satisfying
`χ(f ≫ g) = χ(g) + χ(f)` (matching `χ(ψ ∘ φ) = χ(ψ) + χ(φ)` in categorical diagram order). -/
@[ext] structure GammaCharacter (K : Type*) [AddCommGroup K] (deg : G →* Multiplicative ℤ) where
  /-- Underlying value of the character on a morphism `a ⟶ b` in `Γ`. -/
  toFun : ∀ {a b : GammaObj deg}, (a ⟶ b) → K
  /-- Additivity under groupoid composition `f ≫ g`. -/
  map_comp' : ∀ {a b c : GammaObj deg} (f : a ⟶ b) (g : b ⟶ c), toFun (f ≫ g) = toFun g + toFun f

namespace GammaCharacter
section AddCommGroup
variable {K : Type*} [AddCommGroup K] {deg : G →* Multiplicative ℤ}

@[simp, grind =] theorem map_comp (χ : GammaCharacter K deg) {a b c : GammaObj deg}
    (f : a ⟶ b) (g : b ⟶ c) : χ.toFun (f ≫ g) = χ.toFun g + χ.toFun f := χ.map_comp' f g

@[simp, grind =] theorem map_id (χ : GammaCharacter K deg) (a : GammaObj deg) :
    χ.toFun (𝟙 a) = 0 := by
  have h := χ.map_comp (𝟙 a) (𝟙 a); rw [Category.id_comp] at h; exact left_eq_add.mp h

@[simp, grind =] theorem map_inv (χ : GammaCharacter K deg) {a b : GammaObj deg} (f : a ⟶ b) :
    χ.toFun (CategoryTheory.inv f) = -χ.toFun f := by
  have h := χ.map_comp f (CategoryTheory.inv f)
  rw [IsIso.hom_inv_id, χ.map_id] at h; exact eq_neg_of_add_eq_zero_left h.symm

/-- Evaluation of `χ : GammaCharacter K deg` on `(u, v) ∈ ±G × ±G` via `gammaHomOfPair`. -/
@[expose] def evalPair (χ : GammaCharacter K deg) (u v : SignedGroup G) : K :=
  χ.toFun (gammaHomOfPair deg u v)

theorem evalPair_def (χ : GammaCharacter K deg) (u v : SignedGroup G) :
    χ.evalPair u v = χ.toFun (gammaHomOfPair deg u v) := by rfl

/-- Any morphism `f : a ⟶ b` in `Γ` evaluates under `χ` to `χ.evalPair f.val.1 f.val.2`. -/
theorem toFun_eq_evalPair (χ : GammaCharacter K deg) {a b : GammaObj deg} (f : a ⟶ b) :
    χ.toFun f = χ.evalPair (GammaHom.val f).1 (GammaHom.val f).2 := by
  rcases a with ⟨sa⟩; rcases b with ⟨sb⟩; rcases f with ⟨⟨u, v⟩, hs, ht⟩
  cases hs; cases ht; rfl

@[ext] theorem ext_evalPair {χ₁ χ₂ : GammaCharacter K deg}
    (h : ∀ u v : SignedGroup G, χ₁.evalPair u v = χ₂.evalPair u v) : χ₁ = χ₂ :=
  GammaCharacter.ext <| funext fun _ ↦ funext fun _ ↦ funext fun f ↦
    (χ₁.toFun_eq_evalPair f).trans ((h _ _).trans (χ₂.toFun_eq_evalPair f).symm)

/-- Additive group structure on `GammaCharacter K deg` defined pointwise on morphisms. -/
instance instAddCommGroup : AddCommGroup (GammaCharacter K deg) where
  zero := ⟨fun _ ↦ 0, fun _ _ ↦ (add_zero 0).symm⟩
  add χ₁ χ₂ := ⟨fun f ↦ χ₁.toFun f + χ₂.toFun f, fun _ _ ↦ by simp [add_add_add_comm]⟩
  neg χ := ⟨fun f ↦ -χ.toFun f, fun _ _ ↦ by simp [add_comm]⟩
  sub χ₁ χ₂ := ⟨fun f ↦ χ₁.toFun f - χ₂.toFun f, fun _ _ ↦ by simp [sub_add_sub_comm]⟩
  nsmul n χ := ⟨fun f ↦ n • χ.toFun f, fun _ _ ↦ by simp⟩
  zsmul n χ := ⟨fun f ↦ n • χ.toFun f, fun _ _ ↦ by simp⟩
  add_assoc _ _ _ := ext_evalPair fun _ _ ↦ add_assoc ..
  zero_add _ := ext_evalPair fun _ _ ↦ zero_add _
  add_zero _ := ext_evalPair fun _ _ ↦ add_zero _
  neg_add_cancel _ := ext_evalPair fun _ _ ↦ neg_add_cancel _
  add_comm _ _ := ext_evalPair fun _ _ ↦ add_comm ..
  sub_eq_add_neg _ _ := ext_evalPair fun _ _ ↦ sub_eq_add_neg ..
  nsmul_zero _ := ext_evalPair fun _ _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext_evalPair fun _ _ ↦ succ_nsmul ..
  zsmul_zero' _ := ext_evalPair fun _ _ ↦ zero_zsmul _
  zsmul_succ' _ _ := ext_evalPair fun _ _ ↦ SubNegMonoid.zsmul_succ' ..
  zsmul_neg' _ _ := ext_evalPair fun _ _ ↦ SubNegMonoid.zsmul_neg' ..

@[simp] theorem zero_toFun {a b : GammaObj deg} (f : a ⟶ b) :
    (0 : GammaCharacter K deg).toFun f = 0 := by rfl
@[simp] theorem add_toFun (χ₁ χ₂ : GammaCharacter K deg) {a b : GammaObj deg} (f : a ⟶ b) :
    (χ₁ + χ₂).toFun f = χ₁.toFun f + χ₂.toFun f := by rfl
@[simp] theorem neg_toFun (χ : GammaCharacter K deg) {a b : GammaObj deg} (f : a ⟶ b) :
    (-χ).toFun f = -χ.toFun f := by rfl
@[simp] theorem sub_toFun (χ₁ χ₂ : GammaCharacter K deg) {a b : GammaObj deg} (f : a ⟶ b) :
    (χ₁ - χ₂).toFun f = χ₁.toFun f - χ₂.toFun f := by rfl
@[simp] theorem nsmul_toFun (n : ℕ) (χ : GammaCharacter K deg) {a b : GammaObj deg} (f : a ⟶ b) :
    (n • χ).toFun f = n • χ.toFun f := by rfl
@[simp] theorem zsmul_toFun (n : ℤ) (χ : GammaCharacter K deg) {a b : GammaObj deg} (f : a ⟶ b) :
    (n • χ).toFun f = n • χ.toFun f := by rfl
@[simp] theorem zero_evalPair (u v : SignedGroup G) :
    (0 : GammaCharacter K deg).evalPair u v = 0 := by rfl
@[simp] theorem add_evalPair (χ₁ χ₂ : GammaCharacter K deg) (u v : SignedGroup G) :
    (χ₁ + χ₂).evalPair u v = χ₁.evalPair u v + χ₂.evalPair u v := by rfl
@[simp] theorem neg_evalPair (χ : GammaCharacter K deg) (u v : SignedGroup G) :
    (-χ).evalPair u v = -χ.evalPair u v := by rfl
@[simp] theorem sub_evalPair (χ₁ χ₂ : GammaCharacter K deg) (u v : SignedGroup G) :
    (χ₁ - χ₂).evalPair u v = χ₁.evalPair u v - χ₂.evalPair u v := by rfl
@[simp] theorem nsmul_evalPair (n : ℕ) (χ : GammaCharacter K deg) (u v : SignedGroup G) :
    (n • χ).evalPair u v = n • χ.evalPair u v := by rfl
@[simp] theorem zsmul_evalPair (n : ℤ) (χ : GammaCharacter K deg) (u v : SignedGroup G) :
    (n • χ).evalPair u v = n • χ.evalPair u v := by rfl

/-- Additivity of `evalPair` on composable pairs `(u₁, v₁)` and `(u₂, v₂)`. -/
theorem evalPair_comp (χ : GammaCharacter K deg) {u₁ v₁ u₂ v₂ : SignedGroup G}
    (h : signedTarget u₁ v₁ = signedSource deg u₂ v₂) :
    χ.evalPair (signedDegSign deg v₂ * v₂ * u₁) (v₂ * v₁) =
      χ.evalPair u₂ v₂ + χ.evalPair u₁ v₁ := by
  let f : (⟨signedSource deg u₁ v₁⟩ : GammaObj deg) ⟶ ⟨signedSource deg u₂ v₂⟩ := ⟨(u₁, v₁), rfl, h⟩
  have key := χ.map_comp f (gammaHomOfPair deg u₂ v₂)
  rw [χ.toFun_eq_evalPair, χ.toFun_eq_evalPair, χ.toFun_eq_evalPair] at key
  exact key

/-- Construct a `GammaCharacter` from `F : SignedGroup G → SignedGroup G → K` satisfying the
groupoid cocycle identity on composable pairs. -/
@[expose] def ofEvalPair (F : SignedGroup G → SignedGroup G → K)
    (hcomp : ∀ {u₁ v₁ u₂ v₂ : SignedGroup G}, signedTarget u₁ v₁ = signedSource deg u₂ v₂ →
      F (signedDegSign deg v₂ * v₂ * u₁) (v₂ * v₁) = F u₂ v₂ + F u₁ v₁) :
    GammaCharacter K deg where
  toFun f := F (GammaHom.val f).1 (GammaHom.val f).2
  map_comp' f g := hcomp (f.target_eq.trans g.source_eq.symm)

@[simp, grind =] theorem ofEvalPair_evalPair (F : SignedGroup G → SignedGroup G → K)
    {hcomp : ∀ {u₁ v₁ u₂ v₂ : SignedGroup G}, signedTarget u₁ v₁ = signedSource deg u₂ v₂ →
      F (signedDegSign deg v₂ * v₂ * u₁) (v₂ * v₁) = F u₂ v₂ + F u₁ v₁}
    (u v : SignedGroup G) : (ofEvalPair F hcomp).evalPair u v = F u v := by rfl

/-- When `K` is `2`-torsion-free (`NoZeroSMulDivisors ℤ K`), every character on `Γ` is invariant
under simultaneous sign flip `(negSign u, negSign v)` via the order-`2` loop `(negSign b, neg 1)`.
-/
theorem evalPair_negSign_both [NoZeroSMulDivisors ℤ K] (χ : GammaCharacter K deg)
    (u v : SignedGroup G) : χ.evalPair (negSign u) (negSign v) = χ.evalPair u v := by
  let b := signedTarget u v
  have hs1 : signedDegSign deg (neg (1 : G)) = 1 := Prod.ext (by simp) rfl
  have hn1 : neg (1 : G) = negSign 1 := by rfl
  have ht : signedTarget (negSign b) (neg (1 : G)) = b := by
    change negSign b * (neg (1 : G))⁻¹ = b
    rw [hn1, negSign_inv, inv_one, mul_negSign_right, mul_one, negSign_negSign]
  have hs : signedSource deg (negSign b) (neg (1 : G)) = b := by
    change signedDegSign deg (neg (1 : G)) * (neg (1 : G))⁻¹ * negSign b = b
    rw [hs1, one_mul, hn1, negSign_inv, inv_one, negSign_mul_left, one_mul, negSign_negSign]
  have hsq := χ.evalPair_comp (ht.trans hs.symm)
  have hb_mul : signedDegSign deg (neg (1 : G)) * neg 1 * negSign b = b := by
    rw [hs1, one_mul, hn1, negSign_mul_left, one_mul, negSign_negSign]
  have hv_mul : neg (1 : G) * neg 1 = 1 := Prod.ext rfl (mul_one 1)
  have hid : χ.evalPair b 1 = 0 := (χ.toFun_eq_evalPair (𝟙 ⟨b⟩)).symm.trans (χ.map_id ⟨b⟩)
  rw [hb_mul, hv_mul, hid, ← two_zsmul] at hsq
  have h0 : χ.evalPair (negSign b) (neg 1) = 0 :=
    (smul_eq_zero.mp hsq.symm).resolve_left (by decide)
  have hcomp := χ.evalPair_comp (u₁ := u) (v₁ := v) (u₂ := negSign b) (v₂ := neg 1) hs.symm
  rw [hs1, one_mul, hn1, negSign_mul_left, one_mul, negSign_mul_left, one_mul, ← hn1, h0,
    zero_add] at hcomp
  exact hcomp
end AddCommGroup

section Module
variable {K : Type*} [CommRing K] {deg : G →* Multiplicative ℤ}

/-- `K`-module structure on `GammaCharacter K deg` by pointwise scalar multiplication. -/
instance instModule : Module K (GammaCharacter K deg) where
  smul r χ := ⟨fun f ↦ r • χ.toFun f, fun f g ↦ by rw [χ.map_comp, smul_add]⟩
  one_smul _ := ext_evalPair fun _ _ ↦ one_smul K _
  mul_smul _ _ _ := ext_evalPair fun _ _ ↦ mul_smul ..
  smul_zero _ := ext_evalPair fun _ _ ↦ smul_zero _
  smul_add _ _ _ := ext_evalPair fun _ _ ↦ smul_add ..
  add_smul _ _ _ := ext_evalPair fun _ _ ↦ add_smul ..
  zero_smul _ := ext_evalPair fun _ _ ↦ zero_smul K _

@[simp] theorem smul_toFun (r : K) (χ : GammaCharacter K deg) {a b : GammaObj deg} (f : a ⟶ b) :
    (r • χ).toFun f = r • χ.toFun f := by rfl
@[simp] theorem smul_evalPair (r : K) (χ : GammaCharacter K deg) (u v : SignedGroup G) :
    (r • χ).evalPair u v = r • χ.evalPair u v := by rfl
end Module
end GammaCharacter

/-- A character `χ` on `Γ` is locally finite if `{u ∈ ±G | χ(u, v) ≠ 0}` is finite for all `v`. -/
@[expose] def IsLocallyFiniteCharacter {K : Type*} [AddCommGroup K] {deg : G →* Multiplicative ℤ}
    (χ : GammaCharacter K deg) : Prop :=
  ∀ v : SignedGroup G, Set.Finite { u : SignedGroup G | χ.evalPair u v ≠ 0 }

@[simp, grind =] theorem isLocallyFiniteCharacter_iff {K : Type*} [AddCommGroup K]
    {deg : G →* Multiplicative ℤ} {χ : GammaCharacter K deg} :
    IsLocallyFiniteCharacter χ ↔
      ∀ v : SignedGroup G, Set.Finite { u : SignedGroup G | χ.evalPair u v ≠ 0 } := Iff.rfl

theorem IsLocallyFiniteCharacter.finite_pos {K : Type*} [AddCommGroup K]
    {deg : G →* Multiplicative ℤ} {χ : GammaCharacter K deg}
    (hχ : IsLocallyFiniteCharacter χ) (g : G) :
    Set.Finite { h : G | χ.evalPair (pos h) (pos g) ≠ 0 } :=
  (hχ (pos g)).preimage pos_injective.injOn

/-- A character `χ` on `Γ` is sign-alternating if `χ(-u, v) = -χ(u, v)` and `χ(u, -v) = -χ(u, v)`.
-/
@[expose] def IsAltCharacter {K : Type*} [AddCommGroup K] {deg : G →* Multiplicative ℤ}
    (χ : GammaCharacter K deg) : Prop :=
  ∀ u v : SignedGroup G,
    χ.evalPair (negSign u) v = -χ.evalPair u v ∧ χ.evalPair u (negSign v) = -χ.evalPair u v

@[simp, grind =] theorem isAltCharacter_iff {K : Type*} [AddCommGroup K]
    {deg : G →* Multiplicative ℤ} {χ : GammaCharacter K deg} :
    IsAltCharacter χ ↔ ∀ u v : SignedGroup G,
      χ.evalPair (negSign u) v = -χ.evalPair u v ∧ χ.evalPair u (negSign v) = -χ.evalPair u v :=
  Iff.rfl

/-- Bundled locally finite sign-alternating characters on `Γ`, forming the exact character space
corresponding to `paperGradedDerivationSubmodule K deg`. -/
@[ext] structure LocallyFiniteAltCharacter (K : Type*) [CommRing K]
    (deg : G →* Multiplicative ℤ) extends GammaCharacter K deg where
  /-- Finiteness of `{u | χ(u, v) ≠ 0}` for each `v ∈ ±G`. -/
  locallyFinite' : IsLocallyFiniteCharacter toGammaCharacter
  /-- Sign-alternation in both `±G` arguments. -/
  alt' : IsAltCharacter toGammaCharacter

namespace LocallyFiniteAltCharacter
variable {K : Type*} [CommRing K] {deg : G →* Multiplicative ℤ}

theorem toGammaCharacter_injective :
    @Function.Injective (LocallyFiniteAltCharacter K deg) (GammaCharacter K deg)
      toGammaCharacter :=
  fun _ _ h ↦ LocallyFiniteAltCharacter.ext (GammaCharacter.ext_iff.mp h)

/-- Evaluation of a locally finite alternating character on a pair `(u, v) ∈ ±G × ±G`. -/
@[expose] def evalPair (χ : LocallyFiniteAltCharacter K deg) (u v : SignedGroup G) : K :=
  χ.toGammaCharacter.evalPair u v

theorem evalPair_def (χ : LocallyFiniteAltCharacter K deg) (u v : SignedGroup G) :
    χ.evalPair u v = χ.toGammaCharacter.evalPair u v := by rfl

@[ext] theorem ext_evalPair {χ₁ χ₂ : LocallyFiniteAltCharacter K deg}
    (h : ∀ u v : SignedGroup G, χ₁.evalPair u v = χ₂.evalPair u v) : χ₁ = χ₂ :=
  toGammaCharacter_injective (GammaCharacter.ext_evalPair h)

@[simp, grind =] theorem evalPair_negSign_left (χ : LocallyFiniteAltCharacter K deg)
    (u v : SignedGroup G) : χ.evalPair (negSign u) v = -χ.evalPair u v := (χ.alt' u v).1

@[simp, grind =] theorem evalPair_negSign_right (χ : LocallyFiniteAltCharacter K deg)
    (u v : SignedGroup G) : χ.evalPair u (negSign v) = -χ.evalPair u v := (χ.alt' u v).2

@[simp] theorem evalPair_neg_pos (χ : LocallyFiniteAltCharacter K deg) (h g : G) :
    χ.evalPair (neg h) (pos g) = -χ.evalPair (pos h) (pos g) :=
  χ.evalPair_negSign_left (pos h) (pos g)
@[simp] theorem evalPair_pos_neg (χ : LocallyFiniteAltCharacter K deg) (h g : G) :
    χ.evalPair (pos h) (neg g) = -χ.evalPair (pos h) (pos g) :=
  χ.evalPair_negSign_right (pos h) (pos g)
@[simp] theorem evalPair_neg_neg (χ : LocallyFiniteAltCharacter K deg) (h g : G) :
    χ.evalPair (neg h) (neg g) = χ.evalPair (pos h) (pos g) := by
  change χ.evalPair (negSign (pos h)) (negSign (pos g)) = _
  rw [evalPair_negSign_left, evalPair_negSign_right, neg_neg]

theorem evalPair_eq_smul_pos (χ : LocallyFiniteAltCharacter K deg) (u v : SignedGroup G) :
    χ.evalPair u v = (u.1 * v.1) • χ.evalPair (pos u.2) (pos v.2) := by
  rcases u with ⟨εu, gu⟩; rcases v with ⟨εv, gv⟩
  rcases Int.units_eq_one_or εu with rfl | rfl <;>
    rcases Int.units_eq_one_or εv with rfl | rfl
  · change χ.evalPair (pos gu) (pos gv) = _; simp
  · change χ.evalPair (pos gu) (neg gv) = _; simp [Units.neg_smul]
  · change χ.evalPair (neg gu) (pos gv) = _; simp [Units.neg_smul]
  · change χ.evalPair (neg gu) (neg gv) = _; simp

theorem finite_support_pos (χ : LocallyFiniteAltCharacter K deg) (g : G) :
    Set.Finite { h : G | χ.evalPair (pos h) (pos g) ≠ 0 } := χ.locallyFinite'.finite_pos g

theorem ext_pos {χ₁ χ₂ : LocallyFiniteAltCharacter K deg}
    (h : ∀ a g : G, χ₁.evalPair (pos a) (pos g) = χ₂.evalPair (pos a) (pos g)) : χ₁ = χ₂ :=
  ext_evalPair fun u v ↦ by rw [χ₁.evalPair_eq_smul_pos, χ₂.evalPair_eq_smul_pos, h]

/-- Additive group structure on `LocallyFiniteAltCharacter K deg`. -/
instance instAddCommGroup : AddCommGroup (LocallyFiniteAltCharacter K deg) where
  zero := ⟨0, fun _ ↦ by simp, fun _ _ ↦ by simp⟩
  add χ₁ χ₂ := ⟨χ₁.1 + χ₂.1, fun v ↦ ((χ₁.2 v).union (χ₂.2 v)).subset fun u hu ↦ by
      by_contra hnot
      have h1 : χ₁.evalPair u v = 0 := Classical.not_not.mp fun h ↦ hnot (Or.inl h)
      have h2 : χ₂.evalPair u v = 0 := Classical.not_not.mp fun h ↦ hnot (Or.inr h)
      exact hu (by change χ₁.evalPair u v + χ₂.evalPair u v = 0; rw [h1, h2, add_zero]),
    fun u v ↦ by
      change χ₁.evalPair (negSign u) v + χ₂.evalPair (negSign u) v =
          -(χ₁.evalPair u v + χ₂.evalPair u v) ∧
        χ₁.evalPair u (negSign v) + χ₂.evalPair u (negSign v) = -(χ₁.evalPair u v + χ₂.evalPair u v)
      rw [χ₁.evalPair_negSign_left, χ₂.evalPair_negSign_left, χ₁.evalPair_negSign_right,
        χ₂.evalPair_negSign_right, neg_add, and_self]⟩
  neg χ := ⟨-χ.1, fun v ↦ by simpa using χ.2 v, fun u v ↦ by
    change -χ.evalPair (negSign u) v = - -χ.evalPair u v ∧
      -χ.evalPair u (negSign v) = - -χ.evalPair u v
    rw [χ.evalPair_negSign_left, χ.evalPair_negSign_right, and_self]⟩
  sub χ₁ χ₂ := ⟨χ₁.1 - χ₂.1, fun v ↦ ((χ₁.2 v).union (χ₂.2 v)).subset fun u hu ↦ by
      by_contra hnot
      have h1 : χ₁.evalPair u v = 0 := Classical.not_not.mp fun h ↦ hnot (Or.inl h)
      have h2 : χ₂.evalPair u v = 0 := Classical.not_not.mp fun h ↦ hnot (Or.inr h)
      exact hu (by change χ₁.evalPair u v - χ₂.evalPair u v = 0; rw [h1, h2, sub_zero]),
    fun u v ↦ by
      change χ₁.evalPair (negSign u) v - χ₂.evalPair (negSign u) v =
          -(χ₁.evalPair u v - χ₂.evalPair u v) ∧
        χ₁.evalPair u (negSign v) - χ₂.evalPair u (negSign v) = -(χ₁.evalPair u v - χ₂.evalPair u v)
      rw [χ₁.evalPair_negSign_left, χ₂.evalPair_negSign_left, χ₁.evalPair_negSign_right,
        χ₂.evalPair_negSign_right]; constructor <;> abel⟩
  nsmul n χ := ⟨n • χ.1, fun v ↦ (χ.2 v).subset fun _ hu h0 ↦ hu (by simp [h0]), fun u v ↦ by
    change n • χ.evalPair (negSign u) v = -(n • χ.evalPair u v) ∧
      n • χ.evalPair u (negSign v) = -(n • χ.evalPair u v)
    rw [χ.evalPair_negSign_left, χ.evalPair_negSign_right, smul_neg, and_self]⟩
  zsmul n χ := ⟨n • χ.1, fun v ↦ (χ.2 v).subset fun _ hu h0 ↦ hu (by simp [h0]), fun u v ↦ by
    change n • χ.evalPair (negSign u) v = -(n • χ.evalPair u v) ∧
      n • χ.evalPair u (negSign v) = -(n • χ.evalPair u v)
    rw [χ.evalPair_negSign_left, χ.evalPair_negSign_right, smul_neg, and_self]⟩
  add_assoc _ _ _ := toGammaCharacter_injective (add_assoc ..)
  zero_add _ := toGammaCharacter_injective (zero_add _)
  add_zero _ := toGammaCharacter_injective (add_zero _)
  neg_add_cancel _ := toGammaCharacter_injective (neg_add_cancel _)
  add_comm _ _ := toGammaCharacter_injective (add_comm ..)
  sub_eq_add_neg _ _ := toGammaCharacter_injective (sub_eq_add_neg ..)
  nsmul_zero _ := toGammaCharacter_injective (zero_nsmul _)
  nsmul_succ _ _ := toGammaCharacter_injective (succ_nsmul ..)
  zsmul_zero' _ := toGammaCharacter_injective (zero_zsmul _)
  zsmul_succ' _ _ := toGammaCharacter_injective (SubNegMonoid.zsmul_succ' ..)
  zsmul_neg' _ _ := toGammaCharacter_injective (SubNegMonoid.zsmul_neg' ..)

/-- `K`-module structure on `LocallyFiniteAltCharacter K deg`. -/
instance instModule : Module K (LocallyFiniteAltCharacter K deg) where
  smul r χ := ⟨r • χ.1, fun v ↦ (χ.2 v).subset fun _ hu h0 ↦ hu (by simp [h0]), fun u v ↦ by
    change r • χ.evalPair (negSign u) v = -(r • χ.evalPair u v) ∧
      r • χ.evalPair u (negSign v) = -(r • χ.evalPair u v)
    rw [χ.evalPair_negSign_left, χ.evalPair_negSign_right, smul_neg, and_self]⟩
  one_smul _ := toGammaCharacter_injective (one_smul K _)
  mul_smul _ _ _ := toGammaCharacter_injective (mul_smul ..)
  smul_zero _ := toGammaCharacter_injective (smul_zero _)
  smul_add _ _ _ := toGammaCharacter_injective (smul_add ..)
  add_smul _ _ _ := toGammaCharacter_injective (add_smul ..)
  zero_smul _ := toGammaCharacter_injective (zero_smul K _)

@[simp] theorem zero_evalPair (u v : SignedGroup G) :
    (0 : LocallyFiniteAltCharacter K deg).evalPair u v = 0 := by rfl
@[simp] theorem add_evalPair (χ₁ χ₂ : LocallyFiniteAltCharacter K deg) (u v : SignedGroup G) :
    (χ₁ + χ₂).evalPair u v = χ₁.evalPair u v + χ₂.evalPair u v := by rfl
@[simp] theorem neg_evalPair (χ : LocallyFiniteAltCharacter K deg) (u v : SignedGroup G) :
    (-χ).evalPair u v = -χ.evalPair u v := by rfl
@[simp] theorem sub_evalPair (χ₁ χ₂ : LocallyFiniteAltCharacter K deg) (u v : SignedGroup G) :
    (χ₁ - χ₂).evalPair u v = χ₁.evalPair u v - χ₂.evalPair u v := by rfl
@[simp] theorem smul_evalPair (r : K) (χ : LocallyFiniteAltCharacter K deg)
    (u v : SignedGroup G) : (r • χ).evalPair u v = r • χ.evalPair u v := by rfl
end LocallyFiniteAltCharacter
end Characters

/-! ### 3. Derivation–character isomorphism and uniqueness counterexample -/

section Correspondence
variable {K : Type*} [CommRing K] {G : Type*} [Group G]

/-- Locally finite alternating character `χ_d` associated to a graded derivation `d`, defined by
`χ_d(u, v) = (u.1 * v.1) • (d (single v.2 1)).coeff u.2`. -/
noncomputable def charOfDerivation {deg : G →* Multiplicative ℤ}
    (d : paperGradedDerivationSubmodule K deg) : LocallyFiniteAltCharacter K deg where
  toGammaCharacter := GammaCharacter.ofEvalPair
    (fun u v ↦ (u.1 * v.1) • (d.1 (single v.2 1)).coeff u.2) fun {u₁ v₁ u₂ v₂} h ↦ by
      have hfst : u₁.1 * v₁.1⁻¹ = (degVal deg v₂.2).negOnePow * v₂.1⁻¹ * u₂.1 := congrArg Prod.fst h
      have hsnd : u₁.2 * v₁.2⁻¹ = v₂.2⁻¹ * u₂.2 := by
        simpa using congrArg Prod.snd h
      have hu₂ : v₂.2 * u₁.2 * v₁.2⁻¹ = u₂.2 := by
        calc v₂.2 * u₁.2 * v₁.2⁻¹ = v₂.2 * (u₁.2 * v₁.2⁻¹) := by simp [mul_assoc]
          _ = v₂.2 * (v₂.2⁻¹ * u₂.2) := by rw [hsnd]
          _ = u₂.2 := by simp
      have hd := congrArg (fun x ↦ x.coeff (v₂.2 * u₁.2))
        (isPaperGradedDerivation_iff_single.mp d.2 v₂.2 v₁.2)
      rw [coeff_add, Finsupp.add_apply, units_smul_coeff, coeff_mul_single_apply,
        coeff_single_mul_apply, mul_one, one_mul, inv_mul_cancel_left, hu₂] at hd
      simp only [Prod.fst_mul, Prod.snd_mul, signedDegSign_fst, signedDegSign_snd]
      rw [one_mul, hd, smul_add, smul_smul]
      have hs1 : ((degVal deg v₂.2).negOnePow * v₂.1 * u₁.1) * (v₂.1 * v₁.1) = u₂.1 * v₂.1 := by
        rcases Int.units_eq_one_or (degVal deg v₂.2).negOnePow with hs | hs <;>
          rcases Int.units_eq_one_or u₁.1 with hu1 | hu1 <;>
          rcases Int.units_eq_one_or v₁.1 with hv1 | hv1 <;>
          rcases Int.units_eq_one_or u₂.1 with hu2 | hu2 <;>
          rcases Int.units_eq_one_or v₂.1 with hv2 | hv2 <;> simp_all
      have hs2 : ((degVal deg v₂.2).negOnePow * v₂.1 * u₁.1) * (v₂.1 * v₁.1) *
          (degVal deg v₂.2).negOnePow = u₁.1 * v₁.1 := by
        rcases Int.units_eq_one_or (degVal deg v₂.2).negOnePow with hs | hs <;>
          rcases Int.units_eq_one_or u₁.1 with hu1 | hu1 <;>
          rcases Int.units_eq_one_or v₁.1 with hv1 | hv1 <;>
          rcases Int.units_eq_one_or v₂.1 with hv2 | hv2 <;> simp [hs, hu1, hv1, hv2]
      rw [hs2, hs1]
  locallyFinite' v := by
    let s : Set G := (d.1 (single v.2 1)).coeff.support
    refine (((Finset.finite_toSet _ : s.Finite).image pos).union
      ((Finset.finite_toSet _ : s.Finite).image neg)).subset fun u hu ↦ ?_
    have hne : u.2 ∈ s := Finsupp.mem_support_iff.mpr fun h0 ↦ hu <| by
      change (u.1 * v.1) • (d.1 (single v.2 1)).coeff u.2 = 0; rw [h0, smul_zero]
    exact (signedGroup_eq_pos_or_neg u).imp (fun h ↦ ⟨u.2, hne, h.symm⟩) fun h ↦ ⟨u.2, hne, h.symm⟩
  alt' u v := by
    simp [neg_mul, mul_neg, Units.neg_smul]

@[simp, grind =] theorem charOfDerivation_evalPair {deg : G →* Multiplicative ℤ}
    (d : paperGradedDerivationSubmodule K deg) (u v : SignedGroup G) :
    (charOfDerivation d).evalPair u v = (u.1 * v.1) • (d.1 (single v.2 1)).coeff u.2 := by rfl

theorem charOfDerivation_evalPair_pos {deg : G →* Multiplicative ℤ}
    (d : paperGradedDerivationSubmodule K deg) (h g : G) :
    (charOfDerivation d).evalPair (pos h) (pos g) = (d.1 (single g 1)).coeff h := by simp

private noncomputable def elemOfChar {deg : G →* Multiplicative ℤ}
    (χ : LocallyFiniteAltCharacter K deg) (g : G) : MonoidAlgebra K G :=
  ∑ᶠ h : G, single h (χ.evalPair (pos h) (pos g))

private lemma coeff_elemOfChar {deg : G →* Multiplicative ℤ}
    (χ : LocallyFiniteAltCharacter K deg) (g h : G) :
    (elemOfChar χ g).coeff h = χ.evalPair (pos h) (pos g) := by
  have hfin : Function.HasFiniteSupport (fun x : G ↦ single x (χ.evalPair (pos x) (pos g))) :=
    (χ.finite_support_pos g).subset fun x hx h0 ↦ hx (by simp [h0])
  rw [elemOfChar, coeff_finsum _ hfin, finsum_eq_single _ h]
  · simp
  · intro x hxh; simp [coeff_single, Finsupp.single_eq_of_ne (Ne.symm hxh)]

/-- Graded derivation `d_χ` associated to a locally finite alternating character `χ`, sending each
group basis element `single g 1` to `∑ᶠ h : G, single h (χ(pos h, pos g))`. -/
noncomputable def derivationOfCharacter {deg : G →* Multiplicative ℤ}
    (χ : LocallyFiniteAltCharacter K deg) : paperGradedDerivationSubmodule K deg :=
  ⟨(MonoidAlgebra.basis G K).constr K (elemOfChar χ),
    isPaperGradedDerivation_iff_single.mpr fun g₂ g₁ ↦ by
      ext h
      have hb (g : G) : (MonoidAlgebra.basis G K).constr K (elemOfChar χ) (single g 1) =
          elemOfChar χ g := by
        rw [← MonoidAlgebra.basis_apply, Module.Basis.constr_basis]
      rw [hb (g₂ * g₁), hb g₂, hb g₁, coeff_add, Finsupp.add_apply, units_smul_coeff,
        coeff_mul_single_apply, coeff_single_mul_apply, coeff_elemOfChar, coeff_elemOfChar,
        coeff_elemOfChar, mul_one, one_mul]
      have hst : signedTarget ((degVal deg g₂).negOnePow, g₂⁻¹ * h) (pos g₁) =
          signedSource deg (pos (h * g₁⁻¹)) (pos g₂) :=
        Prod.ext (by simp) (by simp [mul_assoc])
      have hcomp := χ.toGammaCharacter.evalPair_comp hst
      rw [show signedDegSign deg (pos g₂) * pos g₂ * ((degVal deg g₂).negOnePow, g₂⁻¹ * h) = pos h
          from Prod.ext (by simp [Int.units_mul_self]) (by simp [mul_assoc]),
        ← pos_mul g₂ g₁] at hcomp
      have hsmul : (degVal deg g₂).negOnePow • χ.evalPair (pos (g₂⁻¹ * h)) (pos g₁) =
          χ.evalPair ((degVal deg g₂).negOnePow, g₂⁻¹ * h) (pos g₁) := by
        rw [χ.evalPair_eq_smul_pos ((degVal deg g₂).negOnePow, g₂⁻¹ * h) (pos g₁), pos_fst, mul_one]
        rfl
      rw [hsmul]
      exact hcomp⟩

@[simp, grind =] theorem coeff_derivationOfCharacter_single {deg : G →* Multiplicative ℤ}
    (χ : LocallyFiniteAltCharacter K deg) (g h : G) :
    ((derivationOfCharacter χ).1 (single g 1)).coeff h = χ.evalPair (pos h) (pos g) := by
  rw [← MonoidAlgebra.basis_apply, derivationOfCharacter, Module.Basis.constr_basis,
    coeff_elemOfChar]

theorem derivationOfCharacter_single {deg : G →* Multiplicative ℤ}
    (χ : LocallyFiniteAltCharacter K deg) (g : G) :
    (derivationOfCharacter χ).1 (single g 1) =
      ∑ᶠ h : G, single h (χ.evalPair (pos h) (pos g)) := by
  rw [← MonoidAlgebra.basis_apply, derivationOfCharacter, Module.Basis.constr_basis, elemOfChar]

variable (K) in
/-- `K`-linear isomorphism between `paperGradedDerivationSubmodule K deg` and
`LocallyFiniteAltCharacter K deg`. -/
noncomputable def derivationEquivCharacter (deg : G →* Multiplicative ℤ) :
    paperGradedDerivationSubmodule K deg ≃ₗ[K] LocallyFiniteAltCharacter K deg where
  toFun := charOfDerivation
  invFun := derivationOfCharacter
  map_add' _ _ := LocallyFiniteAltCharacter.ext_pos fun _ _ ↦ by simp
  map_smul' _ _ := LocallyFiniteAltCharacter.ext_pos fun _ _ ↦ by simp
  left_inv _ := Subtype.ext <| (MonoidAlgebra.basis G K).ext fun _ ↦ by ext; simp
  right_inv _ := LocallyFiniteAltCharacter.ext_pos fun _ _ ↦ by simp

@[simp] theorem derivationEquivCharacter_apply (deg : G →* Multiplicative ℤ)
    (d : paperGradedDerivationSubmodule K deg) :
    derivationEquivCharacter K deg d = charOfDerivation d := by rfl
@[simp] theorem derivationEquivCharacter_symm_apply (deg : G →* Multiplicative ℤ)
    (χ : LocallyFiniteAltCharacter K deg) :
    (derivationEquivCharacter K deg).symm χ = derivationOfCharacter χ := by rfl

/-- Evaluation of any graded derivation `d` on `single g 1` via its character `χ`, expressed in the
shifted form `(-1)^{|g|} • (single g 1 * ∑ᶠ t : G, single t (χ((-1)^{|g|}, g * t), pos g))`. -/
theorem derivation_eq_sum_character {deg : G →* Multiplicative ℤ}
    (χ : LocallyFiniteAltCharacter K deg) (g : G) :
    (derivationOfCharacter χ).1 (single g 1) =
      (degVal deg g).negOnePow • (single g 1 *
        ∑ᶠ t : G, single t (χ.evalPair ((degVal deg g).negOnePow, g * t) (pos g))) := by
  have hfin : Function.HasFiniteSupport
      (fun t : G ↦ single t (χ.evalPair ((degVal deg g).negOnePow, g * t) (pos g))) :=
    ((χ.finite_support_pos g).preimage (mul_right_injective g).injOn).subset fun t hmem ↦ by
      by_contra hnot
      have ht0 : χ.evalPair (pos (g * t)) (pos g) = 0 := Classical.not_not.mp hnot
      have h0 : χ.evalPair ((degVal deg g).negOnePow, g * t) (pos g) = 0 := by
        rw [χ.evalPair_eq_smul_pos]; change _ • χ.evalPair (pos (g * t)) (pos g) = 0
        rw [ht0, smul_zero]
      exact hmem (by simp [h0])
  ext h
  rw [coeff_derivationOfCharacter_single, units_smul_coeff, coeff_single_mul_apply, one_mul,
    coeff_finsum _ hfin, finsum_eq_single _ (g⁻¹ * h)]
  · rw [coeff_single, Finsupp.single_eq_same,
      χ.evalPair_eq_smul_pos ((degVal deg g).negOnePow, g * (g⁻¹ * h)) (pos g), smul_smul]
    simp [Int.units_mul_self]
  · intro _ ht; simp [coeff_single, Finsupp.single_eq_of_ne (Ne.symm ht)]

/-- For every `d` satisfying `IsPaperGradedDerivation K deg d`, there exists a unique locally
finite alternating character `χ` representing `d` via the shifted group-element expansion. -/
theorem existsUnique_locallyFiniteAltCharacter_of_derivation {deg : G →* Multiplicative ℤ}
    {d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G} (hd : IsPaperGradedDerivation K deg d) :
    ∃! χ : LocallyFiniteAltCharacter K deg, ∀ g : G,
      d (single g 1) = (degVal deg g).negOnePow • (single g 1 *
        ∑ᶠ t : G, single t (χ.evalPair ((degVal deg g).negOnePow, g * t) (pos g))) := by
  refine ⟨charOfDerivation ⟨d, hd⟩, fun g ↦ ?_, fun χ hχ ↦ ?_⟩
  · have key := derivation_eq_sum_character (charOfDerivation ⟨d, hd⟩) g
    have hleft : derivationOfCharacter (charOfDerivation ⟨d, hd⟩) = ⟨d, hd⟩ :=
      (derivationEquivCharacter K deg).symm_apply_apply ⟨d, hd⟩
    rwa [hleft] at key
  · refine LocallyFiniteAltCharacter.ext_pos fun h g ↦ ?_
    have heq : (derivationOfCharacter χ).1 (single g 1) = d (single g 1) :=
      (derivation_eq_sum_character χ g).trans (hχ g).symm
    simpa using congrArg (fun x ↦ x.coeff h) heq

variable (K) in
/-- Coboundary character `χ^a` on `Γ` associated to `a ∈ ±G`, sending `(u, v)` to
`(if t(u, v) = a then 1 else 0) - (if s(u, v) = a then 1 else 0)`. -/
noncomputable def coboundaryGammaChar
    (deg : G →* Multiplicative ℤ) (a : SignedGroup G) : GammaCharacter K deg := by
  classical
  exact GammaCharacter.ofEvalPair
    (fun u v ↦ (if signedTarget u v = a then (1 : K) else 0) -
      (if signedSource deg u v = a then (1 : K) else 0))
    fun h ↦ by rw [signedSource_comp_pair, signedTarget_comp_pair deg h, h]; abel

theorem coboundaryGammaChar_evalPair [DecidableEq (SignedGroup G)] (deg : G →* Multiplicative ℤ)
    (a u v : SignedGroup G) :
    (coboundaryGammaChar K deg a).evalPair u v =
      (if signedTarget u v = a then (1 : K) else 0) -
        (if signedSource deg u v = a then (1 : K) else 0) := by
  unfold coboundaryGammaChar
  dsimp only [GammaCharacter.evalPair, GammaCharacter.ofEvalPair]
  rw [gammaHomOfPair_val]
  by_cases h1 : signedTarget u v = a <;> by_cases h2 : signedSource deg u v = a <;>
    simp [h1, h2]

/-- Every coboundary character `coboundaryGammaChar K deg a` is locally finite on any group `G`. -/
theorem isLocallyFiniteCharacter_coboundaryGammaChar (deg : G →* Multiplicative ℤ)
    (a : SignedGroup G) : IsLocallyFiniteCharacter (coboundaryGammaChar K deg a) := by
  classical
  intro v
  refine ({a * v, signedDegSign deg v * v * a} : Set (SignedGroup G)).toFinite.subset fun u hu ↦ ?_
  rw [Set.mem_ofPred_eq, coboundaryGammaChar_evalPair] at hu
  by_contra hnot
  have h1 : u ≠ a * v := fun h ↦ hnot (Or.inl h)
  have h2 : u ≠ signedDegSign deg v * v * a := fun h ↦ hnot (Or.inr h)
  have ht : signedTarget u v ≠ a := fun ht ↦
    h1 (by rw [← ht, signedTarget_def, inv_mul_cancel_right])
  have hs : signedSource deg u v ≠ a := fun hs ↦
    h2 (by rw [← hs, signedSource_def, signedDegSign_conj_cancel])
  exact hu (by rw [ite_eq_right_iff.mpr (fun h ↦ (ht h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hs h).elim), sub_self])

/-- **Sharpness of `IsAltCharacter` for uniqueness**: over any nontrivial commutative ring `K`, on
the finitely generated group `Equiv.Perm (Fin 3)` with trivial grading `deg = 1`, there exists a
nonzero locally finite character `χ` whose shifted group-element expansion vanishes identically. -/
theorem not_unique_locallyFiniteCharacter_for_derivation [Nontrivial K] :
    ∃ χ : GammaCharacter K (1 : Equiv.Perm (Fin 3) →* Multiplicative ℤ),
      IsLocallyFiniteCharacter χ ∧ χ ≠ 0 ∧ ∀ g : Equiv.Perm (Fin 3),
        (0 : MonoidAlgebra K (Equiv.Perm (Fin 3))) =
          (degVal (1 : Equiv.Perm (Fin 3) →* Multiplicative ℤ) g).negOnePow • (single g 1 *
            ∑ᶠ t : Equiv.Perm (Fin 3),
              single t (χ.evalPair
                ((degVal (1 : Equiv.Perm (Fin 3) →* Multiplicative ℤ) g).negOnePow, g * t)
                (pos g))) := by
  classical
  let deg0 : Equiv.Perm (Fin 3) →* Multiplicative ℤ := 1
  let a : SignedGroup (Equiv.Perm (Fin 3)) := neg (Equiv.swap 0 1)
  have hdeg0 (x : Equiv.Perm (Fin 3)) : degVal deg0 x = 0 := by rw [degVal_def]; rfl
  refine ⟨coboundaryGammaChar K deg0 a, isLocallyFiniteCharacter_coboundaryGammaChar deg0 a, ?_,
    fun g ↦ ?_⟩
  · intro h0
    have hval := congrArg (fun χ ↦ χ.evalPair
      (neg (Equiv.swap 0 1 * Equiv.swap 1 2)) (pos (Equiv.swap 1 2))) h0
    rw [GammaCharacter.zero_evalPair, coboundaryGammaChar_evalPair] at hval
    have ht : signedTarget (neg (Equiv.swap 0 1 * Equiv.swap 1 2)) (pos (Equiv.swap 1 2)) = a :=
      Prod.ext (by simp [a]) (by simp [a])
    have hs : signedSource deg0
        (neg (Equiv.swap 0 1 * Equiv.swap 1 2)) (pos (Equiv.swap 1 2)) ≠ a := fun hs ↦ by
      have hs2 := congrArg Prod.snd hs
      simp only [signedSource_snd, pos_snd, neg_snd, a] at hs2
      revert hs2; decide
    rw [ite_eq_left_iff.mpr (fun h ↦ (h ht).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hs h).elim), sub_zero] at hval
    exact one_ne_zero hval
  · have hval (t : Equiv.Perm (Fin 3)) :
        single t ((coboundaryGammaChar K deg0 a).evalPair
          ((degVal deg0 g).negOnePow, g * t) (pos g)) = 0 := by
      rw [coboundaryGammaChar_evalPair]
      have ht : signedTarget ((degVal deg0 g).negOnePow, g * t) (pos g) ≠ a := fun h ↦ by
        have h1 := congrArg Prod.fst h
        simp [hdeg0, a] at h1
      have hs : signedSource deg0 ((degVal deg0 g).negOnePow, g * t) (pos g) ≠ a := fun h ↦ by
        have h1 := congrArg Prod.fst h
        simp [hdeg0, a] at h1
      rw [ite_eq_right_iff.mpr (fun h ↦ (ht h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hs h).elim), sub_self, single_zero]
    rw [finsum_congr hval, finsum_zero, mul_zero, smul_zero]
end Correspondence

/-! ### 4. Character Lie bracket, even-grading Lie algebra, and odd counterexample -/

section CharacterBracket
variable {K : Type*} [CommRing K] {G : Type*} [Group G]

/-- Bilinear bracket `{χ₁, χ₂}` on `LocallyFiniteAltCharacter K deg`, extending
`∑ᶠ h : G, (χ₁(pos a, pos h) * χ₂(pos h, pos g) - χ₂(pos a, pos h) * χ₁(pos h, pos g))` by sign
alternation to `(u, v) ∈ ±G × ±G`. -/
noncomputable def charBracket {deg : G →* Multiplicative ℤ}
    (χ₁ χ₂ : LocallyFiniteAltCharacter K deg) (u v : SignedGroup G) : K :=
  (u.1 * v.1) • ∑ᶠ h : G,
    (χ₁.evalPair (pos u.2) (pos h) * χ₂.evalPair (pos h) (pos v.2) -
      χ₂.evalPair (pos u.2) (pos h) * χ₁.evalPair (pos h) (pos v.2))

theorem charBracket_def {deg : G →* Multiplicative ℤ}
    (χ₁ χ₂ : LocallyFiniteAltCharacter K deg) (u v : SignedGroup G) :
    charBracket χ₁ χ₂ u v = (u.1 * v.1) • ∑ᶠ h : G,
      (χ₁.evalPair (pos u.2) (pos h) * χ₂.evalPair (pos h) (pos v.2) -
        χ₂.evalPair (pos u.2) (pos h) * χ₁.evalPair (pos h) (pos v.2)) := by rfl

@[simp, grind =] theorem charBracket_pos_pos {deg : G →* Multiplicative ℤ}
    (χ₁ χ₂ : LocallyFiniteAltCharacter K deg) (a g : G) :
    charBracket χ₁ χ₂ (pos a) (pos g) = ∑ᶠ h : G,
      (χ₁.evalPair (pos a) (pos h) * χ₂.evalPair (pos h) (pos g) -
        χ₂.evalPair (pos a) (pos h) * χ₁.evalPair (pos h) (pos g)) := by simp [charBracket_def]

/-- Unconditional matrix-coefficient identity for the commutator `d₁ ∘ₗ d₂ - d₂ ∘ₗ d₁` of any two
paper graded derivations in terms of `charBracket`. -/
theorem coeff_commutator_eq_charBracket {deg : G →* Multiplicative ℤ}
    (d₁ d₂ : paperGradedDerivationSubmodule K deg) (a g : G) :
    ((d₁.1 ∘ₗ d₂.1 - d₂.1 ∘ₗ d₁.1) (single g 1)).coeff a =
      charBracket (charOfDerivation d₁) (charOfDerivation d₂) (pos a) (pos g) := by
  classical
  have comp_coeff (e₁ e₂ : paperGradedDerivationSubmodule K deg) :
      ((e₁.1 ∘ₗ e₂.1) (single g 1)).coeff a = ∑ h ∈ (e₂.1 (single g 1)).coeff.support,
        (e₁.1 (single h 1)).coeff a * (e₂.1 (single g 1)).coeff h := by
    let x := e₂.1 (single g 1)
    have hexp : x = ∑ h ∈ x.coeff.support, (x.coeff h) • single h 1 := by
      simp_rw [smul_single, smul_eq_mul, mul_one]
      exact (coeff_injective <| by rw [coeff_sum]; exact Finsupp.sum_single _).symm
    change (e₁.1 x).coeff a = ∑ h ∈ x.coeff.support, (e₁.1 (single h 1)).coeff a * x.coeff h
    conv_lhs => rw [hexp]
    rw [map_sum, coeff_sum, Finset.sum_apply']
    exact Finset.sum_congr rfl fun h _ ↦ by
      rw [LinearMap.map_smul, coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  let S : Finset G := (d₂.1 (single g 1)).coeff.support ∪ (d₁.1 (single g 1)).coeff.support
  have hsub : (fun h ↦ (d₁.1 (single h 1)).coeff a * (d₂.1 (single g 1)).coeff h -
      (d₂.1 (single h 1)).coeff a * (d₁.1 (single g 1)).coeff h).support ⊆ S := fun h hh ↦ by
    by_contra hnot
    have h2 : (d₂.1 (single g 1)).coeff h = 0 :=
      Finsupp.notMem_support_iff.mp fun hm ↦ hnot (Finset.mem_union_left _ hm)
    have h1 : (d₁.1 (single g 1)).coeff h = 0 :=
      Finsupp.notMem_support_iff.mp fun hm ↦ hnot (Finset.mem_union_right _ hm)
    exact hh (by simp [h1, h2])
  rw [LinearMap.sub_apply, coeff_sub, Finsupp.sub_apply, comp_coeff d₁ d₂, comp_coeff d₂ d₁,
    charBracket_pos_pos]
  simp only [charOfDerivation_evalPair_pos]
  rw [finsum_eq_finsetSum_of_support_subset _ hsub, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_subset Finset.subset_union_left fun h _ hh ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hh, mul_zero]
  · refine Finset.sum_subset Finset.subset_union_right fun h _ hh ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hh, mul_zero]

/-- When all group elements have even degree (`∀ g, Even (degVal deg g)`), `IsPaperGradedDerivation`
reduces to the ordinary ungraded Leibniz rule and `paperGradedDerivationSubmodule K deg` is closed
under the commutator `d₁ ∘ₗ d₂ - d₂ ∘ₗ d₁`. -/
theorem commutator_mem_paperGradedDerivationSubmodule_of_even {deg : G →* Multiplicative ℤ}
    (heven : ∀ g : G, Even (degVal deg g))
    {d₁ d₂ : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G}
    (hd₁ : d₁ ∈ paperGradedDerivationSubmodule K deg)
    (hd₂ : d₂ ∈ paperGradedDerivationSubmodule K deg) :
    d₁ ∘ₗ d₂ - d₂ ∘ₗ d₁ ∈ paperGradedDerivationSubmodule K deg := by
  have hleib {d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G}
      (hd : d ∈ paperGradedDerivationSubmodule K deg) (x y : MonoidAlgebra K G) :
      d (x * y) = d x * y + x * d y := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul, add_mul]; abel
    | single g r =>
      simpa [Int.negOnePow_even _ (heven g)] using
        isPaperGradedDerivation_iff_homogeneous_left.mp hd (single_mem_gradeByDeg deg g r) y
  refine mem_paperGradedDerivationSubmodule.mpr
    (isPaperGradedDerivation_iff_single.mpr fun g₂ g₁ ↦ ?_)
  have hmul : single (g₂ * g₁) (1 : K) = single g₂ 1 * single g₁ 1 := by simp
  rw [Int.negOnePow_even _ (heven g₂), one_smul, hmul]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, hleib hd₁, hleib hd₂, map_add,
    sub_mul, mul_sub]
  abel

variable (K) in
/-- `LieSubalgebra` of `Module.End K (MonoidAlgebra K G)` formed by paper graded derivations when
all group elements have even degree. -/
@[expose] def paperGradedDerivationLieSubalgebra (deg : G →* Multiplicative ℤ)
    (heven : ∀ g : G, Even (degVal deg g)) :
    LieSubalgebra K (Module.End K (MonoidAlgebra K G)) :=
  { paperGradedDerivationSubmodule K deg with
    lie_mem' := fun hd₁ hd₂ ↦ commutator_mem_paperGradedDerivationSubmodule_of_even heven hd₁ hd₂ }

@[simp, grind =] theorem mem_paperGradedDerivationLieSubalgebra {deg : G →* Multiplicative ℤ}
    {heven : ∀ g : G, Even (degVal deg g)} {d : Module.End K (MonoidAlgebra K G)} :
    d ∈ paperGradedDerivationLieSubalgebra K deg heven ↔ IsPaperGradedDerivation K deg d := Iff.rfl

/-- Under an even grading, `charBracket χ₁ χ₂` defines a locally finite alternating character
corresponding to the commutator of the associated derivations. -/
noncomputable def charBracketCharacter {deg : G →* Multiplicative ℤ}
    (heven : ∀ g : G, Even (degVal deg g))
    (χ₁ χ₂ : LocallyFiniteAltCharacter K deg) : LocallyFiniteAltCharacter K deg :=
  charOfDerivation ⟨(derivationOfCharacter χ₁).1 ∘ₗ (derivationOfCharacter χ₂).1 -
    (derivationOfCharacter χ₂).1 ∘ₗ (derivationOfCharacter χ₁).1,
    commutator_mem_paperGradedDerivationSubmodule_of_even heven
      (derivationOfCharacter χ₁).2 (derivationOfCharacter χ₂).2⟩

@[simp, grind =] theorem charBracketCharacter_evalPair {deg : G →* Multiplicative ℤ}
    (heven : ∀ g : G, Even (degVal deg g))
    (χ₁ χ₂ : LocallyFiniteAltCharacter K deg) (u v : SignedGroup G) :
    (charBracketCharacter heven χ₁ χ₂).evalPair u v = charBracket χ₁ χ₂ u v := by
  have h1 : charOfDerivation (derivationOfCharacter χ₁) = χ₁ :=
    (derivationEquivCharacter K deg).apply_symm_apply χ₁
  have h2 : charOfDerivation (derivationOfCharacter χ₂) = χ₂ :=
    (derivationEquivCharacter K deg).apply_symm_apply χ₂
  rw [(charBracketCharacter heven χ₁ χ₂).evalPair_eq_smul_pos, charBracket_def]
  congr 1
  rw [charBracketCharacter, charOfDerivation_evalPair_pos, coeff_commutator_eq_charBracket,
    charBracket_pos_pos, h1, h2]

variable (K) in
/-- Carrier wrapper on `LocallyFiniteAltCharacter K deg` carrying the `K`-Lie algebra structure
induced by `charBracket` when `deg` is even-valued. -/
@[ext] structure EvenAltCharacter (deg : G →* Multiplicative ℤ)
    (heven : ∀ g : G, Even (degVal deg g)) where
  /-- Underlying locally finite alternating character. -/
  val : LocallyFiniteAltCharacter K deg

namespace EvenAltCharacter
variable {deg : G →* Multiplicative ℤ} {heven : ∀ g : G, Even (degVal deg g)}

/-- Additive group structure on `EvenAltCharacter K deg heven`. -/
instance instAddCommGroup : AddCommGroup (EvenAltCharacter K deg heven) where
  zero := ⟨0⟩; add x y := ⟨x.val + y.val⟩; neg x := ⟨-x.val⟩; sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := EvenAltCharacter.ext (add_assoc ..)
  zero_add _ := EvenAltCharacter.ext (zero_add _)
  add_zero _ := EvenAltCharacter.ext (add_zero _)
  neg_add_cancel _ := EvenAltCharacter.ext (neg_add_cancel _)
  add_comm _ _ := EvenAltCharacter.ext (add_comm ..)
  sub_eq_add_neg _ _ := EvenAltCharacter.ext (sub_eq_add_neg ..)
  nsmul_zero _ := EvenAltCharacter.ext (zero_nsmul _)
  nsmul_succ _ _ := EvenAltCharacter.ext (succ_nsmul ..)
  zsmul_zero' _ := EvenAltCharacter.ext (zero_zsmul _)
  zsmul_succ' _ _ := EvenAltCharacter.ext (SubNegMonoid.zsmul_succ' ..)
  zsmul_neg' _ _ := EvenAltCharacter.ext (SubNegMonoid.zsmul_neg' ..)

/-- `K`-module structure on `EvenAltCharacter K deg heven`. -/
instance instModule : Module K (EvenAltCharacter K deg heven) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := EvenAltCharacter.ext (one_smul K _)
  mul_smul _ _ _ := EvenAltCharacter.ext (mul_smul ..)
  smul_zero _ := EvenAltCharacter.ext (smul_zero _)
  smul_add _ _ _ := EvenAltCharacter.ext (smul_add ..)
  add_smul _ _ _ := EvenAltCharacter.ext (add_smul ..)
  zero_smul _ := EvenAltCharacter.ext (zero_smul K _)

@[simp] theorem zero_val : (0 : EvenAltCharacter K deg heven).val = 0 := by rfl
@[simp] theorem add_val (x y : EvenAltCharacter K deg heven) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem neg_val (x : EvenAltCharacter K deg heven) : (-x).val = -x.val := by rfl
@[simp] theorem sub_val (x y : EvenAltCharacter K deg heven) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem smul_val (r : K) (x : EvenAltCharacter K deg heven) :
    (r • x).val = r • x.val := by rfl

/-- Lie bracket `{χ₁, χ₂}` on `EvenAltCharacter K deg heven`. -/
noncomputable instance instBracket : Bracket (EvenAltCharacter K deg heven)
    (EvenAltCharacter K deg heven) where
  bracket x y := ⟨charBracketCharacter heven x.val y.val⟩

@[simp] theorem bracket_val (x y : EvenAltCharacter K deg heven) :
    ⁅x, y⁆.val = charBracketCharacter heven x.val y.val := by rfl

private noncomputable def toLieSubalg (x : EvenAltCharacter K deg heven) :
    paperGradedDerivationLieSubalgebra K deg heven :=
  ⟨(derivationOfCharacter x.val).1, (derivationOfCharacter x.val).2⟩

private lemma toLieSubalg_injective : Function.Injective
    (toLieSubalg : EvenAltCharacter K deg heven → paperGradedDerivationLieSubalgebra K deg heven) :=
  fun x y h ↦ EvenAltCharacter.ext <| by
    rw [← (derivationEquivCharacter K deg).apply_symm_apply x.val,
      ← (derivationEquivCharacter K deg).apply_symm_apply y.val]
    exact congrArg (fun d ↦ charOfDerivation ⟨d.1, d.2⟩) h

private lemma toLieSubalg_add (x y : EvenAltCharacter K deg heven) :
    toLieSubalg (x + y) = toLieSubalg x + toLieSubalg y :=
  Subtype.ext <| congrArg Subtype.val ((derivationEquivCharacter K deg).symm.map_add x.val y.val)

private lemma toLieSubalg_smul (r : K) (x : EvenAltCharacter K deg heven) :
    toLieSubalg (r • x) = r • toLieSubalg x :=
  Subtype.ext <| congrArg Subtype.val ((derivationEquivCharacter K deg).symm.map_smul r x.val)

private lemma toLieSubalg_lie (x y : EvenAltCharacter K deg heven) :
    toLieSubalg ⁅x, y⁆ = ⁅toLieSubalg x, toLieSubalg y⁆ :=
  Subtype.ext <| congrArg Subtype.val <| (derivationEquivCharacter K deg).symm_apply_apply
    ⟨(derivationOfCharacter x.val).1 ∘ₗ (derivationOfCharacter y.val).1 -
      (derivationOfCharacter y.val).1 ∘ₗ (derivationOfCharacter x.val).1,
      commutator_mem_paperGradedDerivationSubmodule_of_even heven
        (derivationOfCharacter x.val).2 (derivationOfCharacter y.val).2⟩

/-- `LieRing` instance on `EvenAltCharacter K deg heven` via `charBracketCharacter`. -/
noncomputable instance instLieRing : LieRing (EvenAltCharacter K deg heven) where
  add_lie _ _ _ := by
    apply toLieSubalg_injective
    rw [toLieSubalg_lie, toLieSubalg_add, add_lie, toLieSubalg_add, toLieSubalg_lie,
      toLieSubalg_lie]
  lie_add _ _ _ := by
    apply toLieSubalg_injective
    rw [toLieSubalg_lie, toLieSubalg_add, lie_add, toLieSubalg_add, toLieSubalg_lie,
      toLieSubalg_lie]
  lie_self _ := by
    apply toLieSubalg_injective
    rw [toLieSubalg_lie, lie_self]
    exact Subtype.ext <| congrArg Subtype.val (derivationEquivCharacter K deg).symm.map_zero.symm
  leibniz_lie _ _ _ := by
    apply toLieSubalg_injective
    rw [toLieSubalg_lie, toLieSubalg_lie, toLieSubalg_add, toLieSubalg_lie, toLieSubalg_lie,
      toLieSubalg_lie, toLieSubalg_lie, leibniz_lie]

/-- `LieAlgebra K` instance on `EvenAltCharacter K deg heven`. -/
noncomputable instance instLieAlgebra :
    LieAlgebra K (EvenAltCharacter K deg heven) where
  lie_smul _ _ _ := by
    apply toLieSubalg_injective
    rw [toLieSubalg_lie, toLieSubalg_smul, lie_smul, toLieSubalg_smul, toLieSubalg_lie]
end EvenAltCharacter

variable (K) in
/-- `K`-Lie algebra isomorphism between `paperGradedDerivationLieSubalgebra K deg heven` and
`EvenAltCharacter K deg heven`. -/
noncomputable def derivationLieEquivCharacter
    (deg : G →* Multiplicative ℤ) (heven : ∀ g : G, Even (degVal deg g)) :
    paperGradedDerivationLieSubalgebra K deg heven ≃ₗ⁅K⁆ EvenAltCharacter K deg heven where
  toFun d := ⟨charOfDerivation ⟨d.1, d.2⟩⟩
  invFun χ := ⟨(derivationOfCharacter χ.val).1, (derivationOfCharacter χ.val).2⟩
  left_inv d := Subtype.ext <| congrArg Subtype.val
    ((derivationEquivCharacter K deg).symm_apply_apply ⟨d.1, d.2⟩)
  right_inv χ := EvenAltCharacter.ext ((derivationEquivCharacter K deg).apply_symm_apply χ.val)
  map_add' d₁ d₂ := EvenAltCharacter.ext <|
    ((derivationEquivCharacter K deg).map_add ⟨d₁.1, d₁.2⟩ ⟨d₂.1, d₂.2⟩)
  map_smul' r d := EvenAltCharacter.ext <|
    ((derivationEquivCharacter K deg).map_smul r ⟨d.1, d.2⟩)
  map_lie' {d₁ d₂} := EvenAltCharacter.ext <| LocallyFiniteAltCharacter.ext_pos fun a g ↦ by
    rw [EvenAltCharacter.bracket_val, charBracketCharacter_evalPair, charOfDerivation_evalPair_pos]
    exact coeff_commutator_eq_charBracket ⟨d₁.1, d₁.2⟩ ⟨d₂.1, d₂.2⟩ a g

@[simp] theorem derivationLieEquivCharacter_apply_val (deg : G →* Multiplicative ℤ)
    (heven : ∀ g : G, Even (degVal deg g)) (d : paperGradedDerivationLieSubalgebra K deg heven) :
    (derivationLieEquivCharacter K deg heven d).val = charOfDerivation ⟨d.1, d.2⟩ := by rfl

variable (K) in
/-- **Odd-degree counterexample to ordinary commutator closure**: on the finitely generated group
`Equiv.Perm (Fin 3) × Multiplicative ℤ` graded by the second projection over any characteristic-zero
commutative ring `K` (including `ℂ`), there exist two paper graded derivations `d₁, d₂` whose
ordinary commutator `d₁ ∘ₗ d₂ - d₂ ∘ₗ d₁` fails `IsPaperGradedDerivation`. -/
theorem commutator_not_isPaperGradedDerivation_witness [CharZero K] :
    let deg := MonoidHom.snd (Equiv.Perm (Fin 3)) (Multiplicative ℤ)
    ∃ d₁ d₂ : paperGradedDerivationSubmodule K deg,
      ¬ IsPaperGradedDerivation K deg (d₁.1 ∘ₗ d₂.1 - d₂.1 ∘ₗ d₁.1) := by
  classical
  intro deg
  let G0 := Equiv.Perm (Fin 3) × Multiplicative ℤ
  let a₁ : G0 := (Equiv.swap 0 1, Multiplicative.ofAdd 1)
  let a₂ : G0 := (Equiv.swap 1 2, Multiplicative.ofAdd 1)
  have ha₁ : single a₁ (1 : K) ∈ gradeByDeg K deg 1 :=
    single_mem_gradeByDeg_of_eq deg (show degVal deg a₁ = 1 from rfl) 1
  have ha₂ : single a₂ (1 : K) ∈ gradeByDeg K deg 1 :=
    single_mem_gradeByDeg_of_eq deg (show degVal deg a₂ = 1 from rfl) 1
  let D₁ := TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 (single a₁ (1 : K))
  let D₂ := TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 (single a₂ (1 : K))
  have hD₁ := (isGradedDerivation_one_iff_isPaperGradedDerivation.mp
    (TauCeti.isGradedDerivation_innerGradedDerivation ha₁)).1
  have hD₂ := (isGradedDerivation_one_iff_isPaperGradedDerivation.mp
    (TauCeti.isGradedDerivation_innerGradedDerivation ha₂)).1
  refine ⟨⟨D₁, hD₁⟩, ⟨D₂, hD₂⟩, fun hcomm ↦ ?_⟩
  let z : G0 := (1, Multiplicative.ofAdd 1)
  have heq := isPaperGradedDerivation_iff_single.mp hcomm a₁ z
  have eval_D (a b : G0) : TauCeti.innerGradedDerivation (gradeByDeg K deg) 1
      (single a (1 : K)) (single b 1) =
        single (a * b) 1 - (degVal deg b).negOnePow • single (b * a) 1 := by
    rw [TauCeti.innerGradedDerivation_apply_of_mem _ 1 _ (single_mem_gradeByDeg deg b 1),
      one_mul, single_mul_single, single_mul_single, one_mul]
  have hd_even (a b : G0) (hb : (degVal deg b).negOnePow = 1) :
      TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 (single a (1 : K)) (single b 1) =
        single (a * b) 1 - single (b * a) 1 := by rw [eval_D, hb, one_smul]
  have hd_odd (a b : G0) (hb : (degVal deg b).negOnePow = -1) :
      TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 (single a (1 : K)) (single b 1) =
        single (a * b) 1 + single (b * a) 1 := by
    rw [eval_D, hb, Units.neg_smul, one_smul, sub_neg_eq_add]
  let target : G0 := (Equiv.swap 1 2, Multiplicative.ofAdd 4)
  have hcoeff := congrArg (fun x ↦ x.coeff target) heq
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, show degVal deg a₁ = 1 from rfl,
    show (1 : ℤ).negOnePow = -1 by decide, Units.neg_smul, one_smul, ← sub_eq_add_neg] at hcoeff
  rw [hd_even a₁ (a₁ * z) (by decide), hd_even a₂ (a₁ * z) (by decide), map_sub, map_sub,
    hd_odd a₂ (a₁ * (a₁ * z)) (by decide), hd_odd a₂ (a₁ * z * a₁) (by decide),
    hd_odd a₁ (a₂ * (a₁ * z)) (by decide), hd_odd a₁ (a₁ * z * a₂) (by decide),
    hd_odd a₂ a₁ (by decide), hd_odd a₁ a₁ (by decide),
    hd_odd a₂ z (by decide), hd_odd a₁ z (by decide),
    map_add, map_add, map_add, map_add,
    hd_even a₁ (a₂ * a₁) (by decide), hd_even a₁ (a₁ * a₂) (by decide),
    hd_even a₂ (a₁ * a₁) (by decide),
    hd_even a₁ (a₂ * z) (by decide), hd_even a₁ (z * a₂) (by decide),
    hd_even a₂ (a₁ * z) (by decide), hd_even a₂ (z * a₁) (by decide)] at hcoeff
  simp only [add_mul, sub_mul, mul_add, mul_sub, single_mul_single, one_mul,
    coeff_add, coeff_sub, Finsupp.add_apply, Finsupp.sub_apply, coeff_single,
    Finsupp.single_apply] at hcoeff
  have mk_eq {x : G0} (h1 : x.1 = target.1) (h2 : Multiplicative.toAdd x.2 = 4) : x = target :=
    Prod.ext h1 (Multiplicative.toAdd.injective h2)
  have mk_ne {x : G0} (h1 : x.1 ≠ target.1) : x ≠ target := fun h ↦ h1 (congrArg Prod.fst h)
  simp only [mk_eq (x := a₂ * (a₁ * (a₁ * z))) (by decide) (by decide),
    mk_eq (x := a₁ * (a₁ * z) * a₂) (by decide) (by decide),
    mk_eq (x := a₂ * (a₁ * z * a₁)) (by decide) (by decide),
    mk_eq (x := a₁ * z * a₁ * a₂) (by decide) (by decide),
    mk_ne (x := a₁ * (a₂ * (a₁ * z))) (by decide),
    mk_eq (x := a₂ * (a₁ * z) * a₁) (by decide) (by decide),
    mk_eq (x := a₁ * (a₁ * z * a₂)) (by decide) (by decide),
    mk_ne (x := a₁ * z * a₂ * a₁) (by decide),
    mk_ne (x := a₁ * (a₂ * a₁) * z) (by decide),
    mk_eq (x := a₂ * a₁ * a₁ * z) (by decide) (by decide),
    mk_eq (x := a₁ * (a₁ * a₂) * z) (by decide) (by decide),
    mk_ne (x := a₁ * a₂ * a₁ * z) (by decide),
    mk_eq (x := a₂ * (a₁ * a₁) * z) (by decide) (by decide),
    mk_eq (x := a₁ * a₁ * a₂ * z) (by decide) (by decide),
    mk_eq (x := a₁ * (a₁ * (a₂ * z))) (by decide) (by decide),
    mk_ne (x := a₁ * (a₂ * z * a₁)) (by decide),
    mk_eq (x := a₁ * (a₁ * (z * a₂))) (by decide) (by decide),
    mk_ne (x := a₁ * (z * a₂ * a₁)) (by decide),
    mk_ne (x := a₁ * (a₂ * (z * a₁))) (by decide),
    mk_eq (x := a₁ * (z * a₁ * a₂)) (by decide) (by decide),
    ↓reduceIte] at hcoeff
  have hfour : ((4 : ℕ) : K) = 0 := by
    rw [show ((4 : ℕ) : K) = 4 from by norm_num]; linear_combination hcoeff
  exact (Nat.cast_ne_zero.mpr (by decide : 4 ≠ 0)) hfour

/-- The counterexample group `Equiv.Perm (Fin 3) × Multiplicative ℤ` is finitely generated. -/
theorem group_fg_perm3_prod_int : Group.FG (Equiv.Perm (Fin 3) × Multiplicative ℤ) := by
  classical
  let S : Finset (Equiv.Perm (Fin 3) × Multiplicative ℤ) :=
    insert (1, Multiplicative.ofAdd (1 : ℤ))
      (Finset.univ.image fun σ : Equiv.Perm (Fin 3) ↦ (σ, (1 : Multiplicative ℤ)))
  refine Group.fg_iff.mpr ⟨(S : Set _), eq_top_iff.mpr fun p _ ↦ ?_, S.finite_toSet⟩
  let H := Subgroup.closure (S : Set (Equiv.Perm (Fin 3) × Multiplicative ℤ))
  have hp1 : (p.1, (1 : Multiplicative ℤ)) ∈ H := Subgroup.subset_closure <|
    Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ p.1)))
  have hz : ((1 : Equiv.Perm (Fin 3)), Multiplicative.ofAdd (1 : ℤ)) ∈ H :=
    Subgroup.subset_closure <| Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  have hp2 : ((1 : Equiv.Perm (Fin 3)), p.2) ∈ H := by
    rw [show ((1 : Equiv.Perm (Fin 3)), p.2) =
        ((1 : Equiv.Perm (Fin 3)), Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd p.2 from
      Prod.ext (by simp) (by
        change p.2 = (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd p.2
        rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd])]
    exact H.zpow_mem hz _
  rw [show p = (p.1, (1 : Multiplicative ℤ)) * ((1 : Equiv.Perm (Fin 3)), p.2) from
    Prod.ext (mul_one p.1).symm (one_mul p.2).symm]
  exact H.mul_mem hp1 hp2

variable (K) in
/-- Standing-assumption-explicit odd-degree counterexample to ordinary commutator closure on a
finitely generated group (`Group.FG G`). -/
theorem commutator_not_isPaperGradedDerivation_on_fg_group [CharZero K] :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G) (deg : G →* Multiplicative ℤ)
      (d₁ d₂ : paperGradedDerivationSubmodule K deg),
      ¬ IsPaperGradedDerivation K deg (d₁.1 ∘ₗ d₂.1 - d₂.1 ∘ₗ d₁.1) := by
  obtain ⟨d₁, d₂, h⟩ := commutator_not_isPaperGradedDerivation_witness K
  exact ⟨Equiv.Perm (Fin 3) × Multiplicative ℤ, inferInstance, group_fg_perm3_prod_int,
    MonoidHom.snd _ _, d₁, d₂, h⟩

end CharacterBracket
end Papers.arxiv_2503_21784
