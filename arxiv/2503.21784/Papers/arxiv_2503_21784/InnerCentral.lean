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

public import Papers.arxiv_2503_21784.Characters

import Mathlib.GroupTheory.Subgroup.Center

/-!
# Inner and Central Graded Derivations

This module formalizes Sections 3.1 and 3.2 of Arutyunov and Muravev, *"Description of the
structure of DG--algebras via characters on a groupoid"* (`arXiv:2503.21784v6`, `cimart.tex`): inner
graded derivations `innerPaperDerivation`, their alternating coboundary characters `altInnerChar`,
graded group characters `IsGradedGroupCharacter`, central graded derivations `centralDerivation`,
the sharp non-innerness theorem on even-degree loops, Lie subalgebras under even gradings, and
compiled-source sharpness witnesses.

## Main declarations

- **Inner graded derivations and alternating characters**:
  `Papers.«arxiv-2503.21784».elemOfSigned`, `Papers.«arxiv-2503.21784».innerPaperDerivation`,
  `Papers.«arxiv-2503.21784».isPaperGradedDerivation_innerGradedDerivation`,
  `Papers.«arxiv-2503.21784».isPaperGradedDerivation_innerPaperDerivation`,
  `Papers.«arxiv-2503.21784».coboundaryGammaChar_loop_eq_zero`,
  `Papers.«arxiv-2503.21784».altInnerChar`, `Papers.«arxiv-2503.21784».altInnerChar_loop_eq_zero`,
  `Papers.«arxiv-2503.21784».charOfDerivation_innerPaperDerivation`,
  `Papers.«arxiv-2503.21784».derivationOfCharacter_altInnerChar`,
  `Papers.«arxiv-2503.21784».charOfDerivation_innerGradedDerivation_loop_eq_zero`,
  `Papers.«arxiv-2503.21784».coboundaryGammaChar_ne_innerPaperDerivation_witness`.
- **Graded group characters and central derivations**:
  `Papers.«arxiv-2503.21784».IsGradedGroupCharacter`,
  `Papers.«arxiv-2503.21784».gradedGroupCharacterSubmodule`,
  `Papers.«arxiv-2503.21784».centralDerivation`,
  `Papers.«arxiv-2503.21784».isPaperGradedDerivation_centralDerivation`,
  `Papers.«arxiv-2503.21784».charOfDerivation_centralDerivation_evalPair_pos`,
  `Papers.«arxiv-2503.21784».charOfDerivation_centralDerivation_evalPair_shifted`,
  `Papers.«arxiv-2503.21784».charOfDerivation_centralDerivation_mkLoop`,
  `Papers.«arxiv-2503.21784».centralDerivation_not_inner_of_exists_even`,
  `Papers.«arxiv-2503.21784».centralDerivation_ne_innerPaperDerivation_of_exists_even`,
  `Papers.«arxiv-2503.21784».centralDerivation_eq_innerPaperDerivation_witness`,
  `Papers.«arxiv-2503.21784».innerDerivationLieSubalgebra`,
  `Papers.«arxiv-2503.21784».centralDerivationLieSubalgebra`.

## Source correspondence

- Section 3.1 and Proposition 3.1: `elemOfSigned`, `innerPaperDerivation`,
  `isPaperGradedDerivation_innerPaperDerivation`, `coboundaryGammaChar_loop_eq_zero`,
  `altInnerChar`, `altInnerChar_loop_eq_zero`, `charOfDerivation_innerPaperDerivation`,
  `derivationOfCharacter_altInnerChar`.
- Section 3.2, Definitions 3.2–3.3, and Propositions 3.4–3.5: `IsGradedGroupCharacter`,
  `gradedGroupCharacterSubmodule`, `centralDerivation`,
  `isPaperGradedDerivation_centralDerivation`, `charOfDerivation_centralDerivation_mkLoop`,
  `centralDerivation_not_inner_of_exists_even`, `innerDerivationLieSubalgebra`,
  `centralDerivationLieSubalgebra`.

## Formalization notes

- **Raw coboundary character in Section 3.1**: `coboundaryGammaChar K deg a` is not
  sign-alternating on `±G`, so its positive-support expansion `∑ᶠ h, single h (χ^a(pos h, pos g))`
  need not recover `innerPaperDerivation K deg a (single g 1)` when `|g|` is odd
  (`coboundaryGammaChar_ne_innerPaperDerivation_witness`). Passing to the sign-alternating
  character `altInnerChar K deg a` (`χ^a - χ^{-a}`) restores the exact correspondence.
- **Unqualified non-innerness in Section 3.2 (Proposition 3.5)**: requiring
  `centralDerivation K τ z ≠ 0` alone does not prevent a central derivation from being inner when
  `τ` vanishes on all even-degree elements (`centralDerivation_eq_innerPaperDerivation_witness` on
  `Multiplicative ℤ` with `deg = MonoidHom.id`); assuming `∃ g : G, Even (degVal deg g) ∧ τ g ≠ 0`
  yields the sharp non-innerness theorem (`centralDerivation_not_inner_of_exists_even`).
-/

public section

open CategoryTheory MonoidAlgebra

namespace Papers.arxiv_2503_21784

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma units_smul_mul {K G : Type*} [Ring K] [Group G]
    (u : ℤˣ) (x y : MonoidAlgebra K G) : (u • x) * y = u • (x * y) := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

private lemma mul_units_smul {K G : Type*} [Ring K] [Group G]
    (u : ℤˣ) (x y : MonoidAlgebra K G) : x * (u • y) = u • (x * y) := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-! ### 1. Inner graded derivations and alternating coboundary characters -/

section ElemOfSigned
variable (K : Type*) [CommRing K] {G : Type*}

/-- Signed group-algebra basis element `a.1 • single a.2 1` associated to `a ∈ ±G`. -/
noncomputable def elemOfSigned (a : SignedGroup G) : MonoidAlgebra K G :=
  a.1 • single a.2 (1 : K)

theorem elemOfSigned_def (a : SignedGroup G) :
    elemOfSigned K a = a.1 • single a.2 (1 : K) := by rfl

@[simp] theorem elemOfSigned_pos (g : G) : elemOfSigned K (pos g) = single g 1 := by
  rw [elemOfSigned_def, pos_fst, pos_snd, one_smul]

@[simp] theorem elemOfSigned_neg (g : G) : elemOfSigned K (neg g) = -single g 1 := by
  rw [elemOfSigned_def, neg_fst, neg_snd, Units.neg_smul, one_smul]

@[simp] theorem elemOfSigned_negSign (a : SignedGroup G) :
    elemOfSigned K (negSign a) = -elemOfSigned K a := by
  rw [elemOfSigned_def, elemOfSigned_def, negSign_fst, negSign_snd, Units.neg_smul]

end ElemOfSigned

section InnerGraded
variable {K : Type*} [CommRing K] {G : Type*} [Group G]

variable (K) in
/-- Inner graded derivation `x ↦ [a, x]_grad` associated to a signed group element `a ∈ ±G`. -/
noncomputable def innerPaperDerivation (deg : G →* Multiplicative ℤ) (a : SignedGroup G) :
    MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G :=
  TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 (elemOfSigned K a)

theorem innerPaperDerivation_def (deg : G →* Multiplicative ℤ) (a : SignedGroup G) :
    innerPaperDerivation K deg a =
      TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 (elemOfSigned K a) := by rfl

/-- Evaluation of `innerPaperDerivation K deg a` on `x ∈ gradeByDeg K deg i`. -/
theorem innerPaperDerivation_apply_of_mem (deg : G →* Multiplicative ℤ) (a : SignedGroup G)
    {i : ℤ} {x : MonoidAlgebra K G} (hx : x ∈ gradeByDeg K deg i) :
    innerPaperDerivation K deg a x =
      elemOfSigned K a * x - i.negOnePow • (x * elemOfSigned K a) := by
  rw [innerPaperDerivation_def,
    TauCeti.innerGradedDerivation_apply_of_mem (gradeByDeg K deg) 1 _ hx, one_mul]

@[simp] theorem innerPaperDerivation_single (deg : G →* Multiplicative ℤ) (a : SignedGroup G)
    (g : G) :
    innerPaperDerivation K deg a (single g (1 : K)) =
      a.1 • single (a.2 * g) 1 - (a.1 * (degVal deg g).negOnePow) • single (g * a.2) 1 := by
  rw [innerPaperDerivation_apply_of_mem deg a (single_mem_gradeByDeg deg g 1), elemOfSigned_def,
    units_smul_mul, mul_units_smul, smul_smul, single_mul_single, single_mul_single, one_mul,
    mul_comm (degVal deg g).negOnePow a.1]

/-- For every (not necessarily homogeneous) `x : MonoidAlgebra K G`, the degree-`1` inner graded
commutator `TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x` is a paper graded derivation. -/
theorem isPaperGradedDerivation_innerGradedDerivation (deg : G →* Multiplicative ℤ)
    (x : MonoidAlgebra K G) :
    IsPaperGradedDerivation K deg (TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x) := by
  refine isPaperGradedDerivation_iff_single.mpr fun g₂ g₁ ↦ ?_
  rw [TauCeti.innerGradedDerivation_apply_of_mem _ 1 x (single_mem_gradeByDeg deg (g₂ * g₁) 1),
    TauCeti.innerGradedDerivation_apply_of_mem _ 1 x (single_mem_gradeByDeg deg g₂ 1),
    TauCeti.innerGradedDerivation_apply_of_mem _ 1 x (single_mem_gradeByDeg deg g₁ 1)]
  simp only [one_mul, degVal_mul, Int.negOnePow_add]
  have hmul : single (g₂ * g₁) (1 : K) = single g₂ 1 * single g₁ 1 := by
    rw [single_mul_single, one_mul]
  rw [hmul]
  rcases Int.units_eq_one_or (degVal deg g₂).negOnePow with h2 | h2 <;>
    rcases Int.units_eq_one_or (degVal deg g₁).negOnePow with h1 | h1 <;>
    simp only [h2, h1, mul_one, mul_neg, neg_neg, one_smul, Units.neg_smul] <;>
    noncomm_ring

/-- Every `innerPaperDerivation K deg a` satisfies `IsPaperGradedDerivation K deg`. -/
theorem isPaperGradedDerivation_innerPaperDerivation (deg : G →* Multiplicative ℤ)
    (a : SignedGroup G) :
    IsPaperGradedDerivation K deg (innerPaperDerivation K deg a) :=
  isPaperGradedDerivation_innerGradedDerivation deg (elemOfSigned K a)

variable (K) in
/-- Every coboundary character `coboundaryGammaChar K deg a` vanishes on every loop in `Γ`. -/
theorem coboundaryGammaChar_loop_eq_zero (deg : G →* Multiplicative ℤ) (a : SignedGroup G)
    (x : GammaObj deg) (f : x ⟶ x) :
    (coboundaryGammaChar K deg a).toFun f = 0 := by
  classical
  rw [GammaCharacter.toFun_eq_evalPair, coboundaryGammaChar_evalPair, f.source_eq, f.target_eq,
    sub_self]

private lemma coboundaryGammaChar_negSign_fst (deg : G →* Multiplicative ℤ)
    (a u v : SignedGroup G) :
    (coboundaryGammaChar K deg a).evalPair (negSign u) v =
      (coboundaryGammaChar K deg (negSign a)).evalPair u v := by
  classical
  have hiff (x : SignedGroup G) : negSign x = a ↔ x = negSign a :=
    ⟨fun h ↦ by rw [← h, negSign_negSign], fun h ↦ by rw [h, negSign_negSign]⟩
  simp only [coboundaryGammaChar_evalPair, signedTarget_negSign_fst, signedSource_negSign_fst,
    hiff]

private lemma coboundaryGammaChar_negSign_snd (deg : G →* Multiplicative ℤ)
    (a u v : SignedGroup G) :
    (coboundaryGammaChar K deg a).evalPair u (negSign v) =
      (coboundaryGammaChar K deg (negSign a)).evalPair u v := by
  classical
  have hiff (x : SignedGroup G) : negSign x = a ↔ x = negSign a :=
    ⟨fun h ↦ by rw [← h, negSign_negSign], fun h ↦ by rw [h, negSign_negSign]⟩
  simp only [coboundaryGammaChar_evalPair, signedTarget_negSign_snd, signedSource_negSign_snd,
    hiff]

variable (K) in
/-- Sign-alternating coboundary character `χ^a - χ^{-a}` on `Γ` associated to `a ∈ ±G`. -/
noncomputable def altInnerChar (deg : G →* Multiplicative ℤ) (a : SignedGroup G) :
    LocallyFiniteAltCharacter K deg where
  toGammaCharacter := coboundaryGammaChar K deg a - coboundaryGammaChar K deg (negSign a)
  locallyFinite' v := by
    refine ((isLocallyFiniteCharacter_coboundaryGammaChar (K := K) deg a v).union
      (isLocallyFiniteCharacter_coboundaryGammaChar (K := K) deg (negSign a) v)).subset
      fun u hu ↦ ?_
    by_contra hnot
    have ha : (coboundaryGammaChar K deg a).evalPair u v = 0 :=
      Classical.not_not.mp fun h ↦ hnot (Or.inl h)
    have hna : (coboundaryGammaChar K deg (negSign a)).evalPair u v = 0 :=
      Classical.not_not.mp fun h ↦ hnot (Or.inr h)
    exact hu (by simp [GammaCharacter.sub_evalPair, ha, hna])
  alt' u v := by
    simp only [GammaCharacter.sub_evalPair, coboundaryGammaChar_negSign_fst,
      coboundaryGammaChar_negSign_snd, negSign_negSign]
    constructor <;> abel

theorem altInnerChar_toGammaCharacter (deg : G →* Multiplicative ℤ) (a : SignedGroup G) :
    (altInnerChar K deg a).toGammaCharacter =
      coboundaryGammaChar K deg a - coboundaryGammaChar K deg (negSign a) := by rfl

theorem altInnerChar_evalPair (deg : G →* Multiplicative ℤ) (a u v : SignedGroup G) :
    (altInnerChar K deg a).evalPair u v =
      (coboundaryGammaChar K deg a).evalPair u v -
        (coboundaryGammaChar K deg (negSign a)).evalPair u v := by rfl

/-- `altInnerChar K deg a` vanishes on every loop `f : x ⟶ x` in `Γ`. -/
theorem altInnerChar_loop_eq_zero (deg : G →* Multiplicative ℤ) (a : SignedGroup G)
    (x : GammaObj deg) (f : x ⟶ x) :
    (altInnerChar K deg a).toGammaCharacter.toFun f = 0 := by
  rw [altInnerChar_toGammaCharacter, GammaCharacter.sub_toFun,
    coboundaryGammaChar_loop_eq_zero, coboundaryGammaChar_loop_eq_zero, sub_zero]

private lemma units_coeff_match (u v : ℤˣ) (p q : Prop) [Decidable p] [Decidable q] :
    (u • (if p then (1 : K) else 0) - v • (if q then (1 : K) else 0)) =
      ((if u = 1 ∧ p then (1 : K) else 0) - (if v = 1 ∧ q then (1 : K) else 0)) -
        ((if u = -1 ∧ p then (1 : K) else 0) - (if v = -1 ∧ q then (1 : K) else 0)) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;>
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- The character attached by `charOfDerivation` to `innerPaperDerivation K deg a` is
`altInnerChar K deg a`. -/
theorem charOfDerivation_innerPaperDerivation (deg : G →* Multiplicative ℤ)
    (a : SignedGroup G) :
    charOfDerivation ⟨innerPaperDerivation K deg a,
      mem_paperGradedDerivationSubmodule.mpr
        (isPaperGradedDerivation_innerPaperDerivation deg a)⟩ =
      altInnerChar K deg a := by
  classical
  refine LocallyFiniteAltCharacter.ext_pos fun h g ↦ ?_
  rw [charOfDerivation_evalPair_pos, innerPaperDerivation_single, coeff_sub, coeff_smul,
    coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply, coeff_single,
    coeff_single, Finsupp.single_apply, Finsupp.single_apply, altInnerChar_evalPair,
    coboundaryGammaChar_evalPair, coboundaryGammaChar_evalPair]
  have ht1 : signedTarget (pos h) (pos g) = a ↔ a.1 = 1 ∧ a.2 * g = h := by
    rw [Prod.ext_iff, signedTarget_fst, signedTarget_snd, pos_fst, pos_snd, pos_fst, pos_snd,
      inv_one, mul_one, eq_comm (a := 1), mul_inv_eq_iff_eq_mul, eq_comm (a := a.2 * g)]
  have hs1 : signedSource deg (pos h) (pos g) = a ↔
      a.1 * (degVal deg g).negOnePow = 1 ∧ g * a.2 = h := by
    rw [Prod.ext_iff, signedSource_fst, signedSource_snd, pos_fst, pos_snd, pos_fst, pos_snd,
      inv_one, mul_one, mul_one, one_mul, inv_mul_eq_iff_eq_mul, eq_comm (a := g * a.2)]
    refine and_congr_left fun _ ↦ ?_
    rcases Int.units_eq_one_or a.1 with h1 | h1 <;>
      rcases Int.units_eq_one_or (degVal deg g).negOnePow with h2 | h2 <;> simp [h1, h2]
  have ht2 : signedTarget (pos h) (pos g) = negSign a ↔ a.1 = -1 ∧ a.2 * g = h := by
    rw [Prod.ext_iff, signedTarget_fst, signedTarget_snd, pos_fst, pos_snd, pos_fst, pos_snd,
      negSign_fst, negSign_snd, inv_one, mul_one, mul_inv_eq_iff_eq_mul, eq_comm (a := a.2 * g)]
    refine and_congr_left fun _ ↦ ?_
    rcases Int.units_eq_one_or a.1 with h1 | h1 <;> simp [h1]
  have hs2 : signedSource deg (pos h) (pos g) = negSign a ↔
      a.1 * (degVal deg g).negOnePow = -1 ∧ g * a.2 = h := by
    rw [Prod.ext_iff, signedSource_fst, signedSource_snd, pos_fst, pos_snd, pos_fst, pos_snd,
      negSign_fst, negSign_snd, inv_one, mul_one, mul_one, one_mul, inv_mul_eq_iff_eq_mul,
      eq_comm (a := g * a.2)]
    refine and_congr_left fun _ ↦ ?_
    rcases Int.units_eq_one_or a.1 with h1 | h1 <;>
      rcases Int.units_eq_one_or (degVal deg g).negOnePow with h2 | h2 <;> simp [h1, h2]
  simp only [ht1, hs1, ht2, hs2]
  exact units_coeff_match a.1 (a.1 * (degVal deg g).negOnePow) (a.2 * g = h) (g * a.2 = h)

/-- `derivationOfCharacter` sends `altInnerChar K deg a` back to `innerPaperDerivation K deg a`.
-/
theorem derivationOfCharacter_altInnerChar (deg : G →* Multiplicative ℤ) (a : SignedGroup G) :
    (derivationOfCharacter (altInnerChar K deg a)).1 = innerPaperDerivation K deg a := by
  have h := (derivationEquivCharacter K deg).symm_apply_apply ⟨innerPaperDerivation K deg a,
    mem_paperGradedDerivationSubmodule.mpr (isPaperGradedDerivation_innerPaperDerivation deg a)⟩
  rw [derivationEquivCharacter_apply, derivationEquivCharacter_symm_apply,
    charOfDerivation_innerPaperDerivation] at h
  exact congrArg Subtype.val h

/-- Group-element sum expansion of `innerPaperDerivation K deg a` via `altInnerChar K deg a`. -/
theorem innerPaperDerivation_single_eq_sum (deg : G →* Multiplicative ℤ) (a : SignedGroup G)
    (g : G) :
    innerPaperDerivation K deg a (single g 1) =
      ∑ᶠ h : G, single h ((altInnerChar K deg a).evalPair (pos h) (pos g)) := by
  rw [← derivationOfCharacter_altInnerChar, derivationOfCharacter_single]

/-- For every `x : MonoidAlgebra K G`, the character attached to
`TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x` vanishes on every loop `f : b ⟶ b` in `Γ`.
-/
theorem charOfDerivation_innerGradedDerivation_loop_eq_zero (deg : G →* Multiplicative ℤ)
    (x : MonoidAlgebra K G) (b : GammaObj deg) (f : b ⟶ b) :
    (charOfDerivation ⟨TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x,
      mem_paperGradedDerivationSubmodule.mpr
        (isPaperGradedDerivation_innerGradedDerivation deg x)⟩).toGammaCharacter.toFun f = 0 := by
  obtain ⟨hf1, heven, hcent⟩ := loop_characterization f
  let D : paperGradedDerivationSubmodule K deg :=
    ⟨TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x,
      mem_paperGradedDerivationSubmodule.mpr
        (isPaperGradedDerivation_innerGradedDerivation deg x)⟩
  change (charOfDerivation D).toGammaCharacter.toFun f = 0
  rw [GammaCharacter.toFun_eq_evalPair]
  change (charOfDerivation D).evalPair (GammaHom.val f).1 (GammaHom.val f).2 = 0
  rw [charOfDerivation_evalPair]
  change ((GammaHom.val f).1.1 * (GammaHom.val f).2.1) •
    (TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x
      (single (GammaHom.val f).2.2 1)).coeff (GammaHom.val f).1.2 = 0
  rw [TauCeti.innerGradedDerivation_apply_of_mem _ 1 x
      (single_mem_gradeByDeg deg (GammaHom.val f).2.2 1),
    one_mul, Int.negOnePow_even _ heven, one_smul, coeff_sub, Finsupp.sub_apply,
    coeff_mul_single_apply, coeff_single_mul_apply, mul_one, one_mul,
    congrArg Prod.snd hf1, Prod.snd_mul, mul_inv_cancel_right,
    ← (Subgroup.mem_centralizer_singleton_iff.mp hcent).eq, inv_mul_cancel_left, sub_self,
    smul_zero]

variable (K) in
/-- **Counterexample for raw `coboundaryGammaChar`**: over any characteristic-zero commutative
ring `K`, on `G = Multiplicative ℤ` with `deg = MonoidHom.id`, `a = pos (Multiplicative.ofAdd 1)`,
and `g = Multiplicative.ofAdd 1`, the positive-support sum over `coboundaryGammaChar K deg a` has
coefficient `1` at `Multiplicative.ofAdd 2`, whereas `innerPaperDerivation K deg a (single g 1)`
has coefficient `2`. -/
theorem coboundaryGammaChar_ne_innerPaperDerivation_witness [CharZero K] :
    let deg : Multiplicative ℤ →* Multiplicative ℤ := MonoidHom.id _
    let a : SignedGroup (Multiplicative ℤ) := pos (Multiplicative.ofAdd 1)
    let g : Multiplicative ℤ := Multiplicative.ofAdd 1
    (∑ᶠ h : Multiplicative ℤ,
      single h ((coboundaryGammaChar K deg a).evalPair (pos h) (pos g))) ≠
      innerPaperDerivation K deg a (single g 1) := by
  classical
  intro deg a g hEq
  let target : Multiplicative ℤ := Multiplicative.ofAdd 2
  let f : Multiplicative ℤ → MonoidAlgebra K (Multiplicative ℤ) :=
    fun h ↦ single h ((coboundaryGammaChar K deg a).evalPair (pos h) (pos g))
  have hfin : f.support.Finite :=
    ((isLocallyFiniteCharacter_coboundaryGammaChar (K := K) deg a (pos g)).preimage
      pos_injective.injOn).subset fun h hh h0 ↦
        hh (by change single h _ = 0; rw [h0, single_zero])
  have hL : (∑ᶠ h : Multiplicative ℤ, f h).coeff target = (1 : K) := by
    have hsub : (fun h : Multiplicative ℤ ↦ (f h).coeff target).support ⊆ hfin.toFinset :=
      fun h hh ↦ hfin.mem_toFinset.mpr fun h0 ↦ hh (by simp [h0])
    rw [finsum_eq_sum f hfin, coeff_sum, Finset.sum_apply',
      ← finsum_eq_sum_of_support_subset _ hsub, finsum_eq_single _ target]
    · dsimp only [f]
      rw [coeff_single, Finsupp.single_eq_same, coboundaryGammaChar_evalPair]
      have ht : signedTarget (pos target) (pos g) = a :=
        Prod.ext (by simp [a]) (by simp [target, g, a]; rfl)
      have hs : signedSource deg (pos target) (pos g) ≠ a := fun h ↦ by
        have h1 := congrArg Prod.fst h
        simp [show degVal deg g = 1 from rfl, a] at h1
      rw [ite_eq_left_iff.mpr (fun h ↦ (h ht).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hs h).elim), sub_zero]
    · intro x hx; dsimp only [f]; simp [coeff_single, Finsupp.single_eq_of_ne (Ne.symm hx)]
  have hR : (innerPaperDerivation K deg a (single g 1)).coeff target = (2 : K) := by
    rw [innerPaperDerivation_single, coeff_sub, coeff_smul, coeff_smul, Finsupp.sub_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, show a.2 * g = target from rfl,
      show g * a.2 = target from rfl, coeff_single, Finsupp.single_eq_same,
      show degVal deg g = 1 from rfl, show (1 : ℤ).negOnePow = -1 by decide, pos_fst, one_mul,
      one_smul, Units.neg_smul, one_smul, sub_neg_eq_add, one_add_one_eq_two]
  have h12 : (1 : K) = 2 := hL.symm.trans ((congrArg (fun x ↦ x.coeff target) hEq).trans hR)
  exact (Nat.cast_ne_zero.mpr one_ne_zero) (show ((1 : ℕ) : K) = 0 by linear_combination -h12)

end InnerGraded

/-! ### 2. Graded group characters and central graded derivations -/

section CentralDerivations
variable {K : Type*} [CommRing K] {G : Type*} [Group G]

/-- A map `τ : G → K` is a graded group character along `deg` if
`τ (a * b) = τ a + (-1)^{|a|} • τ b` for all `a, b : G`. -/
def IsGradedGroupCharacter (deg : G →* Multiplicative ℤ) (τ : G → K) : Prop :=
  ∀ a b : G, τ (a * b) = τ a + (degVal deg a).negOnePow • τ b

@[simp, grind =] theorem isGradedGroupCharacter_iff (deg : G →* Multiplicative ℤ) (τ : G → K) :
    IsGradedGroupCharacter deg τ ↔
      ∀ a b : G, τ (a * b) = τ a + (degVal deg a).negOnePow • τ b := by rfl

/-- Every graded group character vanishes at the group identity `1 : G`. -/
theorem IsGradedGroupCharacter.map_one {deg : G →* Multiplicative ℤ} {τ : G → K}
    (hτ : IsGradedGroupCharacter deg τ) : τ 1 = 0 := by
  have h := hτ 1 1
  rw [mul_one, degVal_one, Int.negOnePow_zero, one_smul] at h
  exact left_eq_add.mp h

variable (K) in
/-- The `K`-submodule of `G → K` consisting of graded group characters along `deg`. -/
def gradedGroupCharacterSubmodule (deg : G →* Multiplicative ℤ) : Submodule K (G → K) where
  carrier := { τ | IsGradedGroupCharacter deg τ }
  zero_mem' _ _ := by simp
  add_mem' {τ₁ τ₂} h₁ h₂ a b := by simp only [Pi.add_apply, h₁ a b, h₂ a b, smul_add]; abel
  smul_mem' r τ hτ a b := by
    simp only [Pi.smul_apply, hτ a b, smul_eq_mul, mul_add]
    congr 1
    rcases Int.units_eq_one_or (degVal deg a).negOnePow with h | h <;> simp [h]

theorem gradedGroupCharacterSubmodule_def (deg : G →* Multiplicative ℤ) :
    (gradedGroupCharacterSubmodule K deg : Set (G → K)) =
      { τ | IsGradedGroupCharacter deg τ } := by rfl

@[simp, grind =] theorem mem_gradedGroupCharacterSubmodule {deg : G →* Multiplicative ℤ}
    {τ : G → K} : τ ∈ gradedGroupCharacterSubmodule K deg ↔ IsGradedGroupCharacter deg τ := by rfl

variable (K) in
/-- Central graded derivation `d_z^τ : K[G] →ₗ[K] K[G]` sending `single g 1` to
`single (g * z) (τ g)`. -/
noncomputable def centralDerivation (τ : G → K) (z : G) :
    MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G :=
  (MonoidAlgebra.basis G K).constr K (fun g ↦ single (g * z) (τ g))

theorem centralDerivation_def (τ : G → K) (z : G) :
    centralDerivation K τ z =
      (MonoidAlgebra.basis G K).constr K (fun g ↦ single (g * z) (τ g)) := by rfl

@[simp] theorem centralDerivation_single (τ : G → K) (z g : G) (r : K) :
    centralDerivation K τ z (single g r) = single (g * z) (r * τ g) := by
  have hr : single g r = r • single g (1 : K) := by rw [smul_single, smul_eq_mul, mul_one]
  rw [hr, map_smul, centralDerivation_def, ← MonoidAlgebra.basis_apply,
    Module.Basis.constr_basis, smul_single, smul_eq_mul]

theorem centralDerivation_single_one (τ : G → K) (z g : G) :
    centralDerivation K τ z (single g 1) = single (g * z) (τ g) := by simp

/-- If `τ` is a graded group character and `z ∈ Subgroup.center G`, then
`centralDerivation K τ z` is a paper graded derivation. -/
theorem isPaperGradedDerivation_centralDerivation {deg : G →* Multiplicative ℤ} {τ : G → K}
    {z : G} (hτ : IsGradedGroupCharacter deg τ) (hz : z ∈ Subgroup.center G) :
    IsPaperGradedDerivation K deg (centralDerivation K τ z) := by
  refine isPaperGradedDerivation_iff_single.mpr fun g₂ g₁ ↦ ?_
  rw [centralDerivation_single_one, centralDerivation_single_one, centralDerivation_single_one,
    hτ g₂ g₁, single_add, single_mul_single, single_mul_single, one_mul, mul_one]
  have hz1 : g₂ * z * g₁ = g₂ * g₁ * z := by
    rw [mul_assoc g₂ z g₁, ← Subgroup.mem_center_iff.mp hz g₁, ← mul_assoc]
  rw [hz1, ← mul_assoc g₂ g₁ z]
  congr 1
  rcases Int.units_eq_one_or (degVal deg g₂).negOnePow with h | h <;> simp [h]

/-- Evaluation of the character of `centralDerivation K τ z` on `(pos h, pos g)`. -/
theorem charOfDerivation_centralDerivation_evalPair_pos [DecidableEq G]
    {deg : G →* Multiplicative ℤ} {τ : G → K} {z : G}
    (hτ : IsGradedGroupCharacter deg τ) (hz : z ∈ Subgroup.center G) (h g : G) :
    (charOfDerivation ⟨centralDerivation K τ z,
      mem_paperGradedDerivationSubmodule.mpr
        (isPaperGradedDerivation_centralDerivation hτ hz)⟩).evalPair (pos h) (pos g) =
      if h = g * z then τ g else 0 := by
  rw [charOfDerivation_evalPair_pos, centralDerivation_single_one, coeff_single,
    Finsupp.single_apply]
  by_cases hgz : h = g * z <;> simp [hgz, eq_comm]

/-- Evaluation of the character of `centralDerivation K τ z` on `(((-1)^{|g|}, g * z), pos g)`. -/
theorem charOfDerivation_centralDerivation_evalPair_shifted
    {deg : G →* Multiplicative ℤ} {τ : G → K} {z : G}
    (hτ : IsGradedGroupCharacter deg τ) (hz : z ∈ Subgroup.center G) (g : G) :
    (charOfDerivation ⟨centralDerivation K τ z,
      mem_paperGradedDerivationSubmodule.mpr
        (isPaperGradedDerivation_centralDerivation hτ hz)⟩).evalPair
      ((degVal deg g).negOnePow, g * z) (pos g) = (degVal deg g).negOnePow • τ g := by
  rw [charOfDerivation_evalPair, pos_fst, pos_snd, mul_one, centralDerivation_single_one,
    coeff_single, Finsupp.single_eq_same]

/-- Evaluation of the character of `centralDerivation K τ z` on `mkLoop ⟨pos z⟩ (pos g)` when
`degVal deg g` is even and `z ∈ Subgroup.center G`. -/
theorem charOfDerivation_centralDerivation_mkLoop
    {deg : G →* Multiplicative ℤ} {τ : G → K} {z : G}
    (hτ : IsGradedGroupCharacter deg τ) (hz : z ∈ Subgroup.center G) {g : G}
    (heven : Even (degVal deg g)) :
    (charOfDerivation ⟨centralDerivation K τ z,
      mem_paperGradedDerivationSubmodule.mpr
        (isPaperGradedDerivation_centralDerivation hτ hz)⟩).toGammaCharacter.toFun
      (mkLoop ⟨pos z⟩ (pos g) (by rwa [pos_snd])
        (Subgroup.mem_centralizer_singleton_iff.mpr
          (by rw [commute_iff_eq]; exact Subgroup.mem_center_iff.mp hz g))) = τ g := by
  let D : paperGradedDerivationSubmodule K deg :=
    ⟨centralDerivation K τ z,
      mem_paperGradedDerivationSubmodule.mpr (isPaperGradedDerivation_centralDerivation hτ hz)⟩
  have heven' : Even (degVal deg (pos g).2) := by rwa [pos_snd]
  have hcent : (pos g : SignedGroup G).2 ∈
      Subgroup.centralizer {(⟨pos z⟩ : GammaObj deg).toSigned.2} :=
    Subgroup.mem_centralizer_singleton_iff.mpr
      (by rw [commute_iff_eq]; exact Subgroup.mem_center_iff.mp hz g)
  change (charOfDerivation D).toGammaCharacter.toFun (mkLoop ⟨pos z⟩ (pos g) heven' hcent) = τ g
  rw [GammaCharacter.toFun_eq_evalPair, mkLoop_val]
  change (charOfDerivation D).evalPair ((⟨pos z⟩ : GammaObj deg).toSigned * pos g) (pos g) = τ g
  rw [charOfDerivation_evalPair]
  simp only [Prod.fst_mul, Prod.snd_mul, pos_fst, pos_snd, mul_one, one_smul]
  change (centralDerivation K τ z (single g 1)).coeff (z * g) = τ g
  rw [centralDerivation_single_one, coeff_single, Subgroup.mem_center_iff.mp hz g,
    Finsupp.single_eq_same]

/-- If `τ` is a graded group character, `z ∈ Subgroup.center G`, and there exists an
even-degree element `g : G` with `τ g ≠ 0`, then `centralDerivation K τ z` does not equal
`TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x` for any `x : MonoidAlgebra K G`. -/
theorem centralDerivation_not_inner_of_exists_even {deg : G →* Multiplicative ℤ} {τ : G → K}
    {z : G} (hτ : IsGradedGroupCharacter deg τ) (hz : z ∈ Subgroup.center G)
    (heven : ∃ g : G, Even (degVal deg g) ∧ τ g ≠ 0) :
    ∀ x : MonoidAlgebra K G,
      centralDerivation K τ z ≠ TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x := by
  obtain ⟨g, hg, hτg⟩ := heven
  intro x heq
  let φ : (⟨pos z⟩ : GammaObj deg) ⟶ ⟨pos z⟩ := mkLoop ⟨pos z⟩ (pos g) (by rwa [pos_snd])
    (Subgroup.mem_centralizer_singleton_iff.mpr
      (by rw [commute_iff_eq]; exact Subgroup.mem_center_iff.mp hz g))
  let D₁ : paperGradedDerivationSubmodule K deg :=
    ⟨centralDerivation K τ z,
      mem_paperGradedDerivationSubmodule.mpr (isPaperGradedDerivation_centralDerivation hτ hz)⟩
  let D₂ : paperGradedDerivationSubmodule K deg :=
    ⟨TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x,
      mem_paperGradedDerivationSubmodule.mpr
        (isPaperGradedDerivation_innerGradedDerivation deg x)⟩
  have hD : D₁ = D₂ := Subtype.ext heq
  have h1 : (charOfDerivation D₁).toGammaCharacter.toFun φ = τ g :=
    charOfDerivation_centralDerivation_mkLoop hτ hz hg
  have h2 : (charOfDerivation D₂).toGammaCharacter.toFun φ = 0 :=
    charOfDerivation_innerGradedDerivation_loop_eq_zero (K := K) deg x ⟨pos z⟩ φ
  exact hτg (h1.symm.trans ((by rw [hD] :
    (charOfDerivation D₁).toGammaCharacter.toFun φ =
      (charOfDerivation D₂).toGammaCharacter.toFun φ).trans h2))

/-- In particular, under the hypotheses of `centralDerivation_not_inner_of_exists_even`,
`centralDerivation K τ z` is not equal to `innerPaperDerivation K deg a` for any `a ∈ ±G`. -/
theorem centralDerivation_ne_innerPaperDerivation_of_exists_even {deg : G →* Multiplicative ℤ}
    {τ : G → K} {z : G} (hτ : IsGradedGroupCharacter deg τ) (hz : z ∈ Subgroup.center G)
    (heven : ∃ g : G, Even (degVal deg g) ∧ τ g ≠ 0) (a : SignedGroup G) :
    centralDerivation K τ z ≠ innerPaperDerivation K deg a := by
  rw [innerPaperDerivation_def]
  exact centralDerivation_not_inner_of_exists_even hτ hz heven (elemOfSigned K a)

variable (K) in
/-- **Counterexample without an even-degree nonvanishing hypothesis**: over any
characteristic-zero commutative ring `K`, on `G = Multiplicative ℤ` with `deg = MonoidHom.id`,
`z = ofAdd 1` in the center, and `τ g = 1 - (-1)^{|g|} • 1` (`2` on odd-degree elements and `0`
on even-degree elements), `τ` is a graded group character and `centralDerivation K τ z ≠ 0`, yet
`centralDerivation K τ z = innerPaperDerivation K deg (pos z)`. -/
theorem centralDerivation_eq_innerPaperDerivation_witness [CharZero K] :
    let deg : Multiplicative ℤ →* Multiplicative ℤ := MonoidHom.id _
    let z : Multiplicative ℤ := Multiplicative.ofAdd 1
    let τ : Multiplicative ℤ → K := fun g ↦ 1 - (degVal deg g).negOnePow • (1 : K)
    z ∈ Subgroup.center (Multiplicative ℤ) ∧
      IsGradedGroupCharacter deg τ ∧
      (∀ g : Multiplicative ℤ, Odd (degVal deg g) → τ g = 2) ∧
      (∀ g : Multiplicative ℤ, Even (degVal deg g) → τ g = 0) ∧
      centralDerivation K τ z ≠ 0 ∧
      centralDerivation K τ z = innerPaperDerivation K deg (pos z) := by
  intro deg z τ
  have hz : z ∈ Subgroup.center (Multiplicative ℤ) :=
    Subgroup.mem_center_iff.mpr fun g ↦ mul_comm g z
  have hτ : IsGradedGroupCharacter deg τ := fun a b ↦ by
    simp only [τ, degVal_mul, Int.negOnePow_add, smul_sub, ← mul_smul]
    rcases Int.units_eq_one_or (degVal deg a).negOnePow with ha | ha <;>
      rcases Int.units_eq_one_or (degVal deg b).negOnePow with hb | hb <;> simp [ha, hb]
  have hodd : ∀ g : Multiplicative ℤ, Odd (degVal deg g) → τ g = 2 := fun g hg ↦ by
    simp only [τ, Int.negOnePow_odd _ hg, Units.neg_smul, one_smul, sub_neg_eq_add,
      one_add_one_eq_two]
  have heven : ∀ g : Multiplicative ℤ, Even (degVal deg g) → τ g = 0 := fun g hg ↦ by
    simp only [τ, Int.negOnePow_even _ hg, one_smul, sub_self]
  have hne : centralDerivation K τ z ≠ 0 := fun h0 ↦ by
    let g1 : Multiplicative ℤ := Multiplicative.ofAdd 1
    have hcoeff := congrArg (fun L ↦ (L (single g1 (1 : K))).coeff (g1 * z)) h0
    rw [centralDerivation_single_one, coeff_single, Finsupp.single_eq_same, LinearMap.zero_apply,
      coeff_zero, Finsupp.zero_apply, hodd g1 ⟨0, rfl⟩] at hcoeff
    have h20 : ((2 : ℕ) : K) = 0 := by
      rw [Nat.cast_ofNat]
      exact hcoeff
    exact (Nat.cast_ne_zero.mpr (by decide : 2 ≠ 0)) h20
  have heq : centralDerivation K τ z = innerPaperDerivation K deg (pos z) := by
    refine (MonoidAlgebra.basis (Multiplicative ℤ) K).ext fun g ↦ ?_
    rw [MonoidAlgebra.basis_apply, centralDerivation_single_one, innerPaperDerivation_single,
      pos_fst, pos_snd, one_smul, one_mul, mul_comm z g]
    ext x
    simp only [coeff_sub, coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply, coeff_single,
      Finsupp.single_apply]
    by_cases hx : g * z = x <;> simp [hx, τ]
  exact ⟨hz, hτ, hodd, heven, hne, heq⟩

private lemma innerGradedDerivation_apply_of_even {deg : G →* Multiplicative ℤ}
    (heven : ∀ g : G, Even (degVal deg g)) (x y : MonoidAlgebra K G) :
    TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x y = x * y - y * x := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, mul_add, add_mul]; abel
  | single g r =>
    rw [TauCeti.innerGradedDerivation_apply_of_mem _ 1 x (single_mem_gradeByDeg deg g r), one_mul,
      Int.negOnePow_even _ (heven g), one_smul]

variable (K) in
/-- Under an even grading, the set of inner graded derivations `{ ad_1(x) | x ∈ K[G] }` forms a
`LieSubalgebra` of `Module.End K (MonoidAlgebra K G)`. -/
noncomputable def innerDerivationLieSubalgebra (deg : G →* Multiplicative ℤ)
    (heven : ∀ g : G, Even (degVal deg g)) :
    LieSubalgebra K (Module.End K (MonoidAlgebra K G)) where
  carrier := { d | ∃ x : MonoidAlgebra K G,
    d = TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x }
  zero_mem' := ⟨0, LinearMap.ext fun y ↦ by
    rw [innerGradedDerivation_apply_of_even heven, zero_mul, mul_zero, sub_zero]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
    refine ⟨x₁ + x₂, LinearMap.ext fun y ↦ ?_⟩
    simp only [LinearMap.add_apply, innerGradedDerivation_apply_of_even heven]; noncomm_ring
  smul_mem' := by
    rintro r _ ⟨x, rfl⟩
    refine ⟨r • x, LinearMap.ext fun y ↦ ?_⟩
    simp only [LinearMap.smul_apply, innerGradedDerivation_apply_of_even heven, smul_mul_assoc,
      mul_smul_comm, smul_sub]
  lie_mem' := by
    rintro _ _ ⟨x₁, rfl⟩ ⟨x₂, rfl⟩
    refine ⟨x₁ * x₂ - x₂ * x₁, LinearMap.ext fun y ↦ ?_⟩
    change (TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x₁ ∘ₗ
        TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x₂ -
        TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x₂ ∘ₗ
        TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x₁) y = _
    simp only [LinearMap.sub_apply, LinearMap.comp_apply,
      innerGradedDerivation_apply_of_even heven]; noncomm_ring

theorem mem_innerDerivationLieSubalgebra {deg : G →* Multiplicative ℤ}
    {heven : ∀ g : G, Even (degVal deg g)} {d : Module.End K (MonoidAlgebra K G)} :
    d ∈ innerDerivationLieSubalgebra K deg heven ↔
      ∃ x : MonoidAlgebra K G, d = TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x := by rfl

theorem innerDerivationLieSubalgebra_le (deg : G →* Multiplicative ℤ)
    (heven : ∀ g : G, Even (degVal deg g)) :
    innerDerivationLieSubalgebra K deg heven ≤
      paperGradedDerivationLieSubalgebra K deg heven := by
  intro d hd
  rcases mem_innerDerivationLieSubalgebra.mp hd with ⟨x, rfl⟩
  exact mem_paperGradedDerivationLieSubalgebra.mpr
    (isPaperGradedDerivation_innerGradedDerivation deg x)

/-- Commutator of two central derivations under an even grading:
`⁅centralDerivation K τ₁ z₁, centralDerivation K τ₂ z₂⁆ =
  centralDerivation K (τ₁ z₂ • τ₂ - τ₂ z₁ • τ₁) (z₁ * z₂)`. -/
theorem lie_centralDerivation_of_even {deg : G →* Multiplicative ℤ}
    (heven : ∀ g : G, Even (degVal deg g)) {τ₁ τ₂ : G → K} {z₁ : G} (z₂ : G)
    (hτ₁ : IsGradedGroupCharacter deg τ₁) (hτ₂ : IsGradedGroupCharacter deg τ₂)
    (hz₁ : z₁ ∈ Subgroup.center G) :
    ⁅centralDerivation K τ₁ z₁, centralDerivation K τ₂ z₂⁆ =
      centralDerivation K (τ₁ z₂ • τ₂ - τ₂ z₁ • τ₁) (z₁ * z₂) := by
  refine (MonoidAlgebra.basis G K).ext fun g ↦ ?_
  change (centralDerivation K τ₁ z₁ ∘ₗ centralDerivation K τ₂ z₂ -
      centralDerivation K τ₂ z₂ ∘ₗ centralDerivation K τ₁ z₁) ((MonoidAlgebra.basis G K) g) = _
  rw [MonoidAlgebra.basis_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    centralDerivation_single_one, centralDerivation_single_one, centralDerivation_single_one,
    centralDerivation_single, centralDerivation_single, hτ₁ g z₂, hτ₂ g z₁,
    Int.negOnePow_even _ (heven g), one_smul, one_smul]
  have hz12 : g * z₂ * z₁ = g * (z₁ * z₂) := by
    rw [mul_assoc g z₂ z₁, Subgroup.mem_center_iff.mp hz₁ z₂]
  rw [hz12, mul_assoc g z₁ z₂, ← single_sub]
  congr 1; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

variable (K) in
/-- Under an even grading, the `K`-span of all central graded derivations forms a `LieSubalgebra`
of `Module.End K (MonoidAlgebra K G)`. -/
noncomputable def centralDerivationLieSubalgebra (deg : G →* Multiplicative ℤ)
    (heven : ∀ g : G, Even (degVal deg g)) :
    LieSubalgebra K (Module.End K (MonoidAlgebra K G)) :=
  let S : Set (Module.End K (MonoidAlgebra K G)) :=
    { d | ∃ (τ : G → K) (z : G),
      IsGradedGroupCharacter deg τ ∧ z ∈ Subgroup.center G ∧ d = centralDerivation K τ z }
  { Submodule.span K S with
    lie_mem' := fun {d₁ d₂} hd₁ hd₂ ↦ by
      change d₁ ∈ Submodule.span K S at hd₁
      change d₂ ∈ Submodule.span K S at hd₂
      change ⁅d₁, d₂⁆ ∈ Submodule.span K S
      have hgen : ∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ ∈ Submodule.span K S := by
        rintro _ ⟨τ₁, z₁, hτ₁, hz₁, rfl⟩ _ ⟨τ₂, z₂, hτ₂, hz₂, rfl⟩
        rw [lie_centralDerivation_of_even heven z₂ hτ₁ hτ₂ hz₁]
        exact Submodule.subset_span ⟨τ₁ z₂ • τ₂ - τ₂ z₁ • τ₁, z₁ * z₂,
          (gradedGroupCharacterSubmodule K deg).sub_mem
            ((gradedGroupCharacterSubmodule K deg).smul_mem _ hτ₂)
            ((gradedGroupCharacterSubmodule K deg).smul_mem _ hτ₁),
          Subgroup.mul_mem _ hz₁ hz₂, rfl⟩
      have hleft (a : Module.End K (MonoidAlgebra K G)) (ha : a ∈ S) :
          ⁅a, d₂⁆ ∈ Submodule.span K S :=
        Submodule.span_induction (p := fun y _ ↦ ⁅a, y⁆ ∈ Submodule.span K S)
          (fun y hy ↦ hgen a ha y hy)
          (by rw [lie_zero]; exact (Submodule.span K S).zero_mem)
          (fun x y _ _ hx hy ↦ by rw [lie_add]; exact (Submodule.span K S).add_mem hx hy)
          (fun r x _ hx ↦ by rw [lie_smul]; exact (Submodule.span K S).smul_mem r hx) hd₂
      exact Submodule.span_induction (p := fun x _ ↦ ⁅x, d₂⁆ ∈ Submodule.span K S)
        (fun x hx ↦ hleft x hx)
        (by rw [zero_lie]; exact (Submodule.span K S).zero_mem)
        (fun x y _ _ hx hy ↦ by rw [add_lie]; exact (Submodule.span K S).add_mem hx hy)
        (fun r x _ hx ↦ by rw [smul_lie]; exact (Submodule.span K S).smul_mem r hx) hd₁ }

theorem centralDerivationLieSubalgebra_toSubmodule (deg : G →* Multiplicative ℤ)
    (heven : ∀ g : G, Even (degVal deg g)) :
    (centralDerivationLieSubalgebra K deg heven).toSubmodule =
      Submodule.span K { d : Module.End K (MonoidAlgebra K G) | ∃ (τ : G → K) (z : G),
        IsGradedGroupCharacter deg τ ∧ z ∈ Subgroup.center G ∧ d = centralDerivation K τ z } := by
  rfl

theorem centralDerivationLieSubalgebra_le (deg : G →* Multiplicative ℤ)
    (heven : ∀ g : G, Even (degVal deg g)) :
    centralDerivationLieSubalgebra K deg heven ≤
      paperGradedDerivationLieSubalgebra K deg heven := fun d hd ↦ by
  change d ∈ (centralDerivationLieSubalgebra K deg heven).toSubmodule at hd
  rw [centralDerivationLieSubalgebra_toSubmodule] at hd
  exact Submodule.span_induction
    (p := fun x _ ↦ x ∈ paperGradedDerivationLieSubalgebra K deg heven)
    (fun x hx ↦ by
      rcases hx with ⟨τ, z, hτ, hz, rfl⟩
      exact mem_paperGradedDerivationLieSubalgebra.mpr
        (isPaperGradedDerivation_centralDerivation hτ hz))
    (paperGradedDerivationLieSubalgebra K deg heven).zero_mem
    (fun _ _ _ _ hx hy ↦ (paperGradedDerivationLieSubalgebra K deg heven).add_mem hx hy)
    (fun r _ _ hx ↦ (paperGradedDerivationLieSubalgebra K deg heven).smul_mem r hx) hd

end CentralDerivations

end Papers.arxiv_2503_21784
