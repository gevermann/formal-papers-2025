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

public import PaperLib.GroupTheory.Geometric.WreathProduct.Basic
public import Mathlib.Algebra.Lie.Ideal
public import Mathlib.GroupTheory.Finiteness
public import Papers.arxiv_2503_21784.InnerCentral

import Mathlib.GroupTheory.SemidirectProduct

/-!
# Quasi-Inner Graded Derivations and the Finite-Group Ideal Theorem

This module formalizes Section 3.3 of Arutyunov and Muravev, *"Description of the structure of
DG--algebras via characters on a groupoid"* (`arXiv:2503.21784v6`, `cimart.tex`): loop-trivial
characters `IsLoopTrivialCharacter`, the submodule `quasiInnerSubmodule` of quasi-inner graded
derivations, the groupoid vertex-potential characterization, the commutator square identity on `Γ`,
the unconditional inner Lie ideal `innerDerivationLieIdeal` under even gradings, the sharp
finite-group ideal theorem `quasiInnerLieIdeal`, the non-quasi-innerness of central derivations
(`cimart.tex:490`), and the infinite finitely generated wreath-product counterexample
`LamplighterZ` refuting `QInnDer ◁ Der` in general.

## Main declarations

- **Quasi-inner derivations and vertex potentials**:
  `Papers.«arxiv-2503.21784».IsLoopTrivialCharacter`,
  `Papers.«arxiv-2503.21784».quasiInnerSubmodule`,
  `Papers.«arxiv-2503.21784».innerGradedDerivation_mem_quasiInnerSubmodule`,
  `Papers.«arxiv-2503.21784».gammaCharacter_loop_trivial_iff_potential`,
  `Papers.«arxiv-2503.21784».isLoopTrivialCharacter_iff_exists_potential_of_even`.
- **Commutator identity, inner ideal, and finite-group ideal theorem**:
  `Papers.«arxiv-2503.21784».groupoid_commutator_square_eq`,
  `Papers.«arxiv-2503.21784».isLoopTrivialCharacter_charBracket_altInnerChar`,
  `Papers.«arxiv-2503.21784».commutator_innerGradedDerivation_of_even`,
  `Papers.«arxiv-2503.21784».innerDerivationLieIdeal`,
  `Papers.«arxiv-2503.21784».isLoopTrivialCharacter_eq_sum_altInnerChar_of_finite`,
  `Papers.«arxiv-2503.21784».quasiInnerSubmodule_eq_inner_of_finite`,
  `Papers.«arxiv-2503.21784».quasiInnerLieIdeal`.
- **Central derivations are not quasi-inner (`cimart.tex:490`)**:
  `Papers.«arxiv-2503.21784».centralDerivation_not_mem_quasiInnerSubmodule_of_exists_even`,
  `Papers.«arxiv-2503.21784».centralDerivation_not_mem_quasiInnerSubmodule_of_even`,
  `Papers.«arxiv-2503.21784».centralDerivation_mem_quasiInnerSubmodule_witness`.
- **Infinite finitely generated counterexample**:
  `Papers.«arxiv-2503.21784».LamplighterZ`,
  `Papers.«arxiv-2503.21784».group_fg_lamplighterZ`,
  `Papers.«arxiv-2503.21784».lamplighterZ_commutator_not_mem_quasiInnerSubmodule`,
  `Papers.«arxiv-2503.21784».quasiInner_not_lieIdeal_on_fg_group`.

## Source correspondence

- Definition 3.6: `IsLoopTrivialCharacter`, `quasiInnerSubmodule`.
- Proposition 3.7 (groupoid square): `groupoid_commutator_square_eq`,
  `character_commutator_square_evalPair`, `isLoopTrivialCharacter_charBracket_altInnerChar`,
  `innerDerivationLieIdeal`.
- Proposition 3.7 (sharp finite-group statement): `quasiInnerSubmodule_eq_inner_of_finite`,
  `quasiInnerLieIdeal`.
- Remark after Proposition 3.7 (`cimart.tex:490`):
  `centralDerivation_not_mem_quasiInnerSubmodule_of_exists_even`,
  `centralDerivation_not_mem_quasiInnerSubmodule_of_even`.
- Proposition 3.7 (infinite counterexample): `LamplighterZ`,
  `lamplighterZ_commutator_not_mem_quasiInnerSubmodule`, `quasiInner_not_lieIdeal_on_fg_group`.

## Formalization notes

- **Finite-support hypothesis in Proposition 3.7**: The paper claims `QInnDer(ℂ[G]) ◁ Der(ℂ[G])`
  for any finitely generated group `G` by expanding every loop-trivial character as a finite
  sum `∑_a λ^a χ^a`. On the `2`-generated infinite wreath product `LamplighterZ := ℤ ≀ ℤ`, an
  infinite-support potential yields a locally finite loop-trivial character whose Lie bracket
  with an outer derivation is nonzero on a loop (`quasiInner_not_lieIdeal_on_fg_group`). Under
  `[Finite G]` and an even grading, `QInnDer` equals `InnDer` and forms a Lie ideal
  (`quasiInnerLieIdeal`).
- **Composition order in the 4-morphism identity**: In the proof of Proposition 3.7, the paper
  writes `(a⁻¹bz, z) ∘ (bz, za) = (bz, az) ∘ (bza⁻¹, z)` with left-to-right composition order, and
  negates the sum expansion of `{χ_d, χ^a}(bz, z)`; in categorical (`≫`) order,
  `groupoid_commutator_square_eq` holds identically and forces `{χ_d, χ^a}(bz, z) = 0`.
- **Even-degree nonvanishing for central non-quasi-innerness (`cimart.tex:490`)**: Like
  Proposition 3.5, non-quasi-innerness of `centralDerivation K τ z` holds sharply whenever
  `∃ g : G, Even (degVal deg g) ∧ τ g ≠ 0` (in particular for any nonzero central derivation
  under an even grading), whereas if `τ` vanishes on all even-degree elements,
  `centralDerivation_mem_quasiInnerSubmodule_witness` exhibits a nonzero central derivation lying
  in `quasiInnerSubmodule K deg`.
-/

public section

open CategoryTheory MonoidAlgebra

namespace Papers.arxiv_2503_21784

attribute [local instance 10] LieRing.ofAssociativeRing

private lemma signedSource_pos_pos_of_even {G : Type*} [Group G]
    {deg : G →* Multiplicative ℤ} (heven : ∀ g : G, Even (degVal deg g)) (u v : G) :
    signedSource deg (pos u) (pos v) = pos (v⁻¹ * u) := by
  refine Prod.ext ?_ ?_
  · rw [signedSource_fst, pos_fst, pos_fst, pos_snd, pos_fst,
      Int.negOnePow_even _ (heven v), inv_one, one_mul, mul_one]
  · rw [signedSource_snd, pos_snd, pos_snd, pos_snd, one_mul]

private lemma signedTarget_pos_pos {G : Type*} [Group G] (u v : G) :
    signedTarget (pos u) (pos v) = pos (u * v⁻¹) := by
  refine Prod.ext ?_ ?_
  · rw [signedTarget_fst, pos_fst, pos_fst, pos_fst, inv_one, mul_one]
  · rw [signedTarget_snd, pos_snd, pos_snd, pos_snd]

private lemma altInnerChar_pos_pos_of_even {K : Type*} [CommRing K] {G : Type*} [Group G]
    {deg : G →* Multiplicative ℤ} (heven : ∀ g : G, Even (degVal deg g)) (a u v : G)
    [Decidable (u * v⁻¹ = a)] [Decidable (v⁻¹ * u = a)] :
    (altInnerChar K deg (pos a)).evalPair (pos u) (pos v) =
      (if u * v⁻¹ = a then (1 : K) else 0) - (if v⁻¹ * u = a then (1 : K) else 0) := by
  classical
  rw [altInnerChar_evalPair, coboundaryGammaChar_evalPair, coboundaryGammaChar_evalPair]
  have htp : signedTarget (pos u) (pos v) = pos a ↔ u * v⁻¹ = a := by
    rw [signedTarget_pos_pos, Prod.ext_iff, pos_fst, pos_fst, pos_snd, pos_snd,
      eq_self_iff_true, true_and]
  have hsp : signedSource deg (pos u) (pos v) = pos a ↔ v⁻¹ * u = a := by
    rw [signedSource_pos_pos_of_even heven, Prod.ext_iff, pos_fst, pos_fst, pos_snd, pos_snd,
      eq_self_iff_true, true_and]
  have htn : signedTarget (pos u) (pos v) ≠ negSign (pos a) := by
    intro h
    have h1 := congrArg Prod.fst h
    rw [signedTarget_pos_pos, pos_fst, negSign_pos, neg_fst] at h1
    exact absurd h1 (by decide)
  have hsn : signedSource deg (pos u) (pos v) ≠ negSign (pos a) := by
    intro h
    have h1 := congrArg Prod.fst h
    rw [signedSource_pos_pos_of_even heven, pos_fst, negSign_pos, neg_fst] at h1
    exact absurd h1 (by decide)
  rw [ite_eq_right_iff.mpr (fun h ↦ (htn h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hsn h).elim), sub_self, sub_zero]
  simp only [htp, hsp]

/-! ### 1. Quasi-inner derivations and vertex potentials -/

section QuasiInnerDefs
variable {K : Type*} [CommRing K] {G : Type*} [Group G]

/-- A locally finite alternating character `χ` on `Γ` is loop-trivial if it vanishes on every
endomorphism loop `f : a ⟶ a`. -/
def IsLoopTrivialCharacter {deg : G →* Multiplicative ℤ}
    (χ : LocallyFiniteAltCharacter K deg) : Prop :=
  ∀ (a : GammaObj deg) (f : a ⟶ a), χ.toGammaCharacter.toFun f = 0

@[simp, grind =] theorem isLoopTrivialCharacter_iff {deg : G →* Multiplicative ℤ}
    {χ : LocallyFiniteAltCharacter K deg} :
    IsLoopTrivialCharacter χ ↔
      ∀ (a : GammaObj deg) (f : a ⟶ a), χ.toGammaCharacter.toFun f = 0 := by
  exact Iff.rfl

private lemma evalPair_negSign_cancel {deg : G →* Multiplicative ℤ}
    (χ : LocallyFiniteAltCharacter K deg) {a b : GammaObj deg} (f : a ⟶ b) :
    χ.toGammaCharacter.toFun f =
      (f.val.1.1 * f.val.2.1) • χ.evalPair (pos f.val.1.2) (pos f.val.2.2) := by
  rw [GammaCharacter.toFun_eq_evalPair, ← LocallyFiniteAltCharacter.evalPair_def,
    χ.evalPair_eq_smul_pos]

private lemma loopTrivial_zero (deg : G →* Multiplicative ℤ) :
    IsLoopTrivialCharacter (0 : LocallyFiniteAltCharacter K deg) := fun a f ↦ by
  rw [GammaCharacter.toFun_eq_evalPair, ← LocallyFiniteAltCharacter.evalPair_def,
    LocallyFiniteAltCharacter.zero_evalPair]

private lemma loopTrivial_add {deg : G →* Multiplicative ℤ}
    {χ₁ χ₂ : LocallyFiniteAltCharacter K deg}
    (h₁ : IsLoopTrivialCharacter χ₁) (h₂ : IsLoopTrivialCharacter χ₂) :
    IsLoopTrivialCharacter (χ₁ + χ₂) := fun a f ↦ by
  rw [GammaCharacter.toFun_eq_evalPair, ← LocallyFiniteAltCharacter.evalPair_def,
    LocallyFiniteAltCharacter.add_evalPair, LocallyFiniteAltCharacter.evalPair_def,
    LocallyFiniteAltCharacter.evalPair_def, ← GammaCharacter.toFun_eq_evalPair,
    ← GammaCharacter.toFun_eq_evalPair, h₁ a f, h₂ a f, add_zero]

private lemma loopTrivial_smul {deg : G →* Multiplicative ℤ} (r : K)
    {χ : LocallyFiniteAltCharacter K deg} (h : IsLoopTrivialCharacter χ) :
    IsLoopTrivialCharacter (r • χ) := fun a f ↦ by
  rw [GammaCharacter.toFun_eq_evalPair, ← LocallyFiniteAltCharacter.evalPair_def,
    LocallyFiniteAltCharacter.smul_evalPair, LocallyFiniteAltCharacter.evalPair_def,
    ← GammaCharacter.toFun_eq_evalPair, h a f, smul_zero]

variable (K) in
/-- The `K`-submodule `QInnDer(K[G])` of paper graded derivations whose associated locally
finite alternating character vanishes on every loop of `Γ`. -/
def quasiInnerSubmodule (deg : G →* Multiplicative ℤ) :
    Submodule K (MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G) where
  carrier := { d | ∃ hd : IsPaperGradedDerivation K deg d,
    IsLoopTrivialCharacter (charOfDerivation ⟨d, hd⟩) }
  zero_mem' := by
    refine ⟨(paperGradedDerivationSubmodule K deg).zero_mem, ?_⟩
    have hz : charOfDerivation (⟨0, (paperGradedDerivationSubmodule K deg).zero_mem⟩ :
        paperGradedDerivationSubmodule K deg) = 0 := by
      change charOfDerivation (0 : paperGradedDerivationSubmodule K deg) = 0
      rw [← derivationEquivCharacter_apply, map_zero]
    rw [hz]
    exact loopTrivial_zero deg
  add_mem' := by
    rintro d₁ d₂ ⟨hd₁, h₁⟩ ⟨hd₂, h₂⟩
    have hadd := (paperGradedDerivationSubmodule K deg).add_mem hd₁ hd₂
    refine ⟨hadd, ?_⟩
    have hc : charOfDerivation (⟨d₁ + d₂, hadd⟩ : paperGradedDerivationSubmodule K deg) =
        charOfDerivation ⟨d₁, hd₁⟩ + charOfDerivation ⟨d₂, hd₂⟩ := by
      change charOfDerivation (⟨d₁, hd₁⟩ + ⟨d₂, hd₂⟩ : paperGradedDerivationSubmodule K deg) = _
      simp only [← derivationEquivCharacter_apply, map_add]
    rw [hc]
    exact loopTrivial_add h₁ h₂
  smul_mem' := by
    rintro r d ⟨hd, h⟩
    have hsmul := (paperGradedDerivationSubmodule K deg).smul_mem r hd
    refine ⟨hsmul, ?_⟩
    have hc : charOfDerivation (⟨r • d, hsmul⟩ : paperGradedDerivationSubmodule K deg) =
        r • charOfDerivation ⟨d, hd⟩ := by
      change charOfDerivation (r • (⟨d, hd⟩ : paperGradedDerivationSubmodule K deg)) = _
      simp only [← derivationEquivCharacter_apply, map_smul]
    rw [hc]
    exact loopTrivial_smul r h

theorem quasiInnerSubmodule_def (deg : G →* Multiplicative ℤ) :
    (quasiInnerSubmodule K deg : Set (MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G)) =
      { d | ∃ hd : IsPaperGradedDerivation K deg d,
        IsLoopTrivialCharacter (charOfDerivation ⟨d, hd⟩) } := by
  rfl

@[simp, grind =] theorem mem_quasiInnerSubmodule {deg : G →* Multiplicative ℤ}
    {d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G} :
    d ∈ quasiInnerSubmodule K deg ↔
      ∃ hd : IsPaperGradedDerivation K deg d,
        IsLoopTrivialCharacter (charOfDerivation ⟨d, hd⟩) := by
  exact Iff.rfl

/-- Every quasi-inner graded derivation is a paper graded derivation. -/
theorem quasiInnerSubmodule_le_paperGradedDerivationSubmodule (deg : G →* Multiplicative ℤ) :
    quasiInnerSubmodule K deg ≤ paperGradedDerivationSubmodule K deg :=
  fun _ hd ↦ (mem_quasiInnerSubmodule.mp hd).1

/-- Every inner graded derivation `TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x` belongs
to `quasiInnerSubmodule K deg`. -/
theorem innerGradedDerivation_mem_quasiInnerSubmodule (deg : G →* Multiplicative ℤ)
    (x : MonoidAlgebra K G) :
    TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x ∈ quasiInnerSubmodule K deg :=
  mem_quasiInnerSubmodule.mpr ⟨isPaperGradedDerivation_innerGradedDerivation deg x,
    fun a f ↦ charOfDerivation_innerGradedDerivation_loop_eq_zero deg x a f⟩

/-- Every signed basis inner graded derivation `innerPaperDerivation K deg a` belongs to
`quasiInnerSubmodule K deg`. -/
theorem innerPaperDerivation_mem_quasiInnerSubmodule (deg : G →* Multiplicative ℤ)
    (a : SignedGroup G) :
    innerPaperDerivation K deg a ∈ quasiInnerSubmodule K deg := by
  rw [innerPaperDerivation_def]
  exact innerGradedDerivation_mem_quasiInnerSubmodule deg (elemOfSigned K a)

end QuasiInnerDefs

section VertexPotential
variable {G : Type*} [Group G]

private def gammaConnectedSetoid (deg : G →* Multiplicative ℤ) : Setoid (GammaObj deg) where
  r a b := Nonempty (a ⟶ b)
  iseqv :=
    { refl := fun a ↦ ⟨𝟙 a⟩
      symm := fun ⟨f⟩ ↦ ⟨CategoryTheory.inv f⟩
      trans := fun ⟨f⟩ ⟨g⟩ ↦ ⟨f ≫ g⟩ }

private lemma map_eqToHom {K : Type*} [AddCommGroup K] {deg : G →* Multiplicative ℤ}
    (χ : GammaCharacter K deg) {x y : GammaObj deg} (h : x = y) :
    χ.toFun (eqToHom h) = 0 := by
  subst h
  rw [eqToHom_refl, χ.map_id]

/-- A character `χ : GammaCharacter K deg` is trivial on all loops of `Γ` if and only if it is
the coboundary of a vertex potential `Φ : GammaObj deg → K`. -/
theorem gammaCharacter_loop_trivial_iff_potential {K : Type*} [AddCommGroup K]
    {deg : G →* Multiplicative ℤ} (χ : GammaCharacter K deg) :
    (∀ (a : GammaObj deg) (f : a ⟶ a), χ.toFun f = 0) ↔
      ∃ Φ : GammaObj deg → K, ∀ {a b : GammaObj deg} (f : a ⟶ b), χ.toFun f = Φ b - Φ a := by
  refine ⟨fun hloop ↦ ?_, fun ⟨Φ, hΦ⟩ a f ↦ by rw [hΦ f, sub_self]⟩
  have hconst : ∀ {a b : GammaObj deg} (f₁ f₂ : a ⟶ b), χ.toFun f₁ = χ.toFun f₂ := by
    intro a b f₁ f₂
    have h0 := hloop a (f₁ ≫ CategoryTheory.inv f₂)
    rw [χ.map_comp, χ.map_inv, neg_add_eq_zero] at h0
    exact h0.symm
  let S := gammaConnectedSetoid deg
  let base (a : GammaObj deg) : GammaObj deg := Quotient.out (Quotient.mk S a)
  have hpath (a : GammaObj deg) : Nonempty (base a ⟶ a) :=
    Quotient.exact (Quotient.out_eq (Quotient.mk S a))
  let path (a : GammaObj deg) : base a ⟶ a := Classical.choice (hpath a)
  refine ⟨fun a ↦ χ.toFun (path a), fun {a b} f ↦ ?_⟩
  have hbase : base a = base b := congrArg Quotient.out (Quotient.sound (⟨f⟩ : S.r a b))
  have heq : χ.toFun (path a ≫ f) = χ.toFun (eqToHom hbase ≫ path b) :=
    hconst (path a ≫ f) (eqToHom hbase ≫ path b)
  rw [χ.map_comp, χ.map_comp, map_eqToHom χ hbase, add_zero] at heq
  exact eq_sub_of_add_eq heq

/-- Under an even grading, a locally finite alternating character `χ` is loop-trivial if and only
if there is a group potential `φ : G → K` satisfying `χ(pos u, pos v) = φ(u * v⁻¹) - φ(v⁻¹ * u)`
for all `u, v : G`. -/
theorem isLoopTrivialCharacter_iff_exists_potential_of_even {K : Type*} [CommRing K]
    {deg : G →* Multiplicative ℤ} (heven : ∀ g : G, Even (degVal deg g))
    (χ : LocallyFiniteAltCharacter K deg) :
    IsLoopTrivialCharacter χ ↔
      ∃ φ : G → K, ∀ u v : G, χ.evalPair (pos u) (pos v) = φ (u * v⁻¹) - φ (v⁻¹ * u) := by
  refine ⟨fun hloop ↦ ?_, fun ⟨φ, hφ⟩ a f ↦ ?_⟩
  · obtain ⟨Φ, hΦ⟩ := (gammaCharacter_loop_trivial_iff_potential χ.toGammaCharacter).mp hloop
    refine ⟨fun g ↦ Φ ⟨pos g⟩, fun u v ↦ ?_⟩
    rw [LocallyFiniteAltCharacter.evalPair_def, GammaCharacter.evalPair_def]
    have hval := hΦ (gammaHomOfPair deg (pos u) (pos v))
    have hsrc : (⟨signedSource deg (pos u) (pos v)⟩ : GammaObj deg) = ⟨pos (v⁻¹ * u)⟩ :=
      GammaObj.ext (signedSource_pos_pos_of_even heven u v)
    have htgt : (⟨signedTarget (pos u) (pos v)⟩ : GammaObj deg) = ⟨pos (u * v⁻¹)⟩ :=
      GammaObj.ext (signedTarget_pos_pos u v)
    rw [hval, hsrc, htgt]
  · obtain ⟨hf1, _, hcent⟩ := loop_characterization f
    rw [evalPair_negSign_cancel, hφ]
    have hu : f.val.1.2 * f.val.2.2⁻¹ = a.toSigned.2 := by
      rw [congrArg Prod.snd hf1, Prod.snd_mul, mul_inv_cancel_right]
    have hv : f.val.2.2⁻¹ * f.val.1.2 = a.toSigned.2 := by
      rw [congrArg Prod.snd hf1, Prod.snd_mul,
        ← (Subgroup.mem_centralizer_singleton_iff.mp hcent).eq, inv_mul_cancel_left]
    rw [hu, hv, sub_self, smul_zero]

end VertexPotential

/-! ### 2. Groupoid commutator square, inner Lie ideal, and finite-group Theorem 2.3 -/

section CommutatorAndFinite
variable {K : Type*} [CommRing K] {G : Type*} [Group G]

/-- **Groupoid 4-morphism identity**: under an even grading, for any `b, a : G` and
`z ∈ Subgroup.centralizer {b}`, the two pairs `((a⁻¹ * b * z, z), (b * z, z * a))` and
`((b * z, a * z), (b * z * a⁻¹, z))` compose to equal morphisms in `Γ`. -/
theorem groupoid_commutator_square_eq {deg : G →* Multiplicative ℤ}
    (heven : ∀ g : G, Even (degVal deg g)) {b z : G} (hz : z ∈ Subgroup.centralizer {b})
    (a : G) :
    let x₀ : GammaObj deg := ⟨pos (z⁻¹ * a⁻¹ * b * z)⟩
    let x₁ : GammaObj deg := ⟨pos (a⁻¹ * b)⟩
    let x₂ : GammaObj deg := ⟨pos (b * a⁻¹)⟩
    let x₃ : GammaObj deg := ⟨pos (b * z * a⁻¹ * z⁻¹)⟩
    ∃ (f₁ : x₀ ⟶ x₁) (g₁ : x₁ ⟶ x₃) (f₂ : x₀ ⟶ x₂) (g₂ : x₂ ⟶ x₃),
      f₁.val = (pos (a⁻¹ * b * z), pos z) ∧
      g₁.val = (pos (b * z), pos (z * a)) ∧
      f₂.val = (pos (b * z), pos (a * z)) ∧
      g₂.val = (pos (b * z * a⁻¹), pos z) ∧
      f₁ ≫ g₁ = f₂ ≫ g₂ := by
  intro x₀ x₁ x₂ x₃
  have hzb : z * b = b * z := (Subgroup.mem_centralizer_singleton_iff.mp hz).eq
  have hzb' : z⁻¹ * b * z = b := by rw [mul_assoc, ← hzb, inv_mul_cancel_left]
  let f₁ : x₀ ⟶ x₁ := ⟨(pos (a⁻¹ * b * z), pos z),
    by rw [signedSource_pos_pos_of_even heven]; dsimp only [x₀]; simp [mul_assoc],
    by rw [signedTarget_pos_pos]; dsimp only [x₁]; simp⟩
  let g₁ : x₁ ⟶ x₃ := ⟨(pos (b * z), pos (z * a)),
    by
      rw [signedSource_pos_pos_of_even heven, mul_inv_rev]
      dsimp only [x₁]
      congr 1
      simp only [mul_assoc]
      rw [← mul_assoc z⁻¹ b z, hzb'],
    by rw [signedTarget_pos_pos, mul_inv_rev]; dsimp only [x₃]; simp [mul_assoc]⟩
  let f₂ : x₀ ⟶ x₂ := ⟨(pos (b * z), pos (a * z)),
    by rw [signedSource_pos_pos_of_even heven, mul_inv_rev]; dsimp only [x₀]; simp [mul_assoc],
    by rw [signedTarget_pos_pos, mul_inv_rev]; dsimp only [x₂]; simp [mul_assoc]⟩
  let g₂ : x₂ ⟶ x₃ := ⟨(pos (b * z * a⁻¹), pos z),
    by
      rw [signedSource_pos_pos_of_even heven]
      dsimp only [x₂]
      congr 1
      rw [← mul_assoc, ← mul_assoc, hzb'],
    signedTarget_pos_pos _ _⟩
  refine ⟨f₁, g₁, f₂, g₂, rfl, rfl, rfl, rfl, hom_ext ?_⟩
  rw [comp_val, comp_val]
  have hdeg : ∀ g : G, signedDegSign deg (pos g) = 1 := fun g ↦
    (signedDegSign_eq_one_iff deg (pos g)).mpr (by simpa [pos_snd] using heven g)
  simp only [f₁, g₁, f₂, g₂, hdeg, one_mul, ← pos_mul]
  refine Prod.ext (congrArg pos ?_) (congrArg pos (mul_assoc z a z))
  simp only [mul_assoc, mul_inv_cancel_left]

/-- Character balance identity obtained by evaluating `χ : GammaCharacter K deg` on the
commutative square of `groupoid_commutator_square_eq`. -/
theorem character_commutator_square_evalPair {deg : G →* Multiplicative ℤ}
    (heven : ∀ g : G, Even (degVal deg g)) (χ : GammaCharacter K deg) {b z : G}
    (hz : z ∈ Subgroup.centralizer {b}) (a : G) :
    χ.evalPair (pos (b * z)) (pos (z * a)) + χ.evalPair (pos (a⁻¹ * b * z)) (pos z) =
      χ.evalPair (pos (b * z * a⁻¹)) (pos z) + χ.evalPair (pos (b * z)) (pos (a * z)) := by
  obtain ⟨f₁, g₁, f₂, g₂, hf₁, hg₁, hf₂, hg₂, hsq⟩ :=
    groupoid_commutator_square_eq (deg := deg) heven hz a
  have h := congrArg χ.toFun hsq
  rw [χ.map_comp, χ.map_comp, χ.toFun_eq_evalPair f₁, χ.toFun_eq_evalPair g₁,
    χ.toFun_eq_evalPair f₂, χ.toFun_eq_evalPair g₂, hf₁, hg₁, hf₂, hg₂] at h
  exact h

/-- Explicit loop evaluation of `{χ, altInnerChar K deg (pos a)}` at `(pos (b * z), pos z)` for
`z ∈ Subgroup.centralizer {b}` under an even grading. -/
theorem charBracket_altInnerChar_pos_eq_zero {deg : G →* Multiplicative ℤ}
    (heven : ∀ g : G, Even (degVal deg g)) (χ : LocallyFiniteAltCharacter K deg) {b z : G}
    (hz : z ∈ Subgroup.centralizer {b}) (a : G) :
    charBracket χ (altInnerChar K deg (pos a)) (pos (b * z)) (pos z) = 0 := by
  classical
  rw [charBracket_pos_pos]
  let S : Finset G := {a * z, z * a, a⁻¹ * b * z, b * z * a⁻¹}
  let t₁ : G → K := fun h ↦ if h = a * z then χ.evalPair (pos (b * z)) (pos (a * z)) else 0
  let t₂ : G → K := fun h ↦ if h = z * a then χ.evalPair (pos (b * z)) (pos (z * a)) else 0
  let t₃ : G → K := fun h ↦ if h = a⁻¹ * b * z then χ.evalPair (pos (a⁻¹ * b * z)) (pos z) else 0
  let t₄ : G → K := fun h ↦ if h = b * z * a⁻¹ then χ.evalPair (pos (b * z * a⁻¹)) (pos z) else 0
  let F : G → K := fun h ↦ (t₁ h - t₂ h) - (t₃ h - t₄ h)
  have hfun : (fun h ↦ χ.evalPair (pos (b * z)) (pos h) *
        (altInnerChar K deg (pos a)).evalPair (pos h) (pos z) -
        (altInnerChar K deg (pos a)).evalPair (pos (b * z)) (pos h) *
        χ.evalPair (pos h) (pos z)) = F := by
    funext h
    rw [altInnerChar_pos_pos_of_even heven, altInnerChar_pos_pos_of_even heven]
    have ht1 : h * z⁻¹ = a ↔ h = a * z := mul_inv_eq_iff_eq_mul
    have hs1 : z⁻¹ * h = a ↔ h = z * a := inv_mul_eq_iff_eq_mul
    have ht2 : b * z * h⁻¹ = a ↔ h = a⁻¹ * b * z := by
      rw [mul_inv_eq_iff_eq_mul, eq_comm (a := b * z), ← eq_inv_mul_iff_mul_eq, ← mul_assoc]
    have hs2 : h⁻¹ * (b * z) = a ↔ h = b * z * a⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, eq_mul_inv_iff_mul_eq, eq_comm]
    have e1 : χ.evalPair (pos (b * z)) (pos h) * (if h = a * z then (1 : K) else 0) = t₁ h := by
      by_cases h1 : h = a * z <;> simp [t₁, h1]
    have e2 : χ.evalPair (pos (b * z)) (pos h) * (if h = z * a then (1 : K) else 0) = t₂ h := by
      by_cases h2 : h = z * a <;> simp [t₂, h2]
    have e3 : (if h = a⁻¹ * b * z then (1 : K) else 0) * χ.evalPair (pos h) (pos z) = t₃ h := by
      by_cases h3 : h = a⁻¹ * b * z <;> simp [t₃, h3]
    have e4 : (if h = b * z * a⁻¹ then (1 : K) else 0) * χ.evalPair (pos h) (pos z) = t₄ h := by
      by_cases h4 : h = b * z * a⁻¹ <;> simp [t₄, h4]
    simp only [F, ht1, hs1, ht2, hs2, mul_sub, sub_mul, e1, e2, e3, e4]
  have hsub : F.support ⊆ S := fun h hh ↦ by
    by_contra hnot
    have hne : h ≠ a * z ∧ h ≠ z * a ∧ h ≠ a⁻¹ * b * z ∧ h ≠ b * z * a⁻¹ := by
      simpa [S] using hnot
    exact hh (by simp [F, t₁, t₂, t₃, t₄, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2])
  rw [hfun, finsum_eq_finsetSum_of_support_subset _ hsub]
  simp only [F, Finset.sum_sub_distrib]
  have h1 : ∑ h ∈ S, t₁ h = χ.evalPair (pos (b * z)) (pos (a * z)) := by
    simp [t₁, Finset.sum_ite_eq', S]
  have h2 : ∑ h ∈ S, t₂ h = χ.evalPair (pos (b * z)) (pos (z * a)) := by
    simp [t₂, Finset.sum_ite_eq', S]
  have h3 : ∑ h ∈ S, t₃ h = χ.evalPair (pos (a⁻¹ * b * z)) (pos z) := by
    simp [t₃, Finset.sum_ite_eq', S]
  have h4 : ∑ h ∈ S, t₄ h = χ.evalPair (pos (b * z * a⁻¹)) (pos z) := by
    simp [t₄, Finset.sum_ite_eq', S]
  rw [h1, h2, h3, h4]
  have hbal := character_commutator_square_evalPair heven χ.toGammaCharacter hz a
  rw [← LocallyFiniteAltCharacter.evalPair_def, ← LocallyFiniteAltCharacter.evalPair_def,
    ← LocallyFiniteAltCharacter.evalPair_def, ← LocallyFiniteAltCharacter.evalPair_def] at hbal
  linear_combination -hbal

/-- Under an even grading on an arbitrary group `G`, `{χ, altInnerChar K deg (pos a)}` vanishes
on every loop of `Γ` for every `χ : LocallyFiniteAltCharacter K deg`. -/
theorem isLoopTrivialCharacter_charBracket_altInnerChar {deg : G →* Multiplicative ℤ}
    (heven : ∀ g : G, Even (degVal deg g)) (χ : LocallyFiniteAltCharacter K deg) (a : G) :
    IsLoopTrivialCharacter (charBracketCharacter heven χ (altInnerChar K deg (pos a))) := by
  intro c f
  obtain ⟨hf1, _, hcent⟩ := loop_characterization f
  rw [evalPair_negSign_cancel, charBracketCharacter_evalPair, congrArg Prod.snd hf1, Prod.snd_mul,
    charBracket_altInnerChar_pos_eq_zero heven χ hcent a, smul_zero]

/-- Under an even grading, every `d ∈ paperGradedDerivationSubmodule K deg` satisfies the ungraded
Leibniz rule `d (x * y) = d x * y + x * d y` for all `x, y : MonoidAlgebra K G`. -/
theorem IsPaperGradedDerivation.leibniz_of_even {deg : G →* Multiplicative ℤ}
    (heven : ∀ g : G, Even (degVal deg g)) {d : MonoidAlgebra K G →ₗ[K] MonoidAlgebra K G}
    (hd : IsPaperGradedDerivation K deg d) (x y : MonoidAlgebra K G) :
    d (x * y) = d x * y + x * d y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul, add_mul]; abel
  | single g r =>
    simpa [Int.negOnePow_even _ (heven g)] using
      isPaperGradedDerivation_iff_homogeneous_left.mp hd (single_mem_gradeByDeg deg g r) y

private lemma innerGradedDerivation_apply_even {deg : G →* Multiplicative ℤ}
    (heven : ∀ g : G, Even (degVal deg g)) (x y : MonoidAlgebra K G) :
    TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x y = x * y - y * x := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, mul_add, add_mul]; abel
  | single g r =>
    rw [TauCeti.innerGradedDerivation_apply_of_mem _ 1 x (single_mem_gradeByDeg deg g r), one_mul,
      Int.negOnePow_even _ (heven g), one_smul]

/-- Under an even grading on an arbitrary group `G`, the commutator of any paper graded derivation
`d` with `TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x` equals the inner graded derivation
attached to `d.1 x`. -/
theorem commutator_innerGradedDerivation_of_even {deg : G →* Multiplicative ℤ}
    (heven : ∀ g : G, Even (degVal deg g)) (d : paperGradedDerivationSubmodule K deg)
    (x : MonoidAlgebra K G) :
    d.1 ∘ₗ TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x -
        TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x ∘ₗ d.1 =
      TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 (d.1 x) := by
  ext y
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, innerGradedDerivation_apply_even heven,
    map_sub, d.2.leibniz_of_even heven]
  abel_nf

/-- Under an even grading on an arbitrary group `G`, `[d^{pos a}, d^{pos b}] = d^{pos (a*b)} -
d^{pos (b*a)}`. -/
theorem lie_innerPaperDerivation_pos_pos {deg : G →* Multiplicative ℤ}
    (heven : ∀ g : G, Even (degVal deg g)) (a b : G) :
    innerPaperDerivation K deg (pos a) ∘ₗ innerPaperDerivation K deg (pos b) -
        innerPaperDerivation K deg (pos b) ∘ₗ innerPaperDerivation K deg (pos a) =
      innerPaperDerivation K deg (pos (a * b)) - innerPaperDerivation K deg (pos (b * a)) := by
  ext y
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, innerPaperDerivation_def,
    elemOfSigned_pos, innerGradedDerivation_apply_even heven]
  have h1 : single (a * b) (1 : K) = single a 1 * single b 1 := by simp
  have h2 : single (b * a) (1 : K) = single b 1 * single a 1 := by simp
  rw [h1, h2]
  noncomm_ring

/-- Under an even grading, `{altInnerChar (pos a), altInnerChar (pos b)}` equals
`altInnerChar (pos (a * b)) - altInnerChar (pos (b * a))`. -/
theorem charBracketCharacter_altInnerChar_pos_pos {deg : G →* Multiplicative ℤ}
    (heven : ∀ g : G, Even (degVal deg g)) (a b : G) :
    charBracketCharacter heven (altInnerChar K deg (pos a)) (altInnerChar K deg (pos b)) =
      altInnerChar K deg (pos (a * b)) - altInnerChar K deg (pos (b * a)) := by
  let D : G → paperGradedDerivationLieSubalgebra K deg heven := fun g ↦
    ⟨innerPaperDerivation K deg (pos g),
      mem_paperGradedDerivationLieSubalgebra.mpr
        (isPaperGradedDerivation_innerPaperDerivation deg (pos g))⟩
  have hlie := congrArg (fun x ↦ x.val)
    ((derivationLieEquivCharacter K deg heven).map_lie (x := D a) (y := D b))
  have hsub : ⁅D a, D b⁆ = D (a * b) - D (b * a) :=
    Subtype.ext (lie_innerPaperDerivation_pos_pos heven a b)
  rw [hsub] at hlie
  simp only [map_sub, EvenAltCharacter.sub_val, derivationLieEquivCharacter_apply_val,
    EvenAltCharacter.bracket_val] at hlie
  have hch (g : G) : charOfDerivation ⟨(D g).1, (D g).2⟩ = altInnerChar K deg (pos g) :=
    charOfDerivation_innerPaperDerivation deg (pos g)
  simpa only [hch] using hlie.symm

variable (K) in
/-- Under an even grading on an arbitrary group `G`, inner graded derivations form a `LieIdeal` of
`paperGradedDerivationLieSubalgebra K deg heven`. -/
noncomputable def innerDerivationLieIdeal (deg : G →* Multiplicative ℤ)
    (heven : ∀ g : G, Even (degVal deg g)) :
    LieIdeal K (paperGradedDerivationLieSubalgebra K deg heven) where
  carrier := { d | d.1 ∈ innerDerivationLieSubalgebra K deg heven }
  zero_mem' := (innerDerivationLieSubalgebra K deg heven).zero_mem
  add_mem' ha hb := (innerDerivationLieSubalgebra K deg heven).add_mem ha hb
  smul_mem' r _ hx := (innerDerivationLieSubalgebra K deg heven).smul_mem r hx
  lie_mem {d ad} had := by
    change (d.1 ∘ₗ ad.1 - ad.1 ∘ₗ d.1) ∈ innerDerivationLieSubalgebra K deg heven
    rcases mem_innerDerivationLieSubalgebra.mp had with ⟨x, hx⟩
    rw [mem_innerDerivationLieSubalgebra]
    refine ⟨d.1 x, ?_⟩
    rw [hx]
    exact commutator_innerGradedDerivation_of_even heven ⟨d.1, d.2⟩ x

theorem innerDerivationLieIdeal_def (deg : G →* Multiplicative ℤ)
    (heven : ∀ g : G, Even (degVal deg g)) :
    (innerDerivationLieIdeal K deg heven : Set (paperGradedDerivationLieSubalgebra K deg heven)) =
      { d | d.1 ∈ innerDerivationLieSubalgebra K deg heven } := by
  rfl

@[simp, grind =] theorem mem_innerDerivationLieIdeal {deg : G →* Multiplicative ℤ}
    {heven : ∀ g : G, Even (degVal deg g)} {d : paperGradedDerivationLieSubalgebra K deg heven} :
    d ∈ innerDerivationLieIdeal K deg heven ↔
      ∃ x : MonoidAlgebra K G, d.1 = TauCeti.innerGradedDerivation (gradeByDeg K deg) 1 x := by
  rw [← mem_innerDerivationLieSubalgebra]
  exact Iff.rfl

private lemma sum_evalPair {ι : Type*} {deg : G →* Multiplicative ℤ} (s : Finset ι)
    (f : ι → LocallyFiniteAltCharacter K deg) (u v : SignedGroup G) :
    (∑ i ∈ s, f i).evalPair u v = ∑ i ∈ s, (f i).evalPair u v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih => simp [Finset.sum_insert his, ih]

/-- **Sharp finite-group representation**: when `G` is finite and `deg` is even-valued, every
loop-trivial locally finite alternating character decomposes as a finite sum
`∑ a : G, φ a • altInnerChar K deg (pos a)`. -/
theorem isLoopTrivialCharacter_eq_sum_altInnerChar_of_finite [Finite G]
    {deg : G →* Multiplicative ℤ} (heven : ∀ g : G, Even (degVal deg g))
    (χ : LocallyFiniteAltCharacter K deg) (hloop : IsLoopTrivialCharacter χ) :
    let _ : Fintype G := Fintype.ofFinite G
    ∃ φ : G → K, χ = ∑ a : G, φ a • altInnerChar K deg (pos a) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨φ, hφ⟩ := (isLoopTrivialCharacter_iff_exists_potential_of_even heven χ).mp hloop
  refine ⟨φ, LocallyFiniteAltCharacter.ext_pos fun u v ↦ ?_⟩
  rw [sum_evalPair]
  simp only [LocallyFiniteAltCharacter.smul_evalPair, altInnerChar_pos_pos_of_even heven,
    smul_eq_mul, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, hφ u v]

/-- When `G` is finite and `deg` is even-valued, `quasiInnerSubmodule K deg` equals
`(innerDerivationLieSubalgebra K deg heven).toSubmodule`. -/
theorem quasiInnerSubmodule_eq_inner_of_finite [Finite G] {deg : G →* Multiplicative ℤ}
    (heven : ∀ g : G, Even (degVal deg g)) :
    quasiInnerSubmodule K deg = (innerDerivationLieSubalgebra K deg heven).toSubmodule := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  refine le_antisymm (fun d hd0 ↦ ?_) (fun d hd ↦ ?_)
  · rcases mem_quasiInnerSubmodule.mp hd0 with ⟨hd, hloop⟩
    obtain ⟨φ, hφ⟩ := isLoopTrivialCharacter_eq_sum_altInnerChar_of_finite heven _ hloop
    have hd_eq : (⟨d, hd⟩ : paperGradedDerivationSubmodule K deg) =
        ∑ a : G, φ a • derivationOfCharacter (altInnerChar K deg (pos a)) := by
      have hsymm := congrArg (derivationEquivCharacter K deg).symm hφ
      rw [← derivationEquivCharacter_apply,
        (derivationEquivCharacter K deg).symm_apply_apply] at hsymm
      simpa only [derivationEquivCharacter_symm_apply, map_sum, map_smul] using hsymm
    have hval : d = ∑ a : G, φ a • innerPaperDerivation K deg (pos a) := by
      have hv := congrArg Subtype.val hd_eq
      simpa only [Submodule.coe_sum, SetLike.val_smul,
        derivationOfCharacter_altInnerChar] using hv
    rw [hval]
    refine (innerDerivationLieSubalgebra K deg heven).toSubmodule.sum_mem fun a _ ↦ ?_
    refine (innerDerivationLieSubalgebra K deg heven).toSubmodule.smul_mem _ ?_
    exact mem_innerDerivationLieSubalgebra.mpr
      ⟨elemOfSigned K (pos a), innerPaperDerivation_def ..⟩
  · rcases mem_innerDerivationLieSubalgebra.mp hd with ⟨x, rfl⟩
    exact innerGradedDerivation_mem_quasiInnerSubmodule deg x

variable (K) in
/-- When `G` is finite and `deg` is even-valued, `quasiInnerSubmodule K deg` is a `LieIdeal` of
`paperGradedDerivationLieSubalgebra K deg heven`. -/
noncomputable def quasiInnerLieIdeal [Finite G] (deg : G →* Multiplicative ℤ)
    (heven : ∀ g : G, Even (degVal deg g)) :
    LieIdeal K (paperGradedDerivationLieSubalgebra K deg heven) where
  carrier := { d | d.1 ∈ quasiInnerSubmodule K deg }
  zero_mem' := (quasiInnerSubmodule K deg).zero_mem
  add_mem' ha hb := (quasiInnerSubmodule K deg).add_mem ha hb
  smul_mem' r _ hx := (quasiInnerSubmodule K deg).smul_mem r hx
  lie_mem {d d₀} hd₀ := by
    change (d.1 ∘ₗ d₀.1 - d₀.1 ∘ₗ d.1) ∈ quasiInnerSubmodule K deg
    rw [quasiInnerSubmodule_eq_inner_of_finite heven] at hd₀ ⊢
    exact (innerDerivationLieIdeal K deg heven).lie_mem (x := d) (m := d₀) hd₀

theorem quasiInnerLieIdeal_def [Finite G] (deg : G →* Multiplicative ℤ)
    (heven : ∀ g : G, Even (degVal deg g)) :
    (quasiInnerLieIdeal K deg heven : Set (paperGradedDerivationLieSubalgebra K deg heven)) =
      { d | d.1 ∈ quasiInnerSubmodule K deg } := by
  rfl

@[simp, grind =] theorem mem_quasiInnerLieIdeal [Finite G] {deg : G →* Multiplicative ℤ}
    {heven : ∀ g : G, Even (degVal deg g)} {d : paperGradedDerivationLieSubalgebra K deg heven} :
    d ∈ quasiInnerLieIdeal K deg heven ↔
      (d : Module.End K (MonoidAlgebra K G)) ∈ quasiInnerSubmodule K deg := by
  exact Iff.rfl

theorem quasiInnerLieIdeal_eq_innerDerivationLieIdeal [Finite G] (deg : G →* Multiplicative ℤ)
    (heven : ∀ g : G, Even (degVal deg g)) :
    quasiInnerLieIdeal K deg heven = innerDerivationLieIdeal K deg heven := by
  ext d
  rw [mem_quasiInnerLieIdeal, quasiInnerSubmodule_eq_inner_of_finite heven]
  rfl

/-- **Remark after Proposition 3.7 (`cimart.tex:490`)**: if `τ` is a graded group character,
`z ∈ Subgroup.center G`, and there exists an even-degree element `g : G` with `τ g ≠ 0`, then
`centralDerivation K τ z` does not belong to `quasiInnerSubmodule K deg`. -/
theorem centralDerivation_not_mem_quasiInnerSubmodule_of_exists_even
    {deg : G →* Multiplicative ℤ} {τ : G → K} {z : G}
    (hτ : IsGradedGroupCharacter deg τ) (hz : z ∈ Subgroup.center G)
    (heven : ∃ g : G, Even (degVal deg g) ∧ τ g ≠ 0) :
    centralDerivation K τ z ∉ quasiInnerSubmodule K deg := by
  intro hmem
  rcases mem_quasiInnerSubmodule.mp hmem with ⟨hd, hloop⟩
  rcases heven with ⟨g, hg_even, hg_ne⟩
  have hcent : (pos g).2 ∈ Subgroup.centralizer {(⟨pos z⟩ : GammaObj deg).toSigned.2} :=
    Subgroup.mem_centralizer_singleton_iff.mpr
      (by rw [commute_iff_eq]; exact Subgroup.mem_center_iff.mp hz g)
  have hzero := hloop ⟨pos z⟩ (mkLoop ⟨pos z⟩ (pos g) (by rwa [pos_snd]) hcent)
  have hval := charOfDerivation_centralDerivation_mkLoop hτ hz hg_even
  exact hg_ne (hval.symm.trans hzero)

/-- Under an even grading, every nonzero central derivation lies outside
`quasiInnerSubmodule K deg`. -/
theorem centralDerivation_not_mem_quasiInnerSubmodule_of_even
    {deg : G →* Multiplicative ℤ} (heven : ∀ g : G, Even (degVal deg g))
    {τ : G → K} {z : G} (hτ : IsGradedGroupCharacter deg τ) (hz : z ∈ Subgroup.center G)
    (hne : centralDerivation K τ z ≠ 0) :
    centralDerivation K τ z ∉ quasiInnerSubmodule K deg := by
  refine centralDerivation_not_mem_quasiInnerSubmodule_of_exists_even hτ hz ?_
  by_contra hnone
  push Not at hnone
  apply hne
  refine (MonoidAlgebra.basis G K).ext fun g ↦ ?_
  rw [MonoidAlgebra.basis_apply, centralDerivation_single_one, hnone g (heven g), single_zero,
    LinearMap.zero_apply]

variable (K) in
/-- **Sharpness of the even-degree nonvanishing hypothesis (`cimart.tex:490`)**: over any
characteristic-zero commutative ring `K`, on `G = Multiplicative ℤ` with `deg = MonoidHom.id`,
`z = Multiplicative.ofAdd 1`, and `τ g = 1 - (-1)^{|g|} • 1`, `centralDerivation K τ z` is
nonzero yet belongs to `quasiInnerSubmodule K deg`. -/
theorem centralDerivation_mem_quasiInnerSubmodule_witness [CharZero K] :
    let deg : Multiplicative ℤ →* Multiplicative ℤ := MonoidHom.id _
    let z : Multiplicative ℤ := Multiplicative.ofAdd 1
    let τ : Multiplicative ℤ → K := fun g ↦ 1 - (degVal deg g).negOnePow • (1 : K)
    z ∈ Subgroup.center (Multiplicative ℤ) ∧
      IsGradedGroupCharacter deg τ ∧
      centralDerivation K τ z ≠ 0 ∧
      centralDerivation K τ z ∈ quasiInnerSubmodule K deg := by
  intro deg z τ
  have hw := centralDerivation_eq_innerPaperDerivation_witness K
  refine ⟨hw.1, hw.2.1, hw.2.2.2.2.1, ?_⟩
  rw [hw.2.2.2.2.2]
  exact innerPaperDerivation_mem_quasiInnerSubmodule deg (pos z)

end CommutatorAndFinite

/-! ### 3. Infinite finitely-generated counterexample (`LamplighterZ := ℤ ≀ ℤ`) -/

section LamplighterCounterexample
variable {K : Type*} [CommRing K]

/-- The `2`-generated infinite standard restricted wreath product `ℤ ≀ ℤ`. -/
abbrev LamplighterZ : Type :=
  StandardRestrictedWreathProduct (Multiplicative ℤ) (Multiplicative ℤ)

private noncomputable def lampBaseGen : LamplighterZ :=
  RestrictedWreathProduct.single (1 : Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ))

private def lampShiftGen : LamplighterZ :=
  SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))

private lemma subgroup_closure_lampGens_eq_top :
    Subgroup.closure ({lampBaseGen, lampShiftGen} : Set LamplighterZ) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  let H := Subgroup.closure ({lampBaseGen, lampShiftGen} : Set LamplighterZ)
  have hb : lampBaseGen ∈ H := Subgroup.subset_closure (by simp)
  have hs : lampShiftGen ∈ H := Subgroup.subset_closure (by simp)
  have h_inr (n : ℤ) : (SemidirectProduct.inr (Multiplicative.ofAdd n) : LamplighterZ) ∈ H := by
    have hpow : (Multiplicative.ofAdd n : Multiplicative ℤ) =
        (Multiplicative.ofAdd (1 : ℤ)) ^ n := by
      change n = n • (1 : ℤ)
      rw [smul_eq_mul, mul_one]
    rw [hpow, map_zpow]
    exact H.zpow_mem hs n
  have h_single1 (k : ℤ) : RestrictedWreathProduct.single (1 : Multiplicative ℤ)
      (Multiplicative.ofAdd k) ∈ H := by
    have hpow : (Multiplicative.ofAdd k : Multiplicative ℤ) =
        (Multiplicative.ofAdd (1 : ℤ)) ^ k := by
      change k = k • (1 : ℤ)
      rw [smul_eq_mul, mul_one]
    rw [hpow, map_zpow]
    exact H.zpow_mem hb k
  have h_single (i a : Multiplicative ℤ) :
      (RestrictedWreathProduct.single i a : LamplighterZ) ∈ H := by
    have hconj := RestrictedWreathProduct.inr_conj_single (A := Multiplicative ℤ)
      (Γ := Multiplicative ℤ) (I := Multiplicative ℤ) i 1 a
    rw [show (i • (1 : Multiplicative ℤ)) = i from mul_one i] at hconj
    rw [← hconj]
    exact H.mul_mem (H.mul_mem (h_inr (Multiplicative.toAdd i))
      (h_single1 (Multiplicative.toAdd a))) (H.inv_mem (h_inr (Multiplicative.toAdd i)))
  have h_inl : (SemidirectProduct.inl w.left : LamplighterZ) ∈ H := by
    have hprod := RestrictedBase.noncommProd_support_single w.left
    have hmap := congrArg (SemidirectProduct.inl :
      RestrictedBase (Multiplicative ℤ) (Multiplicative ℤ) →* LamplighterZ) hprod
    rw [Finset.map_noncommProd] at hmap
    rw [← hmap]
    refine Finset.noncommProd_induction w.left.support _ _ (fun x ↦ x ∈ H)
      (fun _ _ ↦ H.mul_mem) H.one_mem fun i _ ↦ ?_
    rw [← MonoidHom.comp_apply, ← RestrictedWreathProduct.single_def i]
    exact h_single i _
  rw [← SemidirectProduct.inl_left_mul_inr_right w]
  exact H.mul_mem h_inl (h_inr (Multiplicative.toAdd w.right))

/-- `LamplighterZ` is finitely generated (`2`-generated) and infinite. -/
theorem group_fg_lamplighterZ : Group.FG LamplighterZ :=
  Group.fg_iff.mpr ⟨{lampBaseGen, lampShiftGen}, subgroup_closure_lampGens_eq_top, by simp⟩

theorem infinite_lamplighterZ : Infinite LamplighterZ :=
  RestrictedWreathProduct.infinite_iff.mpr (Or.inl inferInstance)

variable (K) in
private noncomputable def lampPotential (w : LamplighterZ) : K := by
  classical
  exact if w.right = 1 ∧ ∃ n : ℕ,
      w.left = RestrictedBase.single (Multiplicative.ofAdd (n : ℤ)) (Multiplicative.ofAdd 1) then
    1
  else 0

private lemma lampPotential_eq_one_iff (w : LamplighterZ) :
    (w.right = 1 ∧ ∃ n : ℕ, w.left =
        RestrictedBase.single (Multiplicative.ofAdd (n : ℤ)) (Multiplicative.ofAdd 1)) ↔
      ∃ n : ℕ, w = RestrictedWreathProduct.single (Multiplicative.ofAdd (n : ℤ))
        (Multiplicative.ofAdd 1) := by
  constructor
  · rintro ⟨hr, n, hl⟩
    exact ⟨n, SemidirectProduct.ext (hl.trans (RestrictedWreathProduct.left_single _ _).symm)
      (hr.trans (RestrictedWreathProduct.right_single _ _).symm)⟩
  · rintro ⟨n, rfl⟩
    exact ⟨RestrictedWreathProduct.right_single _ _, n, RestrictedWreathProduct.left_single _ _⟩

private lemma lampPotential_eq_of_mem {w : LamplighterZ}
    (hw : ∃ n : ℕ, w = RestrictedWreathProduct.single (Multiplicative.ofAdd (n : ℤ))
      (Multiplicative.ofAdd 1)) : lampPotential K w = 1 := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ (h ((lampPotential_eq_one_iff w).mpr hw)).elim

private lemma exists_of_lampPotential_ne_zero {w : LamplighterZ} (hw : lampPotential K w ≠ 0) :
    ∃ n : ℕ, w = RestrictedWreathProduct.single (Multiplicative.ofAdd (n : ℤ))
      (Multiplicative.ofAdd 1) := by
  classical
  by_contra hc
  exact hw (ite_eq_right_iff.mpr fun h ↦ (hc ((lampPotential_eq_one_iff w).mp h)).elim)

private lemma conj_single_lamplighter (v : LamplighterZ) (i a : Multiplicative ℤ) :
    v * RestrictedWreathProduct.single i a * v⁻¹ =
      RestrictedWreathProduct.single (v.right * i) a := by
  rw [RestrictedWreathProduct.conj_single]
  have hcomm : (v.left : Multiplicative ℤ → Multiplicative ℤ) (v.right • i) * a *
      ((v.left : Multiplicative ℤ → Multiplicative ℤ) (v.right • i))⁻¹ = a := by
    rw [mul_assoc, mul_comm a, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hcomm]; rfl

private lemma lampPotential_diff_finite (v : LamplighterZ) :
    Set.Finite
      { u : LamplighterZ | lampPotential K (u * v⁻¹) - lampPotential K (v⁻¹ * u) ≠ 0 } := by
  classical
  let k : ℤ := Multiplicative.toAdd v.right
  let S₁ : Finset LamplighterZ := (Finset.range k.toNat).image fun n : ℕ ↦
    RestrictedWreathProduct.single (Multiplicative.ofAdd (n : ℤ)) (Multiplicative.ofAdd 1) * v
  let S₂ : Finset LamplighterZ := (Finset.range (-k).toNat).image fun m : ℕ ↦
    v * RestrictedWreathProduct.single (Multiplicative.ofAdd (m : ℤ)) (Multiplicative.ofAdd 1)
  refine (S₁ ∪ S₂).finite_toSet.subset fun u hu ↦ ?_
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_union] at hu ⊢
  have hcase : lampPotential K (u * v⁻¹) ≠ 0 ∨ lampPotential K (v⁻¹ * u) ≠ 0 := by
    by_contra! h0
    exact hu (by rw [h0.1, h0.2, sub_zero])
  rcases hcase with h1 | h2
  · left
    obtain ⟨n, hn⟩ := exists_of_lampPotential_ne_zero h1
    have hu_eq : u = RestrictedWreathProduct.single (Multiplicative.ofAdd (n : ℤ))
        (Multiplicative.ofAdd 1) * v := eq_mul_of_mul_inv_eq hn
    have hvu : v⁻¹ * u = RestrictedWreathProduct.single
        (Multiplicative.ofAdd ((n : ℤ) - k)) (Multiplicative.ofAdd 1) := by
      have hc := conj_single_lamplighter v⁻¹
        (Multiplicative.ofAdd (n : ℤ)) (Multiplicative.ofAdd 1)
      rw [inv_inv] at hc
      rw [hu_eq, ← mul_assoc, hc, SemidirectProduct.inv_right, mul_comm]
      rfl
    have hlt : (n : ℤ) < k := by
      by_contra! hk
      let m : ℕ := ((n : ℤ) - k).toNat
      have hm : (m : ℤ) = (n : ℤ) - k := Int.toNat_of_nonneg (sub_nonneg.mpr hk)
      have hvu_m : v⁻¹ * u = RestrictedWreathProduct.single (Multiplicative.ofAdd (m : ℤ))
          (Multiplicative.ofAdd 1) := by rwa [← hm] at hvu
      exact hu (by
        rw [lampPotential_eq_of_mem ⟨n, hn⟩, lampPotential_eq_of_mem ⟨m, hvu_m⟩, sub_self])
    exact Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Int.lt_toNat.mpr hlt), hu_eq.symm⟩
  · right
    obtain ⟨m, hm⟩ := exists_of_lampPotential_ne_zero h2
    have hu_eq : u = v * RestrictedWreathProduct.single (Multiplicative.ofAdd (m : ℤ))
        (Multiplicative.ofAdd 1) := eq_mul_of_inv_mul_eq hm
    have huv : u * v⁻¹ = RestrictedWreathProduct.single
        (Multiplicative.ofAdd ((m : ℤ) + k)) (Multiplicative.ofAdd 1) := by
      rw [hu_eq, conj_single_lamplighter, mul_comm]
      rfl
    have hlt : (m : ℤ) < -k := by
      by_contra! hk
      let n : ℕ := ((m : ℤ) + k).toNat
      have hn : (n : ℤ) = (m : ℤ) + k := Int.toNat_of_nonneg (by omega)
      have huv_n : u * v⁻¹ = RestrictedWreathProduct.single (Multiplicative.ofAdd (n : ℤ))
          (Multiplicative.ofAdd 1) := by rwa [← hn] at huv
      exact hu (by
        rw [lampPotential_eq_of_mem ⟨n, huv_n⟩, lampPotential_eq_of_mem ⟨m, hm⟩, sub_self])
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (Int.lt_toNat.mpr hlt), hu_eq.symm⟩

variable (K) in
private noncomputable def lampQuasiInnerChar :
    LocallyFiniteAltCharacter K (1 : LamplighterZ →* Multiplicative ℤ) where
  toGammaCharacter := GammaCharacter.ofEvalPair
    (fun u v ↦ (u.1 * v.1) • (lampPotential K (u.2 * v.2⁻¹) - lampPotential K (v.2⁻¹ * u.2)))
    fun {u₁ v₁ u₂ v₂} h ↦ by
      have hfst : u₁.1 * v₁.1⁻¹ = v₂.1⁻¹ * u₂.1 := by
        have h1 := congrArg Prod.fst h
        rw [signedTarget_fst, signedSource_fst,
          show degVal (1 : LamplighterZ →* Multiplicative ℤ) v₂.2 = 0 from rfl,
          Int.negOnePow_zero, one_mul] at h1
        exact h1
      have hsnd : u₁.2 * v₁.2⁻¹ = v₂.2⁻¹ * u₂.2 := by
        have h2 := congrArg Prod.snd h
        simpa only [signedTarget_snd, signedSource_snd, one_mul] using h2
      have hu2 : v₂.2 * u₁.2 * (v₂.2 * v₁.2)⁻¹ = u₂.2 * v₂.2⁻¹ := by
        rw [mul_inv_rev, ← mul_assoc, mul_assoc v₂.2 u₁.2, hsnd, ← mul_assoc, mul_inv_cancel,
          one_mul]
      have hv1 : (v₂.2 * v₁.2)⁻¹ * (v₂.2 * u₁.2) = v₁.2⁻¹ * u₁.2 := by
        rw [mul_inv_rev, mul_assoc v₁.2⁻¹, ← mul_assoc v₂.2⁻¹, inv_mul_cancel, one_mul]
      have hs1 : ((signedDegSign (1 : LamplighterZ →* Multiplicative ℤ) v₂ * v₂ * u₁).1 *
          (v₂ * v₁).1) = u₁.1 * v₁.1 := by
        have hd : (signedDegSign (1 : LamplighterZ →* Multiplicative ℤ) v₂).1 = 1 := by
          rw [signedDegSign_fst, show degVal (1 : LamplighterZ →* Multiplicative ℤ) v₂.2 = 0
            from rfl, Int.negOnePow_zero]
        simp only [Prod.fst_mul, hd, one_mul]
        rcases Int.units_eq_one_or u₁.1 with a | a <;>
          rcases Int.units_eq_one_or v₁.1 with b | b <;>
          rcases Int.units_eq_one_or v₂.1 with c | c <;> simp [a, b, c]
      have hs2 : u₂.1 * v₂.1 = u₁.1 * v₁.1 := by
        rcases Int.units_eq_one_or u₁.1 with a | a <;>
          rcases Int.units_eq_one_or v₁.1 with b | b <;>
          rcases Int.units_eq_one_or u₂.1 with c | c <;>
          rcases Int.units_eq_one_or v₂.1 with d | d <;> simp_all
      have hsnd_mul : (signedDegSign (1 : LamplighterZ →* Multiplicative ℤ) v₂ * v₂ * u₁).2 =
          v₂.2 * u₁.2 := by
        simp [signedDegSign_snd]
      rw [hsnd_mul, Prod.snd_mul, hu2, hv1, hs1, hs2, hsnd]
      simp only [smul_sub]
      abel
  locallyFinite' v := by
    refine (((lampPotential_diff_finite (K := K) v.2).image pos).union
      ((lampPotential_diff_finite (K := K) v.2).image neg)).subset fun u hu ↦ ?_
    have hne : lampPotential K (u.2 * v.2⁻¹) - lampPotential K (v.2⁻¹ * u.2) ≠ 0 := by
      intro h0
      apply hu
      rw [GammaCharacter.ofEvalPair_evalPair, h0, smul_zero]
    exact (signedGroup_eq_pos_or_neg u).imp
      (fun h ↦ ⟨u.2, hne, h.symm⟩) (fun h ↦ ⟨u.2, hne, h.symm⟩)
  alt' u v := by simp [neg_mul, mul_neg, Units.neg_smul]

private lemma lampQuasiInnerChar_evalPair (u v : SignedGroup LamplighterZ) :
    (lampQuasiInnerChar K).evalPair u v =
      (u.1 * v.1) • (lampPotential K (u.2 * v.2⁻¹) - lampPotential K (v.2⁻¹ * u.2)) := by
  rw [LocallyFiniteAltCharacter.evalPair_def, GammaCharacter.evalPair_def]
  rfl

private lemma lampQuasiInnerChar_loop_trivial :
    IsLoopTrivialCharacter (lampQuasiInnerChar K) := by
  have heven : ∀ g : LamplighterZ, Even (degVal (1 : LamplighterZ →* Multiplicative ℤ) g) :=
    fun _ ↦ by rw [degVal_def, MonoidHom.one_apply, toAdd_one]; exact ⟨0, rfl⟩
  rw [isLoopTrivialCharacter_iff_exists_potential_of_even heven]
  refine ⟨lampPotential K, fun u v ↦ ?_⟩
  simp only [lampQuasiInnerChar_evalPair, pos_fst, pos_snd, one_mul, one_smul]

variable (K) in
/-- Quasi-inner derivation `d₀ ∈ QInnDer(K[ℤ ≀ ℤ])` defined by the half-line potential
`1_{n ≥ 0} (δ_n, 1)`. -/
noncomputable def lamplighterQuasiInnerDeriv :
    MonoidAlgebra K LamplighterZ →ₗ[K] MonoidAlgebra K LamplighterZ :=
  (derivationOfCharacter (lampQuasiInnerChar K)).1

theorem lamplighterQuasiInnerDeriv_mem :
    lamplighterQuasiInnerDeriv K ∈
      quasiInnerSubmodule K (1 : LamplighterZ →* Multiplicative ℤ) := by
  refine mem_quasiInnerSubmodule.mpr ⟨(derivationOfCharacter (lampQuasiInnerChar K)).2, ?_⟩
  have hch : charOfDerivation (derivationOfCharacter (lampQuasiInnerChar K)) =
      lampQuasiInnerChar K := by
    simpa only [derivationEquivCharacter_apply, derivationEquivCharacter_symm_apply] using
      (derivationEquivCharacter K (1 : LamplighterZ →* Multiplicative ℤ)).apply_symm_apply
        (lampQuasiInnerChar K)
  rw [show (⟨lamplighterQuasiInnerDeriv K, (derivationOfCharacter (lampQuasiInnerChar K)).2⟩ :
      paperGradedDerivationSubmodule K (1 : LamplighterZ →* Multiplicative ℤ)) =
      derivationOfCharacter (lampQuasiInnerChar K) from rfl, hch]
  exact lampQuasiInnerChar_loop_trivial

private lemma lampQuasiInnerDeriv_apply_shift :
    lamplighterQuasiInnerDeriv K (single lampShiftGen 1) =
      single (lampBaseGen * lampShiftGen) 1 := by
  classical
  let w₀ := lampBaseGen * lampShiftGen
  have hval (u : LamplighterZ) :
      (lampQuasiInnerChar K).evalPair (pos u) (pos lampShiftGen) =
        if u = w₀ then (1 : K) else 0 := by
    simp only [lampQuasiInnerChar_evalPair, pos_fst, pos_snd, one_mul, one_smul]
    by_cases hu : u = w₀
    · subst hu
      have hw1 : w₀ * lampShiftGen⁻¹ =
          RestrictedWreathProduct.single (Multiplicative.ofAdd (0 : ℤ))
            (Multiplicative.ofAdd 1) := by
        simp [w₀, lampBaseGen]
      have hw2 : lampShiftGen⁻¹ * w₀ =
          RestrictedWreathProduct.single (Multiplicative.ofAdd (-1 : ℤ))
            (Multiplicative.ofAdd 1) := by
        simp only [w₀, ← mul_assoc]
        have h := conj_single_lamplighter lampShiftGen⁻¹ (1 : Multiplicative ℤ)
          (Multiplicative.ofAdd 1)
        simpa [lampShiftGen, lampBaseGen] using h
      have hp1 : lampPotential K (w₀ * lampShiftGen⁻¹) = 1 :=
        lampPotential_eq_of_mem ⟨0, hw1⟩
      have hp2 : lampPotential K (lampShiftGen⁻¹ * w₀) = 0 := by
        refine ite_eq_right_iff.mpr fun h ↦ False.elim ?_
        obtain ⟨n, hn⟩ := (lampPotential_eq_one_iff _).mp h
        rw [hw2] at hn
        have hl := congrArg (fun x : LamplighterZ ↦
          (x.left : Multiplicative ℤ → Multiplicative ℤ) (Multiplicative.ofAdd (-1 : ℤ))) hn
        have hne : (Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) ≠
            Multiplicative.ofAdd (n : ℤ) := fun he ↦ by
          have h : (-1 : ℤ) = (n : ℤ) := congrArg Multiplicative.toAdd he
          omega
        simp only [RestrictedWreathProduct.left_single, RestrictedBase.single_apply_self,
          RestrictedBase.single_apply_of_ne hne] at hl
        exact (by decide : Multiplicative.ofAdd (1 : ℤ) ≠ 1) hl
      rw [hp1, hp2, sub_zero, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hu h).elim]
      by_cases h1 : lampPotential K (u * lampShiftGen⁻¹) = 0
      · by_cases h2 : lampPotential K (lampShiftGen⁻¹ * u) = 0
        · rw [h1, h2, sub_zero]
        · obtain ⟨m, hm⟩ := exists_of_lampPotential_ne_zero h2
          have huv : u * lampShiftGen⁻¹ =
              RestrictedWreathProduct.single (Multiplicative.ofAdd ((m + 1 : ℕ) : ℤ))
                (Multiplicative.ofAdd 1) := by
            rw [eq_mul_of_inv_mul_eq hm, conj_single_lamplighter]
            refine congrArg (fun i ↦ RestrictedWreathProduct.single i _) ?_
            simp only [lampShiftGen, SemidirectProduct.right_inr, Nat.cast_add, Nat.cast_one]
            change Multiplicative.ofAdd (1 + (m : ℤ)) = Multiplicative.ofAdd ((m : ℤ) + 1)
            rw [add_comm]
          rw [lampPotential_eq_of_mem ⟨m + 1, huv⟩, lampPotential_eq_of_mem ⟨m, hm⟩, sub_self]
      · obtain ⟨n, hn⟩ := exists_of_lampPotential_ne_zero h1
        have hn0 : n ≠ 0 := by
          rintro rfl
          exact hu (eq_mul_of_mul_inv_eq hn)
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        have hvu : lampShiftGen⁻¹ * u =
            RestrictedWreathProduct.single (Multiplicative.ofAdd (m : ℤ))
              (Multiplicative.ofAdd 1) := by
          have hc := conj_single_lamplighter lampShiftGen⁻¹
            (Multiplicative.ofAdd (m.succ : ℤ)) (Multiplicative.ofAdd 1)
          rw [inv_inv] at hc
          rw [eq_mul_of_mul_inv_eq hn, ← mul_assoc, hc]
          refine congrArg (fun i ↦ RestrictedWreathProduct.single i _) ?_
          simp only [lampShiftGen, SemidirectProduct.inv_right, SemidirectProduct.right_inr,
            Nat.cast_succ]
          change Multiplicative.ofAdd (-1 + ((m : ℤ) + 1)) = Multiplicative.ofAdd (m : ℤ)
          ring_nf
        rw [lampPotential_eq_of_mem ⟨m.succ, hn⟩, lampPotential_eq_of_mem ⟨m, hvu⟩, sub_self]
  change (derivationOfCharacter (lampQuasiInnerChar K)).1 (single lampShiftGen 1) = _
  rw [derivationOfCharacter_single]
  simp_rw [hval]
  rw [finsum_eq_single (fun u ↦ single u (if u = w₀ then (1 : K) else 0)) w₀
    (fun u hu ↦ by simp [hu]), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

private noncomputable def lampUnitNeg (i : Multiplicative ℤ) : LamplighterZ :=
  RestrictedWreathProduct.single i (Multiplicative.ofAdd (-1 : ℤ))

variable (K) in
private noncomputable def lampLeftSum (w : LamplighterZ) : MonoidAlgebra K LamplighterZ :=
  ∑ i ∈ w.left.support,
    ((Multiplicative.toAdd ((w.left : Multiplicative ℤ → Multiplicative ℤ) i) : ℤ) : K) •
      single (lampUnitNeg i) (1 : K)

private lemma lampLeftSum_eq_sum_of_subset (w : LamplighterZ)
    {S : Finset (Multiplicative ℤ)} (hS : w.left.support ⊆ S) :
    lampLeftSum K w = ∑ i ∈ S,
      ((Multiplicative.toAdd ((w.left : Multiplicative ℤ → Multiplicative ℤ) i) : ℤ) : K) •
        single (lampUnitNeg i) (1 : K) := by
  refine Finset.sum_subset hS fun i _ hi ↦ ?_
  rw [RestrictedBase.mem_support_iff, not_not] at hi
  rw [hi]
  simp

variable (K) in
/-- Outer derivation `d ∈ Der(K[ℤ ≀ ℤ])` subtracting `1` from each non-identity lamp coordinate
with multiplicity. -/
noncomputable def lamplighterOuterDeriv :
    MonoidAlgebra K LamplighterZ →ₗ[K] MonoidAlgebra K LamplighterZ :=
  (MonoidAlgebra.basis LamplighterZ K).constr K fun w ↦ lampLeftSum K w * single w 1

private lemma lampOuterDeriv_single (w : LamplighterZ) :
    lamplighterOuterDeriv K (single w 1) = lampLeftSum K w * single w 1 := by
  rw [lamplighterOuterDeriv, ← MonoidAlgebra.basis_apply, Module.Basis.constr_basis,
    MonoidAlgebra.basis_apply]

theorem lamplighterOuterDeriv_mem :
    lamplighterOuterDeriv K ∈
      paperGradedDerivationSubmodule K (1 : LamplighterZ →* Multiplicative ℤ) := by
  classical
  refine mem_paperGradedDerivationSubmodule.mpr
    (isPaperGradedDerivation_iff_single.mpr fun w₁ w₂ ↦ ?_)
  rw [lampOuterDeriv_single, lampOuterDeriv_single, lampOuterDeriv_single,
    show degVal (1 : LamplighterZ →* Multiplicative ℤ) w₁ = 0 from rfl, Int.negOnePow_zero,
    one_smul]
  let S : Finset (Multiplicative ℤ) :=
    (w₁ * w₂).left.support ∪ w₁.left.support ∪ w₂.left.support.image (w₁.right * ·)
  have hs12 : (w₁ * w₂).left.support ⊆ S :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hs1 : w₁.left.support ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hs2 : w₂.left.support.image (w₁.right * ·) ⊆ S := Finset.subset_union_right
  have hconj : single w₁ (1 : K) * (lampLeftSum K w₂ * single w₂ 1) =
      (∑ i ∈ w₂.left.support.image (w₁.right * ·),
        ((Multiplicative.toAdd
            ((w₂.left : Multiplicative ℤ → Multiplicative ℤ) (w₁.right⁻¹ * i)) : ℤ) : K) •
          single (lampUnitNeg i) (1 : K)) * single (w₁ * w₂) 1 := by
    rw [lampLeftSum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_bij (fun j _ ↦ w₁.right * j)
      (fun j hj ↦ Finset.mem_image_of_mem _ hj) (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun i hi ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨j, hj, rfl⟩)
      fun j _ ↦ ?_
    simp only [mul_smul_comm, smul_mul_assoc, single_mul_single, mul_one,
      inv_mul_cancel_left, lampUnitNeg]
    congr 2
    calc
      w₁ * (RestrictedWreathProduct.single j (Multiplicative.ofAdd (-1 : ℤ)) * w₂)
        = (w₁ * RestrictedWreathProduct.single j (Multiplicative.ofAdd (-1 : ℤ)) * w₁⁻¹) *
            (w₁ * w₂) := by simp [mul_assoc]
      _ = RestrictedWreathProduct.single (w₁.right * j) (Multiplicative.ofAdd (-1 : ℤ)) *
            (w₁ * w₂) := by rw [conj_single_lamplighter]
  have hshift :
      (∑ i ∈ w₂.left.support.image (w₁.right * ·),
        ((Multiplicative.toAdd
            ((w₂.left : Multiplicative ℤ → Multiplicative ℤ) (w₁.right⁻¹ * i)) : ℤ) : K) •
          single (lampUnitNeg i) (1 : K)) =
      ∑ i ∈ S,
        ((Multiplicative.toAdd
            ((w₂.left : Multiplicative ℤ → Multiplicative ℤ) (w₁.right⁻¹ * i)) : ℤ) : K) •
          single (lampUnitNeg i) (1 : K) := by
    refine Finset.sum_subset hs2 fun i _ hi ↦ ?_
    have hnot : w₁.right⁻¹ * i ∉ w₂.left.support := fun hm ↦
      hi (Finset.mem_image.mpr ⟨w₁.right⁻¹ * i, hm, mul_inv_cancel_left _ _⟩)
    rw [RestrictedBase.mem_support_iff, not_not] at hnot
    rw [hnot]
    simp
  rw [hconj, hshift, lampLeftSum_eq_sum_of_subset (w₁ * w₂) hs12,
    lampLeftSum_eq_sum_of_subset w₁ hs1, mul_assoc, single_mul_single, one_mul, ← add_mul]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_smul, ← Int.cast_add, ← toAdd_mul]
  congr 2
  exact RestrictedWreathProduct.mul_left_apply w₁ w₂ i

private lemma lampOuterDeriv_apply_shift :
    lamplighterOuterDeriv K (single lampShiftGen 1) = 0 := by
  rw [lampOuterDeriv_single, lampLeftSum,
    show lampShiftGen.left = 1 from SemidirectProduct.left_inr (Multiplicative.ofAdd (1 : ℤ)),
    RestrictedBase.support_one, Finset.sum_empty, zero_mul]

private lemma lampOuterDeriv_apply_base_mul_shift :
    lamplighterOuterDeriv K (single (lampBaseGen * lampShiftGen) 1) = single lampShiftGen 1 := by
  rw [lampOuterDeriv_single, lampLeftSum]
  have hleft : (lampBaseGen * lampShiftGen).left =
      RestrictedBase.single (1 : Multiplicative ℤ) (Multiplicative.ofAdd 1) := by
    simp [lampBaseGen, lampShiftGen]
  have hsupp : (lampBaseGen * lampShiftGen).left.support = {1} := by
    rw [hleft]
    exact RestrictedBase.support_single_of_ne (by decide)
  rw [hsupp, Finset.sum_singleton, hleft, RestrictedBase.single_apply_self,
    show Multiplicative.toAdd (Multiplicative.ofAdd (1 : ℤ)) = 1 from rfl, Int.cast_one,
    one_smul, lampUnitNeg, single_mul_single, one_mul, ← mul_assoc]
  have hcancel : RestrictedWreathProduct.single (1 : Multiplicative ℤ)
      (Multiplicative.ofAdd (-1)) * lampBaseGen = (1 : LamplighterZ) := by
    rw [lampBaseGen, ← map_mul, show Multiplicative.ofAdd (-1 : ℤ) * Multiplicative.ofAdd 1 = 1
      from rfl, map_one]
  rw [hcancel, one_mul]

/-- Concrete witness on `LamplighterZ := ℤ ≀ ℤ` over any nontrivial commutative ring `K` with
trivial grading `deg = 1`: `lamplighterQuasiInnerDeriv K ∈ QInnDer` and
`lamplighterOuterDeriv K ∈ Der`, yet
`[lamplighterOuterDeriv K, lamplighterQuasiInnerDeriv K] ∉ QInnDer`. -/
theorem lamplighterZ_commutator_not_mem_quasiInnerSubmodule [Nontrivial K] :
    let deg : LamplighterZ →* Multiplicative ℤ := 1
    lamplighterQuasiInnerDeriv K ∈ quasiInnerSubmodule K deg ∧
      lamplighterOuterDeriv K ∈ paperGradedDerivationSubmodule K deg ∧
      lamplighterOuterDeriv K ∘ₗ lamplighterQuasiInnerDeriv K -
        lamplighterQuasiInnerDeriv K ∘ₗ lamplighterOuterDeriv K ∉ quasiInnerSubmodule K deg := by
  intro deg
  refine ⟨lamplighterQuasiInnerDeriv_mem, lamplighterOuterDeriv_mem, fun hmem ↦ ?_⟩
  rcases mem_quasiInnerSubmodule.mp hmem with ⟨hder, hloop⟩
  have hev : Even (degVal deg (pos lampShiftGen).2) := by
    rw [degVal_def, MonoidHom.one_apply, toAdd_one]
    exact ⟨0, rfl⟩
  let φ : (⟨pos (1 : LamplighterZ)⟩ : GammaObj deg) ⟶ ⟨pos (1 : LamplighterZ)⟩ :=
    mkLoop ⟨pos (1 : LamplighterZ)⟩ (pos lampShiftGen) hev
      (Subgroup.mem_centralizer_singleton_iff.mpr (by rw [commute_iff_eq]; simp))
  let D : paperGradedDerivationSubmodule K deg :=
    ⟨_, mem_paperGradedDerivationSubmodule.mpr hder⟩
  have h0 : (charOfDerivation D).toGammaCharacter.toFun φ = 0 :=
    hloop ⟨pos (1 : LamplighterZ)⟩ φ
  rw [GammaCharacter.toFun_eq_evalPair] at h0
  dsimp only [φ] at h0
  rw [mkLoop_val, pos_one, one_mul, ← LocallyFiniteAltCharacter.evalPair_def,
    charOfDerivation_evalPair_pos] at h0
  have heval : (lamplighterOuterDeriv K ∘ₗ lamplighterQuasiInnerDeriv K -
      lamplighterQuasiInnerDeriv K ∘ₗ lamplighterOuterDeriv K) (single lampShiftGen 1) =
      single lampShiftGen 1 := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, lampQuasiInnerDeriv_apply_shift,
      lampOuterDeriv_apply_base_mul_shift, lampOuterDeriv_apply_shift, map_zero, sub_zero]
  change (D.1 (single lampShiftGen 1)).coeff lampShiftGen = 0 at h0
  rw [show D.1 = lamplighterOuterDeriv K ∘ₗ lamplighterQuasiInnerDeriv K -
      lamplighterQuasiInnerDeriv K ∘ₗ lamplighterOuterDeriv K from rfl,
    heval, coeff_single, Finsupp.single_eq_same] at h0
  exact one_ne_zero h0

/-- **Counterexample on infinite finitely generated groups**: over any nontrivial commutative
ring `K` (including `ℂ`), there exist an infinite finitely generated group `G` and an even grading
`deg` for which `quasiInnerSubmodule K deg` fails to be a Lie ideal of
`paperGradedDerivationLieSubalgebra K deg heven`. -/
theorem quasiInner_not_lieIdeal_on_fg_group [Nontrivial K] :
    ∃ (G : Type) (_ : Group G) (_ : Group.FG G) (_ : Infinite G)
      (deg : G →* Multiplicative ℤ) (heven : ∀ g : G, Even (degVal deg g))
      (d d₀ : paperGradedDerivationLieSubalgebra K deg heven),
      (d₀ : Module.End K (MonoidAlgebra K G)) ∈ quasiInnerSubmodule K deg ∧
        ((⁅d, d₀⁆ : paperGradedDerivationLieSubalgebra K deg heven) :
          Module.End K (MonoidAlgebra K G)) ∉ quasiInnerSubmodule K deg := by
  let deg : LamplighterZ →* Multiplicative ℤ := 1
  have heven : ∀ g : LamplighterZ, Even (degVal deg g) := fun _ ↦ by
    rw [degVal_def, MonoidHom.one_apply, toAdd_one]
    exact ⟨0, rfl⟩
  obtain ⟨hd0, hd, hnot⟩ := lamplighterZ_commutator_not_mem_quasiInnerSubmodule (K := K)
  refine ⟨LamplighterZ, inferInstance, group_fg_lamplighterZ, infinite_lamplighterZ, deg, heven,
    ⟨lamplighterOuterDeriv K, mem_paperGradedDerivationLieSubalgebra.mpr hd⟩,
    ⟨lamplighterQuasiInnerDeriv K, mem_paperGradedDerivationLieSubalgebra.mpr
      (quasiInnerSubmodule_le_paperGradedDerivationSubmodule deg hd0)⟩,
    hd0, hnot⟩

end LamplighterCounterexample

end Papers.arxiv_2503_21784
