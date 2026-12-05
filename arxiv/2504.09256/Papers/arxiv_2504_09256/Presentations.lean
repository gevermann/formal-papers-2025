module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad N. Nasser, "On extensions of the standard representation of the braid group to the Singular
Braid group", arXiv:2504.09256, https://arxiv.org/abs/2504.09256v1. Original paper copyright (c)
2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.GroupTheory.SpecificGroups.Braid.Basic

/-!
# Presentations of the Singular and Virtual Singular Braid Monoids and Groups

This module formalizes the monoid and group presentations of the singular braid monoid `SM_n`,
the singular braid group `SB_n`, the virtual singular braid monoid `VSM_n`, and the virtual
singular braid group `VSB_n` on `n` strands, together with the canonical homomorphisms from the
classical braid group `TauCeti.BraidGroup n` and the predicates characterizing extensions of
matrix representations of `B_n` to `SB_n` and `VSB_n`.

## Main declarations

* `Papers.arxiv_2504_09256.SingularBraidMonoidGen`,
  `Papers.arxiv_2504_09256.SingularBraidMonoid`: generators and monoid presentation of `SM_n`.
* `Papers.arxiv_2504_09256.SingularBraidGen`, `Papers.arxiv_2504_09256.SingularBraidGroup`:
  generators and group presentation of `SB_n`, with universal property `SingularBraidGroup.lift`,
  generator induction `SingularBraidGroup.gen_induction_on`, and defining relations `(1)`–`(7)`.
* `Papers.arxiv_2504_09256.SingularBraidMonoid.toGroup`,
  `Papers.arxiv_2504_09256.braidToSingularBraidGroup`,
  `Papers.arxiv_2504_09256.singularBraidToBraidGroup`,
  `Papers.arxiv_2504_09256.braidToSingularBraidGroup_injective`: canonical homomorphisms
  relating `SM_n`, `B_n`, and `SB_n`, and injectivity of `B_n →* SB_n` via retraction.
* `Papers.arxiv_2504_09256.VirtualSingularBraidMonoidGen`,
  `Papers.arxiv_2504_09256.VirtualSingularBraidMonoid`: generators and monoid presentation of
  `VSM_n`.
* `Papers.arxiv_2504_09256.VirtualSingularBraidGen`,
  `Papers.arxiv_2504_09256.VirtualSingularBraidGroup`: generators and group presentation of
  `VSB_n`, with universal property `VirtualSingularBraidGroup.lift`, generator induction
  `VirtualSingularBraidGroup.gen_induction_on`, and defining relations `(1)`–`(13)`.
* `Papers.arxiv_2504_09256.VirtualSingularBraidMonoid.toGroup`,
  `Papers.arxiv_2504_09256.braidToVirtualSingularBraidGroup`,
  `Papers.arxiv_2504_09256.singularToVirtualSingularBraidGroup`: canonical homomorphisms into
  `VSB_n`, underlying permutation homomorphism `virtualSingularPermHom`, and injectivity for
  `n ≤ 2` via retraction.
* `Papers.arxiv_2504_09256.IsSingularBraidExtension`,
  `Papers.arxiv_2504_09256.IsVirtualSingularBraidExtension`: predicates stating that a matrix
  representation of `SB_n` or `VSB_n` extends a given representation of `B_n`.

## Source correspondence

* Section 2 of `arXiv:2504.09256v1`:
  - Definition 1 (`eqs1`–`eqs2`): classical Artin presentation of `B_n` (`TauCeti.BraidGroup n`).
  - Definition 2 (`eqs3`–`eqs7`): presentations of `SM_n` (`SingularBraidMonoid n`) and `SB_n`
    (`SingularBraidGroup n`).
  - Definition 3 (`eqs81`–`eqs131`): presentations of `VSM_n` (`VirtualSingularBraidMonoid n`)
    and `VSB_n` (`VirtualSingularBraidGroup n`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_09256

private lemma freeGroupLift_mul_inv_eq_one {α G : Type*} [Group G] (f : α → G)
    {x y : FreeGroup α} (h : FreeGroup.lift f x = FreeGroup.lift f y) :
    FreeGroup.lift f (x * y⁻¹) = 1 := by
  rw [map_mul, map_inv, mul_inv_eq_one]
  exact h

/-! ### Singular Braid Monoid `SM_n` -/

/-- Generators of the singular braid monoid `SM_n` on `n` strands: positive classical crossings
`sigmaPos i`, negative classical crossings `sigmaNeg i`, and singular crossings `tau i`, indexed
by `i : Fin (n - 1)`. -/
inductive SingularBraidMonoidGen (n : ℕ) : Type
  | sigmaPos (i : Fin (n - 1))
  | sigmaNeg (i : Fin (n - 1))
  | tau (i : Fin (n - 1))
  deriving DecidableEq

/-- Defining monoid relations of the singular braid monoid `SM_n` on `FreeMonoid`. -/
inductive SingularBraidMonoid.rel (n : ℕ) :
    FreeMonoid (SingularBraidMonoidGen n) → FreeMonoid (SingularBraidMonoidGen n) → Prop
  | sigmaPos_sigmaNeg (i : Fin (n - 1)) :
      SingularBraidMonoid.rel n (.of (.sigmaPos i) * .of (.sigmaNeg i)) 1
  | sigmaNeg_sigmaPos (i : Fin (n - 1)) :
      SingularBraidMonoid.rel n (.of (.sigmaNeg i) * .of (.sigmaPos i)) 1
  | braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      SingularBraidMonoid.rel n
        (.of (.sigmaPos i) * .of (.sigmaPos j) * .of (.sigmaPos i))
        (.of (.sigmaPos j) * .of (.sigmaPos i) * .of (.sigmaPos j))
  | sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
      SingularBraidMonoid.rel n
        (.of (.sigmaPos i) * .of (.sigmaPos j))
        (.of (.sigmaPos j) * .of (.sigmaPos i))
  | tau_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
      SingularBraidMonoid.rel n
        (.of (.tau i) * .of (.tau j))
        (.of (.tau j) * .of (.tau i))
  | tau_sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      SingularBraidMonoid.rel n
        (.of (.tau i) * .of (.sigmaPos j))
        (.of (.sigmaPos j) * .of (.tau i))
  | tau_sigma_self (i : Fin (n - 1)) :
      SingularBraidMonoid.rel n
        (.of (.tau i) * .of (.sigmaPos i))
        (.of (.sigmaPos i) * .of (.tau i))
  | braid_tau_left {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      SingularBraidMonoid.rel n
        (.of (.sigmaPos i) * .of (.sigmaPos j) * .of (.tau i))
        (.of (.tau j) * .of (.sigmaPos i) * .of (.sigmaPos j))
  | braid_tau_right {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      SingularBraidMonoid.rel n
        (.of (.sigmaPos j) * .of (.sigmaPos i) * .of (.tau j))
        (.of (.tau i) * .of (.sigmaPos j) * .of (.sigmaPos i))

/-- The singular braid monoid `SM_n` on `n` strands. -/
abbrev SingularBraidMonoid (n : ℕ) : Type :=
  PresentedMonoid (SingularBraidMonoid.rel n)

namespace SingularBraidMonoid

variable {n : ℕ}

/-- The positive classical crossing generator `σ_i` in `SM_n`. -/
def sigmaPos (i : Fin (n - 1)) : SingularBraidMonoid n :=
  PresentedMonoid.of _ (.sigmaPos i)

/-- The negative classical crossing generator `σ_i⁻¹` in `SM_n`. -/
def sigmaNeg (i : Fin (n - 1)) : SingularBraidMonoid n :=
  PresentedMonoid.of _ (.sigmaNeg i)

/-- The singular crossing generator `τ_i` in `SM_n`. -/
def tau (i : Fin (n - 1)) : SingularBraidMonoid n :=
  PresentedMonoid.of _ (.tau i)

/-- Universal property of `SingularBraidMonoid n`: any three families of elements in a monoid `M`
satisfying the inverse and Baez–Birman relations induce a monoid homomorphism `SM_n →* M`. -/
def lift {M : Type*} [Monoid M] (fPos fNeg fTau : Fin (n - 1) → M)
    (hposNeg : ∀ i : Fin (n - 1), fPos i * fNeg i = 1)
    (hnegPos : ∀ i : Fin (n - 1), fNeg i * fPos i = 1)
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fPos i * fPos j * fPos i = fPos j * fPos i * fPos j)
    (hscomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j →
      fPos i * fPos j = fPos j * fPos i)
    (htcomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j →
      fTau i * fTau j = fTau j * fTau i)
    (htscomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fTau i * fPos j = fPos j * fTau i)
    (htsself : ∀ i : Fin (n - 1), fTau i * fPos i = fPos i * fTau i)
    (hbraidTauLeft : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fPos i * fPos j * fTau i = fTau j * fPos i * fPos j)
    (hbraidTauRight : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fPos j * fPos i * fTau j = fTau i * fPos j * fPos i) :
    SingularBraidMonoid n →* M :=
  PresentedMonoid.lift
    (fun x ↦ match x with
      | .sigmaPos i => fPos i
      | .sigmaNeg i => fNeg i
      | .tau i => fTau i)
    (by
      intro a b hab
      cases hab with
      | sigmaPos_sigmaNeg i => simpa using hposNeg i
      | sigmaNeg_sigmaPos i => simpa using hnegPos i
      | braid h => simpa [mul_assoc] using hbraid h
      | sigma_comm h => simpa using hscomm h
      | tau_comm h => simpa using htcomm h
      | tau_sigma_comm h => simpa using htscomm h
      | tau_sigma_self i => simpa using htsself i
      | braid_tau_left h => simpa [mul_assoc] using hbraidTauLeft h
      | braid_tau_right h => simpa [mul_assoc] using hbraidTauRight h)

/-- Evaluation of `SingularBraidMonoid.lift` on `sigmaPos i`. -/
@[simp]
theorem lift_sigmaPos {M : Type*} [Monoid M] (fPos fNeg fTau : Fin (n - 1) → M)
    (hposNeg) (hnegPos) (hbraid) (hscomm) (htcomm) (htscomm) (htsself)
    (hbraidTauLeft) (hbraidTauRight) (i : Fin (n - 1)) :
    lift fPos fNeg fTau hposNeg hnegPos hbraid hscomm htcomm htscomm htsself
      hbraidTauLeft hbraidTauRight (sigmaPos i) = fPos i :=
  (rfl)

/-- Evaluation of `SingularBraidMonoid.lift` on `sigmaNeg i`. -/
@[simp]
theorem lift_sigmaNeg {M : Type*} [Monoid M] (fPos fNeg fTau : Fin (n - 1) → M)
    (hposNeg) (hnegPos) (hbraid) (hscomm) (htcomm) (htscomm) (htsself)
    (hbraidTauLeft) (hbraidTauRight) (i : Fin (n - 1)) :
    lift fPos fNeg fTau hposNeg hnegPos hbraid hscomm htcomm htscomm htsself
      hbraidTauLeft hbraidTauRight (sigmaNeg i) = fNeg i :=
  (rfl)

/-- Evaluation of `SingularBraidMonoid.lift` on `tau i`. -/
@[simp]
theorem lift_tau {M : Type*} [Monoid M] (fPos fNeg fTau : Fin (n - 1) → M)
    (hposNeg) (hnegPos) (hbraid) (hscomm) (htcomm) (htscomm) (htsself)
    (hbraidTauLeft) (hbraidTauRight) (i : Fin (n - 1)) :
    lift fPos fNeg fTau hposNeg hnegPos hbraid hscomm htcomm htscomm htsself
      hbraidTauLeft hbraidTauRight (tau i) = fTau i :=
  (rfl)

/-- Two monoid homomorphisms from `SingularBraidMonoid n` agree if they agree on `sigmaPos`,
`sigmaNeg`, and `tau`. -/
@[ext]
theorem hom_ext {M : Type*} [Monoid M] {f g : SingularBraidMonoid n →* M}
    (hPos : ∀ i, f (sigmaPos i) = g (sigmaPos i))
    (hNeg : ∀ i, f (sigmaNeg i) = g (sigmaNeg i))
    (hTau : ∀ i, f (tau i) = g (tau i)) : f = g := by
  refine PresentedMonoid.ext _ fun x ↦ ?_
  cases x with
  | sigmaPos i => exact hPos i
  | sigmaNeg i => exact hNeg i
  | tau i => exact hTau i

/-- Right inverse relation `σ_i * σ_i⁻¹ = 1` in `SM_n`. -/
@[simp]
theorem sigmaPos_mul_sigmaNeg (i : Fin (n - 1)) : sigmaPos i * sigmaNeg i = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.sigmaPos_sigmaNeg i)

/-- Left inverse relation `σ_i⁻¹ * σ_i = 1` in `SM_n`. -/
@[simp]
theorem sigmaNeg_mul_sigmaPos (i : Fin (n - 1)) : sigmaNeg i * sigmaPos i = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.sigmaNeg_sigmaPos i)

/-- Braid relation `(1)` for adjacent classical crossings in `SM_n`. -/
theorem sigmaPos_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigmaPos i * sigmaPos j * sigmaPos i = sigmaPos j * sigmaPos i * sigmaPos j := by
  rcases h with h | h
  · exact PresentedMonoid.mk_eq_mk_of_rel (.braid h)
  · exact (PresentedMonoid.mk_eq_mk_of_rel (.braid h)).symm

/-- Distant commutativity `(2)` for classical crossings in `SM_n`. -/
theorem sigmaPos_mul_sigmaPos_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    sigmaPos i * sigmaPos j = sigmaPos j * sigmaPos i := by
  rcases h with h | h
  · exact PresentedMonoid.mk_eq_mk_of_rel (.sigma_comm h)
  · exact (PresentedMonoid.mk_eq_mk_of_rel (.sigma_comm h)).symm

/-- Distant commutativity `(3)` for singular crossings in `SM_n`. -/
theorem tau_mul_tau_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    tau i * tau j = tau j * tau i := by
  rcases h with h | h
  · exact PresentedMonoid.mk_eq_mk_of_rel (.tau_comm h)
  · exact (PresentedMonoid.mk_eq_mk_of_rel (.tau_comm h)).symm

/-- Distant commutativity `(4)` between singular and classical crossings in `SM_n`. -/
theorem tau_mul_sigmaPos_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    tau i * sigmaPos j = sigmaPos j * tau i :=
  PresentedMonoid.mk_eq_mk_of_rel (.tau_sigma_comm h)

/-- Same-index commutativity `(5)` between singular and classical crossings in `SM_n`. -/
theorem tau_mul_sigmaPos_self (i : Fin (n - 1)) :
    tau i * sigmaPos i = sigmaPos i * tau i :=
  PresentedMonoid.mk_eq_mk_of_rel (.tau_sigma_self i)

/-- Mixed braid-singular relation `(6)` in `SM_n`. -/
theorem sigmaPos_mul_sigmaPos_mul_tau {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    sigmaPos i * sigmaPos j * tau i = tau j * sigmaPos i * sigmaPos j :=
  PresentedMonoid.mk_eq_mk_of_rel (.braid_tau_left h)

/-- Mixed braid-singular relation `(7)` in `SM_n`. -/
theorem sigmaPos_succ_mul_sigmaPos_mul_tau {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    sigmaPos j * sigmaPos i * tau j = tau i * sigmaPos j * sigmaPos i :=
  PresentedMonoid.mk_eq_mk_of_rel (.braid_tau_right h)

end SingularBraidMonoid

/-! ### Singular Braid Group `SB_n` -/

/-- Generators of the singular braid group `SB_n` on `n` strands: classical crossings `sigma i`
and singular crossings `tau i`, indexed by `i : Fin (n - 1)`. -/
inductive SingularBraidGen (n : ℕ) : Type
  | sigma (i : Fin (n - 1))
  | tau (i : Fin (n - 1))
  deriving DecidableEq

private inductive SingularBraidRel (n : ℕ) : FreeGroup (SingularBraidGen n) → Prop
  | braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      SingularBraidRel n
        ((FreeGroup.of (.sigma i) * FreeGroup.of (.sigma j) * FreeGroup.of (.sigma i)) *
          (FreeGroup.of (.sigma j) * FreeGroup.of (.sigma i) * FreeGroup.of (.sigma j))⁻¹)
  | sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
      SingularBraidRel n
        ((FreeGroup.of (.sigma i) * FreeGroup.of (.sigma j)) *
          (FreeGroup.of (.sigma j) * FreeGroup.of (.sigma i))⁻¹)
  | tau_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
      SingularBraidRel n
        ((FreeGroup.of (.tau i) * FreeGroup.of (.tau j)) *
          (FreeGroup.of (.tau j) * FreeGroup.of (.tau i))⁻¹)
  | tau_sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      SingularBraidRel n
        ((FreeGroup.of (.tau i) * FreeGroup.of (.sigma j)) *
          (FreeGroup.of (.sigma j) * FreeGroup.of (.tau i))⁻¹)
  | tau_sigma_self (i : Fin (n - 1)) :
      SingularBraidRel n
        ((FreeGroup.of (.tau i) * FreeGroup.of (.sigma i)) *
          (FreeGroup.of (.sigma i) * FreeGroup.of (.tau i))⁻¹)
  | braid_tau_left {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      SingularBraidRel n
        ((FreeGroup.of (.sigma i) * FreeGroup.of (.sigma j) * FreeGroup.of (.tau i)) *
          (FreeGroup.of (.tau j) * FreeGroup.of (.sigma i) * FreeGroup.of (.sigma j))⁻¹)
  | braid_tau_right {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      SingularBraidRel n
        ((FreeGroup.of (.sigma j) * FreeGroup.of (.sigma i) * FreeGroup.of (.tau j)) *
          (FreeGroup.of (.tau i) * FreeGroup.of (.sigma j) * FreeGroup.of (.sigma i))⁻¹)

/-- The set of defining relators of the singular braid group `SB_n` in `FreeGroup`. -/
def SingularBraidGroup.relSet (n : ℕ) : Set (FreeGroup (SingularBraidGen n)) :=
  {r | SingularBraidRel n r}

/-- The singular braid group `SB_n` on `n` strands, presented by classical generators `σ_i` and
singular generators `τ_i` subject to relations `(1)`–`(7)`. -/
abbrev SingularBraidGroup (n : ℕ) : Type :=
  PresentedGroup (SingularBraidGroup.relSet n)

namespace SingularBraidGroup

variable {n : ℕ}

/-- The classical crossing generator `σ_i` in `SB_n`. -/
def sigma (i : Fin (n - 1)) : SingularBraidGroup n :=
  PresentedGroup.of (.sigma i)

/-- The singular crossing generator `τ_i` in `SB_n`. -/
def tau (i : Fin (n - 1)) : SingularBraidGroup n :=
  PresentedGroup.of (.tau i)

/-- Universal property of `SingularBraidGroup n`: any two families of elements in a group `G`
satisfying relations `(1)`–`(7)` extend uniquely to a group homomorphism `SB_n →* G`. -/
def lift {G : Type*} [Group G] (fSigma fTau : Fin (n - 1) → G)
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fSigma i * fSigma j * fSigma i = fSigma j * fSigma i * fSigma j)
    (hscomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j →
      fSigma i * fSigma j = fSigma j * fSigma i)
    (htcomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j →
      fTau i * fTau j = fTau j * fTau i)
    (htscomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fTau i * fSigma j = fSigma j * fTau i)
    (htsself : ∀ i : Fin (n - 1), fTau i * fSigma i = fSigma i * fTau i)
    (hbraidTauLeft : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fSigma i * fSigma j * fTau i = fTau j * fSigma i * fSigma j)
    (hbraidTauRight : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fSigma j * fSigma i * fTau j = fTau i * fSigma j * fSigma i) :
    SingularBraidGroup n →* G :=
  PresentedGroup.toGroup (f := fun x ↦ match x with | .sigma i => fSigma i | .tau i => fTau i)
    (by
      rintro r hr
      cases hr with
      | braid h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using hbraid h)
      | sigma_comm h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using hscomm h)
      | tau_comm h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using htcomm h)
      | tau_sigma_comm h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using htscomm h)
      | tau_sigma_self i => exact freeGroupLift_mul_inv_eq_one _ (by simpa using htsself i)
      | braid_tau_left h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using hbraidTauLeft h)
      | braid_tau_right h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using hbraidTauRight h))

/-- Evaluation of `SingularBraidGroup.lift` on `sigma i`. -/
@[simp]
theorem lift_sigma {G : Type*} [Group G] (fSigma fTau : Fin (n - 1) → G)
    (hbraid) (hscomm) (htcomm) (htscomm) (htsself) (hbraidTauLeft) (hbraidTauRight)
    (i : Fin (n - 1)) :
    lift fSigma fTau hbraid hscomm htcomm htscomm htsself hbraidTauLeft hbraidTauRight
      (sigma i) = fSigma i := by
  rw [lift, sigma, PresentedGroup.toGroup.of]

/-- Evaluation of `SingularBraidGroup.lift` on `tau i`. -/
@[simp]
theorem lift_tau {G : Type*} [Group G] (fSigma fTau : Fin (n - 1) → G)
    (hbraid) (hscomm) (htcomm) (htscomm) (htsself) (hbraidTauLeft) (hbraidTauRight)
    (i : Fin (n - 1)) :
    lift fSigma fTau hbraid hscomm htcomm htscomm htsself hbraidTauLeft hbraidTauRight
      (tau i) = fTau i := by
  rw [lift, tau, PresentedGroup.toGroup.of]

/-- Two group homomorphisms from `SingularBraidGroup n` agree if they agree on `sigma` and `tau`. -/
@[ext]
theorem hom_ext {G : Type*} [Group G] {f g : SingularBraidGroup n →* G}
    (hSigma : ∀ i, f (sigma i) = g (sigma i))
    (hTau : ∀ i, f (tau i) = g (tau i)) : f = g := by
  refine PresentedGroup.ext fun x ↦ ?_
  cases x with
  | sigma i => exact hSigma i
  | tau i => exact hTau i

/-- Induction principle on `SingularBraidGroup n` along generators `sigma`, `tau`, `1`, `*`, and
`⁻¹`. -/
theorem gen_induction_on {p : SingularBraidGroup n → Prop} (x : SingularBraidGroup n)
    (sigma : ∀ i : Fin (n - 1), p (SingularBraidGroup.sigma i))
    (tau : ∀ i : Fin (n - 1), p (SingularBraidGroup.tau i))
    (one : p 1)
    (mul : ∀ a b : SingularBraidGroup n, p a → p b → p (a * b))
    (inv : ∀ a : SingularBraidGroup n, p a → p a⁻¹) : p x := by
  let H : Subgroup (SingularBraidGroup n) :=
    { carrier := {y | p y}
      one_mem' := one
      mul_mem' := mul _ _
      inv_mem' := inv _ }
  exact PresentedGroup.generated_by (relSet n) H
    (fun j ↦ match j with | .sigma i => sigma i | .tau i => tau i) x

/-- Braid relation `(1)` for adjacent classical crossings in `SB_n`. -/
theorem sigma_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j := by
  rcases h with h | h
  · exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (SingularBraidRel.braid h)
  · exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem (SingularBraidRel.braid h)).symm

/-- Distant commutativity `(2)` for classical crossings in `SB_n`. -/
theorem sigma_mul_sigma_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    sigma i * sigma j = sigma j * sigma i := by
  rcases h with h | h
  · exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (SingularBraidRel.sigma_comm h)
  · exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem (SingularBraidRel.sigma_comm h)).symm

/-- Distant commutativity `(3)` for singular crossings in `SB_n`. -/
theorem tau_mul_tau_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    tau i * tau j = tau j * tau i := by
  rcases h with h | h
  · exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (SingularBraidRel.tau_comm h)
  · exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem (SingularBraidRel.tau_comm h)).symm

/-- Distant commutativity `(4)` between singular and classical crossings in `SB_n`. -/
theorem tau_mul_sigma_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    tau i * sigma j = sigma j * tau i :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (SingularBraidRel.tau_sigma_comm h)

/-- Same-index commutativity `(5)` between singular and classical crossings in `SB_n`. -/
theorem tau_mul_sigma_self (i : Fin (n - 1)) :
    tau i * sigma i = sigma i * tau i :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (SingularBraidRel.tau_sigma_self i)

/-- Mixed braid-singular relation `(6)` in `SB_n`. -/
theorem sigma_mul_sigma_mul_tau {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    sigma i * sigma j * tau i = tau j * sigma i * sigma j :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (SingularBraidRel.braid_tau_left h)

/-- Mixed braid-singular relation `(7)` in `SB_n`. -/
theorem sigma_succ_mul_sigma_mul_tau {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    sigma j * sigma i * tau j = tau i * sigma j * sigma i :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (SingularBraidRel.braid_tau_right h)

end SingularBraidGroup

/-! ### Canonical Homomorphisms between `SM_n`, `B_n`, and `SB_n` -/

section SingularBraidHoms

variable {n : ℕ}

/-- The canonical monoid homomorphism `SM_n →* SB_n` sending `σ_i^{±1} ↦ σ_i^{±1}` and
`τ_i ↦ τ_i`. -/
def SingularBraidMonoid.toGroup : SingularBraidMonoid n →* SingularBraidGroup n :=
  SingularBraidMonoid.lift
    (fun i ↦ SingularBraidGroup.sigma i)
    (fun i ↦ (SingularBraidGroup.sigma i)⁻¹)
    (fun i ↦ SingularBraidGroup.tau i)
    (fun _ ↦ mul_inv_cancel _)
    (fun _ ↦ inv_mul_cancel _)
    (fun h ↦ SingularBraidGroup.sigma_braid (Or.inl h))
    (fun h ↦ SingularBraidGroup.sigma_mul_sigma_comm (Or.inl h))
    (fun h ↦ SingularBraidGroup.tau_mul_tau_comm (Or.inl h))
    (fun h ↦ SingularBraidGroup.tau_mul_sigma_comm h)
    (fun i ↦ SingularBraidGroup.tau_mul_sigma_self i)
    (fun h ↦ SingularBraidGroup.sigma_mul_sigma_mul_tau h)
    (fun h ↦ SingularBraidGroup.sigma_succ_mul_sigma_mul_tau h)

@[simp]
theorem SingularBraidMonoid.toGroup_sigmaPos (i : Fin (n - 1)) :
    SingularBraidMonoid.toGroup (SingularBraidMonoid.sigmaPos i) = SingularBraidGroup.sigma i :=
  (rfl)

@[simp]
theorem SingularBraidMonoid.toGroup_sigmaNeg (i : Fin (n - 1)) :
    SingularBraidMonoid.toGroup (SingularBraidMonoid.sigmaNeg i) = (SingularBraidGroup.sigma i)⁻¹ :=
  (rfl)

@[simp]
theorem SingularBraidMonoid.toGroup_tau (i : Fin (n - 1)) :
    SingularBraidMonoid.toGroup (SingularBraidMonoid.tau i) = SingularBraidGroup.tau i :=
  (rfl)

/-- The canonical group homomorphism `B_n →* SB_n` sending `BraidGroup.sigma i` to
`SingularBraidGroup.sigma i`. -/
def braidToSingularBraidGroup : TauCeti.BraidGroup n →* SingularBraidGroup n :=
  TauCeti.BraidGroup.lift
    SingularBraidGroup.sigma
    SingularBraidGroup.sigma_mul_sigma_comm
    SingularBraidGroup.sigma_braid

@[simp]
theorem braidToSingularBraidGroup_sigma (i : Fin (n - 1)) :
    braidToSingularBraidGroup (TauCeti.BraidGroup.sigma i) = SingularBraidGroup.sigma i :=
  TauCeti.BraidGroup.lift_sigma _ _ _ i

/-- The forgetful retraction `SB_n →* B_n` sending `σ_i ↦ σ_i` and `τ_i ↦ 1`. -/
def singularBraidToBraidGroup : SingularBraidGroup n →* TauCeti.BraidGroup n :=
  SingularBraidGroup.lift
    TauCeti.BraidGroup.sigma
    (fun _ ↦ 1)
    (fun h ↦ TauCeti.BraidGroup.sigma_braid (Or.inl h))
    (fun h ↦ TauCeti.BraidGroup.sigma_mul_sigma_comm (Or.inl h))
    (fun _ ↦ rfl)
    (fun _ ↦ by simp)
    (fun _ ↦ by simp)
    (fun _ ↦ by simp)
    (fun _ ↦ by simp)

@[simp]
theorem singularBraidToBraidGroup_sigma (i : Fin (n - 1)) :
    singularBraidToBraidGroup (SingularBraidGroup.sigma i) = TauCeti.BraidGroup.sigma i := by
  rw [singularBraidToBraidGroup, SingularBraidGroup.lift_sigma]

@[simp]
theorem singularBraidToBraidGroup_tau (i : Fin (n - 1)) :
    singularBraidToBraidGroup (SingularBraidGroup.tau i) = 1 := by
  rw [singularBraidToBraidGroup, SingularBraidGroup.lift_tau]

/-- The forgetful homomorphism `SB_n →* B_n` is a left inverse to `B_n →* SB_n`. -/
@[simp]
theorem singularBraidToBraidGroup_comp_braidToSingularBraidGroup :
    singularBraidToBraidGroup.comp braidToSingularBraidGroup =
      MonoidHom.id (TauCeti.BraidGroup n) :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by simp

/-- Pointwise left-inverse identity for `braidToSingularBraidGroup`. -/
@[simp]
theorem singularBraidToBraidGroup_braidToSingularBraidGroup (b : TauCeti.BraidGroup n) :
    singularBraidToBraidGroup (braidToSingularBraidGroup b) = b :=
  DFunLike.congr_fun singularBraidToBraidGroup_comp_braidToSingularBraidGroup b

/-- The canonical homomorphism `B_n →* SB_n` is injective. -/
theorem braidToSingularBraidGroup_injective :
    Function.Injective (braidToSingularBraidGroup (n := n)) :=
  Function.LeftInverse.injective singularBraidToBraidGroup_braidToSingularBraidGroup

end SingularBraidHoms

/-! ### Virtual Singular Braid Monoid `VSM_n` -/

/-- Generators of the virtual singular braid monoid `VSM_n` on `n` strands: classical crossings
`sigmaPos i`, `sigmaNeg i`, singular crossings `tau i`, and virtual crossings `nuPos i`,
`nuNeg i`, indexed by `i : Fin (n - 1)`. -/
inductive VirtualSingularBraidMonoidGen (n : ℕ) : Type
  | sigmaPos (i : Fin (n - 1))
  | sigmaNeg (i : Fin (n - 1))
  | tau (i : Fin (n - 1))
  | nuPos (i : Fin (n - 1))
  | nuNeg (i : Fin (n - 1))
  deriving DecidableEq

/-- Defining monoid relations of the virtual singular braid monoid `VSM_n` on `FreeMonoid`. -/
inductive VirtualSingularBraidMonoid.rel (n : ℕ) :
    FreeMonoid (VirtualSingularBraidMonoidGen n) →
      FreeMonoid (VirtualSingularBraidMonoidGen n) → Prop
  | sigmaPos_sigmaNeg (i : Fin (n - 1)) :
      VirtualSingularBraidMonoid.rel n (.of (.sigmaPos i) * .of (.sigmaNeg i)) 1
  | sigmaNeg_sigmaPos (i : Fin (n - 1)) :
      VirtualSingularBraidMonoid.rel n (.of (.sigmaNeg i) * .of (.sigmaPos i)) 1
  | nuPos_nuNeg (i : Fin (n - 1)) :
      VirtualSingularBraidMonoid.rel n (.of (.nuPos i) * .of (.nuNeg i)) 1
  | nuNeg_nuPos (i : Fin (n - 1)) :
      VirtualSingularBraidMonoid.rel n (.of (.nuNeg i) * .of (.nuPos i)) 1
  | braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      VirtualSingularBraidMonoid.rel n
        (.of (.sigmaPos i) * .of (.sigmaPos j) * .of (.sigmaPos i))
        (.of (.sigmaPos j) * .of (.sigmaPos i) * .of (.sigmaPos j))
  | sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
      VirtualSingularBraidMonoid.rel n
        (.of (.sigmaPos i) * .of (.sigmaPos j))
        (.of (.sigmaPos j) * .of (.sigmaPos i))
  | tau_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
      VirtualSingularBraidMonoid.rel n
        (.of (.tau i) * .of (.tau j))
        (.of (.tau j) * .of (.tau i))
  | tau_sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      VirtualSingularBraidMonoid.rel n
        (.of (.tau i) * .of (.sigmaPos j))
        (.of (.sigmaPos j) * .of (.tau i))
  | tau_sigma_self (i : Fin (n - 1)) :
      VirtualSingularBraidMonoid.rel n
        (.of (.tau i) * .of (.sigmaPos i))
        (.of (.sigmaPos i) * .of (.tau i))
  | braid_tau_left {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      VirtualSingularBraidMonoid.rel n
        (.of (.sigmaPos i) * .of (.sigmaPos j) * .of (.tau i))
        (.of (.tau j) * .of (.sigmaPos i) * .of (.sigmaPos j))
  | braid_tau_right {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      VirtualSingularBraidMonoid.rel n
        (.of (.sigmaPos j) * .of (.sigmaPos i) * .of (.tau j))
        (.of (.tau i) * .of (.sigmaPos j) * .of (.sigmaPos i))
  | nu_sq (i : Fin (n - 1)) :
      VirtualSingularBraidMonoid.rel n (.of (.nuPos i) * .of (.nuPos i)) 1
  | nu_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      VirtualSingularBraidMonoid.rel n
        (.of (.nuPos i) * .of (.nuPos j) * .of (.nuPos i))
        (.of (.nuPos j) * .of (.nuPos i) * .of (.nuPos j))
  | nu_sigma_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      VirtualSingularBraidMonoid.rel n
        (.of (.nuPos i) * .of (.sigmaPos j) * .of (.nuPos i))
        (.of (.nuPos j) * .of (.sigmaPos i) * .of (.nuPos j))
  | nu_tau_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      VirtualSingularBraidMonoid.rel n
        (.of (.nuPos i) * .of (.tau j) * .of (.nuPos i))
        (.of (.nuPos j) * .of (.tau i) * .of (.nuPos j))
  | nu_sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      VirtualSingularBraidMonoid.rel n
        (.of (.nuPos i) * .of (.sigmaPos j))
        (.of (.sigmaPos j) * .of (.nuPos i))
  | nu_tau_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      VirtualSingularBraidMonoid.rel n
        (.of (.nuPos i) * .of (.tau j))
        (.of (.tau j) * .of (.nuPos i))

/-- The virtual singular braid monoid `VSM_n` on `n` strands. -/
abbrev VirtualSingularBraidMonoid (n : ℕ) : Type :=
  PresentedMonoid (VirtualSingularBraidMonoid.rel n)

namespace VirtualSingularBraidMonoid

variable {n : ℕ}

/-- The positive classical crossing generator `σ_i` in `VSM_n`. -/
def sigmaPos (i : Fin (n - 1)) : VirtualSingularBraidMonoid n :=
  PresentedMonoid.of _ (.sigmaPos i)

/-- The negative classical crossing generator `σ_i⁻¹` in `VSM_n`. -/
def sigmaNeg (i : Fin (n - 1)) : VirtualSingularBraidMonoid n :=
  PresentedMonoid.of _ (.sigmaNeg i)

/-- The singular crossing generator `τ_i` in `VSM_n`. -/
def tau (i : Fin (n - 1)) : VirtualSingularBraidMonoid n :=
  PresentedMonoid.of _ (.tau i)

/-- The positive virtual crossing generator `ν_i` in `VSM_n`. -/
def nuPos (i : Fin (n - 1)) : VirtualSingularBraidMonoid n :=
  PresentedMonoid.of _ (.nuPos i)

/-- The negative virtual crossing generator `ν_i⁻¹` in `VSM_n`. -/
def nuNeg (i : Fin (n - 1)) : VirtualSingularBraidMonoid n :=
  PresentedMonoid.of _ (.nuNeg i)

/-- Universal property of `VirtualSingularBraidMonoid n`: five families of elements in a monoid `M`
satisfying the inverse relations and relations `(1)`–`(13)` induce a monoid homomorphism
`VSM_n →* M`. -/
def lift {M : Type*} [Monoid M]
    (fPos fNeg fTau fNuPos fNuNeg : Fin (n - 1) → M)
    (hsPosNeg : ∀ i : Fin (n - 1), fPos i * fNeg i = 1)
    (hsNegPos : ∀ i : Fin (n - 1), fNeg i * fPos i = 1)
    (hnuPosNeg : ∀ i : Fin (n - 1), fNuPos i * fNuNeg i = 1)
    (hnuNegPos : ∀ i : Fin (n - 1), fNuNeg i * fNuPos i = 1)
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fPos i * fPos j * fPos i = fPos j * fPos i * fPos j)
    (hscomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j →
      fPos i * fPos j = fPos j * fPos i)
    (htcomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j →
      fTau i * fTau j = fTau j * fTau i)
    (htscomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fTau i * fPos j = fPos j * fTau i)
    (htsself : ∀ i : Fin (n - 1), fTau i * fPos i = fPos i * fTau i)
    (hbraidTauLeft : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fPos i * fPos j * fTau i = fTau j * fPos i * fPos j)
    (hbraidTauRight : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fPos j * fPos i * fTau j = fTau i * fPos j * fPos i)
    (hnuSq : ∀ i : Fin (n - 1), fNuPos i * fNuPos i = 1)
    (hnuBraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      fNuPos i * fNuPos j * fNuPos i = fNuPos j * fNuPos i * fNuPos j)
    (hnuSigmaBraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      fNuPos i * fPos j * fNuPos i = fNuPos j * fPos i * fNuPos j)
    (hnuTauBraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      fNuPos i * fTau j * fNuPos i = fNuPos j * fTau i * fNuPos j)
    (hnuSigmaComm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fNuPos i * fPos j = fPos j * fNuPos i)
    (hnuTauComm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fNuPos i * fTau j = fTau j * fNuPos i) :
    VirtualSingularBraidMonoid n →* M :=
  PresentedMonoid.lift
    (fun x ↦ match x with
      | .sigmaPos i => fPos i
      | .sigmaNeg i => fNeg i
      | .tau i => fTau i
      | .nuPos i => fNuPos i
      | .nuNeg i => fNuNeg i)
    (by
      intro a b hab
      cases hab with
      | sigmaPos_sigmaNeg i => simpa using hsPosNeg i
      | sigmaNeg_sigmaPos i => simpa using hsNegPos i
      | nuPos_nuNeg i => simpa using hnuPosNeg i
      | nuNeg_nuPos i => simpa using hnuNegPos i
      | braid h => simpa [mul_assoc] using hbraid h
      | sigma_comm h => simpa using hscomm h
      | tau_comm h => simpa using htcomm h
      | tau_sigma_comm h => simpa using htscomm h
      | tau_sigma_self i => simpa using htsself i
      | braid_tau_left h => simpa [mul_assoc] using hbraidTauLeft h
      | braid_tau_right h => simpa [mul_assoc] using hbraidTauRight h
      | nu_sq i => simpa using hnuSq i
      | nu_braid h => simpa [mul_assoc] using hnuBraid h
      | nu_sigma_braid h => simpa [mul_assoc] using hnuSigmaBraid h
      | nu_tau_braid h => simpa [mul_assoc] using hnuTauBraid h
      | nu_sigma_comm h => simpa using hnuSigmaComm h
      | nu_tau_comm h => simpa using hnuTauComm h)

/-- Evaluation of `VirtualSingularBraidMonoid.lift` on `sigmaPos i`. -/
@[simp]
theorem lift_sigmaPos {M : Type*} [Monoid M]
    (fPos fNeg fTau fNuPos fNuNeg : Fin (n - 1) → M)
    (hsPosNeg) (hsNegPos) (hnuPosNeg) (hnuNegPos) (hbraid) (hscomm) (htcomm) (htscomm)
    (htsself) (hbraidTauLeft) (hbraidTauRight) (hnuSq) (hnuBraid) (hnuSigmaBraid)
    (hnuTauBraid) (hnuSigmaComm) (hnuTauComm) (i : Fin (n - 1)) :
    lift fPos fNeg fTau fNuPos fNuNeg hsPosNeg hsNegPos hnuPosNeg hnuNegPos hbraid hscomm
      htcomm htscomm htsself hbraidTauLeft hbraidTauRight hnuSq hnuBraid hnuSigmaBraid
      hnuTauBraid hnuSigmaComm hnuTauComm (sigmaPos i) = fPos i :=
  (rfl)

/-- Evaluation of `VirtualSingularBraidMonoid.lift` on `sigmaNeg i`. -/
@[simp]
theorem lift_sigmaNeg {M : Type*} [Monoid M]
    (fPos fNeg fTau fNuPos fNuNeg : Fin (n - 1) → M)
    (hsPosNeg) (hsNegPos) (hnuPosNeg) (hnuNegPos) (hbraid) (hscomm) (htcomm) (htscomm)
    (htsself) (hbraidTauLeft) (hbraidTauRight) (hnuSq) (hnuBraid) (hnuSigmaBraid)
    (hnuTauBraid) (hnuSigmaComm) (hnuTauComm) (i : Fin (n - 1)) :
    lift fPos fNeg fTau fNuPos fNuNeg hsPosNeg hsNegPos hnuPosNeg hnuNegPos hbraid hscomm
      htcomm htscomm htsself hbraidTauLeft hbraidTauRight hnuSq hnuBraid hnuSigmaBraid
      hnuTauBraid hnuSigmaComm hnuTauComm (sigmaNeg i) = fNeg i :=
  (rfl)

/-- Evaluation of `VirtualSingularBraidMonoid.lift` on `tau i`. -/
@[simp]
theorem lift_tau {M : Type*} [Monoid M]
    (fPos fNeg fTau fNuPos fNuNeg : Fin (n - 1) → M)
    (hsPosNeg) (hsNegPos) (hnuPosNeg) (hnuNegPos) (hbraid) (hscomm) (htcomm) (htscomm)
    (htsself) (hbraidTauLeft) (hbraidTauRight) (hnuSq) (hnuBraid) (hnuSigmaBraid)
    (hnuTauBraid) (hnuSigmaComm) (hnuTauComm) (i : Fin (n - 1)) :
    lift fPos fNeg fTau fNuPos fNuNeg hsPosNeg hsNegPos hnuPosNeg hnuNegPos hbraid hscomm
      htcomm htscomm htsself hbraidTauLeft hbraidTauRight hnuSq hnuBraid hnuSigmaBraid
      hnuTauBraid hnuSigmaComm hnuTauComm (tau i) = fTau i :=
  (rfl)

/-- Evaluation of `VirtualSingularBraidMonoid.lift` on `nuPos i`. -/
@[simp]
theorem lift_nuPos {M : Type*} [Monoid M]
    (fPos fNeg fTau fNuPos fNuNeg : Fin (n - 1) → M)
    (hsPosNeg) (hsNegPos) (hnuPosNeg) (hnuNegPos) (hbraid) (hscomm) (htcomm) (htscomm)
    (htsself) (hbraidTauLeft) (hbraidTauRight) (hnuSq) (hnuBraid) (hnuSigmaBraid)
    (hnuTauBraid) (hnuSigmaComm) (hnuTauComm) (i : Fin (n - 1)) :
    lift fPos fNeg fTau fNuPos fNuNeg hsPosNeg hsNegPos hnuPosNeg hnuNegPos hbraid hscomm
      htcomm htscomm htsself hbraidTauLeft hbraidTauRight hnuSq hnuBraid hnuSigmaBraid
      hnuTauBraid hnuSigmaComm hnuTauComm (nuPos i) = fNuPos i :=
  (rfl)

/-- Evaluation of `VirtualSingularBraidMonoid.lift` on `nuNeg i`. -/
@[simp]
theorem lift_nuNeg {M : Type*} [Monoid M]
    (fPos fNeg fTau fNuPos fNuNeg : Fin (n - 1) → M)
    (hsPosNeg) (hsNegPos) (hnuPosNeg) (hnuNegPos) (hbraid) (hscomm) (htcomm) (htscomm)
    (htsself) (hbraidTauLeft) (hbraidTauRight) (hnuSq) (hnuBraid) (hnuSigmaBraid)
    (hnuTauBraid) (hnuSigmaComm) (hnuTauComm) (i : Fin (n - 1)) :
    lift fPos fNeg fTau fNuPos fNuNeg hsPosNeg hsNegPos hnuPosNeg hnuNegPos hbraid hscomm
      htcomm htscomm htsself hbraidTauLeft hbraidTauRight hnuSq hnuBraid hnuSigmaBraid
      hnuTauBraid hnuSigmaComm hnuTauComm (nuNeg i) = fNuNeg i :=
  (rfl)

/-- Two monoid homomorphisms from `VirtualSingularBraidMonoid n` agree if they agree on all five
generator families. -/
@[ext]
theorem hom_ext {M : Type*} [Monoid M] {f g : VirtualSingularBraidMonoid n →* M}
    (hsPos : ∀ i, f (sigmaPos i) = g (sigmaPos i))
    (hsNeg : ∀ i, f (sigmaNeg i) = g (sigmaNeg i))
    (hTau : ∀ i, f (tau i) = g (tau i))
    (hnuPos : ∀ i, f (nuPos i) = g (nuPos i))
    (hnuNeg : ∀ i, f (nuNeg i) = g (nuNeg i)) : f = g := by
  refine PresentedMonoid.ext _ fun x ↦ ?_
  cases x with
  | sigmaPos i => exact hsPos i
  | sigmaNeg i => exact hsNeg i
  | tau i => exact hTau i
  | nuPos i => exact hnuPos i
  | nuNeg i => exact hnuNeg i

/-- Right inverse relation `σ_i * σ_i⁻¹ = 1` in `VSM_n`. -/
@[simp]
theorem sigmaPos_mul_sigmaNeg (i : Fin (n - 1)) : sigmaPos i * sigmaNeg i = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.sigmaPos_sigmaNeg i)

/-- Left inverse relation `σ_i⁻¹ * σ_i = 1` in `VSM_n`. -/
@[simp]
theorem sigmaNeg_mul_sigmaPos (i : Fin (n - 1)) : sigmaNeg i * sigmaPos i = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.sigmaNeg_sigmaPos i)

/-- Right inverse relation `ν_i * ν_i⁻¹ = 1` in `VSM_n`. -/
@[simp]
theorem nuPos_mul_nuNeg (i : Fin (n - 1)) : nuPos i * nuNeg i = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.nuPos_nuNeg i)

/-- Left inverse relation `ν_i⁻¹ * ν_i = 1` in `VSM_n`. -/
@[simp]
theorem nuNeg_mul_nuPos (i : Fin (n - 1)) : nuNeg i * nuPos i = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.nuNeg_nuPos i)

/-- Braid relation `(1)` for classical crossings in `VSM_n`. -/
theorem sigmaPos_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigmaPos i * sigmaPos j * sigmaPos i = sigmaPos j * sigmaPos i * sigmaPos j := by
  rcases h with h | h
  · exact PresentedMonoid.mk_eq_mk_of_rel (.braid h)
  · exact (PresentedMonoid.mk_eq_mk_of_rel (.braid h)).symm

/-- Distant commutativity `(2)` for classical crossings in `VSM_n`. -/
theorem sigmaPos_mul_sigmaPos_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    sigmaPos i * sigmaPos j = sigmaPos j * sigmaPos i := by
  rcases h with h | h
  · exact PresentedMonoid.mk_eq_mk_of_rel (.sigma_comm h)
  · exact (PresentedMonoid.mk_eq_mk_of_rel (.sigma_comm h)).symm

/-- Distant commutativity `(3)` for singular crossings in `VSM_n`. -/
theorem tau_mul_tau_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    tau i * tau j = tau j * tau i := by
  rcases h with h | h
  · exact PresentedMonoid.mk_eq_mk_of_rel (.tau_comm h)
  · exact (PresentedMonoid.mk_eq_mk_of_rel (.tau_comm h)).symm

/-- Distant commutativity `(4)` between singular and classical crossings in `VSM_n`. -/
theorem tau_mul_sigmaPos_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    tau i * sigmaPos j = sigmaPos j * tau i :=
  PresentedMonoid.mk_eq_mk_of_rel (.tau_sigma_comm h)

/-- Same-index commutativity `(5)` between singular and classical crossings in `VSM_n`. -/
theorem tau_mul_sigmaPos_self (i : Fin (n - 1)) :
    tau i * sigmaPos i = sigmaPos i * tau i :=
  PresentedMonoid.mk_eq_mk_of_rel (.tau_sigma_self i)

/-- Mixed braid-singular relation `(6)` in `VSM_n`. -/
theorem sigmaPos_mul_sigmaPos_mul_tau {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    sigmaPos i * sigmaPos j * tau i = tau j * sigmaPos i * sigmaPos j :=
  PresentedMonoid.mk_eq_mk_of_rel (.braid_tau_left h)

/-- Mixed braid-singular relation `(7)` in `VSM_n`. -/
theorem sigmaPos_succ_mul_sigmaPos_mul_tau {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    sigmaPos j * sigmaPos i * tau j = tau i * sigmaPos j * sigmaPos i :=
  PresentedMonoid.mk_eq_mk_of_rel (.braid_tau_right h)

/-- Virtual involution relation `(8)` in `VSM_n`. -/
@[simp]
theorem nuPos_mul_nuPos (i : Fin (n - 1)) : nuPos i * nuPos i = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.nu_sq i)

/-- Virtual braid relation `(9)` in `VSM_n`. -/
theorem nuPos_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    nuPos i * nuPos j * nuPos i = nuPos j * nuPos i * nuPos j :=
  PresentedMonoid.mk_eq_mk_of_rel (.nu_braid h)

/-- Mixed virtual-classical braid relation `(10)` in `VSM_n`. -/
theorem nuPos_sigmaPos_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    nuPos i * sigmaPos j * nuPos i = nuPos j * sigmaPos i * nuPos j :=
  PresentedMonoid.mk_eq_mk_of_rel (.nu_sigma_braid h)

/-- Mixed virtual-singular braid relation `(11)` in `VSM_n`. -/
theorem nuPos_tau_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    nuPos i * tau j * nuPos i = nuPos j * tau i * nuPos j :=
  PresentedMonoid.mk_eq_mk_of_rel (.nu_tau_braid h)

/-- Distant commutativity `(12)` between virtual and classical crossings in `VSM_n`. -/
theorem nuPos_mul_sigmaPos_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    nuPos i * sigmaPos j = sigmaPos j * nuPos i :=
  PresentedMonoid.mk_eq_mk_of_rel (.nu_sigma_comm h)

/-- Distant commutativity `(13)` between virtual and singular crossings in `VSM_n`. -/
theorem nuPos_mul_tau_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    nuPos i * tau j = tau j * nuPos i :=
  PresentedMonoid.mk_eq_mk_of_rel (.nu_tau_comm h)

end VirtualSingularBraidMonoid

/-! ### Virtual Singular Braid Group `VSB_n` -/

/-- Generators of the virtual singular braid group `VSB_n` on `n` strands: classical crossings
`sigma i`, singular crossings `tau i`, and virtual crossings `nu i`, indexed by
`i : Fin (n - 1)`. -/
inductive VirtualSingularBraidGen (n : ℕ) : Type
  | sigma (i : Fin (n - 1))
  | tau (i : Fin (n - 1))
  | nu (i : Fin (n - 1))
  deriving DecidableEq

private inductive VirtualSingularBraidRel (n : ℕ) : FreeGroup (VirtualSingularBraidGen n) → Prop
  | braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      VirtualSingularBraidRel n
        ((FreeGroup.of (.sigma i) * FreeGroup.of (.sigma j) * FreeGroup.of (.sigma i)) *
          (FreeGroup.of (.sigma j) * FreeGroup.of (.sigma i) * FreeGroup.of (.sigma j))⁻¹)
  | sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
      VirtualSingularBraidRel n
        ((FreeGroup.of (.sigma i) * FreeGroup.of (.sigma j)) *
          (FreeGroup.of (.sigma j) * FreeGroup.of (.sigma i))⁻¹)
  | tau_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j) :
      VirtualSingularBraidRel n
        ((FreeGroup.of (.tau i) * FreeGroup.of (.tau j)) *
          (FreeGroup.of (.tau j) * FreeGroup.of (.tau i))⁻¹)
  | tau_sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      VirtualSingularBraidRel n
        ((FreeGroup.of (.tau i) * FreeGroup.of (.sigma j)) *
          (FreeGroup.of (.sigma j) * FreeGroup.of (.tau i))⁻¹)
  | tau_sigma_self (i : Fin (n - 1)) :
      VirtualSingularBraidRel n
        ((FreeGroup.of (.tau i) * FreeGroup.of (.sigma i)) *
          (FreeGroup.of (.sigma i) * FreeGroup.of (.tau i))⁻¹)
  | braid_tau_left {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      VirtualSingularBraidRel n
        ((FreeGroup.of (.sigma i) * FreeGroup.of (.sigma j) * FreeGroup.of (.tau i)) *
          (FreeGroup.of (.tau j) * FreeGroup.of (.sigma i) * FreeGroup.of (.sigma j))⁻¹)
  | braid_tau_right {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
      VirtualSingularBraidRel n
        ((FreeGroup.of (.sigma j) * FreeGroup.of (.sigma i) * FreeGroup.of (.tau j)) *
          (FreeGroup.of (.tau i) * FreeGroup.of (.sigma j) * FreeGroup.of (.sigma i))⁻¹)
  | nu_sq (i : Fin (n - 1)) :
      VirtualSingularBraidRel n (FreeGroup.of (.nu i) * FreeGroup.of (.nu i))
  | nu_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      VirtualSingularBraidRel n
        ((FreeGroup.of (.nu i) * FreeGroup.of (.nu j) * FreeGroup.of (.nu i)) *
          (FreeGroup.of (.nu j) * FreeGroup.of (.nu i) * FreeGroup.of (.nu j))⁻¹)
  | nu_sigma_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      VirtualSingularBraidRel n
        ((FreeGroup.of (.nu i) * FreeGroup.of (.sigma j) * FreeGroup.of (.nu i)) *
          (FreeGroup.of (.nu j) * FreeGroup.of (.sigma i) * FreeGroup.of (.nu j))⁻¹)
  | nu_tau_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      VirtualSingularBraidRel n
        ((FreeGroup.of (.nu i) * FreeGroup.of (.tau j) * FreeGroup.of (.nu i)) *
          (FreeGroup.of (.nu j) * FreeGroup.of (.tau i) * FreeGroup.of (.nu j))⁻¹)
  | nu_sigma_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      VirtualSingularBraidRel n
        ((FreeGroup.of (.nu i) * FreeGroup.of (.sigma j)) *
          (FreeGroup.of (.sigma j) * FreeGroup.of (.nu i))⁻¹)
  | nu_tau_comm {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      VirtualSingularBraidRel n
        ((FreeGroup.of (.nu i) * FreeGroup.of (.tau j)) *
          (FreeGroup.of (.tau j) * FreeGroup.of (.nu i))⁻¹)

/-- The set of defining relators of the virtual singular braid group `VSB_n` in `FreeGroup`. -/
def VirtualSingularBraidGroup.relSet (n : ℕ) : Set (FreeGroup (VirtualSingularBraidGen n)) :=
  {r | VirtualSingularBraidRel n r}

/-- The virtual singular braid group `VSB_n` on `n` strands, presented by generators `σ_i`, `τ_i`,
and `ν_i` subject to relations `(1)`–`(13)`. -/
abbrev VirtualSingularBraidGroup (n : ℕ) : Type :=
  PresentedGroup (VirtualSingularBraidGroup.relSet n)

namespace VirtualSingularBraidGroup

variable {n : ℕ}

/-- The classical crossing generator `σ_i` in `VSB_n`. -/
def sigma (i : Fin (n - 1)) : VirtualSingularBraidGroup n :=
  PresentedGroup.of (.sigma i)

/-- The singular crossing generator `τ_i` in `VSB_n`. -/
def tau (i : Fin (n - 1)) : VirtualSingularBraidGroup n :=
  PresentedGroup.of (.tau i)

/-- The virtual crossing generator `ν_i` in `VSB_n`. -/
def nu (i : Fin (n - 1)) : VirtualSingularBraidGroup n :=
  PresentedGroup.of (.nu i)

/-- Universal property of `VirtualSingularBraidGroup n`: three families of elements in a group `G`
satisfying relations `(1)`–`(13)` extend uniquely to a group homomorphism `VSB_n →* G`. -/
def lift {G : Type*} [Group G] (fSigma fTau fNu : Fin (n - 1) → G)
    (hbraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fSigma i * fSigma j * fSigma i = fSigma j * fSigma i * fSigma j)
    (hscomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j →
      fSigma i * fSigma j = fSigma j * fSigma i)
    (htcomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j →
      fTau i * fTau j = fTau j * fTau i)
    (htscomm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fTau i * fSigma j = fSigma j * fTau i)
    (htsself : ∀ i : Fin (n - 1), fTau i * fSigma i = fSigma i * fTau i)
    (hbraidTauLeft : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fSigma i * fSigma j * fTau i = fTau j * fSigma i * fSigma j)
    (hbraidTauRight : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      fSigma j * fSigma i * fTau j = fTau i * fSigma j * fSigma i)
    (hnuSq : ∀ i : Fin (n - 1), fNu i * fNu i = 1)
    (hnuBraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      fNu i * fNu j * fNu i = fNu j * fNu i * fNu j)
    (hnuSigmaBraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      fNu i * fSigma j * fNu i = fNu j * fSigma i * fNu j)
    (hnuTauBraid : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      fNu i * fTau j * fNu i = fNu j * fTau i * fNu j)
    (hnuSigmaComm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fNu i * fSigma j = fSigma j * fNu i)
    (hnuTauComm : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i →
      fNu i * fTau j = fTau j * fNu i) :
    VirtualSingularBraidGroup n →* G :=
  PresentedGroup.toGroup
    (f := fun x ↦ match x with | .sigma i => fSigma i | .tau i => fTau i | .nu i => fNu i)
    (by
      rintro r hr
      cases hr with
      | braid h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using hbraid h)
      | sigma_comm h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using hscomm h)
      | tau_comm h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using htcomm h)
      | tau_sigma_comm h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using htscomm h)
      | tau_sigma_self i => exact freeGroupLift_mul_inv_eq_one _ (by simpa using htsself i)
      | braid_tau_left h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using hbraidTauLeft h)
      | braid_tau_right h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using hbraidTauRight h)
      | nu_sq i => simpa using hnuSq i
      | nu_braid h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using hnuBraid h)
      | nu_sigma_braid h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using hnuSigmaBraid h)
      | nu_tau_braid h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using hnuTauBraid h)
      | nu_sigma_comm h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using hnuSigmaComm h)
      | nu_tau_comm h => exact freeGroupLift_mul_inv_eq_one _ (by simpa using hnuTauComm h))

/-- Evaluation of `VirtualSingularBraidGroup.lift` on `sigma i`. -/
@[simp]
theorem lift_sigma {G : Type*} [Group G] (fSigma fTau fNu : Fin (n - 1) → G)
    (hbraid) (hscomm) (htcomm) (htscomm) (htsself) (hbraidTauLeft) (hbraidTauRight)
    (hnuSq) (hnuBraid) (hnuSigmaBraid) (hnuTauBraid) (hnuSigmaComm) (hnuTauComm)
    (i : Fin (n - 1)) :
    lift fSigma fTau fNu hbraid hscomm htcomm htscomm htsself hbraidTauLeft hbraidTauRight
      hnuSq hnuBraid hnuSigmaBraid hnuTauBraid hnuSigmaComm hnuTauComm (sigma i) = fSigma i := by
  rw [lift, sigma, PresentedGroup.toGroup.of]

/-- Evaluation of `VirtualSingularBraidGroup.lift` on `tau i`. -/
@[simp]
theorem lift_tau {G : Type*} [Group G] (fSigma fTau fNu : Fin (n - 1) → G)
    (hbraid) (hscomm) (htcomm) (htscomm) (htsself) (hbraidTauLeft) (hbraidTauRight)
    (hnuSq) (hnuBraid) (hnuSigmaBraid) (hnuTauBraid) (hnuSigmaComm) (hnuTauComm)
    (i : Fin (n - 1)) :
    lift fSigma fTau fNu hbraid hscomm htcomm htscomm htsself hbraidTauLeft hbraidTauRight
      hnuSq hnuBraid hnuSigmaBraid hnuTauBraid hnuSigmaComm hnuTauComm (tau i) = fTau i := by
  rw [lift, tau, PresentedGroup.toGroup.of]

/-- Evaluation of `VirtualSingularBraidGroup.lift` on `nu i`. -/
@[simp]
theorem lift_nu {G : Type*} [Group G] (fSigma fTau fNu : Fin (n - 1) → G)
    (hbraid) (hscomm) (htcomm) (htscomm) (htsself) (hbraidTauLeft) (hbraidTauRight)
    (hnuSq) (hnuBraid) (hnuSigmaBraid) (hnuTauBraid) (hnuSigmaComm) (hnuTauComm)
    (i : Fin (n - 1)) :
    lift fSigma fTau fNu hbraid hscomm htcomm htscomm htsself hbraidTauLeft hbraidTauRight
      hnuSq hnuBraid hnuSigmaBraid hnuTauBraid hnuSigmaComm hnuTauComm (nu i) = fNu i := by
  rw [lift, nu, PresentedGroup.toGroup.of]

/-- Two group homomorphisms from `VirtualSingularBraidGroup n` agree if they agree on `sigma`,
`tau`, and `nu`. -/
@[ext]
theorem hom_ext {G : Type*} [Group G] {f g : VirtualSingularBraidGroup n →* G}
    (hSigma : ∀ i, f (sigma i) = g (sigma i))
    (hTau : ∀ i, f (tau i) = g (tau i))
    (hNu : ∀ i, f (nu i) = g (nu i)) : f = g := by
  refine PresentedGroup.ext fun x ↦ ?_
  cases x with
  | sigma i => exact hSigma i
  | tau i => exact hTau i
  | nu i => exact hNu i

/-- Induction principle on `VirtualSingularBraidGroup n` along generators `sigma`, `tau`, `nu`,
`1`, `*`, and `⁻¹`. -/
theorem gen_induction_on {p : VirtualSingularBraidGroup n → Prop}
    (x : VirtualSingularBraidGroup n)
    (sigma : ∀ i : Fin (n - 1), p (VirtualSingularBraidGroup.sigma i))
    (tau : ∀ i : Fin (n - 1), p (VirtualSingularBraidGroup.tau i))
    (nu : ∀ i : Fin (n - 1), p (VirtualSingularBraidGroup.nu i))
    (one : p 1)
    (mul : ∀ a b : VirtualSingularBraidGroup n, p a → p b → p (a * b))
    (inv : ∀ a : VirtualSingularBraidGroup n, p a → p a⁻¹) : p x := by
  let H : Subgroup (VirtualSingularBraidGroup n) :=
    { carrier := {y | p y}
      one_mem' := one
      mul_mem' := mul _ _
      inv_mem' := inv _ }
  exact PresentedGroup.generated_by (relSet n) H
    (fun j ↦ match j with | .sigma i => sigma i | .tau i => tau i | .nu i => nu i) x

/-- Braid relation `(1)` for adjacent classical crossings in `VSB_n`. -/
theorem sigma_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sigma i * sigma j * sigma i = sigma j * sigma i * sigma j := by
  rcases h with h | h
  · exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (VirtualSingularBraidRel.braid h)
  · exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem (VirtualSingularBraidRel.braid h)).symm

/-- Distant commutativity `(2)` for classical crossings in `VSB_n`. -/
theorem sigma_mul_sigma_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    sigma i * sigma j = sigma j * sigma i := by
  rcases h with h | h
  · exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (VirtualSingularBraidRel.sigma_comm h)
  · exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem (VirtualSingularBraidRel.sigma_comm h)).symm

/-- Distant commutativity `(3)` for singular crossings in `VSB_n`. -/
theorem tau_mul_tau_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    tau i * tau j = tau j * tau i := by
  rcases h with h | h
  · exact PresentedGroup.mk_eq_mk_of_mul_inv_mem (VirtualSingularBraidRel.tau_comm h)
  · exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem (VirtualSingularBraidRel.tau_comm h)).symm

/-- Distant commutativity `(4)` between singular and classical crossings in `VSB_n`. -/
theorem tau_mul_sigma_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    tau i * sigma j = sigma j * tau i :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (VirtualSingularBraidRel.tau_sigma_comm h)

/-- Same-index commutativity `(5)` between singular and classical crossings in `VSB_n`. -/
theorem tau_mul_sigma_self (i : Fin (n - 1)) :
    tau i * sigma i = sigma i * tau i :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (VirtualSingularBraidRel.tau_sigma_self i)

/-- Mixed braid-singular relation `(6)` in `VSB_n`. -/
theorem sigma_mul_sigma_mul_tau {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    sigma i * sigma j * tau i = tau j * sigma i * sigma j :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (VirtualSingularBraidRel.braid_tau_left h)

/-- Mixed braid-singular relation `(7)` in `VSB_n`. -/
theorem sigma_succ_mul_sigma_mul_tau {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j) :
    sigma j * sigma i * tau j = tau i * sigma j * sigma i :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (VirtualSingularBraidRel.braid_tau_right h)

/-- Virtual involution relation `(8)` in `VSB_n`. -/
@[simp]
theorem nu_mul_nu (i : Fin (n - 1)) : nu i * nu i = 1 :=
  PresentedGroup.one_of_mem (VirtualSingularBraidRel.nu_sq i)

/-- Virtual braid relation `(9)` in `VSB_n`. -/
theorem nu_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    nu i * nu j * nu i = nu j * nu i * nu j :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (VirtualSingularBraidRel.nu_braid h)

/-- Mixed virtual-classical braid relation `(10)` in `VSB_n`. -/
theorem nu_sigma_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    nu i * sigma j * nu i = nu j * sigma i * nu j :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (VirtualSingularBraidRel.nu_sigma_braid h)

/-- Mixed virtual-singular braid relation `(11)` in `VSB_n`. -/
theorem nu_tau_braid {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    nu i * tau j * nu i = nu j * tau i * nu j :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (VirtualSingularBraidRel.nu_tau_braid h)

/-- Distant commutativity `(12)` between virtual and classical crossings in `VSB_n`. -/
theorem nu_mul_sigma_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    nu i * sigma j = sigma j * nu i :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (VirtualSingularBraidRel.nu_sigma_comm h)

/-- Distant commutativity `(13)` between virtual and singular crossings in `VSB_n`. -/
theorem nu_mul_tau_comm {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    nu i * tau j = tau j * nu i :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem (VirtualSingularBraidRel.nu_tau_comm h)

end VirtualSingularBraidGroup

/-! ### Canonical Homomorphisms into `VSB_n` -/

section VirtualSingularBraidHoms

variable {n : ℕ}

/-- The canonical monoid homomorphism `VSM_n →* VSB_n`. -/
def VirtualSingularBraidMonoid.toGroup :
    VirtualSingularBraidMonoid n →* VirtualSingularBraidGroup n :=
  VirtualSingularBraidMonoid.lift
    (fun i ↦ VirtualSingularBraidGroup.sigma i)
    (fun i ↦ (VirtualSingularBraidGroup.sigma i)⁻¹)
    (fun i ↦ VirtualSingularBraidGroup.tau i)
    (fun i ↦ VirtualSingularBraidGroup.nu i)
    (fun i ↦ (VirtualSingularBraidGroup.nu i)⁻¹)
    (fun _ ↦ mul_inv_cancel _)
    (fun _ ↦ inv_mul_cancel _)
    (fun _ ↦ mul_inv_cancel _)
    (fun _ ↦ inv_mul_cancel _)
    (fun h ↦ VirtualSingularBraidGroup.sigma_braid (Or.inl h))
    (fun h ↦ VirtualSingularBraidGroup.sigma_mul_sigma_comm (Or.inl h))
    (fun h ↦ VirtualSingularBraidGroup.tau_mul_tau_comm (Or.inl h))
    (fun h ↦ VirtualSingularBraidGroup.tau_mul_sigma_comm h)
    (fun i ↦ VirtualSingularBraidGroup.tau_mul_sigma_self i)
    (fun h ↦ VirtualSingularBraidGroup.sigma_mul_sigma_mul_tau h)
    (fun h ↦ VirtualSingularBraidGroup.sigma_succ_mul_sigma_mul_tau h)
    (fun i ↦ VirtualSingularBraidGroup.nu_mul_nu i)
    (fun h ↦ VirtualSingularBraidGroup.nu_braid h)
    (fun h ↦ VirtualSingularBraidGroup.nu_sigma_braid h)
    (fun h ↦ VirtualSingularBraidGroup.nu_tau_braid h)
    (fun h ↦ VirtualSingularBraidGroup.nu_mul_sigma_comm h)
    (fun h ↦ VirtualSingularBraidGroup.nu_mul_tau_comm h)

@[simp]
theorem VirtualSingularBraidMonoid.toGroup_sigmaPos (i : Fin (n - 1)) :
    VirtualSingularBraidMonoid.toGroup (VirtualSingularBraidMonoid.sigmaPos i) =
      VirtualSingularBraidGroup.sigma i :=
  (rfl)

@[simp]
theorem VirtualSingularBraidMonoid.toGroup_sigmaNeg (i : Fin (n - 1)) :
    VirtualSingularBraidMonoid.toGroup (VirtualSingularBraidMonoid.sigmaNeg i) =
      (VirtualSingularBraidGroup.sigma i)⁻¹ :=
  (rfl)

@[simp]
theorem VirtualSingularBraidMonoid.toGroup_tau (i : Fin (n - 1)) :
    VirtualSingularBraidMonoid.toGroup (VirtualSingularBraidMonoid.tau i) =
      VirtualSingularBraidGroup.tau i :=
  (rfl)

@[simp]
theorem VirtualSingularBraidMonoid.toGroup_nuPos (i : Fin (n - 1)) :
    VirtualSingularBraidMonoid.toGroup (VirtualSingularBraidMonoid.nuPos i) =
      VirtualSingularBraidGroup.nu i :=
  (rfl)

@[simp]
theorem VirtualSingularBraidMonoid.toGroup_nuNeg (i : Fin (n - 1)) :
    VirtualSingularBraidMonoid.toGroup (VirtualSingularBraidMonoid.nuNeg i) =
      (VirtualSingularBraidGroup.nu i)⁻¹ :=
  (rfl)

/-- The canonical group homomorphism `B_n →* VSB_n` sending `BraidGroup.sigma i` to
`VirtualSingularBraidGroup.sigma i`. -/
def braidToVirtualSingularBraidGroup : TauCeti.BraidGroup n →* VirtualSingularBraidGroup n :=
  TauCeti.BraidGroup.lift
    VirtualSingularBraidGroup.sigma
    VirtualSingularBraidGroup.sigma_mul_sigma_comm
    VirtualSingularBraidGroup.sigma_braid

@[simp]
theorem braidToVirtualSingularBraidGroup_sigma (i : Fin (n - 1)) :
    braidToVirtualSingularBraidGroup (TauCeti.BraidGroup.sigma i) =
      VirtualSingularBraidGroup.sigma i :=
  TauCeti.BraidGroup.lift_sigma _ _ _ i

/-- The canonical group homomorphism `SB_n →* VSB_n` sending `σ_i ↦ σ_i` and `τ_i ↦ τ_i`. -/
def singularToVirtualSingularBraidGroup : SingularBraidGroup n →* VirtualSingularBraidGroup n :=
  SingularBraidGroup.lift
    VirtualSingularBraidGroup.sigma
    VirtualSingularBraidGroup.tau
    (fun h ↦ VirtualSingularBraidGroup.sigma_braid (Or.inl h))
    (fun h ↦ VirtualSingularBraidGroup.sigma_mul_sigma_comm (Or.inl h))
    (fun h ↦ VirtualSingularBraidGroup.tau_mul_tau_comm (Or.inl h))
    (fun h ↦ VirtualSingularBraidGroup.tau_mul_sigma_comm h)
    (fun i ↦ VirtualSingularBraidGroup.tau_mul_sigma_self i)
    (fun h ↦ VirtualSingularBraidGroup.sigma_mul_sigma_mul_tau h)
    (fun h ↦ VirtualSingularBraidGroup.sigma_succ_mul_sigma_mul_tau h)

@[simp]
theorem singularToVirtualSingularBraidGroup_sigma (i : Fin (n - 1)) :
    singularToVirtualSingularBraidGroup (SingularBraidGroup.sigma i) =
      VirtualSingularBraidGroup.sigma i :=
  (rfl)

@[simp]
theorem singularToVirtualSingularBraidGroup_tau (i : Fin (n - 1)) :
    singularToVirtualSingularBraidGroup (SingularBraidGroup.tau i) =
      VirtualSingularBraidGroup.tau i :=
  (rfl)

/-- The canonical inclusion `B_n →* VSB_n` factors through `SB_n →* VSB_n`. -/
@[simp]
theorem singularToVirtualSingularBraidGroup_comp_braidToSingularBraidGroup :
    singularToVirtualSingularBraidGroup.comp braidToSingularBraidGroup =
      braidToVirtualSingularBraidGroup (n := n) :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by simp

/-- The underlying strand-permutation homomorphism `VSB_n →* Equiv.Perm (Fin n)` sending each of
`σ_i`, `τ_i`, and `ν_i` to the adjacent transposition `(i  i+1)`. -/
def virtualSingularPermHom (n : ℕ) : VirtualSingularBraidGroup n →* Equiv.Perm (Fin n) :=
  VirtualSingularBraidGroup.lift
    TauCeti.BraidGroup.transposition
    TauCeti.BraidGroup.transposition
    TauCeti.BraidGroup.transposition
    (fun h ↦ TauCeti.BraidGroup.transposition_braid (Or.inl h))
    (fun h ↦ TauCeti.BraidGroup.transposition_mul_transposition_comm (Or.inl h))
    (fun h ↦ TauCeti.BraidGroup.transposition_mul_transposition_comm (Or.inl h))
    (fun h ↦ TauCeti.BraidGroup.transposition_mul_transposition_comm h)
    (fun _ ↦ rfl)
    (fun h ↦ TauCeti.BraidGroup.transposition_braid (Or.inl h))
    (fun h ↦ TauCeti.BraidGroup.transposition_braid (Or.inr h))
    (fun i ↦ TauCeti.BraidGroup.transposition_mul_self i)
    (fun h ↦ TauCeti.BraidGroup.transposition_braid h)
    (fun h ↦ TauCeti.BraidGroup.transposition_braid h)
    (fun h ↦ TauCeti.BraidGroup.transposition_braid h)
    (fun h ↦ TauCeti.BraidGroup.transposition_mul_transposition_comm h)
    (fun h ↦ TauCeti.BraidGroup.transposition_mul_transposition_comm h)

/-- `virtualSingularPermHom n` restricts along `B_n →* VSB_n` to `TauCeti.BraidGroup.permHom n`. -/
@[simp]
theorem virtualSingularPermHom_comp_braidToVirtualSingularBraidGroup :
    (virtualSingularPermHom n).comp braidToVirtualSingularBraidGroup =
      TauCeti.BraidGroup.permHom n :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by
    simp [virtualSingularPermHom, TauCeti.BraidGroup.permHom_sigma]

/-- For `n ≤ 2`, there are no adjacent or distant pairs of distinct generator indices in
`Fin (n - 1)`, so sending `ν_i ↦ 1` defines a canonical retraction `VSB_n →* SB_n`. -/
def virtualSingularToSingularBraidGroupOfLeTwo (hn : n ≤ 2) :
    VirtualSingularBraidGroup n →* SingularBraidGroup n :=
  VirtualSingularBraidGroup.lift
    SingularBraidGroup.sigma
    SingularBraidGroup.tau
    (fun _ ↦ 1)
    (fun h ↦ SingularBraidGroup.sigma_braid (Or.inl h))
    (fun h ↦ SingularBraidGroup.sigma_mul_sigma_comm (Or.inl h))
    (fun h ↦ SingularBraidGroup.tau_mul_tau_comm (Or.inl h))
    (fun h ↦ SingularBraidGroup.tau_mul_sigma_comm h)
    (fun i ↦ SingularBraidGroup.tau_mul_sigma_self i)
    (fun h ↦ SingularBraidGroup.sigma_mul_sigma_mul_tau h)
    (fun h ↦ SingularBraidGroup.sigma_succ_mul_sigma_mul_tau h)
    (fun _ ↦ mul_one 1)
    (fun _ ↦ rfl)
    (fun {i j} h ↦ by
      have hi := i.isLt
      have hj := j.isLt
      rcases h with h | h <;> omega)
    (fun {i j} h ↦ by
      have hi := i.isLt
      have hj := j.isLt
      rcases h with h | h <;> omega)
    (fun _ ↦ by simp)
    (fun _ ↦ by simp)

/-- For `n ≤ 2`, the canonical homomorphism `SB_n →* VSB_n` is injective via the retraction
`virtualSingularToSingularBraidGroupOfLeTwo`. -/
theorem singularToVirtualSingularBraidGroup_injective_of_le_two (hn : n ≤ 2) :
    Function.Injective (singularToVirtualSingularBraidGroup (n := n)) := by
  refine Function.LeftInverse.injective (g := virtualSingularToSingularBraidGroupOfLeTwo hn) ?_
  intro x
  have hcomp :
      (virtualSingularToSingularBraidGroupOfLeTwo hn).comp singularToVirtualSingularBraidGroup =
        MonoidHom.id (SingularBraidGroup n) :=
    SingularBraidGroup.hom_ext (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact DFunLike.congr_fun hcomp x

/-- For `n ≤ 2`, the canonical homomorphism `B_n →* VSB_n` is injective. -/
theorem braidToVirtualSingularBraidGroup_injective_of_le_two (hn : n ≤ 2) :
    Function.Injective (braidToVirtualSingularBraidGroup (n := n)) := by
  rw [← singularToVirtualSingularBraidGroup_comp_braidToSingularBraidGroup]
  exact (singularToVirtualSingularBraidGroup_injective_of_le_two hn).comp
    braidToSingularBraidGroup_injective

end VirtualSingularBraidHoms

/-! ### Extension Predicates for Matrix Representations -/

section ExtensionPredicates

variable {R : Type*} [CommRing R] {n : ℕ}

/-- A matrix representation `ρ' : SB_n →* GL_n(R)` extends `ρ : B_n →* GL_n(R)` if its
restriction along `braidToSingularBraidGroup : B_n →* SB_n` equals `ρ`. -/
def IsSingularBraidExtension
    (ρ : TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R)
    (ρ' : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R) : Prop :=
  ρ'.comp braidToSingularBraidGroup = ρ

@[simp, grind =]
theorem isSingularBraidExtension_iff
    {ρ : TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R}
    {ρ' : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R} :
    IsSingularBraidExtension ρ ρ' ↔ ρ'.comp braidToSingularBraidGroup = ρ :=
  Iff.rfl

/-- Characterization of `IsSingularBraidExtension` on the classical Artin generators `σ_i`. -/
theorem isSingularBraidExtension_iff_sigma
    {ρ : TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R}
    {ρ' : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R} :
    IsSingularBraidExtension ρ ρ' ↔
      ∀ i : Fin (n - 1), ρ' (SingularBraidGroup.sigma i) = ρ (TauCeti.BraidGroup.sigma i) := by
  rw [isSingularBraidExtension_iff, MonoidHom.ext_iff]
  refine ⟨fun h i ↦ ?_, fun h b ↦ ?_⟩
  · simpa using h (TauCeti.BraidGroup.sigma i)
  · have heq : ρ'.comp braidToSingularBraidGroup = ρ :=
      TauCeti.BraidGroup.hom_ext fun i ↦ by simpa using h i
    exact DFunLike.congr_fun heq b

theorem IsSingularBraidExtension.apply_sigma
    {ρ : TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R}
    {ρ' : SingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R}
    (h : IsSingularBraidExtension ρ ρ') (i : Fin (n - 1)) :
    ρ' (SingularBraidGroup.sigma i) = ρ (TauCeti.BraidGroup.sigma i) :=
  (isSingularBraidExtension_iff_sigma.mp h) i

/-- A matrix representation `ρ'' : VSB_n →* GL_n(R)` extends `ρ : B_n →* GL_n(R)` if its
restriction along `braidToVirtualSingularBraidGroup : B_n →* VSB_n` equals `ρ`. -/
def IsVirtualSingularBraidExtension
    (ρ : TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R)
    (ρ'' : VirtualSingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R) : Prop :=
  ρ''.comp braidToVirtualSingularBraidGroup = ρ

@[simp, grind =]
theorem isVirtualSingularBraidExtension_iff
    {ρ : TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R}
    {ρ'' : VirtualSingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R} :
    IsVirtualSingularBraidExtension ρ ρ'' ↔ ρ''.comp braidToVirtualSingularBraidGroup = ρ :=
  Iff.rfl

/-- Characterization of `IsVirtualSingularBraidExtension` on the classical Artin generators
`σ_i`. -/
theorem isVirtualSingularBraidExtension_iff_sigma
    {ρ : TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R}
    {ρ'' : VirtualSingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R} :
    IsVirtualSingularBraidExtension ρ ρ'' ↔
      ∀ i : Fin (n - 1),
        ρ'' (VirtualSingularBraidGroup.sigma i) = ρ (TauCeti.BraidGroup.sigma i) := by
  rw [isVirtualSingularBraidExtension_iff, MonoidHom.ext_iff]
  refine ⟨fun h i ↦ ?_, fun h b ↦ ?_⟩
  · simpa using h (TauCeti.BraidGroup.sigma i)
  · have heq : ρ''.comp braidToVirtualSingularBraidGroup = ρ :=
      TauCeti.BraidGroup.hom_ext fun i ↦ by simpa using h i
    exact DFunLike.congr_fun heq b

theorem IsVirtualSingularBraidExtension.apply_sigma
    {ρ : TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R}
    {ρ'' : VirtualSingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R}
    (h : IsVirtualSingularBraidExtension ρ ρ'') (i : Fin (n - 1)) :
    ρ'' (VirtualSingularBraidGroup.sigma i) = ρ (TauCeti.BraidGroup.sigma i) :=
  (isVirtualSingularBraidExtension_iff_sigma.mp h) i

/-- Restricting a `VSB_n`-extension of `ρ` along `SB_n →* VSB_n` yields an `SB_n`-extension of
`ρ`. -/
theorem IsVirtualSingularBraidExtension.isSingularBraidExtension
    {ρ : TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R}
    {ρ'' : VirtualSingularBraidGroup n →* Matrix.GeneralLinearGroup (Fin n) R}
    (h : IsVirtualSingularBraidExtension ρ ρ'') :
    IsSingularBraidExtension ρ (ρ''.comp singularToVirtualSingularBraidGroup) := by
  rw [isSingularBraidExtension_iff, MonoidHom.comp_assoc,
    singularToVirtualSingularBraidGroup_comp_braidToSingularBraidGroup]
  exact h

end ExtensionPredicates

end Papers.arxiv_2504_09256
