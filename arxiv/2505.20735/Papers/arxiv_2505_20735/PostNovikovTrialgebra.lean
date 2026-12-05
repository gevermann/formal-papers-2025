module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Yu, Yanyong Hong, "Extended
   $\mathcal{O}$-operators, Novikov Yang-Baxter equations and post-Novikov algebras",
   arXiv:2505.20735 (v1), https://arxiv.org/abs/2505.20735v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Invertible
public import Papers.arxiv_2505_20735.PostNovikov
public import Papers.arxiv_2505_20735.ExtendedOOperator

/-!
# Commutative Dendriform Trialgebras, Baxter Novikov Algebras, and Post-Novikov Witnesses

Formalization of Proposition 2.14 (Section 2.2, lines 647–682) and Proposition 2.30 (Section 2.3,
lines 1373–1382) of Jianfeng Yu and Yanyong Hong, *Extended $\mathcal{O}$-operators, Novikov
Yang-Baxter equations and post-Novikov algebras*, `arXiv:2505.20735v1`
(`Extended_O-operator-5-26-new.tex`), together with concrete
non-vacuity and separation witnesses over arbitrary nontrivial commutative rings `R` and over `ℚ`:

1. **Proposition 2.14** (`IsCommDendriformTrialgebra`, `IsTrialgebraDerivation`, `trialgDerivCirc`,
   `trialgDerivLhd`, `trialgDerivRhd`,
   `IsCommDendriformTrialgebra.isPostNovikovTriple_trialgDeriv`): every commutative dendriform
   trialgebra `(A, *, dend)` with a trialgebra derivation `D` yields a post-Novikov triple
   `(a * D b, dend a (D b), dend (D b) a)`.
2. **Proposition 2.30** (`baxterPostLhdPos`, `baxterPostRhdPos`, `baxterPostLhdNeg`,
   `baxterPostRhdNeg`, `IsBaxterOperator.isPostNovikovTriple_pos`,
   `IsBaxterOperator.isPostNovikovTriple_neg`, `IsBaxterOperator.isPostNovikovTriple_pos_of_field`,
   `IsBaxterOperator.isPostNovikovTriple_neg_of_field`, `baiMengBaxter_rat_postNovikov_witness`):
   every Baxter Novikov algebra `(A, *, T)` over a commutative ring with `Invertible (2 : R)` (in
   particular any field `K` with `(2 : K) ≠ 0`) carries two post-Novikov structures arising from
   the weight-`1` Rota–Baxter operators `-(⅟2) • (T + id)` and `(⅟2) • (T - id)`, instantiated on
   `baiMengBaxter` over `BaiMeng2D ℚ`.
3. **Concrete non-vacuity and separation witnesses**
   (`exists_nontrivial_commDendriformTrialgebra_postNovikov`,
   `exists_nontrivial_compatiblePostNovikov_and_preNovikov`): explicit constructions over every
   nontrivial commutative ring `R` realizing non-associative, non-commutative commutative
   dendriform trialgebras with pairwise distinct derived post-Novikov operations, compatible
   post-Novikov structures on `GelfandDorfman (bivariateSepDerivation R) 0`, and nonzero
   pre-Novikov structures from a weight-`0` Rota–Baxter operator on `BaiMeng2D R`.

## Source correspondence

- `Extended_O-operator-5-26-new.tex`:
  - Section 2.2, Proposition 2.14 (lines 647–682): `IsCommDendriformTrialgebra`,
    `IsTrialgebraDerivation`, `trialgDerivCirc`, `trialgDerivLhd`, `trialgDerivRhd`,
    `IsCommDendriformTrialgebra.isPostNovikovTriple_trialgDeriv`.
  - Section 2.3, Proposition 2.30 (lines 1373–1382): `baxterPostLhdPos`, `baxterPostRhdPos`,
    `baxterPostLhdNeg`, `baxterPostRhdNeg`, `isBaxterOperator_iff_isRotaBaxter_one_add_id`,
    `isBaxterOperator_iff_isRotaBaxter_one_sub_id`, `IsBaxterOperator.isPostNovikovTriple_pos`,
    `IsBaxterOperator.isPostNovikovTriple_neg`, `IsBaxterOperator.isPostNovikovTriple_pos_of_field`,
    `IsBaxterOperator.isPostNovikovTriple_neg_of_field`.
-/

@[expose] public section

namespace Papers.arxiv_2505_20735

open LeftNovikovRing LeftNovikovAlgebra

/-! ### 1. Proposition 2.14: Commutative dendriform trialgebras with a derivation -/

section CommDendriformTrialgebra
variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]

/-- **Commutative dendriform trialgebra** `(A, *, dend)`: a commutative associative ring `A`
equipped with an `R`-bilinear operation `dend` satisfying the four dendriform trialgebra axioms
(Loday–Ronco; Yu–Hong Section 2.2, lines 647–655). -/
def IsCommDendriformTrialgebra (dend : A →ₗ[R] A →ₗ[R] A) : Prop :=
  (∀ a b c : A, dend (dend a b) c = dend a (dend b c + dend c b + b * c)) ∧
    (∀ a b c : A, dend (dend a b) c = dend (dend a c) b) ∧
    (∀ a b c : A, (dend a b) * c = a * (dend c b)) ∧
    (∀ a b c : A, dend (a * b) c = (dend a c) * b)
/-- Definitional unfolding of `IsCommDendriformTrialgebra`. -/
theorem isCommDendriformTrialgebra_def (dend : A →ₗ[R] A →ₗ[R] A) :
    IsCommDendriformTrialgebra dend =
      ((∀ a b c : A, dend (dend a b) c = dend a (dend b c + dend c b + b * c)) ∧
        (∀ a b c : A, dend (dend a b) c = dend (dend a c) b) ∧
        (∀ a b c : A, (dend a b) * c = a * (dend c b)) ∧
        (∀ a b c : A, dend (a * b) c = (dend a c) * b)) := rfl
/-- Characterization of `IsCommDendriformTrialgebra` by its four defining identities. -/
@[simp, grind =] theorem isCommDendriformTrialgebra_iff {dend : A →ₗ[R] A →ₗ[R] A} :
    IsCommDendriformTrialgebra dend ↔
      (∀ a b c : A, dend (dend a b) c = dend a (dend b c + dend c b + b * c)) ∧
        (∀ a b c : A, dend (dend a b) c = dend (dend a c) b) ∧
        (∀ a b c : A, (dend a b) * c = a * (dend c b)) ∧
        (∀ a b c : A, dend (a * b) c = (dend a c) * b) := Iff.rfl
/-- Associativity-type identity `(a ∘ b) ∘ c = a ∘ (b ∘ c + c ∘ b + b * c)`. -/
theorem IsCommDendriformTrialgebra.dend_dend_add {dend : A →ₗ[R] A →ₗ[R] A}
    (h : IsCommDendriformTrialgebra dend) (a b c : A) :
    dend (dend a b) c = dend a (dend b c + dend c b + b * c) := h.1 a b c
/-- Right-commutativity `(a ∘ b) ∘ c = (a ∘ c) ∘ b` of a commutative dendriform trialgebra. -/
theorem IsCommDendriformTrialgebra.dend_right_comm {dend : A →ₗ[R] A →ₗ[R] A}
    (h : IsCommDendriformTrialgebra dend) (a b c : A) :
    dend (dend a b) c = dend (dend a c) b := h.2.1 a b c
/-- Mixed identity `(a ∘ b) * c = a * (c ∘ b)` of a commutative dendriform trialgebra. -/
theorem IsCommDendriformTrialgebra.dend_mul_left {dend : A →ₗ[R] A →ₗ[R] A}
    (h : IsCommDendriformTrialgebra dend) (a b c : A) :
    (dend a b) * c = a * (dend c b) := h.2.2.1 a b c
/-- Mixed identity `(a * b) ∘ c = (a ∘ c) * b` of a commutative dendriform trialgebra. -/
theorem IsCommDendriformTrialgebra.mul_dend_left {dend : A →ₗ[R] A →ₗ[R] A}
    (h : IsCommDendriformTrialgebra dend) (a b c : A) :
    dend (a * b) c = (dend a c) * b := h.2.2.2 a b c
/-- The zero bilinear map `0` trivially defines a commutative dendriform trialgebra on `A`. -/
theorem isCommDendriformTrialgebra_zero :
    IsCommDendriformTrialgebra (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- **Derivation of a dendriform trialgebra** `(A, *, dend)`: an `R`-linear endomorphism `D`
satisfying the Leibniz rule with respect to both `*` and `dend`. -/
def IsTrialgebraDerivation (dend : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) : Prop :=
  (∀ a b : A, D (a * b) = D a * b + a * D b) ∧
    (∀ a b : A, D (dend a b) = dend (D a) b + dend a (D b))
/-- Definitional unfolding of `IsTrialgebraDerivation`. -/
theorem isTrialgebraDerivation_def (dend : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) :
    IsTrialgebraDerivation dend D =
      ((∀ a b : A, D (a * b) = D a * b + a * D b) ∧
        (∀ a b : A, D (dend a b) = dend (D a) b + dend a (D b))) := rfl
/-- Characterization of `IsTrialgebraDerivation` by the two Leibniz rules. -/
@[simp, grind =] theorem isTrialgebraDerivation_iff {dend : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A} :
    IsTrialgebraDerivation dend D ↔
      (∀ a b : A, D (a * b) = D a * b + a * D b) ∧
        (∀ a b : A, D (dend a b) = dend (D a) b + dend a (D b)) := Iff.rfl
/-- Leibniz rule of a trialgebra derivation with respect to `*`. -/
theorem IsTrialgebraDerivation.map_mul {dend : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (hD : IsTrialgebraDerivation dend D) (a b : A) :
    D (a * b) = D a * b + a * D b := hD.1 a b
/-- Leibniz rule of a trialgebra derivation with respect to `dend`. -/
theorem IsTrialgebraDerivation.map_dend {dend : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (hD : IsTrialgebraDerivation dend D) (a b : A) :
    D (dend a b) = dend (D a) b + dend a (D b) := hD.2 a b
/-- The zero endomorphism is a trialgebra derivation for any bilinear map `dend`. -/
theorem isTrialgebraDerivation_zero (dend : A →ₗ[R] A →ₗ[R] A) :
    IsTrialgebraDerivation dend (0 : A →ₗ[R] A) :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
end CommDendriformTrialgebra

section CommDendriformTrialgebraUnital
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Any Mathlib `Derivation R A A` satisfying the Leibniz rule for `dend` is a trialgebra
derivation. -/
theorem isTrialgebraDerivation_of_derivation (dend : A →ₗ[R] A →ₗ[R] A)
    (D : Derivation R A A) (hD : ∀ a b : A, D (dend a b) = dend (D a) b + dend a (D b)) :
    IsTrialgebraDerivation dend D.toLinearMap := by
  refine ⟨fun a b ↦ ?_, hD⟩
  simpa only [Derivation.coeFn_coe, smul_eq_mul, add_comm, mul_comm b] using D.leibniz a b
end CommDendriformTrialgebraUnital

section TrialgDerivOps
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Left post-Novikov operation `a ◁ b = dend a (D b)` (Proposition 2.14). -/
def trialgDerivLhd (dend : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  dend.compl₂ D
/-- Right post-Novikov operation `a ▷ b = dend (D b) a` (Proposition 2.14). -/
def trialgDerivRhd (dend : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  (dend.flip).compl₂ D
/-- Pointwise evaluation of `trialgDerivLhd`. -/
@[simp, grind =] theorem trialgDerivLhd_apply (dend : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A)
    (a b : A) : trialgDerivLhd dend D a b = dend a (D b) := rfl
/-- Pointwise evaluation of `trialgDerivRhd`. -/
@[simp, grind =] theorem trialgDerivRhd_apply (dend : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A)
    (a b : A) : trialgDerivRhd dend D a b = dend (D b) a := rfl
end TrialgDerivOps

section TrialgDerivPostNovikov
variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Third post-Novikov operation `a * b = a · D b` (Proposition 2.14). -/
def trialgDerivCirc (D : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A := (LinearMap.mul R A).compl₂ D
/-- Pointwise evaluation of `trialgDerivCirc`. -/
@[simp, grind =] theorem trialgDerivCirc_apply (D : A →ₗ[R] A) (a b : A) :
    trialgDerivCirc D a b = a * D b := rfl

/-- **Proposition 2.14 (post-Novikov algebras from commutative dendriform trialgebras with a
derivation)**: if `(A, *, dend)` is a commutative dendriform trialgebra and `D` is a trialgebra
derivation, then `(a * D b, dend a (D b), dend (D b) a)` forms a post-Novikov triple on `A`. -/
theorem IsCommDendriformTrialgebra.isPostNovikovTriple_trialgDeriv
    {dend : A →ₗ[R] A →ₗ[R] A} {D : A →ₗ[R] A}
    (hT : IsCommDendriformTrialgebra dend) (hD : IsTrialgebraDerivation dend D) :
    IsPostNovikovTriple (trialgDerivCirc D) (trialgDerivLhd dend D) (trialgDerivRhd dend D) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    simp only [trialgDerivCirc_apply, hD.map_mul, mul_add]
    rw [mul_assoc a (D b) (D c), mul_assoc b (D a) (D c),
      show a * (b * D (D c)) = b * (a * D (D c)) by rw [← mul_assoc, mul_comm a b, mul_assoc]]
    abel
  · intro a b c; simp only [trialgDerivCirc_apply, mul_assoc, mul_comm (D b) (D c)]
  · intro a b c
    simp only [trialgDerivRhd_apply, trialgDerivLhd_apply, trialgDerivCirc_apply]
    rw [hT.dend_dend_add (D c) a (D b), add_comm (dend a (D b)) (dend (D b) a)]
  · intro a b c
    simp only [trialgDerivRhd_apply, trialgDerivLhd_apply, trialgDerivCirc_apply,
      hD.map_dend, hD.map_mul, map_add, LinearMap.add_apply]
    rw [hT.dend_right_comm (D c) (D b) a, hT.dend_dend_add c (D (D b)) a,
      hT.dend_dend_add c (D a) (D b), mul_comm (D (D b)) a, mul_comm (D a) (D b)]
    simp only [map_add]; abel
  · intro a b c
    simp only [trialgDerivRhd_apply, trialgDerivLhd_apply, trialgDerivCirc_apply,
      hD.map_dend, map_add, LinearMap.add_apply]
    have h1 : dend (D c) (dend (D b) a + dend a (D b) + a * D b) = dend (dend (D c) a) (D b) := by
      rw [add_comm (dend (D b) a) (dend a (D b))]; exact (hT.dend_dend_add (D c) a (D b)).symm
    have h2 : dend (D c) (dend (D a) b + dend b (D a) + b * D a) = dend (dend (D c) b) (D a) := by
      rw [add_comm (dend (D a) b) (dend b (D a))]; exact (hT.dend_dend_add (D c) b (D a)).symm
    have heq1 : dend (D c) (dend (D b) a) + dend (D c) (dend a (D b)) + dend (D c) (a * D b) =
        dend (D c) (dend (D b) a + dend a (D b) + a * D b) := by simp only [map_add]
    have heq2 : dend (D c) (dend (D a) b) + dend (D c) (dend b (D a)) + dend (D c) (b * D a) =
        dend (D c) (dend (D a) b + dend b (D a) + b * D a) := by simp only [map_add]
    rw [heq1, heq2, h1, h2, hT.dend_right_comm (D (D c)) b a,
      hT.dend_right_comm (D c) (D b) a, hT.dend_right_comm (D c) (D a) b]; abel
  · intro a b c; simp only [trialgDerivLhd_apply]; exact hT.dend_right_comm a (D b) (D c)
  · intro a b c
    simp only [trialgDerivCirc_apply, trialgDerivRhd_apply, trialgDerivLhd_apply,
      hD.map_mul, map_add, LinearMap.add_apply]
    have hm : b * D (dend (D c) a) = b * dend (D (D c)) a + b * dend (D c) (D a) := by
      rw [hD.map_dend, mul_add]
    rw [hT.mul_dend_left (D b) (D c) a, hT.mul_dend_left b (D (D c)) a,
      hT.dend_mul_left b a (D (D c)), hT.dend_mul_left b (D a) (D c), hm]; abel
  · intro a b c
    simp only [trialgDerivLhd_apply, trialgDerivCirc_apply, hD.map_dend, mul_add]
    rw [hT.mul_dend_left b (D c) (D a), hT.dend_mul_left b (D a) (D c),
      ← hT.dend_mul_left b (D (D a)) c, mul_comm (dend b (D (D a))) c,
      hT.mul_dend_left c (D b) (D a), hT.dend_mul_left c (D a) (D b)]; abel
  · intro a b c; simp only [trialgDerivCirc_apply, trialgDerivRhd_apply]
    rw [mul_comm _ (D c), ← hT.dend_mul_left (D c) a (D b)]
  · intro a b c; simp only [trialgDerivLhd_apply, trialgDerivCirc_apply]
    exact hT.mul_dend_left a (D b) (D c)
end TrialgDerivPostNovikov

/-! ### 2. Proposition 2.30: Post-Novikov structures from Baxter Novikov algebras -/

private lemma oOpCirc_one_eq_mul {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    oOpCirc (R := R) (M := A) (1 : R) = LinearMap.mul R A := by
  ext x y; simp [oOpCirc_apply]

private lemma oOpCirc_zero_eq_zero {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    oOpCirc (R := R) (M := A) (0 : R) = 0 := by
  ext x y; simp [oOpCirc_apply]

section BaxterPostNovikovRing
variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- Left post-Novikov operation `x ◁ y = x * (-(⅟2) • (T + id) y)` (`+` sign of Prop. 2.30). -/
def baxterPostLhdPos (T : Module.End R A) : A →ₗ[R] A →ₗ[R] A :=
  rbLhd R (-(⅟(2 : R)) • (T + LinearMap.id))
/-- Right post-Novikov operation `x ▷ y = (-(⅟2) • (T + id) x) * y` (`+` sign of Prop. 2.30). -/
def baxterPostRhdPos (T : Module.End R A) : A →ₗ[R] A →ₗ[R] A :=
  rbRhd R (-(⅟(2 : R)) • (T + LinearMap.id))
/-- Left post-Novikov operation `x ◁ y = x * ((⅟2) • (T - id) y)` (`-` sign of Prop. 2.30). -/
def baxterPostLhdNeg (T : Module.End R A) : A →ₗ[R] A →ₗ[R] A :=
  rbLhd R ((⅟(2 : R)) • (T - LinearMap.id))
/-- Right post-Novikov operation `x ▷ y = ((⅟2) • (T - id) x) * y` (`-` sign of Prop. 2.30). -/
def baxterPostRhdNeg (T : Module.End R A) : A →ₗ[R] A →ₗ[R] A :=
  rbRhd R ((⅟(2 : R)) • (T - LinearMap.id))

/-- Definitional formula for `baxterPostLhdPos`. -/
theorem baxterPostLhdPos_def (T : Module.End R A) :
    baxterPostLhdPos T = rbLhd R (-(⅟(2 : R)) • (T + LinearMap.id)) := rfl
/-- Definitional formula for `baxterPostRhdPos`. -/
theorem baxterPostRhdPos_def (T : Module.End R A) :
    baxterPostRhdPos T = rbRhd R (-(⅟(2 : R)) • (T + LinearMap.id)) := rfl
/-- Definitional formula for `baxterPostLhdNeg`. -/
theorem baxterPostLhdNeg_def (T : Module.End R A) :
    baxterPostLhdNeg T = rbLhd R ((⅟(2 : R)) • (T - LinearMap.id)) := rfl
/-- Definitional formula for `baxterPostRhdNeg`. -/
theorem baxterPostRhdNeg_def (T : Module.End R A) :
    baxterPostRhdNeg T = rbRhd R ((⅟(2 : R)) • (T - LinearMap.id)) := rfl

/-- Pointwise evaluation of `baxterPostLhdPos`. -/
@[simp, grind =] theorem baxterPostLhdPos_apply (T : Module.End R A) (x y : A) :
    baxterPostLhdPos T x y = -(x * (⅟(2 : R) • T y + ⅟(2 : R) • y)) := by
  rw [baxterPostLhdPos_def, rbLhd_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, neg_smul, smul_add, mul_neg]
/-- Pointwise evaluation of `baxterPostRhdPos`. -/
@[simp, grind =] theorem baxterPostRhdPos_apply (T : Module.End R A) (x y : A) :
    baxterPostRhdPos T x y = -((⅟(2 : R) • T x + ⅟(2 : R) • x) * y) := by
  rw [baxterPostRhdPos_def, rbRhd_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.id_apply, neg_smul, smul_add, neg_mul]
/-- Pointwise evaluation of `baxterPostLhdNeg`. -/
@[simp, grind =] theorem baxterPostLhdNeg_apply (T : Module.End R A) (x y : A) :
    baxterPostLhdNeg T x y = x * (⅟(2 : R) • T y - ⅟(2 : R) • y) := by
  simp only [baxterPostLhdNeg, rbLhd_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, smul_sub]
/-- Pointwise evaluation of `baxterPostRhdNeg`. -/
@[simp, grind =] theorem baxterPostRhdNeg_apply (T : Module.End R A) (x y : A) :
    baxterPostRhdNeg T x y = (⅟(2 : R) • T x - ⅟(2 : R) • x) * y := by
  simp only [baxterPostRhdNeg, rbRhd_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, smul_sub]

/-- Over a commutative ring with `Invertible (2 : R)`, `T` is a Baxter operator if and only if
`-(⅟2) • (T + id)` is a Rota–Baxter operator of weight `1`. -/
theorem isBaxterOperator_iff_isRotaBaxter_one_add_id (T : Module.End R A) :
    IsBaxterOperator T ↔ IsRotaBaxterOperator R (1 : R) (-(⅟(2 : R)) • (T + LinearMap.id)) := by
  rw [isBaxterOperator_iff_isRotaBaxter_add_id, ← isOOperator_self_iff_isRotaBaxterOperator,
    ← isOOperator_self_iff_isRotaBaxterOperator]
  have hu := isOOperator_units_iff (mulLeft R (A := A)) (mulRight R (A := A))
    (-(unitOfInvertible (2 : R))) (T + LinearMap.id)
  simpa only [Units.val_neg, val_unitOfInvertible, inv_neg, val_inv_unitOfInvertible, neg_smul]
    using hu

/-- Over a commutative ring with `Invertible (2 : R)`, `T` is a Baxter operator if and only if
`(⅟2) • (T - id)` is a Rota–Baxter operator of weight `1`. -/
theorem isBaxterOperator_iff_isRotaBaxter_one_sub_id (T : Module.End R A) :
    IsBaxterOperator T ↔ IsRotaBaxterOperator R (1 : R) ((⅟(2 : R)) • (T - LinearMap.id)) := by
  rw [isBaxterOperator_iff_isRotaBaxter_sub_id, ← isOOperator_self_iff_isRotaBaxterOperator,
    ← isOOperator_self_iff_isRotaBaxterOperator]
  have hu := isOOperator_units_iff (mulLeft R (A := A)) (mulRight R (A := A))
    (unitOfInvertible (2 : R)) (T - LinearMap.id)
  simpa only [val_unitOfInvertible, val_inv_unitOfInvertible] using hu
end BaxterPostNovikovRing

section BaxterPostNovikovThms
variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [LeftNovikovRing A]
  [LeftNovikovAlgebra R A]

/-- **Proposition 2.30 (`+` sign, commutative ring form)**: a Baxter operator `T` on a left Novikov
`R`-algebra `A` with `Invertible (2 : R)` induces the post-Novikov triple
`(LinearMap.mul R A, baxterPostLhdPos T, baxterPostRhdPos T)`. -/
theorem IsBaxterOperator.isPostNovikovTriple_pos {T : Module.End R A} (hT : IsBaxterOperator T) :
    IsPostNovikovTriple (LinearMap.mul R A) (baxterPostLhdPos T) (baxterPostRhdPos T) := by
  have hpost := isPostNovikovTriple_of_isRotaBaxter
    ((isBaxterOperator_iff_isRotaBaxter_one_add_id T).mp hT)
  rw [oOpCirc_one_eq_mul] at hpost
  rw [baxterPostLhdPos_def, baxterPostRhdPos_def]
  exact hpost

/-- **Proposition 2.30 (`-` sign, commutative ring form)**: a Baxter operator `T` on a left Novikov
`R`-algebra `A` with `Invertible (2 : R)` induces the post-Novikov triple
`(LinearMap.mul R A, baxterPostLhdNeg T, baxterPostRhdNeg T)`. -/
theorem IsBaxterOperator.isPostNovikovTriple_neg {T : Module.End R A} (hT : IsBaxterOperator T) :
    IsPostNovikovTriple (LinearMap.mul R A) (baxterPostLhdNeg T) (baxterPostRhdNeg T) := by
  have hpost := isPostNovikovTriple_of_isRotaBaxter
    ((isBaxterOperator_iff_isRotaBaxter_one_sub_id T).mp hT)
  rw [oOpCirc_one_eq_mul] at hpost
  rw [baxterPostLhdNeg_def, baxterPostRhdNeg_def]
  exact hpost
end BaxterPostNovikovThms

section BaxterPostNovikovField
variable {K A : Type*} [Field K]

/-- Over a field `K` with `(2 : K) ≠ 0`, `T` is a Baxter operator if and only if
`-(2 : K)⁻¹ • (T + id)` is a Rota–Baxter operator of weight `1`. -/
theorem isBaxterOperator_iff_isRotaBaxter_one_add_id_of_field [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] (h2 : (2 : K) ≠ 0)
    (T : Module.End K A) :
    IsBaxterOperator T ↔ IsRotaBaxterOperator K (1 : K) (-(2 : K)⁻¹ • (T + LinearMap.id)) := by
  rw [isBaxterOperator_iff_isRotaBaxter_add_id, ← isOOperator_self_iff_isRotaBaxterOperator,
    ← isOOperator_self_iff_isRotaBaxterOperator]
  simpa only [inv_neg, neg_smul] using
    isOOperator_ne_zero_iff (mulLeft K (A := A)) (mulRight K (A := A))
      (T + LinearMap.id) (neg_ne_zero.mpr h2)

/-- Over a field `K` with `(2 : K) ≠ 0`, `T` is a Baxter operator if and only if
`(2 : K)⁻¹ • (T - id)` is a Rota–Baxter operator of weight `1`. -/
theorem isBaxterOperator_iff_isRotaBaxter_one_sub_id_of_field [NonUnitalNonAssocRing A]
    [Module K A] [IsScalarTower K A A] [SMulCommClass K A A] (h2 : (2 : K) ≠ 0)
    (T : Module.End K A) :
    IsBaxterOperator T ↔ IsRotaBaxterOperator K (1 : K) ((2 : K)⁻¹ • (T - LinearMap.id)) := by
  rw [isBaxterOperator_iff_isRotaBaxter_sub_id, ← isOOperator_self_iff_isRotaBaxterOperator,
    ← isOOperator_self_iff_isRotaBaxterOperator]
  exact isOOperator_ne_zero_iff (mulLeft K (A := A)) (mulRight K (A := A)) (T - LinearMap.id) h2

/-- **Proposition 2.30 (`+` sign, field form)**: on a Baxter Novikov algebra `(A, *, T)` over a
field `K` with `(2 : K) ≠ 0`, `x ⊙ y = x * y`, `x ◁ y = x * (-(2⁻¹) • (T + id) y)`, and
`x ▷ y = (-(2⁻¹) • (T + id) x) * y` form a post-Novikov triple. -/
theorem IsBaxterOperator.isPostNovikovTriple_pos_of_field [LeftNovikovRing A]
    [LeftNovikovAlgebra K A] {T : Module.End K A} (h2 : (2 : K) ≠ 0) (hT : IsBaxterOperator T) :
    IsPostNovikovTriple (LinearMap.mul K A)
      (rbLhd K (-(2 : K)⁻¹ • (T + LinearMap.id)))
      (rbRhd K (-(2 : K)⁻¹ • (T + LinearMap.id))) := by
  have hpost := isPostNovikovTriple_of_isRotaBaxter
    ((isBaxterOperator_iff_isRotaBaxter_one_add_id_of_field h2 T).mp hT)
  rw [oOpCirc_one_eq_mul] at hpost; exact hpost

/-- **Proposition 2.30 (`-` sign, field form)**: on a Baxter Novikov algebra `(A, *, T)` over a
field `K` with `(2 : K) ≠ 0`, `x ⊙ y = x * y`, `x ◁ y = x * ((2⁻¹) • (T - id) y)`, and
`x ▷ y = ((2⁻¹) • (T - id) x) * y` form a post-Novikov triple. -/
theorem IsBaxterOperator.isPostNovikovTriple_neg_of_field [LeftNovikovRing A]
    [LeftNovikovAlgebra K A] {T : Module.End K A} (h2 : (2 : K) ≠ 0) (hT : IsBaxterOperator T) :
    IsPostNovikovTriple (LinearMap.mul K A)
      (rbLhd K ((2 : K)⁻¹ • (T - LinearMap.id)))
      (rbRhd K ((2 : K)⁻¹ • (T - LinearMap.id))) := by
  have hpost := isPostNovikovTriple_of_isRotaBaxter
    ((isBaxterOperator_iff_isRotaBaxter_one_sub_id_of_field h2 T).mp hT)
  rw [oOpCirc_one_eq_mul] at hpost; exact hpost
end BaxterPostNovikovField

private lemma baiMengE₁_val {R : Type*} [CommRing R] : (baiMengE₁ R).val = (1, 0) := rfl
private lemma baiMengE₂_val {R : Type*} [CommRing R] : (baiMengE₂ R).val = (0, 1) := rfl
private lemma baiMengBaxter_val {R : Type*} [CommRing R] (x : BaiMeng2D R) :
    (baiMengBaxter R x).val = (x.val.1, -x.val.2) := rfl

section BaxterWitness
/-- **Intended-domain instantiation of Proposition 2.30 on `BaiMeng2D ℚ`**: the non-scalar Baxter
operator `baiMengBaxter ℚ` induces two non-degenerate post-Novikov triples on `BaiMeng2D ℚ`, each
having pairwise distinct operations and non-commutative `◁` and `▷` products on `{e₁, e₂}`. -/
theorem baiMengBaxter_rat_postNovikov_witness :
    let T := baiMengBaxter ℚ
    let e₁ := baiMengE₁ ℚ
    let e₂ := baiMengE₂ ℚ
    IsPostNovikovTriple (LinearMap.mul ℚ (BaiMeng2D ℚ))
        (baxterPostLhdPos T) (baxterPostRhdPos T) ∧
      IsPostNovikovTriple (LinearMap.mul ℚ (BaiMeng2D ℚ))
        (baxterPostLhdNeg T) (baxterPostRhdNeg T) ∧
      (LinearMap.mul ℚ (BaiMeng2D ℚ) e₁ e₂ ≠ baxterPostLhdPos T e₁ e₂ ∧
        baxterPostLhdPos T e₁ e₂ ≠ baxterPostRhdPos T e₁ e₂ ∧
        LinearMap.mul ℚ (BaiMeng2D ℚ) e₁ e₂ ≠ baxterPostRhdPos T e₁ e₂ ∧
        baxterPostLhdPos T e₁ e₂ ≠ baxterPostLhdPos T e₂ e₁ ∧
        baxterPostRhdPos T e₁ e₂ ≠ baxterPostRhdPos T e₂ e₁) ∧
      (LinearMap.mul ℚ (BaiMeng2D ℚ) e₁ e₂ ≠ baxterPostLhdNeg T e₁ e₂ ∧
        baxterPostLhdNeg T e₁ e₂ ≠ baxterPostRhdNeg T e₁ e₂ ∧
        LinearMap.mul ℚ (BaiMeng2D ℚ) e₁ e₂ ≠ baxterPostRhdNeg T e₁ e₂ ∧
        baxterPostLhdNeg T e₁ e₂ ≠ baxterPostLhdNeg T e₂ e₁ ∧
        baxterPostRhdNeg T e₁ e₂ ≠ baxterPostRhdNeg T e₂ e₁) := by
  refine ⟨(isBaxterOperator_baiMengBaxter ℚ).isPostNovikovTriple_pos,
    (isBaxterOperator_baiMengBaxter ℚ).isPostNovikovTriple_neg,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    intro h
    have h2 := congrArg (fun x : BaiMeng2D ℚ ↦ x.val.2) h
    simp [baiMengBaxter_val, baiMengE₁_val, baiMengE₂_val] at h2
  all_goals norm_num at h2
end BaxterWitness

/-! ### 3. Concrete non-vacuity and separation witnesses -/

section ConcreteWitnesses
section RotaBaxterTrialgebra
variable (R B : Type*) [CommRing R] [CommRing B] [Algebra R B]

private def threeProdRB : Module.End R (B × B × B) where
  toFun x := (x.2.2 - x.1, x.2.2 - x.1, 0)
  map_add' x y := by ext <;> dsimp <;> ring
  map_smul' r x := by ext <;> dsimp <;> simp [smul_sub]

private def threeProdDend : (B × B × B) →ₗ[R] (B × B × B) →ₗ[R] (B × B × B) :=
  (LinearMap.mul R (B × B × B)).compl₂ (threeProdRB R B)

private lemma isCommDendriformTrialgebra_threeProdDend :
    IsCommDendriformTrialgebra (threeProdDend R B) := by
  refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  all_goals ext <;> simp [threeProdDend, threeProdRB] <;> ring

private def threeProdDeriv (D : Derivation R B B) : Module.End R (B × B × B) where
  toFun x := (D x.1, D x.2.1, D x.2.2)
  map_add' x y := by ext <;> simp [map_add]
  map_smul' r x := by ext <;> simp [Derivation.map_smul]

private lemma isTrialgebraDerivation_threeProdDeriv (D : Derivation R B B) :
    IsTrialgebraDerivation (threeProdDend R B) (threeProdDeriv R B D) := by
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · ext <;> simp [threeProdDeriv, D.leibniz, smul_eq_mul] <;> ring
  · ext <;> simp [threeProdDeriv, threeProdDend, threeProdRB, D.leibniz, smul_eq_mul] <;> ring
end RotaBaxterTrialgebra

section BaiMengRBZero
variable (R : Type*) [CommRing R]

private def baiMengRBZero : Module.End R (BaiMeng2D R) where
  toFun x := ⟨(0, x.val.1)⟩
  map_add' x y := BilinCarrier.ext <| Prod.ext (by simp) rfl
  map_smul' r x := BilinCarrier.ext <| Prod.ext (by simp) rfl

private lemma isRotaBaxterOperator_baiMengRBZero :
    IsRotaBaxterOperator R (0 : R) (baiMengRBZero R) := by
  intro x y; apply BilinCarrier.ext
  exact Prod.ext (by simp [baiMengRBZero]) (by simp [baiMengRBZero])
end BaiMengRBZero

section NontrivialWitnesses
universe u
variable (R : Type u) [CommRing R] [Nontrivial R]

/-- Over any nontrivial commutative ring `R`, there exists a non-commutative, non-associative
commutative dendriform trialgebra with a trialgebra derivation whose derived post-Novikov triple
has pairwise distinct, non-associative operations (realized on `(MvPolynomial (Fin 2) R)³` with
`GelfandDorfman.bivariateSepDerivation R`). -/
theorem exists_nontrivial_commDendriformTrialgebra_postNovikov :
    ∃ (A : Type u) (_ : NonUnitalCommRing A) (_ : Module R A) (_ : IsScalarTower R A A)
      (_ : SMulCommClass R A A) (dend : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A),
      IsCommDendriformTrialgebra dend ∧
      IsTrialgebraDerivation dend D ∧
      IsPostNovikovTriple (trialgDerivCirc D) (trialgDerivLhd dend D) (trialgDerivRhd dend D) ∧
      (∃ x y z : A, dend (dend x y) z ≠ dend x (dend y z)) ∧
      (∃ x y : A, dend x y ≠ dend y x) ∧
      (∃ x y : A,
        trialgDerivCirc D x y ≠ trialgDerivLhd dend D x y ∧
        trialgDerivLhd dend D x y ≠ trialgDerivRhd dend D x y ∧
        trialgDerivCirc D x y ≠ trialgDerivRhd dend D x y) ∧
      (∃ x y z : A,
        trialgDerivCirc D (trialgDerivCirc D x y) z ≠
          trialgDerivCirc D x (trialgDerivCirc D y z)) := by
  let B := MvPolynomial (Fin 2) R
  let dend := threeProdDend R B
  let D := threeProdDeriv R B (GelfandDorfman.bivariateSepDerivation R)
  refine ⟨B × B × B, inferInstance, inferInstance, inferInstance, inferInstance, dend, D,
    isCommDendriformTrialgebra_threeProdDend R B, isTrialgebraDerivation_threeProdDeriv R B _,
    (isCommDendriformTrialgebra_threeProdDend R B).isPostNovikovTriple_trialgDeriv
      (isTrialgebraDerivation_threeProdDeriv R B _), ?_, ?_, ?_, ?_⟩
  · refine ⟨(1, 0, 0), (0, 0, 1), (1, 0, 0), fun h ↦ ?_⟩
    have h1 := congrArg (fun p : B × B × B ↦ MvPolynomial.eval (fun _ ↦ (0 : R)) p.1) h
    simp [dend, threeProdDend, threeProdRB] at h1
  · refine ⟨(1, 0, 0), (0, 0, 1), fun h ↦ ?_⟩
    have h1 := congrArg (fun p : B × B × B ↦ MvPolynomial.eval (fun _ ↦ (0 : R)) p.1) h
    simp [dend, threeProdDend, threeProdRB] at h1
  · refine ⟨(1, 0, 1), (0, 0, MvPolynomial.X 1), ?_, ?_, ?_⟩
    · intro h
      have h3 := congrArg (fun p : B × B × B ↦ MvPolynomial.eval (fun _ ↦ (0 : R)) p.2.2) h
      simp [B, D, dend, threeProdDeriv, threeProdDend, threeProdRB,
        GelfandDorfman.bivariateSepDerivation_X_one] at h3
    · intro h
      have h1 := congrArg (fun p : B × B × B ↦ MvPolynomial.eval (fun _ ↦ (0 : R)) p.1) h
      simp [B, D, dend, threeProdDeriv, threeProdDend, threeProdRB,
        GelfandDorfman.bivariateSepDerivation_X_one] at h1
    · intro h
      have h3 := congrArg (fun p : B × B × B ↦ MvPolynomial.eval (fun _ ↦ (0 : R)) p.2.2) h
      simp [B, D, dend, threeProdDeriv, threeProdDend, threeProdRB,
        GelfandDorfman.bivariateSepDerivation_X_one] at h3
  · refine ⟨(1, 0, 0), (1, 0, 0), (MvPolynomial.X 0, 0, 0), fun h ↦ ?_⟩
    have h1 := congrArg (fun p : B × B × B ↦ MvPolynomial.eval (fun _ ↦ (0 : R)) p.1) h
    simp [B, D, threeProdDeriv, GelfandDorfman.bivariateSepDerivation_X_zero,
      GelfandDorfman.bivariateSepDerivation_X_one] at h1

/-- Over any nontrivial commutative ring `R`, the invertible weight-`1` Rota–Baxter operator `-id`
on `GelfandDorfman (bivariateSepDerivation R) 0` induces a compatible post-Novikov structure with
nonzero `circ`, `lhd`, and `rhd` operations, and a nonzero weight-`0` Rota–Baxter operator on
`BaiMeng2D R` induces a nonzero pre-Novikov structure. -/
theorem exists_nontrivial_compatiblePostNovikov_and_preNovikov :
    let A := GelfandDorfman (GelfandDorfman.bivariateSepDerivation R) 0
    (∃ T : A ≃ₗ[R] A,
      IsCompatiblePostNovikov (rbInvCirc R 1 T) (rbInvLhd R T) (rbInvRhd R T) ∧
      (∃ x y : A, rbInvCirc R 1 T x y ≠ 0 ∧ rbInvLhd R T x y ≠ 0 ∧ rbInvRhd R T x y ≠ 0)) ∧
    (∃ (N : Type u) (_ : LeftNovikovRing N) (_ : LeftNovikovAlgebra R N)
      (T₀ : Module.End R N),
      IsRotaBaxterOperator R 0 T₀ ∧ IsPreNovikov (rbLhd R T₀) (rbRhd R T₀) ∧
        ∃ x y : N, rbLhd R T₀ x y ≠ 0 ∧ rbRhd R T₀ x y ≠ 0) := by
  intro A
  let T : A ≃ₗ[R] A :=
    { toFun := fun x ↦ -x, invFun := fun x ↦ -x, map_add' := fun x y ↦ neg_add x y,
      map_smul' := fun r x ↦ (smul_neg r x).symm, left_inv := neg_neg, right_inv := neg_neg }
  have hT_eq : T.toLinearMap = (-LinearMap.id : Module.End R A) := by ext x; rfl
  have hRB1 : IsRotaBaxterOperator R (1 : R) T.toLinearMap := by
    rw [hT_eq]; exact isRotaBaxterOperator_neg_id R
  have hT_symm : ∀ x : A, T.symm x = -x := fun _ ↦ rfl
  have hT_app : ∀ x : A, T x = -x := fun _ ↦ rfl
  have hmul_ne :
      GelfandDorfman.ofGelfandDorfman (D := GelfandDorfman.bivariateSepDerivation R) (c := 0) 1 *
        GelfandDorfman.ofGelfandDorfman (MvPolynomial.X 1) ≠ 0 := by
    intro h
    have hv := congrArg GelfandDorfman.toGelfandDorfman h
    simp only [GelfandDorfman.toGelfandDorfman_mul,
      GelfandDorfman.toGelfandDorfman_ofGelfandDorfman,
      GelfandDorfman.bivariateSepDerivation_X_one, mul_one, zero_mul, add_zero, map_zero] at hv
    exact one_ne_zero hv
  refine ⟨⟨T, isCompatiblePostNovikov_of_isRotaBaxter hRB1, GelfandDorfman.ofGelfandDorfman 1,
      GelfandDorfman.ofGelfandDorfman (MvPolynomial.X 1), ?_, ?_, ?_⟩, ?_⟩
  · simpa [rbInvCirc_apply, hT_symm, hT_app] using hmul_ne
  · simpa [rbInvLhd_apply, hT_symm, hT_app] using hmul_ne
  · simpa [rbInvRhd_apply, hT_symm, hT_app] using hmul_ne
  · have hRB0 : IsRotaBaxterOperator R (0 : R) (baiMengRBZero R) :=
      isRotaBaxterOperator_baiMengRBZero R
    have hPre : IsPreNovikov (rbLhd R (baiMengRBZero R)) (rbRhd R (baiMengRBZero R)) := by
      have hpost := isPostNovikovTriple_of_isRotaBaxter hRB0
      rw [oOpCirc_zero_eq_zero] at hpost
      exact isPreNovikov_iff_isPostNovikovTriple.mpr hpost
    refine ⟨BaiMeng2D R, inferInstance, inferInstance, baiMengRBZero R, hRB0, hPre,
      baiMengE₁ R, baiMengE₁ R, ?_, ?_⟩
    · intro h
      have h2 := congrArg (fun x : BaiMeng2D R ↦ x.val.2) h
      simp [rbLhd_apply, baiMengRBZero, baiMengE₁_val] at h2
    · intro h
      have h2 := congrArg (fun x : BaiMeng2D R ↦ x.val.2) h
      simp [rbRhd_apply, baiMengRBZero, baiMengE₁_val] at h2
end NontrivialWitnesses
end ConcreteWitnesses

end Papers.arxiv_2505_20735
