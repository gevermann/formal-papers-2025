module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, "Cylindric
   quasi-implication algebras", arXiv:2511.16968 (v1), https://arxiv.org/abs/2511.16968.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16968.CylindricQuasiImplication
public import Papers.arxiv_2511_16968.Orthoframe

/-!
# MacLaren Cylindric Orthoframes from Cylindric Quasi-Implication Algebras

This module formalizes Section 4.1 ("MacLaren frames") of Joseph McDonald,
*"Cylindric quasi-implication algebras"* (`arXiv:2511.16968` v1), under standard Lean axioms.
Generalizing Harding's construction for cylindric ortholattices from the perspective of
MacNeille completions, every `I`-dimensional cylindric quasi-implication algebra `A` induces an
`I`-dimensional cylindric orthoframe `macLarenFrame I A` on its set `NonzeroElem A` of nonzero
elements.

## Main declarations

- `NonzeroElem`, `psi`, `mem_psi_iff`, `psi_zero`, `psi_one`, `cylDia_ne_zero`: the carrier
  `A \ {0}` of nonzero elements, principal upper-set embeddings `ψ(x) = {y ∈ A \ {0} | y · x = 1}`,
  and non-vanishing of `◇_i x` on nonzero elements.
- `macLarenOrthoframe`, `mem_macLarenOrthoframe_ortho`,
  `macLarenOrthoframe_eq_ortholattice_macLarenOrthoframe`, `macLarenRel`, `macLarenDiag`: the
  orthogonality relation `x ⊥^M y ↔ x · (y · 0) = 1`, comparison with
  `Ortholattice.macLarenOrthoframe`, coordinate accessibility relations
  `x R^M_i y ↔ y · ◇_i x = 1`, and diagonal subsets `Δ^M_{i,k} = ψ(d_{i,k})`.
- `macLaren_polar_rel_singleton`, `macLaren_mem_rel_polar_rel_singleton`: polar and iterated
  accessibility-polar properties of `R^M_i[{x}]^⊥`.
- `psi_inter`, `psi_compl`, `macLarenDiag_symm`, `macLarenDiag_self`: meet, complement, symmetry,
  and reflexivity identities for `ψ` and `Δ^M_{i,k}`.
- `macLarenFrame`, `exists_nontrivial_macLarenFrame`: the `I`-dimensional cylindric orthoframe
  `X^M_A` induced by an `I`-dimensional cylindric quasi-implication algebra `A`, together with a
  nontrivial satisfiability witness.

## Source correspondence

Corresponds to Section 4.1 (`main.tex`, lines 354–432):

- Preliminaries (`main.tex`, line 354): `NonzeroElem`, `psi`, `mem_psi_iff`, `cylDia_ne_zero`.
- Definition of `X^M_A` (`main.tex`, lines 357–364): `macLarenOrthoframe`, `macLarenRel`,
  `macLarenDiag`.
- Lemma (`\label{mof lemma1}`, lines 366–375): `macLaren_polar_rel_singleton`,
  `macLaren_mem_rel_polar_rel_singleton`.
- Lemma (`\label{mof lemma2}`, lines 376–396): `psi_inter`, `psi_compl`, `macLarenDiag_symm`,
  `macLarenDiag_self`.
- Theorem (`\label{algebra to maclaren frame}`, lines 397–432): `macLarenFrame`.
-/

public section

namespace Papers.arxiv_2511_16968

open QuasiImplicationAlgebra BoundedQuasiImplicationAlgebra Ortholattice
open scoped Papers.arxiv_2511_16968

/-! ### Nonzero Elements and Principal Upper-Set Embeddings -/

/-- The subtype `A \ {0} = {x : A | x ≠ 0}` of nonzero elements in a pointed type. -/
abbrev NonzeroElem (A : Type*) [Zero A] := {x : A // x ≠ 0}

/-- The principal filter embedding `ψ(x) = {y ∈ A \ {0} | y · x = 1}` in a bounded
quasi-implication algebra. -/
@[expose]
def psi {A : Type*} [BoundedQuasiImplicationAlgebra A] (x : A) : Set (NonzeroElem A) :=
  {y | qImp y.1 x = (1 : A)}

/-- Definitional expansion of `psi`. -/
theorem psi_def {A : Type*} [BoundedQuasiImplicationAlgebra A] (x : A) :
    psi x = {y : NonzeroElem A | qImp y.1 x = (1 : A)} := rfl

/-- Characterization of membership in `psi x`. -/
@[simp, grind =]
lemma mem_psi_iff {A : Type*} [BoundedQuasiImplicationAlgebra A]
    {y : NonzeroElem A} {x : A} :
    y ∈ psi x ↔ qImp y.1 x = (1 : A) := Iff.rfl

/-- `ψ(0)` is empty because no nonzero element satisfies `y · 0 = 1`. -/
@[simp]
theorem psi_zero {A : Type*} [BoundedQuasiImplicationAlgebra A] :
    psi (0 : A) = ∅ := by
  ext y
  simp only [mem_psi_iff, Set.mem_empty_iff_false, iff_false]
  intro hy
  exact y.2 (qLe_antisymm
    (qLe_iff_qImp_eq_one.mpr hy)
    (qLe_iff_qImp_eq_one.mpr (zero_qImp y.1)))

/-- `ψ(1)` is the whole set `NonzeroElem A` because `y · 1 = 1` for every `y`. -/
@[simp]
theorem psi_one {A : Type*} [BoundedQuasiImplicationAlgebra A] :
    psi (1 : A) = Set.univ := by
  ext y
  simp

/-- In a cylindric quasi-implication algebra, `◇_i x ≠ 0` whenever `x ≠ 0`. -/
lemma cylDia_ne_zero {I A : Type*} [CylindricQuasiImplicationAlgebra I A]
    (i : I) {x : A} (hx : x ≠ 0) :
    cylDia i x ≠ 0 := by
  intro h0
  have hx0 : qImp x (0 : A) = (1 : A) := by
    rw [← h0]
    exact qImp_self_cylDia i x
  exact hx (qLe_antisymm
    (qLe_iff_qImp_eq_one.mpr hx0)
    (qLe_iff_qImp_eq_one.mpr (zero_qImp x)))

/-! ### MacLaren Frame Components -/

/-- The MacLaren orthoframe on `NonzeroElem A`, where `x ⊥^M y` iff `x · (y · 0) = 1`. -/
@[expose]
def macLarenOrthoframe (A : Type*) [BoundedQuasiImplicationAlgebra A] :
    Ortholattice.Orthoframe (NonzeroElem A) where
  ortho x y := qImp x.1 (qImp y.1 (0 : A)) = (1 : A)
  irrefl x h := by
    have h1 : qImp x.1 (0 : A) = (1 : A) := by
      rwa [qImp_self_qImp x.1 (0 : A)] at h
    exact x.2 (qLe_antisymm
      (qLe_iff_qImp_eq_one.mpr h1)
      (qLe_iff_qImp_eq_one.mpr (zero_qImp x.1)))
  symm _ _ h := by
    have h1 := qCompl_anti h
    rw [qCompl_def, qCompl_def, qImp_zero_qImp_zero] at h1
    exact h1

/-- Orthogonality in `macLarenOrthoframe A` unfolds to `x · (y · 0) = 1`. -/
@[simp, grind =]
theorem mem_macLarenOrthoframe_ortho {A : Type*} [BoundedQuasiImplicationAlgebra A]
    {x y : NonzeroElem A} :
    (macLarenOrthoframe A).ortho x y ↔ qImp x.1 (qImp y.1 (0 : A)) = (1 : A) := Iff.rfl

/-- `macLarenOrthoframe A` coincides with `Ortholattice.macLarenOrthoframe` on the canonical
ortholattice induced by `A`. -/
theorem macLarenOrthoframe_eq_ortholattice_macLarenOrthoframe
    (A : Type*) [BoundedQuasiImplicationAlgebra A] :
    macLarenOrthoframe A =
      @Ortholattice.macLarenOrthoframe A
        (BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A).toOrtholattice := by
  refine Ortholattice.Orthoframe.ext (funext fun x ↦ funext fun y ↦ propext ?_)
  rw [mem_macLarenOrthoframe_ortho,
    @Ortholattice.macLarenOrthoframe_ortho A
      (BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A).toOrtholattice]
  rfl

/-- The `i`-th MacLaren accessibility relation `R^M_i` on `NonzeroElem A`, defined by
`x R^M_i y ↔ y · ◇_i x = 1`. -/
@[expose]
def macLarenRel {I A : Type*} [CylindricQuasiImplicationAlgebra I A] (i : I) :
    NonzeroElem A → NonzeroElem A → Prop :=
  fun x y ↦ qImp y.1 (cylDia i x.1) = (1 : A)

/-- Definitional expansion of `macLarenRel`. -/
theorem macLarenRel_def {I A : Type*} [CylindricQuasiImplicationAlgebra I A] (i : I) :
    macLarenRel (A := A) i = fun x y ↦ qImp y.1 (cylDia i x.1) = (1 : A) := rfl

/-- Characterization of `macLarenRel i x y` as `y · ◇_i x = 1`. -/
@[simp, grind =]
theorem macLarenRel_iff {I A : Type*} [CylindricQuasiImplicationAlgebra I A]
    {i : I} {x y : NonzeroElem A} :
    macLarenRel i x y ↔ qImp y.1 (cylDia i x.1) = (1 : A) := Iff.rfl

/-- The `(i, k)`-th MacLaren diagonal subset `Δ^M_{i,k} = ψ(d_{i,k}) ⊆ NonzeroElem A`. -/
@[expose]
def macLarenDiag {I A : Type*} [CylindricQuasiImplicationAlgebra I A] (i k : I) :
    Set (NonzeroElem A) :=
  psi (diagQ i k)

/-- Definitional expansion of `macLarenDiag`. -/
theorem macLarenDiag_def {I A : Type*} [CylindricQuasiImplicationAlgebra I A] (i k : I) :
    macLarenDiag (A := A) i k = psi (diagQ i k) := rfl

/-- Membership in `macLarenDiag i k` unfolds to `x · d_{i,k} = 1`. -/
@[simp, grind =]
theorem mem_macLarenDiag_iff {I A : Type*} [CylindricQuasiImplicationAlgebra I A]
    {i k : I} {x : NonzeroElem A} :
    x ∈ macLarenDiag (A := A) i k ↔ qImp x.1 (diagQ i k) = (1 : A) := Iff.rfl

/-! ### Polar and Principal-Embedding Lemmas -/

/-- Orthogonal polar of the `R^M_i`-image of a singleton `{x}`:
`R^M_i[{x}]^⊥ = {y ∈ A \ {0} | y · (◇_i x · 0) = 1}` (`\label{mof lemma1}`, part 1). -/
theorem macLaren_polar_rel_singleton {I A : Type*} [CylindricQuasiImplicationAlgebra I A]
    (i : I) (x : NonzeroElem A) :
    (macLarenOrthoframe A).orthoSet {w : NonzeroElem A | macLarenRel i x w} =
      {y : NonzeroElem A | qImp y.1 (qImp (cylDia i x.1) (0 : A)) = (1 : A)} := by
  ext y
  simp only [Orthoframe.mem_orthoSet_iff, Set.mem_ofPred_eq, macLarenRel_iff,
    mem_macLarenOrthoframe_ortho]
  constructor
  · intro hy
    exact hy ⟨cylDia i x.1, cylDia_ne_zero i x.2⟩ (qImp_self _)
  · intro hy z hz
    have hcomp : qImp (qImp (cylDia i x.1) (0 : A)) (qImp z.1 (0 : A)) = (1 : A) :=
      qCompl_anti hz
    exact qLe_iff_qImp_eq_one.mp
      (qLe_trans (qLe_iff_qImp_eq_one.mpr hy) (qLe_iff_qImp_eq_one.mpr hcomp))

/-- Every `z ∈ R^M_i[R^M_i[{x}]^⊥]` satisfies `z · ◇_i(◇_i x · 0) = 1`
(`\label{mof lemma1}`, part 2). -/
theorem macLaren_mem_rel_polar_rel_singleton {I A : Type*} [CylindricQuasiImplicationAlgebra I A]
    (i : I) (x : NonzeroElem A) {z : NonzeroElem A}
    (hz : ∃ y ∈ (macLarenOrthoframe A).orthoSet {w : NonzeroElem A | macLarenRel i x w},
      macLarenRel i y z) :
    qImp z.1 (cylDia i (qImp (cylDia i x.1) (0 : A))) = (1 : A) := by
  obtain ⟨y, hy, hyz⟩ := hz
  rw [macLaren_polar_rel_singleton] at hy
  simp only [Set.mem_ofPred_eq] at hy
  rw [macLarenRel_iff] at hyz
  have hmono : qImp (cylDia i y.1) (cylDia i (qImp (cylDia i x.1) (0 : A))) = (1 : A) :=
    cylDia_mono i hy
  exact qLe_iff_qImp_eq_one.mp
    (qLe_trans (qLe_iff_qImp_eq_one.mpr hyz) (qLe_iff_qImp_eq_one.mpr hmono))

/-- Intersection property `ψ(x) ∩ ψ(y) = ψ(((x · y) · (x · 0)) · 0)`
(`\label{mof lemma2}`, part 1). -/
theorem psi_inter {A : Type*} [BoundedQuasiImplicationAlgebra A] (x y : A) :
    psi x ∩ psi y = psi (qImp (qImp (qImp x y) (qImp x (0 : A))) (0 : A)) := by
  let L := BoundedQuasiImplicationAlgebra.toComplOrthomodularLattice A
  ext z
  simp only [Set.mem_inter_iff, mem_psi_iff, ← toComplOrthomodularLattice_le_iff_qImp_eq_one A,
    ← inf_eq_qImp_qImp_zero]
  exact (@le_inf_iff A L.toSemilatticeInf z.1 x y).symm

/-- Complement property `ψ(x · 0) = ψ(x)^⊥` (`\label{mof lemma2}`, part 2). -/
theorem psi_compl {A : Type*} [BoundedQuasiImplicationAlgebra A] (x : A) :
    psi (qImp x (0 : A)) = (macLarenOrthoframe A).orthoSet (psi x) := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_qImp, psi_one, psi_zero, Orthoframe.orthoSet_empty]
  · ext y
    simp only [mem_psi_iff, Orthoframe.mem_orthoSet_iff, mem_macLarenOrthoframe_ortho]
    constructor
    · intro hy z hz
      have hcomp : qImp (qImp x (0 : A)) (qImp z.1 (0 : A)) = (1 : A) := qCompl_anti hz
      exact qLe_iff_qImp_eq_one.mp
        (qLe_trans (qLe_iff_qImp_eq_one.mpr hy) (qLe_iff_qImp_eq_one.mpr hcomp))
    · intro hy
      exact hy ⟨x, hx⟩ (qImp_self x)

/-- Symmetry of MacLaren diagonals `Δ^M_{i,k} = Δ^M_{k,i}` (`\label{mof lemma2}`, part 3). -/
theorem macLarenDiag_symm {I A : Type*} [CylindricQuasiImplicationAlgebra I A] (i k : I) :
    macLarenDiag (A := A) i k = macLarenDiag k i := by
  simp only [macLarenDiag, diagQ_symm]

/-- Self-diagonal identity `Δ^M_{i,i} = A \ {0}` (`\label{mof lemma2}`, part 4). -/
theorem macLarenDiag_self {I A : Type*} [CylindricQuasiImplicationAlgebra I A] (i : I) :
    macLarenDiag (A := A) i i = Set.univ := by
  simp only [macLarenDiag, diagQ_self, psi_one]

/-! ### MacLaren Cylindric Orthoframe Construction -/

/-- The `I`-dimensional MacLaren cylindric orthoframe
`X^M_A = ⟨A \ {0}; ⊥^M_A, (R^M_i)_{i ∈ I}, (Δ^M_{i,k})_{i,k ∈ I}⟩` induced by an
`I`-dimensional cylindric quasi-implication algebra `A`. -/
@[expose]
def macLarenFrame (I A : Type*) [CylindricQuasiImplicationAlgebra I A] :
    CylindricOrthoframe I (NonzeroElem A) where
  toOrthoframe := macLarenOrthoframe A
  rel := macLarenRel
  diagSet := macLarenDiag
  rel_refl i x := by simp [macLarenRel_iff]
  rel_trans i x y z hxy hyz := by
    rw [macLarenRel_iff] at hxy hyz ⊢
    have hmono : qImp (cylDia i y.1) (cylDia i (cylDia i x.1)) = (1 : A) := cylDia_mono i hxy
    rw [cylDia_idem i x.1] at hmono
    exact qLe_iff_qImp_eq_one.mp
      (qLe_trans (qLe_iff_qImp_eq_one.mpr hyz) (qLe_iff_qImp_eq_one.mpr hmono))
  ortho_rel_closed i x y z hy hyz := by
    have h1 := macLaren_mem_rel_polar_rel_singleton i x ⟨y, hy, hyz⟩
    rw [cylDia_compl_cylDia i x.1] at h1
    rw [macLaren_polar_rel_singleton]
    exact h1
  rel_comm i k x z := by
    have hsub : ∀ (j l : I) (a c : NonzeroElem A),
        (∃ b : NonzeroElem A, macLarenRel j a b ∧ macLarenRel l b c) →
          ∃ b : NonzeroElem A, macLarenRel l a b ∧ macLarenRel j b c := by
      rintro j l a c ⟨b, hab, hbc⟩
      rw [macLarenRel_iff] at hab hbc
      have hmono : qImp (cylDia l b.1) (cylDia l (cylDia j a.1)) = (1 : A) := cylDia_mono l hab
      have hc1 : qImp c.1 (cylDia j (cylDia l a.1)) = (1 : A) := by
        rw [← cylDia_comm l j a.1]
        exact qLe_iff_qImp_eq_one.mp
          (qLe_trans (qLe_iff_qImp_eq_one.mpr hbc) (qLe_iff_qImp_eq_one.mpr hmono))
      refine ⟨⟨cylDia l a.1, cylDia_ne_zero l a.2⟩, ?_, ?_⟩
      · simp [macLarenRel_iff]
      · exact hc1
    exact ⟨hsub i k x z, hsub k i x z⟩
  diagSet_symm i k := macLarenDiag_symm i k
  orthoSet_orthoSet_diagSet i k := by
    rw [macLarenDiag_def, ← psi_compl (diagQ i k), ← psi_compl (qImp (diagQ i k) (0 : A)),
      qImp_zero_qImp_zero]
  diagSet_self i := macLarenDiag_self i
  relImage_diagSet_inter {i k l} hik hlk := by
    let m : A := qImp (qImp (qImp (diagQ i k) (diagQ k l)) (qImp (diagQ i k) (0 : A))) (0 : A)
    have hinter : macLarenDiag (A := A) i k ∩ macLarenDiag k l = psi m :=
      psi_inter (diagQ i k) (diagQ k l)
    rw [hinter]
    ext y
    simp only [Set.mem_ofPred_eq, mem_psi_iff, macLarenRel_iff]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hmono : qImp (cylDia k x.1) (cylDia k m) = (1 : A) := cylDia_mono k hx
      rw [cylDia_diagQ_inf hik hlk] at hmono
      exact qLe_iff_qImp_eq_one.mp
        (qLe_trans (qLe_iff_qImp_eq_one.mpr hxy) (qLe_iff_qImp_eq_one.mpr hmono))
    · intro hy
      have hy' : qImp y.1 (cylDia k m) = (1 : A) := by
        rwa [cylDia_diagQ_inf hik hlk]
      have hm : m ≠ 0 := by
        intro hm0
        have hcm : cylDia k m = (0 : A) := by
          rw [hm0, cylDia_zero]
        have hy0 : qImp y.1 (0 : A) = (1 : A) := by
          rwa [hcm] at hy'
        exact y.2 (qLe_antisymm
          (qLe_iff_qImp_eq_one.mpr hy0)
          (qLe_iff_qImp_eq_one.mpr (zero_qImp y.1)))
      exact ⟨⟨m, hm⟩, qImp_self m, hy'⟩

/-- The underlying orthoframe of `macLarenFrame I A` is `macLarenOrthoframe A`. -/
@[simp]
theorem macLarenFrame_toOrthoframe (I A : Type*) [CylindricQuasiImplicationAlgebra I A] :
    (macLarenFrame I A).toOrthoframe = macLarenOrthoframe A := rfl

/-- The `i`-th accessibility relation of `macLarenFrame I A` is `macLarenRel i`. -/
@[simp]
theorem macLarenFrame_rel (I A : Type*) [CylindricQuasiImplicationAlgebra I A] (i : I) :
    (macLarenFrame I A).rel i = macLarenRel i := rfl

/-- The `(i, k)`-th diagonal set of `macLarenFrame I A` is `macLarenDiag i k`. -/
@[simp]
theorem macLarenFrame_diagSet (I A : Type*) [CylindricQuasiImplicationAlgebra I A] (i k : I) :
    (macLarenFrame I A).diagSet i k = macLarenDiag i k := rfl

/-- Joint satisfiability witness: `macLarenFrame (Fin 2) Bool` constructs a nonempty
2-dimensional cylindric orthoframe on `NonzeroElem Bool` from a concrete 2-dimensional cylindric
quasi-implication algebra. -/
theorem exists_nontrivial_macLarenFrame :
    ∃ (inst : CylindricQuasiImplicationAlgebra (Fin 2) Bool),
      Nonempty (NonzeroElem Bool) ∧
        (@macLarenFrame (Fin 2) Bool inst).diagSet 0 1 = Set.univ := by
  let inst : CylindricQuasiImplicationAlgebra (Fin 2) Bool :=
    { toBoundedQuasiImplicationAlgebra := inferInstance
      cylDia := fun _ x ↦ x
      diagQ := fun _ _ ↦ 1
      qImp_cylDia_cylDia := fun _ x ↦ qImp_self x
      qImp_self_cylDia := fun _ x ↦ qImp_self x
      cylDia_compl_cylDia := fun _ _ ↦ rfl
      cylDia_zero := fun _ ↦ rfl
      cylDia_sup_formula := fun _ _ _ ↦ rfl
      cylDia_comm := fun _ _ _ ↦ rfl
      diagQ_symm := fun _ _ ↦ rfl
      diagQ_self := fun _ ↦ rfl
      cylDia_diagQ_inf := fun _ _ ↦ by
        change qImp (qImp (qImp (1 : Bool) 1) (qImp 1 0)) 0 = 1
        decide }
  refine ⟨inst, ⟨⟨true, by decide⟩⟩, ?_⟩
  exact @macLarenDiag_self (Fin 2) Bool inst 0

end Papers.arxiv_2511_16968
