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

public import PaperLib.Logic.NonClassical.QuantumMonadicAlgebra
public import PaperLib.Order.Lattice.Orthoframe
public import PaperLib.Topology.Spectral.QuantifierAlgebra

/-!
# Orthoframes, Monadic Orthoframes, and Cylindric Orthoframes

This module formalizes the relational frame structures of Section 4 of Joseph McDonald,
*"Cylindric quasi-implication algebras"* (`arXiv:2511.16968` v1), building on the canonical
orthoframe and monadic orthoframe carriers in `PaperLib`:

- Reuses `Ortholattice.Orthoframe` from `PaperLib.Order.Lattice.Orthoframe`;
- Reuses `QuantumLogic.MonadicOrthoframe` from
  `PaperLib.Logic.NonClassical.QuantumMonadicAlgebra` and recalls
  `monadicOrthoframe_relImage_orthoSet_singleton_eq` (`R[R[{x}]^⊥] = R[{x}]^⊥`, Remark at
  `main.tex` line 341);
- Defines `CylindricOrthoframe` (`\label{col}`, Definition 4.3), its coordinate projections
  `CylindricOrthoframe.toMonadicOrthoframe` to `QuantumLogic.MonadicOrthoframe`, forward
  relational image API (`CylindricOrthoframe.relImage`), and concrete nontrivial frame witnesses
  on `Bool` and `I → Bool`.
-/

public section

namespace Papers.arxiv_2511_16968

open Ortholattice QuantumLogic

/-! ### Monadic Orthoframe Remark -/

/-- In any monadic orthoframe `F`, reflexivity of `R` strengthens `R[R[{x}]^⊥] ⊆ R[{x}]^⊥` to the
equality `R[R[{x}]^⊥] = R[{x}]^⊥`. -/
theorem monadicOrthoframe_relImage_orthoSet_singleton_eq {X : Type*}
    (F : QuantumLogic.MonadicOrthoframe X) (x : X) :
    F.relImage (F.toOrthoframe.orthoSet {w : X | F.rel x w}) =
      F.toOrthoframe.orthoSet {w : X | F.rel x w} :=
  F.relImage_orthoSet_singleton_eq x

/-! ### I-Dimensional Cylindric Orthoframes -/

/-- An *I-dimensional cylindric orthoframe* is an orthoframe `⟨X, ⊥⟩` equipped with an `I`-indexed
family of commuting monadic accessibility relations `rel i` and diagonal sets `diagSet i k`
satisfying symmetry, biorthogonal closure, reflexivity `Δ_{i,i} = X`, and the cylindric triangle
law `R_k[Δ_{i,k} ∩ Δ_{k,l}] = Δ_{i,l}` for `i, l ≠ k`. -/
structure CylindricOrthoframe (I X : Type*) extends Ortholattice.Orthoframe X where
  /-- The `i`-th cylindrification relation `R_i` on `X`. -/
  rel : I → X → X → Prop
  /-- The diagonal subset `Δ_{i,k} ⊆ X`. -/
  diagSet : I → I → Set X
  /-- Reflexivity of `R_i`. -/
  rel_refl (i : I) (x : X) : rel i x x
  /-- Transitivity of `R_i`. -/
  rel_trans (i : I) ⦃x y z : X⦄ : rel i x y → rel i y z → rel i x z
  /-- Monadic orthopolar saturation `R_i[R_i[{x}]^⊥] ⊆ R_i[{x}]^⊥` for every `i ∈ I` and `x ∈ X`. -/
  ortho_rel_closed (i : I) ⦃x y z : X⦄ :
    y ∈ toOrthoframe.orthoSet {w : X | rel i x w} → rel i y z →
      z ∈ toOrthoframe.orthoSet {w : X | rel i x w}
  /-- Relational commutativity `R_i ○ R_k = R_k ○ R_i`. -/
  rel_comm (i k : I) (x z : X) :
    (∃ y : X, rel i x y ∧ rel k y z) ↔ (∃ y : X, rel k x y ∧ rel i y z)
  /-- Symmetry of diagonal sets `Δ_{i,k} = Δ_{k,i}`. -/
  diagSet_symm (i k : I) : diagSet i k = diagSet k i
  /-- Biorthogonal closure of diagonal sets `Δ_{i,k}^{⊥⊥} = Δ_{i,k}`. -/
  orthoSet_orthoSet_diagSet (i k : I) :
    toOrthoframe.orthoSet (toOrthoframe.orthoSet (diagSet i k)) = diagSet i k
  /-- Reflexive diagonal axiom `Δ_{i,i} = X`. -/
  diagSet_self (i : I) : diagSet i i = Set.univ
  /-- Cylindric diagonal composition law `R_k[Δ_{i,k} ∩ Δ_{k,l}] = Δ_{i,l}` for `i, l ≠ k`. -/
  relImage_diagSet_inter {i k l : I} (hik : i ≠ k) (hlk : l ≠ k) :
    {y : X | ∃ x ∈ diagSet i k ∩ diagSet k l, rel k x y} = diagSet i l

/-- Extensionality for cylindric orthoframes: two cylindric orthoframes on `(I, X)` are equal iff
their orthogonality relations, cylindrification relations, and diagonal sets coincide. -/
@[ext]
theorem CylindricOrthoframe.ext {I X : Type*} {F G : CylindricOrthoframe I X}
    (horth : F.ortho = G.ortho) (hrel : F.rel = G.rel) (hdiag : F.diagSet = G.diagSet) :
    F = G := by
  cases F
  cases G
  simp only [CylindricOrthoframe.mk.injEq]
  exact ⟨Ortholattice.Orthoframe.ext horth, hrel, hdiag⟩

section CylindricOrthoframeAPI

variable {I X : Type*}

/-- Every coordinate `i : I` of an `I`-dimensional cylindric orthoframe induces a monadic
orthoframe `⟨X, ⊥, R_i⟩`. -/
@[expose]
def CylindricOrthoframe.toMonadicOrthoframe (F : CylindricOrthoframe I X) (i : I) :
    QuantumLogic.MonadicOrthoframe X where
  toOrthoframe := F.toOrthoframe
  rel := F.rel i
  rel_refl := F.rel_refl i
  rel_trans := F.rel_trans i
  ortho_rel_closed := F.ortho_rel_closed i

/-- The underlying orthoframe of `F.toMonadicOrthoframe i` is `F.toOrthoframe`. -/
@[simp]
theorem CylindricOrthoframe.toMonadicOrthoframe_toOrthoframe (F : CylindricOrthoframe I X)
    (i : I) : (F.toMonadicOrthoframe i).toOrthoframe = F.toOrthoframe := rfl

/-- The accessibility relation of `F.toMonadicOrthoframe i` is `F.rel i`. -/
@[simp]
theorem CylindricOrthoframe.toMonadicOrthoframe_rel (F : CylindricOrthoframe I X) (i : I) :
    (F.toMonadicOrthoframe i).rel = F.rel i := rfl

/-- Relational forward image `R_i[U] = {y ∈ X | ∃ x ∈ U, R_i x y}` under the `i`-th accessibility
relation of a cylindric orthoframe. -/
@[expose]
def CylindricOrthoframe.relImage (F : CylindricOrthoframe I X) (i : I) (U : Set X) : Set X :=
  {y : X | ∃ x ∈ U, F.rel i x y}

/-- Definitional expansion of `CylindricOrthoframe.relImage`. -/
theorem CylindricOrthoframe.relImage_def (F : CylindricOrthoframe I X) (i : I) (U : Set X) :
    F.relImage i U = {y : X | ∃ x ∈ U, F.rel i x y} := rfl

/-- Membership characterization for `CylindricOrthoframe.relImage`. -/
@[simp, grind =]
theorem CylindricOrthoframe.mem_relImage_iff {F : CylindricOrthoframe I X} {i : I}
    {U : Set X} {y : X} :
    y ∈ F.relImage i U ↔ ∃ x ∈ U, F.rel i x y := Iff.rfl

/-- `F.relImage i U` coincides with `(F.toMonadicOrthoframe i).relImage U`. -/
theorem CylindricOrthoframe.relImage_eq_toMonadicOrthoframe_relImage
    (F : CylindricOrthoframe I X) (i : I) (U : Set X) :
    F.relImage i U = (F.toMonadicOrthoframe i).relImage U := rfl

/-- Exact equality `R_i[R_i[{x}]^⊥] = R_i[{x}]^⊥` in each coordinate of a cylindric orthoframe. -/
theorem CylindricOrthoframe.relImage_orthoSet_singleton_eq (F : CylindricOrthoframe I X)
    (i : I) (x : X) :
    F.relImage i (F.toOrthoframe.orthoSet {w : X | F.rel i x w}) =
      F.toOrthoframe.orthoSet {w : X | F.rel i x w} :=
  (F.toMonadicOrthoframe i).relImage_orthoSet_singleton_eq x

/-- Forward relational images along `R_i` and `R_k` commute on every subset `U ⊆ X`. -/
theorem CylindricOrthoframe.relImage_comm (F : CylindricOrthoframe I X) (i k : I) (U : Set X) :
    F.relImage i (F.relImage k U) = F.relImage k (F.relImage i U) := by
  ext z
  simp only [CylindricOrthoframe.mem_relImage_iff]
  constructor
  · rintro ⟨y, ⟨x, hx, hkx⟩, hiy⟩
    obtain ⟨w, hiw, hkw⟩ := (F.rel_comm k i x z).mp ⟨y, hkx, hiy⟩
    exact ⟨w, ⟨x, hx, hiw⟩, hkw⟩
  · rintro ⟨y, ⟨x, hx, hix⟩, hky⟩
    obtain ⟨w, hkw, hiw⟩ := (F.rel_comm i k x z).mp ⟨y, hix, hky⟩
    exact ⟨w, ⟨x, hx, hkw⟩, hiw⟩

/-- Idempotence of `F.relImage i` in any coordinate `i : I` of a cylindric orthoframe. -/
@[simp, grind =]
theorem CylindricOrthoframe.relImage_idem (F : CylindricOrthoframe I X) (i : I) (U : Set X) :
    F.relImage i (F.relImage i U) = F.relImage i U :=
  (F.toMonadicOrthoframe i).relImage_relImage U

end CylindricOrthoframeAPI

/-! ### Concrete Nontrivial Frame Witnesses -/

/-- Nontrivial two-element monadic orthoframe on `Bool` extending
`Ortholattice.Orthoframe.discrete Bool` with universal accessibility relation. -/
def boolMonadicOrthoframe : QuantumLogic.MonadicOrthoframe Bool where
  toOrthoframe := Ortholattice.Orthoframe.discrete Bool
  rel _ _ := True
  rel_refl _ := trivial
  rel_trans _ _ _ _ _ := trivial
  ortho_rel_closed {x y _} hy _ := by
    have huniv : {w : Bool | True} = Set.univ := Set.ofPred_true
    rw [huniv, Ortholattice.Orthoframe.discrete_orthoSet, Set.compl_univ] at hy
    exact False.elim hy

/-- The functional `I`-dimensional cylindric orthoframe on valuations `I → Bool`, where distinct
valuations are orthogonal, `rel i u v` holds iff `u` and `v` agree off `i`, and
`Δ_{i,k} = {u | u i = u k}`. -/
def functionalCylindricOrthoframe (I : Type*) : CylindricOrthoframe I (I → Bool) where
  toOrthoframe := Ortholattice.Orthoframe.discrete (I → Bool)
  rel i u v := ∀ j : I, j ≠ i → u j = v j
  diagSet i k := {u : I → Bool | u i = u k}
  rel_refl _ _ _ _ := rfl
  rel_trans _ _ _ _ huv hvw j hj := (huv j hj).trans (hvw j hj)
  ortho_rel_closed {i x y z} hy hyz := by
    simp only [Ortholattice.Orthoframe.discrete_orthoSet, Set.mem_compl_iff, Set.mem_ofPred_eq,
      not_forall] at hy ⊢
    obtain ⟨j, hji, hxj⟩ := hy
    exact ⟨j, hji, fun hxz ↦ hxj (hxz.trans (hyz j hji).symm)⟩
  rel_comm i k u v := by
    classical
    by_cases hik : i = k
    · subst hik; rfl
    · constructor
      · rintro ⟨w, huw, hwv⟩
        refine ⟨fun j ↦ if j = k then v k else u j, fun j hjk ↦ ?_, fun j hji ↦ ?_⟩
        · simp [hjk]
        · by_cases hjk : j = k
          · simp [hjk]
          · simp [hjk, huw j hji, hwv j hjk]
      · rintro ⟨w, huw, hwv⟩
        refine ⟨fun j ↦ if j = i then v i else u j, fun j hji ↦ ?_, fun j hjk ↦ ?_⟩
        · simp [hji]
        · by_cases hji : j = i
          · simp [hji]
          · simp [hji, huw j hjk, hwv j hji]
  diagSet_symm i k := by
    ext u
    simp [eq_comm]
  orthoSet_orthoSet_diagSet i k := by
    simp
  diagSet_self i := by
    ext u
    simp
  relImage_diagSet_inter {i k l} hik hlk := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨u, ⟨huik, hukl⟩, huv⟩
      exact (huv i hik).symm.trans ((huik.trans hukl).trans (huv l hlk))
    · intro hvil
      classical
      refine ⟨Function.update v k (v i), ⟨?_, ?_⟩, fun j hjk ↦ ?_⟩
      · simp [hik]
      · simp [hlk, hvil]
      · simp [hjk]

/-- Joint satisfiability witness: `functionalCylindricOrthoframe (Fin 2)` is a nontrivial
2-dimensional cylindric orthoframe whose diagonal `Δ_{0,1}` is nonempty and proper. -/
theorem exists_nontrivial_cylindricOrthoframe :
    ∃ F : CylindricOrthoframe (Fin 2) (Fin 2 → Bool),
      Nontrivial (Fin 2 → Bool) ∧ F.diagSet 0 1 ≠ Set.univ ∧ F.diagSet 0 1 ≠ ∅ := by
  refine ⟨functionalCylindricOrthoframe (Fin 2), inferInstance, ?_, ?_⟩
  · intro huniv
    have hmem : (fun i : Fin 2 ↦ decide (i = 0)) ∈
        (functionalCylindricOrthoframe (Fin 2)).diagSet 0 1 := by
      rw [huniv]
      exact Set.mem_univ _
    simp [functionalCylindricOrthoframe] at hmem
  · intro hemp
    have hmem : (fun _ : Fin 2 ↦ false) ∈
        (functionalCylindricOrthoframe (Fin 2)).diagSet 0 1 := by
      simp [functionalCylindricOrthoframe]
    rw [hemp] at hmem
    exact Set.notMem_empty _ hmem

end Papers.arxiv_2511_16968
