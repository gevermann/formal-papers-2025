module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Mata, "Infinite convex geometries with
   lower semi-modularity and join semi-distributivity", arXiv:2508.15511,
   https://arxiv.org/abs/2508.15511. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Algebra.Lattice
public import Papers.arxiv_2508_15511.ConvexGeometry
public import Papers.arxiv_2508_15511.ModelTheory
public import Papers.arxiv_2508_15511.ChainConstruction

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Non-Elementary Equivalence, Atomic Diagrams, and Tarski–Vaught Failure

Formalizes Section 6 of Adam Mata, *"Infinite convex geometries with lower semi-modularity and join
semi-distributivity"* (`arXiv:2508.15511`), inside `namespace Papers.arxiv_2508_15511` using
standard Lean axioms.

## Main declarations

- `atLeastCardSentence`, `realize_atLeastCardSentence_iff`,
  `card_eq_of_elementarilyEquivalent_finite`, `latticeDiagramSentence`,
  `realize_latticeDiagramSentence_self`, `nonempty_latticeEquiv_of_realize_latticeDiagramSentence`,
  `finite_lattice_elementarilyEquivalent_iff_nonempty_equiv`: cardinality and isomorphism invariants
  of elementary equivalence for finite structures.
- `strictMono_card_closedSet_exampleChainFamily`, `not_elementarilyEquivalent_exampleChainFamily`,
  `not_elementarilyEquivalent_exampleG1_exampleG2`: strict cardinality growth and pairwise
  non-elementary equivalence along `exampleChainFamily`.
- `gtFormula`, `realize_gtFormula_iff`, `atomicDiagramFormula`, `realize_atomicDiagramFormula_iff`,
  `realize_atomicDiagramFormula_substructure`, `tvFailureFormula`, `tvFailureExFormula`,
  `realize_tvFailureFormula_iff`, `realize_tvFailureExFormula_iff`: strict-order, atomic diagram,
  and Tarski–Vaught witness formulas.
- `fin2ChainOrders`, `fin2ChainGeom`, `mem_fin2ChainGeom_iff`, `fin2ChainSublattice`,
  `fin2ChainSublattice_lt_top`, `fin2ChainSublattice_not_exists_gt`: erratum counterexample showing
  a proper finite convex-geometry sublattice can contain `⊤`.
- `realize_tvFailureExFormula_and_not_in_substructure`, `not_isElementary_of_exists_gt`,
  `not_isElementary_range_extUnreversedEmbedding`, `not_isElementary_range_exampleChainEmb`,
  `not_isElementary_exampleChainSubstructure`, `not_isElementary_of_ssubset_finite`: repaired and
  unconditional Tarski–Vaught refutations.

## Source correspondence

In `Infinite-convex-geometries-with-lower-semi-modularity-and-join-semi-distributivity.tex`
(`arXiv:2508.15511`), Section 6 (`Not all convex geometries are elementary equivalent`,
lines 348–396):
- Lines 348–351: `not_elementarilyEquivalent_exampleChainFamily`,
  `not_elementarilyEquivalent_exampleG1_exampleG2`.
- Lines 367–381: `gtFormula`, `atomicDiagramFormula`, `tvFailureFormula`, `tvFailureExFormula`.
- Lines 383–396: `not_isElementary_of_exists_gt`, `not_isElementary_range_extUnreversedEmbedding`,
  `not_isElementary_range_exampleChainEmb`, `not_isElementary_exampleChainSubstructure`,
  `not_isElementary_of_ssubset_finite`.

## Formalization Notes

- **Section 6, upper-bound existential witness (`arXiv:2508.15511`, lines 383–395)**:
  Assuming only that a finite convex geometry $\mathcal{G}$ is a proper sublattice of a finite
  convex geometry $\mathcal{H}$, the text claims there exists $h \in H$ satisfying $h > g$ for all
  $g \in G$, so $\psi(v_g : g \in G)$ holds in $\mathcal{H}$. This fails whenever
  $\top_{\mathcal{H}} \in \mathcal{G}$: for `fin2ChainGeom.ClosedSet` on `Fin 2`,
  `fin2ChainSublattice` (`{⊥, ⊤}`) is a proper sublattice yet admits no strict upper bound and
  falsifies `tvFailureExFormula fin2ChainSublattice` (`fin2ChainSublattice_not_exists_gt`).
  Assuming `∃ h : H, ∀ g : G, (g : H) < h` repairs the $\psi$-based proof
  (`not_isElementary_of_exists_gt`, applying to `exampleChainEmb` and `exampleChainSubstructure`),
  while $\bigwedge_{g \in N} \neg (x = v_g)$ gives `not_isElementary_of_ssubset_finite`.
-/

public section

universe u v w₁ w₂

namespace Papers.arxiv_2508_15511

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-! ### 1. Finite Structures: Cardinality, Isomorphism, and Elementary Equivalence -/

section FiniteStructures

private lemma realize_iterEx_iff {L : Language.{u, v}} {α M : Type*} [L.Structure M]
    {k m : ℕ} (φ : L.BoundedFormula α (k + m)) (v : α → M) (xs : Fin k → M) :
    (iterEx m φ).Realize v xs ↔ ∃ ys : Fin m → M, φ.Realize v (Fin.append xs ys) := by
  induction m generalizing k with
  | zero =>
    rw [iterEx_zero]
    have h0 : Fin.append xs (Fin.elim0 : Fin 0 → M) = xs := by rw [Fin.append_elim0]; rfl
    exact ⟨fun h ↦ ⟨Fin.elim0, by rwa [h0]⟩, fun ⟨ys, h⟩ ↦ by
      rwa [Subsingleton.elim ys Fin.elim0, h0] at h⟩
  | succ m ih =>
    rw [iterEx_succ, ih φ.ex]
    constructor
    · rintro ⟨ys, hys⟩
      rw [BoundedFormula.realize_ex] at hys
      obtain ⟨y, hy⟩ := hys
      exact ⟨Fin.snoc ys y, by rwa [Fin.append_snoc]⟩
    · rintro ⟨ys, hys⟩
      refine ⟨Fin.init ys, BoundedFormula.realize_ex.mpr ⟨ys (Fin.last m), ?_⟩⟩
      rwa [← Fin.append_snoc, Fin.snoc_init_self]

private lemma realize_iterEx_zero_iff {L : Language.{u, v}} {α M : Type*} [L.Structure M]
    {m : ℕ} (φ : L.BoundedFormula α (0 + m)) (v : α → M) :
    (iterEx m φ).Realize v default ↔ ∃ ys : Fin (0 + m) → M, φ.Realize v ys := by
  have happ (ys : Fin m → M) :
      Fin.append (default : Fin 0 → M) ys = ys ∘ Fin.cast (Nat.zero_add m) := by
    ext i
    have hi : i = Fin.natAdd 0 (i.cast (Nat.zero_add m)) := Fin.ext (by simp)
    conv_lhs => rw [hi, Fin.append_right]
    rfl
  rw [realize_iterEx_iff]
  constructor
  · rintro ⟨ys, hys⟩; exact ⟨ys ∘ Fin.cast (Nat.zero_add m), by rwa [happ] at hys⟩
  · rintro ⟨ys, hys⟩
    refine ⟨ys ∘ Fin.cast (Nat.zero_add m).symm, ?_⟩
    rw [happ]; convert hys using 2; ext i; simp

/-- First-order `L`-sentence asserting that a structure has at least `n` pairwise distinct
elements. -/
noncomputable def atLeastCardSentence (L : Language.{u, v}) (n : ℕ) : L.Sentence :=
  iterEx n <| BoundedFormula.iInf fun p : {p : Fin (0 + n) × Fin (0 + n) // p.1 < p.2} ↦
    ∼((&p.1.1 : L.Term (Empty ⊕ Fin (0 + n))) =' &p.1.2)

/-- Definitional equality for `atLeastCardSentence`. -/
theorem atLeastCardSentence_def (L : Language.{u, v}) (n : ℕ) :
    atLeastCardSentence L n =
      iterEx n (BoundedFormula.iInf fun p : {p : Fin (0 + n) × Fin (0 + n) // p.1 < p.2} ↦
        ∼((&p.1.1 : L.Term (Empty ⊕ Fin (0 + n))) =' &p.1.2)) := by
  rfl

/-- A finite `L`-structure `M` satisfies `atLeastCardSentence L n` if and only if
`n ≤ Fintype.card M`. -/
@[simp, grind =]
theorem realize_atLeastCardSentence_iff {L : Language.{u, v}} {M : Type*} [L.Structure M]
    [Fintype M] (n : ℕ) : M ⊨ atLeastCardSentence L n ↔ n ≤ Fintype.card M := by
  rw [atLeastCardSentence_def, Sentence.Realize, Formula.Realize, realize_iterEx_zero_iff]
  simp only [BoundedFormula.realize_iInf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Subtype.forall, Prod.forall]
  constructor
  · rintro ⟨ys, hys⟩
    have hinj : Function.Injective ys := fun i j hij ↦ by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hys i j h hij
      · exact hys j i h hij.symm
    simpa using Fintype.card_le_of_injective ys hinj
  · intro hn
    let e := Fintype.equivFin M
    refine ⟨fun i ↦ e.symm (Fin.castLE (by omega) i), fun i j hij hEq ↦ ?_⟩
    exact hij.ne (Fin.ext (congrArg Fin.val (Fin.castLE_injective (by omega)
      (e.symm.injective hEq))))

/-- Elementarily equivalent finite `L`-structures have identical cardinalities. -/
theorem card_eq_of_elementarilyEquivalent_finite {L : Language.{u, v}} {M : Type w₁}
    {N : Type w₂} [L.Structure M] [L.Structure N] [Fintype M] [Fintype N]
    (hEq : M ≅[L] N) : Fintype.card M = Fintype.card N :=
  le_antisymm
    ((realize_atLeastCardSentence_iff (L := L) (M := N) (Fintype.card M)).mp
      ((hEq.realize_sentence (atLeastCardSentence L (Fintype.card M))).mp
        ((realize_atLeastCardSentence_iff (L := L) (M := M) (Fintype.card M)).mpr le_rfl)))
    ((realize_atLeastCardSentence_iff (L := L) (M := M) (Fintype.card N)).mp
      ((hEq.realize_sentence (atLeastCardSentence L (Fintype.card N))).mpr
        ((realize_atLeastCardSentence_iff (L := L) (M := N) (Fintype.card N)).mpr le_rfl)))

private lemma realize_lattice_term_sup {α M : Type*} [Language.lattice.Structure M]
    (t₁ t₂ : Language.lattice.Term α) (v : α → M) :
    (t₁ ⊔ t₂).realize v = funMap FirstOrder.Lattice.supFunc ![t₁.realize v, t₂.realize v] := by
  rw [FirstOrder.Lattice.sup_def, Functions.apply₂, Term.realize_func]
  congr 1; funext i; fin_cases i <;> rfl

private lemma realize_lattice_term_inf {α M : Type*} [Language.lattice.Structure M]
    (t₁ t₂ : Language.lattice.Term α) (v : α → M) :
    (t₁ ⊓ t₂).realize v = funMap FirstOrder.Lattice.infFunc ![t₁.realize v, t₂.realize v] := by
  rw [FirstOrder.Lattice.inf_def, Functions.apply₂, Term.realize_func]
  congr 1; funext i; fin_cases i <;> rfl

/-- First-order `Language.lattice`-sentence encoding the complete element-distinctness and
`(sup, inf)` multiplication table of a finite `Language.lattice`-structure `M`. -/
noncomputable def latticeDiagramSentence (M : Type*) [Fintype M]
    [Language.lattice.Structure M] : Language.lattice.Sentence :=
  let e : M ≃ Fin (0 + Fintype.card M) :=
    (Fintype.equivFin M).trans (finCongr (Nat.zero_add (Fintype.card M)).symm)
  iterEx (Fintype.card M) <|
    (BoundedFormula.iInf fun p :
        {p : Fin (0 + Fintype.card M) × Fin (0 + Fintype.card M) // p.1 < p.2} ↦
      ∼((&p.1.1 : Language.lattice.Term (Empty ⊕ Fin (0 + Fintype.card M))) =' &p.1.2)) ⊓
    (BoundedFormula.iInf fun p : Fin (0 + Fintype.card M) × Fin (0 + Fintype.card M) ↦
      (((&p.1 ⊔ &p.2 : Language.lattice.Term (Empty ⊕ Fin (0 + Fintype.card M)))) ='
        &(e (funMap FirstOrder.Lattice.supFunc ![e.symm p.1, e.symm p.2])))) ⊓
    (BoundedFormula.iInf fun p : Fin (0 + Fintype.card M) × Fin (0 + Fintype.card M) ↦
      (((&p.1 ⊓ &p.2 : Language.lattice.Term (Empty ⊕ Fin (0 + Fintype.card M)))) ='
        &(e (funMap FirstOrder.Lattice.infFunc ![e.symm p.1, e.symm p.2]))))

/-- Definitional equality for `latticeDiagramSentence`. -/
theorem latticeDiagramSentence_def (M : Type*) [Fintype M] [Language.lattice.Structure M] :
    latticeDiagramSentence M =
      let e : M ≃ Fin (0 + Fintype.card M) :=
        (Fintype.equivFin M).trans (finCongr (Nat.zero_add (Fintype.card M)).symm)
      iterEx (Fintype.card M)
        ((BoundedFormula.iInf fun p :
            {p : Fin (0 + Fintype.card M) × Fin (0 + Fintype.card M) // p.1 < p.2} ↦
          ∼((&p.1.1 : Language.lattice.Term (Empty ⊕ Fin (0 + Fintype.card M))) =' &p.1.2)) ⊓
        (BoundedFormula.iInf fun p : Fin (0 + Fintype.card M) × Fin (0 + Fintype.card M) ↦
          (((&p.1 ⊔ &p.2 : Language.lattice.Term (Empty ⊕ Fin (0 + Fintype.card M)))) ='
            &(e (funMap FirstOrder.Lattice.supFunc ![e.symm p.1, e.symm p.2])))) ⊓
        (BoundedFormula.iInf fun p : Fin (0 + Fintype.card M) × Fin (0 + Fintype.card M) ↦
          (((&p.1 ⊓ &p.2 : Language.lattice.Term (Empty ⊕ Fin (0 + Fintype.card M)))) ='
            &(e (funMap FirstOrder.Lattice.infFunc ![e.symm p.1, e.symm p.2]))))) := by
  rfl

private lemma realize_latticeDiagramSentence_iff {M : Type w₁} {N : Type w₂} [Fintype M]
    [Language.lattice.Structure M] [Language.lattice.Structure N] :
    N ⊨ latticeDiagramSentence M ↔
      let e : M ≃ Fin (0 + Fintype.card M) :=
        (Fintype.equivFin M).trans (finCongr (Nat.zero_add (Fintype.card M)).symm)
      ∃ ys : Fin (0 + Fintype.card M) → N,
        (∀ i j : Fin (0 + Fintype.card M), i < j → ys i ≠ ys j) ∧
        (∀ a b : M, funMap FirstOrder.Lattice.supFunc ![ys (e a), ys (e b)] =
          ys (e (funMap FirstOrder.Lattice.supFunc ![a, b]))) ∧
        (∀ a b : M, funMap FirstOrder.Lattice.infFunc ![ys (e a), ys (e b)] =
          ys (e (funMap FirstOrder.Lattice.infFunc ![a, b]))) := by
  rw [latticeDiagramSentence_def, Sentence.Realize, Formula.Realize, realize_iterEx_zero_iff]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_iInf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, realize_lattice_term_sup, realize_lattice_term_inf,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Subtype.forall, Prod.forall, and_assoc]
  let e : M ≃ Fin (0 + Fintype.card M) :=
    (Fintype.equivFin M).trans (finCongr (Nat.zero_add (Fintype.card M)).symm)
  refine exists_congr fun ys ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨hs, hi⟩
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
    · have h := hs (e a) (e b); dsimp only [e] at h
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    · have h := hi (e a) (e b); dsimp only [e] at h
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  · rintro ⟨hs, hi⟩
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have h := hs (e.symm i) (e.symm j); dsimp only [e] at h
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    · have h := hi (e.symm i) (e.symm j); dsimp only [e] at h
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h

/-- Every finite `Language.lattice`-structure models its own diagram sentence
`latticeDiagramSentence M`. -/
theorem realize_latticeDiagramSentence_self (M : Type*) [Fintype M]
    [Language.lattice.Structure M] : M ⊨ latticeDiagramSentence M := by
  rw [realize_latticeDiagramSentence_iff]
  dsimp only
  let e : M ≃ Fin (0 + Fintype.card M) :=
    (Fintype.equivFin M).trans (finCongr (Nat.zero_add (Fintype.card M)).symm)
  refine ⟨e.symm, fun _ _ hij h ↦ hij.ne (e.symm.injective h), fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
  · dsimp only [e]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · dsimp only [e]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Any finite `Language.lattice`-structure `N` of the same cardinality as `M` satisfying
`latticeDiagramSentence M` is `Language.lattice`-isomorphic to `M`. -/
theorem nonempty_latticeEquiv_of_realize_latticeDiagramSentence {M : Type w₁} {N : Type w₂}
    [Fintype M] [Fintype N] [Language.lattice.Structure M] [Language.lattice.Structure N]
    (hcard : Fintype.card M = Fintype.card N) (hmod : N ⊨ latticeDiagramSentence M) :
    Nonempty (M ≃[Language.lattice] N) := by
  rw [realize_latticeDiagramSentence_iff] at hmod
  obtain ⟨ys, hdist, hsup, hinf⟩ := hmod
  let e : M ≃ Fin (0 + Fintype.card M) :=
    (Fintype.equivFin M).trans (finCongr (Nat.zero_add (Fintype.card M)).symm)
  let g : M → N := ys ∘ e
  have hys_inj : Function.Injective ys := fun i j hij ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hdist i j h hij
    · exact hdist j i h hij.symm
  have hg_bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨hys_inj.comp e.injective, hcard⟩
  refine ⟨⟨Equiv.ofBijective g hg_bij, fun {k} f xs ↦ ?_, fun {_} r _ ↦ nomatch r⟩⟩
  cases f with
  | sup =>
    change g (funMap FirstOrder.Lattice.supFunc xs) =
      funMap FirstOrder.Lattice.supFunc (g ∘ xs)
    have hxs : xs = ![xs 0, xs 1] := funext fun i ↦ by fin_cases i <;> rfl
    have hcomp : g ∘ ![xs 0, xs 1] = ![g (xs 0), g (xs 1)] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [hxs, hcomp]
    exact (hsup (xs 0) (xs 1)).symm
  | inf =>
    change g (funMap FirstOrder.Lattice.infFunc xs) =
      funMap FirstOrder.Lattice.infFunc (g ∘ xs)
    have hxs : xs = ![xs 0, xs 1] := funext fun i ↦ by fin_cases i <;> rfl
    have hcomp : g ∘ ![xs 0, xs 1] = ![g (xs 0), g (xs 1)] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [hxs, hcomp]
    exact (hinf (xs 0) (xs 1)).symm

/-- Two finite `Language.lattice`-structures are elementarily equivalent if and only if they are
isomorphic. -/
theorem finite_lattice_elementarilyEquivalent_iff_nonempty_equiv {M : Type w₁} {N : Type w₂}
    [Finite M] [Finite N] [Language.lattice.Structure M] [Language.lattice.Structure N] :
    (M ≅[Language.lattice] N) ↔ Nonempty (M ≃[Language.lattice] N) := by
  let _ := Fintype.ofFinite M
  let _ := Fintype.ofFinite N
  exact ⟨fun hEq ↦ nonempty_latticeEquiv_of_realize_latticeDiagramSentence
      (card_eq_of_elementarilyEquivalent_finite hEq)
      ((hEq.realize_sentence (latticeDiagramSentence M)).mp
        (realize_latticeDiagramSentence_self M)),
   fun ⟨e⟩ ↦ e.toElementaryEmbedding.elementarilyEquivalent⟩

end FiniteStructures

/-! ### 2. Non-Elementary Equivalence of Finite Convex Geometries -/

section NonElemEquivExample51

/-- The cardinality of `ClosedSet (exampleChainFamily i)` grows strictly monotonically with `i`. -/
theorem strictMono_card_closedSet_exampleChainFamily :
    StrictMono fun i ↦ Fintype.card (ClosedSet (exampleChainFamily i)) := by
  intro i j hij
  let f := exampleChainEmb i j hij.le
  have hnot_top (A : ClosedSet (exampleChainFamily i)) : f A ≠ ⊤ := fun hEq ↦ by
    have hle : f A ≤ f ⊤ := by
      rw [ClosedSet.le_iff_subset, exampleChainEmb_apply, exampleChainEmb_apply]
      exact Set.image_mono (Set.subset_univ _)
    exact (exampleChainEmb_top_lt_top hij).not_ge (hEq ▸ hle)
  let g : Option (ClosedSet (exampleChainFamily i)) → ClosedSet (exampleChainFamily j) :=
    (Option.elim · ⊤ f)
  have hg_inj : Function.Injective g := by
    rintro (_ | A) (_ | B) hEq
    · rfl
    · exact absurd hEq.symm (hnot_top B)
    · exact absurd hEq (hnot_top A)
    · exact congrArg some (f.injective hEq)
  have hle := Fintype.card_le_of_injective g hg_inj
  rw [Fintype.card_option] at hle
  exact Nat.lt_of_succ_le hle

/-- Distinct convex geometries in `exampleChainFamily` have non-elementarily-equivalent closed-set
lattices. -/
theorem not_elementarilyEquivalent_exampleChainFamily {i j : ℕ} (hij : i ≠ j) :
    ¬ (ClosedSet (exampleChainFamily i) ≅[Language.lattice] ClosedSet (exampleChainFamily j)) :=
  fun hEq ↦ hij (strictMono_card_closedSet_exampleChainFamily.injective
    (card_eq_of_elementarilyEquivalent_finite hEq))

/-- The closed-set lattices of $\mathcal{G}_1$ and $\mathcal{G}_2$ are not elementarily
equivalent. -/
theorem not_elementarilyEquivalent_exampleG1_exampleG2 :
    ¬ (ClosedSet exampleG1 ≅[Language.lattice] ClosedSet exampleG2) :=
  not_elementarilyEquivalent_exampleChainFamily (by decide : (0 : ℕ) ≠ 1)

end NonElemEquivExample51

/-! ### 3. Strict-Order Formula, Atomic Diagram, and Tarski–Vaught Failure Formula -/

section AtomicDiagramAndFailureFormula

/-- First-order bounded lattice formula expressing `s > t` as `((s ⊔ t) =' s) ⊓ ∼(s =' t)`. -/
def gtFormula {α : Type*} {n : ℕ} (s t : Language.lattice.Term (α ⊕ Fin n)) :
    Language.lattice.BoundedFormula α n :=
  ((s ⊔ t) =' s) ⊓ ∼(s =' t)

/-- Definitional equality for `gtFormula`. -/
theorem gtFormula_def {α : Type*} {n : ℕ} (s t : Language.lattice.Term (α ⊕ Fin n)) :
    gtFormula s t = (((s ⊔ t) =' s) ⊓ ∼(s =' t)) := by
  rfl

/-- Realization of `gtFormula s t` in any compatible lattice `L` holds if and only if
`t.realize (Sum.elim v xs) < s.realize (Sum.elim v xs)`. -/
@[simp, grind =]
theorem realize_gtFormula_iff {α : Type*} {n : ℕ} {L : Type*} [_root_.Lattice L]
    [FirstOrder.Lattice.CompatibleLattice L] (s t : Language.lattice.Term (α ⊕ Fin n))
    (v : α → L) (xs : Fin n → L) :
    (gtFormula s t).Realize v xs ↔ t.realize (Sum.elim v xs) < s.realize (Sum.elim v xs) := by
  rw [gtFormula_def, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_bdEqual, BoundedFormula.realize_bdEqual,
    FirstOrder.Lattice.realize_sup, sup_eq_left, lt_iff_le_and_ne]
  exact and_congr_right fun _ ↦ ne_comm

private lemma realize_foldr_inf {L : Language.{u, v}} {α β : Type*} {n : ℕ}
    {M : Type*} [L.Structure M] (l : List β) (f : β → L.BoundedFormula α n)
    (v : α → M) (xs : Fin n → M) :
    (l.foldr (fun b acc ↦ f b ⊓ acc) (⊤ : L.BoundedFormula α n)).Realize v xs ↔
      ∀ b ∈ l, (f b).Realize v xs := by
  induction l with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.foldr_cons, BoundedFormula.realize_inf, List.mem_cons, forall_eq_or_imp, ih]

/-- Atomic diagram formula `A(G)` of a finite `Language.lattice`-structure `G`, encoding all join
and meet equations `v_{g₁} ⊔ v_{g₂} = v_{g₁ ⊔ g₂}` and `v_{g₁} ⊓ v_{g₂} = v_{g₁ ⊓ g₂}`. -/
noncomputable def atomicDiagramFormula (G : Type*) [Fintype G]
    [Language.lattice.Structure G] : Language.lattice.Formula G :=
  let elems : List G := (List.finRange (Fintype.card G)).map (Fintype.equivFin G).symm
  let pairs : List (G × G) := elems.flatMap fun g₁ ↦ elems.map (g₁, ·)
  pairs.foldr (fun p acc ↦
    (((Term.var (Sum.inl p.1) ⊔ Term.var (Sum.inl p.2) :
        Language.lattice.Term (G ⊕ Fin 0)) ='
      Term.var (Sum.inl (funMap FirstOrder.Lattice.supFunc ![p.1, p.2]))) ⊓
    ((Term.var (Sum.inl p.1) ⊓ Term.var (Sum.inl p.2) :
        Language.lattice.Term (G ⊕ Fin 0)) ='
      Term.var (Sum.inl (funMap FirstOrder.Lattice.infFunc ![p.1, p.2])))) ⊓ acc) ⊤

/-- Definitional equality for `atomicDiagramFormula`. -/
theorem atomicDiagramFormula_def (G : Type*) [Fintype G] [Language.lattice.Structure G] :
    atomicDiagramFormula G =
      let elems : List G := (List.finRange (Fintype.card G)).map (Fintype.equivFin G).symm
      let pairs : List (G × G) := elems.flatMap fun g₁ ↦ elems.map (g₁, ·)
      pairs.foldr (fun p acc ↦
        (((Term.var (Sum.inl p.1) ⊔ Term.var (Sum.inl p.2) :
            Language.lattice.Term (G ⊕ Fin 0)) ='
          Term.var (Sum.inl (funMap FirstOrder.Lattice.supFunc ![p.1, p.2]))) ⊓
        ((Term.var (Sum.inl p.1) ⊓ Term.var (Sum.inl p.2) :
            Language.lattice.Term (G ⊕ Fin 0)) ='
          Term.var (Sum.inl (funMap FirstOrder.Lattice.infFunc ![p.1, p.2])))) ⊓ acc) ⊤ := by
  rfl

/-- An assignment `v : G → M` into a `Language.lattice`-structure `M` realizes
`atomicDiagramFormula G` if and only if `v` preserves all joins and meets of `G`. -/
@[simp, grind =]
theorem realize_atomicDiagramFormula_iff {G M : Type*} [Fintype G]
    [Language.lattice.Structure G] [Language.lattice.Structure M] (v : G → M) :
    (atomicDiagramFormula G).Realize v ↔
      ∀ g₁ g₂ : G,
        funMap FirstOrder.Lattice.supFunc ![v g₁, v g₂] =
          v (funMap FirstOrder.Lattice.supFunc ![g₁, g₂]) ∧
        funMap FirstOrder.Lattice.infFunc ![v g₁, v g₂] =
          v (funMap FirstOrder.Lattice.infFunc ![g₁, g₂]) := by
  let e := Fintype.equivFin G
  let elems : List G := (List.finRange (Fintype.card G)).map e.symm
  have hmem (g : G) : g ∈ elems :=
    List.mem_map.mpr ⟨e g, List.mem_finRange _, e.symm_apply_apply g⟩
  rw [atomicDiagramFormula_def, Formula.Realize, realize_foldr_inf]
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    realize_lattice_term_sup, realize_lattice_term_inf, Term.realize_var, Sum.elim_inl]
  exact ⟨fun h g₁ g₂ ↦ h (g₁, g₂)
      (List.mem_flatMap.mpr ⟨g₁, hmem g₁, List.mem_map.mpr ⟨g₂, hmem g₂, rfl⟩⟩),
    fun h p _ ↦ h p.1 p.2⟩

/-- The inclusion `((↑) : G → H)` of any finite substructure `G` always realizes
`atomicDiagramFormula G`. -/
theorem realize_atomicDiagramFormula_substructure {H : Type*} [Language.lattice.Structure H]
    (G : Language.lattice.Substructure H) [Fintype G] :
    (atomicDiagramFormula G).Realize ((↑) : G → H) := by
  rw [realize_atomicDiagramFormula_iff]
  intro g₁ g₂
  have hcomp : ((G.subtype : G → H) ∘ ![g₁, g₂]) = ![(g₁ : H), (g₂ : H)] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [← hcomp]
  exact ⟨(G.subtype.map_fun FirstOrder.Lattice.supFunc ![g₁, g₂]).symm,
    (G.subtype.map_fun FirstOrder.Lattice.infFunc ![g₁, g₂]).symm⟩

/-- Matrix formula `φ(x, v_g : g ∈ G) = A(G) ⊓ ⋀_{g : G} (x > v_g)`. -/
noncomputable def tvFailureFormula (G : Type*) [Fintype G] [Language.lattice.Structure G] :
    Language.lattice.BoundedFormula G 1 :=
  ((atomicDiagramFormula G).liftAt 1 0) ⊓
    BoundedFormula.iInf fun g : G ↦
      gtFormula (&0 : Language.lattice.Term (G ⊕ Fin 1)) (Term.var (Sum.inl g))

/-- Definitional equality for `tvFailureFormula`. -/
theorem tvFailureFormula_def (G : Type*) [Fintype G] [Language.lattice.Structure G] :
    tvFailureFormula G =
      ((atomicDiagramFormula G).liftAt 1 0) ⊓
        BoundedFormula.iInf fun g : G ↦
          gtFormula (&0 : Language.lattice.Term (G ⊕ Fin 1)) (Term.var (Sum.inl g)) := by
  rfl

/-- Existential witness formula `ψ(v_g : g ∈ G) = ∃ x, φ(x, v_g : g ∈ G)`. -/
noncomputable def tvFailureExFormula (G : Type*) [Fintype G] [Language.lattice.Structure G] :
    Language.lattice.Formula G :=
  (tvFailureFormula G).ex

/-- Definitional equality for `tvFailureExFormula`. -/
theorem tvFailureExFormula_def (G : Type*) [Fintype G] [Language.lattice.Structure G] :
    tvFailureExFormula G = (tvFailureFormula G).ex := by
  rfl

/-- Inside any compatible lattice `H`, `tvFailureFormula G` holds for a finite substructure `G`
at `x = h` if and only if `(g : H) < h` for all `g : G`. -/
@[simp, grind =]
theorem realize_tvFailureFormula_iff {H : Type*} [_root_.Lattice H]
    [FirstOrder.Lattice.CompatibleLattice H] (G : Language.lattice.Substructure H) [Fintype G]
    (h : H) : (tvFailureFormula G).Realize ((↑) : G → H) ![h] ↔ ∀ g : G, (g : H) < h := by
  rw [tvFailureFormula_def, BoundedFormula.realize_inf,
    BoundedFormula.realize_liftAt (Nat.zero_le 0), BoundedFormula.realize_iInf]
  have hdiag :
      BoundedFormula.Realize (atomicDiagramFormula G) ((↑) : G → H)
        (![h] ∘ fun i : Fin 0 ↦ if (i : ℕ) < 0 then Fin.castAdd 1 i else i.addNat 1) := by
    rw [Unique.eq_default (_ ∘ _)]
    exact realize_atomicDiagramFormula_substructure G
  simp only [realize_gtFormula_iff, Function.comp_apply, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Fin.isValue]
  exact and_iff_right hdiag

/-- Inside any compatible lattice `H`, `tvFailureExFormula G` holds under `((↑) : G → H)` if and
only if some `h : H` lies strictly above every element of `G`. -/
@[simp, grind =]
theorem realize_tvFailureExFormula_iff {H : Type*} [_root_.Lattice H]
    [FirstOrder.Lattice.CompatibleLattice H] (G : Language.lattice.Substructure H) [Fintype G] :
    (tvFailureExFormula G).Realize ((↑) : G → H) ↔ ∃ h : H, ∀ g : G, (g : H) < h := by
  rw [tvFailureExFormula_def, Formula.Realize, BoundedFormula.realize_ex]
  refine exists_congr fun h ↦ ?_
  have hsnoc : Fin.snoc (default : Fin 0 → H) h = ![h] :=
    funext fun i ↦ by rcases Fin.eq_zero i with rfl; rfl
  rw [hsnoc, realize_tvFailureFormula_iff]

end AtomicDiagramAndFailureFormula

/-! ### 4. Section 6 Erratum Counterexample and Repaired Tarski–Vaught Refutations -/

section ErratumAndTarskiVaught

/-- The single chain `0 < 1` on `Fin 2`. -/
@[instance_reducible]
def fin2ChainOrders : Fin 1 → LinearOrder (Fin 2) := fun _ ↦ inferInstance

/-- Definitional equality for `fin2ChainOrders`. -/
theorem fin2ChainOrders_def :
    fin2ChainOrders = fun _ : Fin 1 ↦ (inferInstance : LinearOrder (Fin 2)) := by
  rfl

/-- The 3-element chain convex geometry on `Fin 2` generated by `0 < 1`, with closed sets
`{∅, {0}, Set.univ}`. -/
def fin2ChainGeom : SetConvexGeometry (Fin 2) :=
  ⟨chainsGeneratedFamily fin2ChainOrders, isSetConvexGeometry_chainsGeneratedFamily fin2ChainOrders⟩

/-- Definitional equality for `fin2ChainGeom`. -/
theorem fin2ChainGeom_def :
    fin2ChainGeom =
      ⟨chainsGeneratedFamily fin2ChainOrders,
        isSetConvexGeometry_chainsGeneratedFamily fin2ChainOrders⟩ := by
  rfl

/-- Exact closed-set enumeration of `fin2ChainGeom`: `{∅, {0}, Set.univ}`. -/
@[simp, grind =]
theorem mem_fin2ChainGeom_iff {A : Set (Fin 2)} :
    A ∈ fin2ChainGeom.1 ↔ A = ∅ ∨ A = {0} ∨ A = Set.univ := by
  change A ∈ chainsGeneratedFamily fin2ChainOrders ↔ _
  constructor
  · rintro ⟨B, hB, rfl⟩
    have hdown : ∀ S ∈ B, S = ∅ ∨ S = {0} ∨ S = Set.univ := fun S hSB ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hB hSB)
      rcases Fin.eq_zero i with rfl
      by_cases h1 : (1 : Fin 2) ∈ S
      · exact Or.inr (Or.inr (Set.eq_univ_iff_forall.mpr fun x ↦ by
          fin_cases x <;> [exact hi (by decide : (fin2ChainOrders 0).le 0 1) h1; exact h1]))
      · by_cases h0 : (0 : Fin 2) ∈ S
        · exact Or.inr (Or.inl (Set.ext fun x ↦ by fin_cases x <;> simp [h0, h1]))
        · exact Or.inl (Set.ext fun x ↦ by fin_cases x <;> simp [h0, h1])
    by_cases hemp : (∅ : Set (Fin 2)) ∈ B
    · exact Or.inl (Set.subset_empty_iff.mp (Set.sInter_subset_of_mem hemp))
    · by_cases h0 : ({0} : Set (Fin 2)) ∈ B
      · refine Or.inr (Or.inl (Set.Subset.antisymm (Set.sInter_subset_of_mem h0) fun x hx ↦ ?_))
        rw [Set.mem_singleton_iff.mp hx]
        intro S hSB
        rcases hdown S hSB with rfl | rfl | rfl
        · exact absurd hSB hemp
        · exact Set.mem_singleton 0
        · exact Set.mem_univ 0
      · refine Or.inr (Or.inr (Set.eq_univ_iff_forall.mpr fun x S hSB ↦ ?_))
        rcases hdown S hSB with rfl | rfl | rfl <;> [exact absurd hSB hemp; exact absurd hSB h0;
          exact Set.mem_univ x]
  · rintro (rfl | rfl | rfl)
    · exact fin2ChainGeom.2.empty_mem
    · refine chainDownsets_subset_chainsGeneratedFamily fin2ChainOrders 0 fun a b hba ha ↦ ?_
      rw [Set.mem_singleton_iff] at ha ⊢; subst ha; fin_cases b <;> simp_all
    · exact fin2ChainGeom.2.univ_mem

/-- Two-element sublattice `{⊥, ⊤}` inside `fin2ChainGeom.ClosedSet`. -/
def fin2ChainSublattice : Language.lattice.Substructure fin2ChainGeom.ClosedSet where
  carrier := {A : fin2ChainGeom.ClosedSet | A = ⊥ ∨ A = ⊤}
  fun_mem {n} f x hx := by
    cases f with
    | sup =>
      change funMap FirstOrder.Lattice.supFunc x ∈ _
      rw [FirstOrder.Lattice.funMap_sup]
      rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;> simp [h0, h1]
    | inf =>
      change funMap FirstOrder.Lattice.infFunc x ∈ _
      rw [FirstOrder.Lattice.funMap_inf]
      rcases hx 0 with h0 | h0 <;> rcases hx 1 with h1 | h1 <;> simp [h0, h1]

/-- Definitional equality for `fin2ChainSublattice`. -/
theorem fin2ChainSublattice_def :
    (fin2ChainSublattice : Set fin2ChainGeom.ClosedSet) =
      {A : fin2ChainGeom.ClosedSet | A = ⊥ ∨ A = ⊤} := by
  rfl

/-- Membership characterization for `fin2ChainSublattice`. -/
@[simp, grind =]
theorem mem_fin2ChainSublattice_iff (A : fin2ChainGeom.ClosedSet) :
    A ∈ fin2ChainSublattice ↔ A = ⊥ ∨ A = ⊤ :=
  Iff.rfl

/-- `fin2ChainSublattice` is a proper sublattice of `fin2ChainGeom.ClosedSet`. -/
theorem fin2ChainSublattice_lt_top : fin2ChainSublattice < ⊤ := by
  refine lt_of_le_of_ne le_top fun hEq ↦ ?_
  let mid : fin2ChainGeom.ClosedSet := ⟨{0}, mem_fin2ChainGeom_iff.mpr (Or.inr (Or.inl rfl))⟩
  have hmem : mid ∈ fin2ChainSublattice := hEq ▸ trivial
  rcases (mem_fin2ChainSublattice_iff mid).mp hmem with hbot | htop
  · have h0 : (0 : Fin 2) ∈ ((⊥ : fin2ChainGeom.ClosedSet) : Set (Fin 2)) :=
      hbot ▸ Set.mem_singleton 0
    simp at h0
  · have h1 : (1 : Fin 2) ∈ (mid : Set (Fin 2)) := htop ▸ Set.mem_univ 1
    simp [mid] at h1

/-- Counterexample to the unrestricted claim that every finite proper sublattice fails elementarity:
`fin2ChainSublattice` is a proper sublattice of `fin2ChainGeom.ClosedSet`, yet no element
`h : fin2ChainGeom.ClosedSet` lies strictly above every `g ∈ fin2ChainSublattice`, and
`tvFailureExFormula fin2ChainSublattice` fails in `fin2ChainGeom.ClosedSet`. -/
theorem fin2ChainSublattice_not_exists_gt :
    let _ : Fintype fin2ChainSublattice := Fintype.ofFinite fin2ChainSublattice
    fin2ChainSublattice < ⊤ ∧
      (¬ ∃ h : fin2ChainGeom.ClosedSet,
        ∀ g : fin2ChainSublattice, (g : fin2ChainGeom.ClosedSet) < h) ∧
      ¬ (tvFailureExFormula fin2ChainSublattice).Realize
        ((↑) : fin2ChainSublattice → fin2ChainGeom.ClosedSet) := by
  intro _
  have hno : ¬ ∃ h : fin2ChainGeom.ClosedSet,
      ∀ g : fin2ChainSublattice, (g : fin2ChainGeom.ClosedSet) < h :=
    fun ⟨_, hh⟩ ↦ (hh ⟨⊤, Or.inr rfl⟩).not_ge le_top
  exact ⟨fin2ChainSublattice_lt_top, hno,
    fun hreal ↦ hno ((realize_tvFailureExFormula_iff fin2ChainSublattice).mp hreal)⟩

/-- Under `∃ h : H, ∀ g : G, (g : H) < h`, `tvFailureExFormula G` holds in `H`, whereas no
element `g₀ : G` realizes `tvFailureFormula G` in `H`. -/
theorem realize_tvFailureExFormula_and_not_in_substructure {H : Type*} [_root_.Lattice H]
    [FirstOrder.Lattice.CompatibleLattice H] (G : Language.lattice.Substructure H) [Fintype G]
    (hgt : ∃ h : H, ∀ g : G, (g : H) < h) :
    (tvFailureExFormula G).Realize ((↑) : G → H) ∧
      ∀ g₀ : G, ¬ (tvFailureFormula G).Realize ((↑) : G → H) ![(g₀ : H)] :=
  ⟨(realize_tvFailureExFormula_iff G).mpr hgt,
   fun g₀ hreal ↦ lt_irrefl (g₀ : H) ((realize_tvFailureFormula_iff G (g₀ : H)).mp hreal g₀)⟩

/-- If `G` is a finite sublattice of a compatible lattice `H` and some `h : H` lies strictly above
every `g : G`, then `G` is not elementary in `H`. -/
theorem not_isElementary_of_exists_gt {H : Type*} [_root_.Lattice H]
    [FirstOrder.Lattice.CompatibleLattice H] (G : Language.lattice.Substructure H) [Finite G]
    (hgt : ∃ h : H, ∀ g : G, (g : H) < h) : ¬ G.IsElementary := by
  let _ := Fintype.ofFinite G
  obtain ⟨h, hh⟩ := hgt
  exact not_isElementary_of_exists_realize_not (tvFailureFormula G) id
    ⟨h, (realize_tvFailureFormula_iff G h).mpr hh⟩
    fun g₀ hreal ↦ lt_irrefl (g₀ : H) ((realize_tvFailureFormula_iff G (g₀ : H)).mp hreal g₀)

/-- The image of the unreversed one-step extension embedding `extUnreversedEmbedding L i₀` is not
an elementary substructure. -/
theorem not_isElementary_range_extUnreversedEmbedding {X : Type*} {k : ℕ} [NeZero k]
    (L : Fin k → LinearOrder X) (i₀ : Fin k) :
    ¬ (extUnreversedEmbedding L i₀).toHom.range.IsElementary := by
  let f := extUnreversedEmbedding L i₀
  let R := f.toHom.range
  let topR : R := ⟨f ⊤, ⟨⊤, rfl⟩⟩
  let φ : Language.lattice.BoundedFormula R 1 :=
    gtFormula (&0 : Language.lattice.Term (R ⊕ Fin 1)) (Term.var (Sum.inl topR))
  refine not_isElementary_of_exists_realize_not φ id ⟨⊤, ?_⟩ fun g₀ hreal ↦ ?_
  · rw [realize_gtFormula_iff]
    simpa [φ, topR, f] using extUnreversedEmbedding_top_lt_top L i₀
  · rw [realize_gtFormula_iff] at hreal
    obtain ⟨A, hA⟩ := g₀.2
    have hA' : f A = (g₀ : ClosedSet (chainsGeneratedFamily (extUnreversedChains L i₀))) := hA
    have hle : (g₀ : ClosedSet (chainsGeneratedFamily (extUnreversedChains L i₀))) ≤ f ⊤ := by
      rw [← hA', ClosedSet.le_iff_subset, extUnreversedEmbedding_apply,
        extUnreversedEmbedding_apply]
      exact Set.image_mono (Set.subset_univ _)
    exact hle.not_gt (by simpa [φ, topR, f] using hreal)

/-- For `i < j`, the image of the transition embedding `exampleChainEmb i j hij.le` is not an
elementary substructure of `ClosedSet (exampleChainFamily j)`. -/
theorem not_isElementary_range_exampleChainEmb {i j : ℕ} (hij : i < j) :
    ¬ (exampleChainEmb i j hij.le).toHom.range.IsElementary := by
  classical
  let R := (exampleChainEmb i j hij.le).toHom.range
  refine not_isElementary_of_exists_gt R ⟨⊤, fun g ↦ ?_⟩
  obtain ⟨A, hA⟩ := g.2
  have hA' : exampleChainEmb i j hij.le A = (g : ClosedSet (exampleChainFamily j)) := hA
  have hle : (g : ClosedSet (exampleChainFamily j)) ≤ exampleChainEmb i j hij.le ⊤ := by
    rw [← hA', ClosedSet.le_iff_subset, exampleChainEmb_apply, exampleChainEmb_apply]
    exact Set.image_mono (Set.subset_univ _)
  exact lt_of_le_of_lt hle (exampleChainEmb_top_lt_top hij)

/-- Each finite stage `exampleChainSubstructure i` fails to be an elementary substructure of the
direct limit `exampleChainDirectLimit`. -/
theorem not_isElementary_exampleChainSubstructure (i : ℕ) :
    ¬ (exampleChainSubstructure i).IsElementary := by
  classical
  let _ : exampleChainDirectLimit ⊨ Theory.lattice := exampleChainDirectLimit_models_lattice
  let LLim : _root_.Lattice exampleChainDirectLimit :=
    FirstOrder.Lattice.latticeOfModel exampleChainDirectLimit
  let cLim : @FirstOrder.Lattice.CompatibleLattice exampleChainDirectLimit LLim.toMax LLim.toMin :=
    FirstOrder.Lattice.compatibleLatticeOfModel exampleChainDirectLimit
  let pick : exampleChainSubstructure i → ClosedSet (exampleChainFamily i) :=
    fun g ↦ ((mem_exampleChainSubstructure_iff i g.1).mp g.2).choose
  have _ : Finite (exampleChainSubstructure i) :=
    Finite.of_injective pick fun g₁ g₂ hEq ↦ Subtype.ext <| by
      have h₁ := ((mem_exampleChainSubstructure_iff i g₁.1).mp g₁.2).choose_spec
      have h₂ := ((mem_exampleChainSubstructure_iff i g₂.1).mp g₂.2).choose_spec
      exact h₁.symm.trans ((congrArg (exampleChainDirectLimitOf i) hEq).trans h₂)
  refine @not_isElementary_of_exists_gt exampleChainDirectLimit LLim cLim
    (exampleChainSubstructure i) _ ⟨exampleChainDirectLimitOf (i + 1) ⊤, fun g ↦ ?_⟩
  obtain ⟨A, hA⟩ := (mem_exampleChainSubstructure_iff i g.1).mp g.2
  have hof : exampleChainDirectLimitOf i A =
      exampleChainDirectLimitOf (i + 1) (exampleChainEmb i (i + 1) (Nat.le_succ i) A) := by
    rw [exampleChainDirectLimitOf_apply, exampleChainDirectLimitOf_apply,
      Language.DirectLimit.of_f]
  have hlt : exampleChainEmb i (i + 1) (Nat.le_succ i) A < ⊤ :=
    lt_of_le_of_lt (by
      rw [ClosedSet.le_iff_subset, exampleChainEmb_apply, exampleChainEmb_apply]
      exact Set.image_mono (Set.subset_univ _))
      (exampleChainEmb_top_lt_top (Nat.lt_succ_self i))
  have hmap := (exampleChainDirectLimitOf (i + 1)).map_fun FirstOrder.Lattice.supFunc
    ![exampleChainEmb i (i + 1) (Nat.le_succ i) A, ⊤]
  have hcomp : ((exampleChainDirectLimitOf (i + 1) : _ → exampleChainDirectLimit) ∘
      ![exampleChainEmb i (i + 1) (Nat.le_succ i) A, ⊤]) =
      ![exampleChainDirectLimitOf (i + 1) (exampleChainEmb i (i + 1) (Nat.le_succ i) A),
        exampleChainDirectLimitOf (i + 1) ⊤] :=
    funext fun k ↦ by fin_cases k <;> rfl
  rw [hcomp, @FirstOrder.Lattice.funMap_sup exampleChainDirectLimit LLim.toMax LLim.toMin cLim,
    FirstOrder.Lattice.funMap_sup] at hmap
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmap
  rw [sup_eq_right.mpr hlt.le] at hmap
  rw [← hA, hof, @lt_iff_le_and_ne exampleChainDirectLimit LLim.toPartialOrder]
  exact ⟨@sup_eq_right exampleChainDirectLimit LLim.toSemilatticeSup _ _ |>.mp hmap.symm,
    fun hEq ↦ hlt.ne ((exampleChainDirectLimitOf (i + 1)).injective hEq)⟩

/-- **Unconditional Proper Finite Substructure Tarski–Vaught Failure**: no proper finite
substructure `N < ⊤` of an `L`-structure `M` can be elementary in `M`. -/
theorem not_isElementary_of_ssubset_finite {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (N : L.Substructure M) [Finite N] (hN : N < ⊤) : ¬ N.IsElementary := by
  have hexM : ∃ x : M, x ∉ N := by
    by_contra! hall; exact hN.not_ge fun x _ ↦ hall x
  obtain ⟨x, hx⟩ := hexM
  let φ : L.BoundedFormula N 1 :=
    BoundedFormula.iInf fun g : N ↦ ∼((&0 : L.Term (N ⊕ Fin 1)) =' Term.var (Sum.inl g))
  refine not_isElementary_of_exists_realize_not φ id ⟨x, ?_⟩ fun g₀ hreal ↦ ?_
  · simp only [φ, BoundedFormula.realize_iInf, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Fin.isValue]
    exact fun g hgx ↦ hx (hgx ▸ g.2)
  · simp only [φ, BoundedFormula.realize_iInf, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, Function.comp_apply, Term.realize_var, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Fin.isValue] at hreal
    exact hreal g₀ rfl

end ErratumAndTarskiVaught

end Papers.arxiv_2508_15511
