module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Christoph Jung, Jędrzej Kołodziejski,
   Frank Wolter, "Computation of Interpolants for Description Logic Concepts in Hard Cases",
   arXiv:2507.15689, https://arxiv.org/abs/2507.15689. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15689.ALCHMosaics
public import Papers.arxiv_2507_15689.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Signature Restriction and Canonical ALCH Interpolation Queries

This module proves that symbols outside `sig(O, C₀, D₀)` do not affect the existence of `ALC(Σ)`
interpolants under ALCH ontologies (`alch_interpolant_iff_restrictSig`), and defines the canonical
duplicate-free finite input representation `ALCHQuery` with binary encoding `encALCHQuery` of
length linear in `‖O‖ + ‖C₀‖ + ‖D₀‖`.

## Main definitions

* `Papers.arxiv_2507_15689.Concept.atoms`, `Papers.arxiv_2507_15689.Concept.roles`: concept and
  role names occurring in a concept.
* `Papers.arxiv_2507_15689.restrictSigALCH`: restriction of a signature to `(O, C₀, D₀)`.
* `Papers.arxiv_2507_15689.ALCHQuery`: canonical finite input query for ALCH interpolation.
* `Papers.arxiv_2507_15689.encALCHQuery`: injective binary encoding of `ALCHQuery`.

## Main results

* `Papers.arxiv_2507_15689.alch_interpolant_iff_restrictSig`: restricting an arbitrary
  signature `sig` to symbols occurring in `(O, C₀, D₀)` preserves interpolant existence.
* `Papers.arxiv_2507_15689.length_encALCHQuery_le`: the binary encoding of `ALCHQuery` has
  length linear in `O.wordSize + C₀.wordSize + D₀.wordSize + 1`.
-/

public section

namespace Papers.arxiv_2507_15689

open Turing.MultiTapeTM

universe u uC uR

section Symbols

variable {NC : Type uC} {NR : Type uR}

/-! ### Concept Symbols and Signature Restriction -/

/-- Concept names occurring in a concept. -/
def Concept.atoms [DecidableEq NC] [DecidableEq NR] : Concept NC NR → Finset NC
  | .top => ∅
  | .atom A => {A}
  | .neg C => C.atoms
  | .and C D => C.atoms ∪ D.atoms
  | .atLeast _ _ C => C.atoms

/-- Role names occurring in a concept. -/
def Concept.roles [DecidableEq NC] [DecidableEq NR] : Concept NC NR → Finset NR
  | .top => ∅
  | .atom _ => ∅
  | .neg C => C.roles
  | .and C D => C.roles ∪ D.roles
  | .atLeast _ r C => insert r C.roles

@[simp] theorem Concept.atoms_neg [DecidableEq NC] [DecidableEq NR] (C : Concept NC NR) :
    C.neg.atoms = C.atoms := by simp [Concept.atoms]

@[simp] theorem Concept.roles_neg [DecidableEq NC] [DecidableEq NR] (C : Concept NC NR) :
    C.neg.roles = C.roles := by simp [Concept.roles]

theorem Concept.mem_atoms_iff_atom_mem_rawSub [DecidableEq NC] [DecidableEq NR]
    (C : Concept NC NR) (A : NC) :
    A ∈ C.atoms ↔ Concept.atom A ∈ C.rawSubconcepts := by
  induction C with
  | top => simp [Concept.atoms]
  | atom B =>
    simp only [Concept.atoms, Finset.mem_singleton, Concept.rawSubconcepts_atom,
      Concept.atom.injEq]
  | neg C ih =>
    simp only [Concept.atoms, Concept.rawSubconcepts_neg, Finset.mem_insert, ih]
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left (by simp)⟩
  | and C D ihC ihD =>
    simp only [Concept.atoms, Finset.mem_union, Concept.rawSubconcepts_and, Finset.mem_insert,
      ihC, ihD]
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left (by simp)⟩
  | atLeast n r C ih =>
    simp only [Concept.atoms, Concept.rawSubconcepts_atLeast, Finset.mem_insert, ih]
    exact ⟨fun h => Or.inr h, fun h => h.resolve_left (by simp)⟩

theorem Concept.mem_roles_of_atLeast_mem_rawSub [DecidableEq NC] [DecidableEq NR]
    {C : Concept NC NR} {n : ℕ} {r : NR} {D : Concept NC NR}
    (h : Concept.atLeast n r D ∈ C.rawSubconcepts) : r ∈ C.roles := by
  induction C with
  | top | atom _ =>
    simp only [Concept.rawSubconcepts_top, Concept.rawSubconcepts_atom, Finset.mem_singleton] at h
    cases h
  | neg C ih =>
    simp only [Concept.rawSubconcepts_neg, Finset.mem_insert] at h
    rcases h with hEq | h
    · cases hEq
    · exact ih h
  | and C D ihC ihD =>
    simp only [Concept.rawSubconcepts_and, Finset.mem_insert, Finset.mem_union] at h
    rcases h with hEq | h | h
    · cases hEq
    · exact Finset.mem_union_left _ (ihC h)
    · exact Finset.mem_union_right _ (ihD h)
  | atLeast m s C ih =>
    simp only [Concept.rawSubconcepts_atLeast, Finset.mem_insert] at h
    rcases h with hEq | h
    · cases hEq; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ih h)

/-- Concept names occurring in an ALCH ontology `O` and concepts `C₀, D₀`. -/
def alchAtoms [DecidableEq NC] [DecidableEq NR] (O : ALCHOntology NC NR)
    (C₀ D₀ : Concept NC NR) : Finset NC :=
  C₀.atoms ∪ D₀.atoms ∪ O.cis.biUnion (fun ci => ci.lhs.atoms ∪ ci.rhs.atoms)

/-- Role names occurring in an ALCH ontology `O` and concepts `C₀, D₀`. -/
def alchRoles [DecidableEq NC] [DecidableEq NR] (O : ALCHOntology NC NR)
    (C₀ D₀ : Concept NC NR) : Finset NR :=
  C₀.roles ∪ D₀.roles ∪ O.cis.biUnion (fun ci => ci.lhs.roles ∪ ci.rhs.roles) ∪
    O.ris.biUnion (fun ri => {ri.lhs, ri.rhs})

theorem mem_alchAtoms_of_atom_mem_rawSub [DecidableEq NC] [DecidableEq NR]
    {O : ALCHOntology NC NR} {C₀ D₀ : Concept NC NR} {A : NC}
    (h : Concept.atom A ∈ alchRawSub O C₀ D₀) : A ∈ alchAtoms O C₀ D₀ := by
  rw [alchRawSub_eq] at h
  simp only [alchAtoms, Finset.mem_union, Finset.mem_biUnion] at h ⊢
  rcases h with (h | h) | ⟨ci, hci, h | h⟩
  · exact Or.inl (Or.inl ((Concept.mem_atoms_iff_atom_mem_rawSub C₀ A).mpr h))
  · exact Or.inl (Or.inr ((Concept.mem_atoms_iff_atom_mem_rawSub D₀ A).mpr h))
  · exact Or.inr ⟨ci, hci, Or.inl ((Concept.mem_atoms_iff_atom_mem_rawSub ci.lhs A).mpr h)⟩
  · exact Or.inr ⟨ci, hci, Or.inr ((Concept.mem_atoms_iff_atom_mem_rawSub ci.rhs A).mpr h)⟩

theorem mem_alchRoles_of_atLeast_mem_rawSub [DecidableEq NC] [DecidableEq NR]
    {O : ALCHOntology NC NR} {C₀ D₀ : Concept NC NR} {n : ℕ} {r : NR} {E : Concept NC NR}
    (h : Concept.atLeast n r E ∈ alchRawSub O C₀ D₀) : r ∈ alchRoles O C₀ D₀ := by
  rw [alchRawSub_eq] at h
  simp only [alchRoles, Finset.mem_union, Finset.mem_biUnion] at h ⊢
  rcases h with (h | h) | ⟨ci, hci, h | h⟩
  · exact Or.inl (Or.inl (Or.inl (Concept.mem_roles_of_atLeast_mem_rawSub h)))
  · exact Or.inl (Or.inl (Or.inr (Concept.mem_roles_of_atLeast_mem_rawSub h)))
  · exact Or.inl (Or.inr ⟨ci, hci, Or.inl (Concept.mem_roles_of_atLeast_mem_rawSub h)⟩)
  · exact Or.inl (Or.inr ⟨ci, hci, Or.inr (Concept.mem_roles_of_atLeast_mem_rawSub h)⟩)

theorem mem_alchRoles_of_entailsRISyn [DecidableEq NC] [DecidableEq NR]
    {O : ALCHOntology NC NR} {C₀ D₀ : Concept NC NR} {r s : NR}
    (hr : r ∈ alchRoles O C₀ D₀) (hrs : EntailsRISyn O r s) : s ∈ alchRoles O C₀ D₀ := by
  rcases entailsRISyn_eq_or_mem_rhs hrs with rfl | ⟨ri, hri, rfl⟩
  · exact hr
  · simp only [alchRoles, Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton]
    exact Or.inr ⟨ri, hri, Or.inr rfl⟩

/-- Restrict a signature `sig` to the concept and role names occurring in `(O, C₀, D₀)`. -/
def restrictSigALCH [DecidableEq NC] [DecidableEq NR] (O : ALCHOntology NC NR)
    (C₀ D₀ : Concept NC NR) (sig : Signature NC NR) : Signature NC NR where
  concepts := {A | A ∈ alchAtoms O C₀ D₀ ∧ A ∈ sig.concepts}
  roles := {r | r ∈ alchRoles O C₀ D₀ ∧ r ∈ sig.roles}

theorem inSignature_of_restrictSigALCH [DecidableEq NC] [DecidableEq NR]
    {O : ALCHOntology NC NR} {C₀ D₀ E : Concept NC NR} {sig : Signature NC NR}
    (h : E.InSignature (restrictSigALCH O C₀ D₀ sig)) : E.InSignature sig := by
  induction E with
  | top => simp
  | atom A =>
    rw [Concept.inSignature_atom] at h ⊢
    exact h.2
  | neg C ih => exact Concept.inSignature_neg.mpr (ih (Concept.inSignature_neg.mp h))
  | and C D ihC ihD =>
    have hCD := Concept.inSignature_and_iff.mp h
    exact Concept.inSignature_and_iff.mpr ⟨ihC hCD.1, ihD hCD.2⟩
  | atLeast n r C ih =>
    have hAt := Concept.inSignature_atLeast_iff.mp h
    exact Concept.inSignature_atLeast_iff.mpr ⟨hAt.1.2, ih hAt.2⟩

theorem isALCInterpolantALCH_of_restrictSig [DecidableEq NC] [DecidableEq NR]
    {O : ALCHOntology NC NR} {C₀ D₀ E : Concept NC NR} {sig : Signature NC NR}
    (h : IsALCInterpolantALCH.{u} O C₀ D₀ (restrictSigALCH O C₀ D₀ sig) E) :
    IsALCInterpolantALCH.{u} O C₀ D₀ sig E :=
  ⟨⟨h.isALCSig.isALC, inSignature_of_restrictSigALCH h.isALCSig.inSignature⟩, h.entails_left,
    h.entails_right⟩

/-- Restricting an arbitrary (possibly infinite) signature `sig` to symbols occurring in
`(O, C₀, D₀)` preserves existence of `ALC` interpolants under ALCH ontologies. -/
theorem alch_interpolant_iff_restrictSig [DecidableEq NC] [DecidableEq NR]
    {O : ALCHOntology NC NR} {C₀ D₀ : Concept NC NR} (hC₀ : C₀.IsALC) (hD₀ : D₀.IsALC)
    {sig : Signature NC NR} :
    (∃ E, IsALCInterpolantALCH.{u} O C₀ D₀ sig E) ↔
      ∃ E, IsALCInterpolantALCH.{u} O C₀ D₀ (restrictSigALCH O C₀ D₀ sig) E := by
  constructor
  · intro hEx
    rw [lemma_criterion_alch hC₀ hD₀] at hEx ⊢
    intro hCons
    apply hEx
    have hD₀' : D₀.neg.IsALC := Concept.isALC_neg.mpr hD₀
    rcases (lemma_alc_joint_consistency hC₀ hD₀').mp hCons with
      ⟨M, hMos, hNoBad, Tstar, hTstar, t₁, ht₁, t₂, ht₂, hC₀t₁, hD₀t₂⟩
    refine (lemma_alc_joint_consistency hC₀ hD₀').mpr
      ⟨M, hMos, fun T hTM hBad => hNoBad T hTM ?_, Tstar, hTstar, t₁, ht₁, t₂, ht₂, hC₀t₁, hD₀t₂⟩
    have hAtomsEq : alchAtoms O C₀ (.neg D₀) = alchAtoms O C₀ D₀ := by
      simp [alchAtoms]
    have hRolesEq : alchRoles O C₀ (.neg D₀) = alchRoles O C₀ D₀ := by
      simp [alchRoles]
    rw [isBadMosaicALCH_iff] at hBad ⊢
    rcases hBad with hNotAtom | hNotSat
    · left
      intro hAtom
      apply hNotAtom
      rw [satisfiesAtomicConsistency_iff] at hAtom ⊢
      intro t_a ht_a t_b ht_b A hA
      by_cases hAMem : A ∈ alchAtoms O C₀ D₀
      · exact hAtom t_a ht_a t_b ht_b A ⟨hAMem, hA⟩
      · have hnot : ∀ t ∈ T, Concept.atom A ∉ t := by
          intro t ht hAt
          have hS : Concept.atom A ∈ alchSub O C₀ (.neg D₀) :=
            isRealizableTypeALCH_subset ((isMosaicALCH_iff.mp (hMos T hTM)) t ht) hAt
          rw [alchSub_eq] at hS
          have hRaw : Concept.atom A ∈ alchRawSub O C₀ (.neg D₀) :=
            Concept.mem_of_mem_negClosure_not_neg
              (fun F hF => alchRawSub_sub hF (Concept.mem_rawSubconcepts_neg F))
              (fun F h => by cases h) hS
          exact hAMem (hAtomsEq ▸ mem_alchAtoms_of_atom_mem_rawSub hRaw)
        exact ⟨fun h => False.elim (hnot t_a ht_a h), fun h => False.elim (hnot t_b ht_b h)⟩
    · right
      intro hSat
      apply hNotSat
      rw [satisfiesExistentialSaturationALCH_iff] at hSat ⊢
      intro t ht r C hExMem
      obtain ⟨T', hT'M, hwit, hSucc⟩ := hSat t ht r C hExMem
      refine ⟨T', hT'M, hwit, fun s hs hEnt => ?_⟩
      have hExS : Concept.existsRole r C ∈ alchSub O C₀ (.neg D₀) :=
        isRealizableTypeALCH_subset ((isMosaicALCH_iff.mp (hMos T hTM)) t ht) hExMem
      rw [alchSub_eq] at hExS
      have hExRaw : Concept.existsRole r C ∈ alchRawSub O C₀ (.neg D₀) :=
        Concept.mem_of_mem_negClosure_not_neg
          (fun F hF => alchRawSub_sub hF (Concept.mem_rawSubconcepts_neg F))
          (fun F h => by rw [← Concept.atLeast_one_eq_existsRole] at h; cases h) hExS
      rw [← Concept.atLeast_one_eq_existsRole] at hExRaw
      have hrMem : r ∈ alchRoles O C₀ (.neg D₀) := mem_alchRoles_of_atLeast_mem_rawSub hExRaw
      have hSyn : EntailsRISyn O r s :=
        (entailsRI_iff_entailsRISyn_of_exists_mem ((isMosaicALCH_iff.mp (hMos T hTM)) t ht)
          hExMem s).mp hEnt
      have hsMem : s ∈ alchRoles O C₀ D₀ :=
        hRolesEq ▸ mem_alchRoles_of_entailsRISyn hrMem hSyn
      exact hSucc s ⟨hsMem, hs⟩ hEnt
  · rintro ⟨E, hE⟩
    exact ⟨E, isALCInterpolantALCH_of_restrictSig hE⟩

end Symbols

/-! ### Canonical Finite Input Representation `ALCHQuery` and Its Encoding -/

/-- Raw tuple representation of an ALCH interpolation query for polynomial-time Turing machines:
`((cis_tokens, ris), ((C₀_tokens, D₀_tokens), (sigC, sigR)))`. -/
abbrev RawALCH : Type :=
  (List (List ConceptToken × List ConceptToken) × List (ℕ × ℕ)) ×
    ((List ConceptToken × List ConceptToken) × (List ℕ × List ℕ))

/-- Canonical binary encoding of `RawALCH`. -/
abbrev encRawALCH : RawALCH ↪ List Bool :=
  encPair
    (encPair (encList (encPair (encList encToken) (encList encToken)))
      (encList (encPair encNat encNat)))
    (encPair (encPair (encList encToken) (encList encToken))
      (encPair (encList encNat) (encList encNat)))

/-- Bit-length of an encoded `RawALCH` tuple. -/
theorem length_encRawALCH (raw : RawALCH) :
    (encRawALCH raw).length =
      2 * (2 * (encList (encPair (encList encToken) (encList encToken)) raw.1.1).length + 1 +
            (encList (encPair encNat encNat) raw.1.2).length) + 1 +
        (2 * (2 * (encList encToken raw.2.1.1).length + 1 +
              (encList encToken raw.2.1.2).length) + 1 +
          (2 * (encList encNat raw.2.2.1).length + 1 +
            (encList encNat raw.2.2.2).length)) := by
  simp only [encRawALCH, length_encPair]

/-- Canonical duplicate-free input query `(O, C₀, D₀, Σ)` for ALCH interpolant computation,
with signature symbols drawn from `(O, C₀, D₀)` (without loss of generality by
`alch_interpolant_iff_restrictSig`). -/
@[ext]
structure ALCHQuery where
  /-- Concept inclusions of the ontology (duplicate-free). -/
  cis : List (ConceptInclusion ℕ ℕ)
  /-- Role inclusions of the ontology (duplicate-free). -/
  ris : List (RoleInclusion ℕ)
  /-- Left-hand ALC concept `C₀`. -/
  C₀ : Concept ℕ ℕ
  /-- Right-hand ALC concept `D₀`. -/
  D₀ : Concept ℕ ℕ
  /-- Concept names in the target signature `Σ` (duplicate-free). -/
  sigC : List ℕ
  /-- Role names in the target signature `Σ` (duplicate-free). -/
  sigR : List ℕ
  /-- `cis` has no duplicates. -/
  cis_nodup : cis.Nodup
  /-- `ris` has no duplicates. -/
  ris_nodup : ris.Nodup
  /-- Every concept inclusion in `cis` uses ALC concepts. -/
  cis_isALC : ∀ ci ∈ cis, ci.lhs.IsALC ∧ ci.rhs.IsALC
  /-- `C₀` is an ALC concept. -/
  C₀_isALC : C₀.IsALC
  /-- `D₀` is an ALC concept. -/
  D₀_isALC : D₀.IsALC
  /-- `sigC` has no duplicates. -/
  sigC_nodup : sigC.Nodup
  /-- `sigR` has no duplicates. -/
  sigR_nodup : sigR.Nodup
  /-- Every concept name in `sigC` occurs in `(O, C₀, D₀)`. -/
  sigC_sub : ∀ A ∈ sigC, A ∈ alchAtoms
    ⟨cis.toFinset, ris.toFinset, fun ci hci => cis_isALC ci (List.mem_toFinset.mp hci)⟩ C₀ D₀
  /-- Every role name in `sigR` occurs in `(O, C₀, D₀)`. -/
  sigR_sub : ∀ r ∈ sigR, r ∈ alchRoles
    ⟨cis.toFinset, ris.toFinset, fun ci hci => cis_isALC ci (List.mem_toFinset.mp hci)⟩ C₀ D₀

namespace ALCHQuery

/-- The ALCH ontology encoded by `q`. -/
def toOntology (q : ALCHQuery) : ALCHOntology ℕ ℕ where
  cis := q.cis.toFinset
  ris := q.ris.toFinset
  cis_isALC := fun ci hci => q.cis_isALC ci (List.mem_toFinset.mp hci)

/-- The finite signature encoded by `q`. -/
def toSignature (q : ALCHQuery) : Signature ℕ ℕ where
  concepts := {A | A ∈ q.sigC}
  roles := {r | r ∈ q.sigR}

/-- Total syntactic word size `‖O‖ + ‖C₀‖ + ‖D₀‖`. -/
def wordSize (q : ALCHQuery) : ℕ :=
  q.toOntology.wordSize + q.C₀.wordSize + q.D₀.wordSize

/-- Project `q` to its raw token/number tuple `RawALCH`. -/
def toRaw (q : ALCHQuery) : RawALCH :=
  ((q.cis.map fun ci => (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens),
    q.ris.map fun ri => (ri.lhs, ri.rhs)),
   ((q.C₀.toPrefixTokens, q.D₀.toPrefixTokens), (q.sigC, q.sigR)))

theorem toRaw_eq (q : ALCHQuery) :
    q.toRaw = ((q.cis.map fun ci => (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens),
      q.ris.map fun ri => (ri.lhs, ri.rhs)),
      ((q.C₀.toPrefixTokens, q.D₀.toPrefixTokens), (q.sigC, q.sigR))) := by
  simp [toRaw]

theorem toOntology_cis (q : ALCHQuery) : q.toOntology.cis = q.cis.toFinset := by
  simp [toOntology]

theorem toOntology_ris (q : ALCHQuery) : q.toOntology.ris = q.ris.toFinset := by
  simp [toOntology]

theorem toSignature_concepts (q : ALCHQuery) (A : ℕ) :
    A ∈ q.toSignature.concepts ↔ A ∈ q.sigC := by
  simp [toSignature]

theorem toSignature_roles (q : ALCHQuery) (r : ℕ) :
    r ∈ q.toSignature.roles ↔ r ∈ q.sigR := by
  simp [toSignature]

theorem wordSize_eq (q : ALCHQuery) :
    q.wordSize = q.toOntology.wordSize + q.C₀.wordSize + q.D₀.wordSize := by
  simp [wordSize]

theorem toRaw_injective : Function.Injective toRaw := by
  intro q₁ q₂ h
  simp only [toRaw, Prod.mk.injEq] at h
  rcases h with ⟨⟨hCis, hRis⟩, ⟨⟨hC₀, hD₀⟩, ⟨hSigC, hSigR⟩⟩⟩
  have hCis' : q₁.cis = q₂.cis := by
    have hinj : Function.Injective
        (fun ci : ConceptInclusion ℕ ℕ => (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens)) := by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      cases a; cases b
      congr 1
      · exact Concept.toPrefixTokens_injective hab.1
      · exact Concept.toPrefixTokens_injective hab.2
    exact List.map_injective_iff.mpr hinj hCis
  have hRis' : q₁.ris = q₂.ris := by
    have hinj : Function.Injective (fun ri : RoleInclusion ℕ => (ri.lhs, ri.rhs)) := by
      intro a b hab
      simp only [Prod.mk.injEq] at hab
      cases a; cases b
      congr 1
      · exact hab.1
      · exact hab.2
    exact List.map_injective_iff.mpr hinj hRis
  exact ALCHQuery.ext hCis' hRis' (Concept.toPrefixTokens_injective hC₀)
    (Concept.toPrefixTokens_injective hD₀) hSigC hSigR

/-- Construct a canonical `ALCHQuery` from any `O`, `C₀`, `D₀`, and arbitrary (possibly infinite)
signature `sig`, restricting `sig` to `restrictSigALCH O C₀ D₀ sig`. -/
noncomputable def ofOntology (O : ALCHOntology ℕ ℕ) (C₀ D₀ : Concept ℕ ℕ)
    (hC₀ : C₀.IsALC) (hD₀ : D₀.IsALC) (sig : Signature ℕ ℕ) : ALCHQuery := by
  classical
  let cis := O.cis.toList
  let ris := O.ris.toList
  let sigC := ((alchAtoms O C₀ D₀).filter (fun A => A ∈ sig.concepts)).toList
  let sigR := ((alchRoles O C₀ D₀).filter (fun r => r ∈ sig.roles)).toList
  have hOeq : (⟨cis.toFinset, ris.toFinset, fun ci hci =>
      O.cis_isALC ci (Finset.mem_toList.mp (List.mem_toFinset.mp hci))⟩ :
      ALCHOntology ℕ ℕ) = O := by
    ext ci
    · simp [cis]
    · simp [ris]
  exact
    { cis := cis
      ris := ris
      C₀ := C₀
      D₀ := D₀
      sigC := sigC
      sigR := sigR
      cis_nodup := Finset.nodup_toList _
      ris_nodup := Finset.nodup_toList _
      cis_isALC := fun ci hci => O.cis_isALC ci (Finset.mem_toList.mp hci)
      C₀_isALC := hC₀
      D₀_isALC := hD₀
      sigC_nodup := Finset.nodup_toList _
      sigR_nodup := Finset.nodup_toList _
      sigC_sub := fun A hA => by
        rw [hOeq]
        exact (Finset.mem_filter.mp (Finset.mem_toList.mp hA)).1
      sigR_sub := fun r hr => by
        rw [hOeq]
        exact (Finset.mem_filter.mp (Finset.mem_toList.mp hr)).1 }

theorem ofOntology_toOntology (O : ALCHOntology ℕ ℕ) (C₀ D₀ : Concept ℕ ℕ)
    (hC₀ : C₀.IsALC) (hD₀ : D₀.IsALC) (sig : Signature ℕ ℕ) :
    (ofOntology O C₀ D₀ hC₀ hD₀ sig).toOntology = O := by
  ext x
  · simp [ofOntology, toOntology]
  · simp [ofOntology, toOntology]

theorem ofOntology_toSignature (O : ALCHOntology ℕ ℕ) (C₀ D₀ : Concept ℕ ℕ)
    (hC₀ : C₀.IsALC) (hD₀ : D₀.IsALC) (sig : Signature ℕ ℕ) :
    (ofOntology O C₀ D₀ hC₀ hD₀ sig).toSignature = restrictSigALCH O C₀ D₀ sig := by
  classical
  ext x
  · simp [ofOntology, toSignature, restrictSigALCH]
  · simp [ofOntology, toSignature, restrictSigALCH]

theorem ofOntology_C₀ (O : ALCHOntology ℕ ℕ) (C₀ D₀ : Concept ℕ ℕ)
    (hC₀ : C₀.IsALC) (hD₀ : D₀.IsALC) (sig : Signature ℕ ℕ) :
    (ofOntology O C₀ D₀ hC₀ hD₀ sig).C₀ = C₀ := by
  simp [ofOntology]

theorem ofOntology_D₀ (O : ALCHOntology ℕ ℕ) (C₀ D₀ : Concept ℕ ℕ)
    (hC₀ : C₀.IsALC) (hD₀ : D₀.IsALC) (sig : Signature ℕ ℕ) :
    (ofOntology O C₀ D₀ hC₀ hD₀ sig).D₀ = D₀ := by
  simp [ofOntology]

end ALCHQuery

/-- Canonical injective binary encoding of `ALCHQuery`. -/
def encALCHQuery : ALCHQuery ↪ List Bool :=
  ⟨fun q => encRawALCH q.toRaw, encRawALCH.injective.comp ALCHQuery.toRaw_injective⟩

theorem encALCHQuery_apply (q : ALCHQuery) :
    encALCHQuery q = encRawALCH q.toRaw := by
  simp [encALCHQuery]

private theorem finset_sum_union_le {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) (f : α → ℕ) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  omega

private theorem finset_sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le (t a) (s.biUnion t) f).trans (Nat.add_le_add_left ih _)

theorem sum_atoms_bitLen_le (C : Concept ℕ ℕ) :
    ∑ A ∈ C.atoms, (2 * (encNat A).length + 1) ≤ 3 * C.wordSize := by
  induction C with
  | top => simp [Concept.atoms]
  | atom A =>
    have hA : (encNat A).length ≤ Concept.bitLen A := by
      rw [length_encNat_eq_size]
      exact Nat.size_le.mpr (Concept.lt_two_pow_bitLen A)
    simp only [Concept.atoms, Finset.sum_singleton, Concept.wordSize_atom]
    omega
  | neg C ih =>
    simp only [Concept.atoms, Concept.wordSize_neg]
    omega
  | and C D ihC ihD =>
    simp only [Concept.atoms, Concept.wordSize_and]
    have hu := finset_sum_union_le C.atoms D.atoms (fun A => 2 * (encNat A).length + 1)
    omega
  | atLeast n r C ih =>
    simp only [Concept.atoms, Concept.wordSize_atLeast]
    omega

theorem sum_roles_bitLen_le (C : Concept ℕ ℕ) :
    ∑ r ∈ C.roles, (2 * (encNat r).length + 1) ≤ 3 * C.wordSize := by
  induction C with
  | top | atom _ => simp [Concept.roles]
  | neg C ih =>
    simp only [Concept.roles, Concept.wordSize_neg]
    omega
  | and C D ihC ihD =>
    simp only [Concept.roles, Concept.wordSize_and]
    have hu := finset_sum_union_le C.roles D.roles (fun r => 2 * (encNat r).length + 1)
    omega
  | atLeast n r C ih =>
    simp only [Concept.roles, Concept.wordSize_atLeast]
    have hr : (encNat r).length ≤ Concept.bitLen r := by
      rw [length_encNat_eq_size]
      exact Nat.size_le.mpr (Concept.lt_two_pow_bitLen r)
    have hi : ∑ s ∈ insert r C.roles, (2 * (encNat s).length + 1) ≤
        (2 * (encNat r).length + 1) + ∑ s ∈ C.roles, (2 * (encNat s).length + 1) := by
      by_cases h : r ∈ C.roles
      · rw [Finset.insert_eq_of_mem h]; omega
      · rw [Finset.sum_insert h]
    omega

/-- Equality between list sum and `Finset` sum for a duplicate-free list. -/
theorem list_sum_map_eq_finset_sum {α : Type*} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (f : α → ℕ) :
    (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.1), List.map_cons, List.sum_cons,
      ih hl.2]

/-- The binary encoding length of `q : ALCHQuery` is linear in `q.wordSize + 1`. -/
theorem length_encALCHQuery_le (q : ALCHQuery) :
    (encALCHQuery q).length ≤ 1600 * (q.wordSize + 1) := by
  rw [encALCHQuery_apply]
  simp only [ALCHQuery.toRaw, length_encPair]
  have hCisLen : (encList (encPair (encList encToken) (encList encToken))
      (q.cis.map fun ci => (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens))).length ≤
      200 * ∑ ci ∈ q.toOntology.cis, (ci.lhs.wordSize + ci.rhs.wordSize + 1) := by
    rw [length_encList, List.map_map]
    have hmap : (q.cis.map (fun ci => 2 * (encPair (encList encToken) (encList encToken)
        (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens)).length + 1)).sum ≤
        (q.cis.map (fun ci => 200 * (ci.lhs.wordSize + ci.rhs.wordSize + 1))).sum := by
      apply List.sum_le_sum
      intro ci _
      simp only [length_encPair]
      have h1 := length_encConcept_le ci.lhs
      have h2 := length_encConcept_le ci.rhs
      rw [encConcept_apply] at h1 h2
      omega
    have hfin := list_sum_map_eq_finset_sum q.cis q.cis_nodup
      (fun ci => 200 * (ci.lhs.wordSize + ci.rhs.wordSize + 1))
    rw [← Finset.mul_sum] at hfin
    exact hmap.trans_eq hfin
  have hRisLen : (encList (encPair encNat encNat)
      (q.ris.map fun ri => (ri.lhs, ri.rhs))).length ≤
      20 * ∑ ri ∈ q.toOntology.ris, (Concept.bitLen ri.lhs + Concept.bitLen ri.rhs + 1) := by
    rw [length_encList, List.map_map]
    have hmap : (q.ris.map
          (fun ri => 2 * (encPair encNat encNat (ri.lhs, ri.rhs)).length + 1)).sum ≤
        (q.ris.map (fun ri => 20 * (Concept.bitLen ri.lhs + Concept.bitLen ri.rhs + 1))).sum := by
      apply List.sum_le_sum
      intro ri _
      simp only [length_encPair]
      have h1 : (encNat ri.lhs).length ≤ Concept.bitLen ri.lhs := by
        rw [length_encNat_eq_size]; exact Nat.size_le.mpr (Concept.lt_two_pow_bitLen _)
      have h2 : (encNat ri.rhs).length ≤ Concept.bitLen ri.rhs := by
        rw [length_encNat_eq_size]; exact Nat.size_le.mpr (Concept.lt_two_pow_bitLen _)
      omega
    have hfin := list_sum_map_eq_finset_sum q.ris q.ris_nodup
      (fun ri => 20 * (Concept.bitLen ri.lhs + Concept.bitLen ri.rhs + 1))
    rw [← Finset.mul_sum] at hfin
    exact hmap.trans_eq hfin
  have hWS : q.wordSize = (∑ ci ∈ q.toOntology.cis, (ci.lhs.wordSize + ci.rhs.wordSize + 1)) +
      (∑ ri ∈ q.toOntology.ris, (Concept.bitLen ri.lhs + Concept.bitLen ri.rhs + 1)) +
      q.C₀.wordSize + q.D₀.wordSize := by
    rw [ALCHQuery.wordSize_eq, ALCHOntology.wordSize_eq]
  have hSigCLen : (encList encNat q.sigC).length ≤ 3 * q.wordSize := by
    rw [length_encList, list_sum_map_eq_finset_sum q.sigC q.sigC_nodup]
    have hsub : q.sigC.toFinset ⊆ alchAtoms q.toOntology q.C₀ q.D₀ := fun A hA =>
      q.sigC_sub A (List.mem_toFinset.mp hA)
    have h1 := Finset.sum_le_sum_of_subset (f := fun A => 2 * (encNat A).length + 1) hsub
    have h2 : ∑ A ∈ alchAtoms q.toOntology q.C₀ q.D₀, (2 * (encNat A).length + 1) ≤
        3 * q.wordSize := by
      unfold alchAtoms
      have hu1 := finset_sum_union_le
        (q.C₀.atoms ∪ q.D₀.atoms)
        (q.toOntology.cis.biUnion fun ci => ci.lhs.atoms ∪ ci.rhs.atoms)
        (fun A => 2 * (encNat A).length + 1)
      have hu2 := finset_sum_union_le q.C₀.atoms q.D₀.atoms (fun A => 2 * (encNat A).length + 1)
      have hb : ∑ A ∈ q.toOntology.cis.biUnion (fun ci => ci.lhs.atoms ∪ ci.rhs.atoms),
            (2 * (encNat A).length + 1) ≤
          ∑ ci ∈ q.toOntology.cis, 3 * (ci.lhs.wordSize + ci.rhs.wordSize + 1) := by
        refine (finset_sum_biUnion_le _ _ _).trans (Finset.sum_le_sum fun ci _ => ?_)
        have hu := finset_sum_union_le ci.lhs.atoms ci.rhs.atoms
          (fun A => 2 * (encNat A).length + 1)
        have hl := sum_atoms_bitLen_le ci.lhs
        have hr := sum_atoms_bitLen_le ci.rhs
        omega
      rw [← Finset.mul_sum] at hb
      have hC := sum_atoms_bitLen_le q.C₀
      have hD := sum_atoms_bitLen_le q.D₀
      omega
    exact h1.trans h2
  have hSigRLen : (encList encNat q.sigR).length ≤ 6 * q.wordSize := by
    rw [length_encList, list_sum_map_eq_finset_sum q.sigR q.sigR_nodup]
    have hsub : q.sigR.toFinset ⊆ alchRoles q.toOntology q.C₀ q.D₀ := fun r hr =>
      q.sigR_sub r (List.mem_toFinset.mp hr)
    have h1 := Finset.sum_le_sum_of_subset (f := fun r => 2 * (encNat r).length + 1) hsub
    have h2 : ∑ r ∈ alchRoles q.toOntology q.C₀ q.D₀, (2 * (encNat r).length + 1) ≤
        6 * q.wordSize := by
      unfold alchRoles
      have hu0 := finset_sum_union_le
        (q.C₀.roles ∪ q.D₀.roles ∪ q.toOntology.cis.biUnion fun ci => ci.lhs.roles ∪ ci.rhs.roles)
        (q.toOntology.ris.biUnion fun ri => {ri.lhs, ri.rhs})
        (fun r => 2 * (encNat r).length + 1)
      have hu1 := finset_sum_union_le
        (q.C₀.roles ∪ q.D₀.roles)
        (q.toOntology.cis.biUnion fun ci => ci.lhs.roles ∪ ci.rhs.roles)
        (fun r => 2 * (encNat r).length + 1)
      have hu2 := finset_sum_union_le q.C₀.roles q.D₀.roles (fun r => 2 * (encNat r).length + 1)
      have hbc : ∑ r ∈ q.toOntology.cis.biUnion (fun ci => ci.lhs.roles ∪ ci.rhs.roles),
            (2 * (encNat r).length + 1) ≤
          ∑ ci ∈ q.toOntology.cis, 3 * (ci.lhs.wordSize + ci.rhs.wordSize + 1) := by
        refine (finset_sum_biUnion_le _ _ _).trans (Finset.sum_le_sum fun ci _ => ?_)
        have hu := finset_sum_union_le ci.lhs.roles ci.rhs.roles
          (fun r => 2 * (encNat r).length + 1)
        have hl := sum_roles_bitLen_le ci.lhs
        have hr := sum_roles_bitLen_le ci.rhs
        omega
      have hbr : ∑ r ∈ q.toOntology.ris.biUnion (fun ri => {ri.lhs, ri.rhs}),
            (2 * (encNat r).length + 1) ≤
          ∑ ri ∈ q.toOntology.ris, 6 * (Concept.bitLen ri.lhs + Concept.bitLen ri.rhs + 1) := by
        refine (finset_sum_biUnion_le _ _ _).trans (Finset.sum_le_sum fun ri _ => ?_)
        have h1' : (encNat ri.lhs).length ≤ Concept.bitLen ri.lhs := by
          rw [length_encNat_eq_size]; exact Nat.size_le.mpr (Concept.lt_two_pow_bitLen _)
        have h2' : (encNat ri.rhs).length ≤ Concept.bitLen ri.rhs := by
          rw [length_encNat_eq_size]; exact Nat.size_le.mpr (Concept.lt_two_pow_bitLen _)
        have hpair : ∑ r ∈ ({ri.lhs, ri.rhs} : Finset ℕ), (2 * (encNat r).length + 1) ≤
            (2 * (encNat ri.lhs).length + 1) + (2 * (encNat ri.rhs).length + 1) := by
          by_cases h : ri.lhs = ri.rhs
          · rw [h, Finset.pair_eq_singleton, Finset.sum_singleton]; omega
          · rw [Finset.sum_pair h]
        omega
      rw [← Finset.mul_sum] at hbc hbr
      have hC := sum_roles_bitLen_le q.C₀
      have hD := sum_roles_bitLen_le q.D₀
      omega
    exact h1.trans h2
  have hC0Len := length_encConcept_le q.C₀
  have hD0Len := length_encConcept_le q.D₀
  rw [encConcept_apply] at hC0Len hD0Len
  omega

end Papers.arxiv_2507_15689
