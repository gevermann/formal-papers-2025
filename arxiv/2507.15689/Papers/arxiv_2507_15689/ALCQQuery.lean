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

public import Papers.arxiv_2507_15689.ALCQSep
public import Papers.arxiv_2507_15689.ALCHQuery
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Signature Restriction and Canonical ALCQ Interpolation Queries

This module proves that symbols outside `sig(O, C₀, D₀)` do not affect the existence of `ALC(Σ)`
interpolants under ALCQ ontologies (`alcq_interpolant_iff_restrictSig`), defines the canonical
duplicate-free finite input representation `ALCQQuery` with binary encoding `encALCQQuery` of
length linear in `‖O‖ + ‖C₀‖ + ‖D₀‖`, and establishes quantitative bounds on subconcept closure
cardinality and cardinality-restriction products.

## Main definitions

* `Papers.arxiv_2507_15689.alcqAtoms`, `Papers.arxiv_2507_15689.alcqRoles`: concept and role
  names occurring in `(O, C₀, D₀)`.
* `Papers.arxiv_2507_15689.restrictSigALCQ`: restriction of a signature to `(O, C₀, D₀)`.
* `Papers.arxiv_2507_15689.RawALCQ`, `Papers.arxiv_2507_15689.encRawALCQ`: raw tuple
  representation and binary encoding of ALCQ queries.
* `Papers.arxiv_2507_15689.ALCQQuery`, `Papers.arxiv_2507_15689.encALCQQuery`: canonical
  duplicate-free finite ALCQ interpolation query and its injective binary encoding.

## Main results

* `Papers.arxiv_2507_15689.alcq_interpolant_iff_restrictSig`: restricting an arbitrary signature
  `sig` to symbols occurring in `(O, C₀, D₀)` preserves ALCQ interpolant existence.
* `Papers.arxiv_2507_15689.length_encALCQQuery_le`: the binary encoding of `ALCQQuery` has
  length linear in `O.wordSize + C₀.wordSize + D₀.wordSize + 1`.
* `Papers.arxiv_2507_15689.card_alcqSub_le`: `|alcqSub O C₀ D₀| ≤ 2 * (‖O‖ + ‖C₀‖ + ‖D₀‖)`.
* `Papers.arxiv_2507_15689.prod_atLeast_alcqSub_le`: the product of `(n + 1)` over all
  `(≥ n r.C) ∈ alcqSub O C₀ D₀` is at most `2 ^ (‖O‖ + ‖C₀‖ + ‖D₀‖)`.
-/

public section

namespace Papers.arxiv_2507_15689

open Turing.MultiTapeTM

universe u uC uR

section Symbols

variable {NC : Type uC} {NR : Type uR}

/-! ### ALCQ Signature Restriction -/

/-- Concept names occurring in an ALCQ ontology `O` and concepts `C₀, D₀`. -/
def alcqAtoms [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (C₀ D₀ : Concept NC NR) : Finset NC :=
  C₀.atoms ∪ D₀.atoms ∪ O.cis.biUnion (fun ci => ci.lhs.atoms ∪ ci.rhs.atoms)

/-- Role names occurring in an ALCQ ontology `O` and concepts `C₀, D₀`. -/
def alcqRoles [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (C₀ D₀ : Concept NC NR) : Finset NR :=
  C₀.roles ∪ D₀.roles ∪ O.cis.biUnion (fun ci => ci.lhs.roles ∪ ci.rhs.roles)

theorem mem_alcqAtoms_of_atom_mem_rawSub [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {C₀ D₀ : Concept NC NR} {A : NC}
    (h : Concept.atom A ∈ alcqRawSub O C₀ D₀) : A ∈ alcqAtoms O C₀ D₀ := by
  rw [alcqRawSub_eq] at h
  simp only [alcqAtoms, Finset.mem_union, Finset.mem_biUnion] at h ⊢
  rcases h with (h | h) | ⟨ci, hci, h | h⟩
  · exact Or.inl (Or.inl ((Concept.mem_atoms_iff_atom_mem_rawSub C₀ A).mpr h))
  · exact Or.inl (Or.inr ((Concept.mem_atoms_iff_atom_mem_rawSub D₀ A).mpr h))
  · exact Or.inr ⟨ci, hci, Or.inl ((Concept.mem_atoms_iff_atom_mem_rawSub ci.lhs A).mpr h)⟩
  · exact Or.inr ⟨ci, hci, Or.inr ((Concept.mem_atoms_iff_atom_mem_rawSub ci.rhs A).mpr h)⟩

theorem mem_alcqRoles_of_atLeast_mem_rawSub [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {C₀ D₀ : Concept NC NR} {n : ℕ} {r : NR} {E : Concept NC NR}
    (h : Concept.atLeast n r E ∈ alcqRawSub O C₀ D₀) : r ∈ alcqRoles O C₀ D₀ := by
  rw [alcqRawSub_eq] at h
  simp only [alcqRoles, Finset.mem_union, Finset.mem_biUnion] at h ⊢
  rcases h with (h | h) | ⟨ci, hci, h | h⟩
  · exact Or.inl (Or.inl (Concept.mem_roles_of_atLeast_mem_rawSub h))
  · exact Or.inl (Or.inr (Concept.mem_roles_of_atLeast_mem_rawSub h))
  · exact Or.inr ⟨ci, hci, Or.inl (Concept.mem_roles_of_atLeast_mem_rawSub h)⟩
  · exact Or.inr ⟨ci, hci, Or.inr (Concept.mem_roles_of_atLeast_mem_rawSub h)⟩

/-- Restrict a signature `sig` to the concept and role names occurring in `(O, C₀, D₀)`. -/
def restrictSigALCQ [DecidableEq NC] [DecidableEq NR] (O : ALCQOntology NC NR)
    (C₀ D₀ : Concept NC NR) (sig : Signature NC NR) : Signature NC NR where
  concepts := {A | A ∈ alcqAtoms O C₀ D₀ ∧ A ∈ sig.concepts}
  roles := {r | r ∈ alcqRoles O C₀ D₀ ∧ r ∈ sig.roles}

theorem inSignature_of_restrictSigALCQ [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {C₀ D₀ E : Concept NC NR} {sig : Signature NC NR}
    (h : E.InSignature (restrictSigALCQ O C₀ D₀ sig)) : E.InSignature sig := by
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

theorem isALCInterpolantALCQ_of_restrictSig [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {C₀ D₀ E : Concept NC NR} {sig : Signature NC NR}
    (h : IsALCInterpolantALCQ.{u} O C₀ D₀ (restrictSigALCQ O C₀ D₀ sig) E) :
    IsALCInterpolantALCQ.{u} O C₀ D₀ sig E :=
  ⟨⟨h.isALCSig.isALC, inSignature_of_restrictSigALCQ h.isALCSig.inSignature⟩, h.entails_left,
    h.entails_right⟩

/-- Restricting an arbitrary (possibly infinite) signature `sig` to symbols occurring in
`(O, C₀, D₀)` preserves existence of `ALC` interpolants under ALCQ ontologies. -/
theorem alcq_interpolant_iff_restrictSig [DecidableEq NC] [DecidableEq NR]
    {O : ALCQOntology NC NR} {C₀ D₀ : Concept NC NR} {sig : Signature NC NR} :
    (∃ E, IsALCInterpolantALCQ.{u} O C₀ D₀ sig E) ↔
      ∃ E, IsALCInterpolantALCQ.{u} O C₀ D₀ (restrictSigALCQ O C₀ D₀ sig) E := by
  constructor
  · intro hEx
    rw [lemma_criterion_alcq] at hEx ⊢
    intro hCons
    apply hEx
    rcases lemma_alcq_joint_consistency.mp hCons with
      ⟨M, hMos, hNoBad, Tstar, hTstar, t₁, ht₁, t₂, ht₂, hC₀t₁, hD₀t₂⟩
    refine lemma_alcq_joint_consistency.mpr
      ⟨M, hMos, fun T hTM hBad => hNoBad T hTM ?_, Tstar, hTstar, t₁, ht₁, t₂, ht₂, hC₀t₁, hD₀t₂⟩
    have hAtomsEq : alcqAtoms O C₀ (.neg D₀) = alcqAtoms O C₀ D₀ := by
      simp [alcqAtoms]
    have hRolesEq : alcqRoles O C₀ (.neg D₀) = alcqRoles O C₀ D₀ := by
      simp [alcqRoles]
    rw [isBadMosaicALCQ_iff] at hBad ⊢
    rcases hBad with hNotAtom | hNotSat
    · left
      intro hAtom
      apply hNotAtom
      rw [satisfiesAtomicConsistencyALCQ_iff] at hAtom ⊢
      intro t_a ht_a t_b ht_b A hA
      by_cases hAMem : A ∈ alcqAtoms O C₀ D₀
      · exact hAtom t_a ht_a t_b ht_b A ⟨hAMem, hA⟩
      · have hnot : ∀ t ∈ T, Concept.atom A ∉ t := by
          intro t ht hAt
          have hS : Concept.atom A ∈ alcqSub O C₀ (.neg D₀) :=
            isRealizableTypeALCQ_subset ((isMosaicALCQ_iff.mp (hMos T hTM)) t ht) hAt
          rw [alcqSub_eq] at hS
          have hRaw : Concept.atom A ∈ alcqRawSub O C₀ (.neg D₀) :=
            Concept.mem_of_mem_negClosure_not_neg
              (fun F hF => alcqRawSub_sub hF (Concept.mem_rawSubconcepts_neg F))
              (fun F h => by cases h) hS
          exact hAMem (hAtomsEq ▸ mem_alcqAtoms_of_atom_mem_rawSub hRaw)
        exact ⟨fun h => False.elim (hnot t_a ht_a h), fun h => False.elim (hnot t_b ht_b h)⟩
    · right
      intro hSat
      apply hNotSat
      rw [satisfiesExistentialSaturationALCQ_iff] at hSat ⊢
      intro r hr
      by_cases hrMem : r ∈ alcqRoles O C₀ D₀
      · exact hSat r ⟨hrMem, hr⟩
      · -- `r` does not occur in `(O, C₀, ¬D₀)`, so the zero witnessing function and empty
        -- mosaic partition satisfy existential saturation vacuously.
        refine ⟨fun _ _ => 0, fun t _ => ⟨fun _ => Or.inl bot_le,
          fun _ h => False.elim (lt_irrefl 0 h), fun n C hAt => ?_⟩,
          ∅, Finset.empty_subset M, isMosaicPartitionALCQ_iff.mpr ⟨fun _ _ => ∅,
            fun _ _ _ => Finset.Subset.refl _,
            fun _ _ _ h => False.elim (lt_irrefl 0 h),
            fun _ _ _ _ h => False.elim (Finset.notMem_empty _ h),
            fun _ h => False.elim (Finset.notMem_empty _ h),
            fun _ _ _ => by simp⟩⟩
        rw [alcqSub_eq] at hAt
        have hRaw : Concept.atLeast n r C ∈ alcqRawSub O C₀ (.neg D₀) :=
          Concept.mem_of_mem_negClosure_not_neg
            (fun F hF => alcqRawSub_sub hF (Concept.mem_rawSubconcepts_neg F))
            (fun F h => by cases h) hAt
        exact False.elim (hrMem (hRolesEq ▸ mem_alcqRoles_of_atLeast_mem_rawSub hRaw))
  · rintro ⟨E, hE⟩
    exact ⟨E, isALCInterpolantALCQ_of_restrictSig hE⟩

end Symbols

/-! ### Canonical Finite Input Representation `ALCQQuery` and Its Encoding -/

/-- Raw tuple representation of an ALCQ interpolation query for polynomial-time Turing machines:
`(cis_tokens, ((C₀_tokens, D₀_tokens), (sigC, sigR)))`. -/
abbrev RawALCQ : Type :=
  List (List ConceptToken × List ConceptToken) ×
    ((List ConceptToken × List ConceptToken) × (List ℕ × List ℕ))

/-- Canonical binary encoding of `RawALCQ`. -/
abbrev encRawALCQ : RawALCQ ↪ List Bool :=
  encPair
    (encList (encPair (encList encToken) (encList encToken)))
    (encPair (encPair (encList encToken) (encList encToken))
      (encPair (encList encNat) (encList encNat)))

/-- Bit-length of an encoded `RawALCQ` tuple. -/
theorem length_encRawALCQ (raw : RawALCQ) :
    (encRawALCQ raw).length =
      2 * (encList (encPair (encList encToken) (encList encToken)) raw.1).length + 1 +
        (2 * (2 * (encList encToken raw.2.1.1).length + 1 +
              (encList encToken raw.2.1.2).length) + 1 +
          (2 * (encList encNat raw.2.2.1).length + 1 +
            (encList encNat raw.2.2.2).length)) := by
  simp only [encRawALCQ, length_encPair]

/-- Canonical duplicate-free input query `(O, C₀, D₀, Σ)` for ALCQ interpolant computation,
with signature symbols drawn from `(O, C₀, D₀)` (without loss of generality by
`alcq_interpolant_iff_restrictSig`). -/
@[ext]
structure ALCQQuery where
  /-- Concept inclusions of the ontology (duplicate-free). -/
  cis : List (ConceptInclusion ℕ ℕ)
  /-- Left-hand ALCQ concept `C₀`. -/
  C₀ : Concept ℕ ℕ
  /-- Right-hand ALCQ concept `D₀`. -/
  D₀ : Concept ℕ ℕ
  /-- Concept names in the target signature `Σ` (duplicate-free). -/
  sigC : List ℕ
  /-- Role names in the target signature `Σ` (duplicate-free). -/
  sigR : List ℕ
  /-- `cis` has no duplicates. -/
  cis_nodup : cis.Nodup
  /-- `sigC` has no duplicates. -/
  sigC_nodup : sigC.Nodup
  /-- `sigR` has no duplicates. -/
  sigR_nodup : sigR.Nodup
  /-- Every concept name in `sigC` occurs in `(O, C₀, D₀)`. -/
  sigC_sub : ∀ A ∈ sigC, A ∈ alcqAtoms ⟨cis.toFinset⟩ C₀ D₀
  /-- Every role name in `sigR` occurs in `(O, C₀, D₀)`. -/
  sigR_sub : ∀ r ∈ sigR, r ∈ alcqRoles ⟨cis.toFinset⟩ C₀ D₀

namespace ALCQQuery

/-- The ALCQ ontology encoded by `q`. -/
def toOntology (q : ALCQQuery) : ALCQOntology ℕ ℕ where
  cis := q.cis.toFinset

/-- The finite signature encoded by `q`. -/
def toSignature (q : ALCQQuery) : Signature ℕ ℕ where
  concepts := {A | A ∈ q.sigC}
  roles := {r | r ∈ q.sigR}

/-- Total syntactic word size `‖O‖ + ‖C₀‖ + ‖D₀‖`. -/
def wordSize (q : ALCQQuery) : ℕ :=
  q.toOntology.wordSize + q.C₀.wordSize + q.D₀.wordSize

/-- Project `q` to its raw token/number tuple `RawALCQ`. -/
def toRaw (q : ALCQQuery) : RawALCQ :=
  (q.cis.map fun ci => (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens),
   ((q.C₀.toPrefixTokens, q.D₀.toPrefixTokens), (q.sigC, q.sigR)))

theorem toRaw_eq (q : ALCQQuery) :
    q.toRaw = (q.cis.map fun ci => (ci.lhs.toPrefixTokens, ci.rhs.toPrefixTokens),
      ((q.C₀.toPrefixTokens, q.D₀.toPrefixTokens), (q.sigC, q.sigR))) := by
  simp [toRaw]

theorem toOntology_cis (q : ALCQQuery) : q.toOntology.cis = q.cis.toFinset := by
  simp [toOntology]

theorem toSignature_concepts (q : ALCQQuery) (A : ℕ) :
    A ∈ q.toSignature.concepts ↔ A ∈ q.sigC := by
  simp [toSignature]

theorem toSignature_roles (q : ALCQQuery) (r : ℕ) :
    r ∈ q.toSignature.roles ↔ r ∈ q.sigR := by
  simp [toSignature]

theorem wordSize_eq (q : ALCQQuery) :
    q.wordSize = q.toOntology.wordSize + q.C₀.wordSize + q.D₀.wordSize := by
  simp [wordSize]

theorem toRaw_injective : Function.Injective toRaw := by
  intro q₁ q₂ h
  simp only [toRaw, Prod.mk.injEq] at h
  rcases h with ⟨hCis, ⟨hC₀, hD₀⟩, ⟨hSigC, hSigR⟩⟩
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
  exact ALCQQuery.ext hCis' (Concept.toPrefixTokens_injective hC₀)
    (Concept.toPrefixTokens_injective hD₀) hSigC hSigR

/-- Construct a canonical `ALCQQuery` from any `O`, `C₀`, `D₀`, and arbitrary (possibly infinite)
signature `sig`, restricting `sig` to `restrictSigALCQ O C₀ D₀ sig`. -/
noncomputable def ofOntology (O : ALCQOntology ℕ ℕ) (C₀ D₀ : Concept ℕ ℕ)
    (sig : Signature ℕ ℕ) : ALCQQuery := by
  classical
  let cis := O.cis.toList
  let sigC := ((alcqAtoms O C₀ D₀).filter (fun A => A ∈ sig.concepts)).toList
  let sigR := ((alcqRoles O C₀ D₀).filter (fun r => r ∈ sig.roles)).toList
  have hOeq : (⟨cis.toFinset⟩ : ALCQOntology ℕ ℕ) = O := by
    ext ci; simp [cis]
  exact
    { cis := cis
      C₀ := C₀
      D₀ := D₀
      sigC := sigC
      sigR := sigR
      cis_nodup := Finset.nodup_toList _
      sigC_nodup := Finset.nodup_toList _
      sigR_nodup := Finset.nodup_toList _
      sigC_sub := fun A hA => by
        rw [hOeq]
        exact (Finset.mem_filter.mp (Finset.mem_toList.mp hA)).1
      sigR_sub := fun r hr => by
        rw [hOeq]
        exact (Finset.mem_filter.mp (Finset.mem_toList.mp hr)).1 }

theorem ofOntology_toOntology (O : ALCQOntology ℕ ℕ) (C₀ D₀ : Concept ℕ ℕ)
    (sig : Signature ℕ ℕ) : (ofOntology O C₀ D₀ sig).toOntology = O := by
  ext x; simp [ofOntology, toOntology]

theorem ofOntology_toSignature (O : ALCQOntology ℕ ℕ) (C₀ D₀ : Concept ℕ ℕ)
    (sig : Signature ℕ ℕ) :
    (ofOntology O C₀ D₀ sig).toSignature = restrictSigALCQ O C₀ D₀ sig := by
  classical
  ext x
  · simp [ofOntology, toSignature, restrictSigALCQ]
  · simp [ofOntology, toSignature, restrictSigALCQ]

theorem ofOntology_C₀ (O : ALCQOntology ℕ ℕ) (C₀ D₀ : Concept ℕ ℕ) (sig : Signature ℕ ℕ) :
    (ofOntology O C₀ D₀ sig).C₀ = C₀ := by
  simp [ofOntology]

theorem ofOntology_D₀ (O : ALCQOntology ℕ ℕ) (C₀ D₀ : Concept ℕ ℕ) (sig : Signature ℕ ℕ) :
    (ofOntology O C₀ D₀ sig).D₀ = D₀ := by
  simp [ofOntology]

end ALCQQuery

/-- Canonical injective binary encoding of `ALCQQuery`. -/
def encALCQQuery : ALCQQuery ↪ List Bool :=
  ⟨fun q => encRawALCQ q.toRaw, encRawALCQ.injective.comp ALCQQuery.toRaw_injective⟩

theorem encALCQQuery_apply (q : ALCQQuery) :
    encALCQQuery q = encRawALCQ q.toRaw := by
  simp [encALCQQuery]

/-! ### Encoding Length and Quantitative Subconcept Bounds -/

private theorem finset_sum_union_le' {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) (f : α → ℕ) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  omega

private theorem finset_sum_biUnion_le' {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (finset_sum_union_le' (t a) (s.biUnion t) f).trans (Nat.add_le_add_left ih _)

/-- The binary encoding length of `q : ALCQQuery` is linear in `q.wordSize + 1`. -/
theorem length_encALCQQuery_le (q : ALCQQuery) :
    (encALCQQuery q).length ≤ 1600 * (q.wordSize + 1) := by
  rw [encALCQQuery_apply]
  simp only [ALCQQuery.toRaw, length_encPair]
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
  have hWS : q.wordSize = (∑ ci ∈ q.toOntology.cis, (ci.lhs.wordSize + ci.rhs.wordSize + 1)) +
      q.C₀.wordSize + q.D₀.wordSize := by
    rw [ALCQQuery.wordSize_eq, ALCQOntology.wordSize_eq]
  have hSigCLen : (encList encNat q.sigC).length ≤ 3 * q.wordSize := by
    rw [length_encList, list_sum_map_eq_finset_sum q.sigC q.sigC_nodup]
    have hsub : q.sigC.toFinset ⊆ alcqAtoms q.toOntology q.C₀ q.D₀ := fun A hA =>
      q.sigC_sub A (List.mem_toFinset.mp hA)
    have h1 := Finset.sum_le_sum_of_subset (f := fun A => 2 * (encNat A).length + 1) hsub
    have h2 : ∑ A ∈ alcqAtoms q.toOntology q.C₀ q.D₀, (2 * (encNat A).length + 1) ≤
        3 * q.wordSize := by
      unfold alcqAtoms
      have hu1 := finset_sum_union_le'
        (q.C₀.atoms ∪ q.D₀.atoms)
        (q.toOntology.cis.biUnion fun ci => ci.lhs.atoms ∪ ci.rhs.atoms)
        (fun A => 2 * (encNat A).length + 1)
      have hu2 := finset_sum_union_le' q.C₀.atoms q.D₀.atoms (fun A => 2 * (encNat A).length + 1)
      have hb : ∑ A ∈ q.toOntology.cis.biUnion (fun ci => ci.lhs.atoms ∪ ci.rhs.atoms),
            (2 * (encNat A).length + 1) ≤
          ∑ ci ∈ q.toOntology.cis, 3 * (ci.lhs.wordSize + ci.rhs.wordSize + 1) := by
        refine (finset_sum_biUnion_le' _ _ _).trans (Finset.sum_le_sum fun ci _ => ?_)
        have hu := finset_sum_union_le' ci.lhs.atoms ci.rhs.atoms
          (fun A => 2 * (encNat A).length + 1)
        have hl := sum_atoms_bitLen_le ci.lhs
        have hr := sum_atoms_bitLen_le ci.rhs
        omega
      rw [← Finset.mul_sum] at hb
      have hC := sum_atoms_bitLen_le q.C₀
      have hD := sum_atoms_bitLen_le q.D₀
      omega
    exact h1.trans h2
  have hSigRLen : (encList encNat q.sigR).length ≤ 3 * q.wordSize := by
    rw [length_encList, list_sum_map_eq_finset_sum q.sigR q.sigR_nodup]
    have hsub : q.sigR.toFinset ⊆ alcqRoles q.toOntology q.C₀ q.D₀ := fun r hr =>
      q.sigR_sub r (List.mem_toFinset.mp hr)
    have h1 := Finset.sum_le_sum_of_subset (f := fun r => 2 * (encNat r).length + 1) hsub
    have h2 : ∑ r ∈ alcqRoles q.toOntology q.C₀ q.D₀, (2 * (encNat r).length + 1) ≤
        3 * q.wordSize := by
      unfold alcqRoles
      have hu1 := finset_sum_union_le'
        (q.C₀.roles ∪ q.D₀.roles)
        (q.toOntology.cis.biUnion fun ci => ci.lhs.roles ∪ ci.rhs.roles)
        (fun r => 2 * (encNat r).length + 1)
      have hu2 := finset_sum_union_le' q.C₀.roles q.D₀.roles (fun r => 2 * (encNat r).length + 1)
      have hbc : ∑ r ∈ q.toOntology.cis.biUnion (fun ci => ci.lhs.roles ∪ ci.rhs.roles),
            (2 * (encNat r).length + 1) ≤
          ∑ ci ∈ q.toOntology.cis, 3 * (ci.lhs.wordSize + ci.rhs.wordSize + 1) := by
        refine (finset_sum_biUnion_le' _ _ _).trans (Finset.sum_le_sum fun ci _ => ?_)
        have hu := finset_sum_union_le' ci.lhs.roles ci.rhs.roles
          (fun r => 2 * (encNat r).length + 1)
        have hl := sum_roles_bitLen_le ci.lhs
        have hr := sum_roles_bitLen_le ci.rhs
        omega
      rw [← Finset.mul_sum] at hbc
      have hC := sum_roles_bitLen_le q.C₀
      have hD := sum_roles_bitLen_le q.D₀
      omega
    exact h1.trans h2
  have hC0Len := length_encConcept_le q.C₀
  have hD0Len := length_encConcept_le q.D₀
  rw [encConcept_apply] at hC0Len hD0Len
  omega

/-- Number-restriction multiplicity factor `n + 1` for `.atLeast n r C` and `1` otherwise. -/
def cardFactor : Concept ℕ ℕ → ℕ
  | .atLeast n _ _ => n + 1
  | _ => 1

@[simp] theorem cardFactor_atLeast (n r : ℕ) (C : Concept ℕ ℕ) :
    cardFactor (.atLeast n r C) = n + 1 := by
  simp [cardFactor]

theorem cardFactor_pos (E : Concept ℕ ℕ) : 1 ≤ cardFactor E := by
  cases E <;> simp [cardFactor]

private theorem finset_prod_union_le {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α)
    (f : α → ℕ) (hf : ∀ x, 1 ≤ f x) :
    ∏ x ∈ s₁ ∪ s₂, f x ≤ (∏ x ∈ s₁, f x) * ∏ x ∈ s₂, f x := by
  have h := Finset.prod_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hpos : 1 ≤ ∏ x ∈ s₁ ∩ s₂, f x := Finset.one_le_prod fun x _ => hf x
  calc ∏ x ∈ s₁ ∪ s₂, f x
      ≤ (∏ x ∈ s₁ ∪ s₂, f x) * ∏ x ∈ s₁ ∩ s₂, f x := Nat.le_mul_of_pos_right _ hpos
    _ = (∏ x ∈ s₁, f x) * ∏ x ∈ s₂, f x := h

private theorem finset_prod_insert_le {α : Type*} [DecidableEq α] (a : α) (s : Finset α)
    (f : α → ℕ) (hf : ∀ x, 1 ≤ f x) :
    ∏ x ∈ insert a s, f x ≤ f a * ∏ x ∈ s, f x := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]
    exact Nat.le_mul_of_pos_left _ (hf a)
  · rw [Finset.prod_insert h]

private theorem finset_prod_biUnion_le {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℕ) (hf : ∀ x, 1 ≤ f x) :
    ∏ x ∈ s.biUnion t, f x ≤ ∏ a ∈ s, ∏ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    exact (finset_prod_union_le (t a) (s.biUnion t) f hf).trans (Nat.mul_le_mul_left _ ih)

private theorem prod_cardFactor_rawSubconcepts_le (C : Concept ℕ ℕ) :
    ∏ E ∈ C.rawSubconcepts, cardFactor E ≤ 2 ^ C.wordSize := by
  induction C with
  | top => simp [cardFactor]
  | atom A =>
    simp only [Concept.rawSubconcepts_atom, Finset.prod_singleton, cardFactor]
    exact Nat.one_le_two_pow
  | neg C ih =>
    rw [Concept.rawSubconcepts_neg, Concept.wordSize_neg]
    calc ∏ E ∈ insert C.neg C.rawSubconcepts, cardFactor E
        ≤ cardFactor C.neg * ∏ E ∈ C.rawSubconcepts, cardFactor E :=
          finset_prod_insert_le _ _ _ cardFactor_pos
      _ = ∏ E ∈ C.rawSubconcepts, cardFactor E := by simp [cardFactor]
      _ ≤ 2 ^ C.wordSize := ih
      _ ≤ 2 ^ (C.wordSize + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  | and C D ihC ihD =>
    rw [Concept.rawSubconcepts_and, Concept.wordSize_and]
    calc ∏ E ∈ insert (Concept.and C D) (C.rawSubconcepts ∪ D.rawSubconcepts), cardFactor E
        ≤ cardFactor (Concept.and C D) * ∏ E ∈ C.rawSubconcepts ∪ D.rawSubconcepts, cardFactor E :=
          finset_prod_insert_le _ _ _ cardFactor_pos
      _ = ∏ E ∈ C.rawSubconcepts ∪ D.rawSubconcepts, cardFactor E := by simp [cardFactor]
      _ ≤ (∏ E ∈ C.rawSubconcepts, cardFactor E) * ∏ E ∈ D.rawSubconcepts, cardFactor E :=
          finset_prod_union_le _ _ _ cardFactor_pos
      _ ≤ 2 ^ C.wordSize * 2 ^ D.wordSize := Nat.mul_le_mul ihC ihD
      _ = 2 ^ (C.wordSize + D.wordSize) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (C.wordSize + D.wordSize + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  | atLeast n r C ih =>
    rw [Concept.rawSubconcepts_atLeast, Concept.wordSize_atLeast]
    have hn : n + 1 ≤ 2 ^ Concept.bitLen n := Concept.lt_two_pow_bitLen n
    calc ∏ E ∈ insert (Concept.atLeast n r C) C.rawSubconcepts, cardFactor E
        ≤ (n + 1) * ∏ E ∈ C.rawSubconcepts, cardFactor E := by
          simpa [cardFactor] using finset_prod_insert_le _ _ _ cardFactor_pos
      _ ≤ 2 ^ Concept.bitLen n * 2 ^ C.wordSize := Nat.mul_le_mul hn ih
      _ = 2 ^ (Concept.bitLen n + C.wordSize) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (Concept.bitLen n + Concept.bitLen r + C.wordSize + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)

/-- The cardinality of `alcqSub O C₀ D₀` is at most `2 * (‖O‖ + ‖C₀‖ + ‖D₀‖)`. -/
theorem card_alcqSub_le (O : ALCQOntology ℕ ℕ) (C₀ D₀ : Concept ℕ ℕ) :
    (alcqSub O C₀ D₀).card ≤ 2 * (O.wordSize + C₀.wordSize + D₀.wordSize) := by
  have h1 : (alcqSub O C₀ D₀).card ≤ 2 * (alcqRawSub O C₀ D₀).card := by
    rw [alcqSub_eq]
    exact Concept.card_negClosure_le _
  have h2 : (alcqRawSub O C₀ D₀).card ≤ O.wordSize + C₀.wordSize + D₀.wordSize := by
    rw [alcqRawSub_eq, ALCQOntology.wordSize_eq]
    have hu1 := Finset.card_union_le (C₀.rawSubconcepts ∪ D₀.rawSubconcepts)
      (O.cis.biUnion fun ci => ci.lhs.rawSubconcepts ∪ ci.rhs.rawSubconcepts)
    have hu2 := Finset.card_union_le C₀.rawSubconcepts D₀.rawSubconcepts
    have hb : (O.cis.biUnion fun ci => ci.lhs.rawSubconcepts ∪ ci.rhs.rawSubconcepts).card ≤
        ∑ ci ∈ O.cis, (ci.lhs.wordSize + ci.rhs.wordSize + 1) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun ci _ => ?_)
      have hcu := Finset.card_union_le ci.lhs.rawSubconcepts ci.rhs.rawSubconcepts
      have hl := (Concept.card_rawSubconcepts_le_astSize ci.lhs).trans
        (Concept.astSize_le_wordSize ci.lhs)
      have hr := (Concept.card_rawSubconcepts_le_astSize ci.rhs).trans
        (Concept.astSize_le_wordSize ci.rhs)
      omega
    have hC := (Concept.card_rawSubconcepts_le_astSize C₀).trans (Concept.astSize_le_wordSize C₀)
    have hD := (Concept.card_rawSubconcepts_le_astSize D₀).trans (Concept.astSize_le_wordSize D₀)
    omega
  omega

/-- The product of `cardFactor E` (`n + 1` on `.atLeast n r C`, `1` otherwise) over all
`E ∈ alcqSub O C₀ D₀` is at most `2 ^ (O.wordSize + C₀.wordSize + D₀.wordSize)`. -/
theorem prod_atLeast_alcqSub_le (O : ALCQOntology ℕ ℕ) (C₀ D₀ : Concept ℕ ℕ) :
    ∏ E ∈ alcqSub O C₀ D₀, cardFactor E ≤ 2 ^ (O.wordSize + C₀.wordSize + D₀.wordSize) := by
  have hNeg : ∏ E ∈ alcqSub O C₀ D₀, cardFactor E =
      ∏ E ∈ alcqRawSub O C₀ D₀, cardFactor E := by
    refine (Finset.prod_subset (by rw [alcqSub_eq]; exact Concept.subset_negClosure _) ?_).symm
    intro E hE hNotRaw
    rw [alcqSub_eq] at hE
    cases E with
    | atLeast n r C =>
      have hRaw := Concept.mem_of_mem_negClosure_not_neg
        (fun F hF => alcqRawSub_sub hF (Concept.mem_rawSubconcepts_neg F))
        (fun F h => by cases h) hE
      exact False.elim (hNotRaw hRaw)
    | _ => simp [cardFactor]
  rw [hNeg, alcqRawSub_eq, ALCQOntology.wordSize_eq]
  have hb : ∏ E ∈ O.cis.biUnion (fun ci => ci.lhs.rawSubconcepts ∪ ci.rhs.rawSubconcepts),
        cardFactor E ≤
      2 ^ (∑ ci ∈ O.cis, (ci.lhs.wordSize + ci.rhs.wordSize + 1)) := by
    calc ∏ E ∈ O.cis.biUnion (fun ci => ci.lhs.rawSubconcepts ∪ ci.rhs.rawSubconcepts),
            cardFactor E
        ≤ ∏ ci ∈ O.cis, ∏ E ∈ ci.lhs.rawSubconcepts ∪ ci.rhs.rawSubconcepts, cardFactor E :=
          finset_prod_biUnion_le _ _ _ cardFactor_pos
      _ ≤ ∏ ci ∈ O.cis, 2 ^ (ci.lhs.wordSize + ci.rhs.wordSize + 1) := by
          refine Finset.prod_le_prod fun ci _ => ?_
          calc ∏ E ∈ ci.lhs.rawSubconcepts ∪ ci.rhs.rawSubconcepts, cardFactor E
              ≤ (∏ E ∈ ci.lhs.rawSubconcepts, cardFactor E) *
                  ∏ E ∈ ci.rhs.rawSubconcepts, cardFactor E :=
                finset_prod_union_le _ _ _ cardFactor_pos
            _ ≤ 2 ^ ci.lhs.wordSize * 2 ^ ci.rhs.wordSize :=
                Nat.mul_le_mul (prod_cardFactor_rawSubconcepts_le ci.lhs)
                  (prod_cardFactor_rawSubconcepts_le ci.rhs)
            _ = 2 ^ (ci.lhs.wordSize + ci.rhs.wordSize) := (Nat.pow_add 2 _ _).symm
            _ ≤ 2 ^ (ci.lhs.wordSize + ci.rhs.wordSize + 1) :=
                Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      _ = 2 ^ (∑ ci ∈ O.cis, (ci.lhs.wordSize + ci.rhs.wordSize + 1)) := by
          rw [Finset.prod_pow_eq_pow_sum]
  calc ∏ E ∈ C₀.rawSubconcepts ∪ D₀.rawSubconcepts ∪
          O.cis.biUnion (fun ci => ci.lhs.rawSubconcepts ∪ ci.rhs.rawSubconcepts), cardFactor E
      ≤ (∏ E ∈ C₀.rawSubconcepts ∪ D₀.rawSubconcepts, cardFactor E) *
          ∏ E ∈ O.cis.biUnion (fun ci => ci.lhs.rawSubconcepts ∪ ci.rhs.rawSubconcepts),
            cardFactor E :=
        finset_prod_union_le _ _ _ cardFactor_pos
    _ ≤ ((∏ E ∈ C₀.rawSubconcepts, cardFactor E) * ∏ E ∈ D₀.rawSubconcepts, cardFactor E) *
          2 ^ (∑ ci ∈ O.cis, (ci.lhs.wordSize + ci.rhs.wordSize + 1)) :=
        Nat.mul_le_mul (finset_prod_union_le _ _ _ cardFactor_pos) hb
    _ ≤ (2 ^ C₀.wordSize * 2 ^ D₀.wordSize) *
          2 ^ (∑ ci ∈ O.cis, (ci.lhs.wordSize + ci.rhs.wordSize + 1)) :=
        Nat.mul_le_mul_right _
          (Nat.mul_le_mul (prod_cardFactor_rawSubconcepts_le C₀)
            (prod_cardFactor_rawSubconcepts_le D₀))
    _ = 2 ^ ((∑ ci ∈ O.cis, (ci.lhs.wordSize + ci.rhs.wordSize + 1)) +
          C₀.wordSize + D₀.wordSize) := by
        rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega

/-- Every cardinality bound in `alcqSub O C₀ D₀` is at most `2 ^ (‖O‖ + ‖C₀‖ + ‖D₀‖)`. -/
theorem maxCardBound_le_two_pow_wordSize (O : ALCQOntology ℕ ℕ) (C₀ D₀ : Concept ℕ ℕ) :
    maxCardBound (alcqSub O C₀ D₀) ≤ 2 ^ (O.wordSize + C₀.wordSize + D₀.wordSize) := by
  have hprod := prod_atLeast_alcqSub_le O C₀ D₀
  refine maxCardBound_le fun n r C hE => ?_
  have hle : cardFactor (.atLeast n r C) ≤ ∏ F ∈ alcqSub O C₀ D₀, cardFactor F :=
    Finset.single_le_prod (fun F _ => cardFactor_pos F) hE
  have hcf : cardFactor (.atLeast n r C) = n + 1 := rfl
  omega

end Papers.arxiv_2507_15689
