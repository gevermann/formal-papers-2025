module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Ayhan, "Problems and Consequences of
   Bilateral Notions of (Meta-)Derivability", arXiv:2510.14619,
   https://arxiv.org/abs/2510.14619, DOI: https://doi.org/10.1007/s10670-025-01004-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Logics.Kleene.Basic
public import Cslib.Logics.Propositional.Defs
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2510_14619.Defs

/-! # Bilateral BHK and Dual-BHK Semantics

Constructive proof and refutation interpretations for propositional formulas following
Sara Ayhan, *Problems and Consequences of Bilateral Notions of (Meta-)Derivability*
(`arXiv:2510.14619`, Section 2 `paper.md:46–60`, Section 4.1 `paper.md:158–175`, Section 4.3.1
`paper.md:203–247` with Footnotes 20–22, and Section 4.3.2 `paper.md:249–260`).

## Main definitions

- `BilateralInterp`: atomic assignment of constructive proof types and refutation types.
- `BHKProof`: Brouwer–Heyting–Kolmogorov proof clauses `i)–iv)` (`paper.md:48–52`).
- `BHKRefut`: López-Escobar dual BHK refutation clauses `i)^d–iv)^d` (`paper.md:56–60`).
- `ConnexiveRefut`: connexive refutation interpretation of Footnote 21 (`paper.md:233`).
- `CtxProof` and `CtxConnexiveProof`: proofs of a bilateral context `(Γ; Δ)` proving all formulas
  in `Γ` and refuting all formulas in `Δ` (Footnote 22, `paper.md:254`).
- `BilateralInterp.toKleene` and `BilateralInterp.ofKleene`: bridge between consistent bilateral
  BHK interpretations and Kleene's strong three-valued logic `Cslib.Logic.Kleene.Value`.

## Main results

- `bhkProof_bot_isEmpty` and `bhkRefut_top_isEmpty`: clauses `iv)` and `iv)^d`.
- `bhk_disjunction_property` and `bhk_dual_conjunction_property`: constructive disjunction and
  dual conjunction properties (Section 2, `paper.md:36`).
- `bhk_consistent_of_atomic`: atomic mutual exclusivity lifts to all formulas (Section 4.1 &
  Footnote 20).
- `exists_consistent_gap`: non-bivalence under consistency (Background Assumption 2).
- `exists_glut_nontrivial`: independent proof and refutation constructions allow gluts without
  triviality (Section 4.3.2).
- `BilateralInterp.toKleene_and` and `BilateralInterp.toKleene_or`: consistent BHK/dual-BHK
  interpretations induce Kleene three-valued meet/join homomorphisms on conjunction and
  disjunction.
-/

public section

namespace Papers.arxiv_2510_14619

open Cslib.Logic.PL Cslib.Logic.Kleene

universe u v

/-- An atomic bilateral constructive interpretation assigning a type of primitive proofs and a
type of primitive refutations to every propositional atom (Section 2, `paper.md:46,54`). -/
@[ext]
structure BilateralInterp (Atom : Type u) : Type (max u (v + 1)) where
  /-- Type of primitive proofs of an atom. -/
  proof : Atom → Type v
  /-- Type of primitive refutations of an atom. -/
  refut : Atom → Type v

/-- BHK proof clauses `i)–iv)` (Section 2, `paper.md:48–52`). -/
@[expose]
def BHKProof {Atom : Type u} (I : BilateralInterp.{u, v} Atom) : Proposition Atom → Type v
  | .atom p => I.proof p
  | .falsum => PEmpty
  | .and A B => BHKProof I A × BHKProof I B
  | .or A B => BHKProof I A ⊕ BHKProof I B
  | .imp A B => BHKProof I A → BHKProof I B

/-- Dual BHK (López-Escobar, 1972) refutation clauses `i)^d–iv)^d`
(Section 2, `paper.md:56–60`). -/
@[expose]
def BHKRefut {Atom : Type u} (I : BilateralInterp.{u, v} Atom) : Proposition Atom → Type v
  | .atom p => I.refut p
  | .falsum => PUnit
  | .and A B => BHKRefut I A ⊕ BHKRefut I B
  | .or A B => BHKRefut I A × BHKRefut I B
  | .imp A B => BHKProof I A × BHKRefut I B

/-- Connexive refutation clauses (Footnote 21, `paper.md:233`), where a refutation of `A → B`
converts any proof of `A` into a refutation of `B`. -/
@[expose]
def ConnexiveRefut {Atom : Type u} (I : BilateralInterp.{u, v} Atom) : Proposition Atom → Type v
  | .atom p => I.refut p
  | .falsum => PUnit
  | .and A B => ConnexiveRefut I A ⊕ ConnexiveRefut I B
  | .or A B => ConnexiveRefut I A × ConnexiveRefut I B
  | .imp A B => BHKProof I A → ConnexiveRefut I B

/-- Proof or refutation type of a formula indexed by object-level polarity `s : Polarity`. -/
@[expose]
def BHKVal {Atom : Type u} (I : BilateralInterp.{u, v} Atom) :
    Polarity → Proposition Atom → Type v
  | .pos, A => BHKProof I A
  | .neg, A => BHKRefut I A

section BasicProperties

variable {Atom : Type u} (I : BilateralInterp.{u, v} Atom)

/-- Clause `iv)` (`paper.md:51`): there is no proof of `⊥`. -/
theorem bhkProof_bot_isEmpty : IsEmpty (BHKProof I ⊥) :=
  ⟨fun h ↦ PEmpty.elim h⟩

/-- `⊥` is canonically refutable. -/
theorem bhkRefut_bot_nonempty : Nonempty (BHKRefut I ⊥) :=
  ⟨PUnit.unit⟩

/-- Clause `iv)^d` (`paper.md:59`): there is no refutation of `⊤` (`⊥ → ⊥`). -/
theorem bhkRefut_top_isEmpty : IsEmpty (BHKRefut I ⊤) :=
  ⟨fun h ↦ PEmpty.elim h.1⟩

/-- `⊤` (`⊥ → ⊥`) is canonically provable. -/
theorem bhkProof_top_nonempty : Nonempty (BHKProof I ⊤) :=
  ⟨fun h ↦ PEmpty.elim h⟩

/-- Constructive conjunction clause `i)`: a proof of `A ∧ B` exists iff both `A` and `B` have
proofs. -/
theorem bhk_conjunction_proof_iff (A B : Proposition Atom) :
    Nonempty (BHKProof I (.and A B)) ↔ Nonempty (BHKProof I A) ∧ Nonempty (BHKProof I B) :=
  ⟨fun ⟨⟨d, e⟩⟩ ↦ ⟨⟨d⟩, ⟨e⟩⟩, fun ⟨⟨d⟩, ⟨e⟩⟩ ↦ ⟨⟨d, e⟩⟩⟩

/-- Disjunction property under BHK semantics (Section 2, `paper.md:36,49`): `A ∨ B` has a proof
iff `A` has a proof or `B` has a proof. -/
theorem bhk_disjunction_property (A B : Proposition Atom) :
    Nonempty (BHKProof I (.or A B)) ↔ Nonempty (BHKProof I A) ∨ Nonempty (BHKProof I B) := by
  constructor
  · rintro ⟨d | e⟩
    · exact Or.inl ⟨d⟩
    · exact Or.inr ⟨e⟩
  · rintro (h | h)
    · exact h.elim fun d ↦ ⟨Sum.inl d⟩
    · exact h.elim fun e ↦ ⟨Sum.inr e⟩

/-- Dual conjunction property under dual BHK semantics (Section 2, `paper.md:36,56`): `A ∧ B` has
a refutation iff `A` has a refutation or `B` has a refutation. -/
theorem bhk_dual_conjunction_property (A B : Proposition Atom) :
    Nonempty (BHKRefut I (.and A B)) ↔ Nonempty (BHKRefut I A) ∨ Nonempty (BHKRefut I B) := by
  constructor
  · rintro ⟨d | e⟩
    · exact Or.inl ⟨d⟩
    · exact Or.inr ⟨e⟩
  · rintro (h | h)
    · exact h.elim fun d ↦ ⟨Sum.inl d⟩
    · exact h.elim fun e ↦ ⟨Sum.inr e⟩

/-- Dual disjunction clause `ii)^d`: `A ∨ B` has a refutation iff both `A` and `B` have
refutations. -/
theorem bhk_disjunction_refut_iff (A B : Proposition Atom) :
    Nonempty (BHKRefut I (.or A B)) ↔ Nonempty (BHKRefut I A) ∧ Nonempty (BHKRefut I B) :=
  ⟨fun ⟨⟨d, e⟩⟩ ↦ ⟨⟨d⟩, ⟨e⟩⟩, fun ⟨⟨d⟩, ⟨e⟩⟩ ↦ ⟨⟨d, e⟩⟩⟩

/-- Dual implication clause `iii)^d` (`paper.md:58`): `A → B` has a refutation iff `A` has a
proof and `B` has a refutation. -/
theorem bhk_imp_refut_iff (A B : Proposition Atom) :
    Nonempty (BHKRefut I (.imp A B)) ↔ Nonempty (BHKProof I A) ∧ Nonempty (BHKRefut I B) :=
  ⟨fun ⟨⟨d, e⟩⟩ ↦ ⟨⟨d⟩, ⟨e⟩⟩, fun ⟨⟨d⟩, ⟨e⟩⟩ ↦ ⟨⟨d, e⟩⟩⟩

/-- Dual conjunction property for the connexive refutation semantics (Footnote 21). -/
theorem connexive_dual_conjunction_property (A B : Proposition Atom) :
    Nonempty (ConnexiveRefut I (.and A B)) ↔
      Nonempty (ConnexiveRefut I A) ∨ Nonempty (ConnexiveRefut I B) := by
  constructor
  · rintro ⟨d | e⟩
    · exact Or.inl ⟨d⟩
    · exact Or.inr ⟨e⟩
  · rintro (h | h)
    · exact h.elim fun d ↦ ⟨Sum.inl d⟩
    · exact h.elim fun e ↦ ⟨Sum.inr e⟩

/-- Atomic mutual exclusivity (consistency) of a bilateral interpretation: no atom simultaneously
has a proof construction and a refutation construction (Section 4.1, `paper.md:158`; Footnote 20,
`paper.md:232`). -/
def BilateralInterp.IsConsistent : Prop :=
  ∀ p : Atom, ¬ (Nonempty (I.proof p) ∧ Nonempty (I.refut p))

/-- Characterization of atomic mutual exclusivity. -/
theorem BilateralInterp.isConsistent_iff :
    I.IsConsistent ↔ ∀ p : Atom, ¬ (Nonempty (I.proof p) ∧ Nonempty (I.refut p)) :=
  Iff.rfl

/-- Atomic mutual exclusivity lifts by structural induction to all formulas under BHK and dual-BHK
semantics: no formula simultaneously has a proof and a refutation (Section 4.1 & Section 4.3.1,
`paper.md:158,205,232`). -/
theorem bhk_consistent_of_atomic {I : BilateralInterp.{u, v} Atom} (hI : I.IsConsistent) :
    ∀ A : Proposition Atom, ¬ (Nonempty (BHKProof I A) ∧ Nonempty (BHKRefut I A))
  | .atom p => hI p
  | .falsum => fun ⟨⟨h⟩, _⟩ ↦ PEmpty.elim h
  | .and A B => fun ⟨⟨⟨dA, dB⟩⟩, ⟨r⟩⟩ ↦ by
      cases r with
      | inl rA => exact bhk_consistent_of_atomic hI A ⟨⟨dA⟩, ⟨rA⟩⟩
      | inr rB => exact bhk_consistent_of_atomic hI B ⟨⟨dB⟩, ⟨rB⟩⟩
  | .or A B => fun ⟨⟨d⟩, ⟨⟨rA, rB⟩⟩⟩ ↦ by
      cases d with
      | inl dA => exact bhk_consistent_of_atomic hI A ⟨⟨dA⟩, ⟨rA⟩⟩
      | inr dB => exact bhk_consistent_of_atomic hI B ⟨⟨dB⟩, ⟨rB⟩⟩
  | .imp A B => fun ⟨⟨f⟩, ⟨⟨dA, rB⟩⟩⟩ ↦
      bhk_consistent_of_atomic hI B ⟨⟨f dA⟩, ⟨rB⟩⟩

end BasicProperties

/-- A proof of a bilateral context `(Γ; Δ)` proves every assumption `A ∈ Γ` and refutes every
counterassumption `B ∈ Δ` (Footnote 22, `paper.md:254`). -/
@[ext]
structure CtxProof {Atom : Type u} (I : BilateralInterp.{u, v} Atom)
    (ctx : BilateralCtx Atom) : Type (max u v) where
  /-- Proof construction for each assumption in `Γ`. -/
  assump : ∀ A, A ∈ ctx.assumptions → BHKProof I A
  /-- Refutation construction for each counterassumption in `Δ`. -/
  counter : ∀ B, B ∈ ctx.counterassumptions → BHKRefut I B

/-- A proof of a bilateral context `(Γ; Δ)` under the connexive refutation clauses
(Footnotes 21 and 22, `paper.md:233,254`). -/
@[ext]
structure CtxConnexiveProof {Atom : Type u} (I : BilateralInterp.{u, v} Atom)
    (ctx : BilateralCtx Atom) : Type (max u v) where
  /-- Proof construction for each assumption in `Γ`. -/
  assump : ∀ A, A ∈ ctx.assumptions → BHKProof I A
  /-- Connexive refutation construction for each counterassumption in `Δ`. -/
  counter : ∀ B, B ∈ ctx.counterassumptions → ConnexiveRefut I B

namespace CtxProof

variable {Atom : Type u} {I : BilateralInterp.{u, v} Atom}

/-- The canonical proof of the empty bilateral context `(∅; ∅)`. -/
@[expose]
def empty : CtxProof I .empty where
  assump _ h := False.elim (Finset.notMem_empty _ h)
  counter _ h := False.elim (Finset.notMem_empty _ h)

/-- Restrict a context proof along a context inclusion `(Γ₁; Δ₁) ⊆ (Γ₂; Δ₂)`. -/
@[expose]
def weaken {ctx₁ ctx₂ : BilateralCtx Atom} (h : ctx₁.Subset ctx₂) (c : CtxProof I ctx₂) :
    CtxProof I ctx₁ where
  assump A hA := c.assump A ((BilateralCtx.subset_iff.mp h).1 hA)
  counter B hB := c.counter B ((BilateralCtx.subset_iff.mp h).2 hB)

/-- Extend a context proof by inserting an assumption `A` with a proof `d : BHKProof I A`. -/
@[expose]
def extendPos [DecidableEq Atom] {ctx : BilateralCtx Atom} {A : Proposition Atom}
    (d : BHKProof I A) (c : CtxProof I ctx) : CtxProof I (ctx.insertPos A) where
  assump X hX := by
    by_cases hXA : X = A
    · subst hXA
      exact d
    · exact c.assump X ((Finset.mem_insert.mp hX).resolve_left hXA)
  counter B hB := c.counter B hB

/-- Extend a context proof by inserting a counterassumption `A` with a refutation
`r : BHKRefut I A`. -/
@[expose]
def extendNeg [DecidableEq Atom] {ctx : BilateralCtx Atom} {A : Proposition Atom}
    (r : BHKRefut I A) (c : CtxProof I ctx) : CtxProof I (ctx.insertNeg A) where
  assump X hX := c.assump X hX
  counter B hB := by
    by_cases hBA : B = A
    · subst hBA
      exact r
    · exact c.counter B ((Finset.mem_insert.mp hB).resolve_left hBA)

/-- The type of proofs of the empty context `(∅; ∅)` is contractible (equivalent to `PUnit`). -/
def emptyEquivPUnit : CtxProof I .empty ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := CtxProof.empty
  left_inv c := by
    ext A hA
    · exact False.elim (Finset.notMem_empty _ hA)
    · exact False.elim (Finset.notMem_empty _ hA)
  right_inv u := by
    cases u
    rfl

end CtxProof

namespace CtxConnexiveProof

variable {Atom : Type u} {I : BilateralInterp.{u, v} Atom}

/-- The canonical connexive context proof of `(∅; ∅)`. -/
@[expose]
def empty : CtxConnexiveProof I .empty where
  assump _ h := False.elim (Finset.notMem_empty _ h)
  counter _ h := False.elim (Finset.notMem_empty _ h)

/-- The type of connexive proofs of the empty context `(∅; ∅)` is equivalent to `PUnit`. -/
def emptyEquivPUnit : CtxConnexiveProof I .empty ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := CtxConnexiveProof.empty
  left_inv c := by
    ext A hA
    · exact False.elim (Finset.notMem_empty _ hA)
    · exact False.elim (Finset.notMem_empty _ hA)
  right_inv u := by
    cases u
    rfl

end CtxConnexiveProof

section KleeneBridge

variable {Atom : Type u}

/-- Construct a consistent bilateral BHK interpretation from any Kleene three-valued atomic
valuation `v : Atom → Cslib.Logic.Kleene.Value`. -/
@[expose]
def BilateralInterp.ofKleene (v : Atom → Value) : BilateralInterp.{u, 0} Atom where
  proof p := PLift (v p = .true)
  refut p := PLift (v p = .false)

/-- Every interpretation induced by a Kleene three-valued valuation is atomically consistent. -/
theorem BilateralInterp.ofKleene_isConsistent (v : Atom → Value) :
    (BilateralInterp.ofKleene v).IsConsistent := by
  intro p ⟨⟨hp⟩, ⟨hr⟩⟩
  have h1 : v p = .true := hp.down
  have h2 : v p = .false := hr.down
  rw [h1] at h2
  exact Value.noConfusion h2

/-- Extract the Kleene three-valued status (`true` = provable, `false` = refutable, `unknown` =
neither) of a formula under a consistent bilateral BHK interpretation. -/
noncomputable def BilateralInterp.toKleene (I : BilateralInterp.{u, v} Atom)
    (A : Proposition Atom) : Value := by
  classical
  exact if Nonempty (BHKProof I A) then .true
    else if Nonempty (BHKRefut I A) then .false
    else .unknown

/-- Under a consistent interpretation, `toKleene` equals `.true` iff `A` has a BHK proof. -/
theorem BilateralInterp.toKleene_eq_true_iff {I : BilateralInterp.{u, v} Atom}
    (A : Proposition Atom) :
    I.toKleene A = .true ↔ Nonempty (BHKProof I A) := by
  classical
  unfold BilateralInterp.toKleene
  by_cases hp : Nonempty (BHKProof I A)
  · simp [hp]
  · by_cases hr : Nonempty (BHKRefut I A)
    · simp [hp, hr]
    · simp [hp, hr]

/-- Under a consistent interpretation, `toKleene` equals `.false` iff `A` has a dual-BHK
refutation. -/
theorem BilateralInterp.toKleene_eq_false_iff {I : BilateralInterp.{u, v} Atom}
    (hI : I.IsConsistent) (A : Proposition Atom) :
    I.toKleene A = .false ↔ Nonempty (BHKRefut I A) := by
  classical
  unfold BilateralInterp.toKleene
  by_cases hp : Nonempty (BHKProof I A)
  · have hnr : ¬ Nonempty (BHKRefut I A) := fun hr ↦ bhk_consistent_of_atomic hI A ⟨hp, hr⟩
    simp [hp, hnr]
  · by_cases hr : Nonempty (BHKRefut I A)
    · simp [hp, hr]
    · simp [hp, hr]

/-- Under a consistent interpretation, `toKleene` equals `.unknown` iff `A` has neither a proof
nor a refutation (a truth-value / constructibility gap). -/
theorem BilateralInterp.toKleene_eq_unknown_iff {I : BilateralInterp.{u, v} Atom}
    (A : Proposition Atom) :
    I.toKleene A = .unknown ↔ ¬ Nonempty (BHKProof I A) ∧ ¬ Nonempty (BHKRefut I A) := by
  classical
  unfold BilateralInterp.toKleene
  by_cases hp : Nonempty (BHKProof I A)
  · simp [hp]
  · by_cases hr : Nonempty (BHKRefut I A)
    · simp [hp, hr]
    · simp [hp, hr]

/-- For an interpretation induced by `v : Atom → Kleene.Value`, `toKleene` recovers `v` on
atoms. -/
theorem BilateralInterp.toKleene_ofKleene_atom (v : Atom → Value) (p : Atom) :
    (BilateralInterp.ofKleene v).toKleene (.atom p) = v p := by
  have hcons := ofKleene_isConsistent v
  cases hv : v p with
  | true =>
    exact (toKleene_eq_true_iff _).mpr ⟨⟨hv⟩⟩
  | false =>
    exact (toKleene_eq_false_iff hcons _).mpr ⟨⟨hv⟩⟩
  | unknown =>
    refine (toKleene_eq_unknown_iff _).mpr ⟨?_, ?_⟩
    · rintro ⟨⟨h⟩⟩; rw [hv] at h; exact Value.noConfusion h
    · rintro ⟨⟨h⟩⟩; rw [hv] at h; exact Value.noConfusion h

/-- `toKleene` sends `⊥` to `.false`. -/
theorem BilateralInterp.toKleene_bot {I : BilateralInterp.{u, v} Atom} (hI : I.IsConsistent) :
    I.toKleene ⊥ = .false :=
  (toKleene_eq_false_iff hI ⊥).mpr (bhkRefut_bot_nonempty I)

/-- `toKleene` sends `⊤` to `.true`. -/
theorem BilateralInterp.toKleene_top (I : BilateralInterp.{u, v} Atom) :
    I.toKleene ⊤ = .true :=
  (toKleene_eq_true_iff ⊤).mpr (bhkProof_top_nonempty I)

/-- Under any consistent bilateral BHK interpretation, conjunction corresponds to Kleene meet
`⊓` on `Cslib.Logic.Kleene.Value`. -/
theorem BilateralInterp.toKleene_and {I : BilateralInterp.{u, v} Atom} (hI : I.IsConsistent)
    (A B : Proposition Atom) :
    I.toKleene (.and A B) = I.toKleene A ⊓ I.toKleene B := by
  have hT := toKleene_eq_true_iff (I := I)
  have hF := toKleene_eq_false_iff hI
  cases hA : I.toKleene A <;> cases hB : I.toKleene B
  · exact (hT (.and A B)).mpr ((bhk_conjunction_proof_iff I A B).mpr
      ⟨(hT A).mp hA, (hT B).mp hB⟩)
  · exact (hF (.and A B)).mpr ((bhk_dual_conjunction_property I A B).mpr
      (Or.inr ((hF B).mp hB)))
  · refine (toKleene_eq_unknown_iff (.and A B)).mpr ⟨?_, ?_⟩
    · intro h
      have hBp := ((bhk_conjunction_proof_iff I A B).mp h).2
      rw [(hT B).mpr hBp] at hB
      exact Value.noConfusion hB
    · intro h
      rcases (bhk_dual_conjunction_property I A B).mp h with hAr | hBr
      · rw [(hF A).mpr hAr] at hA; exact Value.noConfusion hA
      · rw [(hF B).mpr hBr] at hB; exact Value.noConfusion hB
  · exact (hF (.and A B)).mpr ((bhk_dual_conjunction_property I A B).mpr
      (Or.inl ((hF A).mp hA)))
  · exact (hF (.and A B)).mpr ((bhk_dual_conjunction_property I A B).mpr
      (Or.inl ((hF A).mp hA)))
  · exact (hF (.and A B)).mpr ((bhk_dual_conjunction_property I A B).mpr
      (Or.inl ((hF A).mp hA)))
  · refine (toKleene_eq_unknown_iff (.and A B)).mpr ⟨?_, ?_⟩
    · intro h
      have hAp := ((bhk_conjunction_proof_iff I A B).mp h).1
      rw [(hT A).mpr hAp] at hA
      exact Value.noConfusion hA
    · intro h
      rcases (bhk_dual_conjunction_property I A B).mp h with hAr | hBr
      · rw [(hF A).mpr hAr] at hA; exact Value.noConfusion hA
      · rw [(hF B).mpr hBr] at hB; exact Value.noConfusion hB
  · exact (hF (.and A B)).mpr ((bhk_dual_conjunction_property I A B).mpr
      (Or.inr ((hF B).mp hB)))
  · refine (toKleene_eq_unknown_iff (.and A B)).mpr ⟨?_, ?_⟩
    · intro h
      have hAp := ((bhk_conjunction_proof_iff I A B).mp h).1
      rw [(hT A).mpr hAp] at hA
      exact Value.noConfusion hA
    · intro h
      rcases (bhk_dual_conjunction_property I A B).mp h with hAr | hBr
      · rw [(hF A).mpr hAr] at hA; exact Value.noConfusion hA
      · rw [(hF B).mpr hBr] at hB; exact Value.noConfusion hB

/-- Under any consistent bilateral BHK interpretation, disjunction corresponds to Kleene join
`⊔` on `Cslib.Logic.Kleene.Value`. -/
theorem BilateralInterp.toKleene_or {I : BilateralInterp.{u, v} Atom} (hI : I.IsConsistent)
    (A B : Proposition Atom) :
    I.toKleene (.or A B) = I.toKleene A ⊔ I.toKleene B := by
  have hT := toKleene_eq_true_iff (I := I)
  have hF := toKleene_eq_false_iff hI
  cases hA : I.toKleene A <;> cases hB : I.toKleene B
  · exact (hT (.or A B)).mpr ((bhk_disjunction_property I A B).mpr
      (Or.inl ((hT A).mp hA)))
  · exact (hT (.or A B)).mpr ((bhk_disjunction_property I A B).mpr
      (Or.inl ((hT A).mp hA)))
  · exact (hT (.or A B)).mpr ((bhk_disjunction_property I A B).mpr
      (Or.inl ((hT A).mp hA)))
  · exact (hT (.or A B)).mpr ((bhk_disjunction_property I A B).mpr
      (Or.inr ((hT B).mp hB)))
  · exact (hF (.or A B)).mpr ((bhk_disjunction_refut_iff I A B).mpr
      ⟨(hF A).mp hA, (hF B).mp hB⟩)
  · refine (toKleene_eq_unknown_iff (.or A B)).mpr ⟨?_, ?_⟩
    · intro h
      rcases (bhk_disjunction_property I A B).mp h with hAp | hBp
      · rw [(hT A).mpr hAp] at hA; exact Value.noConfusion hA
      · rw [(hT B).mpr hBp] at hB; exact Value.noConfusion hB
    · intro h
      have hBr := ((bhk_disjunction_refut_iff I A B).mp h).2
      rw [(hF B).mpr hBr] at hB
      exact Value.noConfusion hB
  · exact (hT (.or A B)).mpr ((bhk_disjunction_property I A B).mpr
      (Or.inr ((hT B).mp hB)))
  · refine (toKleene_eq_unknown_iff (.or A B)).mpr ⟨?_, ?_⟩
    · intro h
      rcases (bhk_disjunction_property I A B).mp h with hAp | hBp
      · rw [(hT A).mpr hAp] at hA; exact Value.noConfusion hA
      · rw [(hT B).mpr hBp] at hB; exact Value.noConfusion hB
    · intro h
      have hAr := ((bhk_disjunction_refut_iff I A B).mp h).1
      rw [(hF A).mpr hAr] at hA
      exact Value.noConfusion hA
  · refine (toKleene_eq_unknown_iff (.or A B)).mpr ⟨?_, ?_⟩
    · intro h
      rcases (bhk_disjunction_property I A B).mp h with hAp | hBp
      · rw [(hT A).mpr hAp] at hA; exact Value.noConfusion hA
      · rw [(hT B).mpr hBp] at hB; exact Value.noConfusion hB
    · intro h
      have hAr := ((bhk_disjunction_refut_iff I A B).mp h).1
      rw [(hF A).mpr hAr] at hA
      exact Value.noConfusion hA

end KleeneBridge

section Witnesses

/-- Background Assumption 2 (`paper.md:170`): there exists a non-degenerate consistent bilateral
interpretation on `Fin 2` in which one atom is proved and another atom is neither proved nor
refuted (a genuine constructibility gap). -/
theorem exists_consistent_gap :
    ∃ (I : BilateralInterp.{0, 0} (Fin 2)),
      I.IsConsistent ∧
      Nonempty (BHKProof I (.atom 0)) ∧
      ¬ Nonempty (BHKProof I (.atom 1)) ∧
      ¬ Nonempty (BHKRefut I (.atom 1)) := by
  let v : Fin 2 → Value := fun i ↦ if i = 0 then .true else .unknown
  refine ⟨BilateralInterp.ofKleene v, BilateralInterp.ofKleene_isConsistent v, ?_, ?_, ?_⟩
  · exact ⟨⟨rfl⟩⟩
  · rintro ⟨⟨h⟩⟩; exact Value.noConfusion h
  · rintro ⟨⟨h⟩⟩; exact Value.noConfusion h

/-- Section 4.3.2 (`paper.md:258`): when proofs and refutations are independent constructions,
an interpretation can assign both a proof and a refutation to the same atom (`atom 0`) without
trivializing the system (`⊥` remains unprovable, `⊤` remains unrefutable, and `atom 1` remains
neither provable nor refutable). -/
theorem exists_glut_nontrivial :
    ∃ (I : BilateralInterp.{0, 0} (Fin 2)),
      Nonempty (BHKProof I (.atom 0)) ∧
      Nonempty (BHKRefut I (.atom 0)) ∧
      IsEmpty (BHKProof I ⊥) ∧
      IsEmpty (BHKRefut I ⊤) ∧
      ¬ Nonempty (BHKProof I (.atom 1)) ∧
      ¬ Nonempty (BHKRefut I (.atom 1)) := by
  let I : BilateralInterp.{0, 0} (Fin 2) :=
    { proof := fun i ↦ PLift (i = 0)
      refut := fun i ↦ PLift (i = 0) }
  refine ⟨I, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩, bhkProof_bot_isEmpty I, bhkRefut_top_isEmpty I, ?_, ?_⟩
  · rintro ⟨⟨h⟩⟩; exact Fin.zero_ne_one h.symm
  · rintro ⟨⟨h⟩⟩; exact Fin.zero_ne_one h.symm

end Witnesses

end Papers.arxiv_2510_14619
