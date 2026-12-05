module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Karniel, Michael Kaminski,
   "Many-Valued Modal Logic", arXiv:2501.00489, https://arxiv.org/abs/2501.00489, DOI:
   https://doi.org/10.4204/EPTCS.415.13. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2501_00489.SyntaxSemantics
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Many-Valued Modal Logic: Sequent Calculus, Derived Rules, and Soundness

Gentzen-like labelled sequent calculus for Karniel and Kaminski's many-valued modal logic `mv-K`
and its extensions (`mv-D`, `mv-T`, `mv-K4`, `mv-S4`, `mv-B`, `mv-S5`), mutual derivability of
cut and resolution, derived multi-shift rules, Section 2 derivation examples, and soundness with
respect to many-valued Kripke models, formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_00489.Derivable`, `Papers.arxiv_2501_00489.MVKDerivable`: labelled
  sequent derivations with axiom set `Ax` and theory `Th`.
- `Papers.arxiv_2501_00489.DerivableNoCut`, `Papers.arxiv_2501_00489.DerivableNoRes`,
  `Papers.arxiv_2501_00489.derivable_iff_derivableNoCut`,
  `Papers.arxiv_2501_00489.derivable_iff_derivableNoRes`: mutual derivability of cut and
  resolution.
- `Papers.arxiv_2501_00489.Derivable.allLabels`,
  `Papers.arxiv_2501_00489.Derivable.multiShift`,
  `Papers.arxiv_2501_00489.Derivable.superMultiShift`,
  `Papers.arxiv_2501_00489.Derivable.superMultiShift_fintype`,
  `Papers.arxiv_2501_00489.Derivable.superMultiShift_finset`,
  `Papers.arxiv_2501_00489.Derivable.superMultiShift_finset_const`: derived multi-shift rules.
- `Papers.arxiv_2501_00489.example1_box_le_dia`,
  `Papers.arxiv_2501_00489.example1_dia_ge_box`,
  `Papers.arxiv_2501_00489.example2_box_top`,
  `Papers.arxiv_2501_00489.example3_dead_end_box`,
  `Papers.arxiv_2501_00489.example3_dead_end_dia`,
  `Papers.arxiv_2501_00489.example4_lukasiewicz3_modal_k`: worked derivations in `mv-K`.
- `Papers.arxiv_2501_00489.Derivable.sound`, `Papers.arxiv_2501_00489.MVKDerivable.sound`,
  `Papers.arxiv_2501_00489.extTotal`, `Papers.arxiv_2501_00489.extRefl₁`,
  `Papers.arxiv_2501_00489.extRefl₂`, `Papers.arxiv_2501_00489.extTrans₁`,
  `Papers.arxiv_2501_00489.extTrans₂`, `Papers.arxiv_2501_00489.extSymm₁`,
  `Papers.arxiv_2501_00489.extSymm₂`, `Papers.arxiv_2501_00489.extEuclid₁`,
  `Papers.arxiv_2501_00489.extEuclid₂`, `Papers.arxiv_2501_00489.extAxioms`,
  `Papers.arxiv_2501_00489.LogicDerivable`, `Papers.arxiv_2501_00489.LogicDerivable.sound`:
  extension axioms and soundness theorems.

## Source correspondence

- Section 2: `mv-K` axioms and rules (eqs. 3–14), mutual derivability of cut
  and resolution, multi-shift and generalized multi-shift rules, Examples 2–5, and Theorem 6
  (`\label{t: main}`, soundness).
- Section 4: extension axiom schemes (eqs. 25–33) for `mv-D`, `mv-T`,
  `mv-K4`, `mv-S4`, `mv-B`, and `mv-S5`, Definition 20, and Theorem 21
  (`\label{t: extensions}`, soundness).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_00489

universe uV uC uP uW

section SequentCalculus

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Labelled sequent derivability `Derivable Ax Th s`, representing derivability of `s` from
logical extension axioms `Ax` and non-logical hypothesis sequents `Th` in `mv-K`. -/
inductive Derivable (Ax Th : Set (Sequent S P)) : Sequent S P → Prop where
  | mem_th {s : Sequent S P} : s ∈ Th → Derivable Ax Th s
  | mem_ax {s : Sequent S P} : s ∈ Ax → Derivable Ax Th s
  | ordinary (φ : Formula S P) (k : V) :
      Derivable Ax Th (Sequent.singleton (φ, k) (φ, k))
  | table (c : S.Conn) (args : Fin (S.arity c) → Formula S P) (k : Fin (S.arity c) → V) :
      Derivable Ax Th
        ⟨Set.range (fun i ↦ (args i, k i)), Set.finite_range _,
          {(Formula.conn c args, S.table c k)}, Set.finite_singleton _⟩
  | mvk1 {φ : Formula S P} {k : V} {Γ : Set (LabelledFormula S P)} (hΓ : Γ.Finite)
      (hk : k ≠ ⊤) :
      Derivable Ax Th
        ⟨{(φ, k)}, Set.finite_singleton _, crossSet Γ, crossSet_finite hΓ⟩ →
      Derivable Ax Th ⟨insert (.box φ, k) Γ, hΓ.insert _, ∅, Set.finite_empty⟩
  | mvk2 {φ : Formula S P} {k : V} {Γ : Set (LabelledFormula S P)} (hΓ : Γ.Finite)
      (hk : k ≠ ⊥) :
      Derivable Ax Th
        ⟨{(φ, k)}, Set.finite_singleton _, crossSet Γ, crossSet_finite hΓ⟩ →
      Derivable Ax Th ⟨insert (.dia φ, k) Γ, hΓ.insert _, ∅, Set.finite_empty⟩
  | leftShift {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (φ : Formula S P) (k : V) :
      Derivable Ax Th ⟨insert (φ, k) Γ, hΓ.insert _, Δ, hΔ⟩ →
      Derivable Ax Th
        ⟨Γ, hΓ, Δ ∪ labelSlice φ (complSingleton k), hΔ.union (labelSlice_finite φ _)⟩
  | rightShift {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (φ : Formula S P) {k₁ k₂ : V} (hk : k₁ ≠ k₂) :
      Derivable Ax Th ⟨Γ, hΓ, insert (φ, k₁) Δ, hΔ.insert _⟩ →
      Derivable Ax Th ⟨insert (φ, k₂) Γ, hΓ.insert _, Δ, hΔ⟩
  | leftWeakening {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (lf : LabelledFormula S P) :
      Derivable Ax Th ⟨Γ, hΓ, Δ, hΔ⟩ →
      Derivable Ax Th ⟨insert lf Γ, hΓ.insert _, Δ, hΔ⟩
  | rightWeakening {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (lf : LabelledFormula S P) :
      Derivable Ax Th ⟨Γ, hΓ, Δ, hΔ⟩ →
      Derivable Ax Th ⟨Γ, hΓ, insert lf Δ, hΔ.insert _⟩
  | cut {Γ₁ Γ₂ Δ₁ Δ₂ : Set (LabelledFormula S P)}
      (hΓ₁ : Γ₁.Finite) (hΓ₂ : Γ₂.Finite) (hΔ₁ : Δ₁.Finite) (hΔ₂ : Δ₂.Finite)
      (lf : LabelledFormula S P) :
      Derivable Ax Th ⟨Γ₁, hΓ₁, insert lf Δ₁, hΔ₁.insert _⟩ →
      Derivable Ax Th ⟨insert lf Γ₂, hΓ₂.insert _, Δ₂, hΔ₂⟩ →
      Derivable Ax Th ⟨Γ₁ ∪ Γ₂, hΓ₁.union hΓ₂, Δ₁ ∪ Δ₂, hΔ₁.union hΔ₂⟩
  | resolution {Γ₁ Γ₂ Δ₁ Δ₂ : Set (LabelledFormula S P)}
      (hΓ₁ : Γ₁.Finite) (hΓ₂ : Γ₂.Finite) (hΔ₁ : Δ₁.Finite) (hΔ₂ : Δ₂.Finite)
      (φ : Formula S P) {k₁ k₂ : V} (hk : k₁ ≠ k₂) :
      Derivable Ax Th ⟨Γ₁, hΓ₁, insert (φ, k₁) Δ₁, hΔ₁.insert _⟩ →
      Derivable Ax Th ⟨Γ₂, hΓ₂, insert (φ, k₂) Δ₂, hΔ₂.insert _⟩ →
      Derivable Ax Th ⟨Γ₁ ∪ Γ₂, hΓ₁.union hΓ₂, Δ₁ ∪ Δ₂, hΔ₁.union hΔ₂⟩

/-- Derivability `Σ ⊢ Γ → Δ` in the minimal many-valued modal logic `mv-K`. -/
abbrev MVKDerivable (Th : Set (Sequent S P)) (s : Sequent S P) : Prop :=
  Derivable ∅ Th s

namespace Derivable

theorem cast {Ax Th : Set (Sequent S P)} {s₁ s₂ : Sequent S P}
    (h : Derivable Ax Th s₁)
    (hΓ : s₁.antecedent = s₂.antecedent) (hΔ : s₁.succedent = s₂.succedent) :
    Derivable Ax Th s₂ :=
  Sequent.ext hΓ hΔ ▸ h

theorem mono {Ax₁ Ax₂ Th₁ Th₂ : Set (Sequent S P)} {s : Sequent S P}
    (hAx : Ax₁ ⊆ Ax₂) (hTh : Th₁ ⊆ Th₂) (h : Derivable Ax₁ Th₁ s) :
    Derivable Ax₂ Th₂ s := by
  induction h with
  | mem_th hs => exact .mem_th (hTh hs)
  | mem_ax hs => exact .mem_ax (hAx hs)
  | cut hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf _ _ ih₁ ih₂ => exact .cut hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf ih₁ ih₂
  | resolution hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ hk _ _ ih₁ ih₂ =>
    exact .resolution hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ hk ih₁ ih₂
  | _ => first
    | exact .ordinary _ _ | exact .table _ _ _
    | exact .mvk1 ‹_› ‹_› ‹_› | exact .mvk2 ‹_› ‹_› ‹_›
    | exact .leftShift ‹_› ‹_› _ _ ‹_› | exact .rightShift ‹_› ‹_› _ ‹_› ‹_›
    | exact .leftWeakening ‹_› ‹_› _ ‹_› | exact .rightWeakening ‹_› ‹_› _ ‹_›

theorem mono_ax {Ax₁ Ax₂ Th : Set (Sequent S P)} {s : Sequent S P}
    (hAx : Ax₁ ⊆ Ax₂) (h : Derivable Ax₁ Th s) : Derivable Ax₂ Th s :=
  mono hAx Set.Subset.rfl h

theorem mono_th {Ax Th₁ Th₂ : Set (Sequent S P)} {s : Sequent S P}
    (hTh : Th₁ ⊆ Th₂) (h : Derivable Ax Th₁ s) : Derivable Ax Th₂ s :=
  mono Set.Subset.rfl hTh h

theorem leftWeakening_finset {Ax Th : Set (Sequent S P)} (A : Finset (LabelledFormula S P))
    {s : Sequent S P} (h : Derivable Ax Th s) :
    Derivable Ax Th
      ⟨s.antecedent ∪ (A : Set (LabelledFormula S P)),
        s.antecedent_finite.union A.finite_toSet, s.succedent, s.succedent_finite⟩ := by
  classical
  induction A using Finset.induction_on with
  | empty => exact h.cast (by simp) rfl
  | @insert a A _ ih =>
    exact (leftWeakening (s.antecedent_finite.union A.finite_toSet)
      s.succedent_finite a ih).cast (by simp [Set.union_insert]) rfl

theorem rightWeakening_finset {Ax Th : Set (Sequent S P)} (B : Finset (LabelledFormula S P))
    {s : Sequent S P} (h : Derivable Ax Th s) :
    Derivable Ax Th
      ⟨s.antecedent, s.antecedent_finite,
        s.succedent ∪ (B : Set (LabelledFormula S P)),
        s.succedent_finite.union B.finite_toSet⟩ := by
  classical
  induction B using Finset.induction_on with
  | empty => exact h.cast rfl (by simp)
  | @insert b B _ ih =>
    exact (rightWeakening s.antecedent_finite
      (s.succedent_finite.union B.finite_toSet) b ih).cast rfl (by simp [Set.union_insert])

theorem weakening {Ax Th : Set (Sequent S P)} {s₁ s₂ : Sequent S P}
    (hΓ : s₁.antecedent ⊆ s₂.antecedent) (hΔ : s₁.succedent ⊆ s₂.succedent)
    (h : Derivable Ax Th s₁) : Derivable Ax Th s₂ := by
  classical
  have h₁ := leftWeakening_finset s₂.antecedent_finite.toFinset h
  have h₂ := rightWeakening_finset s₂.succedent_finite.toFinset h₁
  exact h₂.cast (by simpa using Set.union_eq_right.mpr hΓ)
    (by simpa using Set.union_eq_right.mpr hΔ)

theorem leftWeakening_subset {Ax Th : Set (Sequent S P)} {s₁ s₂ : Sequent S P}
    (hΓ : s₁.antecedent ⊆ s₂.antecedent) (hΔ : s₁.succedent = s₂.succedent)
    (h : Derivable Ax Th s₁) : Derivable Ax Th s₂ := weakening hΓ hΔ.subset h

theorem rightWeakening_subset {Ax Th : Set (Sequent S P)} {s₁ s₂ : Sequent S P}
    (hΓ : s₁.antecedent = s₂.antecedent) (hΔ : s₁.succedent ⊆ s₂.succedent)
    (h : Derivable Ax Th s₁) : Derivable Ax Th s₂ := weakening hΓ.subset hΔ h

theorem ordinary_mem {Ax Th : Set (Sequent S P)} {s : Sequent S P} {lf : LabelledFormula S P}
    (hL : lf ∈ s.antecedent) (hR : lf ∈ s.succedent) : Derivable Ax Th s :=
  weakening (Set.singleton_subset_iff.mpr hL) (Set.singleton_subset_iff.mpr hR)
    (.ordinary lf.1 lf.2)

theorem mvk1' {Ax Th : Set (Sequent S P)} {s : Sequent S P} (φ : Formula S P) {k : V}
    (hk : k ≠ ⊤) {Γ : Set (LabelledFormula S P)} (hΓ : Γ.Finite)
    (hsΓ : s.antecedent = insert (.box φ, k) Γ) (hsΔ : s.succedent = ∅)
    (hpre : Derivable Ax Th
      ⟨{(φ, k)}, Set.finite_singleton _, crossSet Γ, crossSet_finite hΓ⟩) :
    Derivable Ax Th s :=
  (mvk1 hΓ hk hpre).cast hsΓ.symm hsΔ.symm

theorem mvk2' {Ax Th : Set (Sequent S P)} {s : Sequent S P} (φ : Formula S P) {k : V}
    (hk : k ≠ ⊥) {Γ : Set (LabelledFormula S P)} (hΓ : Γ.Finite)
    (hsΓ : s.antecedent = insert (.dia φ, k) Γ) (hsΔ : s.succedent = ∅)
    (hpre : Derivable Ax Th
      ⟨{(φ, k)}, Set.finite_singleton _, crossSet Γ, crossSet_finite hΓ⟩) :
    Derivable Ax Th s :=
  (mvk2 hΓ hk hpre).cast hsΓ.symm hsΔ.symm

theorem leftShift' {Ax Th : Set (Sequent S P)} {s₁ s₂ : Sequent S P}
    (h : Derivable Ax Th s₁) (φ : Formula S P) (k : V)
    (hΓ : s₁.antecedent = insert (φ, k) s₂.antecedent)
    (hΔ : s₂.succedent = s₁.succedent ∪ labelSlice φ (complSingleton k)) :
    Derivable Ax Th s₂ :=
  (leftShift s₂.antecedent_finite s₁.succedent_finite φ k (h.cast hΓ rfl)).cast rfl hΔ.symm

theorem rightShift' {Ax Th : Set (Sequent S P)} {s₁ s₂ : Sequent S P}
    (h : Derivable Ax Th s₁) (φ : Formula S P) {k₁ k₂ : V} (hk : k₁ ≠ k₂)
    (hΓ : s₂.antecedent = insert (φ, k₂) s₁.antecedent)
    (hΔ : s₁.succedent = insert (φ, k₁) s₂.succedent) :
    Derivable Ax Th s₂ :=
  (rightShift s₁.antecedent_finite s₂.succedent_finite φ hk (h.cast rfl hΔ)).cast hΓ.symm rfl

theorem cut_seq {Ax Th : Set (Sequent S P)} {s₁ s₂ : Sequent S P}
    (lf : LabelledFormula S P) (h₁ : Derivable Ax Th s₁) (h₂ : Derivable Ax Th s₂) :
    Derivable Ax Th
      ⟨s₁.antecedent ∪ (s₂.antecedent \ {lf}),
        s₁.antecedent_finite.union s₂.antecedent_finite.sdiff,
       (s₁.succedent \ {lf}) ∪ s₂.succedent,
        s₁.succedent_finite.sdiff.union s₂.succedent_finite⟩ := by
  by_cases hR : lf ∈ s₁.succedent
  · by_cases hL : lf ∈ s₂.antecedent
    · exact cut s₁.antecedent_finite s₂.antecedent_finite.sdiff
        s₁.succedent_finite.sdiff s₂.succedent_finite lf
        (h₁.cast rfl (Set.insert_sdiff_self_of_mem hR).symm)
        (h₂.cast (Set.insert_sdiff_self_of_mem hL).symm rfl)
    · exact weakening (fun x hx ↦ Or.inr ⟨hx, fun heq ↦ hL (heq ▸ hx)⟩)
        Set.subset_union_right h₂
  · exact weakening Set.subset_union_left
      (fun x hx ↦ Or.inl ⟨hx, fun heq ↦ hR (heq ▸ hx)⟩) h₁

theorem cut' {Ax Th : Set (Sequent S P)} {s₁ s₂ s : Sequent S P}
    (lf : LabelledFormula S P)
    (hΓ : s₁.antecedent ∪ (s₂.antecedent \ {lf}) ⊆ s.antecedent)
    (hΔ : (s₁.succedent \ {lf}) ∪ s₂.succedent ⊆ s.succedent)
    (h₁ : Derivable Ax Th s₁) (h₂ : Derivable Ax Th s₂) : Derivable Ax Th s :=
  weakening hΓ hΔ (cut_seq lf h₁ h₂)

theorem resolution_seq {Ax Th : Set (Sequent S P)} {s₁ s₂ : Sequent S P}
    (φ : Formula S P) {k₁ k₂ : V} (hk : k₁ ≠ k₂)
    (h₁ : Derivable Ax Th s₁) (h₂ : Derivable Ax Th s₂) :
    Derivable Ax Th
      ⟨s₁.antecedent ∪ s₂.antecedent, s₁.antecedent_finite.union s₂.antecedent_finite,
       (s₁.succedent \ {(φ, k₁)}) ∪ (s₂.succedent \ {(φ, k₂)}),
       s₁.succedent_finite.sdiff.union s₂.succedent_finite.sdiff⟩ := by
  by_cases h₁mem : (φ, k₁) ∈ s₁.succedent
  · by_cases h₂mem : (φ, k₂) ∈ s₂.succedent
    · exact resolution s₁.antecedent_finite s₂.antecedent_finite
        s₁.succedent_finite.sdiff s₂.succedent_finite.sdiff φ hk
        (h₁.cast rfl (Set.insert_sdiff_self_of_mem h₁mem).symm)
        (h₂.cast rfl (Set.insert_sdiff_self_of_mem h₂mem).symm)
    · exact weakening Set.subset_union_right
        (fun x hx ↦ Or.inr ⟨hx, fun heq ↦ h₂mem (heq ▸ hx)⟩) h₂
  · exact weakening Set.subset_union_left
      (fun x hx ↦ Or.inl ⟨hx, fun heq ↦ h₁mem (heq ▸ hx)⟩) h₁

theorem resolution' {Ax Th : Set (Sequent S P)} {s₁ s₂ s : Sequent S P}
    (φ : Formula S P) {k₁ k₂ : V} (hk : k₁ ≠ k₂)
    (hΓ : s₁.antecedent ∪ s₂.antecedent ⊆ s.antecedent)
    (hΔ : (s₁.succedent \ {(φ, k₁)}) ∪ (s₂.succedent \ {(φ, k₂)}) ⊆ s.succedent)
    (h₁ : Derivable Ax Th s₁) (h₂ : Derivable Ax Th s₂) : Derivable Ax Th s :=
  weakening hΓ hΔ (resolution_seq φ hk h₁ h₂)

private theorem rightShift_finset {Ax Th : Set (Sequent S P)}
    (J : Finset V) {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
    (ψ : Formula S P) {k₂ : V} (hk₂ : k₂ ∉ J)
    (h : Derivable Ax Th
      ⟨Γ, hΓ, Δ ∪ labelSlice ψ (J : Set V), hΔ.union (labelSlice_finite ψ _)⟩) :
    Derivable Ax Th ⟨insert (ψ, k₂) Γ, hΓ.insert _, Δ, hΔ⟩ := by
  classical
  induction J using Finset.induction_on generalizing Γ with
  | empty => exact leftWeakening hΓ hΔ (ψ, k₂) (h.cast rfl (by simp))
  | @insert j J hj ih =>
    have hjne : j ≠ k₂ := fun heq ↦ hk₂ (heq ▸ Finset.mem_insert_self j J)
    have hk₂' : k₂ ∉ J := fun hm ↦ hk₂ (Finset.mem_insert_of_mem hm)
    have hΔeq : Δ ∪ labelSlice ψ ((insert j J : Finset V) : Set V) =
        insert (ψ, j) (Δ ∪ labelSlice ψ (J : Set V)) := by
      ext ⟨a, b⟩; simp [mem_labelSlice_iff]; tauto
    have hrs := rightShift hΓ (hΔ.union (labelSlice_finite ψ _)) ψ hjne (h.cast rfl hΔeq)
    exact (ih (hΓ.insert _) hk₂' hrs).cast (Set.insert_idem _ _) rfl

theorem rightShift_slice {Ax Th : Set (Sequent S P)}
    {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
    (ψ : Formula S P) {J : Set V} {k₂ : V} (hk₂ : k₂ ∉ J)
    (h : Derivable Ax Th
      ⟨Γ, hΓ, Δ ∪ labelSlice ψ J, hΔ.union (labelSlice_finite ψ J)⟩) :
    Derivable Ax Th ⟨insert (ψ, k₂) Γ, hΓ.insert _, Δ, hΔ⟩ := by
  classical
  exact rightShift_finset (Set.toFinite J).toFinset hΓ hΔ ψ (by simpa using hk₂)
    (h.cast rfl (by simp))

end Derivable

theorem derivable_eq_mvkDerivable_union {Ax Th : Set (Sequent S P)} {s : Sequent S P} :
    Derivable Ax Th s ↔ MVKDerivable (Ax ∪ Th) s := by
  constructor
  · intro h
    induction h with
    | mem_th hs => exact .mem_th (Or.inr hs)
    | mem_ax hs => exact .mem_th (Or.inl hs)
    | cut hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf _ _ ih₁ ih₂ => exact .cut hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf ih₁ ih₂
    | resolution hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ hk _ _ ih₁ ih₂ =>
      exact .resolution hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ hk ih₁ ih₂
    | _ => first
      | exact .ordinary _ _ | exact .table _ _ _
      | exact .mvk1 ‹_› ‹_› ‹_› | exact .mvk2 ‹_› ‹_› ‹_›
      | exact .leftShift ‹_› ‹_› _ _ ‹_› | exact .rightShift ‹_› ‹_› _ ‹_› ‹_›
      | exact .leftWeakening ‹_› ‹_› _ ‹_› | exact .rightWeakening ‹_› ‹_› _ ‹_›
  · intro h
    induction h with
    | mem_th hs =>
      rcases hs with hAx | hTh
      · exact .mem_ax hAx
      · exact .mem_th hTh
    | mem_ax hs => exact absurd hs (Set.notMem_empty _)
    | cut hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf _ _ ih₁ ih₂ => exact .cut hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf ih₁ ih₂
    | resolution hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ hk _ _ ih₁ ih₂ =>
      exact .resolution hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ hk ih₁ ih₂
    | _ => first
      | exact .ordinary _ _ | exact .table _ _ _
      | exact .mvk1 ‹_› ‹_› ‹_› | exact .mvk2 ‹_› ‹_› ‹_›
      | exact .leftShift ‹_› ‹_› _ _ ‹_› | exact .rightShift ‹_› ‹_› _ ‹_› ‹_›
      | exact .leftWeakening ‹_› ‹_› _ ‹_› | exact .rightWeakening ‹_› ‹_› _ ‹_›

/-- Cut-free variant of `Derivable`, omitting the `cut` rule (retaining `resolution`). -/
inductive DerivableNoCut (Ax Th : Set (Sequent S P)) : Sequent S P → Prop where
  | mem_th {s : Sequent S P} : s ∈ Th → DerivableNoCut Ax Th s
  | mem_ax {s : Sequent S P} : s ∈ Ax → DerivableNoCut Ax Th s
  | ordinary (φ : Formula S P) (k : V) :
      DerivableNoCut Ax Th (Sequent.singleton (φ, k) (φ, k))
  | table (c : S.Conn) (args : Fin (S.arity c) → Formula S P) (k : Fin (S.arity c) → V) :
      DerivableNoCut Ax Th
        ⟨Set.range (fun i ↦ (args i, k i)), Set.finite_range _,
          {(Formula.conn c args, S.table c k)}, Set.finite_singleton _⟩
  | mvk1 {φ : Formula S P} {k : V} {Γ : Set (LabelledFormula S P)} (hΓ : Γ.Finite)
      (hk : k ≠ ⊤) :
      DerivableNoCut Ax Th
        ⟨{(φ, k)}, Set.finite_singleton _, crossSet Γ, crossSet_finite hΓ⟩ →
      DerivableNoCut Ax Th ⟨insert (.box φ, k) Γ, hΓ.insert _, ∅, Set.finite_empty⟩
  | mvk2 {φ : Formula S P} {k : V} {Γ : Set (LabelledFormula S P)} (hΓ : Γ.Finite)
      (hk : k ≠ ⊥) :
      DerivableNoCut Ax Th
        ⟨{(φ, k)}, Set.finite_singleton _, crossSet Γ, crossSet_finite hΓ⟩ →
      DerivableNoCut Ax Th ⟨insert (.dia φ, k) Γ, hΓ.insert _, ∅, Set.finite_empty⟩
  | leftShift {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (φ : Formula S P) (k : V) :
      DerivableNoCut Ax Th ⟨insert (φ, k) Γ, hΓ.insert _, Δ, hΔ⟩ →
      DerivableNoCut Ax Th
        ⟨Γ, hΓ, Δ ∪ labelSlice φ (complSingleton k), hΔ.union (labelSlice_finite φ _)⟩
  | rightShift {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (φ : Formula S P) {k₁ k₂ : V} (hk : k₁ ≠ k₂) :
      DerivableNoCut Ax Th ⟨Γ, hΓ, insert (φ, k₁) Δ, hΔ.insert _⟩ →
      DerivableNoCut Ax Th ⟨insert (φ, k₂) Γ, hΓ.insert _, Δ, hΔ⟩
  | leftWeakening {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (lf : LabelledFormula S P) :
      DerivableNoCut Ax Th ⟨Γ, hΓ, Δ, hΔ⟩ →
      DerivableNoCut Ax Th ⟨insert lf Γ, hΓ.insert _, Δ, hΔ⟩
  | rightWeakening {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (lf : LabelledFormula S P) :
      DerivableNoCut Ax Th ⟨Γ, hΓ, Δ, hΔ⟩ →
      DerivableNoCut Ax Th ⟨Γ, hΓ, insert lf Δ, hΔ.insert _⟩
  | resolution {Γ₁ Γ₂ Δ₁ Δ₂ : Set (LabelledFormula S P)}
      (hΓ₁ : Γ₁.Finite) (hΓ₂ : Γ₂.Finite) (hΔ₁ : Δ₁.Finite) (hΔ₂ : Δ₂.Finite)
      (φ : Formula S P) {k₁ k₂ : V} (hk : k₁ ≠ k₂) :
      DerivableNoCut Ax Th ⟨Γ₁, hΓ₁, insert (φ, k₁) Δ₁, hΔ₁.insert _⟩ →
      DerivableNoCut Ax Th ⟨Γ₂, hΓ₂, insert (φ, k₂) Δ₂, hΔ₂.insert _⟩ →
      DerivableNoCut Ax Th ⟨Γ₁ ∪ Γ₂, hΓ₁.union hΓ₂, Δ₁ ∪ Δ₂, hΔ₁.union hΔ₂⟩

/-- Resolution-free variant of `Derivable`, omitting the `resolution` rule (retaining `cut`). -/
inductive DerivableNoRes (Ax Th : Set (Sequent S P)) : Sequent S P → Prop where
  | mem_th {s : Sequent S P} : s ∈ Th → DerivableNoRes Ax Th s
  | mem_ax {s : Sequent S P} : s ∈ Ax → DerivableNoRes Ax Th s
  | ordinary (φ : Formula S P) (k : V) :
      DerivableNoRes Ax Th (Sequent.singleton (φ, k) (φ, k))
  | table (c : S.Conn) (args : Fin (S.arity c) → Formula S P) (k : Fin (S.arity c) → V) :
      DerivableNoRes Ax Th
        ⟨Set.range (fun i ↦ (args i, k i)), Set.finite_range _,
          {(Formula.conn c args, S.table c k)}, Set.finite_singleton _⟩
  | mvk1 {φ : Formula S P} {k : V} {Γ : Set (LabelledFormula S P)} (hΓ : Γ.Finite)
      (hk : k ≠ ⊤) :
      DerivableNoRes Ax Th
        ⟨{(φ, k)}, Set.finite_singleton _, crossSet Γ, crossSet_finite hΓ⟩ →
      DerivableNoRes Ax Th ⟨insert (.box φ, k) Γ, hΓ.insert _, ∅, Set.finite_empty⟩
  | mvk2 {φ : Formula S P} {k : V} {Γ : Set (LabelledFormula S P)} (hΓ : Γ.Finite)
      (hk : k ≠ ⊥) :
      DerivableNoRes Ax Th
        ⟨{(φ, k)}, Set.finite_singleton _, crossSet Γ, crossSet_finite hΓ⟩ →
      DerivableNoRes Ax Th ⟨insert (.dia φ, k) Γ, hΓ.insert _, ∅, Set.finite_empty⟩
  | leftShift {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (φ : Formula S P) (k : V) :
      DerivableNoRes Ax Th ⟨insert (φ, k) Γ, hΓ.insert _, Δ, hΔ⟩ →
      DerivableNoRes Ax Th
        ⟨Γ, hΓ, Δ ∪ labelSlice φ (complSingleton k), hΔ.union (labelSlice_finite φ _)⟩
  | rightShift {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (φ : Formula S P) {k₁ k₂ : V} (hk : k₁ ≠ k₂) :
      DerivableNoRes Ax Th ⟨Γ, hΓ, insert (φ, k₁) Δ, hΔ.insert _⟩ →
      DerivableNoRes Ax Th ⟨insert (φ, k₂) Γ, hΓ.insert _, Δ, hΔ⟩
  | leftWeakening {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (lf : LabelledFormula S P) :
      DerivableNoRes Ax Th ⟨Γ, hΓ, Δ, hΔ⟩ →
      DerivableNoRes Ax Th ⟨insert lf Γ, hΓ.insert _, Δ, hΔ⟩
  | rightWeakening {Γ Δ : Set (LabelledFormula S P)} (hΓ : Γ.Finite) (hΔ : Δ.Finite)
      (lf : LabelledFormula S P) :
      DerivableNoRes Ax Th ⟨Γ, hΓ, Δ, hΔ⟩ →
      DerivableNoRes Ax Th ⟨Γ, hΓ, insert lf Δ, hΔ.insert _⟩
  | cut {Γ₁ Γ₂ Δ₁ Δ₂ : Set (LabelledFormula S P)}
      (hΓ₁ : Γ₁.Finite) (hΓ₂ : Γ₂.Finite) (hΔ₁ : Δ₁.Finite) (hΔ₂ : Δ₂.Finite)
      (lf : LabelledFormula S P) :
      DerivableNoRes Ax Th ⟨Γ₁, hΓ₁, insert lf Δ₁, hΔ₁.insert _⟩ →
      DerivableNoRes Ax Th ⟨insert lf Γ₂, hΓ₂.insert _, Δ₂, hΔ₂⟩ →
      DerivableNoRes Ax Th ⟨Γ₁ ∪ Γ₂, hΓ₁.union hΓ₂, Δ₁ ∪ Δ₂, hΔ₁.union hΔ₂⟩

private theorem derivableNoCut_cast {Ax Th : Set (Sequent S P)} {s₁ s₂ : Sequent S P}
    (h : DerivableNoCut Ax Th s₁)
    (hΓ : s₁.antecedent = s₂.antecedent) (hΔ : s₁.succedent = s₂.succedent) :
    DerivableNoCut Ax Th s₂ :=
  Sequent.ext hΓ hΔ ▸ h

private theorem derivableNoCut_weakening {Ax Th : Set (Sequent S P)} {s₁ s₂ : Sequent S P}
    (hΓ : s₁.antecedent ⊆ s₂.antecedent) (hΔ : s₁.succedent ⊆ s₂.succedent)
    (h : DerivableNoCut Ax Th s₁) : DerivableNoCut Ax Th s₂ := by
  classical
  have leftFin : ∀ (A : Finset (LabelledFormula S P)) {s : Sequent S P},
      DerivableNoCut Ax Th s →
      DerivableNoCut Ax Th
        ⟨s.antecedent ∪ (A : Set _), s.antecedent_finite.union A.finite_toSet,
         s.succedent, s.succedent_finite⟩ := by
    intro A s hs
    induction A using Finset.induction_on with
    | empty => exact derivableNoCut_cast hs (by simp) rfl
    | @insert a A _ ih =>
      exact derivableNoCut_cast (.leftWeakening (s.antecedent_finite.union A.finite_toSet)
        s.succedent_finite a ih) (by simp [Set.union_insert]) rfl
  have rightFin : ∀ (B : Finset (LabelledFormula S P)) {s : Sequent S P},
      DerivableNoCut Ax Th s →
      DerivableNoCut Ax Th
        ⟨s.antecedent, s.antecedent_finite,
         s.succedent ∪ (B : Set _), s.succedent_finite.union B.finite_toSet⟩ := by
    intro B s hs
    induction B using Finset.induction_on with
    | empty => exact derivableNoCut_cast hs rfl (by simp)
    | @insert b B _ ih =>
      exact derivableNoCut_cast (.rightWeakening s.antecedent_finite
        (s.succedent_finite.union B.finite_toSet) b ih) rfl (by simp [Set.union_insert])
  exact derivableNoCut_cast (rightFin s₂.succedent_finite.toFinset
    (leftFin s₂.antecedent_finite.toFinset h))
    (by simpa using Set.union_eq_right.mpr hΓ)
    (by simpa using Set.union_eq_right.mpr hΔ)

private theorem derivableNoCut_resolve_slice {Ax Th : Set (Sequent S P)}
    (S_rem : Finset V) {Γ₁ Δ₁ : Set (LabelledFormula S P)}
    (hΓ₁ : Γ₁.Finite) (hΔ₁ : Δ₁.Finite) (φ : Formula S P) (k : V)
    (hk : ∀ j ∈ S_rem, j ≠ k)
    (h₁ : DerivableNoCut Ax Th ⟨Γ₁, hΓ₁, insert (φ, k) Δ₁, hΔ₁.insert _⟩) :
    ∀ {Γ₂ Δ₂ : Set (LabelledFormula S P)} (hΓ₂ : Γ₂.Finite) (hΔ₂ : Δ₂.Finite),
      DerivableNoCut Ax Th
        ⟨Γ₂, hΓ₂, Δ₂ ∪ labelSlice φ (S_rem : Set V), hΔ₂.union (labelSlice_finite φ _)⟩ →
      DerivableNoCut Ax Th ⟨Γ₁ ∪ Γ₂, hΓ₁.union hΓ₂, Δ₁ ∪ Δ₂, hΔ₁.union hΔ₂⟩ := by
  classical
  induction S_rem using Finset.induction_on with
  | empty =>
    intro Γ₂ Δ₂ hΓ₂ hΔ₂ h₂
    have h₂' : DerivableNoCut Ax Th ⟨Γ₂, hΓ₂, Δ₂, hΔ₂⟩ := derivableNoCut_cast h₂ rfl (by simp)
    exact derivableNoCut_weakening Set.subset_union_right Set.subset_union_right h₂'
  | @insert j S' hj ih =>
    intro Γ₂ Δ₂ hΓ₂ hΔ₂ h₂
    have hjne : j ≠ k := hk j (Finset.mem_insert_self j S')
    have hk' : ∀ j' ∈ S', j' ≠ k := fun j' hj' ↦ hk j' (Finset.mem_insert_of_mem hj')
    have hΔeq : Δ₂ ∪ labelSlice φ ((insert j S' : Finset V) : Set V) =
        insert (φ, j) (Δ₂ ∪ labelSlice φ (S' : Set V)) := by
      ext ⟨a, b⟩; simp [mem_labelSlice_iff]; tauto
    have hres := DerivableNoCut.resolution hΓ₂ hΓ₁
      (hΔ₂.union (labelSlice_finite φ _)) hΔ₁ φ hjne (derivableNoCut_cast h₂ rfl hΔeq) h₁
    have hresΔ : (Δ₂ ∪ labelSlice φ (S' : Set V)) ∪ Δ₁ =
        (Δ₂ ∪ Δ₁) ∪ labelSlice φ (S' : Set V) := by
      ext x; simp only [Set.mem_union]; tauto
    exact derivableNoCut_cast
      (ih hk' (hΓ₂.union hΓ₁) (hΔ₂.union hΔ₁) (derivableNoCut_cast hres rfl hresΔ))
      (by ext x; simp only [Set.mem_union]; tauto)
      (by ext x; simp only [Set.mem_union]; tauto)

theorem derivable_iff_derivableNoCut {Ax Th : Set (Sequent S P)} {s : Sequent S P} :
    Derivable Ax Th s ↔ DerivableNoCut Ax Th s := by
  classical
  constructor
  · intro h
    induction h with
    | @cut Γ₁ Γ₂ Δ₁ Δ₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf _ _ ih₁ ih₂ =>
      rcases lf with ⟨φ, k⟩
      have h₂' : DerivableNoCut Ax Th
          ⟨Γ₂, hΓ₂, Δ₂ ∪ labelSlice φ ((Set.toFinite (complSingleton k)).toFinset : Set V),
            hΔ₂.union (labelSlice_finite φ _)⟩ :=
        derivableNoCut_cast (DerivableNoCut.leftShift hΓ₂ hΔ₂ φ k ih₂) rfl
          (by ext ⟨ψ, m⟩; simp [mem_labelSlice_iff])
      have hS : ∀ j ∈ (Set.toFinite (complSingleton k)).toFinset, j ≠ k := by
        intro j hj; simpa [mem_complSingleton_iff] using hj
      exact derivableNoCut_resolve_slice (Set.toFinite (complSingleton k)).toFinset
        hΓ₁ hΔ₁ φ k hS ih₁ hΓ₂ hΔ₂ h₂'
    | @resolution Γ₁ Γ₂ Δ₁ Δ₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ k₁ k₂ hk _ _ ih₁ ih₂ =>
      exact .resolution hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ hk ih₁ ih₂
    | _ => first
      | exact .mem_th ‹_› | exact .mem_ax ‹_› | exact .ordinary _ _ | exact .table _ _ _
      | exact .mvk1 ‹_› ‹_› ‹_› | exact .mvk2 ‹_› ‹_› ‹_›
      | exact .leftShift ‹_› ‹_› _ _ ‹_› | exact .rightShift ‹_› ‹_› _ ‹_› ‹_›
      | exact .leftWeakening ‹_› ‹_› _ ‹_› | exact .rightWeakening ‹_› ‹_› _ ‹_›
  · intro h
    induction h with
    | resolution hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ hk _ _ ih₁ ih₂ =>
      exact .resolution hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ hk ih₁ ih₂
    | _ => first
      | exact .mem_th ‹_› | exact .mem_ax ‹_› | exact .ordinary _ _ | exact .table _ _ _
      | exact .mvk1 ‹_› ‹_› ‹_› | exact .mvk2 ‹_› ‹_› ‹_›
      | exact .leftShift ‹_› ‹_› _ _ ‹_› | exact .rightShift ‹_› ‹_› _ ‹_› ‹_›
      | exact .leftWeakening ‹_› ‹_› _ ‹_› | exact .rightWeakening ‹_› ‹_› _ ‹_›

theorem derivable_iff_derivableNoRes {Ax Th : Set (Sequent S P)} {s : Sequent S P} :
    Derivable Ax Th s ↔ DerivableNoRes Ax Th s := by
  constructor
  · intro h
    induction h with
    | cut hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf _ _ ih₁ ih₂ => exact .cut hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf ih₁ ih₂
    | resolution hΓ₁ hΓ₂ hΔ₁ hΔ₂ φ hk _ _ ih₁ ih₂ =>
      exact .cut hΓ₁ hΓ₂ hΔ₁ hΔ₂ (φ, _) ih₁ (.rightShift hΓ₂ hΔ₂ φ hk.symm ih₂)
    | _ => first
      | exact .mem_th ‹_› | exact .mem_ax ‹_› | exact .ordinary _ _ | exact .table _ _ _
      | exact .mvk1 ‹_› ‹_› ‹_› | exact .mvk2 ‹_› ‹_› ‹_›
      | exact .leftShift ‹_› ‹_› _ _ ‹_› | exact .rightShift ‹_› ‹_› _ ‹_› ‹_›
      | exact .leftWeakening ‹_› ‹_› _ ‹_› | exact .rightWeakening ‹_› ‹_› _ ‹_›
  · intro h
    induction h with
    | cut hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf _ _ ih₁ ih₂ => exact .cut hΓ₁ hΓ₂ hΔ₁ hΔ₂ lf ih₁ ih₂
    | _ => first
      | exact .mem_th ‹_› | exact .mem_ax ‹_› | exact .ordinary _ _ | exact .table _ _ _
      | exact .mvk1 ‹_› ‹_› ‹_› | exact .mvk2 ‹_› ‹_› ‹_›
      | exact .leftShift ‹_› ‹_› _ _ ‹_› | exact .rightShift ‹_› ‹_› _ ‹_› ‹_›
      | exact .leftWeakening ‹_› ‹_› _ ‹_› | exact .rightWeakening ‹_› ‹_› _ ‹_›

end SequentCalculus

section DerivedRules

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

namespace Derivable

/-- The universal truth-value partition sequent `→ {φ} × Set.univ`. -/
theorem allLabels {Ax Th : Set (Sequent S P)} (φ : Formula S P) :
    Derivable Ax Th ⟨∅, Set.finite_empty, labelSlice φ Set.univ, labelSlice_finite φ _⟩ := by
  have h₁ : Derivable Ax Th
      ⟨insert (φ, (⊥ : V)) ∅, Set.finite_empty.insert _,
        {(φ, (⊥ : V))}, Set.finite_singleton _⟩ :=
    (ordinary φ (⊥ : V)).cast (by simp) (by simp)
  refine (leftShift Set.finite_empty (Set.finite_singleton _) φ (⊥ : V) h₁).cast rfl ?_
  ext ⟨ψ, k⟩
  simp [mem_labelSlice_iff, mem_complSingleton_iff]
  tauto

/-- Finset-indexed multi-shift rule. -/
theorem multiShift_finset {Ax Th : Set (Sequent S P)} (φ : Formula S P) (K : Finset V)
    (Γ Δ : V → Set (LabelledFormula S P))
    (hΓ : ∀ k ∈ K, (Γ k).Finite) (hΔ : ∀ k ∈ K, (Δ k).Finite)
    (h : ∀ k ∈ K, (hk : k ∈ K) →
      Derivable Ax Th ⟨insert (φ, k) (Γ k), (hΓ k hk).insert _, Δ k, hΔ k hk⟩) :
    Derivable Ax Th
      ⟨⋃ k ∈ (K : Set V), Γ k, K.finite_toSet.biUnion fun k hk ↦ hΓ k hk,
       (⋃ k ∈ (K : Set V), Δ k) ∪ labelSlice φ (K : Set V)ᶜ,
       (K.finite_toSet.biUnion fun k hk ↦ hΔ k hk).union (labelSlice_finite φ _)⟩ := by
  classical
  induction K using Finset.induction_on with
  | empty => exact (allLabels φ).cast (by simp) (by simp)
  | @insert a K ha ih =>
    have hΓ' : ∀ k ∈ K, (Γ k).Finite := fun k hk ↦ hΓ k (Finset.mem_insert_of_mem hk)
    have hΔ' : ∀ k ∈ K, (Δ k).Finite := fun k hk ↦ hΔ k (Finset.mem_insert_of_mem hk)
    have h' : ∀ k ∈ K, (hk : k ∈ K) →
        Derivable Ax Th ⟨insert (φ, k) (Γ k), (hΓ' k hk).insert _, Δ k, hΔ' k hk⟩ :=
      fun k hk _ ↦ h k (Finset.mem_insert_of_mem hk) (Finset.mem_insert_of_mem hk)
    have hΔeq : (⋃ k ∈ (K : Set V), Δ k) ∪ labelSlice φ (K : Set V)ᶜ =
        insert (φ, a)
          ((⋃ k ∈ (K : Set V), Δ k) ∪ labelSlice φ ((insert a K : Finset V) : Set V)ᶜ) := by
      ext ⟨ψ, k⟩
      simp only [Set.mem_union, Set.mem_insert_iff, mem_labelSlice_iff, Set.mem_compl_iff,
        Finset.mem_coe, Finset.mem_insert, not_or, Prod.mk.injEq]
      rcases eq_or_ne k a with rfl | hka
      · simp [ha, or_comm]
      · simp [hka]
    have hih' : Derivable Ax Th
        ⟨⋃ k ∈ (K : Set V), Γ k, K.finite_toSet.biUnion fun k hk ↦ hΓ' k hk,
         insert (φ, a)
           ((⋃ k ∈ (K : Set V), Δ k) ∪ labelSlice φ ((insert a K : Finset V) : Set V)ᶜ),
         ((K.finite_toSet.biUnion fun k hk ↦ hΔ' k hk).union (labelSlice_finite φ _)).insert _⟩ :=
      (ih hΓ' hΔ' h').cast rfl hΔeq
    have ha' := h a (Finset.mem_insert_self a K) (Finset.mem_insert_self a K)
    refine (cut (K.finite_toSet.biUnion fun k hk ↦ hΓ' k hk)
      (hΓ a (Finset.mem_insert_self a K))
      ((K.finite_toSet.biUnion fun k hk ↦ hΔ' k hk).union (labelSlice_finite φ _))
      (hΔ a (Finset.mem_insert_self a K)) (φ, a) hih' ha').cast ?_ ?_
    · ext x
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe, Finset.mem_insert, exists_prop]
      constructor
      · rintro (⟨k, hk, hx⟩ | hx)
        · exact ⟨k, Or.inr hk, hx⟩
        · exact ⟨a, Or.inl rfl, hx⟩
      · rintro ⟨k, rfl | hk, hx⟩
        · exact Or.inr hx
        · exact Or.inl ⟨k, hk, hx⟩
    · ext x
      simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_coe, Finset.mem_insert, exists_prop]
      constructor
      · rintro ((⟨k, hk, hx⟩ | hx) | hx)
        · exact Or.inl ⟨k, Or.inr hk, hx⟩
        · exact Or.inr hx
        · exact Or.inl ⟨a, Or.inl rfl, hx⟩
      · rintro (⟨k, rfl | hk, hx⟩ | hx)
        · exact Or.inr hx
        · exact Or.inl (Or.inl ⟨k, hk, hx⟩)
        · exact Or.inl (Or.inr hx)

/-- Multi-shift rule over an arbitrary subset `K : Set V`. -/
theorem multiShift {Ax Th : Set (Sequent S P)} (φ : Formula S P) (K : Set V)
    (Γ Δ : V → Set (LabelledFormula S P))
    (hΓ : ∀ k ∈ K, (Γ k).Finite) (hΔ : ∀ k ∈ K, (Δ k).Finite)
    (h : ∀ k ∈ K, (hk : k ∈ K) →
      Derivable Ax Th ⟨insert (φ, k) (Γ k), (hΓ k hk).insert _, Δ k, hΔ k hk⟩) :
    Derivable Ax Th
      ⟨⋃ k ∈ K, Γ k, (Set.toFinite K).biUnion fun k hk ↦ hΓ k hk,
       (⋃ k ∈ K, Δ k) ∪ labelSlice φ Kᶜ,
       ((Set.toFinite K).biUnion fun k hk ↦ hΔ k hk).union (labelSlice_finite φ _)⟩ := by
  classical
  have hms := multiShift_finset φ (Set.toFinite K).toFinset Γ Δ
    (fun k hk ↦ hΓ k (by simpa using hk))
    (fun k hk ↦ hΔ k (by simpa using hk))
    (fun k hk _ ↦ h k (by simpa using hk) (by simpa using hk))
  exact hms.cast (by simp) (by simp)

private theorem superMultiShift_aux {Ax Th : Set (Sequent S P)} :
    ∀ (ℓ : ℕ) (φ : Fin ℓ → Formula S P) (K : Fin ℓ → Set V)
      (Γ Δ : (Fin ℓ → V) → Set (LabelledFormula S P))
      (hΓ : ∀ k : Fin ℓ → V, (∀ i, k i ∈ K i) → (Γ k).Finite)
      (hΔ : ∀ k : Fin ℓ → V, (∀ i, k i ∈ K i) → (Δ k).Finite),
      (∀ k : Fin ℓ → V, (hk : ∀ i, k i ∈ K i) →
        Derivable Ax Th
          ⟨Γ k ∪ Set.range (fun i ↦ (φ i, k i)),
            (hΓ k hk).union (Set.finite_range _), Δ k, hΔ k hk⟩) →
      Derivable Ax Th
        ⟨⋃ k ∈ {k : Fin ℓ → V | ∀ i, k i ∈ K i}, Γ k,
          (Set.toFinite _).biUnion fun k hk ↦ hΓ k hk,
         (⋃ k ∈ {k : Fin ℓ → V | ∀ i, k i ∈ K i}, Δ k) ∪
           ⋃ i : Fin ℓ, labelSlice (φ i) (K i)ᶜ,
          ((Set.toFinite _).biUnion fun k hk ↦ hΔ k hk).union
            (Set.finite_iUnion fun _ ↦ labelSlice_finite _ _)⟩
  | 0, φ, K, Γ, Δ, hΓ, hΔ, h => by
    refine (h Fin.elim0 (fun i ↦ Fin.elim0 i)).cast ?_ ?_
    · ext x; simp only [Set.mem_union, Set.mem_range, IsEmpty.exists_iff, or_false,
        Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun hx ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, hx⟩,
        fun ⟨k, _, hk⟩ ↦ by simpa [Subsingleton.elim k Fin.elim0] using hk⟩
    · ext x; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
        IsEmpty.exists_iff, or_false]
      exact ⟨fun hx ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, hx⟩,
        fun ⟨k, _, hk⟩ ↦ by simpa [Subsingleton.elim k Fin.elim0] using hk⟩
  | m + 1, φ, K, Γ, Δ, hΓ, hΔ, h => by
    by_cases hK0 : (K 0).Nonempty
    · let φ' : Fin m → Formula S P := Fin.tail φ
      let K' : Fin m → Set V := Fin.tail K
      let Dom' : Set (Fin m → V) := {k' | ∀ j, k' j ∈ K' j}
      have hconsMem : ∀ (k₀ : V) (k' : Fin m → V),
          k₀ ∈ K 0 → (∀ j, k' j ∈ K' j) →
          ∀ i, Fin.cons (α := fun _ ↦ V) k₀ k' i ∈ K i := by
        intro k₀ k' hk₀ hk' i
        cases i using Fin.cases with
        | zero => exact hk₀
        | succ j => exact hk' j
      have step : ∀ k₀ ∈ K 0, (hk₀ : k₀ ∈ K 0) →
          Derivable Ax Th
            ⟨insert (φ 0, k₀) (⋃ k' ∈ Dom', Γ (Fin.cons (α := fun _ ↦ V) k₀ k')),
              (((Set.toFinite Dom').biUnion fun k' hk' ↦
                hΓ (Fin.cons (α := fun _ ↦ V) k₀ k') (hconsMem k₀ k' hk₀ hk')).insert _),
             (⋃ k' ∈ Dom', Δ (Fin.cons (α := fun _ ↦ V) k₀ k')) ∪
                ⋃ j : Fin m, labelSlice (φ' j) (K' j)ᶜ,
              ((Set.toFinite Dom').biUnion fun k' hk' ↦
                hΔ (Fin.cons (α := fun _ ↦ V) k₀ k') (hconsMem k₀ k' hk₀ hk')).union
                (Set.finite_iUnion fun j ↦ labelSlice_finite _ _)⟩ := by
        intro k₀ _ hk₀
        let Γ' : (Fin m → V) → Set (LabelledFormula S P) :=
          fun k' ↦ insert (φ 0, k₀) (Γ (Fin.cons (α := fun _ ↦ V) k₀ k'))
        have hΓ' : ∀ k', (∀ j, k' j ∈ K' j) → (Γ' k').Finite := fun k' hk' ↦
          (hΓ (Fin.cons (α := fun _ ↦ V) k₀ k') (hconsMem k₀ k' hk₀ hk')).insert _
        have hΔ' : ∀ k', (∀ j, k' j ∈ K' j) →
            (Δ (Fin.cons (α := fun _ ↦ V) k₀ k')).Finite := fun k' hk' ↦
          hΔ (Fin.cons (α := fun _ ↦ V) k₀ k') (hconsMem k₀ k' hk₀ hk')
        have h' : ∀ k', (hk' : ∀ j, k' j ∈ K' j) →
            Derivable Ax Th
              ⟨Γ' k' ∪ Set.range (fun j ↦ (φ' j, k' j)),
                (hΓ' k' hk').union (Set.finite_range _),
                Δ (Fin.cons (α := fun _ ↦ V) k₀ k'), hΔ' k' hk'⟩ := by
          intro k' hk'
          refine (h (Fin.cons (α := fun _ ↦ V) k₀ k') (hconsMem k₀ k' hk₀ hk')).cast ?_ rfl
          ext x
          simp only [Γ', φ', Fin.tail_def, Set.mem_union, Set.mem_insert_iff, Set.mem_range,
            Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]
          tauto
        have ih := superMultiShift_aux m φ' K' Γ'
          (fun k' ↦ Δ (Fin.cons (α := fun _ ↦ V) k₀ k')) hΓ' hΔ' h'
        refine weakening ?_ ?_ ih
        · intro x hx
          simp only [Set.mem_insert_iff, Set.mem_iUnion, exists_prop]
          simp only [Γ', Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Set.mem_insert_iff] at hx
          rcases hx with ⟨k', hk', rfl | hmem⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨k', hk', hmem⟩
        · exact fun _ h ↦ h
      have hms := multiShift (φ 0) (K 0)
        (fun k₀ ↦ ⋃ k' ∈ Dom', Γ (Fin.cons (α := fun _ ↦ V) k₀ k'))
        (fun k₀ ↦ (⋃ k' ∈ Dom', Δ (Fin.cons (α := fun _ ↦ V) k₀ k')) ∪
          ⋃ j : Fin m, labelSlice (φ' j) (K' j)ᶜ)
        (fun k₀ hk₀ ↦ (Set.toFinite Dom').biUnion fun k' hk' ↦
          hΓ (Fin.cons (α := fun _ ↦ V) k₀ k') (hconsMem k₀ k' hk₀ hk'))
        (fun k₀ hk₀ ↦ ((Set.toFinite Dom').biUnion fun k' hk' ↦
          hΔ (Fin.cons (α := fun _ ↦ V) k₀ k') (hconsMem k₀ k' hk₀ hk')).union
            (Set.finite_iUnion fun j ↦ labelSlice_finite _ _))
        step
      refine hms.cast ?_ ?_
      · ext x
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Dom']
        exact ⟨fun ⟨k₀, hk₀, k', hk', hx⟩ ↦
            ⟨Fin.cons (α := fun _ ↦ V) k₀ k', hconsMem k₀ k' hk₀ hk', hx⟩,
          fun ⟨k, hk, hx⟩ ↦
            ⟨k 0, hk 0, Fin.tail k, fun j ↦ hk j.succ, by simpa [Fin.cons_self_tail] using hx⟩⟩
      · ext x
        simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Dom',
          Fin.exists_fin_succ, φ', K', Fin.tail_def, mem_labelSlice_iff]
        constructor
        · rintro (⟨k₀, hk₀, (⟨k', hk', hx⟩ | ⟨j, hx⟩)⟩ | hx)
          · exact Or.inl ⟨Fin.cons (α := fun _ ↦ V) k₀ k', hconsMem k₀ k' hk₀ hk', hx⟩
          · exact Or.inr (Or.inr ⟨j, hx⟩)
          · exact Or.inr (Or.inl hx)
        · rintro (⟨k, hk, hx⟩ | hx | ⟨j, hx⟩)
          · exact Or.inl ⟨k 0, hk 0, Or.inl ⟨Fin.tail k, fun j ↦ hk j.succ,
              by simpa [Fin.cons_self_tail] using hx⟩⟩
          · exact Or.inr hx
          · obtain ⟨k₀, hk₀⟩ := hK0
            exact Or.inl ⟨k₀, hk₀, Or.inr ⟨j, hx⟩⟩
    · have hK0' : K 0 = ∅ := Set.not_nonempty_iff_eq_empty.mp hK0
      refine weakening (Set.empty_subset _) ?_ (allLabels (φ 0))
      intro x hx
      refine Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨0, ?_⟩)
      simpa [hK0'] using hx

/-- Generalized multi-shift rule (`Fin ℓ`-indexed). -/
theorem superMultiShift {Ax Th : Set (Sequent S P)}
    (ℓ : ℕ) (φ : Fin ℓ → Formula S P) (K : Fin ℓ → Set V)
    (Γ Δ : (Fin ℓ → V) → Set (LabelledFormula S P))
    (hΓ : ∀ k : Fin ℓ → V, (∀ i, k i ∈ K i) → (Γ k).Finite)
    (hΔ : ∀ k : Fin ℓ → V, (∀ i, k i ∈ K i) → (Δ k).Finite)
    (h : ∀ k : Fin ℓ → V, (hk : ∀ i, k i ∈ K i) →
      Derivable Ax Th
        ⟨Γ k ∪ Set.range (fun i ↦ (φ i, k i)),
          (hΓ k hk).union (Set.finite_range _), Δ k, hΔ k hk⟩) :
    Derivable Ax Th
      ⟨⋃ k ∈ {k : Fin ℓ → V | ∀ i, k i ∈ K i}, Γ k,
        (Set.toFinite _).biUnion fun k hk ↦ hΓ k hk,
       (⋃ k ∈ {k : Fin ℓ → V | ∀ i, k i ∈ K i}, Δ k) ∪
         ⋃ i : Fin ℓ, labelSlice (φ i) (K i)ᶜ,
        ((Set.toFinite _).biUnion fun k hk ↦ hΔ k hk).union
          (Set.finite_iUnion fun _ ↦ labelSlice_finite _ _)⟩ :=
  superMultiShift_aux ℓ φ K Γ Δ hΓ hΔ h

/-- Generalized multi-shift rule indexed by an arbitrary finite type `ι`. -/
theorem superMultiShift_fintype {Ax Th : Set (Sequent S P)}
    {ι : Type*} [Finite ι] (φ : ι → Formula S P) (K : ι → Set V)
    (Γ Δ : (ι → V) → Set (LabelledFormula S P))
    (hΓ : ∀ k : ι → V, (∀ i, k i ∈ K i) → (Γ k).Finite)
    (hΔ : ∀ k : ι → V, (∀ i, k i ∈ K i) → (Δ k).Finite)
    (h : ∀ k : ι → V, (hk : ∀ i, k i ∈ K i) →
      Derivable Ax Th
        ⟨Γ k ∪ Set.range (fun i ↦ (φ i, k i)),
          (hΓ k hk).union (Set.finite_range _), Δ k, hΔ k hk⟩) :
    Derivable Ax Th
      ⟨⋃ k ∈ {k : ι → V | ∀ i, k i ∈ K i}, Γ k,
        (Set.toFinite _).biUnion fun k hk ↦ hΓ k hk,
       (⋃ k ∈ {k : ι → V | ∀ i, k i ∈ K i}, Δ k) ∪
         ⋃ i : ι, labelSlice (φ i) (K i)ᶜ,
        ((Set.toFinite _).biUnion fun k hk ↦ hΔ k hk).union
          (Set.finite_iUnion fun _ ↦ labelSlice_finite _ _)⟩ := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hms := superMultiShift (Fintype.card ι) (fun j ↦ φ (e.symm j)) (fun j ↦ K (e.symm j))
    (fun k' ↦ Γ (k' ∘ e)) (fun k' ↦ Δ (k' ∘ e))
    (fun k' hk' ↦ hΓ (k' ∘ e) fun i ↦ by simpa using hk' (e i))
    (fun k' hk' ↦ hΔ (k' ∘ e) fun i ↦ by simpa using hk' (e i))
    (fun k' hk' ↦ by
      have hk : ∀ i, (k' ∘ e) i ∈ K i := fun i ↦ by simpa using hk' (e i)
      refine (h (k' ∘ e) hk).cast ?_ rfl
      ext x
      simp only [Set.mem_union, Set.mem_range, Function.comp_apply]
      constructor
      · rintro (hx | ⟨i, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨e i, by simp⟩
      · rintro (hx | ⟨j, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨e.symm j, by simp⟩)
  refine hms.cast ?_ ?_
  · ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨k', hk', hx⟩ ↦ ⟨k' ∘ e, fun i ↦ by simpa using hk' (e i), hx⟩,
      fun ⟨k, hk, hx⟩ ↦
        ⟨k ∘ e.symm, fun j ↦ hk (e.symm j), by simpa [Function.comp_assoc] using hx⟩⟩
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
      mem_labelSlice_iff]
    constructor
    · rintro (⟨k', hk', hx⟩ | ⟨j, hx⟩)
      · exact Or.inl ⟨k' ∘ e, fun i ↦ by simpa using hk' (e i), hx⟩
      · exact Or.inr ⟨e.symm j, hx⟩
    · rintro (⟨k, hk, hx⟩ | ⟨i, hx⟩)
      · exact Or.inl ⟨k ∘ e.symm, fun j ↦ hk (e.symm j), by simpa [Function.comp_assoc] using hx⟩
      · exact Or.inr ⟨e i, by simpa using hx⟩

/-- Generalized multi-shift rule indexed by a `Finset (Formula S P)`. -/
theorem superMultiShift_finset {Ax Th : Set (Sequent S P)} (F : Finset (Formula S P))
    (K : Formula S P → Set V)
    (Γ Δ : (F → V) → Set (LabelledFormula S P))
    (hΓ : ∀ k : F → V, (∀ ψ : F, k ψ ∈ K ψ.1) → (Γ k).Finite)
    (hΔ : ∀ k : F → V, (∀ ψ : F, k ψ ∈ K ψ.1) → (Δ k).Finite)
    (h : ∀ k : F → V, (hk : ∀ ψ : F, k ψ ∈ K ψ.1) →
      Derivable Ax Th
        ⟨Γ k ∪ Set.range (fun ψ : F ↦ (ψ.1, k ψ)),
          (hΓ k hk).union (Set.finite_range _), Δ k, hΔ k hk⟩) :
    Derivable Ax Th
      ⟨⋃ k ∈ {k : F → V | ∀ ψ : F, k ψ ∈ K ψ.1}, Γ k,
        (Set.toFinite _).biUnion fun k hk ↦ hΓ k hk,
       (⋃ k ∈ {k : F → V | ∀ ψ : F, k ψ ∈ K ψ.1}, Δ k) ∪
         ⋃ ψ ∈ F, labelSlice ψ (K ψ)ᶜ,
        ((Set.toFinite _).biUnion fun k hk ↦ hΔ k hk).union
          (F.finite_toSet.biUnion fun _ _ ↦ labelSlice_finite _ _)⟩ := by
  refine (superMultiShift_fintype (fun ψ : F ↦ ψ.1) (fun ψ : F ↦ K ψ.1) Γ Δ hΓ hΔ h).cast
    rfl ?_
  ext x
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
  constructor
  · rintro (hx | ⟨⟨ψ, hψ⟩, hx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨ψ, hψ, hx⟩
  · rintro (hx | ⟨ψ, hψ, hx⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨⟨ψ, hψ⟩, hx⟩

/-- Generalized multi-shift rule over `F : Finset (Formula S P)` with fixed context sequents
`Γ₀` and `Δ₀`. -/
theorem superMultiShift_finset_const {Ax Th : Set (Sequent S P)} (F : Finset (Formula S P))
    (K : Formula S P → Set V) {Γ₀ Δ₀ : Set (LabelledFormula S P)}
    (hΓ₀ : Γ₀.Finite) (hΔ₀ : Δ₀.Finite)
    (h : ∀ k : F → V, (∀ ψ : F, k ψ ∈ K ψ.1) →
      Derivable Ax Th
        ⟨Γ₀ ∪ Set.range (fun ψ : F ↦ (ψ.1, k ψ)),
          hΓ₀.union (Set.finite_range _), Δ₀, hΔ₀⟩) :
    Derivable Ax Th
      ⟨Γ₀, hΓ₀, Δ₀ ∪ ⋃ ψ ∈ F, labelSlice ψ (K ψ)ᶜ,
        hΔ₀.union (F.finite_toSet.biUnion fun _ _ ↦ labelSlice_finite _ _)⟩ := by
  refine weakening ?_ ?_ (superMultiShift_finset F K (fun _ ↦ Γ₀) (fun _ ↦ Δ₀)
    (fun _ _ ↦ hΓ₀) (fun _ _ ↦ hΔ₀) (fun k hk ↦ h k hk))
  · intro x hx
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hx
    exact hx.choose_spec.2
  · rintro x (hx | hx)
    · simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hx
      exact Or.inl hx.choose_spec.2
    · exact Or.inr hx

end Derivable

end DerivedRules

section Section2Examples

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Monotonicity axiom schema `(\Box \varphi, k) \rightarrow (\Diamond \varphi, k)^+` for
`k ≠ ⊤`. -/
theorem example1_box_le_dia (φ : Formula S P) {k : V} (hk : k ≠ ⊤) :
    MVKDerivable (∅ : Set (Sequent S P))
      ⟨{(.box φ, k)}, Set.finite_singleton _,
       labelAtLeast (.dia φ) k, labelAtLeast_finite _ _⟩ := by
  have hstep : ∀ j ∈ Set.Iio k, (hj : j ∈ Set.Iio k) →
      MVKDerivable (∅ : Set (Sequent S P))
        ⟨insert (.dia φ, j) {(.box φ, k)},
          (Set.finite_singleton _).insert _, ∅, Set.finite_empty⟩ := by
    intro j _ (hj : j < k)
    have h₁ : MVKDerivable (∅ : Set (Sequent S P)) (Sequent.singleton (φ, k) (φ, k)) :=
      .ordinary φ k
    have h₂ : MVKDerivable (∅ : Set (Sequent S P))
        ⟨{(φ, k)}, Set.finite_singleton _, crossSet {(.box φ, k), (.dia φ, j)},
         crossSet_finite ((Set.finite_singleton _).insert _)⟩ := by
      refine Derivable.weakening (by simp) ?_ h₁
      intro lf hlf
      rw [Sequent.succedent_singleton, Set.mem_singleton_iff] at hlf; rw [hlf]
      exact ⟨k, j, Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl,
        by rw [complInterval_eq_univ_of_lt hj]; trivial⟩
    exact (Derivable.mvk1 ((Set.finite_singleton _).insert _) hk h₂).cast
      (by ext lf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) rfl
  refine Derivable.weakening ?_ ?_ (Derivable.multiShift (.dia φ) (Set.Iio k)
    (fun _ ↦ {(.box φ, k)}) (fun _ ↦ ∅) (fun _ _ ↦ Set.finite_singleton _)
    (fun _ _ ↦ Set.finite_empty) hstep)
  · intro lf hlf; simp only [Set.mem_iUnion, exists_prop] at hlf; exact hlf.choose_spec.2
  · intro lf hlf; simpa [mem_labelSlice_iff] using hlf

/-- Dual monotonicity axiom schema `(\Diamond \varphi, k) \rightarrow (\Box \varphi, k)^-` for
`k ≠ ⊥`. -/
theorem example1_dia_ge_box (φ : Formula S P) {k : V} (hk : k ≠ ⊥) :
    MVKDerivable (∅ : Set (Sequent S P))
      ⟨{(.dia φ, k)}, Set.finite_singleton _, labelAtMost (.box φ) k, labelAtMost_finite _ _⟩ := by
  have hstep : ∀ j ∈ Set.Ioi k, (hj : j ∈ Set.Ioi k) →
      MVKDerivable (∅ : Set (Sequent S P))
        ⟨insert (.box φ, j) {(.dia φ, k)},
          (Set.finite_singleton _).insert _, ∅, Set.finite_empty⟩ := by
    intro j _ (hj : k < j)
    have h₁ : MVKDerivable (∅ : Set (Sequent S P)) (Sequent.singleton (φ, k) (φ, k)) :=
      .ordinary φ k
    have h₂ : MVKDerivable (∅ : Set (Sequent S P))
        ⟨{(φ, k)}, Set.finite_singleton _, crossSet {(.dia φ, k), (.box φ, j)},
         crossSet_finite ((Set.finite_singleton _).insert _)⟩ := by
      refine Derivable.weakening (by simp) ?_ h₁
      intro lf hlf
      rw [Sequent.succedent_singleton, Set.mem_singleton_iff] at hlf; rw [hlf]
      exact ⟨j, k, Set.mem_insert_of_mem _ rfl, Set.mem_insert _ _,
        by rw [complInterval_eq_univ_of_lt hj]; trivial⟩
    exact (Derivable.mvk2 ((Set.finite_singleton _).insert _) hk h₂).cast
      (by ext lf; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto) rfl
  refine Derivable.weakening ?_ ?_ (Derivable.multiShift (.box φ) (Set.Ioi k)
    (fun _ ↦ {(.dia φ, k)}) (fun _ ↦ ∅) (fun _ _ ↦ Set.finite_singleton _)
    (fun _ _ ↦ Set.finite_empty) hstep)
  · intro lf hlf; simp only [Set.mem_iUnion, exists_prop] at hlf; exact hlf.choose_spec.2
  · intro lf hlf; simpa [mem_labelSlice_iff] using hlf

/-- Boundary sequent `(\Box \varphi, \top) \rightarrow (\Diamond \varphi, \bot),
(\Diamond \varphi, \top)`. -/
theorem example2_box_top (φ : Formula S P) :
    MVKDerivable (∅ : Set (Sequent S P))
      ⟨{(.box φ, ⊤)}, Set.finite_singleton _,
       {(.dia φ, ⊥), (.dia φ, ⊤)}, (Set.finite_singleton _).insert _⟩ := by
  let K : Set V := ({⊥, ⊤} : Set V)ᶜ
  have hstep : ∀ k ∈ K, (hk : k ∈ K) →
      MVKDerivable (∅ : Set (Sequent S P))
        ⟨insert (.dia φ, k) {(.box φ, ⊤)},
          (Set.finite_singleton _).insert _, ∅, Set.finite_empty⟩ := by
    intro k _ hk
    simp only [K, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk
    have h₁' : MVKDerivable (∅ : Set (Sequent S P))
        ⟨{(.dia φ, k)}, Set.finite_singleton _, ∅ ∪ labelSlice (.box φ) (Set.Iic k),
         Set.finite_empty.union (labelSlice_finite _ _)⟩ :=
      (example1_dia_ge_box (S := S) (P := P) φ hk.1).cast rfl
        (by ext ⟨ψ, m⟩; simp [mem_labelSlice_iff])
    have hnot : (⊤ : V) ∉ Set.Iic k := by simpa [top_le_iff] using hk.2
    exact (Derivable.rightShift_slice (Set.finite_singleton _) Set.finite_empty
      (.box φ) hnot h₁').cast (by ext x; simp; tauto) rfl
  refine Derivable.weakening ?_ ?_ (Derivable.multiShift (.dia φ) K
    (fun _ ↦ {(.box φ, ⊤)}) (fun _ ↦ ∅)
    (fun _ _ ↦ Set.finite_singleton _) (fun _ _ ↦ Set.finite_empty) hstep)
  · intro lf hlf; simp only [Set.mem_iUnion, exists_prop] at hlf; exact hlf.choose_spec.2
  · rintro ⟨ψ, m⟩ hlf
    simp only [K, Set.mem_union, Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false,
      and_false, exists_false, false_or, mem_labelSlice_iff, Set.mem_compl_iff, not_not,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hlf ⊢
    rcases hlf with ⟨rfl, rfl | rfl⟩ <;> simp

private theorem example3_allLabels_to_cross {φ ψ : Formula S P} (hbot : (⊥ : V) < ⊤) (i : V) :
    MVKDerivable (∅ : Set (Sequent S P))
      ⟨{(ψ, i)}, Set.finite_singleton _, crossSet {(.box φ, ⊤), (.dia φ, ⊥)},
       crossSet_finite ((Set.finite_singleton _).insert _)⟩ := by
  refine Derivable.weakening (Set.empty_subset _) ?_
    (Derivable.allLabels (Ax := (∅ : Set (Sequent S P))) (Th := ∅) φ)
  rintro ⟨χ, m⟩ hlf
  rw [mem_labelSlice_iff] at hlf; rcases hlf with ⟨rfl, _⟩
  exact ⟨⊤, ⊥, Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl,
    by rw [complInterval_eq_univ_of_lt hbot]; trivial⟩

/-- Dead-end sequent `(\Box \varphi, \top), (\Diamond \varphi, \bot) \rightarrow
(\Box \psi, \top)`. -/
theorem example3_dead_end_box (φ ψ : Formula S P) :
    MVKDerivable (∅ : Set (Sequent S P))
      ⟨{(.box φ, ⊤), (.dia φ, ⊥)}, (Set.finite_singleton _).insert _,
       {(.box ψ, ⊤)}, Set.finite_singleton _⟩ := by
  by_cases hbot : (⊥ : V) < ⊤
  · refine Derivable.weakening ?_ ?_ (Derivable.multiShift (.box ψ) (complSingleton (⊤ : V))
      (fun _ ↦ {(.box φ, ⊤), (.dia φ, ⊥)}) (fun _ ↦ ∅)
      (fun _ _ ↦ (Set.finite_singleton _).insert _) (fun _ _ ↦ Set.finite_empty)
      (fun i _ hi ↦ Derivable.mvk1 ((Set.finite_singleton _).insert _) hi
        (example3_allLabels_to_cross hbot i)))
    · intro lf hlf; simp only [Set.mem_iUnion, exists_prop] at hlf; exact hlf.choose_spec.2
    · intro lf hlf; simpa [mem_labelSlice_iff, Prod.ext_iff] using hlf
  · have hsub : Subsingleton V := ⟨fun a b ↦
      le_antisymm (le_top.trans ((not_lt.mp hbot).trans bot_le))
        (le_top.trans ((not_lt.mp hbot).trans bot_le))⟩
    refine Derivable.weakening (Set.empty_subset _) ?_ (Derivable.allLabels (.box ψ))
    intro lf hlf; rw [mem_labelSlice_iff] at hlf
    exact Set.mem_singleton_iff.mpr (Prod.ext hlf.1 (Subsingleton.elim _ _))

/-- Dual dead-end sequent `(\Box \varphi, \top), (\Diamond \varphi, \bot) \rightarrow
(\Diamond \psi, \bot)`. -/
theorem example3_dead_end_dia (φ ψ : Formula S P) :
    MVKDerivable (∅ : Set (Sequent S P))
      ⟨{(.box φ, ⊤), (.dia φ, ⊥)}, (Set.finite_singleton _).insert _,
       {(.dia ψ, ⊥)}, Set.finite_singleton _⟩ := by
  by_cases hbot : (⊥ : V) < ⊤
  · refine Derivable.weakening ?_ ?_ (Derivable.multiShift (.dia ψ) (complSingleton (⊥ : V))
      (fun _ ↦ {(.box φ, ⊤), (.dia φ, ⊥)}) (fun _ ↦ ∅)
      (fun _ _ ↦ (Set.finite_singleton _).insert _) (fun _ _ ↦ Set.finite_empty)
      (fun i _ hi ↦ Derivable.mvk2 ((Set.finite_singleton _).insert _) hi
        (example3_allLabels_to_cross hbot i)))
    · intro lf hlf; simp only [Set.mem_iUnion, exists_prop] at hlf; exact hlf.choose_spec.2
    · intro lf hlf; simpa [mem_labelSlice_iff, Prod.ext_iff] using hlf
  · have hsub : Subsingleton V := ⟨fun a b ↦
      le_antisymm (le_top.trans ((not_lt.mp hbot).trans bot_le))
        (le_top.trans ((not_lt.mp hbot).trans bot_le))⟩
    refine Derivable.weakening (Set.empty_subset _) ?_ (Derivable.allLabels (.dia ψ))
    intro lf hlf; rw [mem_labelSlice_iff] at hlf
    exact Set.mem_singleton_iff.mpr (Prod.ext hlf.1 (Subsingleton.elim _ _))

/-- Worked derivation of the modal K axiom in three-valued Łukasiewicz modal logic:
`(\Box(p \supset q), 2), (\Box p, 2) \rightarrow (\Box q, 2)`. -/
theorem example4_lukasiewicz3_modal_k (p q : P) :
    MVKDerivable (∅ : Set (Sequent lukasiewicz3Signature P))
      ⟨{(.box (.conn () ![.var p, .var q]), (2 : Fin 3)), (.box (.var p), 2)},
        (Set.finite_singleton _).insert _,
       {(.box (.var q), 2)}, Set.finite_singleton _⟩ := by
  let imp : Formula lukasiewicz3Signature P := .conn () ![.var p, .var q]
  let args : Fin 2 → Formula lukasiewicz3Signature P := ![.var p, .var q]
  have htable : ∀ (a b c : Fin 3),
      lukasiewicz3Signature.table () ![a, b] = c →
      MVKDerivable (∅ : Set (Sequent lukasiewicz3Signature P))
        ⟨{(.var p, a), (.var q, b)}, (Set.finite_singleton _).insert _,
         {(imp, c)}, Set.finite_singleton _⟩ := by
    intro a b c htbl
    refine (Derivable.table (S := lukasiewicz3Signature) (P := P) () args ![a, b]).cast ?_ ?_
    · ext lf; constructor
      · rintro ⟨⟨i, hi⟩, rfl⟩; change i < 2 at hi
        match i with
        | 0 => exact Or.inl rfl
        | 1 => exact Or.inr rfl
        | n + 2 => exact absurd hi (by omega)
      · rintro (rfl | rfl)
        · exact ⟨⟨0, Nat.zero_lt_succ 1⟩, rfl⟩
        · exact ⟨⟨1, Nat.one_lt_two⟩, rfl⟩
    · dsimp only [imp, args]; rw [htbl]
  have h1 := htable 2 0 0 (by decide)
  have h2 := htable 2 1 1 (by decide)
  have hstep3 : ∀ k ∈ complSingleton (2 : Fin 3),
      MVKDerivable (∅ : Set (Sequent lukasiewicz3Signature P))
        ⟨{(.var p, 2), (.var q, k), (imp, 2)},
          ((Set.finite_singleton _).insert _).insert _, ∅, Set.finite_empty⟩ := by
    intro k hk
    rcases Nat.lt_trichotomy k.1 1 with hk0 | hk1 | hk2
    · have hkeq : k = 0 := Fin.ext (Nat.lt_one_iff.mp hk0); subst hkeq
      refine Derivable.rightShift' h1 imp (by decide : (0 : Fin 3) ≠ 2) ?_ (by simp)
      ext lf; simp; tauto
    · have hkeq : k = 1 := Fin.ext hk1; subst hkeq
      refine Derivable.rightShift' h2 imp (by decide : (1 : Fin 3) ≠ 2) ?_ (by simp)
      ext lf; simp; tauto
    · exact absurd (Fin.ext (by omega) : k = 2) hk
  have hstep5 : ∀ k ∈ complSingleton (2 : Fin 3), (hk : k ∈ complSingleton (2 : Fin 3)) →
      MVKDerivable (∅ : Set (Sequent lukasiewicz3Signature P))
        ⟨insert (.box (.var q), k)
          {(.box (.var p), 2), (.dia (.var p), 2), (.box imp, 2), (.dia imp, 2)},
         ((((Set.finite_singleton _).insert _).insert _).insert _).insert _,
         ∅, Set.finite_empty⟩ := by
    intro k _ hk
    have hls1 : MVKDerivable (∅ : Set (Sequent lukasiewicz3Signature P))
        ⟨{(.var q, k), (imp, 2)}, (Set.finite_singleton _).insert _,
         labelSlice (.var p) (complSingleton 2), labelSlice_finite _ _⟩ :=
      Derivable.leftShift' (hstep3 k hk) (.var p) 2 (by ext lf; simp) (by simp)
    have hls2 : MVKDerivable (∅ : Set (Sequent lukasiewicz3Signature P))
        ⟨{(.var q, k)}, Set.finite_singleton _,
         labelSlice (.var p) (complSingleton 2) ∪ labelSlice imp (complSingleton 2),
         (labelSlice_finite _ _).union (labelSlice_finite _ _)⟩ :=
      Derivable.leftShift' hls1 imp 2 (by ext lf; simp; tauto) rfl
    have h4k : MVKDerivable (∅ : Set (Sequent lukasiewicz3Signature P))
        ⟨{(.var q, k)}, Set.finite_singleton _,
         crossSet {(.box (.var p), 2), (.dia (.var p), 2), (.box imp, 2), (.dia imp, 2)},
         crossSet_finite ((((Set.finite_singleton _).insert _).insert _).insert _)⟩ := by
      refine Derivable.weakening (by simp) ?_ hls2
      rintro ⟨ψ, m⟩ (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rw [Set.mem_singleton_iff] at h1; rw [mem_complSingleton_iff] at h2; subst h1
        exact ⟨2, 2, Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_insert _ _),
          by rw [mem_complInterval_iff]; exact Or.inl (lt_of_le_of_ne (Fin.le_last _) h2)⟩
      · rw [Set.mem_singleton_iff] at h1; rw [mem_complSingleton_iff] at h2; subst h1
        exact ⟨2, 2, Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
          Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)),
          by rw [mem_complInterval_iff]; exact Or.inl (lt_of_le_of_ne (Fin.le_last _) h2)⟩
    exact Derivable.mvk1 ((((Set.finite_singleton _).insert _).insert _).insert _) hk h4k
  have hstep9 : ∀ k ∈ complSingleton (2 : Fin 3), (hk : k ∈ complSingleton (2 : Fin 3)) →
      MVKDerivable (∅ : Set (Sequent lukasiewicz3Signature P))
        ⟨insert (.box (.var q), k) {(.box (.var p), 2), (.box imp, 2)},
          ((Set.finite_singleton _).insert _).insert _,
         {(.dia (.var p), 0), (.dia imp, 0)}, (Set.finite_singleton _).insert _⟩ := by
    intro k _ hk
    have h7k : MVKDerivable (∅ : Set (Sequent lukasiewicz3Signature P))
        ⟨{(.box (.var q), k), (.box (.var p), 2), (.box imp, 2), (.dia imp, 2)},
          ((((Set.finite_singleton _).insert _).insert _).insert _),
         {(.dia (.var p), 0)}, Set.finite_singleton _⟩ :=
      Derivable.cut' (.dia (.var p), 2)
        (by intro lf hlf; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_insert_iff] at hlf ⊢; tauto)
        (by
          intro lf hlf
          simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
            Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hlf ⊢
          rcases hlf with ⟨rfl | rfl, hneq⟩
          · rfl
          · exact absurd (by rfl) hneq)
        (example2_box_top (.var p)) (hstep5 k hk hk)
    exact Derivable.cut' (.dia imp, 2)
      (by intro lf hlf; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_insert_iff] at hlf ⊢; tauto)
      (by
        intro lf hlf
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_insert_iff] at hlf ⊢
        rcases hlf with ⟨rfl | rfl, hneq⟩ | rfl
        · exact Or.inr rfl
        · exact absurd (by rfl) hneq
        · exact Or.inl rfl)
      (example2_box_top imp) h7k
  have h10 : MVKDerivable (∅ : Set (Sequent lukasiewicz3Signature P))
      ⟨{(.box (.var p), 2), (.box imp, 2)}, (Set.finite_singleton _).insert _,
       {(.dia (.var p), 0), (.dia imp, 0), (.box (.var q), 2)},
       ((Set.finite_singleton _).insert _).insert _⟩ := by
    refine Derivable.weakening ?_ ?_
      (Derivable.multiShift (.box (.var q)) (complSingleton (2 : Fin 3))
        (fun _ ↦ {(.box (.var p), 2), (.box imp, 2)})
        (fun _ ↦ {(.dia (.var p), 0), (.dia imp, 0)})
        (fun _ _ ↦ (Set.finite_singleton _).insert _)
        (fun _ _ ↦ (Set.finite_singleton _).insert _) hstep9)
    · intro lf hlf; simp only [Set.mem_iUnion, exists_prop] at hlf; exact hlf.choose_spec.2
    · intro lf hlf
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop, mem_labelSlice_iff,
        Set.mem_compl_iff, mem_complSingleton_iff, not_not, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hlf ⊢
      rcases hlf with ⟨_, _, hmem⟩ | ⟨h1, h2⟩
      · tauto
      · exact Or.inr (Or.inr (Prod.ext h1 h2))
  have h12 : MVKDerivable (∅ : Set (Sequent lukasiewicz3Signature P))
      ⟨{(.box (.var p), 2), (.box imp, 2)}, (Set.finite_singleton _).insert _,
       {(.dia imp, 0), (.box (.var q), 2)}, (Set.finite_singleton _).insert _⟩ :=
    Derivable.cut' (.dia (.var p), 0)
      (by intro lf hlf; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_insert_iff] at hlf ⊢; tauto)
      (by
        intro lf hlf
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_insert_iff] at hlf ⊢
        rcases hlf with ⟨rfl | hmem, hneq⟩ | rfl <;>
          [exact absurd rfl hneq; exact hmem; exact Or.inr rfl])
      h10 (example3_dead_end_box (.var p) (.var q))
  exact Derivable.cut' (.dia imp, 0)
    (by intro lf hlf; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_insert_iff] at hlf ⊢; tauto)
    (by
      intro lf hlf
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_insert_iff] at hlf ⊢
      rcases hlf with ⟨rfl | hmem, hneq⟩ | rfl <;>
        [exact absurd rfl hneq; exact hmem; rfl])
    h12 (example3_dead_end_box imp (.var q))

end Section2Examples

section SoundnessAndExtensions

variable {V : Type uV} [LinearOrder V] [Fintype V] [BoundedOrder V]
variable {S : PropSignature.{uC, uV} V} {P : Type uP}

/-- Soundness of `Derivable`: any sequent derivable from `Ax` and `Th` holds in every Kripke model
satisfying `Ax` and `Th`. -/
theorem Derivable.sound (M : KripkeModel.{uW} S P) {Ax Th : Set (Sequent S P)}
    (hAx : M.ModelsTheory Ax) (hTh : M.ModelsTheory Th)
    {s : Sequent S P} (hd : Derivable Ax Th s) : M.ModelsSequent s := by
  induction hd with
  | mem_th hs => exact hTh _ hs
  | mem_ax hs => exact hAx _ hs
  | ordinary φ k => exact fun u hu ↦ ⟨(φ, k), rfl, hu (φ, k) rfl⟩
  | table c args k => exact fun u hu ↦ ⟨(Formula.conn c args, S.table c k), rfl, by
      change M.eval (Formula.conn c args) u = S.table c k
      rw [KripkeModel.eval_conn]; congr 1; funext i; exact hu (args i, k i) ⟨i, rfl⟩⟩
  | @mvk1 φ k Γ hΓ hk _ ih =>
    intro u hu
    have hbox : M.eval (.box φ) u = k := hu (.box φ, k) (Set.mem_insert _ _)
    obtain ⟨v, hv, hvval⟩ := KripkeModel.exists_mem_succ_eval_eq_of_eval_box_ne_top (hbox ▸ hk)
    obtain ⟨lf, hlf, hsat⟩ := ih v fun lf hlf ↦ by
      rw [Set.mem_singleton_iff.mp hlf]; exact hvval.trans hbox
    exact absurd hsat (KripkeModel.not_satisfiesLabelled_mem_crossSet hv
      (fun lf hmem ↦ hu lf (Set.mem_insert_of_mem _ hmem)) hlf)
  | @mvk2 φ k Γ hΓ hk _ ih =>
    intro u hu
    have hdia : M.eval (.dia φ) u = k := hu (.dia φ, k) (Set.mem_insert _ _)
    obtain ⟨v, hv, hvval⟩ := KripkeModel.exists_mem_succ_eval_eq_of_eval_dia_ne_bot (hdia ▸ hk)
    obtain ⟨lf, hlf, hsat⟩ := ih v fun lf hlf ↦ by
      rw [Set.mem_singleton_iff.mp hlf]; exact hvval.trans hdia
    exact absurd hsat (KripkeModel.not_satisfiesLabelled_mem_crossSet hv
      (fun lf hmem ↦ hu lf (Set.mem_insert_of_mem _ hmem)) hlf)
  | @leftShift Γ Δ hΓ hΔ φ k _ ih =>
    intro u hu
    by_cases hval : M.eval φ u = k
    · obtain ⟨lf, hlf, hsat⟩ := ih u fun lf hlf ↦ by
        rcases Set.mem_insert_iff.mp hlf with rfl | hmem <;> [exact hval; exact hu lf hmem]
      exact ⟨lf, Set.mem_union_left _ hlf, hsat⟩
    · exact ⟨(φ, M.eval φ u), Set.mem_union_right _ (by simp [mem_labelSlice_iff, hval]), rfl⟩
  | @rightShift Γ Δ hΓ hΔ φ k₁ k₂ hk _ ih =>
    intro u hu
    obtain ⟨lf, hlf, hsat⟩ := ih u fun lf hmem ↦ hu lf (Set.mem_insert_of_mem _ hmem)
    rcases Set.mem_insert_iff.mp hlf with rfl | hmem
    · exact absurd (hsat.symm.trans (hu (φ, k₂) (Set.mem_insert _ _))) hk
    · exact ⟨lf, hmem, hsat⟩
  | leftWeakening _ _ _ _ ih =>
    exact fun u hu ↦ ih u fun lf hmem ↦ hu lf (Set.mem_insert_of_mem _ hmem)
  | rightWeakening _ _ _ _ ih =>
    exact fun u hu ↦ let ⟨lf, hlf, hsat⟩ := ih u hu; ⟨lf, Set.mem_insert_of_mem _ hlf, hsat⟩
  | @cut Γ₁ Γ₂ Δ₁ Δ₂ _ _ _ _ lf _ _ ih₁ ih₂ =>
    intro u hu
    obtain ⟨lf₁, hlf₁, hsat₁⟩ := ih₁ u fun x hx ↦ hu x (Set.mem_union_left _ hx)
    rcases Set.mem_insert_iff.mp hlf₁ with rfl | hmem₁
    · obtain ⟨lf₂, hlf₂, hsat₂⟩ := ih₂ u fun x hx ↦ by
        rcases Set.mem_insert_iff.mp hx with rfl | hmem₂
        · exact hsat₁
        · exact hu x (Set.mem_union_right _ hmem₂)
      exact ⟨lf₂, Set.mem_union_right _ hlf₂, hsat₂⟩
    · exact ⟨lf₁, Set.mem_union_left _ hmem₁, hsat₁⟩
  | @resolution Γ₁ Γ₂ Δ₁ Δ₂ _ _ _ _ φ k₁ k₂ hk _ _ ih₁ ih₂ =>
    intro u hu
    obtain ⟨lf₁, hlf₁, hsat₁⟩ := ih₁ u fun x hx ↦ hu x (Set.mem_union_left _ hx)
    obtain ⟨lf₂, hlf₂, hsat₂⟩ := ih₂ u fun x hx ↦ hu x (Set.mem_union_right _ hx)
    rcases Set.mem_insert_iff.mp hlf₁ with rfl | hmem₁
    · rcases Set.mem_insert_iff.mp hlf₂ with rfl | hmem₂
      · exact absurd (hsat₁.symm.trans hsat₂) hk
      · exact ⟨lf₂, Set.mem_union_right _ hmem₂, hsat₂⟩
    · exact ⟨lf₁, Set.mem_union_left _ hmem₁, hsat₁⟩

/-- Soundness of `MVKDerivable` with respect to all Kripke models. -/
theorem MVKDerivable.sound (M : KripkeModel.{uW} S P) {Th : Set (Sequent S P)}
    (hTh : M.ModelsTheory Th) {s : Sequent S P} (hd : MVKDerivable Th s) :
    M.ModelsSequent s :=
  Derivable.sound M (fun _ h ↦ False.elim (Set.notMem_empty _ h)) hTh hd

/-- Soundness of `MVKDerivable` expressed via `SemanticallyEntails`. -/
theorem MVKDerivable.semanticallyEntails {Th : Set (Sequent S P)} {s : Sequent S P}
    (hd : MVKDerivable Th s) : SemanticallyEntails.{uW} Th s :=
  fun M hTh ↦ MVKDerivable.sound M hTh hd

/-- Seriality axiom schema `(\Box \varphi, \top) \rightarrow (\Diamond \varphi, \top)`. -/
def extTotal (φ : Formula S P) : Sequent S P :=
  Sequent.singleton (.box φ, ⊤) (.dia φ, ⊤)

/-- First reflexivity axiom schema `(\Box \varphi, k) \rightarrow (\varphi, k)^+`. -/
def extRefl₁ (φ : Formula S P) (k : V) : Sequent S P :=
  ⟨{(.box φ, k)}, Set.finite_singleton _, labelAtLeast φ k, labelAtLeast_finite _ _⟩

/-- Second reflexivity axiom schema `(\varphi, k) \rightarrow (\Diamond \varphi, k)^+`. -/
def extRefl₂ (φ : Formula S P) (k : V) : Sequent S P :=
  ⟨{(φ, k)}, Set.finite_singleton _, labelAtLeast (.dia φ) k, labelAtLeast_finite _ _⟩

/-- First transitivity axiom schema `(\Box \varphi, k) \rightarrow (\Box\Box \varphi, k)^+`. -/
def extTrans₁ (φ : Formula S P) (k : V) : Sequent S P :=
  ⟨{(.box φ, k)}, Set.finite_singleton _, labelAtLeast (.box (.box φ)) k, labelAtLeast_finite _ _⟩

/-- Second transitivity axiom schema
`(\Diamond\Diamond \varphi, k) \rightarrow (\Diamond \varphi, k)^+`. -/
def extTrans₂ (φ : Formula S P) (k : V) : Sequent S P :=
  ⟨{(.dia (.dia φ), k)}, Set.finite_singleton _, labelAtLeast (.dia φ) k, labelAtLeast_finite _ _⟩

/-- First symmetry axiom schema `(\varphi, k) \rightarrow (\Box\Diamond \varphi, k)^+`. -/
def extSymm₁ (φ : Formula S P) (k : V) : Sequent S P :=
  ⟨{(φ, k)}, Set.finite_singleton _, labelAtLeast (.box (.dia φ)) k, labelAtLeast_finite _ _⟩

/-- Second symmetry axiom schema `(\Diamond\Box \varphi, k) \rightarrow (\varphi, k)^+`. -/
def extSymm₂ (φ : Formula S P) (k : V) : Sequent S P :=
  ⟨{(.dia (.box φ), k)}, Set.finite_singleton _, labelAtLeast φ k, labelAtLeast_finite _ _⟩

/-- First Euclidean axiom schema `(\Diamond \varphi, k) \rightarrow (\Box\Diamond \varphi, k)^+`. -/
def extEuclid₁ (φ : Formula S P) (k : V) : Sequent S P :=
  ⟨{(.dia φ, k)}, Set.finite_singleton _, labelAtLeast (.box (.dia φ)) k, labelAtLeast_finite _ _⟩

/-- Second Euclidean axiom schema `(\Diamond\Box \varphi, k) \rightarrow (\Box \varphi, k)^+`. -/
def extEuclid₂ (φ : Formula S P) (k : V) : Sequent S P :=
  ⟨{(.dia (.box φ), k)}, Set.finite_singleton _, labelAtLeast (.box φ) k, labelAtLeast_finite _ _⟩

/-- The set of all seriality axiom instances. -/
def extTotalAxioms : Set (Sequent S P) := {s | ∃ φ : Formula S P, s = extTotal φ}

/-- The set of all reflexivity axiom instances. -/
def extReflAxioms : Set (Sequent S P) :=
  {s | ∃ (φ : Formula S P) (k : V), s = extRefl₁ φ k ∨ s = extRefl₂ φ k}

/-- The set of all transitivity axiom instances. -/
def extTransAxioms : Set (Sequent S P) :=
  {s | ∃ (φ : Formula S P) (k : V), s = extTrans₁ φ k ∨ s = extTrans₂ φ k}

/-- The set of all symmetry axiom instances. -/
def extSymmAxioms : Set (Sequent S P) :=
  {s | ∃ (φ : Formula S P) (k : V), s = extSymm₁ φ k ∨ s = extSymm₂ φ k}

/-- The set of all Euclidean axiom instances. -/
def extEuclidAxioms : Set (Sequent S P) :=
  {s | ∃ (φ : Formula S P) (k : V), s = extEuclid₁ φ k ∨ s = extEuclid₂ φ k}

/-- The axiom set characterizing each of the seven many-valued modal logics. -/
def extAxioms (L : LogicKind) : Set (Sequent S P) :=
  match L with
  | .mvk => ∅
  | .mvd => extTotalAxioms
  | .mvt => extReflAxioms
  | .mvk4 => extTransAxioms
  | .mvs4 => extReflAxioms ∪ extTransAxioms
  | .mvb => extSymmAxioms
  | .mvs5 => extReflAxioms ∪ extEuclidAxioms

lemma extAxioms_def (L : LogicKind) : (extAxioms L : Set (Sequent S P)) = match L with
    | .mvk => ∅ | .mvd => extTotalAxioms | .mvt => extReflAxioms | .mvk4 => extTransAxioms
    | .mvs4 => extReflAxioms ∪ extTransAxioms | .mvb => extSymmAxioms
    | .mvs5 => extReflAxioms ∪ extEuclidAxioms := by cases L <;> rfl

@[simp] theorem extAxioms_mvk : (extAxioms .mvk : Set (Sequent S P)) = ∅ := rfl
@[simp] theorem extAxioms_mvd : (extAxioms .mvd : Set (Sequent S P)) = extTotalAxioms := rfl
@[simp] theorem extAxioms_mvt : (extAxioms .mvt : Set (Sequent S P)) = extReflAxioms := rfl
@[simp] theorem extAxioms_mvk4 : (extAxioms .mvk4 : Set (Sequent S P)) = extTransAxioms := rfl
@[simp] theorem extAxioms_mvs4 :
    (extAxioms .mvs4 : Set (Sequent S P)) = extReflAxioms ∪ extTransAxioms := rfl
@[simp] theorem extAxioms_mvb : (extAxioms .mvb : Set (Sequent S P)) = extSymmAxioms := rfl
@[simp] theorem extAxioms_mvs5 :
    (extAxioms .mvs5 : Set (Sequent S P)) = extReflAxioms ∪ extEuclidAxioms := rfl

/-- Sequent derivability `Th ⊢_L s` in the many-valued modal logic `L : LogicKind`. -/
abbrev LogicDerivable (L : LogicKind) (Th : Set (Sequent S P)) (s : Sequent S P) : Prop :=
  Derivable (extAxioms L) Th s

theorem logicDerivable_mvk_iff {Th : Set (Sequent S P)} {s : Sequent S P} :
    LogicDerivable .mvk Th s ↔ MVKDerivable Th s := Iff.rfl

theorem modelsSequent_extTotal_of_isSerial {M : KripkeModel.{uW} S P} (hM : M.IsSerial)
    (φ : Formula S P) : M.ModelsSequent (extTotal φ) := fun u hu ↦
  ⟨(.dia φ, ⊤), rfl, top_le_iff.mp ((show M.eval (.box φ) u = ⊤ from hu (.box φ, ⊤) rfl) ▸
    KripkeModel.eval_box_le_eval_dia_of_nonempty (hM u) φ)⟩

theorem modelsSequent_extRefl₁_of_isReflexive {M : KripkeModel.{uW} S P} (hM : M.IsReflexive)
    (φ : Formula S P) (k : V) : M.ModelsSequent (extRefl₁ φ k) := fun u hu ↦
  ⟨(φ, M.eval φ u), ⟨rfl, (show M.eval (.box φ) u = k from hu (.box φ, k) rfl) ▸
    KripkeModel.eval_box_le_of_mem_succ (KripkeModel.isReflexive_iff.mp hM u) φ⟩, rfl⟩

theorem modelsSequent_extRefl₂_of_isReflexive {M : KripkeModel.{uW} S P} (hM : M.IsReflexive)
    (φ : Formula S P) (k : V) : M.ModelsSequent (extRefl₂ φ k) := fun u hu ↦
  ⟨(.dia φ, M.eval (.dia φ) u), ⟨rfl, (show M.eval φ u = k from hu (φ, k) rfl) ▸
    KripkeModel.le_eval_dia_of_mem_succ (KripkeModel.isReflexive_iff.mp hM u) φ⟩, rfl⟩

theorem modelsSequent_extTrans₁_of_isTransitive {M : KripkeModel.{uW} S P} (hM : M.IsTransitive)
    (φ : Formula S P) (k : V) : M.ModelsSequent (extTrans₁ φ k) := by
  intro u hu
  have hle : M.eval (.box φ) u ≤ M.eval (.box (.box φ)) u := by
    rw [KripkeModel.le_eval_box_iff]; intro v hv; rw [KripkeModel.le_eval_box_iff]; intro w hw
    exact KripkeModel.eval_box_le_of_mem_succ (KripkeModel.isTransitive_iff.mp hM hv hw) φ
  exact ⟨(.box (.box φ), M.eval (.box (.box φ)) u),
    ⟨rfl, (show M.eval (.box φ) u = k from hu (.box φ, k) rfl) ▸ hle⟩, rfl⟩

theorem modelsSequent_extTrans₂_of_isTransitive {M : KripkeModel.{uW} S P} (hM : M.IsTransitive)
    (φ : Formula S P) (k : V) : M.ModelsSequent (extTrans₂ φ k) := by
  intro u hu
  have hle : M.eval (.dia (.dia φ)) u ≤ M.eval (.dia φ) u := by
    rw [KripkeModel.eval_dia_le_iff]; intro v hv; rw [KripkeModel.eval_dia_le_iff]; intro w hw
    exact KripkeModel.le_eval_dia_of_mem_succ (KripkeModel.isTransitive_iff.mp hM hv hw) φ
  exact ⟨(.dia φ, M.eval (.dia φ) u),
    ⟨rfl, (show M.eval (.dia (.dia φ)) u = k from hu (.dia (.dia φ), k) rfl) ▸ hle⟩, rfl⟩

theorem modelsSequent_extSymm₁_of_isSymmetric {M : KripkeModel.{uW} S P} (hM : M.IsSymmetric)
    (φ : Formula S P) (k : V) : M.ModelsSequent (extSymm₁ φ k) := by
  intro u hu
  have hle : M.eval φ u ≤ M.eval (.box (.dia φ)) u := by
    rw [KripkeModel.le_eval_box_iff]; intro v hv
    exact KripkeModel.le_eval_dia_of_mem_succ (KripkeModel.isSymmetric_iff.mp hM hv) φ
  exact ⟨(.box (.dia φ), M.eval (.box (.dia φ)) u),
    ⟨rfl, (show M.eval φ u = k from hu (φ, k) rfl) ▸ hle⟩, rfl⟩

theorem modelsSequent_extSymm₂_of_isSymmetric {M : KripkeModel.{uW} S P} (hM : M.IsSymmetric)
    (φ : Formula S P) (k : V) : M.ModelsSequent (extSymm₂ φ k) := by
  intro u hu
  have hle : M.eval (.dia (.box φ)) u ≤ M.eval φ u := by
    rw [KripkeModel.eval_dia_le_iff]; intro v hv
    exact KripkeModel.eval_box_le_of_mem_succ (KripkeModel.isSymmetric_iff.mp hM hv) φ
  exact ⟨(φ, M.eval φ u),
    ⟨rfl, (show M.eval (.dia (.box φ)) u = k from hu (.dia (.box φ), k) rfl) ▸ hle⟩, rfl⟩

theorem modelsSequent_extEuclid₁_of_isEuclidean {M : KripkeModel.{uW} S P} (hM : M.IsEuclidean)
    (φ : Formula S P) (k : V) : M.ModelsSequent (extEuclid₁ φ k) := by
  intro u hu
  have hle : M.eval (.dia φ) u ≤ M.eval (.box (.dia φ)) u := by
    rw [KripkeModel.le_eval_box_iff]; intro v hv; rw [KripkeModel.eval_dia_le_iff]; intro w hw
    exact KripkeModel.le_eval_dia_of_mem_succ (KripkeModel.isEuclidean_iff.mp hM hv hw) φ
  exact ⟨(.box (.dia φ), M.eval (.box (.dia φ)) u),
    ⟨rfl, (show M.eval (.dia φ) u = k from hu (.dia φ, k) rfl) ▸ hle⟩, rfl⟩

theorem modelsSequent_extEuclid₂_of_isEuclidean {M : KripkeModel.{uW} S P} (hM : M.IsEuclidean)
    (φ : Formula S P) (k : V) : M.ModelsSequent (extEuclid₂ φ k) := by
  intro u hu
  have hle : M.eval (.dia (.box φ)) u ≤ M.eval (.box φ) u := by
    rw [KripkeModel.eval_dia_le_iff]; intro v hv; rw [KripkeModel.le_eval_box_iff]; intro w hw
    exact KripkeModel.eval_box_le_of_mem_succ (KripkeModel.isEuclidean_iff.mp hM hv hw) φ
  exact ⟨(.box φ, M.eval (.box φ) u),
    ⟨rfl, (show M.eval (.dia (.box φ)) u = k from hu (.dia (.box φ), k) rfl) ▸ hle⟩, rfl⟩

theorem modelsTheory_extTotalAxioms_of_isSerial {M : KripkeModel.{uW} S P} (hM : M.IsSerial) :
    M.ModelsTheory extTotalAxioms := by
  rintro s ⟨φ, rfl⟩; exact modelsSequent_extTotal_of_isSerial hM φ

theorem modelsTheory_extReflAxioms_of_isReflexive {M : KripkeModel.{uW} S P}
    (hM : M.IsReflexive) : M.ModelsTheory extReflAxioms := by
  rintro s ⟨φ, k, rfl | rfl⟩ <;> [exact modelsSequent_extRefl₁_of_isReflexive hM φ k;
    exact modelsSequent_extRefl₂_of_isReflexive hM φ k]

theorem modelsTheory_extTransAxioms_of_isTransitive {M : KripkeModel.{uW} S P}
    (hM : M.IsTransitive) : M.ModelsTheory extTransAxioms := by
  rintro s ⟨φ, k, rfl | rfl⟩ <;> [exact modelsSequent_extTrans₁_of_isTransitive hM φ k;
    exact modelsSequent_extTrans₂_of_isTransitive hM φ k]

theorem modelsTheory_extSymmAxioms_of_isSymmetric {M : KripkeModel.{uW} S P}
    (hM : M.IsSymmetric) : M.ModelsTheory extSymmAxioms := by
  rintro s ⟨φ, k, rfl | rfl⟩ <;> [exact modelsSequent_extSymm₁_of_isSymmetric hM φ k;
    exact modelsSequent_extSymm₂_of_isSymmetric hM φ k]

theorem modelsTheory_extEuclidAxioms_of_isEuclidean {M : KripkeModel.{uW} S P}
    (hM : M.IsEuclidean) : M.ModelsTheory extEuclidAxioms := by
  rintro s ⟨φ, k, rfl | rfl⟩ <;> [exact modelsSequent_extEuclid₁_of_isEuclidean hM φ k;
    exact modelsSequent_extEuclid₂_of_isEuclidean hM φ k]

theorem modelsTheory_extAxioms_of_inClass {L : LogicKind} {M : KripkeModel.{uW} S P}
    (hL : M.InClass L) : M.ModelsTheory (extAxioms L) := by
  cases L with
  | mvk => exact fun _ hs ↦ False.elim (Set.notMem_empty _ hs)
  | mvd => exact modelsTheory_extTotalAxioms_of_isSerial hL
  | mvt => exact modelsTheory_extReflAxioms_of_isReflexive hL
  | mvk4 => exact modelsTheory_extTransAxioms_of_isTransitive hL
  | mvs4 => rintro s (h | h) <;> [exact modelsTheory_extReflAxioms_of_isReflexive hL.1 s h;
      exact modelsTheory_extTransAxioms_of_isTransitive hL.2 s h]
  | mvb => exact modelsTheory_extSymmAxioms_of_isSymmetric hL
  | mvs5 => rintro s (h | h) <;> [exact modelsTheory_extReflAxioms_of_isReflexive hL.1 s h;
      exact modelsTheory_extEuclidAxioms_of_isEuclidean hL.2 s h]

/-- Soundness of `LogicDerivable L` with respect to the characteristic frame class `M.InClass L`. -/
theorem LogicDerivable.sound {L : LogicKind} (M : KripkeModel.{uW} S P) (hL : M.InClass L)
    {Th : Set (Sequent S P)} (hTh : M.ModelsTheory Th) {s : Sequent S P}
    (hd : LogicDerivable L Th s) : M.ModelsSequent s :=
  Derivable.sound M (modelsTheory_extAxioms_of_inClass hL) hTh hd

/-- Soundness of `LogicDerivable L` expressed via `SemanticallyEntailsIn`. -/
theorem LogicDerivable.semanticallyEntailsIn {L : LogicKind} {Th : Set (Sequent S P)}
    {s : Sequent S P} (hd : LogicDerivable L Th s) : SemanticallyEntailsIn.{uW} L Th s :=
  fun M hL hTh ↦ LogicDerivable.sound M hL hTh hd

end SoundnessAndExtensions

end Papers.arxiv_2501_00489
