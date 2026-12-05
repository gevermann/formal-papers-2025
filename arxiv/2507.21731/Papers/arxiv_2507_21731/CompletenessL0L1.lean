module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel Marcus, Frank Westers, Anne
   Nijsten, "Modelling Arbitrary Computations in the Symbolic Model using an Equational Theory
   for Bounded Binary Circuits", arXiv:2507.21731, https://arxiv.org/abs/2507.21731. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2507_21731.Systems

import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Logic.Function.Basic

/-!
# Completeness of `(Σ, B₀, Δ₀)` and `(Σ, B₁, Δ₁)` (Theorems 1 and 2)

This module establishes Theorems 1 and 2 of arXiv:2507.21731 (`main.tex:382-387`,
`main.tex:415-444`), proving that `(Σ, B₀, Δ₀)` is sound and complete for `L_0` and
`(Σ, B₁, Δ₁)` is sound and complete for `L_1`, together with AC structural invariants,
semantic normal-form separation invariants, global `B₀`-confluence of `Δ₀`, and the
`⊤`/`¬⊤` elimination lemma (`main.tex:444`).

## Main definitions

- `IsNF0`, `IsNF1`: canonical normal-form predicates matching Tables 2 and 4.
- `Term.orArgs`: flattened top-level disjunct multiset for AC reasoning modulo `B₂`.
- `IsEssentialVar`, `ForcesVal`, `trueCount2`, `trueCount3`: semantic invariants.

## Main results

- `complete_L0`, `sound_and_complete_L0`, `bConfluent_E0`: Theorem 1 and `B₀`-confluence.
- `complete_L1`, `sound_and_complete_L1`: Theorem 2.
- `top_elimination_E1`: elimination of `⊤` and `¬⊤` under `(Σ, B₁, Δ₁)`.
-/


public section

namespace Papers.arxiv_2507_21731

universe u v

/-! ### Reusable Substitution, AC Congruence, and Rewrite Step Helpers -/

/-- Build a sort-preserving substitution specifying bit variables `0, 1, 2` and circuit
variables `0, 1, 2`. -/
def mkSubst {β : Type u} {γ : Type v}
    (b0 b1 b2 : Term β γ)
    (hb0 : b0.leastSort = .bit) (hb1 : b1.leastSort = .bit) (hb2 : b2.leastSort = .bit)
    (c0 c1 c2 : Term β γ) : Subst ℕ ℕ β γ where
  bit
    | 0 => b0
    | 1 => b1
    | 2 => b2
    | _ => .top
  bit_sort
    | 0 => hb0
    | 1 => hb1
    | 2 => hb2
    | _ + 3 => Term.leastSort_top
  circ
    | 0 => c0
    | 1 => c1
    | 2 => c2
    | _ => .top

/-- Build a substitution specifying only circuit variables `0, 1, 2`. -/
def mkCSubst {β : Type u} {γ : Type v} (c0 c1 c2 : Term β γ) : Subst ℕ ℕ β γ :=
  mkSubst .top .top .top Term.leastSort_top Term.leastSort_top Term.leastSort_top c0 c1 c2

/-- Build a substitution specifying only bit variables `0, 1, 2`. -/
def mkBSubst {β : Type u} {γ : Type v}
    (b0 b1 b2 : Term β γ)
    (hb0 : b0.leastSort = .bit) (hb1 : b1.leastSort = .bit) (hb2 : b2.leastSort = .bit) :
    Subst ℕ ℕ β γ :=
  mkSubst b0 b1 b2 hb0 hb1 hb2 .top .top .top

@[simp] theorem mkSubst_bit0 {β : Type u} {γ : Type v}
    (b0 b1 b2 : Term β γ) (hb0 hb1 hb2) (c0 c1 c2 : Term β γ) :
    (mkSubst b0 b1 b2 hb0 hb1 hb2 c0 c1 c2).bit 0 = b0 := by rfl
@[simp] theorem mkSubst_bit1 {β : Type u} {γ : Type v}
    (b0 b1 b2 : Term β γ) (hb0 hb1 hb2) (c0 c1 c2 : Term β γ) :
    (mkSubst b0 b1 b2 hb0 hb1 hb2 c0 c1 c2).bit 1 = b1 := by rfl
@[simp] theorem mkSubst_bit2 {β : Type u} {γ : Type v}
    (b0 b1 b2 : Term β γ) (hb0 hb1 hb2) (c0 c1 c2 : Term β γ) :
    (mkSubst b0 b1 b2 hb0 hb1 hb2 c0 c1 c2).bit 2 = b2 := by rfl
@[simp] theorem mkSubst_circ0 {β : Type u} {γ : Type v}
    (b0 b1 b2 : Term β γ) (hb0 hb1 hb2) (c0 c1 c2 : Term β γ) :
    (mkSubst b0 b1 b2 hb0 hb1 hb2 c0 c1 c2).circ 0 = c0 := by rfl
@[simp] theorem mkSubst_circ1 {β : Type u} {γ : Type v}
    (b0 b1 b2 : Term β γ) (hb0 hb1 hb2) (c0 c1 c2 : Term β γ) :
    (mkSubst b0 b1 b2 hb0 hb1 hb2 c0 c1 c2).circ 1 = c1 := by rfl
@[simp] theorem mkSubst_circ2 {β : Type u} {γ : Type v}
    (b0 b1 b2 : Term β γ) (hb0 hb1 hb2) (c0 c1 c2 : Term β γ) :
    (mkSubst b0 b1 b2 hb0 hb1 hb2 c0 c1 c2).circ 2 = c2 := by rfl
@[simp] theorem mkBSubst_bit0 {β : Type u} {γ : Type v}
    (b0 b1 b2 : Term β γ) (hb0 hb1 hb2) :
    (mkBSubst b0 b1 b2 hb0 hb1 hb2).bit 0 = b0 := by rfl
@[simp] theorem mkBSubst_bit1 {β : Type u} {γ : Type v}
    (b0 b1 b2 : Term β γ) (hb0 hb1 hb2) :
    (mkBSubst b0 b1 b2 hb0 hb1 hb2).bit 1 = b1 := by rfl
@[simp] theorem mkBSubst_bit2 {β : Type u} {γ : Type v}
    (b0 b1 b2 : Term β γ) (hb0 hb1 hb2) :
    (mkBSubst b0 b1 b2 hb0 hb1 hb2).bit 2 = b2 := by rfl
@[simp] theorem mkCSubst_circ0 {β : Type u} {γ : Type v} (c0 c1 c2 : Term β γ) :
    (mkCSubst c0 c1 c2).circ 0 = c0 := by rfl
@[simp] theorem mkCSubst_circ1 {β : Type u} {γ : Type v} (c0 c1 c2 : Term β γ) :
    (mkCSubst c0 c1 c2).circ 1 = c1 := by rfl
@[simp] theorem mkCSubst_circ2 {β : Type u} {γ : Type v} (c0 c1 c2 : Term β γ) :
    (mkCSubst c0 c1 c2).circ 2 = c2 := by rfl

/-- Commutativity congruence `a ∨ b =_B b ∨ a` whenever `eqComm ∈ B`. -/
theorem congr_comm {β : Type u} {γ : Type v} {B : Set Equation} (hB : eqComm ∈ B)
    (a b : Term β γ) : CongrEquiv B (.or a b) (.or b a) := by
  simpa [mkCSubst] using CongrEquiv.rule hB (mkCSubst a b .top)

/-- Associativity congruence `(a ∨ b) ∨ c =_B a ∨ (b ∨ c)` whenever `eqAssoc ∈ B`. -/
theorem congr_assoc {β : Type u} {γ : Type v} {B : Set Equation} (hB : eqAssoc ∈ B)
    (a b c : Term β γ) : CongrEquiv B (.or (.or a b) c) (.or a (.or b c)) := by
  simpa [mkCSubst] using CongrEquiv.rule hB (mkCSubst a b c)

/-- Right-commutativity `(a ∨ b) ∨ c =_B₂ (a ∨ c) ∨ b`. -/
theorem congr_or_right_comm {β : Type u} {γ : Type v} (a b c : Term β γ) :
    CongrEquiv B₂ (.or (.or a b) c) (.or (.or a c) b) :=
  (congr_assoc (Or.inr rfl) a b c).trans
    (((CongrEquiv.refl a).or (congr_comm (Or.inl rfl) b c)).trans
      (congr_assoc (Or.inr rfl) a c b).symm)

/-- Left-commutativity `a ∨ (b ∨ c) =_B₂ b ∨ (a ∨ c)`. -/
theorem congr_or_left_comm {β : Type u} {γ : Type v} (a b c : Term β γ) :
    CongrEquiv B₂ (.or a (.or b c)) (.or b (.or a c)) :=
  (congr_assoc (Or.inr rfl) a b c).symm.trans
    (((congr_comm (Or.inl rfl) a b).or (CongrEquiv.refl c)).trans
      (congr_assoc (Or.inr rfl) b a c))

/-- Any permutation of three disjuncts is `B₂`-equivalent. -/
theorem congr_or3_perm {β : Type u} {γ : Type v} {a₁ a₂ a₃ b₁ b₂ b₃ : Term β γ}
    (h : ({a₁, a₂, a₃} : Multiset (Term β γ)) = {b₁, b₂, b₃}) :
    CongrEquiv B₂ (.or (.or a₁ a₂) a₃) (.or (.or b₁ b₂) b₃) := by
  have hComm : eqComm ∈ B₂ := Or.inl rfl
  have hAssoc : eqAssoc ∈ B₂ := Or.inr rfl
  have hmem : b₁ ∈ ({a₁, a₂, a₃} : Multiset (Term β γ)) := by rw [h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  have hswap2 : ∀ x y z w : Term β γ, ({x, y} : Multiset (Term β γ)) = {z, w} →
      CongrEquiv B₂ (.or x y) (.or z w) := by
    intro x y z w h2
    have hm : z ∈ ({x, y} : Multiset (Term β γ)) := by rw [h2]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    rcases hm with hzx | hzy
    · subst hzx
      have hy : y = w := by simpa using h2
      rw [hy]; exact .refl _
    · subst hzy
      have h2' : ({z, x} : Multiset (Term β γ)) = {z, w} := by
        rw [Multiset.pair_comm]; exact h2
      have hx : x = w := by simpa using h2'
      rw [hx]; exact congr_comm hComm w z
  rcases hmem with hb1 | hb2 | hb3
  · subst hb1
    have h2 : ({a₂, a₃} : Multiset (Term β γ)) = {b₂, b₃} :=
      (Multiset.cons_inj_right b₁).mp h
    exact (congr_assoc hAssoc _ _ _).trans
      (((CongrEquiv.refl _).or (hswap2 _ _ _ _ h2)).trans
        (congr_assoc hAssoc _ _ _).symm)
  · subst hb2
    have h' : ({b₁, a₁, a₃} : Multiset (Term β γ)) = {b₁, b₂, b₃} := by
      rw [← h]; exact Multiset.cons_swap b₁ a₁ {a₃}
    have h2 : ({a₁, a₃} : Multiset (Term β γ)) = {b₂, b₃} :=
      (Multiset.cons_inj_right b₁).mp h'
    exact ((congr_comm hComm _ _).or (CongrEquiv.refl _)).trans
      ((congr_assoc hAssoc _ _ _).trans
        (((CongrEquiv.refl _).or (hswap2 _ _ _ _ h2)).trans
          (congr_assoc hAssoc _ _ _).symm))
  · subst hb3
    have h' : ({b₁, a₁, a₂} : Multiset (Term β γ)) = {b₁, b₂, b₃} := by
      rw [← h]
      calc ({b₁, a₁, a₂} : Multiset (Term β γ)) = {a₁, b₁, a₂} := Multiset.cons_swap b₁ a₁ {a₂}
        _ = {a₁, a₂, b₁} := by rw [Multiset.pair_comm b₁ a₂]
    have h2 : ({a₁, a₂} : Multiset (Term β γ)) = {b₂, b₃} :=
      (Multiset.cons_inj_right b₁).mp h'
    exact (congr_comm hComm _ _).trans
      (((CongrEquiv.refl _).or (hswap2 _ _ _ _ h2)).trans
        (congr_assoc hAssoc _ _ _).symm)

/-! ### Direct One-Step and Multi-Step Rule Lemmas -/

/-- Double negation step `¬¬ c →_{B, R} c`. -/
theorem stepMod_doubleNeg {β : Type u} {γ : Type v} {B R : Set Equation}
    (hR : ruleDoubleNeg ∈ R) (c : Term β γ) :
    StepMod B R (.not (.not c)) c := by
  simpa [mkCSubst] using StepMod.of_rule (B := B) hR (mkCSubst c .top .top)

/-- Annihilation on the right `c ∨ ⊤ →_{B, R} ⊤`. -/
theorem stepMod_annihil_right {β : Type u} {γ : Type v} {B R : Set Equation}
    (hR : ruleAnnihilation ∈ R) (c : Term β γ) :
    StepMod B R (.or c .top) .top := by
  simpa [mkCSubst] using StepMod.of_rule (B := B) hR (mkCSubst c .top .top)

/-- Annihilation on the left `⊤ ∨ c →_{B, R} ⊤`. -/
theorem stepMod_annihil_left {β : Type u} {γ : Type v} {B R : Set Equation}
    (hB : eqComm ∈ B) (hR : ruleAnnihilation ∈ R) (c : Term β γ) :
    StepMod B R (.or .top c) .top :=
  StepMod.of_congrEquiv_left (congr_comm hB .top c) (stepMod_annihil_right hR c)

/-- Identity on the right `c ∨ ¬⊤ →_{B, R} c`. -/
theorem stepMod_ident_right {β : Type u} {γ : Type v} {B R : Set Equation}
    (hR : ruleIdentity ∈ R) (c : Term β γ) :
    StepMod B R (.or c (.not .top)) c := by
  simpa [mkCSubst] using StepMod.of_rule (B := B) hR (mkCSubst c .top .top)

/-- Identity on the left `¬⊤ ∨ c →_{B, R} c`. -/
theorem stepMod_ident_left {β : Type u} {γ : Type v} {B R : Set Equation}
    (hB : eqComm ∈ B) (hR : ruleIdentity ∈ R) (c : Term β γ) :
    StepMod B R (.or (.not .top) c) c :=
  StepMod.of_congrEquiv_left (congr_comm hB (.not .top) c) (stepMod_ident_right hR c)

/-- Idempotence on bits `b ∨ b →_{B, R} b`. -/
theorem stepMod_idem0 {β : Type u} {γ : Type v} {B R : Set Equation}
    (hR : ruleIdem0 ∈ R) {b : Term β γ} (hb : b.leastSort = .bit) :
    StepMod B R (.or b b) b := by
  simpa [mkBSubst] using
    StepMod.of_rule (B := B) hR (mkBSubst b .top .top hb Term.leastSort_top Term.leastSort_top)

/-- Complementation `b ∨ ¬b →_{B, R} ⊤`. -/
theorem stepMod_compl_right {β : Type u} {γ : Type v} {B R : Set Equation}
    (hR : ruleCompl ∈ R) {b : Term β γ} (hb : b.leastSort = .bit) :
    StepMod B R (.or b (.not b)) .top := by
  simpa [mkBSubst] using
    StepMod.of_rule (B := B) hR (mkBSubst b .top .top hb Term.leastSort_top Term.leastSort_top)

/-- Complementation `¬b ∨ b →_{B, R} ⊤`. -/
theorem stepMod_compl_left {β : Type u} {γ : Type v} {B R : Set Equation}
    (hB : eqComm ∈ B) (hR : ruleCompl ∈ R) {b : Term β γ} (hb : b.leastSort = .bit) :
    StepMod B R (.or (.not b) b) .top :=
  StepMod.of_congrEquiv_left (congr_comm hB (.not b) b) (stepMod_compl_right hR hb)

/-- DistrCompl `¬(b₀ ∨ b₁) ∨ b₀ →_{B, R} b₀ ∨ ¬b₁`. -/
theorem stepMod_distrCompl {β : Type u} {γ : Type v} {B R : Set Equation}
    (hR : ruleDistrCompl ∈ R) {b₀ b₁ : Term β γ}
    (hb₀ : b₀.leastSort = .bit) (hb₁ : b₁.leastSort = .bit) :
    StepMod B R (.or (.not (.or b₀ b₁)) b₀) (.or b₀ (.not b₁)) := by
  simpa [mkBSubst] using
    StepMod.of_rule (B := B) hR (mkBSubst b₀ b₁ .top hb₀ hb₁ Term.leastSort_top)

/-- Absorption `¬(b₀ ∨ b₁) ∨ ¬b₀ →_{B, R} ¬b₀`. -/
theorem stepMod_absorption {β : Type u} {γ : Type v} {B R : Set Equation}
    (hR : ruleAbsorption ∈ R) {b₀ b₁ : Term β γ}
    (hb₀ : b₀.leastSort = .bit) (hb₁ : b₁.leastSort = .bit) :
    StepMod B R (.or (.not (.or b₀ b₁)) (.not b₀)) (.not b₀) := by
  simpa [mkBSubst] using
    StepMod.of_rule (B := B) hR (mkBSubst b₀ b₁ .top hb₀ hb₁ Term.leastSort_top)

/-- Dual absorption `¬(¬b₀ ∨ b₁) ∨ b₀ →_{B, R} b₀`. -/
theorem stepMod_absorptionDual {β : Type u} {γ : Type v} {B R : Set Equation}
    (hR : ruleAbsorptionDual ∈ R) {b₀ b₁ : Term β γ}
    (hb₀ : b₀.leastSort = .bit) (hb₁ : b₁.leastSort = .bit) :
    StepMod B R (.or (.not (.or (.not b₀) b₁)) b₀) b₀ := by
  simpa [mkBSubst] using
    StepMod.of_rule (B := B) hR (mkBSubst b₀ b₁ .top hb₀ hb₁ Term.leastSort_top)

/-- Negating a literal rewrites in `≤ 1` double-negation step to its flipped literal. -/
theorem stepStar_not_lit {β : Type u} {B R : Set Equation} (hR : ruleDoubleNeg ∈ R) (l : Lit β) :
    StepModStar B R (.not l.toTerm) l.flip.toTerm := by
  cases l with
  | pos b => exact .refl
  | neg b => exact .single (stepMod_doubleNeg hR (.bvar b))

/-- Disjoining a literal with its complement rewrites to `⊤`. -/
theorem stepStar_lit_or_flip {β : Type u} {B R : Set Equation}
    (hB : eqComm ∈ B) (hR : ruleCompl ∈ R) (l : Lit β) :
    StepModStar B R (.or l.toTerm l.flip.toTerm) .top := by
  cases l with
  | pos b => exact .single (stepMod_compl_right hR (Term.leastSort_bvar b))
  | neg b => exact .single (stepMod_compl_left hB hR (Term.leastSort_bvar b))

/-- `¬(l₁ ∨ l₂) ∨ l₁ →* l₁ ∨ l₂.flip` under `Δ₂`. -/
theorem stepStar_not_or_lit_eq {β : Type u} {B R : Set Equation}
    (hDN : ruleDoubleNeg ∈ R) (hDC : ruleDistrCompl ∈ R) (l₁ l₂ : Lit β) :
    StepModStar B R (.or (.not (.or l₁.toTerm l₂.toTerm)) l₁.toTerm)
      (.or l₁.toTerm l₂.flip.toTerm) :=
  (Relation.ReflTransGen.single
    (stepMod_distrCompl hDC l₁.leastSort_toTerm l₂.leastSort_toTerm)).trans
    (StepModStar.orRight (stepStar_not_lit hDN l₂))

/-- `¬(l₁ ∨ l₂) ∨ l₁.flip →* l₁.flip` under `Δ₂` (combining Absorption and Absorption dual). -/
theorem stepStar_not_or_lit_flip {β : Type u} {B R : Set Equation}
    (hAbs : ruleAbsorption ∈ R) (hAbsD : ruleAbsorptionDual ∈ R) (l₁ l₂ : Lit β) :
    StepModStar B R (.or (.not (.or l₁.toTerm l₂.toTerm)) l₁.flip.toTerm) l₁.flip.toTerm := by
  cases l₁ with
  | pos b => exact .single (stepMod_absorption hAbs (Term.leastSort_bvar b) l₂.leastSort_toTerm)
  | neg b =>
    exact .single (stepMod_absorptionDual hAbsD (Term.leastSort_bvar b) l₂.leastSort_toTerm)

/-! ### AC Structural Invariants (`Term.orArgs`) -/

/-- Flattened multiset of top-level disjuncts of a term. -/
def Term.orArgs {β : Type u} {γ : Type v} : Term β γ → Multiset (Term β γ)
  | .or a b => a.orArgs + b.orArgs
  | t => {t}

@[simp] theorem Term.orArgs_top {β : Type u} {γ : Type v} :
    (Term.top : Term β γ).orArgs = {.top} := by rfl
@[simp] theorem Term.orArgs_bvar {β : Type u} {γ : Type v} (b : β) :
    (Term.bvar b : Term β γ).orArgs = {.bvar b} := by rfl
@[simp] theorem Term.orArgs_cvar {β : Type u} {γ : Type v} (c : γ) :
    (Term.cvar c : Term β γ).orArgs = {.cvar c} := by rfl
@[simp] theorem Term.orArgs_not {β : Type u} {γ : Type v} (t : Term β γ) :
    (Term.not t).orArgs = {.not t} := by rfl
@[simp] theorem Term.orArgs_or {β : Type u} {γ : Type v} (a b : Term β γ) :
    (Term.or a b).orArgs = a.orArgs + b.orArgs := by rfl

/-- `CongrEquiv B₂` preserves `Term.orArgs` up to elementwise `CongrEquiv B₂`. -/
theorem congrEquiv_B2_orArgs_rel {β : Type u} {γ : Type v} {t₁ t₂ : Term β γ}
    (h : CongrEquiv B₂ t₁ t₂) :
    Multiset.Rel (CongrEquiv B₂) t₁.orArgs t₂.orArgs := by
  have htrans : IsTrans (Term β γ) (CongrEquiv B₂) := ⟨fun _ _ _ => CongrEquiv.trans⟩
  induction h with
  | rule heq σ =>
    rcases heq with rfl | rfl
    · simp only [eqComm_lhs, eqComm_rhs, Subst.apply_or, Term.orArgs_or, Multiset.add_comm]
      exact Multiset.rel_refl_of_refl_on (fun x _ => CongrEquiv.refl x)
    · simp only [eqAssoc_lhs, eqAssoc_rhs, Subst.apply_or, Term.orArgs_or, Multiset.add_assoc]
      exact Multiset.rel_refl_of_refl_on (fun x _ => CongrEquiv.refl x)
  | refl t => exact Multiset.rel_refl_of_refl_on (fun x _ => CongrEquiv.refl x)
  | symm _ ih => exact Multiset.rel_flip.mp (ih.mono (fun _ _ _ _ h => h.symm))
  | trans _ _ ih₁ ih₂ => exact Multiset.Rel.trans (CongrEquiv B₂) ih₁ ih₂
  | not h' _ =>
    simp only [Term.orArgs_not]
    exact Multiset.Rel.cons h'.not .zero
  | or _ _ ih₁ ih₂ =>
    simp only [Term.orArgs_or]
    exact ih₁.add ih₂

/-- On terms of size `0` (containing no `∨`), `B₂`-equivalence coincides with syntactic
equality. -/
theorem congrEquiv_B2_eq_of_size_zero {β : Type u} {γ : Type v} {t₁ t₂ : Term β γ}
    (h : CongrEquiv B₂ t₁ t₂) (hs : t₁.size = 0) : t₁ = t₂ := by
  induction h with
  | rule heq σ =>
    rcases heq with rfl | rfl <;> simp at hs
  | refl _ => rfl
  | symm h' ih =>
    have hs2 : _ = 0 := (size_of_congrEquiv_B2 h').trans hs
    exact (ih hs2).symm
  | trans h₁ _ ih₁ ih₂ =>
    have hs2 : _ = 0 := (size_of_congrEquiv_B2 h₁).symm.trans hs
    exact (ih₁ hs).trans (ih₂ hs2)
  | not _ ih =>
    simp only [Term.size_not] at hs
    exact congrArg Term.not (ih hs)
  | or _ _ _ _ => simp at hs

/-- `Multiset.Rel` preserves cardinality. -/
theorem multiset_rel_card_eq {α₁ α₂ : Type*} {r : α₁ → α₂ → Prop}
    {s : Multiset α₁} {t : Multiset α₂} (h : Multiset.Rel r s t) :
    Multiset.card s = Multiset.card t := by
  induction h with
  | zero => rfl
  | cons _ _ ih => simp [ih]

/-- `Multiset.Rel` on singletons reduces to the base relation. -/
theorem multiset_rel_singleton_iff {α₁ α₂ : Type*} {r : α₁ → α₂ → Prop}
    {a : α₁} {b : α₂} : Multiset.Rel r {a} {b} ↔ r a b := by
  constructor
  · intro h
    rw [show ({a} : Multiset α₁) = a ::ₘ 0 from rfl, Multiset.rel_cons_left] at h
    rcases h with ⟨b', bs', hab, h0, heq⟩
    rw [Multiset.rel_zero_left] at h0
    subst h0
    have hbb' : b = b' := by
      have hm : b ∈ (b' ::ₘ 0 : Multiset α₂) := by rw [← heq]; exact Multiset.mem_singleton_self b
      exact Multiset.mem_singleton.mp hm
    rwa [hbb']
  · intro h; exact Multiset.Rel.cons h .zero

/-- If `CongrEquiv B₂ (.not a) u`, then `u = .not a'` with `CongrEquiv B₂ a a'`. -/
theorem congrEquiv_B2_not_left {β : Type u} {γ : Type v} {a u : Term β γ}
    (h : CongrEquiv B₂ (.not a) u) : ∃ a', u = .not a' ∧ CongrEquiv B₂ a a' := by
  have hrel := congrEquiv_B2_orArgs_rel h
  simp only [Term.orArgs_not] at hrel
  cases u with
  | or u₁ u₂ =>
    have hcard := multiset_rel_card_eq hrel
    have hpos : ∀ s : Term β γ, 1 ≤ Multiset.card s.orArgs := by
      intro s
      induction s with
      | top | bvar _ | cvar _ | not _ => simp
      | or x y ihx ihy => simp only [Term.orArgs_or, Multiset.card_add]; omega
    simp only [Multiset.card_singleton, Term.orArgs_or, Multiset.card_add] at hcard
    have := hpos u₁
    have := hpos u₂
    omega
  | not a' =>
    -- Prove by induction on `CongrEquiv B₂` that `.not a =_B₂ .not a' → a =_B₂ a'`.
    have hinj : ∀ {x y : Term β γ}, CongrEquiv B₂ x y →
        ∀ {p q : Term β γ}, x = .not p → y = .not q → CongrEquiv B₂ p q := by
      intro x y hxy
      induction hxy with
      | rule heq σ =>
        intro p q hx hy
        rcases heq with rfl | rfl <;> simp at hx
      | refl _ =>
        intro p q hx hy
        rw [hx] at hy; cases hy; exact .refl _
      | symm _ ih =>
        intro p q hx hy
        exact (ih hy hx).symm
      | @trans t1 t2 t3 h₁ h₂ ih₁ ih₂ =>
        intro p q hx hy
        subst hx; subst hy
        have hmid : ∃ r : Term β γ, t2 = Term.not r := by
          have hr := congrEquiv_B2_orArgs_rel h₁
          simp only [Term.orArgs_not] at hr
          cases t2 with
          | not r => exact ⟨r, rfl⟩
          | or x y =>
            have hc := multiset_rel_card_eq hr
            have hpos : ∀ s : Term β γ, 1 ≤ Multiset.card s.orArgs := by
              intro s
              induction s with
              | top | bvar _ | cvar _ | not _ => simp
              | or u v ihu ihv => simp only [Term.orArgs_or, Multiset.card_add]; omega
            simp only [Multiset.card_singleton, Term.orArgs_or, Multiset.card_add] at hc
            have := hpos x; have := hpos y; omega
          | top =>
            have hsz := size_of_congrEquiv_B2 h₁
            simp only [Term.size_not, Term.size_top] at hsz
            have heq := congrEquiv_B2_eq_of_size_zero h₁ (by simpa using hsz)
            cases heq
          | bvar _ =>
            have hsz := size_of_congrEquiv_B2 h₁
            simp only [Term.size_not, Term.size_bvar] at hsz
            have heq := congrEquiv_B2_eq_of_size_zero h₁ (by simpa using hsz)
            cases heq
          | cvar _ =>
            have hsz := size_of_congrEquiv_B2 h₁
            simp only [Term.size_not, Term.size_cvar] at hsz
            have heq := congrEquiv_B2_eq_of_size_zero h₁ (by simpa using hsz)
            cases heq
        rcases hmid with ⟨r, hr⟩
        exact (ih₁ rfl hr).trans (ih₂ hr rfl)
      | not h' _ =>
        intro p q hx hy
        cases hx; cases hy; exact h'
      | or _ _ _ _ =>
        intro p q hx _; cases hx
    exact ⟨a', rfl, hinj h rfl rfl⟩
  | top =>
    have hsz := size_of_congrEquiv_B2 h
    simp only [Term.size_not, Term.size_top] at hsz
    have heq := congrEquiv_B2_eq_of_size_zero h (by simpa using hsz)
    cases heq
  | bvar _ =>
    have hsz := size_of_congrEquiv_B2 h
    simp only [Term.size_not, Term.size_bvar] at hsz
    have heq := congrEquiv_B2_eq_of_size_zero h (by simpa using hsz)
    cases heq
  | cvar _ =>
    have hsz := size_of_congrEquiv_B2 h
    simp only [Term.size_not, Term.size_cvar] at hsz
    have heq := congrEquiv_B2_eq_of_size_zero h (by simpa using hsz)
    cases heq

/-- If `CongrEquiv B₂ (a₁ ∨ a₂) u` and neither `a₁` nor `a₂` is a disjunction, then `u` is a
disjunction `u₁ ∨ u₂` with `(u₁, u₂)` `B₂`-equivalent to `(a₁, a₂)` or `(a₂, a₁)`. -/
theorem congrEquiv_B2_or_pair {β : Type u} {γ : Type v} {a₁ a₂ u : Term β γ}
    (ha₁ : ∀ x y, a₁ ≠ .or x y) (ha₂ : ∀ x y, a₂ ≠ .or x y)
    (h : CongrEquiv B₂ (.or a₁ a₂) u) :
    ∃ u₁ u₂, u = .or u₁ u₂ ∧
      ((CongrEquiv B₂ a₁ u₁ ∧ CongrEquiv B₂ a₂ u₂) ∨
       (CongrEquiv B₂ a₁ u₂ ∧ CongrEquiv B₂ a₂ u₁)) := by
  have hcard1 : ∀ t : Term β γ, (∀ x y, t ≠ .or x y) → t.orArgs = {t} := by
    intro t ht
    cases t with
    | top | bvar _ | cvar _ | not _ => simp
    | or x y => exact (ht x y rfl).elim
  have hrel := congrEquiv_B2_orArgs_rel h
  rw [Term.orArgs_or, hcard1 a₁ ha₁, hcard1 a₂ ha₂] at hrel
  have hpos : ∀ s : Term β γ, 1 ≤ Multiset.card s.orArgs := by
    intro s
    induction s with
    | top | bvar _ | cvar _ | not _ => simp
    | or x y ihx ihy => simp only [Term.orArgs_or, Multiset.card_add]; omega
  cases u with
  | top | bvar _ | cvar _ | not _ =>
    have hc := multiset_rel_card_eq hrel
    simp at hc
  | or u₁ u₂ =>
    have hc := multiset_rel_card_eq hrel
    simp only [Term.orArgs_or, Multiset.card_add, Multiset.card_singleton] at hc
    have h1 := hpos u₁
    have h2 := hpos u₂
    have hc1 : Multiset.card u₁.orArgs = 1 := by omega
    have hc2 : Multiset.card u₂.orArgs = 1 := by omega
    have hsing : ∀ s : Term β γ, Multiset.card s.orArgs = 1 → s.orArgs = {s} := by
      intro s hs
      cases s with
      | top | bvar _ | cvar _ | not _ => simp
      | or x y =>
        simp only [Term.orArgs_or, Multiset.card_add] at hs
        have := hpos x; have := hpos y; omega
    rw [Term.orArgs_or, hsing u₁ hc1, hsing u₂ hc2] at hrel
    have hpair : ({a₁} + {a₂} : Multiset (Term β γ)) = a₁ ::ₘ {a₂} := rfl
    have hpair' : ({u₁} + {u₂} : Multiset (Term β γ)) = u₁ ::ₘ {u₂} := rfl
    rw [hpair, hpair'] at hrel
    rw [Multiset.rel_cons_left] at hrel
    rcases hrel with ⟨v, vs, h1v, hrel2, hmem⟩
    have hvs : (v = u₁ ∧ vs = {u₂}) ∨ (v = u₂ ∧ vs = {u₁}) := by
      have hm : v ∈ (u₁ ::ₘ {u₂} : Multiset (Term β γ)) := by rw [hmem]; simp
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hm
      rcases hm with hvu1 | hvu2
      · subst hvu1
        left; exact ⟨rfl, (Multiset.cons_inj_right v).mp hmem.symm⟩
      · subst hvu2
        right
        have hmem' : (v ::ₘ {u₁} : Multiset (Term β γ)) = v ::ₘ vs := by
          change ({v, u₁} : Multiset (Term β γ)) = v ::ₘ vs
          rw [Multiset.pair_comm]; exact hmem
        exact ⟨rfl, (Multiset.cons_inj_right v).mp hmem'.symm⟩
    rcases hvs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨v, u₂, rfl, Or.inl ⟨h1v, multiset_rel_singleton_iff.mp hrel2⟩⟩
    · exact ⟨u₁, v, rfl, Or.inr ⟨h1v, multiset_rel_singleton_iff.mp hrel2⟩⟩

/-- A literal has singleton `orArgs`. -/
@[simp]
theorem Term.orArgs_lit {β : Type u} (l : Lit β) : l.toTerm.orArgs = {l.toTerm} := by
  cases l <;> simp

/-- Every element in `orArgs` of a term `B₂`-equivalent to a disjunction of size-0 terms
is equal to one of those size-0 terms, and `orArgs` is preserved identically. -/
theorem congrEquiv_B2_orArgs_eq_of_size_zero {β : Type u} {γ : Type v} {t₁ t₂ : Term β γ}
    (h : CongrEquiv B₂ t₁ t₂) (h0 : ∀ s ∈ t₁.orArgs, s.size = 0) :
    t₁.orArgs = t₂.orArgs := by
  have hrel := congrEquiv_B2_orArgs_rel h
  refine Multiset.rel_eq.mp (hrel.mono ?_)
  intro a ha b _ hab
  exact congrEquiv_B2_eq_of_size_zero hab (h0 a ha)

/-! ### Semantic Invariants for Normal Form Separation -/

/-- Variable `v` is essential for circuit `c` iff flipping `v` changes the output of `c`
on at least one valuation. -/
def IsEssentialVar {β : Type u} (c : BitCircuit β) (v : β) : Prop :=
  ∃ V : β → Bool, c.eval V ≠ c.eval (fun b => by classical exact if b = v then !(V v) else V b)

/-- Construct an `IsEssentialVar` witness from a concrete valuation `V`. -/
theorem IsEssentialVar.intro {β : Type u} {c : BitCircuit β} {v : β} (V : β → Bool)
    (h : c.eval V ≠ c.eval (fun b => by classical exact if b = v then !(V v) else V b)) :
    IsEssentialVar c v :=
  ⟨V, h⟩

/-- `LogEquiv` preserves essential variables. -/
theorem isEssentialVar_congr {β : Type u} {c₁ c₂ : BitCircuit β} (h : LogEquiv c₁ c₂) (v : β) :
    IsEssentialVar c₁ v ↔ IsEssentialVar c₂ v := by
  constructor <;> rintro ⟨V, hV⟩ <;> refine ⟨V, ?_⟩
  · rwa [← h.eval_eq V, ← h.eval_eq _]
  · rwa [h.eval_eq V, h.eval_eq _]

/-- Negation preserves essential variables. -/
theorem isEssentialVar_not_iff {β : Type u} (c : BitCircuit β) (v : β) :
    IsEssentialVar (.not c) v ↔ IsEssentialVar c v := by
  simp [IsEssentialVar]

/-- Every essential variable occurs in `c.bvars`. -/
theorem mem_bvars_of_isEssentialVar {β : Type u} [DecidableEq β] {c : BitCircuit β} {v : β}
    (hv : IsEssentialVar c v) : v ∈ c.bvars := by
  by_contra hnot
  rcases hv with ⟨V, hV⟩
  apply hV
  apply Term.eval_congr_bvars
  intro b hb
  have hne : b ≠ v := fun h => hnot (h ▸ hb)
  classical simp [hne]

/-- Literal `l` forces circuit `c` to take truth value `val`. -/
def ForcesVal {β : Type u} (c : BitCircuit β) (l : Lit β) (val : Bool) : Prop :=
  ∀ V : β → Bool, l.eval V = true → c.eval V = val

/-- Construct a `ForcesVal` proof. -/
theorem ForcesVal.intro {β : Type u} {c : BitCircuit β} {l : Lit β} {val : Bool}
    (h : ∀ V : β → Bool, l.eval V = true → c.eval V = val) : ForcesVal c l val :=
  h

/-- Apply `ForcesVal` to a valuation satisfying `l`. -/
theorem ForcesVal.apply {β : Type u} {c : BitCircuit β} {l : Lit β} {val : Bool}
    (h : ForcesVal c l val) (V : β → Bool) (hl : l.eval V = true) : c.eval V = val :=
  h V hl

/-- `LogEquiv` preserves `ForcesVal`. -/
theorem forcesVal_congr {β : Type u} {c₁ c₂ : BitCircuit β} (h : LogEquiv c₁ c₂)
    (l : Lit β) (val : Bool) : ForcesVal c₁ l val ↔ ForcesVal c₂ l val := by
  constructor <;> intro hf V hV
  · rw [← h.eval_eq V]; exact hf V hV
  · rw [h.eval_eq V]; exact hf V hV

/-- Boolean valuation assigning `(x, y)` to `(v₁, v₂)` and `false` elsewhere. -/
noncomputable def assign2 {β : Type u} (v₁ v₂ : β) (x y : Bool) : β → Bool := fun b => by
  classical exact if b = v₁ then x else if b = v₂ then y else false

/-- Pointwise evaluation formula for `assign2`. -/
theorem assign2_apply {β : Type u} [DecidableEq β] (v₁ v₂ : β) (x y : Bool) (b : β) :
    assign2 v₁ v₂ x y b = if b = v₁ then x else if b = v₂ then y else false := by
  classical simp only [assign2]; congr

/-- Boolean valuation assigning `(x, y, z)` to `(v₁, v₂, v₃)` and `false` elsewhere. -/
noncomputable def assign3 {β : Type u} (v₁ v₂ v₃ : β) (x y z : Bool) : β → Bool := fun b => by
  classical exact if b = v₁ then x else if b = v₂ then y else if b = v₃ then z else false

/-- Pointwise evaluation formula for `assign3`. -/
theorem assign3_apply {β : Type u} [DecidableEq β] (v₁ v₂ v₃ : β) (x y z : Bool) (b : β) :
    assign3 v₁ v₂ v₃ x y z b =
      if b = v₁ then x else if b = v₂ then y else if b = v₃ then z else false := by
  classical simp only [assign3]; congr

@[simp] theorem assign3_first {β : Type u} (v₁ v₂ v₃ : β) (x y z : Bool) :
    assign3 v₁ v₂ v₃ x y z v₁ = x := by
  classical simp [assign3]

theorem assign3_second {β : Type u} {v₁ v₂ v₃ : β} (h : v₂ ≠ v₁) (x y z : Bool) :
    assign3 v₁ v₂ v₃ x y z v₂ = y := by
  classical simp [assign3, h]

theorem assign3_third {β : Type u} {v₁ v₂ v₃ : β} (h1 : v₃ ≠ v₁) (h2 : v₃ ≠ v₂) (x y z : Bool) :
    assign3 v₁ v₂ v₃ x y z v₃ = z := by
  classical simp [assign3, h1, h2]

/-- Evaluate a literal at `assign3` when its variable is the first slot. -/
theorem Lit.eval_assign3_first {β : Type u} (l : Lit β) (v₂ v₃ : β) (x y z : Bool) :
    l.eval (assign3 l.var v₂ v₃ x y z) = (if l.pol then x else !x) := by
  cases l <;> simp [assign3_first]

/-- Evaluate a literal at `assign3` when its variable is the second slot. -/
theorem Lit.eval_assign3_second {β : Type u} (l : Lit β) {v₁ v₃ : β}
    (h : l.var ≠ v₁) (x y z : Bool) :
    l.eval (assign3 v₁ l.var v₃ x y z) = (if l.pol then y else !y) := by
  cases l <;> (simp only [Lit.var_pos, Lit.var_neg] at h; simp [assign3_second h])

/-- Evaluate a literal at `assign3` when its variable is the third slot. -/
theorem Lit.eval_assign3_third {β : Type u} (l : Lit β) {v₁ v₂ : β}
    (h1 : l.var ≠ v₁) (h2 : l.var ≠ v₂) (x y z : Bool) :
    l.eval (assign3 v₁ v₂ l.var x y z) = (if l.pol then z else !z) := by
  cases l <;> (simp only [Lit.var_pos, Lit.var_neg] at h1 h2; simp [assign3_third h1 h2])

/-- Flipping the first variable of `assign3`. -/
theorem flip_assign3_first {β : Type u} (v₁ v₂ v₃ : β) (x y z : Bool) :
    (fun b => by classical
      exact if b = v₁ then !(assign3 v₁ v₂ v₃ x y z v₁) else assign3 v₁ v₂ v₃ x y z b) =
      assign3 v₁ v₂ v₃ (!x) y z := by
  classical
  funext b
  by_cases h1 : b = v₁
  · subst h1; simp [assign3]
  · simp [assign3, h1]

/-- Flipping the second variable of `assign3`. -/
theorem flip_assign3_second {β : Type u} {v₁ v₂ v₃ : β} (h : v₂ ≠ v₁) (x y z : Bool) :
    (fun b => by classical
      exact if b = v₂ then !(assign3 v₁ v₂ v₃ x y z v₂) else assign3 v₁ v₂ v₃ x y z b) =
      assign3 v₁ v₂ v₃ x (!y) z := by
  classical
  funext b
  by_cases h2 : b = v₂
  · subst h2; simp [assign3, h]
  · simp [assign3, h2]

/-- Flipping the third variable of `assign3`. -/
theorem flip_assign3_third {β : Type u} {v₁ v₂ v₃ : β} (h1 : v₃ ≠ v₁) (h2 : v₃ ≠ v₂)
    (x y z : Bool) :
    (fun b => by classical
      exact if b = v₃ then !(assign3 v₁ v₂ v₃ x y z v₃) else assign3 v₁ v₂ v₃ x y z b) =
      assign3 v₁ v₂ v₃ x y (!z) := by
  classical
  funext b
  by_cases h3 : b = v₃
  · subst h3; simp [assign3, h1, h2]
  · simp [assign3, h3]

/-- `assign3` is symmetric in its first two variables when they are distinct. -/
theorem assign3_swap12 {β : Type u} {v₁ v₂ v₃ : β} (h : v₁ ≠ v₂) (x y z : Bool) :
    assign3 v₂ v₁ v₃ y x z = assign3 v₁ v₂ v₃ x y z := by
  classical
  funext b
  simp only [assign3]
  by_cases h1 : b = v₁
  · subst h1; simp [h]
  · by_cases h2 : b = v₂
    · subst h2; simp [h1]
    · simp [h1, h2]

/-- `assign3` is symmetric in its last two variables when they are distinct. -/
theorem assign3_swap23 {β : Type u} {v₁ v₂ v₃ : β} (h : v₂ ≠ v₃) (x y z : Bool) :
    assign3 v₁ v₃ v₂ x z y = assign3 v₁ v₂ v₃ x y z := by
  classical
  funext b
  simp only [assign3]
  by_cases h1 : b = v₁
  · subst h1; simp
  · by_cases h2 : b = v₂
    · subst h2; simp [h]
    · by_cases h3 : b = v₃
      · subst h3; simp [h1, h2]
      · simp [h1, h2, h3]

/-- Number of satisfying assignments out of the `4` assignments on `(v₁, v₂)`. -/
noncomputable def trueCount2 {β : Type u} (c : BitCircuit β) (v₁ v₂ : β) : ℕ :=
  (Finset.univ.filter fun p : Bool × Bool => c.eval (assign2 v₁ v₂ p.1 p.2) = true).card

/-- Number of satisfying assignments out of the `8` assignments on `(v₁, v₂, v₃)`. -/
noncomputable def trueCount3 {β : Type u} (c : BitCircuit β) (v₁ v₂ v₃ : β) : ℕ :=
  (Finset.univ.filter fun p : Bool × Bool × Bool =>
    c.eval (assign3 v₁ v₂ v₃ p.1 p.2.1 p.2.2) = true).card

/-- `LogEquiv` preserves `trueCount2`. -/
theorem trueCount2_congr {β : Type u} {c₁ c₂ : BitCircuit β} (h : LogEquiv c₁ c₂)
    (v₁ v₂ : β) : trueCount2 c₁ v₁ v₂ = trueCount2 c₂ v₁ v₂ := by
  unfold trueCount2
  congr 1; ext p; simp [h.eval_eq]

/-- Evaluate `trueCount2` by matching a computable Boolean truth function
`f : Bool → Bool → Bool`. -/
theorem trueCount2_eq_of_fun {β : Type u} (c : BitCircuit β) (v₁ v₂ : β)
    (f : Bool → Bool → Bool) (hf : ∀ x y : Bool, c.eval (assign2 v₁ v₂ x y) = f x y) :
    trueCount2 c v₁ v₂ = (Finset.univ.filter fun p : Bool × Bool => f p.1 p.2 = true).card := by
  unfold trueCount2
  congr 1; ext ⟨x, y⟩; simp [hf x y]

/-- Evaluate `trueCount3` by matching a computable Boolean truth function
`f : Bool → Bool → Bool → Bool`. -/
theorem trueCount3_eq_of_fun {β : Type u} (c : BitCircuit β) (v₁ v₂ v₃ : β)
    (f : Bool → Bool → Bool → Bool)
    (hf : ∀ x y z : Bool, c.eval (assign3 v₁ v₂ v₃ x y z) = f x y z) :
    trueCount3 c v₁ v₂ v₃ =
      (Finset.univ.filter fun p : Bool × Bool × Bool => f p.1 p.2.1 p.2.2 = true).card := by
  unfold trueCount3
  congr 1; ext ⟨x, y, z⟩; simp [hf x y z]

/-- `LogEquiv` preserves `trueCount3`. -/
theorem trueCount3_congr {β : Type u} {c₁ c₂ : BitCircuit β} (h : LogEquiv c₁ c₂)
    (v₁ v₂ v₃ : β) : trueCount3 c₁ v₁ v₂ v₃ = trueCount3 c₂ v₁ v₂ v₃ := by
  unfold trueCount3
  congr 1; ext p; simp [h.eval_eq]

/-- `trueCount3` is symmetric in its first two arguments when they are distinct. -/
theorem trueCount3_swap12 {β : Type u} (c : BitCircuit β) {v₁ v₂ v₃ : β} (h : v₁ ≠ v₂) :
    trueCount3 c v₂ v₁ v₃ = trueCount3 c v₁ v₂ v₃ := by
  unfold trueCount3
  refine Finset.card_bij (fun p _ => (p.2.1, p.1, p.2.2)) ?_ ?_ ?_
  · intro ⟨x, y, z⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [← assign3_swap12 h y x z]
  · intro ⟨x₁, y₁, z₁⟩ _ ⟨x₂, y₂, z₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩; rfl
  · intro ⟨x, y, z⟩ hp
    refine ⟨(y, x, z), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [assign3_swap12 h x y z]

/-- `trueCount3` is symmetric in its last two arguments when they are distinct. -/
theorem trueCount3_swap23 {β : Type u} (c : BitCircuit β) {v₁ v₂ v₃ : β} (h : v₂ ≠ v₃) :
    trueCount3 c v₁ v₃ v₂ = trueCount3 c v₁ v₂ v₃ := by
  unfold trueCount3
  refine Finset.card_bij (fun p _ => (p.1, p.2.2, p.2.1)) ?_ ?_ ?_
  · intro ⟨x, y, z⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [← assign3_swap23 h x z y]
  · intro ⟨x₁, y₁, z₁⟩ _ ⟨x₂, y₂, z₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩; rfl
  · intro ⟨x, y, z⟩ hp
    refine ⟨(x, z, y), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [assign3_swap23 h x y z]

/-- `trueCount3` is invariant under any permutation of three pairwise distinct variables. -/
theorem trueCount3_perm {β : Type u} (c : BitCircuit β) {u₁ u₂ u₃ v₁ v₂ v₃ : β}
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    (h1 : v₁ = u₁ ∨ v₁ = u₂ ∨ v₁ = u₃)
    (h2 : v₂ = u₁ ∨ v₂ = u₂ ∨ v₂ = u₃)
    (h3 : v₃ = u₁ ∨ v₃ = u₂ ∨ v₃ = u₃) :
    trueCount3 c v₁ v₂ v₃ = trueCount3 c u₁ u₂ u₃ := by
  rcases h1 with rfl | rfl | rfl <;>
  rcases h2 with h2 | h2 | h2 <;>
  rcases h3 with h3 | h3 | h3 <;>
  subst_vars <;>
  first
  | exact (hv12 rfl).elim
  | exact (hv13 rfl).elim
  | exact (hv23 rfl).elim
  | rfl
  | exact trueCount3_swap23 c hu23
  | exact trueCount3_swap12 c hu12
  | exact (trueCount3_swap23 c hu13).trans (trueCount3_swap12 c hu12)
  | exact (trueCount3_swap12 c hu13).trans (trueCount3_swap23 c hu23)
  | exact (trueCount3_swap12 c hu23).trans ((trueCount3_swap23 c hu13).trans
      (trueCount3_swap12 c hu12))

/-! ### Theorem 1: Completeness of `(Σ, B₀, Δ₀)` for `L_0` (`main.tex:382-387`) -/

/-- Normal forms for `E₀` (Table 2, `main.tex:388-398`): `±⊤` and `±b_i`. -/
inductive IsNF0 {β : Type u} : BitCircuit β → Prop
  /-- Positive truth constant `⊤` (0.1+). -/
  | top : IsNF0 .top
  /-- Negative truth constant `¬⊤` (0.1-). -/
  | notTop : IsNF0 (.not .top)
  /-- Bit literal `±b` (0.2). -/
  | lit (l : Lit β) : IsNF0 l.toTerm

/-- Every `IsNF0` circuit is a normal form of `(Σ, B₀, Δ₀)` (and in fact of `(Σ, B₃, Δ₃Repair)`). -/
theorem isNF0_normal {β : Type u} {B R : Set Equation}
    (hB : B ⊆ B₂) (hR : R ⊆ Δ₃Repair) {n : BitCircuit β} (hn : IsNF0 n) :
    Relation.Normal (StepMod B R) n := by
  intro ⟨t', hstep⟩
  have hstep2 : StepMod B₂ Δ₃Repair n t' := hstep.mono hB hR
  rcases (StepMod.exists_iff.mp hstep2) with ⟨u, v, hnu, huv, _⟩
  have hsz0 : n.size = 0 := by cases hn <;> simp
  have hu : n = u := congrEquiv_B2_eq_of_size_zero hnu hsz0
  subst hu
  have hnoStep : ∀ {a b : BitCircuit β}, Step Δ₃Repair a b → ¬ IsNF0 a := by
    have hnoRule : ∀ {x : BitCircuit β} {eq : Equation} (heq : eq ∈ Δ₃Repair)
        (σ : Subst ℕ ℕ β Empty), σ.apply eq.lhs = x →
        x ≠ .top ∧ (∀ v, x ≠ .bvar v) ∧ x ≠ .not .top ∧ (∀ v, x ≠ .not (.bvar v)) := by
      intro x eq heq σ hx
      subst hx
      rcases heq with (((((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl))) | rfl)
      all_goals
        simp
    have hnoAtom : ∀ {t u : BitCircuit β}, Step Δ₃Repair t u →
        t ≠ .top ∧ ∀ v, t ≠ .bvar v := by
      intro t u hs
      cases hs with
      | rule heq σ => exact ⟨(hnoRule heq σ rfl).1, (hnoRule heq σ rfl).2.1⟩
      | not _ => exact ⟨(by intro h; cases h), fun _ h => by cases h⟩
      | orLeft _ => exact ⟨(by intro h; cases h), fun _ h => by cases h⟩
      | orRight _ => exact ⟨(by intro h; cases h), fun _ h => by cases h⟩
    intro a b hab hna
    have hna' : a = .top ∨ a = .not .top ∨ (∃ v, a = .bvar v) ∨ (∃ v, a = .not (.bvar v)) := by
      cases hna with
      | top => exact Or.inl rfl
      | notTop => exact Or.inr (Or.inl rfl)
      | lit l =>
        cases l with
        | pos v => exact Or.inr (Or.inr (Or.inl ⟨v, rfl⟩))
        | neg v => exact Or.inr (Or.inr (Or.inr ⟨v, rfl⟩))
    cases hab with
    | rule heq σ =>
      have hnr := hnoRule heq σ rfl
      rcases hna' with h | h | ⟨v, h⟩ | ⟨v, h⟩
      · exact hnr.1 h
      · exact hnr.2.2.1 h
      · exact hnr.2.1 v h
      · exact hnr.2.2.2 v h
    | not hsub =>
      have hsn := hnoAtom hsub
      rcases hna' with h | h | ⟨_, h⟩ | ⟨v, h⟩
      · cases h
      · cases h; exact hsn.1 rfl
      · cases h
      · cases h; exact hsn.2 v rfl
    | orLeft _ =>
      rcases hna' with h | h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | orRight _ =>
      rcases hna' with h | h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  exact hnoStep huv hn

/-- Every circuit of size `0` rewrites under `(Σ, B₀, Δ₀)` to an `IsNF0` normal form. -/
theorem reduce_L0 {β : Type u} {c : BitCircuit β} (hc : c ∈ Lang 0) :
    ∃ n : BitCircuit β, IsNF0 n ∧ StepModStar B₀ Δ₀ c n := by
  rw [mem_lang_iff, Nat.le_zero] at hc
  induction c with
  | top => exact ⟨.top, .top, .refl⟩
  | bvar b => exact ⟨(Lit.pos b).toTerm, .lit (.pos b), .refl⟩
  | cvar e => exact Empty.elim e
  | or _ _ _ _ => simp at hc
  | not t ih =>
    simp only [Term.size_not] at hc
    obtain ⟨n, hn, hred⟩ := ih hc
    cases hn with
    | top => exact ⟨.not .top, .notTop, hred.not⟩
    | notTop =>
      exact ⟨.top, .top, hred.not.tail (stepMod_doubleNeg rfl .top)⟩
    | lit l =>
      exact ⟨l.flip.toTerm, .lit l.flip, hred.not.trans (stepStar_not_lit rfl l)⟩

/-- Pairwise semantic distinctness of `IsNF0` normal forms (exact syntactic equality). -/
theorem sep_NF0 {β : Type u} {n₁ n₂ : BitCircuit β}
    (h₁ : IsNF0 n₁) (h₂ : IsNF0 n₂) (hlog : LogEquiv n₁ n₂) : n₁ = n₂ := by
  classical
  cases h₁ with
  | top =>
    cases h₂ with
    | top => rfl
    | notTop => have := hlog.eval_eq (fun _ => false); simp at this
    | lit l =>
      have := hlog.eval_eq (fun _ => !l.pol)
      cases l <;> simp at this
  | notTop =>
    cases h₂ with
    | top => have := hlog.eval_eq (fun _ => false); simp at this
    | notTop => rfl
    | lit l =>
      have := hlog.eval_eq (fun _ => l.pol)
      cases l <;> simp at this
  | lit l₁ =>
    cases h₂ with
    | top =>
      have := hlog.eval_eq (fun _ => !l₁.pol)
      cases l₁ <;> simp at this
    | notTop =>
      have := hlog.eval_eq (fun _ => l₁.pol)
      cases l₁ <;> simp at this
    | lit l₂ =>
      by_cases hv : l₁.var = l₂.var
      · have hp : l₁.pol = l₂.pol := by
          have := hlog.eval_eq (fun _ => true)
          cases l₁ <;> cases l₂ <;> simp_all
        have : l₁ = l₂ := (Lit.eq_iff l₁ l₂).mpr ⟨hv, hp⟩
        rw [this]
      · exfalso
        have := hlog.eval_eq (fun b => if b = l₁.var then l₁.pol else !l₂.pol)
        cases l₁ <;> cases l₂ <;> simp_all

/-- Theorem 1 (`main.tex:382-384`): `(Σ, B₀, Δ₀)` is complete for `L_0`. -/
theorem complete_L0 {β : Type u} : IsCompleteOn (β := β) B₀ Δ₀ (Lang 0) :=
  completeness_of_nf_set (NF := {n | IsNF0 n}) preservesLogEquiv_B0 preservesLogEquiv_Δ0
    (fun _ hc =>
      let ⟨n, hn, hred⟩ := reduce_L0 hc
      ⟨n, hn, hred, isNF0_normal (Set.empty_subset _)
        (Δ0_subset_Δ1.trans (Δ1_subset_Δ2.trans (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair))) hn⟩)
    (fun _ h₁ _ h₂ hlog => by rw [sep_NF0 h₁ h₂ hlog]; exact .refl _)

/-- Soundness and completeness biconditional for `(Σ, B₀, Δ₀)` on `L_0`. -/
theorem sound_and_complete_L0 {β : Type u} :
    ∀ c₁ ∈ (Lang 0 : Set (BitCircuit β)), ∀ c₂ ∈ Lang 0,
      LogEquiv c₁ c₂ ↔ RewritesToSameNF B₀ Δ₀ c₁ c₂ :=
  fun _ hc₁ _ hc₂ => ⟨complete_L0.apply hc₁ hc₂, (sound_E0 (Lang 0)).apply hc₁ hc₂⟩

/-- Canonical double-negation-free normalizer on `Term β γ` used for `B₀`-confluence. -/
private def norm0 {β : Type u} {γ : Type v} : Term β γ → Term β γ
  | .top => .top
  | .bvar b => .bvar b
  | .cvar c => .cvar c
  | .or a b => .or (norm0 a) (norm0 b)
  | .not t =>
    match norm0 t with
    | .not u => u
    | u => .not u

private theorem norm0_ne_not_not {β : Type u} {γ : Type v} (s : Term β γ) :
    ∀ x, norm0 s ≠ .not (.not x) := by
  induction s with
  | top | bvar _ | cvar _ | or _ _ => intro x h; cases h
  | not s ihs =>
    intro x h
    simp only [norm0] at h
    cases hs : norm0 s with
    | not y =>
      simp only [hs] at h
      exact ihs x.not (hs.trans (congrArg Term.not h))
    | top | bvar _ | cvar _ | or _ _ =>
      simp only [hs] at h; cases h

/-- Global `B₀`-confluence of `Δ₀` on the entire term algebra `Term β γ`. -/
theorem bConfluent_E0 {β : Type u} {γ : Type v} : BConfluent (β := β) (γ := γ) B₀ Δ₀ := by
  have hred : ∀ t : Term β γ, StepModStar B₀ Δ₀ t (norm0 t) := by
    intro t
    induction t with
    | top | bvar _ | cvar _ => exact .refl
    | or a b iha ihb => exact iha.or ihb
    | not t ih =>
      simp only [norm0]
      cases hnt : norm0 t with
      | not u =>
        rw [hnt] at ih
        exact ih.not.tail (stepMod_doubleNeg rfl u)
      | top | bvar _ | cvar _ | or _ _ =>
        rw [hnt] at ih
        exact ih.not
  have hinv : ∀ {t₁ t₂ : Term β γ}, Step Δ₀ t₁ t₂ → norm0 t₁ = norm0 t₂ := by
    intro t₁ t₂ h
    induction h with
    | rule heq σ =>
      rcases heq with rfl
      simp only [ruleDoubleNeg_lhs, ruleDoubleNeg_rhs, Subst.apply_not, Subst.apply_cvar, norm0]
      cases h0 : norm0 (σ.circ 0) with
      | not u =>
        cases u with
        | not w => exact (norm0_ne_not_not _ w h0).elim
        | top | bvar _ | cvar _ | or _ _ => rfl
      | top | bvar _ | cvar _ | or _ _ => rfl
    | not _ ih => simp only [norm0, ih]
    | orLeft _ ih => simp only [norm0, ih]
    | orRight _ ih => simp only [norm0, ih]
  have hinvStar : ∀ {t₁ t₂ : Term β γ}, StepModStar B₀ Δ₀ t₁ t₂ → norm0 t₁ = norm0 t₂ := by
    intro t₁ t₂ h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      rcases (StepMod.exists_iff.mp hstep) with ⟨u, v, h₁u, huv, hv₂⟩
      obtain rfl := CongrEquiv.empty_iff.mp h₁u
      obtain rfl := CongrEquiv.empty_iff.mp hv₂
      exact ih.trans (hinv huv)
  refine BConfluent.intro fun t t₁ t₂ h₁ h₂ => ?_
  refine BJoinable.intro (hred t₁) (hred t₂) ?_
  rw [← hinvStar h₁, ← hinvStar h₂]
  exact .refl _

/-! ### Theorem 2: Completeness of `(Σ, B₁, Δ₁)` for `L_1` (`main.tex:415-444`) -/

/-- Normal forms for `E₁` (Table 4, `main.tex:420-431`): `±⊤`, `±b_i`, `±(l₀ ∨ l₁)` with
distinct bit variables. -/
inductive IsNF1 {β : Type u} : BitCircuit β → Prop
  /-- Any `L_0` normal form (0.1, 0.2). -/
  | nf0 {n : BitCircuit β} : IsNF0 n → IsNF1 n
  /-- Positive size-1 disjunction `l₀ ∨ l₁` with distinct variables (1.1+). -/
  | or2 (l₀ l₁ : Lit β) (hne : l₀.var ≠ l₁.var) : IsNF1 (.or l₀.toTerm l₁.toTerm)
  /-- Negated size-1 disjunction `¬(l₀ ∨ l₁)` with distinct variables (1.1-). -/
  | notOr2 (l₀ l₁ : Lit β) (hne : l₀.var ≠ l₁.var) : IsNF1 (.not (.or l₀.toTerm l₁.toTerm))

/-- A literal term is never a disjunction. -/
theorem lit_toTerm_ne_or {β : Type u} (l : Lit β) (x y : BitCircuit β) :
    l.toTerm ≠ .or x y := by
  cases l <;> intro h <;> cases h

/-- A literal term is never `⊤`. -/
theorem lit_toTerm_ne_top {β : Type u} (l : Lit β) : l.toTerm ≠ .top := by
  cases l <;> intro h <;> cases h

/-- A literal term is never `¬⊤`. -/
theorem lit_toTerm_ne_not_top {β : Type u} (l : Lit β) : l.toTerm ≠ .not .top := by
  cases l <;> intro h <;> cases h

/-- Two literals with distinct variables cannot be negations of each other. -/
theorem lit_toTerm_ne_not_lit_of_var_ne {β : Type u} {l₀ l₁ : Lit β}
    (hne : l₀.var ≠ l₁.var) : l₀.toTerm ≠ .not l₁.toTerm := by
  cases l₀ <;> cases l₁ <;> intro h <;> cases h
  exact hne rfl

/-- `IsNF1` is invariant under `B₂`-equivalence (and hence under `B₁`-equivalence). -/
theorem isNF1_of_congrEquiv_B2 {β : Type u} {n u : BitCircuit β}
    (hn : IsNF1 n) (h : CongrEquiv B₂ n u) : IsNF1 u := by
  cases hn with
  | nf0 h0 =>
    have hsz : n.size = 0 := by cases h0 <;> simp
    rw [← congrEquiv_B2_eq_of_size_zero h hsz]
    exact .nf0 h0
  | or2 l₀ l₁ hne =>
    obtain ⟨u₁, u₂, rfl, hcases⟩ :=
      congrEquiv_B2_or_pair (lit_toTerm_ne_or l₀) (lit_toTerm_ne_or l₁) h
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← congrEquiv_B2_eq_of_size_zero h1 l₀.size_toTerm,
        ← congrEquiv_B2_eq_of_size_zero h2 l₁.size_toTerm]
      exact .or2 l₀ l₁ hne
    · rw [← congrEquiv_B2_eq_of_size_zero h2 l₁.size_toTerm,
        ← congrEquiv_B2_eq_of_size_zero h1 l₀.size_toTerm]
      exact .or2 l₁ l₀ hne.symm
  | notOr2 l₀ l₁ hne =>
    obtain ⟨a', rfl, ha'⟩ := congrEquiv_B2_not_left h
    obtain ⟨u₁, u₂, rfl, hcases⟩ :=
      congrEquiv_B2_or_pair (lit_toTerm_ne_or l₀) (lit_toTerm_ne_or l₁) ha'
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← congrEquiv_B2_eq_of_size_zero h1 l₀.size_toTerm,
        ← congrEquiv_B2_eq_of_size_zero h2 l₁.size_toTerm]
      exact .notOr2 l₀ l₁ hne
    · rw [← congrEquiv_B2_eq_of_size_zero h2 l₁.size_toTerm,
        ← congrEquiv_B2_eq_of_size_zero h1 l₀.size_toTerm]
      exact .notOr2 l₁ l₀ hne.symm

private theorem not_step_Δ3Repair_of_or2 {β : Type u} {l₀ l₁ : Lit β} (hne : l₀.var ≠ l₁.var)
    {a v : BitCircuit β} (h : Step Δ₃Repair a v) (ha : a = .or l₀.toTerm l₁.toTerm) : False := by
  cases h with
  | rule heq σ =>
    rcases heq with (((((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl))) | rfl)
    · simp only [ruleDoubleNeg_lhs, Subst.apply_not] at ha; cases ha
    · simp only [ruleAnnihilation_lhs, Subst.apply_or, Subst.apply_top, Term.or.injEq] at ha
      exact lit_toTerm_ne_top l₁ ha.2.symm
    · simp only [ruleIdentity_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_top, Term.or.injEq
        ] at ha
      exact lit_toTerm_ne_not_top l₁ ha.2.symm
    · simp only [ruleIdem0_lhs, Subst.apply_or, Subst.apply_bvar, Term.or.injEq] at ha
      have hlit : l₀.toTerm = l₁.toTerm := ha.1.symm.trans ha.2
      exact hne (congrArg Lit.var (Lit.toTerm_injective hlit))
    · simp only [ruleCompl_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar, Term.or.injEq
        ] at ha
      have hlit : l₁.toTerm = .not l₀.toTerm := ha.2.symm.trans (congrArg Term.not ha.1)
      exact lit_toTerm_ne_not_lit_of_var_ne hne.symm hlit
    all_goals
      simp only [ruleDistrCompl_lhs, ruleAbsorption_lhs, ruleAbsorptionDual_lhs, ruleDistr_lhs,
          ruleDistrDual_lhs, ruleIdem1_lhs, ruleDistr1_lhs, ruleDistr2_lhs, ruleAbs2_lhs,
          ruleAbs2Dual_lhs, ruleNegComplDistr_lhs, Subst.apply_or, Subst.apply_not,
          Subst.apply_bvar, Term.or.injEq] at ha
      cases l₀ <;> simp at ha
  | not _ => cases ha
  | orLeft hsub =>
    cases ha
    exact isNF0_normal (Set.empty_subset _) subset_rfl (.lit l₀) ⟨_, StepMod.of_step hsub⟩
  | orRight hsub =>
    cases ha
    exact isNF0_normal (Set.empty_subset _) subset_rfl (.lit l₁) ⟨_, StepMod.of_step hsub⟩

/-- Every `IsNF1` circuit is a normal form of `(Σ, B₁, Δ₁)` (and in fact of `(Σ, B₃, Δ₃Repair)`). -/
theorem isNF1_normal {β : Type u} {B R : Set Equation}
    (hB : B ⊆ B₂) (hR : R ⊆ Δ₃Repair) {n : BitCircuit β} (hn : IsNF1 n) :
    Relation.Normal (StepMod B R) n := by
  intro ⟨t', hstep⟩
  rcases (StepMod.exists_iff.mp (hstep.mono hB hR)) with ⟨u, v, hnu, huv, _⟩
  have hu : IsNF1 u := isNF1_of_congrEquiv_B2 hn hnu
  cases hu with
  | nf0 h0 => exact isNF0_normal subset_rfl subset_rfl h0 ⟨v, StepMod.of_step huv⟩
  | or2 l₀ l₁ hne => exact not_step_Δ3Repair_of_or2 hne huv rfl
  | notOr2 l₀ l₁ hne =>
    have hno : ∀ {a b : BitCircuit β}, Step Δ₃Repair a b →
        a = .not (.or l₀.toTerm l₁.toTerm) → False := by
      intro a b hs ha
      cases hs with
      | not hsub =>
        cases ha
        exact not_step_Δ3Repair_of_or2 hne hsub rfl
      | orLeft _ | orRight _ => cases ha
      | rule heq σ =>
        rcases heq with (((((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl | rfl | rfl))) | rfl)
        all_goals
          cases l₀ <;> cases l₁ <;>
            simp at ha
    exact hno huv rfl

/-- Helper: reduce `a ∨ b` where both `a, b` are `IsNF0` to an `IsNF1` normal form under
`(B₁, Δ₁)`. -/
theorem reduce_or_nf0 {β : Type u} {a b : BitCircuit β} (ha : IsNF0 a) (hb : IsNF0 b) :
    ∃ n : BitCircuit β, IsNF1 n ∧ StepModStar B₁ Δ₁ (.or a b) n := by
  have hComm : eqComm ∈ B₁ := rfl
  have hAnn : ruleAnnihilation ∈ Δ₁ := Or.inr (Or.inl rfl)
  have hId : ruleIdentity ∈ Δ₁ := Or.inr (Or.inr (Or.inl rfl))
  have hIdem : ruleIdem0 ∈ Δ₁ := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hCompl : ruleCompl ∈ Δ₁ := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  cases ha with
  | top => exact ⟨.top, .nf0 .top, .single (stepMod_annihil_left hComm hAnn b)⟩
  | notTop => exact ⟨b, .nf0 hb, .single (stepMod_ident_left hComm hId b)⟩
  | lit l₀ =>
    cases hb with
    | top => exact ⟨.top, .nf0 .top, .single (stepMod_annihil_right hAnn l₀.toTerm)⟩
    | notTop =>
      exact ⟨l₀.toTerm, .nf0 (.lit l₀), .single (stepMod_ident_right hId l₀.toTerm)⟩
    | lit l₁ =>
      by_cases hv : l₀.var = l₁.var
      · rcases Lit.eq_or_eq_flip_of_var_eq hv with rfl | rfl
        · exact ⟨l₀.toTerm, .nf0 (.lit l₀), .single (stepMod_idem0 hIdem l₀.leastSort_toTerm)⟩
        · exact ⟨.top, .nf0 .top, by
            have := stepStar_lit_or_flip (B := B₁) (R := Δ₁) hComm hCompl l₁.flip
            simpa using this⟩
      · exact ⟨.or l₀.toTerm l₁.toTerm, .or2 l₀ l₁ hv, .refl⟩

/-- Helper: negating an `IsNF1` circuit reduces under `(B₀, Δ₀)` to an `IsNF1` circuit. -/
theorem reduce_not_nf1 {β : Type u} {n : BitCircuit β} (hn : IsNF1 n) :
    ∃ m : BitCircuit β, IsNF1 m ∧ StepModStar B₀ Δ₀ (.not n) m := by
  cases hn with
  | nf0 h0 =>
    cases h0 with
    | top => exact ⟨.not .top, .nf0 .notTop, .refl⟩
    | notTop => exact ⟨.top, .nf0 .top, .single (stepMod_doubleNeg rfl .top)⟩
    | lit l => exact ⟨l.flip.toTerm, .nf0 (.lit l.flip), stepStar_not_lit rfl l⟩
  | or2 l₀ l₁ hne => exact ⟨.not (.or l₀.toTerm l₁.toTerm), .notOr2 l₀ l₁ hne, .refl⟩
  | notOr2 l₀ l₁ hne =>
    exact ⟨.or l₀.toTerm l₁.toTerm, .or2 l₀ l₁ hne, .single (stepMod_doubleNeg rfl _)⟩

/-- Every circuit of size `≤ 1` rewrites under `(Σ, B₁, Δ₁)` to an `IsNF1` normal form. -/
theorem reduce_L1 {β : Type u} {c : BitCircuit β} (hc : c ∈ Lang 1) :
    ∃ n : BitCircuit β, IsNF1 n ∧ StepModStar B₁ Δ₁ c n := by
  rw [mem_lang_iff] at hc
  induction c with
  | top => exact ⟨.top, .nf0 .top, .refl⟩
  | bvar b => exact ⟨(Lit.pos b).toTerm, .nf0 (.lit (.pos b)), .refl⟩
  | cvar e => exact Empty.elim e
  | not t ih =>
    simp only [Term.size_not] at hc
    obtain ⟨n, hn, hred⟩ := ih hc
    obtain ⟨m, hm, hnot⟩ := reduce_not_nf1 hn
    exact ⟨m, hm, hred.not.trans (hnot.mono B0_subset_B1 Δ0_subset_Δ1)⟩
  | or a b _ _ =>
    simp only [Term.size_or] at hc
    have ha0 : a ∈ Lang 0 := by rw [mem_lang_iff]; omega
    have hb0 : b ∈ Lang 0 := by rw [mem_lang_iff]; omega
    obtain ⟨na, hna, hreda⟩ := reduce_L0 ha0
    obtain ⟨nb, hnb, hredb⟩ := reduce_L0 hb0
    obtain ⟨m, hm, hredm⟩ := reduce_or_nf0 hna hnb
    exact ⟨m, hm, ((hreda.mono B0_subset_B1 Δ0_subset_Δ1).or
      (hredb.mono B0_subset_B1 Δ0_subset_Δ1)).trans hredm⟩

/-- Essential variables of `l₀ ∨ l₁` (`l₀.var ≠ l₁.var`) are precisely `{l₀.var, l₁.var}`. -/
theorem isEssentialVar_or2_iff {β : Type u} {l₀ l₁ : Lit β} (hne : l₀.var ≠ l₁.var) (v : β) :
    IsEssentialVar (.or l₀.toTerm l₁.toTerm) v ↔ v = l₀.var ∨ v = l₁.var := by
  classical
  constructor
  · intro hv
    have hm := mem_bvars_of_isEssentialVar hv
    cases l₀ <;> cases l₁ <;>
      simpa only [Lit.toTerm_pos, Lit.toTerm_neg, Lit.var_pos, Lit.var_neg, Term.bvars_or,
        Term.bvars_not, Term.bvars_bvar, Finset.mem_union, Finset.mem_singleton] using hm
  · rintro (rfl | rfl)
    · refine ⟨assign2 l₀.var l₁.var l₀.pol (!l₁.pol), ?_⟩
      cases l₀ <;> cases l₁ <;> simp only [Lit.var_pos, Lit.var_neg] at hne <;>
        simp [assign2, hne, hne.symm]
    · refine ⟨assign2 l₀.var l₁.var (!l₀.pol) l₁.pol, ?_⟩
      cases l₀ <;> cases l₁ <;> simp only [Lit.var_pos, Lit.var_neg] at hne <;>
        simp [assign2, hne, hne.symm]

/-- `IsNF0` circuits have at most 1 essential variable, so they cannot be logically equivalent
to `±(l₀ ∨ l₁)` (`l₀.var ≠ l₁.var`). -/
theorem not_logEquiv_nf0_or2 {β : Type u} {n : BitCircuit β} (hn : IsNF0 n)
    {l₀ l₁ : Lit β} (hne : l₀.var ≠ l₁.var) :
    ¬ LogEquiv n (.or l₀.toTerm l₁.toTerm) ∧ ¬ LogEquiv n (.not (.or l₀.toTerm l₁.toTerm)) := by
  classical
  have h2 : ∀ c : BitCircuit β, IsEssentialVar c l₀.var → IsEssentialVar c l₁.var →
      ¬ LogEquiv n c := by
    intro c he0 he1 hlog
    have h0' := (isEssentialVar_congr hlog l₀.var).mpr he0
    have h1' := (isEssentialVar_congr hlog l₁.var).mpr he1
    have hm0 := mem_bvars_of_isEssentialVar h0'
    have hm1 := mem_bvars_of_isEssentialVar h1'
    cases hn with
    | top | notTop => simp at hm0
    | lit l =>
      cases l <;> simp at hm0 hm1 <;> exact hne (hm0.trans hm1.symm)
  refine ⟨h2 _ ((isEssentialVar_or2_iff hne l₀.var).mpr (Or.inl rfl))
      ((isEssentialVar_or2_iff hne l₁.var).mpr (Or.inr rfl)),
    h2 _ ((isEssentialVar_not_iff _ _).mpr ((isEssentialVar_or2_iff hne l₀.var).mpr (Or.inl rfl)))
      ((isEssentialVar_not_iff _ _).mpr ((isEssentialVar_or2_iff hne l₁.var).mpr (Or.inr rfl)))⟩

/-- `trueCount2` of `l₀ ∨ l₁` (`l₀.var ≠ l₁.var`) is `3`. -/
theorem trueCount2_or2 {β : Type u} {l₀ l₁ : Lit β} (hne : l₀.var ≠ l₁.var) :
    trueCount2 (.or l₀.toTerm l₁.toTerm) l₀.var l₁.var = 3 := by
  cases l₀ <;> cases l₁ <;> simp only [Lit.var_pos, Lit.var_neg] at hne
  · rw [trueCount2_eq_of_fun _ _ _ (fun x y => x || y) (fun x y => by simp [assign2, hne.symm])]
    decide
  · rw [trueCount2_eq_of_fun _ _ _ (fun x y => x || !y) (fun x y => by simp [assign2, hne.symm])]
    decide
  · rw [trueCount2_eq_of_fun _ _ _ (fun x y => !x || y) (fun x y => by simp [assign2, hne.symm])]
    decide
  · rw [trueCount2_eq_of_fun _ _ _ (fun x y => !x || !y) (fun x y => by simp [assign2, hne.symm])]
    decide

/-- `trueCount2` of `¬(l₀ ∨ l₁)` (`l₀.var ≠ l₁.var`) is `1`. -/
theorem trueCount2_notOr2 {β : Type u} {l₀ l₁ : Lit β} (hne : l₀.var ≠ l₁.var) :
    trueCount2 (.not (.or l₀.toTerm l₁.toTerm)) l₀.var l₁.var = 1 := by
  cases l₀ <;> cases l₁ <;> simp only [Lit.var_pos, Lit.var_neg] at hne
  · rw [trueCount2_eq_of_fun _ _ _ (fun x y => !(x || y))
      (fun x y => by simp [assign2, hne.symm])]
    decide
  · rw [trueCount2_eq_of_fun _ _ _ (fun x y => !(x || !y))
      (fun x y => by simp [assign2, hne.symm])]
    decide
  · rw [trueCount2_eq_of_fun _ _ _ (fun x y => !(!x || y))
      (fun x y => by simp [assign2, hne.symm])]
    decide
  · rw [trueCount2_eq_of_fun _ _ _ (fun x y => !(!x || !y))
      (fun x y => by simp [assign2, hne.symm])]
    decide

/-- Two logically equivalent size-1 disjunctions `l₀ ∨ l₁` and `m₀ ∨ m₁` are `B₁`-equivalent. -/
theorem congr_B1_of_logEquiv_or2 {β : Type u} {l₀ l₁ m₀ m₁ : Lit β}
    (hl : l₀.var ≠ l₁.var) (hm : m₀.var ≠ m₁.var)
    (hlog : LogEquiv (.or l₀.toTerm l₁.toTerm) (.or m₀.toTerm m₁.toTerm)) :
    CongrEquiv B₁ (.or l₀.toTerm l₁.toTerm) (.or m₀.toTerm m₁.toTerm) := by
  classical
  have hv0 : m₀.var = l₀.var ∨ m₀.var = l₁.var :=
    (isEssentialVar_or2_iff hl m₀.var).mp
      ((isEssentialVar_congr hlog m₀.var).mpr ((isEssentialVar_or2_iff hm m₀.var).mpr (Or.inl rfl)))
  have hv1 : m₁.var = l₀.var ∨ m₁.var = l₁.var :=
    (isEssentialVar_or2_iff hl m₁.var).mp
      ((isEssentialVar_congr hlog m₁.var).mpr ((isEssentialVar_or2_iff hm m₁.var).mpr (Or.inr rfl)))
  have hf := hlog.eval_eq (assign2 l₀.var l₁.var (!l₀.pol) (!l₁.pol))
  have hl_false : (Term.or l₀.toTerm l₁.toTerm).eval (assign2 l₀.var l₁.var (!l₀.pol) (!l₁.pol)) =
      false := by
    cases l₀ <;> cases l₁ <;> simp only [Lit.var_pos, Lit.var_neg] at hl <;>
      simp [assign2, hl.symm]
  rw [hl_false] at hf
  have hm_false : m₀.eval (assign2 l₀.var l₁.var (!l₀.pol) (!l₁.pol)) = false ∧
      m₁.eval (assign2 l₀.var l₁.var (!l₀.pol) (!l₁.pol)) = false := by
    simpa [Term.eval_or, Bool.or_eq_false_iff] using hf.symm
  rcases hv0 with h00 | h01 <;> rcases hv1 with h10 | h11
  · exact (hm (h00.trans h10.symm)).elim
  · have hp0 : l₀.pol = m₀.pol := by
      have := hm_false.1
      rw [Lit.eval_eq_false_iff] at this
      simp only [assign2, h00, ↓reduceIte] at this
      exact Bool.not_inj this
    have hp1 : l₁.pol = m₁.pol := by
      have := hm_false.2
      rw [Lit.eval_eq_false_iff] at this
      simp only [assign2, h11, hl.symm, ↓reduceIte] at this
      exact Bool.not_inj this
    have eq0 : l₀ = m₀ := (Lit.eq_iff l₀ m₀).mpr ⟨h00.symm, hp0⟩
    have eq1 : l₁ = m₁ := (Lit.eq_iff l₁ m₁).mpr ⟨h11.symm, hp1⟩
    rw [eq0, eq1]; exact .refl _
  · have hp0 : l₁.pol = m₀.pol := by
      have := hm_false.1
      rw [Lit.eval_eq_false_iff] at this
      simp only [assign2, h01, hl.symm, ↓reduceIte] at this
      exact Bool.not_inj this
    have hp1 : l₀.pol = m₁.pol := by
      have := hm_false.2
      rw [Lit.eval_eq_false_iff] at this
      simp only [assign2, h10, ↓reduceIte] at this
      exact Bool.not_inj this
    have eq0 : l₁ = m₀ := (Lit.eq_iff l₁ m₀).mpr ⟨h01.symm, hp0⟩
    have eq1 : l₀ = m₁ := (Lit.eq_iff l₀ m₁).mpr ⟨h10.symm, hp1⟩
    rw [eq0, eq1]; exact congr_comm rfl _ _
  · exact (hm (h01.trans h11.symm)).elim

private theorem not_logEquiv_or2_notOr2 {β : Type u} {l₀ l₁ m₀ m₁ : Lit β}
    (hl : l₀.var ≠ l₁.var) (hm : m₀.var ≠ m₁.var) :
    ¬ LogEquiv (.or l₀.toTerm l₁.toTerm) (.not (.or m₀.toTerm m₁.toTerm)) := by
  intro hlog
  have hcnt := trueCount2_congr hlog l₀.var l₁.var
  rw [trueCount2_or2 hl] at hcnt
  have hv0 : m₀.var = l₀.var ∨ m₀.var = l₁.var :=
    (isEssentialVar_or2_iff hl m₀.var).mp
      ((isEssentialVar_congr hlog m₀.var).mpr
        ((isEssentialVar_not_iff _ _).mpr ((isEssentialVar_or2_iff hm m₀.var).mpr (Or.inl rfl))))
  have hv1 : m₁.var = l₀.var ∨ m₁.var = l₁.var :=
    (isEssentialVar_or2_iff hl m₁.var).mp
      ((isEssentialVar_congr hlog m₁.var).mpr
        ((isEssentialVar_not_iff _ _).mpr ((isEssentialVar_or2_iff hm m₁.var).mpr (Or.inr rfl))))
  have hcnt2 : trueCount2 (.not (.or m₀.toTerm m₁.toTerm)) l₀.var l₁.var = 1 := by
    rcases hv0 with h00 | h01 <;> rcases hv1 with h10 | h11
    · exact (hm (h00.trans h10.symm)).elim
    · rw [← h00, ← h11]; exact trueCount2_notOr2 hm
    · have heq : LogEquiv (.not (.or m₀.toTerm m₁.toTerm))
          (.not (.or m₁.toTerm m₀.toTerm)) :=
        logEquiv_of_eval fun V => by simp [Bool.or_comm]
      rw [trueCount2_congr heq, ← h10, ← h01]; exact trueCount2_notOr2 hm.symm
    · exact (hm (h01.trans h11.symm)).elim
  omega

/-- Pairwise semantic distinctness of `IsNF1` normal forms modulo `B₁`. -/
theorem sep_NF1 {β : Type u} {n₁ n₂ : BitCircuit β}
    (h₁ : IsNF1 n₁) (h₂ : IsNF1 n₂) (hlog : LogEquiv n₁ n₂) : CongrEquiv B₁ n₁ n₂ := by
  cases h₁ with
  | nf0 h01 =>
    cases h₂ with
    | nf0 h02 => rw [sep_NF0 h01 h02 hlog]; exact .refl _
    | or2 _ _ hne => exact ((not_logEquiv_nf0_or2 h01 hne).1 hlog).elim
    | notOr2 _ _ hne => exact ((not_logEquiv_nf0_or2 h01 hne).2 hlog).elim
  | or2 l₀ l₁ hl =>
    cases h₂ with
    | nf0 h02 => exact ((not_logEquiv_nf0_or2 h02 hl).1 (logEquiv_symm hlog)).elim
    | or2 m₀ m₁ hm => exact congr_B1_of_logEquiv_or2 hl hm hlog
    | notOr2 m₀ m₁ hm => exact (not_logEquiv_or2_notOr2 hl hm hlog).elim
  | notOr2 l₀ l₁ hl =>
    cases h₂ with
    | nf0 h02 => exact ((not_logEquiv_nf0_or2 h02 hl).2 (logEquiv_symm hlog)).elim
    | or2 m₀ m₁ hm => exact (not_logEquiv_or2_notOr2 hm hl (logEquiv_symm hlog)).elim
    | notOr2 m₀ m₁ hm =>
      exact (congr_B1_of_logEquiv_or2 hl hm (logEquiv_of_not hlog)).not

/-- Theorem 2 (`main.tex:415-417`): `(Σ, B₁, Δ₁)` is complete for `L_1`. -/
theorem complete_L1 {β : Type u} : IsCompleteOn (β := β) B₁ Δ₁ (Lang 1) :=
  completeness_of_nf_set (NF := {n | IsNF1 n}) preservesLogEquiv_B1 preservesLogEquiv_Δ1
    (fun _ hc =>
      let ⟨n, hn, hred⟩ := reduce_L1 hc
      ⟨n, hn, hred, isNF1_normal B1_subset_B2
        (Δ1_subset_Δ2.trans (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair)) hn⟩)
    (fun _ h₁ _ h₂ hlog => sep_NF1 h₁ h₂ hlog)

/-- Soundness and completeness biconditional for `(Σ, B₁, Δ₁)` on `L_1`. -/
theorem sound_and_complete_L1 {β : Type u} :
    ∀ c₁ ∈ (Lang 1 : Set (BitCircuit β)), ∀ c₂ ∈ Lang 1,
      LogEquiv c₁ c₂ ↔ RewritesToSameNF B₁ Δ₁ c₁ c₂ :=
  fun _ hc₁ _ hc₂ => ⟨complete_L1.apply hc₁ hc₂, (sound_E1 (Lang 1)).apply hc₁ hc₂⟩

/-- Predicate stating that a circuit contains no occurrence of `⊤`. -/
def Term.topFree {β : Type u} {γ : Type v} : Term β γ → Prop
  | .top => False
  | .bvar _ => True
  | .cvar _ => True
  | .not t => t.topFree
  | .or a b => a.topFree ∧ b.topFree

/-- Remark (`main.tex:444`): using `(Σ, B₁, Δ₁)`, `⊤` and `¬⊤` can be eliminated from any
circuit, reducing it either to `⊤`, `¬⊤`, or a `⊤`-free circuit of size `≤ |c|`. -/
theorem top_elimination_E1 {β : Type u} (c : BitCircuit β) :
    ∃ c' : BitCircuit β, StepModStar B₁ Δ₁ c c' ∧ c'.size ≤ c.size ∧
      (c' = .top ∨ c' = .not .top ∨ c'.topFree) := by
  have hComm : eqComm ∈ B₁ := rfl
  have hDN : ruleDoubleNeg ∈ Δ₁ := Or.inl rfl
  have hAnn : ruleAnnihilation ∈ Δ₁ := Or.inr (Or.inl rfl)
  have hId : ruleIdentity ∈ Δ₁ := Or.inr (Or.inr (Or.inl rfl))
  induction c with
  | top => exact ⟨.top, .refl, le_rfl, Or.inl rfl⟩
  | bvar b => exact ⟨.bvar b, .refl, le_rfl, Or.inr (Or.inr trivial)⟩
  | cvar e => exact Empty.elim e
  | not t ih =>
    obtain ⟨t', hred, hsz, hcases⟩ := ih
    rcases hcases with rfl | rfl | htf
    · exact ⟨.not .top, hred.not, by simp, Or.inr (Or.inl rfl)⟩
    · exact ⟨.top, hred.not.tail (stepMod_doubleNeg hDN .top), by simp, Or.inl rfl⟩
    · exact ⟨.not t', hred.not, by simpa using hsz, Or.inr (Or.inr htf)⟩
  | or a b iha ihb =>
    obtain ⟨a', hreda, hsza, hca⟩ := iha
    obtain ⟨b', hredb, hszb, hcb⟩ := ihb
    rcases hca with rfl | rfl | htfa
    · exact ⟨.top, (hreda.or hredb).tail (stepMod_annihil_left hComm hAnn b'),
        by simp, Or.inl rfl⟩
    · exact ⟨b', (hreda.or hredb).tail (stepMod_ident_left hComm hId b'),
        by simp only [Term.size_or]; omega, hcb⟩
    · rcases hcb with rfl | rfl | htfb
      · exact ⟨.top, (hreda.or hredb).tail (stepMod_annihil_right hAnn a'),
          by simp, Or.inl rfl⟩
      · exact ⟨a', (hreda.or hredb).tail (stepMod_ident_right hId a'),
          by simp only [Term.size_or]; omega, Or.inr (Or.inr htfa)⟩
      · exact ⟨.or a' b', hreda.or hredb, by simp only [Term.size_or]; omega,
          Or.inr (Or.inr ⟨htfa, htfb⟩)⟩


end Papers.arxiv_2507_21731

end
