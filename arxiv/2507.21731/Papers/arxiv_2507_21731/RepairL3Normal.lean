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

public import Papers.arxiv_2507_21731.CompletenessL2
public import Papers.arxiv_2507_21731.RefutationL3

import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.ZeroCons

/-!
# Normal Forms and Irreducibility for the 1-Rule Repaired `L_3` System `(Σ, B₃, Δ₃Repair)`

This module characterizes the 21 canonical normal-form shapes of the 1-rule repaired rewrite
system `(Σ, B₃, Δ₃Repair)` (where `Δ₃Repair = Δ₃ ∪ {ruleNegComplDistr}`) reachable from
`L_3`, proves that every such canonical representative is irreducible under
`StepMod B₃ Δ₃Repair`, and deduces that both XOR counterexample terms `xorPos` and `xorNeg`
of `RefutationL3` are literal normal forms of `(Σ, B₃, Δ₃)`.

## Main definitions

- `IsNF2R`: normal-form representatives reachable from `L_2` under `(Σ, B₃, Δ₃Repair)`.
- `IsNF3Pos4`: the 5 positive 4-variable normal-form shapes reachable from `L_3`.
- `IsNF3Repair`: the 21 canonical normal-form shapes reachable from `L_3` under
  `(Σ, B₃, Δ₃Repair)`.

## Main results

- `isNF2R_normal`, `isNF3Pos4_normal`, `isNF3Repair_normal`: irreducibility under
  `(Σ, B₃, Δ₃Repair)`.
- `normal_E3_xorPos`, `normal_E3_xorNeg`: both XOR counterexamples are normal forms of
  `(Σ, B₃, Δ₃)`.
-/

public section

namespace Papers.arxiv_2507_21731

universe u

/-! ### Canonical Normal-Form Shapes for `(Σ, B₃, Δ₃Repair)` on `L_3` -/

/-- Normal forms reachable from `L_2` under `(Σ, B₃, Δ₃Repair)`: `IsNF1` plus `±(l₀ ∨ l₁ ∨ l₂)`,
`¬(l₀ ∨ l₁) ∨ l₂`, and `¬(l₀ ∨ l₁) ∨ ¬(l₀ ∨ l₂)` (the result of applying `ruleDistr` to
`¬(¬(l₀ ∨ l₁) ∨ l₂)`). -/
inductive IsNF2R {β : Type u} : BitCircuit β → Prop
  /-- Any `L_1` normal form (0.1, 0.2, 1.1). -/
  | nf1 {n : BitCircuit β} : IsNF1 n → IsNF2R n
  /-- Positive flat 3-literal disjunction `(l₀ ∨ l₁) ∨ l₂` (2.1+). -/
  | or3 (l₀ l₁ l₂ : Lit β) (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var)
      (h12 : l₁.var ≠ l₂.var) : IsNF2R (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)
  /-- Negated flat 3-literal disjunction `¬((l₀ ∨ l₁) ∨ l₂)` (2.1-). -/
  | notOr3 (l₀ l₁ l₂ : Lit β) (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var)
      (h12 : l₁.var ≠ l₂.var) : IsNF2R (.not (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm))
  /-- Mixed size-2 normal form `¬(l₀ ∨ l₁) ∨ l₂` (2.2+). -/
  | negOr2Or (l₀ l₁ l₂ : Lit β) (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var)
      (h12 : l₁.var ≠ l₂.var) : IsNF2R (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm)
  /-- Dual size-3 normal form `¬(l₀ ∨ l₁) ∨ ¬(l₀ ∨ l₂)` (3.1+). -/
  | dual31 (l₀ l₁ l₂ : Lit β) (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var)
      (h12 : l₁.var ≠ l₂.var) :
      IsNF2R (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.toTerm l₂.toTerm)))

/-- The 5 positive 4-variable normal-form shapes reachable from `L_3` under `(Σ, B₃, Δ₃Repair)`. -/
inductive IsNF3Pos4 {β : Type u} : BitCircuit β → Prop
  /-- Flat 4-literal disjunction `((l₀ ∨ l₁) ∨ l₂) ∨ l₃` (3.5+). -/
  | or4 (l₀ l₁ l₂ l₃ : Lit β)
      (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
      (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) :
      IsNF3Pos4 (.or (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm) l₃.toTerm)
  /-- Mixed 4-variable shape `(¬(l₀ ∨ l₁) ∨ l₂) ∨ l₃` (3.7+). -/
  | negOr2Or2 (l₀ l₁ l₂ l₃ : Lit β)
      (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
      (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) :
      IsNF3Pos4 (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm) l₃.toTerm)
  /-- Expanded Table 7 entry 3.6 shape `(¬(l₀ ∨ l₁) ∨ ¬(l₀ ∨ l₂)) ∨ l₃`. -/
  | dual31Or (l₀ l₁ l₂ l₃ : Lit β)
      (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
      (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) :
      IsNF3Pos4 (.or (.or (.not (.or l₀.toTerm l₁.toTerm))
        (.not (.or l₀.toTerm l₂.toTerm))) l₃.toTerm)
  /-- Negated 3-literal disjunction plus literal `¬((l₀ ∨ l₁) ∨ l₂) ∨ l₃` (3.8+). -/
  | negOr3Or (l₀ l₁ l₂ l₃ : Lit β)
      (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
      (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) :
      IsNF3Pos4 (.or (.not (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)) l₃.toTerm)
  /-- Disjoint pair of negated 2-disjunctions `¬(l₀ ∨ l₁) ∨ ¬(l₂ ∨ l₃)` (3.2+). -/
  | negOr2NegOr2 (l₀ l₁ l₂ l₃ : Lit β)
      (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
      (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) :
      IsNF3Pos4 (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₂.toTerm l₃.toTerm)))

/-- All 21 canonical normal-form shapes reachable from `L_3` under `(Σ, B₃, Δ₃Repair)`. -/
inductive IsNF3Repair {β : Type u} : BitCircuit β → Prop
  /-- Any `L_2` repaired normal form (9 shapes). -/
  | nf2r {n : BitCircuit β} : IsNF2R n → IsNF3Repair n
  /-- Positive XOR/XNOR shape `¬(l₀ ∨ l₁) ∨ ¬(l₀.flip ∨ l₁.flip)` (3.3+). -/
  | xor2 (l₀ l₁ : Lit β) (h01 : l₀.var ≠ l₁.var) :
      IsNF3Repair (.or (.not (.or l₀.toTerm l₁.toTerm))
        (.not (.or l₀.flip.toTerm l₁.flip.toTerm)))
  /-- Positive 3-variable MUX shape `¬(l₀ ∨ l₁) ∨ ¬(l₀.flip ∨ l₂)` (3.4+). -/
  | mux34 (l₀ l₁ l₂ : Lit β) (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var)
      (h12 : l₁.var ≠ l₂.var) :
      IsNF3Repair (.or (.not (.or l₀.toTerm l₁.toTerm))
        (.not (.or l₀.flip.toTerm l₂.toTerm)))
  /-- Positive 4-variable normal form (5 shapes). -/
  | pos4 {n : BitCircuit β} : IsNF3Pos4 n → IsNF3Repair n
  /-- Negated 4-variable normal form (5 shapes). -/
  | neg4 {n : BitCircuit β} : IsNF3Pos4 n → IsNF3Repair (.not n)

/-! ### Unified Irreducibility Proof for `(Σ, B₃, Δ₃Repair)` -/

/-- A non-disjunction atomic component appearing as a top-level disjunct in an `IsNF3Repair`
disjunction: a literal, a negated 2-literal disjunction, or a negated 3-literal disjunction
(up to `B₂`-equivalence). -/
private inductive GoodAtom {β : Type u} : BitCircuit β → Prop
  | lit (l : Lit β) : GoodAtom l.toTerm
  | notOr2 {w : BitCircuit β} (a b : Lit β) (hab : a.var ≠ b.var)
      (hw : CongrEquiv B₂ (.or a.toTerm b.toTerm) w) : GoodAtom (.not w)
  | notOr3 {w : BitCircuit β} (a b c : Lit β)
      (hab : a.var ≠ b.var) (hac : a.var ≠ c.var) (hbc : b.var ≠ c.var)
      (hw : CongrEquiv B₂ (.or (.or a.toTerm b.toTerm) c.toTerm) w) : GoodAtom (.not w)

private theorem goodAtom_of_congrEquiv_B2 {β : Type u} {s t : BitCircuit β}
    (hs : GoodAtom s) (h : CongrEquiv B₂ s t) : GoodAtom t := by
  cases hs with
  | lit l =>
    rw [← congrEquiv_B2_eq_of_size_zero h l.size_toTerm]
    exact .lit l
  | notOr2 a b hab hw =>
    obtain ⟨w', rfl, hw'⟩ := congrEquiv_B2_not_left h
    exact .notOr2 a b hab (hw.trans hw')
  | notOr3 a b c hab hac hbc hw =>
    obtain ⟨w', rfl, hw'⟩ := congrEquiv_B2_not_left h
    exact .notOr3 a b c hab hac hbc (hw.trans hw')

private theorem goodAtom_ne_or {β : Type u} {s : BitCircuit β} (hs : GoodAtom s) (x y) :
    s ≠ .or x y := by
  cases hs with
  | lit l => exact lit_toTerm_ne_or l x y
  | notOr2 _ _ _ _ | notOr3 _ _ _ _ _ _ _ => intro h; cases h

private theorem goodAtom_ne_top {β : Type u} {s : BitCircuit β} (hs : GoodAtom s) :
    s ≠ .top := by
  cases hs with
  | lit l => exact lit_toTerm_ne_top l
  | notOr2 _ _ _ _ | notOr3 _ _ _ _ _ _ _ => intro h; cases h

private theorem goodAtom_ne_not_top {β : Type u} {s : BitCircuit β} (hs : GoodAtom s) :
    s ≠ .not .top := by
  cases hs with
  | lit l => exact lit_toTerm_ne_not_top l
  | notOr2 _ _ _ hw =>
    intro h; cases h
    have hsz := size_of_congrEquiv_B2 hw; simp at hsz
  | notOr3 _ _ _ _ _ _ hw =>
    intro h; cases h
    have hsz := size_of_congrEquiv_B2 hw; simp at hsz

private theorem goodAtom_orArgs {β : Type u} {s : BitCircuit β} (hs : GoodAtom s) :
    s.orArgs = {s} := by
  cases hs with
  | lit l => exact Term.orArgs_lit l
  | notOr2 _ _ _ _ | notOr3 _ _ _ _ _ _ _ => simp

/-- No rule of `Δ₃Repair` applies anywhere inside a flat disjunction of pairwise distinct-variable
literals. -/
private theorem not_step_Δ3Repair_of_flat_lits {β : Type u} [DecidableEq β] {u v : BitCircuit β}
    (hargs : ∀ s ∈ u.orArgs, ∃ l : Lit β, s = l.toTerm)
    (huniq : ∀ l₁ l₂ : Lit β, l₁.toTerm ∈ u.orArgs → l₂.toTerm ∈ u.orArgs →
      l₁.var = l₂.var → l₁ = l₂ ∧ u.orArgs.count l₁.toTerm = 1)
    (hstep : Step Δ₃Repair u v) : False := by
  induction hstep with
  | @rule eq heq σ =>
    rcases heq with (((((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl))) | rfl)
    · simp only [ruleDoubleNeg_lhs, Subst.apply_not, Subst.apply_cvar] at hargs
      obtain ⟨l, hl⟩ := hargs (.not (.not (σ.circ 0))) (by simp)
      cases l <;> simp at hl
    · simp only [ruleAnnihilation_lhs, Subst.apply_or, Subst.apply_cvar, Subst.apply_top] at hargs
      obtain ⟨l, hl⟩ := hargs .top (by simp)
      exact lit_toTerm_ne_top l hl.symm
    · simp only [ruleIdentity_lhs, Subst.apply_or, Subst.apply_cvar, Subst.apply_not,
        Subst.apply_top] at hargs
      obtain ⟨l, hl⟩ := hargs (.not .top) (by simp)
      exact lit_toTerm_ne_not_top l hl.symm
    · simp only [ruleIdem0_lhs, Subst.apply_or, Subst.apply_bvar] at hargs huniq
      have hsub : (σ.bit 0).orArgs = {σ.bit 0} := by
        cases h0 : σ.bit 0 with
        | top | bvar _ | not _ => simp
        | cvar e => exact Empty.elim e
        | or _ _ => have := σ.bit_sort 0; rw [h0] at this; simp at this
      have hm : σ.bit 0 ∈ (Term.or (σ.bit 0) (σ.bit 0)).orArgs := by simp [hsub]
      obtain ⟨l, hl⟩ := hargs _ hm
      have hcnt := (huniq l l (hl ▸ hm) (hl ▸ hm) rfl).2
      have h2 : 2 ≤ (Term.or (σ.bit 0) (σ.bit 0)).orArgs.count l.toTerm := by simp [hl]
      omega
    · simp only [ruleCompl_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hargs huniq
      have hsub : (σ.bit 0).orArgs = {σ.bit 0} := by
        cases h0 : σ.bit 0 with
        | top | bvar _ | not _ => simp
        | cvar e => exact Empty.elim e
        | or _ _ => have := σ.bit_sort 0; rw [h0] at this; simp at this
      have hm1 : σ.bit 0 ∈ (Term.or (σ.bit 0) (.not (σ.bit 0))).orArgs := by simp [hsub]
      have hm2 : Term.not (σ.bit 0) ∈ (Term.or (σ.bit 0) (.not (σ.bit 0))).orArgs := by simp
      obtain ⟨l₁, hl₁⟩ := hargs _ hm1
      obtain ⟨l₂, hl₂⟩ := hargs _ hm2
      have hnot : l₂.toTerm = .not l₁.toTerm := hl₂.symm.trans (congrArg Term.not hl₁)
      have hv : l₁.var = l₂.var := by cases l₁ <;> cases l₂ <;> cases hnot; rfl
      have heql := (huniq l₁ l₂ (hl₁ ▸ hm1) (hl₂ ▸ hm2) hv).1
      rw [heql] at hnot; cases l₂ <;> simp at hnot
    · simp only [ruleDistrCompl_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hargs
      obtain ⟨l, hl⟩ := hargs (.not (.or (σ.bit 0) (σ.bit 1))) (by simp)
      cases l <;> simp at hl
    · simp only [ruleAbsorption_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hargs
      obtain ⟨l, hl⟩ := hargs (.not (.or (σ.bit 0) (σ.bit 1))) (by simp)
      cases l <;> simp at hl
    · simp only [ruleAbsorptionDual_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hargs
      obtain ⟨l, hl⟩ := hargs (.not (.or (.not (σ.bit 0)) (σ.bit 1))) (by simp)
      cases l <;> simp at hl
    · simp only [ruleDistr_lhs, Subst.apply_not, Subst.apply_or, Subst.apply_bvar] at hargs
      obtain ⟨l, hl⟩ := hargs (.not (.or (σ.bit 0) (.not (.or (σ.bit 1) (σ.bit 2))))) (by simp)
      cases l <;> simp at hl
    · simp only [ruleDistrDual_lhs, Subst.apply_not, Subst.apply_or, Subst.apply_bvar] at hargs
      obtain ⟨l, hl⟩ := hargs (.not (.or (.not (.or (σ.bit 0) (σ.bit 1)))
        (.not (.or (σ.bit 0) (σ.bit 2))))) (by simp)
      cases l <;> simp at hl
    · simp only [ruleIdem1_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hargs
      obtain ⟨l, hl⟩ := hargs (.not (.or (σ.bit 0) (σ.bit 1))) (by simp)
      cases l <;> simp at hl
    · simp only [ruleDistr1_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hargs
      obtain ⟨l, hl⟩ := hargs (.not (.or (σ.bit 0) (σ.bit 1))) (by simp)
      cases l <;> simp at hl
    · simp only [ruleDistr2_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hargs
      obtain ⟨l, hl⟩ := hargs (.not (.or (.or (σ.bit 0) (σ.bit 1)) (σ.bit 2))) (by simp)
      cases l <;> simp at hl
    · simp only [ruleAbs2_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hargs
      obtain ⟨l, hl⟩ := hargs (.not (.or (.or (σ.bit 0) (σ.bit 1)) (σ.bit 2))) (by simp)
      cases l <;> simp at hl
    · simp only [ruleAbs2Dual_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hargs
      obtain ⟨l, hl⟩ := hargs (.not (.or (.or (.not (σ.bit 0)) (σ.bit 1)) (σ.bit 2))) (by simp)
      cases l <;> simp at hl
    · simp only [ruleNegComplDistr_lhs, Subst.apply_not, Subst.apply_or, Subst.apply_bvar] at hargs
      obtain ⟨l, hl⟩ := hargs (.not (.or (.not (.or (σ.bit 0) (σ.bit 1)))
        (.not (.or (.not (σ.bit 0)) (σ.bit 2))))) (by simp)
      cases l <;> simp at hl
  | @not t₁ _ hsub _ =>
    obtain ⟨l, hl⟩ := hargs t₁.not (by simp)
    exact isNF0_normal (Set.empty_subset _) subset_rfl (.lit l)
      ⟨_, StepMod.of_step (hl ▸ hsub.not)⟩
  | orLeft _ ih =>
    apply ih
    · intro s hs; exact hargs s (by simp [hs])
    · intro l₁ l₂ h1 h2 hv
      obtain ⟨heq, hcnt⟩ := huniq l₁ l₂ (by simp [h1]) (by simp [h2]) hv
      refine ⟨heq, ?_⟩
      simp only [Term.orArgs_or, Multiset.count_add] at hcnt
      have hpos : 1 ≤ Multiset.count l₁.toTerm _ := Multiset.count_pos.mpr h1
      omega
  | orRight _ ih =>
    apply ih
    · intro s hs; exact hargs s (by simp [hs])
    · intro l₁ l₂ h1 h2 hv
      obtain ⟨heq, hcnt⟩ := huniq l₁ l₂ (by simp [h1]) (by simp [h2]) hv
      refine ⟨heq, ?_⟩
      simp only [Term.orArgs_or, Multiset.count_add] at hcnt
      have hpos : 1 ≤ Multiset.count l₁.toTerm _ := Multiset.count_pos.mpr h1
      omega

/-- Every `GoodAtom` is irreducible under `StepMod B₃ Δ₃Repair`. -/
private theorem goodAtom_normal {β : Type u} {s : BitCircuit β} (hs : GoodAtom s) :
    Relation.Normal (StepMod B₃ Δ₃Repair) s := by
  classical
  cases hs with
  | lit l => exact isNF0_normal subset_rfl subset_rfl (.lit l)
  | notOr2 a b hab hw =>
    exact StepMod.normal_of_congrEquiv hw.not
      (isNF1_normal subset_rfl subset_rfl (.notOr2 a b hab))
  | notOr3 a b c hab hac hbc hw =>
    intro ⟨t', hstep⟩
    rcases (StepMod.exists_iff.mp hstep) with ⟨u, v, hsu, huv, _⟩
    obtain ⟨w', rfl, hw'⟩ := congrEquiv_B2_not_left (hw.not.trans hsu)
    have hno : ∀ {x y : BitCircuit β}, Step Δ₃Repair x y → x = .not w' → False := by
      intro x y hxy hx
      cases hxy with
      | orLeft _ | orRight _ => cases hx
      | not hsub =>
        cases hx
        have harg0 : (Term.or (.or a.toTerm b.toTerm) c.toTerm).orArgs =
            {a.toTerm, b.toTerm, c.toTerm} := by simp [Multiset.insert_eq_cons]
        have h0 : ∀ z ∈ (Term.or (.or a.toTerm b.toTerm) c.toTerm).orArgs, z.size = 0 := by
          intro z hz; rw [harg0] at hz
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> simp
        have harg : w'.orArgs = {a.toTerm, b.toTerm, c.toTerm} := by
          rw [← congrEquiv_B2_orArgs_eq_of_size_zero hw' h0, harg0]
        refine not_step_Δ3Repair_of_flat_lits ?_ ?_ hsub
        · intro z hz; rw [harg] at hz
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ⟨a, rfl⟩
          · exact ⟨b, rfl⟩
          · exact ⟨c, rfl⟩
        · intro l₁ l₂ h1 h2 hv
          rw [harg] at h1 h2 ⊢
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1 h2
          have hneab : a.toTerm ≠ b.toTerm :=
            fun h => hab (congrArg Lit.var (Lit.toTerm_injective h))
          have hneac : a.toTerm ≠ c.toTerm :=
            fun h => hac (congrArg Lit.var (Lit.toTerm_injective h))
          have hnebc : b.toTerm ≠ c.toTerm :=
            fun h => hbc (congrArg Lit.var (Lit.toTerm_injective h))
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
            have := Lit.toTerm_injective h1 <;> have := Lit.toTerm_injective h2 <;> subst_vars
          all_goals
            first
            | exact (hab hv).elim | exact (hab.symm hv).elim
            | exact (hac hv).elim | exact (hac.symm hv).elim
            | exact (hbc hv).elim | exact (hbc.symm hv).elim
            | exact ⟨rfl, by simp [Multiset.insert_eq_cons, hneab, hneac, hnebc,
                hneab.symm, hneac.symm, hnebc.symm]⟩
      | @rule eq heq σ =>
        have harg0 : (Term.or (.or a.toTerm b.toTerm) c.toTerm).orArgs =
            {a.toTerm, b.toTerm, c.toTerm} := by simp [Multiset.insert_eq_cons]
        have h0 : ∀ z ∈ (Term.or (.or a.toTerm b.toTerm) c.toTerm).orArgs, z.size = 0 := by
          intro z hz; rw [harg0] at hz
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> simp
        have harg : w'.orArgs = {a.toTerm, b.toTerm, c.toTerm} := by
          rw [← congrEquiv_B2_orArgs_eq_of_size_zero hw' h0, harg0]
        have hcard3 : w'.orArgs.card = 3 := by rw [harg]; simp
        rcases heq with (((((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl | rfl | rfl))) | rfl)
        · simp only [ruleDoubleNeg_lhs, Subst.apply_not, Term.not.injEq] at hx
          rw [← hx] at hcard3; simp at hcard3
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp only [ruleDistr_lhs, Subst.apply_not, Subst.apply_or, Subst.apply_bvar,
            Term.not.injEq] at hx
          have hm : Term.not (.or (σ.bit 1) (σ.bit 2)) ∈ w'.orArgs := by rw [← hx]; simp
          rw [harg] at hm
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
          rcases hm with hm | hm | hm
          · cases a <;> simp at hm
          · cases b <;> simp at hm
          · cases c <;> simp at hm
        · simp only [ruleDistrDual_lhs, Subst.apply_not, Subst.apply_or, Subst.apply_bvar,
            Term.not.injEq] at hx
          have hm : Term.not (.or (σ.bit 0) (σ.bit 1)) ∈ w'.orArgs := by rw [← hx]; simp
          rw [harg] at hm
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
          rcases hm with hm | hm | hm
          · cases a <;> simp at hm
          · cases b <;> simp at hm
          · cases c <;> simp at hm
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp only [ruleNegComplDistr_lhs, Subst.apply_not, Subst.apply_or, Subst.apply_bvar,
            Term.not.injEq] at hx
          have hm : Term.not (.or (σ.bit 0) (σ.bit 1)) ∈ w'.orArgs := by rw [← hx]; simp
          rw [harg] at hm
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
          rcases hm with hm | hm | hm
          · cases a <;> simp at hm
          · cases b <;> simp at hm
          · cases c <;> simp at hm
    exact hno huv rfl

/-- Pairwise compatibility predicate for two top-level `GoodAtom` disjuncts in an `IsNF3Repair`
disjunction, blocking every binary rewrite rule of `Δ₃Repair`. -/
private def GoodPair {β : Type u} [DecidableEq β] (s₁ s₂ : BitCircuit β) : Prop :=
  (∀ l₁ l₂ : Lit β, s₁ = l₁.toTerm → s₂ = l₂.toTerm → l₁.var ≠ l₂.var) ∧
  (∀ w : BitCircuit β, ∀ l : Lit β, s₁ = .not w → s₂ = l.toTerm → l.var ∉ w.bvars) ∧
  (∀ w : BitCircuit β, ∀ l : Lit β, s₂ = .not w → s₁ = l.toTerm → l.var ∉ w.bvars) ∧
  (∀ w₁ w₂ : BitCircuit β, s₁ = .not w₁ → s₂ = .not w₂ →
    ∀ a₁ b₁ a₂ b₂ : Lit β,
      w₁.orArgs = {a₁.toTerm, b₁.toTerm} → w₂.orArgs = {a₂.toTerm, b₂.toTerm} →
      a₁ = a₂ → b₁.var ≠ b₂.var)

private theorem goodPair_symm {β : Type u} [DecidableEq β] {s₁ s₂ : BitCircuit β}
    (h : GoodPair s₁ s₂) : GoodPair s₂ s₁ :=
  ⟨fun l₁ l₂ h1 h2 => (h.1 l₂ l₁ h2 h1).symm,
   h.2.2.1, h.2.1,
   fun w₁ w₂ h1 h2 a₁ b₁ a₂ b₂ hw1 hw2 ha => (h.2.2.2 w₂ w₁ h2 h1 a₂ b₂ a₁ b₁ hw2 hw1 ha.symm).symm⟩

/-- `bvars` is preserved by `CongrEquiv B₂`. -/
private theorem bvars_of_congrEquiv_B2 {β : Type u} [DecidableEq β] {t₁ t₂ : BitCircuit β}
    (h : CongrEquiv B₂ t₁ t₂) : t₁.bvars = t₂.bvars := by
  induction h with
  | @rule eq heq σ =>
    rcases heq with rfl | rfl
    · simp only [eqComm_lhs, eqComm_rhs, Subst.apply_or, Term.bvars_or, Finset.union_comm]
    · simp only [eqAssoc_lhs, eqAssoc_rhs, Subst.apply_or, Term.bvars_or, Finset.union_assoc]
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | not _ ih => simpa using ih
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]

private theorem goodPair_of_congrEquiv_B2 {β : Type u} [DecidableEq β] {s₁ s₂ t₁ t₂ : BitCircuit β}
    (hg : GoodPair s₁ s₂)
    (h1 : CongrEquiv B₂ s₁ t₁) (h2 : CongrEquiv B₂ s₂ t₂) : GoodPair t₁ t₂ := by
  have hb1 : t₁.bvars = s₁.bvars := (bvars_of_congrEquiv_B2 h1).symm
  have hb2 : t₂.bvars = s₂.bvars := (bvars_of_congrEquiv_B2 h2).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l₁ l₂ ht1 ht2
    rw [ht1] at h1; rw [ht2] at h2
    have e1 := congrEquiv_B2_eq_of_size_zero h1.symm l₁.size_toTerm
    have e2 := congrEquiv_B2_eq_of_size_zero h2.symm l₂.size_toTerm
    exact hg.1 l₁ l₂ e1.symm e2.symm
  · intro w l ht1 ht2
    rw [ht1] at h1; rw [ht2] at h2
    have e2 := congrEquiv_B2_eq_of_size_zero h2.symm l.size_toTerm
    obtain ⟨w0, hs1eq, hw0⟩ := congrEquiv_B2_not_left h1.symm
    have hbw : w.bvars = w0.bvars := bvars_of_congrEquiv_B2 hw0
    rw [hbw]
    exact hg.2.1 w0 l hs1eq e2.symm
  · intro w l ht2 ht1
    rw [ht1] at h1; rw [ht2] at h2
    have e1 := congrEquiv_B2_eq_of_size_zero h1.symm l.size_toTerm
    obtain ⟨w0, hs2eq, hw0⟩ := congrEquiv_B2_not_left h2.symm
    have hbw : w.bvars = w0.bvars := bvars_of_congrEquiv_B2 hw0
    rw [hbw]
    exact hg.2.2.1 w0 l hs2eq e1.symm
  · intro w₁ w₂ ht1 ht2 a₁ b₁ a₂ b₂ hw1 hw2 ha
    rw [ht1] at h1; rw [ht2] at h2
    obtain ⟨u₁, hs1eq, hu1⟩ := congrEquiv_B2_not_left h1.symm
    obtain ⟨u₂, hs2eq, hu2⟩ := congrEquiv_B2_not_left h2.symm
    have h01 : ∀ z ∈ w₁.orArgs, z.size = 0 := by
      intro z hz; rw [hw1] at hz
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp
    have h02 : ∀ z ∈ w₂.orArgs, z.size = 0 := by
      intro z hz; rw [hw2] at hz
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp
    have hu1args : u₁.orArgs = {a₁.toTerm, b₁.toTerm} :=
      (congrEquiv_B2_orArgs_eq_of_size_zero hu1 h01).symm.trans hw1
    have hu2args : u₂.orArgs = {a₂.toTerm, b₂.toTerm} :=
      (congrEquiv_B2_orArgs_eq_of_size_zero hu2 h02).symm.trans hw2
    exact hg.2.2.2 u₁ u₂ hs1eq hs2eq a₁ b₁ a₂ b₂ hu1args hu2args ha

/-- Any `BitCircuit` of least sort `bit` has circuit size `0`. -/
private theorem size_zero_of_leastSort_bit {β : Type u} {t : BitCircuit β}
    (h : t.leastSort = .bit) : t.size = 0 := by
  induction t with
  | top | bvar _ => simp
  | cvar e => exact Empty.elim e
  | not _ ih => simpa using ih (by simpa using h)
  | or _ _ _ _ => simp at h

/-- Helper: if `w.orArgs = {x, y}` and `.not w` is a `GoodAtom`, then `x` and `y` are literals. -/
private theorem goodAtom_notOr2_args {β : Type u} {s w x y : BitCircuit β}
    (ha : GoodAtom s) (hs : s = .not w) (harg : w.orArgs = {x, y}) :
    ∃ a b : Lit β, x = a.toTerm ∧ y = b.toTerm := by
  cases ha with
  | lit l =>
    cases l with
    | pos _ => simp at hs
    | neg v =>
      cases hs
      have hc := congrArg Multiset.card harg
      simp at hc
  | notOr2 a b _ hw =>
    cases hs
    have h0 : ∀ z ∈ (Term.or a.toTerm b.toTerm).orArgs, z.size = 0 := by
      intro z hz; simp only [Term.orArgs_or, Term.orArgs_lit, Multiset.mem_add,
        Multiset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp
    have heq := congrEquiv_B2_orArgs_eq_of_size_zero hw h0
    rw [harg] at heq
    have hx : x ∈ (Term.or a.toTerm b.toTerm).orArgs := by rw [heq]; simp
    have hy : y ∈ (Term.or a.toTerm b.toTerm).orArgs := by rw [heq]; simp
    simp only [Term.orArgs_or, Term.orArgs_lit, Multiset.mem_add, Multiset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ⟨a, a, rfl, rfl⟩
    · exact ⟨a, b, rfl, rfl⟩
    · exact ⟨b, a, rfl, rfl⟩
    · exact ⟨b, b, rfl, rfl⟩
  | notOr3 a b c _ _ _ hw =>
    cases hs
    have hcard := multiset_rel_card_eq (congrEquiv_B2_orArgs_rel hw)
    rw [harg] at hcard; simp at hcard

/-- Helper: extract a literal from a term of sort `bit` appearing in a `GoodAtom` multiset. -/
private theorem eq_lit_of_bit_in_goodAtom {β : Type u} {t : BitCircuit β}
    (ht : GoodAtom t) (hs : t.leastSort = .bit) : ∃ l : Lit β, t = l.toTerm := by
  have hsz := size_zero_of_leastSort_bit hs
  cases ht with
  | lit l => exact ⟨l, rfl⟩
  | notOr2 _ _ _ hw =>
    have := size_of_congrEquiv_B2 hw; simp at this hsz; omega
  | notOr3 _ _ _ _ _ _ hw =>
    have := size_of_congrEquiv_B2 hw; simp at this hsz; omega

/-- Unified irreducibility theorem: if every element of `u.orArgs` is a `GoodAtom` and every
2-element submultiset `{s₁, s₂} ≤ u.orArgs` satisfies `GoodPair s₁ s₂`, then `u` admits no
`Step Δ₃Repair` step! -/
private theorem not_step_Δ3Repair_of_goodDisj {β : Type u} [DecidableEq β] {u v : BitCircuit β}
    (hatom : ∀ s ∈ u.orArgs, GoodAtom s)
    (hpair : ∀ s₁ s₂, ({s₁, s₂} : Multiset (BitCircuit β)) ≤ u.orArgs → GoodPair s₁ s₂)
    (hstep : Step Δ₃Repair u v) : False := by
  induction hstep with
  | @not t₁ _ hsub _ =>
    have ha := hatom t₁.not (by simp)
    exact goodAtom_normal ha ⟨_, StepMod.of_step hsub.not⟩
  | orLeft _ ih =>
    apply ih
    · intro s hs; exact hatom s (by simp [hs])
    · intro s₁ s₂ hle
      exact hpair s₁ s₂ (le_trans hle (by rw [Term.orArgs_or]; exact Multiset.le_add_right _ _))
  | orRight _ ih =>
    apply ih
    · intro s hs; exact hatom s (by simp [hs])
    · intro s₁ s₂ hle
      exact hpair s₁ s₂ (le_trans hle (by rw [Term.orArgs_or]; exact Multiset.le_add_left _ _))
  | @rule eq heq σ =>
    have hbit_orArgs : ∀ x : BitCircuit β, x.leastSort = .bit → x.orArgs = {x} := by
      intro x hx
      cases x with
      | top | bvar _ | not _ => simp
      | cvar e => exact Empty.elim e
      | or _ _ => simp at hx
    have hmem_pair : ∀ (x y : BitCircuit β) (t : BitCircuit β),
        x.orArgs = {x} → y.orArgs = {y} → t = .or x y →
        ({x, y} : Multiset (BitCircuit β)) ≤ t.orArgs := by
      intro x y t hx hy ht
      rw [ht, Term.orArgs_or, hx, hy]; simp [Multiset.insert_eq_cons]
    have hrule : Step Δ₃Repair (σ.apply eq.lhs) (σ.apply eq.rhs) := Step.rule heq σ
    rcases heq with (((((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl))) | rfl)
    · -- DoubleNeg: top is `.not`
      exact goodAtom_normal (hatom _ (by simp)) ⟨_, StepMod.of_step hrule⟩
    · -- Annihilation
      simp only [ruleAnnihilation_lhs, Subst.apply_or, Subst.apply_cvar, Subst.apply_top] at hatom
      exact goodAtom_ne_top (hatom .top (by simp)) rfl
    · -- Identity
      simp only [ruleIdentity_lhs, Subst.apply_or, Subst.apply_cvar, Subst.apply_not,
          Subst.apply_top] at hatom
      exact goodAtom_ne_not_top (hatom (.not .top) (by simp)) rfl
    · -- Idem0: `b0 ∨ b0`
      simp only [ruleIdem0_lhs, Subst.apply_or, Subst.apply_bvar] at hatom hpair
      have hx := hbit_orArgs (σ.bit 0) (σ.bit_sort 0)
      have ha : GoodAtom (σ.bit 0) := hatom _ (by simp [hx])
      obtain ⟨l, hl⟩ := eq_lit_of_bit_in_goodAtom ha (σ.bit_sort 0)
      have hp := hpair (σ.bit 0) (σ.bit 0) (hmem_pair _ _ _ hx hx rfl)
      exact hp.1 l l hl hl rfl
    · -- Compl: `b0 ∨ ¬b0`
      simp only [ruleCompl_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hatom hpair
      have hx := hbit_orArgs (σ.bit 0) (σ.bit_sort 0)
      have ha1 : GoodAtom (σ.bit 0) := hatom _ (by simp [hx])
      have ha2 : GoodAtom (.not (σ.bit 0)) := hatom _ (by simp)
      obtain ⟨l₁, hl₁⟩ := eq_lit_of_bit_in_goodAtom ha1 (σ.bit_sort 0)
      obtain ⟨l₂, hl₂⟩ := eq_lit_of_bit_in_goodAtom ha2 (by simpa using σ.bit_sort 0)
      have hp := hpair (σ.bit 0) (.not (σ.bit 0)) (hmem_pair _ _ _ hx (by simp) rfl)
      have hnot : l₂.toTerm = .not l₁.toTerm := hl₂.symm.trans (congrArg Term.not hl₁)
      have hv : l₁.var = l₂.var := by cases l₁ <;> cases l₂ <;> cases hnot; rfl
      exact hp.1 l₁ l₂ hl₁ hl₂ hv
    · -- DistrCompl: `¬(b0 ∨ b1) ∨ b0`
      simp only [ruleDistrCompl_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar
          ] at hatom hpair
      have hx := hbit_orArgs (σ.bit 0) (σ.bit_sort 0)
      have ha : GoodAtom (σ.bit 0) := hatom _ (by simp [hx])
      obtain ⟨l, hl⟩ := eq_lit_of_bit_in_goodAtom ha (σ.bit_sort 0)
      have hp := hpair _ _ (hmem_pair _ _ _ (by simp) hx rfl)
      have hmem : l.var ∈ (Term.or (σ.bit 0) (σ.bit 1)).bvars := by
        rw [hl]; cases l <;> simp
      exact hp.2.1 _ l rfl hl hmem
    · -- Absorption: `¬(b0 ∨ b1) ∨ ¬b0`
      simp only [ruleAbsorption_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar
          ] at hatom hpair
      have ha : GoodAtom (.not (σ.bit 0)) := hatom _ (by simp)
      obtain ⟨l, hl⟩ := eq_lit_of_bit_in_goodAtom ha (by simpa using σ.bit_sort 0)
      have hp := hpair _ _ (hmem_pair _ _ _ (by simp) (by simp) rfl)
      have hmem : l.var ∈ (Term.or (σ.bit 0) (σ.bit 1)).bvars := by
        cases l with
        | pos v => cases hl
        | neg v =>
          simp only [Lit.toTerm_neg, Term.not.injEq] at hl
          rw [hl]; simp
      exact hp.2.1 _ l rfl hl hmem
    · -- AbsorptionDual: `¬(¬b0 ∨ b1) ∨ b0`
      simp only [ruleAbsorptionDual_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar
          ] at hatom hpair
      have hx := hbit_orArgs (σ.bit 0) (σ.bit_sort 0)
      have ha : GoodAtom (σ.bit 0) := hatom _ (by simp [hx])
      obtain ⟨l, hl⟩ := eq_lit_of_bit_in_goodAtom ha (σ.bit_sort 0)
      have hp := hpair _ _ (hmem_pair _ _ _ (by simp) hx rfl)
      have hmem : l.var ∈ (Term.or (.not (σ.bit 0)) (σ.bit 1)).bvars := by
        rw [hl]; cases l <;> simp
      exact hp.2.1 _ l rfl hl hmem
    · -- Distr: root is `.not`
      exact goodAtom_normal (hatom _ (by simp)) ⟨_, StepMod.of_step hrule⟩
    · -- DistrDual: root is `.not`
      exact goodAtom_normal (hatom _ (by simp)) ⟨_, StepMod.of_step hrule⟩
    · -- Idem1: `¬(b0 ∨ b1) ∨ ¬(b0 ∨ b1)`
      simp only [ruleIdem1_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hatom hpair
      have ha : GoodAtom (.not (.or (σ.bit 0) (σ.bit 1))) := hatom _ (by simp)
      have h0 := hbit_orArgs (σ.bit 0) (σ.bit_sort 0)
      have h1 := hbit_orArgs (σ.bit 1) (σ.bit_sort 1)
      have harg : (Term.or (σ.bit 0) (σ.bit 1)).orArgs = {σ.bit 0, σ.bit 1} := by
        simp [h0, h1, Multiset.insert_eq_cons]
      obtain ⟨a, b, haeq, hbeq⟩ := goodAtom_notOr2_args ha rfl harg
      have hp := hpair _ _ (hmem_pair _ _ _ (by simp) (by simp) rfl)
      have harg' : (Term.or (σ.bit 0) (σ.bit 1)).orArgs = {a.toTerm, b.toTerm} := by
        rw [harg, haeq, hbeq]
      exact hp.2.2.2 _ _ rfl rfl a b a b harg' harg' rfl rfl
    · -- Distr1: `¬(b0 ∨ b1) ∨ ¬(¬b0 ∨ b1)`
      simp only [ruleDistr1_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hatom hpair
      have ha1 : GoodAtom (.not (.or (σ.bit 0) (σ.bit 1))) := hatom _ (by simp)
      have ha2 : GoodAtom (.not (.or (.not (σ.bit 0)) (σ.bit 1))) := hatom _ (by simp)
      have h0 := hbit_orArgs (σ.bit 0) (σ.bit_sort 0)
      have h1 := hbit_orArgs (σ.bit 1) (σ.bit_sort 1)
      have harg1 : (Term.or (σ.bit 0) (σ.bit 1)).orArgs = {σ.bit 0, σ.bit 1} := by
        simp [h0, h1, Multiset.insert_eq_cons]
      have harg2 : (Term.or (.not (σ.bit 0)) (σ.bit 1)).orArgs = {.not (σ.bit 0), σ.bit 1} := by
        simp [h1, Multiset.insert_eq_cons]
      obtain ⟨a₁, b₁, ha1eq, hb1eq⟩ := goodAtom_notOr2_args ha1 rfl harg1
      obtain ⟨a₂, b₂, ha2eq, hb2eq⟩ := goodAtom_notOr2_args ha2 rfl harg2
      have hbeq : b₁ = b₂ := Lit.toTerm_injective (hb1eq.symm.trans hb2eq)
      subst hbeq
      have hnot : a₂.toTerm = .not a₁.toTerm := ha2eq.symm.trans (congrArg Term.not ha1eq)
      have hv : a₁.var = a₂.var := by cases a₁ <;> cases a₂ <;> cases hnot; rfl
      have harg1' : (Term.or (σ.bit 0) (σ.bit 1)).orArgs = {b₁.toTerm, a₁.toTerm} := by
        rw [harg1, ha1eq, hb1eq, Multiset.pair_comm]
      have harg2' : (Term.or (.not (σ.bit 0)) (σ.bit 1)).orArgs = {b₁.toTerm, a₂.toTerm} := by
        rw [harg2, ha2eq, hb2eq, Multiset.pair_comm]
      have hp := hpair _ _ (hmem_pair _ _ _ (by simp) (by simp) rfl)
      exact hp.2.2.2 _ _ rfl rfl b₁ a₁ b₁ a₂ harg1' harg2' rfl hv
    · -- Distr2: `¬((b0 ∨ b1) ∨ b2) ∨ b0`
      simp only [ruleDistr2_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hatom hpair
      have hx := hbit_orArgs (σ.bit 0) (σ.bit_sort 0)
      have ha : GoodAtom (σ.bit 0) := hatom _ (by simp [hx])
      obtain ⟨l, hl⟩ := eq_lit_of_bit_in_goodAtom ha (σ.bit_sort 0)
      have hp := hpair _ _ (hmem_pair _ _ _ (by simp) hx rfl)
      have hmem : l.var ∈ (Term.or (.or (σ.bit 0) (σ.bit 1)) (σ.bit 2)).bvars := by
        rw [hl]; cases l <;> simp
      exact hp.2.1 _ l rfl hl hmem
    · -- Abs2: `¬((b0 ∨ b1) ∨ b2) ∨ ¬b0`
      simp only [ruleAbs2_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hatom hpair
      have ha : GoodAtom (.not (σ.bit 0)) := hatom _ (by simp)
      obtain ⟨l, hl⟩ := eq_lit_of_bit_in_goodAtom ha (by simpa using σ.bit_sort 0)
      have hp := hpair _ _ (hmem_pair _ _ _ (by simp) (by simp) rfl)
      have hmem : l.var ∈ (Term.or (.or (σ.bit 0) (σ.bit 1)) (σ.bit 2)).bvars := by
        cases l with
        | pos v => cases hl
        | neg v =>
          simp only [Lit.toTerm_neg, Term.not.injEq] at hl
          rw [hl]; simp
      exact hp.2.1 _ l rfl hl hmem
    · -- Abs2Dual: `¬((¬b0 ∨ b1) ∨ b2) ∨ b0`
      simp only [ruleAbs2Dual_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hatom hpair
      have hx := hbit_orArgs (σ.bit 0) (σ.bit_sort 0)
      have ha : GoodAtom (σ.bit 0) := hatom _ (by simp [hx])
      obtain ⟨l, hl⟩ := eq_lit_of_bit_in_goodAtom ha (σ.bit_sort 0)
      have hp := hpair _ _ (hmem_pair _ _ _ (by simp) hx rfl)
      have hmem : l.var ∈ (Term.or (.or (.not (σ.bit 0)) (σ.bit 1)) (σ.bit 2)).bvars := by
        rw [hl]; cases l <;> simp
      exact hp.2.1 _ l rfl hl hmem
    · -- NegComplDistr: root is `.not`
      exact goodAtom_normal (hatom _ (by simp)) ⟨_, StepMod.of_step hrule⟩

/-- Helper lifting `GoodAtom` + `GoodPair` across `CongrEquiv B₂` via `Multiset.Rel`. -/
private theorem normal_of_goodDisj_rel {β : Type u} [DecidableEq β] {n : BitCircuit β}
    (hatom : ∀ s ∈ n.orArgs, GoodAtom s)
    (hpair : ∀ s₁ s₂, ({s₁, s₂} : Multiset (BitCircuit β)) ≤ n.orArgs → GoodPair s₁ s₂) :
    Relation.Normal (StepMod B₃ Δ₃Repair) n := by
  intro ⟨t', hstep⟩
  rcases (StepMod.exists_iff.mp hstep) with ⟨u, v, hnu, huv, _⟩
  have hrel := congrEquiv_B2_orArgs_rel hnu
  have hmem_right : ∀ {s t : Multiset (BitCircuit β)},
      Multiset.Rel (CongrEquiv B₂) s t → ∀ y ∈ t, ∃ x ∈ s, CongrEquiv B₂ x y := by
    intro s t hr; induction hr with
    | zero => intro _ hy; simp at hy
    | cons hab _ ih =>
      intro y hy; simp only [Multiset.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨_, Multiset.mem_cons_self _ _, hab⟩
      · obtain ⟨x, hx, hxy⟩ := ih y hy; exact ⟨x, Multiset.mem_cons_of_mem hx, hxy⟩
  have hatom_u : ∀ t ∈ u.orArgs, GoodAtom t := by
    intro t ht
    obtain ⟨s, hs, hst⟩ := hmem_right hrel t ht
    exact goodAtom_of_congrEquiv_B2 (hatom s hs) hst
  -- Every pair `{t₁, t₂} ≤ u.orArgs` lifts to `{s₁, s₂} ≤ n.orArgs`.
  have hpair_u : ∀ t₁ t₂, ({t₁, t₂} : Multiset (BitCircuit β)) ≤ u.orArgs → GoodPair t₁ t₂ := by
    intro t₁ t₂ hle
    obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hle
    have hrel' : Multiset.Rel (CongrEquiv B₂) n.orArgs (t₁ ::ₘ t₂ ::ₘ r) := by
      simpa [Multiset.insert_eq_cons, hr] using hrel
    rw [Multiset.rel_cons_right] at hrel'
    rcases hrel' with ⟨s₁, ns₁, hs1t1, hrel2, hns1⟩
    rw [Multiset.rel_cons_right] at hrel2
    rcases hrel2 with ⟨s₂, ns₂, hs2t2, _, hns2⟩
    have hsle : ({s₁, s₂} : Multiset (BitCircuit β)) ≤ n.orArgs := by
      rw [hns1, hns2]; simp [Multiset.insert_eq_cons]
    exact goodPair_of_congrEquiv_B2 (hpair s₁ s₂ hsle) hs1t1 hs2t2
  exact not_step_Δ3Repair_of_goodDisj hatom_u hpair_u huv

/-- Convenience helper to check `GoodPair` on a 2-element list `[a, b]`. -/
private theorem goodPair_of_pair {β : Type u} [DecidableEq β] {a b : BitCircuit β}
    (hab : GoodPair a b) :
    ∀ s₁ s₂, ({s₁, s₂} : Multiset (BitCircuit β)) ≤ {a, b} → GoodPair s₁ s₂ := by
  intro s₁ s₂ hle
  have hcard := Multiset.card_le_card hle
  have heq : ({s₁, s₂} : Multiset (BitCircuit β)) = {a, b} :=
    Multiset.eq_of_le_of_card_le hle (by simp)
  have hm : s₁ ∈ ({a, b} : Multiset (BitCircuit β)) := by rw [← heq]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with rfl | rfl
  · have h2 : s₂ = b := by
      have := (Multiset.cons_inj_right s₁).mp heq
      simpa using this
    rw [h2]; exact hab
  · have h2 : s₂ = a := by
      have heq' : (s₁ ::ₘ {s₂} : Multiset (BitCircuit β)) = s₁ ::ₘ {a} := by
        rw [Multiset.pair_comm a s₁] at heq; exact heq
      have := (Multiset.cons_inj_right s₁).mp heq'
      simpa using this
    rw [h2]; exact goodPair_symm hab

/-- Convenience helper to check `GoodPair` on a 3-element multiset `{a, b, c}`. -/
private theorem goodPair_of_triple {β : Type u} [DecidableEq β] {a b c : BitCircuit β}
    (hab : GoodPair a b) (hac : GoodPair a c) (hbc : GoodPair b c) :
    ∀ s₁ s₂, ({s₁, s₂} : Multiset (BitCircuit β)) ≤ {a, b, c} → GoodPair s₁ s₂ := by
  intro s₁ s₂ hle
  obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp hle
  have hc : r.card = 1 := by
    have := congrArg Multiset.card hr; simp at this; omega
  obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hc
  have hm : x ∈ ({a, b, c} : Multiset (BitCircuit β)) := by rw [hr]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · have heq : ({s₁, s₂} : Multiset (BitCircuit β)) = {b, c} := by
      have hr' : (x ::ₘ {b, c} : Multiset (BitCircuit β)) = x ::ₘ {s₁, s₂} := by
        calc (x ::ₘ {b, c} : Multiset (BitCircuit β)) = {x, b, c} := rfl
          _ = {s₁, s₂} + {x} := hr
          _ = x ::ₘ {s₁, s₂} := by
            simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
      exact ((Multiset.cons_inj_right x).mp hr').symm
    exact goodPair_of_pair hbc s₁ s₂ (le_of_eq heq)
  · have heq : ({s₁, s₂} : Multiset (BitCircuit β)) = {a, c} := by
      have hr' : (x ::ₘ {a, c} : Multiset (BitCircuit β)) = x ::ₘ {s₁, s₂} := by
        calc (x ::ₘ {a, c} : Multiset (BitCircuit β)) = {a, x, c} := by
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
          _ = {s₁, s₂} + {x} := hr
          _ = x ::ₘ {s₁, s₂} := by
            simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
      exact ((Multiset.cons_inj_right x).mp hr').symm
    exact goodPair_of_pair hac s₁ s₂ (le_of_eq heq)
  · have heq : ({s₁, s₂} : Multiset (BitCircuit β)) = {a, b} := by
      have hr' : (x ::ₘ {a, b} : Multiset (BitCircuit β)) = x ::ₘ {s₁, s₂} := by
        calc (x ::ₘ {a, b} : Multiset (BitCircuit β)) = {a, b, x} := by
              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
          _ = {s₁, s₂} + {x} := hr
          _ = x ::ₘ {s₁, s₂} := by
            simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl
      exact ((Multiset.cons_inj_right x).mp hr').symm
    exact goodPair_of_pair hab s₁ s₂ (le_of_eq heq)

/-- Convenience helper: `GoodPair` between `¬(a ∨ b)` and `¬(c ∨ d)` whenever no literal occurs
identically in both with the remaining variables colliding. -/
private theorem goodPair_notOr2_notOr2 {β : Type u} [DecidableEq β]
    {a b c d : Lit β}
    (hcheck : ∀ x y z w : Lit β,
      ({x.toTerm, y.toTerm} : Multiset (BitCircuit β)) = {a.toTerm, b.toTerm} →
      ({z.toTerm, w.toTerm} : Multiset (BitCircuit β)) = {c.toTerm, d.toTerm} →
      x = z → y.var ≠ w.var) :
    GoodPair (.not (.or a.toTerm b.toTerm)) (.not (.or c.toTerm d.toTerm)) := by
  refine ⟨fun l₁ _ h _ => (by cases l₁ <;> cases h),
    fun _ l _ h => (by cases l <;> cases h),
    fun _ l _ h => (by cases l <;> cases h),
    fun w₁ w₂ h1 h2 x y z w hw1 hw2 hxz => ?_⟩
  cases h1; cases h2
  have h1' : ({x.toTerm, y.toTerm} : Multiset (BitCircuit β)) = {a.toTerm, b.toTerm} := by
    rw [← hw1]; simp [Multiset.insert_eq_cons]
  have h2' : ({z.toTerm, w.toTerm} : Multiset (BitCircuit β)) = {c.toTerm, d.toTerm} := by
    rw [← hw2]; simp [Multiset.insert_eq_cons]
  exact hcheck x y z w h1' h2' hxz

/-- Helper: extract ordered pairs from equality of 2-element literal multisets. -/
private theorem lit_pair_eq_cases {β : Type u} {x y a b : Lit β}
    (h : ({x.toTerm, y.toTerm} : Multiset (BitCircuit β)) = {a.toTerm, b.toTerm}) :
    (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hm : x.toTerm ∈ ({a.toTerm, b.toTerm} : Multiset (BitCircuit β)) := by rw [← h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with hx | hx
  · have hxa := Lit.toTerm_injective hx
    subst hxa
    have hy : y.toTerm = b.toTerm := by
      have := (Multiset.cons_inj_right x.toTerm).mp h
      simpa using this
    exact Or.inl ⟨rfl, Lit.toTerm_injective hy⟩
  · have hxb := Lit.toTerm_injective hx
    subst hxb
    have hy : y.toTerm = a.toTerm := by
      have h' : (x.toTerm ::ₘ {y.toTerm} : Multiset (BitCircuit β)) = x.toTerm ::ₘ {a.toTerm} := by
        rw [Multiset.pair_comm a.toTerm x.toTerm] at h; exact h
      have := (Multiset.cons_inj_right x.toTerm).mp h'
      simpa using this
    exact Or.inr ⟨rfl, Lit.toTerm_injective hy⟩

/-- Bit variables of a literal term are just `{l.var}`. -/
private theorem lit_bvars_toTerm {β : Type u} [DecidableEq β] (l : Lit β) :
    l.toTerm.bvars = {l.var} := by
  cases l <;> simp

/-- Helper: `GoodPair` between `¬(a ∨ b)` and a literal `l` whose variable differs from `a, b`. -/
private theorem goodPair_notOr2_lit {β : Type u} [DecidableEq β] {a b l : Lit β}
    (hal : a.var ≠ l.var) (hbl : b.var ≠ l.var) :
    GoodPair (.not (.or a.toTerm b.toTerm)) l.toTerm := by
  refine ⟨fun l₁ _ h _ => (by cases l₁ <;> cases h),
    fun w l' h1 h2 hm => ?_,
    fun _ l' _ h => (by cases l' <;> cases h),
    fun _ _ _ h _ _ _ _ _ hw2 _ => (by
      cases l with
      | pos _ => cases h
      | neg _ => cases h; have hc := congrArg Multiset.card hw2; simp at hc)⟩
  cases h1
  have hl : l' = l := Lit.toTerm_injective h2.symm
  subst hl
  have hbv : (Term.or a.toTerm b.toTerm).bvars = {a.var, b.var} := by
    ext x; simp [lit_bvars_toTerm]
  rw [hbv] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h
  · exact hal h.symm
  · exact hbl h.symm

/-- Helper: `GoodPair` between `¬((a ∨ b) ∨ c)` and a literal `l` whose variable differs from
`a, b, c`. -/
private theorem goodPair_notOr3_lit {β : Type u} [DecidableEq β] {a b c l : Lit β}
    (hal : a.var ≠ l.var) (hbl : b.var ≠ l.var) (hcl : c.var ≠ l.var) :
    GoodPair (.not (.or (.or a.toTerm b.toTerm) c.toTerm)) l.toTerm := by
  refine ⟨fun l₁ _ h _ => (by cases l₁ <;> cases h),
    fun w l' h1 h2 hm => ?_,
    fun _ l' _ h => (by cases l' <;> cases h),
    fun _ _ _ h _ _ _ _ _ hw2 _ => (by
      cases l with
      | pos _ => cases h
      | neg _ => cases h; have hc := congrArg Multiset.card hw2; simp at hc)⟩
  cases h1
  have hl : l' = l := Lit.toTerm_injective h2.symm
  subst hl
  have hbv : (Term.or (.or a.toTerm b.toTerm) c.toTerm).bvars = {a.var, b.var, c.var} := by
    ext x; simp [lit_bvars_toTerm]
  rw [hbv] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h | h | h
  · exact hal h.symm
  · exact hbl h.symm
  · exact hcl h.symm

/-- Helper: `GoodPair` between two literals with distinct variables. -/
private theorem goodPair_lit_lit {β : Type u} [DecidableEq β] {a b : Lit β} (hab : a.var ≠ b.var) :
    GoodPair a.toTerm b.toTerm := by
  refine ⟨fun l₁ l₂ h1 h2 => ?_,
    fun w l' h1 h2 hm => ?_,
    fun w l' h1 h2 hm => ?_,
    fun _ _ h1 _ _ _ _ _ hw1 _ _ => (by
      cases a with
      | pos _ => cases h1
      | neg _ => cases h1; have hc := congrArg Multiset.card hw1; simp at hc)⟩
  · rw [← Lit.toTerm_injective h1, ← Lit.toTerm_injective h2]; exact hab
  · have hl : l' = b := Lit.toTerm_injective h2.symm
    subst hl
    cases a with
    | pos _ => cases h1
    | neg v => cases h1; simp only [Term.bvars_bvar, Finset.mem_singleton] at hm; exact hab hm.symm
  · have hl : l' = a := Lit.toTerm_injective h2.symm
    subst hl
    cases b with
    | pos _ => cases h1
    | neg v => cases h1; simp only [Term.bvars_bvar, Finset.mem_singleton] at hm; exact hab hm

private lemma normal_of_goodDisj_pair {β : Type u} [DecidableEq β] {t a b : BitCircuit β}
    (harg : t.orArgs = {a, b}) (ha : GoodAtom a) (hb : GoodAtom b) (hab : GoodPair a b) :
    Relation.Normal (StepMod B₃ Δ₃Repair) t := by
  refine normal_of_goodDisj_rel ?_ ?_
  · intro s hs; rw [harg] at hs
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ha
    · exact hb
  · rw [harg]; exact goodPair_of_pair hab

private lemma normal_of_goodDisj_triple {β : Type u} [DecidableEq β] {t a b c : BitCircuit β}
    (harg : t.orArgs = {a, b, c}) (ha : GoodAtom a) (hb : GoodAtom b) (hc : GoodAtom c)
    (hab : GoodPair a b) (hac : GoodPair a c) (hbc : GoodPair b c) :
    Relation.Normal (StepMod B₃ Δ₃Repair) t := by
  refine normal_of_goodDisj_rel ?_ ?_
  · intro s hs; rw [harg] at hs
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · rw [harg]; exact goodPair_of_triple hab hac hbc

/-- Every `IsNF2R` circuit is irreducible under `(Σ, B₃, Δ₃Repair)`. -/
theorem isNF2R_normal {β : Type u} {n : BitCircuit β} (hn : IsNF2R n) :
    Relation.Normal (StepMod B₃ Δ₃Repair) n := by
  classical
  cases hn with
  | nf1 h1 => exact isNF1_normal subset_rfl subset_rfl h1
  | or3 l₀ l₁ l₂ h01 h02 h12 =>
    exact normal_of_goodDisj_triple (by simp [Multiset.insert_eq_cons])
      (.lit l₀) (.lit l₁) (.lit l₂)
      (goodPair_lit_lit h01) (goodPair_lit_lit h02) (goodPair_lit_lit h12)
  | notOr3 l₀ l₁ l₂ h01 h02 h12 =>
    exact goodAtom_normal (.notOr3 l₀ l₁ l₂ h01 h02 h12 (.refl _))
  | negOr2Or l₀ l₁ l₂ h01 h02 h12 =>
    exact normal_of_goodDisj_pair (by simp [Multiset.insert_eq_cons])
      (.notOr2 l₀ l₁ h01 (.refl _)) (.lit l₂) (goodPair_notOr2_lit h02 h12)
  | dual31 l₀ l₁ l₂ h01 h02 h12 =>
    refine normal_of_goodDisj_pair (by simp [Multiset.insert_eq_cons])
      (.notOr2 l₀ l₁ h01 (.refl _)) (.notOr2 l₀ l₂ h02 (.refl _))
      (goodPair_notOr2_notOr2 fun x y z w h1 h2 hxz => ?_)
    rcases lit_pair_eq_cases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases lit_pair_eq_cases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h12
    · exact (h02 (congrArg Lit.var hxz)).elim
    · exact (h01 (congrArg Lit.var hxz.symm)).elim
    · exact (h12 (congrArg Lit.var hxz)).elim

/-- Every `IsNF3Pos4` circuit is irreducible under `(Σ, B₃, Δ₃Repair)`. -/
theorem isNF3Pos4_normal {β : Type u} {n : BitCircuit β} (hn : IsNF3Pos4 n) :
    Relation.Normal (StepMod B₃ Δ₃Repair) n := by
  classical
  cases hn with
  | or4 l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23 =>
    have harg : (Term.or (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm) l₃.toTerm).orArgs =
        {l₀.toTerm, l₁.toTerm, l₂.toTerm, l₃.toTerm} := by simp [Multiset.insert_eq_cons]
    refine normal_of_goodDisj_rel ?_ ?_
    · intro s hs; rw [harg] at hs
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> exact .lit _
    · intro s₁ s₂ hle
      rw [harg] at hle
      -- Every element in `harg` is a literal with unique variable; use `count = 1`.
      have hm1 : s₁ ∈ ({l₀.toTerm, l₁.toTerm, l₂.toTerm, l₃.toTerm} : Multiset (BitCircuit β)) :=
        Multiset.mem_of_le hle (by simp)
      have hm2 : s₂ ∈ ({l₀.toTerm, l₁.toTerm, l₂.toTerm, l₃.toTerm} : Multiset (BitCircuit β)) :=
        Multiset.mem_of_le hle (by simp)
      have hne_s : s₁ ≠ s₂ := by
        intro heq; subst heq
        have hcnt := Multiset.count_le_of_le s₁ hle
        simp only [Multiset.insert_eq_cons, Multiset.count_cons_self,
          Multiset.count_singleton_self] at hcnt
        have hne01 : l₀.toTerm ≠ l₁.toTerm :=
          fun h => h01 (congrArg Lit.var (Lit.toTerm_injective h))
        have hne02 : l₀.toTerm ≠ l₂.toTerm :=
          fun h => h02 (congrArg Lit.var (Lit.toTerm_injective h))
        have hne03 : l₀.toTerm ≠ l₃.toTerm :=
          fun h => h03 (congrArg Lit.var (Lit.toTerm_injective h))
        have hne12 : l₁.toTerm ≠ l₂.toTerm :=
          fun h => h12 (congrArg Lit.var (Lit.toTerm_injective h))
        have hne13 : l₁.toTerm ≠ l₃.toTerm :=
          fun h => h13 (congrArg Lit.var (Lit.toTerm_injective h))
        have hne23 : l₂.toTerm ≠ l₃.toTerm :=
          fun h => h23 (congrArg Lit.var (Lit.toTerm_injective h))
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm1
        rcases hm1 with rfl | rfl | rfl | rfl <;>
          simp [hne01, hne02, hne03, hne12, hne13, hne23,
            hne01.symm, hne02.symm, hne03.symm, hne12.symm, hne13.symm, hne23.symm] at hcnt
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm1 hm2
      rcases hm1 with rfl | rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl | rfl
      all_goals
        first
        | exact (hne_s rfl).elim
        | exact goodPair_lit_lit h01 | exact goodPair_lit_lit h01.symm
        | exact goodPair_lit_lit h02 | exact goodPair_lit_lit h02.symm
        | exact goodPair_lit_lit h03 | exact goodPair_lit_lit h03.symm
        | exact goodPair_lit_lit h12 | exact goodPair_lit_lit h12.symm
        | exact goodPair_lit_lit h13 | exact goodPair_lit_lit h13.symm
        | exact goodPair_lit_lit h23 | exact goodPair_lit_lit h23.symm
  | negOr2Or2 l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23 =>
    exact normal_of_goodDisj_triple (by simp [Multiset.insert_eq_cons])
      (.notOr2 l₀ l₁ h01 (.refl _)) (.lit l₂) (.lit l₃)
      (goodPair_notOr2_lit h02 h12) (goodPair_notOr2_lit h03 h13) (goodPair_lit_lit h23)
  | dual31Or l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23 =>
    refine normal_of_goodDisj_triple (by simp [Multiset.insert_eq_cons])
      (.notOr2 l₀ l₁ h01 (.refl _)) (.notOr2 l₀ l₂ h02 (.refl _)) (.lit l₃)
      (goodPair_notOr2_notOr2 fun x y z w h1 h2 hxz => ?_)
      (goodPair_notOr2_lit h03 h13) (goodPair_notOr2_lit h03 h23)
    rcases lit_pair_eq_cases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases lit_pair_eq_cases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h12
    · exact (h02 (congrArg Lit.var hxz)).elim
    · exact (h01 (congrArg Lit.var hxz.symm)).elim
    · exact (h12 (congrArg Lit.var hxz)).elim
  | negOr3Or l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23 =>
    exact normal_of_goodDisj_pair (by simp [Multiset.insert_eq_cons])
      (.notOr3 l₀ l₁ l₂ h01 h02 h12 (.refl _)) (.lit l₃) (goodPair_notOr3_lit h03 h13 h23)
  | negOr2NegOr2 l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23 =>
    refine normal_of_goodDisj_pair (by simp [Multiset.insert_eq_cons])
      (.notOr2 l₀ l₁ h01 (.refl _)) (.notOr2 l₂ l₃ h23 (.refl _))
      (goodPair_notOr2_notOr2 fun x y z w h1 h2 hxz => ?_)
    rcases lit_pair_eq_cases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases lit_pair_eq_cases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (h02 (congrArg Lit.var hxz)).elim
    · exact (h03 (congrArg Lit.var hxz)).elim
    · exact (h12 (congrArg Lit.var hxz)).elim
    · exact (h13 (congrArg Lit.var hxz)).elim

/-- Every `IsNF3Repair` circuit is irreducible under `(Σ, B₃, Δ₃Repair)`. -/
theorem isNF3Repair_normal {β : Type u} {n : BitCircuit β} (hn : IsNF3Repair n) :
    Relation.Normal (StepMod B₃ Δ₃Repair) n := by
  classical
  cases hn with
  | nf2r h2 => exact isNF2R_normal h2
  | xor2 l₀ l₁ h01 =>
    refine normal_of_goodDisj_pair (by simp [Multiset.insert_eq_cons])
      (.notOr2 l₀ l₁ h01 (.refl _)) (.notOr2 l₀.flip l₁.flip (by simpa using h01) (.refl _))
      (goodPair_notOr2_notOr2 fun x y z w h1 h2 hxz => ?_)
    rcases lit_pair_eq_cases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases lit_pair_eq_cases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases x <;> cases hxz
    · exact (h01 (by simpa using congrArg Lit.var hxz)).elim
    · exact (h01.symm (by simpa using congrArg Lit.var hxz)).elim
    · cases x <;> cases hxz
  | mux34 l₀ l₁ l₂ h01 h02 h12 =>
    refine normal_of_goodDisj_pair (by simp [Multiset.insert_eq_cons])
      (.notOr2 l₀ l₁ h01 (.refl _)) (.notOr2 l₀.flip l₂ (by simpa using h02) (.refl _))
      (goodPair_notOr2_notOr2 fun x y z w h1 h2 hxz => ?_)
    rcases lit_pair_eq_cases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases lit_pair_eq_cases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases x <;> cases hxz
    · exact (h02 (congrArg Lit.var hxz)).elim
    · exact (h01.symm (by simpa using congrArg Lit.var hxz)).elim
    · exact (h12 (congrArg Lit.var hxz)).elim
  | pos4 h4 => exact isNF3Pos4_normal h4
  | neg4 h4 =>
    intro ⟨t', hstep⟩
    rcases (StepMod.exists_iff.mp hstep) with ⟨u, v, hnu, huv, _⟩
    obtain ⟨w, rfl, hw⟩ := congrEquiv_B2_not_left hnu
    have hge4 : 4 ≤ w.bvars.card := by
      rw [← bvars_of_congrEquiv_B2 hw]
      cases h4 with
      | or4 l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23
      | negOr2Or2 l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23
      | dual31Or l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23
      | negOr3Or l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23
      | negOr2NegOr2 l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23 =>
        have h4c : ({l₀.var, l₁.var, l₂.var, l₃.var} : Finset β).card = 4 := by
          simp [Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
        rw [← h4c]
        refine Finset.card_le_card fun x hx' => ?_
        simp [lit_bvars_toTerm] at hx' ⊢
        tauto
    have hbit_le3 : ∀ (σ : Subst ℕ ℕ β Empty),
        ((σ.bit 0).bvars ∪ (σ.bit 1).bvars ∪ (σ.bit 2).bvars).card ≤ 3 := by
      intro σ
      have hbc : ∀ k, (σ.bit k).bvars.card ≤ 1 := fun k => by
        have := Term.card_bvars_le_size_add_one (σ.bit k)
        have := size_zero_of_leastSort_bit (σ.bit_sort k)
        omega
      calc ((σ.bit 0).bvars ∪ (σ.bit 1).bvars ∪ (σ.bit 2).bvars).card
          ≤ ((σ.bit 0).bvars ∪ (σ.bit 1).bvars).card + (σ.bit 2).bvars.card :=
            Finset.card_union_le _ _
        _ ≤ (σ.bit 0).bvars.card + (σ.bit 1).bvars.card + (σ.bit 2).bvars.card := by
            have := Finset.card_union_le (σ.bit 0).bvars (σ.bit 1).bvars; omega
        _ ≤ 3 := by have := hbc 0; have := hbc 1; have := hbc 2; omega
    have hno : ∀ {x y : BitCircuit β}, Step Δ₃Repair x y → x = .not w → False := by
      intro x y hxy hx
      cases hxy with
      | orLeft _ | orRight _ => cases hx
      | not hsub =>
        cases hx
        exact isNF3Pos4_normal h4 ⟨_, StepMod.of_congrEquiv_left hw (StepMod.of_step hsub)⟩
      | @rule eq heq σ =>
        rcases heq with (((((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
          (rfl | rfl | rfl | rfl | rfl | rfl | rfl))) | rfl)
        · simp only [ruleDoubleNeg_lhs, Subst.apply_not, Term.not.injEq] at hx
          have hcard := multiset_rel_card_eq (congrEquiv_B2_orArgs_rel hw)
          rw [← hx] at hcard
          cases h4 <;> simp at hcard
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp only [ruleDistr_lhs, Subst.apply_not, Subst.apply_or, Subst.apply_bvar,
            Term.not.injEq] at hx
          have hle3 : w.bvars.card ≤ 3 := by
            rw [← hx]
            have heq : (Term.or (σ.bit 0) (.not (.or (σ.bit 1) (σ.bit 2)))).bvars =
                (σ.bit 0).bvars ∪ (σ.bit 1).bvars ∪ (σ.bit 2).bvars := by
              ext z; simp
            rw [heq]; exact hbit_le3 σ
          omega
        · simp only [ruleDistrDual_lhs, Subst.apply_not, Subst.apply_or, Subst.apply_bvar,
            Term.not.injEq] at hx
          have hle3 : w.bvars.card ≤ 3 := by
            rw [← hx]
            have heq : (Term.or (.not (.or (σ.bit 0) (σ.bit 1)))
                (.not (.or (σ.bit 0) (σ.bit 2)))).bvars =
                (σ.bit 0).bvars ∪ (σ.bit 1).bvars ∪ (σ.bit 2).bvars := by
              ext z; simp [or_left_comm]
            rw [heq]; exact hbit_le3 σ
          omega
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp at hx
        · simp only [ruleNegComplDistr_lhs, Subst.apply_not, Subst.apply_or, Subst.apply_bvar,
            Term.not.injEq] at hx
          have hle3 : w.bvars.card ≤ 3 := by
            rw [← hx]
            have heq : (Term.or (.not (.or (σ.bit 0) (σ.bit 1)))
                (.not (.or (.not (σ.bit 0)) (σ.bit 2)))).bvars =
                (σ.bit 0).bvars ∪ (σ.bit 1).bvars ∪ (σ.bit 2).bvars := by
              ext z; simp [or_left_comm]
            rw [heq]; exact hbit_le3 σ
          omega
    exact hno huv rfl

/-- Corollary: `xorPos b₀ b₁` (`b₀ ≠ b₁`) is literally a normal form of `(Σ, B₃, Δ₃)` (and of
`(Σ, B₃, Δ₃Repair)`). -/
theorem normal_E3_xorPos {β : Type u} {b₀ b₁ : β} (hne : b₀ ≠ b₁) :
    Relation.Normal (StepMod B₃ Δ₃) (xorPos b₀ b₁) := by
  have hrep : xorPos b₀ b₁ =
      .or (.not (.or (Lit.neg b₀).toTerm (Lit.pos b₁).toTerm))
        (.not (.or (Lit.neg b₀).flip.toTerm (Lit.pos b₁).flip.toTerm)) := rfl
  have hn : Relation.Normal (StepMod B₃ Δ₃Repair) (xorPos b₀ b₁) := by
    rw [hrep]
    exact isNF3Repair_normal (.xor2 (.neg b₀) (.pos b₁) hne)
  intro ⟨t', hstep⟩
  exact hn ⟨t', hstep.mono subset_rfl Δ3_subset_Δ3Repair⟩

/-- Corollary: `xorNeg b₀ b₁` (`b₀ ≠ b₁`) is literally a normal form of the paper's original
system `(Σ, B₃, Δ₃)` (before adding `ruleNegComplDistr`). -/
theorem normal_E3_xorNeg {β : Type u} {b₀ b₁ : β} (hne : b₀ ≠ b₁) :
    Relation.Normal (StepMod B₃ Δ₃) (xorNeg b₀ b₁) := by
  classical
  intro ⟨t', hstep⟩
  rcases (StepMod.exists_iff.mp hstep) with ⟨u, v, hnu, huv, _⟩
  obtain ⟨w, rfl, hw⟩ := congrEquiv_B2_not_left hnu
  have hx_inner : IsNF3Repair (.or (.not (.or (Lit.pos b₀).toTerm (Lit.pos b₁).toTerm))
      (.not (.or (Lit.pos b₀).flip.toTerm (Lit.pos b₁).flip.toTerm))) :=
    .xor2 (.pos b₀) (.pos b₁) hne
  have hno : ∀ {x y : BitCircuit β}, Step Δ₃ x y → x = .not w → False := by
    intro x y hxy hx
    cases hxy with
    | orLeft _ | orRight _ => cases hx
    | not hsub =>
      cases hx
      exact isNF3Repair_normal hx_inner
        ⟨_, StepMod.of_congrEquiv_left hw (StepMod.of_step (hsub.mono Δ3_subset_Δ3Repair))⟩
    | @rule eq heq σ =>
      rcases heq with ((((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
        (rfl | rfl | rfl | rfl | rfl | rfl | rfl)))
      · simp only [ruleDoubleNeg_lhs, Subst.apply_not, Term.not.injEq] at hx
        have hcard := multiset_rel_card_eq (congrEquiv_B2_orArgs_rel hw)
        rw [← hx] at hcard; simp at hcard
      · simp at hx
      · simp at hx
      · simp at hx
      · simp at hx
      · simp at hx
      · simp at hx
      · simp at hx
      · -- Distr: LHS inside has size 2 whereas inner XOR has size 3!
        simp only [ruleDistr_lhs, Subst.apply_not, Subst.apply_or, Subst.apply_bvar, Term.not.injEq
            ] at hx
        have hsz := size_of_congrEquiv_B2 hw
        have hbit0 : ∀ k, (σ.bit k).size = 0 := fun k => size_zero_of_leastSort_bit (σ.bit_sort k)
        rw [← hx] at hsz; simp [hbit0 0, hbit0 1, hbit0 2] at hsz
      · -- DistrDual: `¬(b0 ∨ b1) ∨ ¬(b0 ∨ b2)` has a shared literal `b0` in both disjuncts!
        simp only [ruleDistrDual_lhs, Subst.apply_not, Subst.apply_or, Subst.apply_bvar,
            Term.not.injEq] at hx
        have hpair := congrEquiv_B2_or_pair (fun _ _ h => by cases h) (fun _ _ h => by cases h) hw
        obtain ⟨u₁, u₂, hu, hcases⟩ := hpair
        rw [← hx] at hu; cases hu
        have harg : ∀ (p q r s : BitCircuit β),
            CongrEquiv B₂ (.not (.or p q)) (.not (.or r s)) →
            p.size = 0 → q.size = 0 → r.size = 0 → s.size = 0 →
            ({p, q} : Multiset (BitCircuit β)) = {r, s} := by
          intro p q r s h hp hq hr hs
          obtain ⟨w', hw', hbw⟩ := congrEquiv_B2_not_left h
          cases hw'
          have h0 : ∀ z ∈ (Term.or p q).orArgs, z.size = 0 := by
            intro z hz
            have hpo : p.orArgs = {p} := by cases p <;> simp_all
            have hqo : q.orArgs = {q} := by cases q <;> simp_all
            rw [Term.orArgs_or, hpo, hqo] at hz
            simp only [Multiset.mem_add, Multiset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have heq := congrEquiv_B2_orArgs_eq_of_size_zero hbw h0
          have hpo : p.orArgs = {p} := by cases p <;> simp_all
          have hqo : q.orArgs = {q} := by cases q <;> simp_all
          have hro : r.orArgs = {r} := by cases r <;> simp_all
          have hso : s.orArgs = {s} := by cases s <;> simp_all
          simpa [Term.orArgs_or, hpo, hqo, hro, hso, Multiset.insert_eq_cons] using heq
        have hbit0 : ∀ k, (σ.bit k).size = 0 := fun k => size_zero_of_leastSort_bit (σ.bit_sort k)
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have he1 := harg _ _ _ _ h1 (by simp) (by simp) (hbit0 0) (hbit0 1)
          have he2 := harg _ _ _ _ h2 (by simp) (by simp) (hbit0 0) (hbit0 2)
          have hm1 : σ.bit 0 ∈ ({.bvar b₀, .bvar b₁} : Multiset (BitCircuit β)) := by rw [he1]; simp
          have hm2 : σ.bit 0 ∈ ({.not (.bvar b₀), .not (.bvar b₁)} : Multiset (BitCircuit β)) := by
            rw [he2]; simp
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm1 hm2
          rcases hm1 with h1' | h1' <;> rcases hm2 with h2' | h2' <;>
            rw [h1'] at h2' <;> cases h2'
        · have he1 := harg _ _ _ _ h1 (by simp) (by simp) (hbit0 0) (hbit0 2)
          have he2 := harg _ _ _ _ h2 (by simp) (by simp) (hbit0 0) (hbit0 1)
          have hm1 : σ.bit 0 ∈ ({.bvar b₀, .bvar b₁} : Multiset (BitCircuit β)) := by rw [he1]; simp
          have hm2 : σ.bit 0 ∈ ({.not (.bvar b₀), .not (.bvar b₁)} : Multiset (BitCircuit β)) := by
            rw [he2]; simp
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm1 hm2
          rcases hm1 with h1' | h1' <;> rcases hm2 with h2' | h2' <;>
            rw [h1'] at h2' <;> cases h2'
      · simp at hx
      · simp at hx
      · simp at hx
      · simp at hx
      · simp at hx
  exact hno huv rfl


end Papers.arxiv_2507_21731

end
