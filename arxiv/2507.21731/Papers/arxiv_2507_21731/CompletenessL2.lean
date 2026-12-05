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

public import Papers.arxiv_2507_21731.CompletenessL0L1

import Mathlib.Data.Finset.Card
import Mathlib.Data.Multiset.Basic
import Mathlib.Tactic.Tauto

/-!
# Completeness of `(Σ, B₂, Δ₂)` for `L_2` (Theorem 3)

This module proves Theorem 3 of arXiv:2507.21731 (`main.tex:464-494`), establishing that
`(Σ, B₂, Δ₂)` is sound and complete for `L_2` via the normal-form characterization of
Table 6 (`IsNF2`) and semantic invariants (`IsEssentialVar`, `trueCount3`, `ForcesVal`).

## Main definitions

- `IsNF2`: canonical normal-form predicate matching Table 6 (`±⊤`, `±b_i`, `±(l₀ ∨ l₁)`,
  `±(l₀ ∨ l₁ ∨ l₂)`, `±(¬(l₀ ∨ l₁) ∨ l₂)`).

## Main results

- `isNF2_normal`, `reduce_L2`, `sep_NF2`: irreducibility, reduction, and semantic separation.
- `complete_L2`, `sound_and_complete_L2`: Theorem 3 (`main.tex:464-466`).
-/

public section

namespace Papers.arxiv_2507_21731

universe u

/-! ### Theorem 3: Completeness of `(Σ, B₂, Δ₂)` for `L_2` (`main.tex:464-494`) -/

/-- Normal forms for `E₂` (Table 6, `main.tex:469-482`): `IsNF1` plus `±(l₀ ∨ l₁ ∨ l₂)`
(2.1) and `±(¬(l₀ ∨ l₁) ∨ l₂)` (2.2) with pairwise distinct variables. -/
inductive IsNF2 {β : Type u} : BitCircuit β → Prop
  /-- Any `L_1` normal form (0.1, 0.2, 1.1). -/
  | nf1 {n : BitCircuit β} : IsNF1 n → IsNF2 n
  /-- Positive size-2 flat disjunction `(l₀ ∨ l₁) ∨ l₂` (2.1+). -/
  | or3 (l₀ l₁ l₂ : Lit β) (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var)
      (h12 : l₁.var ≠ l₂.var) : IsNF2 (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)
  /-- Negated size-2 flat disjunction `¬((l₀ ∨ l₁) ∨ l₂)` (2.1-). -/
  | notOr3 (l₀ l₁ l₂ : Lit β) (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var)
      (h12 : l₁.var ≠ l₂.var) : IsNF2 (.not (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm))
  /-- Positive mixed size-2 normal form `¬(l₀ ∨ l₁) ∨ l₂` (2.2+). -/
  | negOr2Or (l₀ l₁ l₂ : Lit β) (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var)
      (h12 : l₁.var ≠ l₂.var) : IsNF2 (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm)
  /-- Negated mixed size-2 normal form `¬(¬(l₀ ∨ l₁) ∨ l₂)` (2.2-). -/
  | notNegOr2Or (l₀ l₁ l₂ : Lit β) (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var)
      (h12 : l₁.var ≠ l₂.var) : IsNF2 (.not (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm))

/-- Helper: no `Δ₂` step applies to any term whose `orArgs` is a set of pairwise distinct-variable
literals. -/
private theorem not_step_Δ2_of_flat_lits {β : Type u} [DecidableEq β] {u v : BitCircuit β}
    (hargs : ∀ s ∈ u.orArgs, ∃ l : Lit β, s = l.toTerm)
    (huniq : ∀ l₁ l₂ : Lit β, l₁.toTerm ∈ u.orArgs → l₂.toTerm ∈ u.orArgs →
      l₁.var = l₂.var → l₁ = l₂ ∧ u.orArgs.count l₁.toTerm = 1)
    (hstep : Step Δ₂ u v) : False := by
  induction hstep with
  | rule heq σ =>
    rcases heq with (((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)))
    · -- DoubleNeg: top is `.not`
      simp only [ruleDoubleNeg_lhs, Subst.apply_not, Subst.apply_cvar] at hargs
      have hm : Term.not (Term.not (σ.circ 0)) ∈ (Term.not (Term.not (σ.circ 0))).orArgs := by
        simp
      obtain ⟨l, hl⟩ := hargs _ hm
      cases l <;> simp at hl
    · -- Annihilation: `.top` in `orArgs`
      simp only [ruleAnnihilation_lhs, Subst.apply_or, Subst.apply_cvar, Subst.apply_top] at hargs
      have hm : Term.top ∈ (Term.or (σ.circ 0) .top).orArgs := by simp
      obtain ⟨l, hl⟩ := hargs _ hm
      exact lit_toTerm_ne_top l hl.symm
    · -- Identity: `.not .top` in `orArgs`
      simp only [ruleIdentity_lhs, Subst.apply_or, Subst.apply_cvar, Subst.apply_not,
          Subst.apply_top] at hargs
      have hm : Term.not .top ∈ (Term.or (σ.circ 0) (.not .top)).orArgs := by simp
      obtain ⟨l, hl⟩ := hargs _ hm
      exact lit_toTerm_ne_not_top l hl.symm
    · -- Idem0: `b0 ∨ b0`
      simp only [ruleIdem0_lhs, Subst.apply_or, Subst.apply_bvar] at hargs huniq
      have hsub : (σ.bit 0).orArgs = {σ.bit 0} := by
        cases h0 : σ.bit 0 with
        | top | bvar _ | not _ => simp
        | cvar e => exact Empty.elim e
        | or _ _ =>
          have := σ.bit_sort 0; rw [h0] at this; simp at this
      have hm : σ.bit 0 ∈ (Term.or (σ.bit 0) (σ.bit 0)).orArgs := by simp [hsub]
      obtain ⟨l, hl⟩ := hargs _ hm
      have hcnt := (huniq l l (hl ▸ hm) (hl ▸ hm) rfl).2
      have h2 : 2 ≤ (Term.or (σ.bit 0) (σ.bit 0)).orArgs.count l.toTerm := by
        simp [hl]
      omega
    · -- Compl: `b0 ∨ ¬b0`
      simp only [ruleCompl_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hargs huniq
      have hsub : (σ.bit 0).orArgs = {σ.bit 0} := by
        cases h0 : σ.bit 0 with
        | top | bvar _ | not _ => simp
        | cvar e => exact Empty.elim e
        | or _ _ =>
          have := σ.bit_sort 0; rw [h0] at this; simp at this
      have hm1 : σ.bit 0 ∈ (Term.or (σ.bit 0) (.not (σ.bit 0))).orArgs := by simp [hsub]
      have hm2 : Term.not (σ.bit 0) ∈ (Term.or (σ.bit 0) (.not (σ.bit 0))).orArgs := by simp
      obtain ⟨l₁, hl₁⟩ := hargs _ hm1
      obtain ⟨l₂, hl₂⟩ := hargs _ hm2
      have hnot : l₂.toTerm = .not l₁.toTerm := hl₂.symm.trans (congrArg Term.not hl₁)
      have hv : l₁.var = l₂.var := by
        cases l₁ <;> cases l₂ <;> cases hnot; rfl
      have heql := (huniq l₁ l₂ (hl₁ ▸ hm1) (hl₂ ▸ hm2) hv).1
      rw [heql] at hnot
      cases l₂ <;> simp at hnot
    · simp only [ruleDistrCompl_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hargs
      obtain ⟨l, hl⟩ := hargs (.not (.or (σ.bit 0) (σ.bit 1))) (by simp)
      cases l <;> simp at hl
    · simp only [ruleAbsorption_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hargs
      obtain ⟨l, hl⟩ := hargs (.not (.or (σ.bit 0) (σ.bit 1))) (by simp)
      cases l <;> simp at hl
    · simp only [ruleAbsorptionDual_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar] at hargs
      obtain ⟨l, hl⟩ := hargs (.not (.or (.not (σ.bit 0)) (σ.bit 1))) (by simp)
      cases l <;> simp at hl
  | @not t₁ _ hsub _ =>
    obtain ⟨l, hl⟩ := hargs t₁.not (by simp)
    exact isNF0_normal (Set.empty_subset _) subset_rfl (.lit l)
      ⟨_, StepMod.of_step (hl ▸ hsub.not.mono (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair))⟩
  | orLeft hsub ih =>
    apply ih
    · intro s hs; exact hargs s (by simp [hs])
    · intro l₁ l₂ h1 h2 hv
      obtain ⟨heq, hcnt⟩ := huniq l₁ l₂ (by simp [h1]) (by simp [h2]) hv
      refine ⟨heq, ?_⟩
      simp only [Term.orArgs_or, Multiset.count_add] at hcnt
      have hpos : 1 ≤ Multiset.count l₁.toTerm _ := Multiset.count_pos.mpr h1
      omega
  | orRight hsub ih =>
    apply ih
    · intro s hs; exact hargs s (by simp [hs])
    · intro l₁ l₂ h1 h2 hv
      obtain ⟨heq, hcnt⟩ := huniq l₁ l₂ (by simp [h1]) (by simp [h2]) hv
      refine ⟨heq, ?_⟩
      simp only [Term.orArgs_or, Multiset.count_add] at hcnt
      have hpos : 1 ≤ Multiset.count l₁.toTerm _ := Multiset.count_pos.mpr h1
      omega

private theorem not_step_Δ2_of_negOr2Or {β : Type u} {l₀ l₁ l₂ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h12 : l₁.var ≠ l₂.var)
    {u v : BitCircuit β}
    (hB : CongrEquiv B₂ (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm) u)
    (hstep : Step Δ₂ u v) : False := by
  obtain ⟨u₁, u₂, rfl, hcases⟩ :=
    congrEquiv_B2_or_pair (fun _ _ h => by cases h) (lit_toTerm_ne_or l₂) hB
  -- Helper: any `Δ₂`-step at root of `u₁ ∨ u₂` is impossible when one side is `¬(a ∨ b)`
  -- (with `a, b` literals of vars `{l₀.var, l₁.var}`) and the other is `l₂.toTerm`.
  have hcheck : ∀ {a b : Lit β}, a.var ≠ b.var → a.var ≠ l₂.var → b.var ≠ l₂.var →
      ∀ {x y : BitCircuit β},
      ((x = .not (.or a.toTerm b.toTerm) ∧ y = l₂.toTerm) ∨
       (x = l₂.toTerm ∧ y = .not (.or a.toTerm b.toTerm))) →
      ∀ {s w : BitCircuit β}, Step Δ₂ s w → s = .or x y → False := by
    intro a b hab hal hbl x y hxy s w hs hseq
    cases hs with
    | not _ => cases hseq
    | orLeft hsub =>
      cases hseq
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isNF1_normal subset_rfl (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair) (.notOr2 a b hab)
          ⟨_, StepMod.of_step hsub⟩
      · exact isNF0_normal subset_rfl (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair) (.lit l₂)
          ⟨_, StepMod.of_step hsub⟩
    | orRight hsub =>
      cases hseq
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact isNF0_normal subset_rfl (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair) (.lit l₂)
          ⟨_, StepMod.of_step hsub⟩
      · exact isNF1_normal subset_rfl (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair) (.notOr2 a b hab)
          ⟨_, StepMod.of_step hsub⟩
    | rule heq σ =>
      rcases heq with (((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)))
      · simp only [ruleDoubleNeg_lhs, Subst.apply_not] at hseq; cases hseq
      · -- Annihilation: `y = .top`
        simp only [ruleAnnihilation_lhs, Subst.apply_or, Subst.apply_top, Term.or.injEq] at hseq
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact lit_toTerm_ne_top l₂ hseq.2.symm
        · cases hseq.2
      · -- Identity: `y = .not .top`
        simp only [ruleIdentity_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_top, Term.or.injEq
            ] at hseq
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact lit_toTerm_ne_not_top l₂ hseq.2.symm
        · cases hseq.2
      · -- Idem0: `x = σ.bit 0` (must be bit sort!)
        simp only [ruleIdem0_lhs, Subst.apply_or, Subst.apply_bvar, Term.or.injEq] at hseq
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := σ.bit_sort 0; rw [hseq.1] at this; simp at this
        · have := σ.bit_sort 0; rw [hseq.2] at this; simp at this
      · -- Compl: `x = σ.bit 0` and `y = .not (σ.bit 0)` (both bit sort!)
        simp only [ruleCompl_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar, Term.or.injEq
            ] at hseq
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have := σ.bit_sort 0; rw [hseq.1] at this; simp at this
        · have := σ.bit_sort 0
          have h2 : (Term.not (σ.bit 0)).leastSort = .bit := by simpa using this
          rw [hseq.2] at h2; simp at h2
      · -- DistrCompl: `x = ¬(b0 ∨ b1)`, `y = b0`
        simp only [ruleDistrCompl_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar,
            Term.or.injEq] at hseq
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1 := hseq.1; simp only [Term.not.injEq, Term.or.injEq] at h1
          have hlit : a.toTerm = l₂.toTerm := h1.1.symm.trans hseq.2
          exact hal (congrArg Lit.var (Lit.toTerm_injective hlit))
        · cases l₂ <;> simp at hseq
      · -- Absorption: `x = ¬(b0 ∨ b1)`, `y = ¬b0`
        simp only [ruleAbsorption_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar,
            Term.or.injEq] at hseq
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1 := hseq.1; simp only [Term.not.injEq, Term.or.injEq] at h1
          have hlit : l₂.toTerm = .not a.toTerm := hseq.2.symm.trans (congrArg Term.not h1.1)
          exact lit_toTerm_ne_not_lit_of_var_ne hal.symm hlit
        · cases l₂ <;> simp at hseq
      · -- Absorption dual: `x = ¬(¬b0 ∨ b1)`, `y = b0`
        simp only [ruleAbsorptionDual_lhs, Subst.apply_or, Subst.apply_not, Subst.apply_bvar,
            Term.or.injEq] at hseq
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h1 := hseq.1; simp only [Term.not.injEq, Term.or.injEq] at h1
          have hlit : a.toTerm = .not l₂.toTerm := h1.1.symm.trans (congrArg Term.not hseq.2)
          exact lit_toTerm_ne_not_lit_of_var_ne hal hlit
        · cases l₂ <;> simp at hseq
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hu2 : u₂ = l₂.toTerm := (congrEquiv_B2_eq_of_size_zero h2 l₂.size_toTerm).symm
    obtain ⟨w, rfl, hw⟩ := congrEquiv_B2_not_left h1
    obtain ⟨p, q, rfl, hpq⟩ :=
      congrEquiv_B2_or_pair (lit_toTerm_ne_or l₀) (lit_toTerm_ne_or l₁) hw
    rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [← congrEquiv_B2_eq_of_size_zero hp l₀.size_toTerm,
        ← congrEquiv_B2_eq_of_size_zero hq l₁.size_toTerm, hu2] at hstep
      exact hcheck h01 h02 h12 (Or.inl ⟨rfl, rfl⟩) hstep rfl
    · rw [← congrEquiv_B2_eq_of_size_zero hq l₁.size_toTerm,
        ← congrEquiv_B2_eq_of_size_zero hp l₀.size_toTerm, hu2] at hstep
      exact hcheck h01.symm h12 h02 (Or.inl ⟨rfl, rfl⟩) hstep rfl
  · have hu1 : u₁ = l₂.toTerm := (congrEquiv_B2_eq_of_size_zero h2 l₂.size_toTerm).symm
    obtain ⟨w, rfl, hw⟩ := congrEquiv_B2_not_left h1
    obtain ⟨p, q, rfl, hpq⟩ :=
      congrEquiv_B2_or_pair (lit_toTerm_ne_or l₀) (lit_toTerm_ne_or l₁) hw
    rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [← congrEquiv_B2_eq_of_size_zero hp l₀.size_toTerm,
        ← congrEquiv_B2_eq_of_size_zero hq l₁.size_toTerm, hu1] at hstep
      exact hcheck h01 h02 h12 (Or.inr ⟨rfl, rfl⟩) hstep rfl
    · rw [← congrEquiv_B2_eq_of_size_zero hq l₁.size_toTerm,
        ← congrEquiv_B2_eq_of_size_zero hp l₀.size_toTerm, hu1] at hstep
      exact hcheck h01.symm h12 h02 (Or.inr ⟨rfl, rfl⟩) hstep rfl

private theorem not_step_Δ2_of_or3 {β : Type u} {l₀ l₁ l₂ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h12 : l₁.var ≠ l₂.var)
    {u v : BitCircuit β}
    (hnu : CongrEquiv B₂ (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm) u)
    (huv : Step Δ₂ u v) : False := by
  classical
  have harg0 : (Term.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm).orArgs =
      {l₀.toTerm, l₁.toTerm, l₂.toTerm} := by
    simp [Multiset.insert_eq_cons]
  have h0 : ∀ s ∈ (Term.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm).orArgs, s.size = 0 := by
    intro s hs
    rw [harg0] at hs
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> simp
  have hargsEq := congrEquiv_B2_orArgs_eq_of_size_zero hnu h0
  have harg : u.orArgs = {l₀.toTerm, l₁.toTerm, l₂.toTerm} := by
    rw [← hargsEq, harg0]
  refine not_step_Δ2_of_flat_lits ?_ ?_ huv
  · intro s hs; rw [harg] at hs
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact ⟨l₀, rfl⟩
    · exact ⟨l₁, rfl⟩
    · exact ⟨l₂, rfl⟩
  · intro a b ha hb hv
    rw [harg] at ha hb ⊢
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha hb
    have hne01 : l₀.toTerm ≠ l₁.toTerm := fun h => h01 (congrArg Lit.var (Lit.toTerm_injective h))
    have hne02 : l₀.toTerm ≠ l₂.toTerm := fun h => h02 (congrArg Lit.var (Lit.toTerm_injective h))
    have hne12 : l₁.toTerm ≠ l₂.toTerm := fun h => h12 (congrArg Lit.var (Lit.toTerm_injective h))
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      have := Lit.toTerm_injective ha <;> have := Lit.toTerm_injective hb <;> subst_vars
    all_goals
      first
      | exact (h01 hv).elim
      | exact (h01.symm hv).elim
      | exact (h02 hv).elim
      | exact (h02.symm hv).elim
      | exact (h12 hv).elim
      | exact (h12.symm hv).elim
      | exact ⟨rfl, by simp [Multiset.insert_eq_cons, hne01, hne02, hne12,
          hne01.symm, hne02.symm, hne12.symm]⟩

/-- Every `IsNF2` circuit is a normal form of `(Σ, B₂, Δ₂)`. -/
theorem isNF2_normal {β : Type u} {n : BitCircuit β} (hn : IsNF2 n) :
    Relation.Normal (StepMod B₂ Δ₂) n := by
  intro ⟨t', hstep⟩
  rcases (StepMod.exists_iff.mp hstep) with ⟨u, v, hnu, huv, _⟩
  cases hn with
  | nf1 h1 => exact isNF1_normal subset_rfl (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair) h1 ⟨t', hstep⟩
  | or3 l₀ l₁ l₂ h01 h02 h12 =>
    exact not_step_Δ2_of_or3 h01 h02 h12 hnu huv
  | notOr3 l₀ l₁ l₂ h01 h02 h12 =>
    obtain ⟨w, rfl, hw⟩ := congrEquiv_B2_not_left hnu
    have hno : ∀ {s z : BitCircuit β}, Step Δ₂ s z → s = .not w → False := by
      intro s z hs hseq
      cases hs with
      | orLeft _ | orRight _ => cases hseq
      | not hsub =>
        cases hseq
        exact not_step_Δ2_of_or3 h01 h02 h12 hw hsub
      | rule heq σ =>
        rcases heq with (((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)))
        · simp only [ruleDoubleNeg_lhs, Subst.apply_not, Term.not.injEq] at hseq
          have hrel := congrEquiv_B2_orArgs_rel hw
          have hc := multiset_rel_card_eq hrel
          rw [← hseq] at hc
          have harg0 : (Term.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm).orArgs =
              {l₀.toTerm, l₁.toTerm, l₂.toTerm} := by
            simp [Multiset.insert_eq_cons]
          rw [harg0] at hc; simp at hc
        all_goals
          simp at hseq
    exact hno huv rfl
  | negOr2Or l₀ l₁ l₂ h01 h02 h12 =>
    exact not_step_Δ2_of_negOr2Or h01 h02 h12 hnu huv
  | notNegOr2Or l₀ l₁ l₂ h01 h02 h12 =>
    obtain ⟨w, rfl, hw⟩ := congrEquiv_B2_not_left hnu
    have hno : ∀ {s z : BitCircuit β}, Step Δ₂ s z → s = .not w → False := by
      intro s z hs hseq
      cases hs with
      | orLeft _ | orRight _ => cases hseq
      | not hsub =>
        cases hseq
        exact not_step_Δ2_of_negOr2Or h01 h02 h12 hw hsub
      | rule heq σ =>
        rcases heq with (((rfl | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)))
        · simp only [ruleDoubleNeg_lhs, Subst.apply_not, Term.not.injEq] at hseq
          obtain ⟨u₁, u₂, hu, _⟩ :=
            congrEquiv_B2_or_pair (fun _ _ h => by cases h) (lit_toTerm_ne_or l₂) hw
          rw [← hseq] at hu; cases hu
        all_goals
          simp at hseq
    exact hno huv rfl

/-- Helper: negating an `IsNF2` circuit reduces under `(B₀, Δ₀)` to an `IsNF2` circuit. -/
theorem reduce_not_nf2 {β : Type u} {n : BitCircuit β} (hn : IsNF2 n) :
    ∃ m : BitCircuit β, IsNF2 m ∧ StepModStar B₀ Δ₀ (.not n) m := by
  cases hn with
  | nf1 h1 =>
    obtain ⟨m, hm, hred⟩ := reduce_not_nf1 h1
    exact ⟨m, .nf1 hm, hred⟩
  | or3 l₀ l₁ l₂ h01 h02 h12 => exact ⟨_, .notOr3 l₀ l₁ l₂ h01 h02 h12, .refl⟩
  | notOr3 l₀ l₁ l₂ h01 h02 h12 =>
    exact ⟨_, .or3 l₀ l₁ l₂ h01 h02 h12, .single (stepMod_doubleNeg rfl _)⟩
  | negOr2Or l₀ l₁ l₂ h01 h02 h12 => exact ⟨_, .notNegOr2Or l₀ l₁ l₂ h01 h02 h12, .refl⟩
  | notNegOr2Or l₀ l₁ l₂ h01 h02 h12 =>
    exact ⟨_, .negOr2Or l₀ l₁ l₂ h01 h02 h12, .single (stepMod_doubleNeg rfl _)⟩

/-- Helper: reduce `c₀ ∨ c₁` where `c₀` is `IsNF1` and `c₁` is `IsNF0` to an `IsNF2` normal form
under `(B₂, Δ₂)`. -/
theorem reduce_or_nf1_nf0 {β : Type u} {c₀ c₁ : BitCircuit β} (h0 : IsNF1 c₀) (h1 : IsNF0 c₁) :
    ∃ n : BitCircuit β, IsNF2 n ∧ StepModStar B₂ Δ₂ (.or c₀ c₁) n := by
  have hComm : eqComm ∈ B₂ := Or.inl rfl
  have hAssoc : eqAssoc ∈ B₂ := Or.inr rfl
  have hDN : ruleDoubleNeg ∈ Δ₂ := Δ1_subset_Δ2 (Or.inl rfl)
  have hAnn : ruleAnnihilation ∈ Δ₂ := Δ1_subset_Δ2 (Or.inr (Or.inl rfl))
  have hId : ruleIdentity ∈ Δ₂ := Δ1_subset_Δ2 (Or.inr (Or.inr (Or.inl rfl)))
  have hDC : ruleDistrCompl ∈ Δ₂ := Or.inr (Or.inl rfl)
  have hAbs : ruleAbsorption ∈ Δ₂ := Or.inr (Or.inr (Or.inl rfl))
  have hAbsD : ruleAbsorptionDual ∈ Δ₂ := Or.inr (Or.inr (Or.inr rfl))
  cases h0 with
  | nf0 ha =>
    obtain ⟨n, hn, hred⟩ := reduce_or_nf0 ha h1
    exact ⟨n, .nf1 hn, hred.mono B1_subset_B2 Δ1_subset_Δ2⟩
  | or2 l₀ l₁ h01 =>
    cases h1 with
    | top => exact ⟨.top, .nf1 (.nf0 .top), .single (stepMod_annihil_right hAnn _)⟩
    | notTop =>
      exact ⟨.or l₀.toTerm l₁.toTerm, .nf1 (.or2 l₀ l₁ h01), .single (stepMod_ident_right hId _)⟩
    | lit l₂ =>
      by_cases h02 : l₀.var = l₂.var
      · have hm0 : ∃ n₀ : BitCircuit β, IsNF0 n₀ ∧
            StepModStar B₁ Δ₁ (.or l₀.toTerm l₂.toTerm) n₀ := by
          rcases Lit.eq_or_eq_flip_of_var_eq h02 with rfl | rfl
          · exact ⟨l₀.toTerm, .lit l₀,
              .single (stepMod_idem0 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) l₀.leastSort_toTerm)⟩
          · exact ⟨.top, .top, by
              have := stepStar_lit_or_flip (B := B₁) (R := Δ₁) rfl
                (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) l₂.flip
              simpa using this⟩
        obtain ⟨n₀, hn₀, hred0⟩ := hm0
        obtain ⟨res, hres, hredres⟩ := reduce_or_nf0 hn₀ (.lit l₁)
        have hstep1 : StepModStar B₂ Δ₂ (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)
            (.or n₀ l₁.toTerm) := by
          have hred0' : StepModStar B₂ Δ₂ (.or (.or l₀.toTerm l₂.toTerm) l₁.toTerm)
              (.or n₀ l₁.toTerm) := (hred0.mono B1_subset_B2 Δ1_subset_Δ2).orLeft
          rcases Relation.ReflTransGen.cases_head hred0' with h | ⟨z, hz, hrest⟩
          · exfalso; have hsz := congrArg Term.size h
            have h0sz : n₀.size = 0 := by cases hn₀ <;> simp
            simp [h0sz] at hsz
          · exact Relation.ReflTransGen.head
              (StepMod.of_congrEquiv_left (congr_or_right_comm _ _ _) hz) hrest
        exact ⟨res, .nf1 hres, hstep1.trans (hredres.mono B1_subset_B2 Δ1_subset_Δ2)⟩
      · by_cases h12 : l₁.var = l₂.var
        · have hm0 : ∃ n₀ : BitCircuit β, IsNF0 n₀ ∧
              StepModStar B₁ Δ₁ (.or l₁.toTerm l₂.toTerm) n₀ := by
            rcases Lit.eq_or_eq_flip_of_var_eq h12 with rfl | rfl
            · exact ⟨l₁.toTerm, .lit l₁,
                .single (stepMod_idem0 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) l₁.leastSort_toTerm)⟩
            · exact ⟨.top, .top, by
                have := stepStar_lit_or_flip (B := B₁) (R := Δ₁) rfl
                  (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) l₂.flip
                simpa using this⟩
          obtain ⟨n₀, hn₀, hred0⟩ := hm0
          obtain ⟨res, hres, hredres⟩ := reduce_or_nf0 (.lit l₀) hn₀
          have hstep1 : StepModStar B₂ Δ₂ (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)
              (.or l₀.toTerm n₀) := by
            have hred0' : StepModStar B₂ Δ₂ (.or l₀.toTerm (.or l₁.toTerm l₂.toTerm))
                (.or l₀.toTerm n₀) := (hred0.mono B1_subset_B2 Δ1_subset_Δ2).orRight
            rcases Relation.ReflTransGen.cases_head hred0' with h | ⟨z, hz, hrest⟩
            · exfalso; have hsz := congrArg Term.size h
              have h0sz : n₀.size = 0 := by cases hn₀ <;> simp
              simp [h0sz] at hsz
            · exact Relation.ReflTransGen.head
                (StepMod.of_congrEquiv_left (congr_assoc hAssoc _ _ _) hz) hrest
          exact ⟨res, .nf1 hres, hstep1.trans (hredres.mono B1_subset_B2 Δ1_subset_Δ2)⟩
        · exact ⟨_, .or3 l₀ l₁ l₂ h01 h02 h12, .refl⟩
  | notOr2 l₀ l₁ h01 =>
    cases h1 with
    | top => exact ⟨.top, .nf1 (.nf0 .top), .single (stepMod_annihil_right hAnn _)⟩
    | notTop =>
      exact ⟨.not (.or l₀.toTerm l₁.toTerm), .nf1 (.notOr2 l₀ l₁ h01),
        .single (stepMod_ident_right hId _)⟩
    | lit l₂ =>
      by_cases h02 : l₀.var = l₂.var
      · rcases Lit.eq_or_eq_flip_of_var_eq h02 with rfl | hflip
        · exact ⟨.or l₀.toTerm l₁.flip.toTerm,
            .nf1 (.or2 l₀ l₁.flip (by simpa using h01)),
            stepStar_not_or_lit_eq hDN hDC l₀ l₁⟩
        · have hl2 : l₂ = l₀.flip := by rw [hflip, Lit.flip_flip]
          rw [hl2]
          exact ⟨l₀.flip.toTerm, .nf1 (.nf0 (.lit l₀.flip)),
            stepStar_not_or_lit_flip hAbs hAbsD l₀ l₁⟩
      · by_cases h12 : l₁.var = l₂.var
        · have hsw : CongrEquiv B₂ (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm)
              (.or (.not (.or l₁.toTerm l₀.toTerm)) l₂.toTerm) :=
            ((congr_comm hComm _ _).not).or (.refl _)
          rcases Lit.eq_or_eq_flip_of_var_eq h12 with rfl | hflip
          · have hst := stepStar_not_or_lit_eq (B := B₂) (R := Δ₂) hDN hDC l₁ l₀
            rcases Relation.ReflTransGen.cases_head hst with h | ⟨z, hz, hrest⟩
            · exfalso; have hsz := congrArg Term.size h; simp at hsz
            · exact ⟨.or l₁.toTerm l₀.flip.toTerm,
                .nf1 (.or2 l₁ l₀.flip (by simpa using h01.symm)),
                Relation.ReflTransGen.head (StepMod.of_congrEquiv_left hsw hz) hrest⟩
          · have hl2 : l₂ = l₁.flip := by rw [hflip, Lit.flip_flip]
            rw [hl2]
            have hst := stepStar_not_or_lit_flip (B := B₂) (R := Δ₂) hAbs hAbsD l₁ l₀
            rcases Relation.ReflTransGen.cases_head hst with h | ⟨z, hz, hrest⟩
            · exfalso; have hsz := congrArg Term.size h; simp at hsz
            · exact ⟨l₁.flip.toTerm, .nf1 (.nf0 (.lit l₁.flip)),
                Relation.ReflTransGen.head (StepMod.of_congrEquiv_left
                  (((congr_comm hComm _ _).not).or (.refl _)) hz) hrest⟩
        · exact ⟨_, .negOr2Or l₀ l₁ l₂ h01 h02 h12, .refl⟩

/-- Helper: combine a `B₂`-equivalence with a `StepModStar B₂ Δ₂` into a normal form
`B₂`-equivalent to an `IsNF2` representative. -/
theorem stepModStar_of_congrEquiv_nf2 {β : Type u} {t u m : BitCircuit β}
    (hB : CongrEquiv B₂ t u) (hred : StepModStar B₂ Δ₂ u m) (hm : IsNF2 m) :
    ∃ n m' : BitCircuit β, StepModStar B₂ Δ₂ t n ∧ Relation.Normal (StepMod B₂ Δ₂) n ∧
      CongrEquiv B₂ n m' ∧ IsNF2 m' := by
  rcases Relation.ReflTransGen.cases_head hred with rfl | ⟨z, hz, hrest⟩
  · exact ⟨t, u, .refl, StepMod.normal_of_congrEquiv hB.symm (isNF2_normal hm), hB, hm⟩
  · exact ⟨m, m, Relation.ReflTransGen.head (StepMod.of_congrEquiv_left hB hz) hrest,
      isNF2_normal hm, .refl m, hm⟩

/-- Every circuit of size `≤ 2` rewrites under `(Σ, B₂, Δ₂)` to a normal form `B₂`-equivalent
to an `IsNF2` representative. -/
theorem reduce_L2 {β : Type u} {c : BitCircuit β} (hc : c ∈ Lang 2) :
    ∃ n m : BitCircuit β, StepModStar B₂ Δ₂ c n ∧ Relation.Normal (StepMod B₂ Δ₂) n ∧
      CongrEquiv B₂ n m ∧ IsNF2 m := by
  rw [mem_lang_iff] at hc
  induction c with
  | top => exact ⟨.top, .top, .refl, isNF2_normal (.nf1 (.nf0 .top)), .refl _, .nf1 (.nf0 .top)⟩
  | bvar b =>
    exact ⟨(Lit.pos b).toTerm, (Lit.pos b).toTerm, .refl,
      isNF2_normal (.nf1 (.nf0 (.lit (.pos b)))), .refl _, .nf1 (.nf0 (.lit (.pos b)))⟩
  | cvar e => exact Empty.elim e
  | not t ih =>
    simp only [Term.size_not] at hc
    obtain ⟨nt, mt, hredt, _, hBt, hmt⟩ := ih hc
    obtain ⟨m', hm', hnot⟩ := reduce_not_nf2 hmt
    obtain ⟨n', m'', hred2, hn', hB2, hm''⟩ :=
      stepModStar_of_congrEquiv_nf2 hBt.not
        (hnot.mono (Set.empty_subset _) (Δ0_subset_Δ1.trans Δ1_subset_Δ2)) hm'
    exact ⟨n', m'', hredt.not.trans hred2, hn', hB2, hm''⟩
  | or a b _ _ =>
    simp only [Term.size_or] at hc
    by_cases ha : a.size ≤ 1 ∧ b.size = 0
    · obtain ⟨na, hna, hreda⟩ := reduce_L1 (c := a) (by rw [mem_lang_iff]; exact ha.1)
      obtain ⟨nb, hnb, hredb⟩ := reduce_L0 (c := b) (by rw [mem_lang_iff]; omega)
      obtain ⟨m, hm, hredm⟩ := reduce_or_nf1_nf0 hna hnb
      exact ⟨m, m,
        ((hreda.mono B1_subset_B2 Δ1_subset_Δ2).or
          (hredb.mono (Set.empty_subset _) (Δ0_subset_Δ1.trans Δ1_subset_Δ2))).trans hredm,
        isNF2_normal hm, .refl m, hm⟩
    · have hb : b.size ≤ 1 ∧ a.size = 0 := by omega
      obtain ⟨na, hna, hreda⟩ := reduce_L0 (c := a) (by rw [mem_lang_iff]; omega)
      obtain ⟨nb, hnb, hredb⟩ := reduce_L1 (c := b) (by rw [mem_lang_iff]; exact hb.1)
      obtain ⟨m, hm, hredm⟩ := reduce_or_nf1_nf0 hnb hna
      obtain ⟨n', m', hred2, hn', hB2, hm'⟩ :=
        stepModStar_of_congrEquiv_nf2 (congr_comm (Or.inl rfl) na nb) hredm hm
      exact ⟨n', m',
        ((hreda.mono (Set.empty_subset _) (Δ0_subset_Δ1.trans Δ1_subset_Δ2)).or
          (hredb.mono B1_subset_B2 Δ1_subset_Δ2)).trans hred2,
        hn', hB2, hm'⟩

/-- Essential variables of 3-variable `IsNF2` normal forms are `{l₀.var, l₁.var, l₂.var}`. -/
theorem isEssentialVar_or3_iff {β : Type u} {l₀ l₁ l₂ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h12 : l₁.var ≠ l₂.var) (v : β) :
    IsEssentialVar (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm) v ↔
      v = l₀.var ∨ v = l₁.var ∨ v = l₂.var := by
  classical
  constructor
  · intro hv
    have hm := mem_bvars_of_isEssentialVar hv
    cases l₀ <;> cases l₁ <;> cases l₂ <;> simp at hm <;> tauto
  · rintro (rfl | rfl | rfl)
    · refine IsEssentialVar.intro (assign3 l₀.var l₁.var l₂.var l₀.pol (!l₁.pol) (!l₂.pol)) ?_
      rw [flip_assign3_first]
      simp only [Term.eval_or, Lit.eval_toTerm, Lit.eval_assign3_first,
        l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm]
      cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide
    · refine IsEssentialVar.intro (assign3 l₀.var l₁.var l₂.var (!l₀.pol) l₁.pol (!l₂.pol)) ?_
      rw [flip_assign3_second h01.symm]
      simp only [Term.eval_or, Lit.eval_toTerm, Lit.eval_assign3_first,
        l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm]
      cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide
    · refine IsEssentialVar.intro (assign3 l₀.var l₁.var l₂.var (!l₀.pol) (!l₁.pol) l₂.pol) ?_
      rw [flip_assign3_third h02.symm h12.symm]
      simp only [Term.eval_or, Lit.eval_toTerm, Lit.eval_assign3_first,
        l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm]
      cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide

/-- Essential variables of `¬(l₀ ∨ l₁) ∨ l₂` are `{l₀.var, l₁.var, l₂.var}`. -/
theorem isEssentialVar_negOr2Or_iff {β : Type u} {l₀ l₁ l₂ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h12 : l₁.var ≠ l₂.var) (v : β) :
    IsEssentialVar (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm) v ↔
      v = l₀.var ∨ v = l₁.var ∨ v = l₂.var := by
  classical
  constructor
  · intro hv
    have hm := mem_bvars_of_isEssentialVar hv
    cases l₀ <;> cases l₁ <;> cases l₂ <;> simp at hm <;> tauto
  · rintro (rfl | rfl | rfl)
    · refine IsEssentialVar.intro (assign3 l₀.var l₁.var l₂.var l₀.pol (!l₁.pol) (!l₂.pol)) ?_
      rw [flip_assign3_first]
      simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_assign3_first,
        l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm]
      cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide
    · refine IsEssentialVar.intro (assign3 l₀.var l₁.var l₂.var (!l₀.pol) l₁.pol (!l₂.pol)) ?_
      rw [flip_assign3_second h01.symm]
      simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_assign3_first,
        l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm]
      cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide
    · refine IsEssentialVar.intro (assign3 l₀.var l₁.var l₂.var l₀.pol l₁.pol l₂.pol) ?_
      rw [flip_assign3_third h02.symm h12.symm]
      simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_assign3_first,
        l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm]
      cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide

/-- `trueCount3` of `(l₀ ∨ l₁) ∨ l₂` is `7`. -/
theorem trueCount3_or3 {β : Type u} {l₀ l₁ l₂ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h12 : l₁.var ≠ l₂.var) :
    trueCount3 (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm) l₀.var l₁.var l₂.var = 7 := by
  rw [trueCount3_eq_of_fun _ _ _ _
    (fun x y z =>
      ((if l₀.pol then x else !x) || (if l₁.pol then y else !y)) || (if l₂.pol then z else !z))
    (fun x y z => by
      simp only [Term.eval_or, Lit.eval_toTerm, Lit.eval_assign3_first,
        l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm])]
  cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide

/-- `trueCount3` of `¬((l₀ ∨ l₁) ∨ l₂)` is `1`. -/
theorem trueCount3_notOr3 {β : Type u} {l₀ l₁ l₂ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h12 : l₁.var ≠ l₂.var) :
    trueCount3 (.not (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)) l₀.var l₁.var l₂.var = 1 := by
  rw [trueCount3_eq_of_fun _ _ _ _
    (fun x y z =>
      !(((if l₀.pol then x else !x) || (if l₁.pol then y else !y)) || (if l₂.pol then z else !z)))
    (fun x y z => by
      simp only [Term.eval_not, Term.eval_or, Lit.eval_toTerm, Lit.eval_assign3_first,
        l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm])]
  cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide

/-- `trueCount3` of `¬(l₀ ∨ l₁) ∨ l₂` is `5`. -/
theorem trueCount3_negOr2Or {β : Type u} {l₀ l₁ l₂ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h12 : l₁.var ≠ l₂.var) :
    trueCount3 (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm) l₀.var l₁.var l₂.var = 5 := by
  rw [trueCount3_eq_of_fun _ _ _ _
    (fun x y z =>
      !((if l₀.pol then x else !x) || (if l₁.pol then y else !y)) || (if l₂.pol then z else !z))
    (fun x y z => by
      simp only [Term.eval_not, Term.eval_or, Lit.eval_toTerm, Lit.eval_assign3_first,
        l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm])]
  cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide

/-- `trueCount3` of `¬(¬(l₀ ∨ l₁) ∨ l₂)` is `3`. -/
theorem trueCount3_notNegOr2Or {β : Type u} {l₀ l₁ l₂ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h12 : l₁.var ≠ l₂.var) :
    trueCount3 (.not (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm))
      l₀.var l₁.var l₂.var = 3 := by
  rw [trueCount3_eq_of_fun _ _ _ _
    (fun x y z =>
      !(!((if l₀.pol then x else !x) || (if l₁.pol then y else !y)) || (if l₂.pol then z else !z)))
    (fun x y z => by
      simp only [Term.eval_not, Term.eval_or, Lit.eval_toTerm, Lit.eval_assign3_first,
        l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm])]
  cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide

/-- An `IsNF1` circuit has at most 2 essential variables, so it cannot be logically equivalent
to any circuit with 3 distinct essential variables. -/
theorem not_logEquiv_nf1_of_three_ess {β : Type u} {n c : BitCircuit β} (hn : IsNF1 n)
    {v₀ v₁ v₂ : β} (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h12 : v₁ ≠ v₂)
    (he0 : IsEssentialVar c v₀) (he1 : IsEssentialVar c v₁) (he2 : IsEssentialVar c v₂) :
    ¬ LogEquiv n c := by
  classical
  intro hlog
  have hm0 := mem_bvars_of_isEssentialVar ((isEssentialVar_congr hlog v₀).mpr he0)
  have hm1 := mem_bvars_of_isEssentialVar ((isEssentialVar_congr hlog v₁).mpr he1)
  have hm2 := mem_bvars_of_isEssentialVar ((isEssentialVar_congr hlog v₂).mpr he2)
  have hcard : 3 ≤ n.bvars.card := by
    have hsub : ({v₀, v₁, v₂} : Finset β) ⊆ n.bvars := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    calc 3 = ({v₀, v₁, v₂} : Finset β).card := by
          simp [Finset.card_insert_of_notMem, h01, h02, h12]
      _ ≤ n.bvars.card := Finset.card_le_card hsub
  have hle2 : n.bvars.card ≤ 2 := by
    have hsz : n.size ≤ 1 := by
      cases hn with
      | nf0 h0 => cases h0 <;> simp
      | or2 _ _ _ | notOr2 _ _ _ => simp
    have := Term.card_bvars_le_size_add_one n
    omega
  omega

/-- Two logically equivalent 3-literal disjunctions `(l₀ ∨ l₁) ∨ l₂` and `(m₀ ∨ m₁) ∨ m₂`
are `B₂`-equivalent. -/
theorem congr_B2_of_logEquiv_or3 {β : Type u} {l₀ l₁ l₂ m₀ m₁ m₂ : Lit β}
    (hl01 : l₀.var ≠ l₁.var) (hl02 : l₀.var ≠ l₂.var) (hl12 : l₁.var ≠ l₂.var)
    (hm01 : m₀.var ≠ m₁.var) (hm02 : m₀.var ≠ m₂.var) (hm12 : m₁.var ≠ m₂.var)
    (hlog : LogEquiv (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)
      (.or (.or m₀.toTerm m₁.toTerm) m₂.toTerm)) :
    CongrEquiv B₂ (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)
      (.or (.or m₀.toTerm m₁.toTerm) m₂.toTerm) := by
  classical
  have hvar : ∀ m : Lit β, IsEssentialVar (.or (.or m₀.toTerm m₁.toTerm) m₂.toTerm) m.var →
      m.var = l₀.var ∨ m.var = l₁.var ∨ m.var = l₂.var := fun m hm =>
    (isEssentialVar_or3_iff hl01 hl02 hl12 m.var).mp ((isEssentialVar_congr hlog m.var).mpr hm)
  have hv0 := hvar m₀ ((isEssentialVar_or3_iff hm01 hm02 hm12 m₀.var).mpr (Or.inl rfl))
  have hv1 := hvar m₁ ((isEssentialVar_or3_iff hm01 hm02 hm12 m₁.var).mpr (Or.inr (Or.inl rfl)))
  have hv2 := hvar m₂ ((isEssentialVar_or3_iff hm01 hm02 hm12 m₂.var).mpr (Or.inr (Or.inr rfl)))
  -- Unique falsifying valuation on `{l₀.var, l₁.var, l₂.var}` fixes every literal!
  let V := assign3 l₀.var l₁.var l₂.var (!l₀.pol) (!l₁.pol) (!l₂.pol)
  have hVl : (Term.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm).eval V = false := by
    simp only [V, Term.eval_or, Lit.eval_toTerm, Lit.eval_assign3_first,
      l₁.eval_assign3_second hl01.symm, l₂.eval_assign3_third hl02.symm hl12.symm]
    cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> decide
  have hVm : (Term.or (.or m₀.toTerm m₁.toTerm) m₂.toTerm).eval V = false :=
    (hlog.eval_eq V).symm.trans hVl
  simp only [Term.eval_or, Lit.eval_toTerm, Bool.or_eq_false_iff, Lit.eval_eq_false_iff] at hVm
  have hpol : ∀ m : Lit β, V m.var = !m.pol →
      (m.var = l₀.var → m = l₀) ∧ (m.var = l₁.var → m = l₁) ∧ (m.var = l₂.var → m = l₂) := by
    intro m hmv
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [h] at hmv
      have hp : m.pol = l₀.pol := by
        simp only [V, assign3_first] at hmv; exact Bool.not_inj hmv.symm
      exact (Lit.eq_iff m l₀).mpr ⟨h, hp⟩
    · rw [h] at hmv
      have hp : m.pol = l₁.pol := by
        simp only [V, assign3_second hl01.symm] at hmv; exact Bool.not_inj hmv.symm
      exact (Lit.eq_iff m l₁).mpr ⟨h, hp⟩
    · rw [h] at hmv
      have hp : m.pol = l₂.pol := by
        simp only [V, assign3_third hl02.symm hl12.symm] at hmv; exact Bool.not_inj hmv.symm
      exact (Lit.eq_iff m l₂).mpr ⟨h, hp⟩
  have hp0 := hpol m₀ hVm.1.1
  have hp1 := hpol m₁ hVm.1.2
  have hp2 := hpol m₂ hVm.2
  refine congr_or3_perm ?_
  rcases hv0 with hv0 | hv0 | hv0 <;>
  rcases hv1 with hv1 | hv1 | hv1 <;>
  rcases hv2 with hv2 | hv2 | hv2
  all_goals
    first
    | exact (hm01 (hv0.trans hv1.symm)).elim
    | exact (hm02 (hv0.trans hv2.symm)).elim
    | exact (hm12 (hv1.trans hv2.symm)).elim
    | ((try rw [hp0.1 hv0]); (try rw [hp0.2.1 hv0]); (try rw [hp0.2.2 hv0]);
       (try rw [hp1.1 hv1]); (try rw [hp1.2.1 hv1]); (try rw [hp1.2.2 hv1]);
       (try rw [hp2.1 hv2]); (try rw [hp2.2.1 hv2]); (try rw [hp2.2.2 hv2]))
  all_goals (simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl)

/-- In `¬(l₀ ∨ l₁) ∨ l₂`, `l₂` is the unique literal forcing `true`. -/
theorem forcesVal_negOr2Or_iff {β : Type u} {l₀ l₁ l₂ l : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h12 : l₁.var ≠ l₂.var) :
    ForcesVal (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm) l true ↔ l = l₂ := by
  classical
  constructor
  · intro hf
    by_cases hvar : l.var = l₂.var
    · rcases Lit.eq_or_eq_flip_of_var_eq hvar with rfl | hfl
      · rfl
      · exfalso
        have hfl' : l = l₂.flip := hfl
        subst hfl'
        have hV := hf.apply (assign3 l₀.var l₁.var l₂.var l₀.pol l₁.pol (!l₂.pol)) (by
          simp only [Lit.eval_flip, l₂.eval_assign3_third h02.symm h12.symm]
          cases l₂.pol <;> decide)
        simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_assign3_first,
          l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm] at hV
        cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> simp at hV
    · exfalso
      by_cases h0 : l.var = l₀.var
      · have hV := hf.apply (assign3 l₀.var l₁.var l₂.var l.pol l₁.pol (!l₂.pol)) (by
          rw [Lit.eval_eq_true_iff, h0, assign3_first])
        simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_assign3_first,
          l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm] at hV
        cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> cases l.pol <;> simp at hV
      · by_cases h1 : l.var = l₁.var
        · have hV := hf.apply (assign3 l₀.var l₁.var l₂.var l₀.pol l.pol (!l₂.pol)) (by
            rw [Lit.eval_eq_true_iff, h1, assign3_second h01.symm])
          simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, Lit.eval_assign3_first,
            l₁.eval_assign3_second h01.symm, l₂.eval_assign3_third h02.symm h12.symm] at hV
          cases l₀.pol <;> cases l₁.pol <;> cases l₂.pol <;> cases l.pol <;> simp at hV
        · let V : β → Bool := fun b =>
            if b = l.var then l.pol else assign3 l₀.var l₁.var l₂.var l₀.pol l₁.pol (!l₂.pol) b
          have hV := hf.apply V (by rw [Lit.eval_eq_true_iff]; simp [V])
          have hv0 : V l₀.var = l₀.pol := by simp [V, Ne.symm h0]
          have hv1 : V l₁.var = l₁.pol := by simp [V, Ne.symm h1, assign3_second h01.symm]
          have hv2 : V l₂.var = !l₂.pol := by
            simp [V, Ne.symm hvar, assign3_third h02.symm h12.symm]
          have hl0 : l₀.eval V = true := (Lit.eval_eq_true_iff V l₀).mpr hv0
          have hl1 : l₁.eval V = true := (Lit.eval_eq_true_iff V l₁).mpr hv1
          have hl2 : l₂.eval V = false := (Lit.eval_eq_false_iff V l₂).mpr hv2
          simp [hl0, hl1, hl2] at hV
  · rintro rfl
    exact ForcesVal.intro fun V hV => by simp [Lit.eval_toTerm, hV]

/-- Two logically equivalent mixed size-2 normal forms `¬(l₀ ∨ l₁) ∨ l₂` and `¬(m₀ ∨ m₁) ∨ m₂`
are `B₂`-equivalent. -/
theorem congr_B2_of_logEquiv_negOr2Or {β : Type u} {l₀ l₁ l₂ m₀ m₁ m₂ : Lit β}
    (hl01 : l₀.var ≠ l₁.var) (hl02 : l₀.var ≠ l₂.var) (hl12 : l₁.var ≠ l₂.var)
    (hm01 : m₀.var ≠ m₁.var) (hm02 : m₀.var ≠ m₂.var) (hm12 : m₁.var ≠ m₂.var)
    (hlog : LogEquiv (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm)
      (.or (.not (.or m₀.toTerm m₁.toTerm)) m₂.toTerm)) :
    CongrEquiv B₂ (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm)
      (.or (.not (.or m₀.toTerm m₁.toTerm)) m₂.toTerm) := by
  classical
  have hl2_eq : l₂ = m₂ := by
    have hf : ForcesVal (.or (.not (.or m₀.toTerm m₁.toTerm)) m₂.toTerm) l₂ true :=
      (forcesVal_congr hlog l₂ true).mp
        ((forcesVal_negOr2Or_iff hl01 hl02 hl12).mpr rfl)
    exact (forcesVal_negOr2Or_iff hm01 hm02 hm12).mp hf
  subst hl2_eq
  -- Fixing `l₂ = false` shows `LogEquiv (l₀ ∨ l₁) (m₀ ∨ m₁)`!
  have hlog2 : LogEquiv (.or l₀.toTerm l₁.toTerm) (.or m₀.toTerm m₁.toTerm) := by
    refine LogEquiv.intro fun V => ?_
    let V' : β → Bool := fun b => if b = l₂.var then !l₂.pol else V b
    have hV' := hlog.eval_eq V'
    have hl2f : l₂.eval V' = false := by cases l₂ <;> simp [V']
    simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, hl2f, Bool.or_false,
      Bool.not_inj_iff] at hV'
    have hlit_eq : ∀ l : Lit β, l.var ≠ l₂.var → l.eval V' = l.eval V := by
      intro l hl
      have hv : V' l.var = V l.var := by simp [V', hl]
      cases l <;> simpa using hv
    have heqL : (Term.or l₀.toTerm l₁.toTerm).eval V' = (Term.or l₀.toTerm l₁.toTerm).eval V := by
      simp only [Term.eval_or, Lit.eval_toTerm, hlit_eq l₀ hl02, hlit_eq l₁ hl12]
    have heqM : (Term.or m₀.toTerm m₁.toTerm).eval V' = (Term.or m₀.toTerm m₁.toTerm).eval V := by
      simp only [Term.eval_or, Lit.eval_toTerm, hlit_eq m₀ hm02, hlit_eq m₁ hm12]
    rw [← heqL, ← heqM]
    simpa [Term.eval_or, Lit.eval_toTerm] using hV'
  exact (((congr_B1_of_logEquiv_or2 hl01 hm01 hlog2).mono B1_subset_B2).not).or (.refl _)

/-- Pairwise semantic distinctness of `IsNF2` normal forms modulo `B₂`. -/
theorem sep_NF2 {β : Type u} {n₁ n₂ : BitCircuit β}
    (h₁ : IsNF2 n₁) (h₂ : IsNF2 n₂) (hlog : LogEquiv n₁ n₂) : CongrEquiv B₂ n₁ n₂ := by
  have hcnt_ne : ∀ (c₁ c₂ : BitCircuit β) (u₀ u₁ u₂ v₀ v₁ v₂ : β) (k₁ k₂ : ℕ),
      u₀ ≠ u₁ → u₀ ≠ u₂ → u₁ ≠ u₂ → v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      (∀ v, IsEssentialVar c₁ v ↔ v = u₀ ∨ v = u₁ ∨ v = u₂) →
      (∀ v, IsEssentialVar c₂ v ↔ v = v₀ ∨ v = v₁ ∨ v = v₂) →
      trueCount3 c₁ u₀ u₁ u₂ = k₁ → trueCount3 c₂ v₀ v₁ v₂ = k₂ → k₁ ≠ k₂ →
      ¬ LogEquiv c₁ c₂ := by
    intro c₁ c₂ u₀ u₁ u₂ v₀ v₁ v₂ k₁ k₂ hu01 hu02 hu12 hv01 hv02 hv12 he1 he2 hk1 hk2 hne hlg
    have hv0' : v₀ = u₀ ∨ v₀ = u₁ ∨ v₀ = u₂ :=
      (he1 v₀).mp ((isEssentialVar_congr hlg v₀).mpr ((he2 v₀).mpr (Or.inl rfl)))
    have hv1' : v₁ = u₀ ∨ v₁ = u₁ ∨ v₁ = u₂ :=
      (he1 v₁).mp ((isEssentialVar_congr hlg v₁).mpr ((he2 v₁).mpr (Or.inr (Or.inl rfl))))
    have hv2' : v₂ = u₀ ∨ v₂ = u₁ ∨ v₂ = u₂ :=
      (he1 v₂).mp ((isEssentialVar_congr hlg v₂).mpr ((he2 v₂).mpr (Or.inr (Or.inr rfl))))
    have h1 := trueCount3_congr hlg v₀ v₁ v₂
    rw [trueCount3_perm c₁ hu01 hu02 hu12 hv01 hv02 hv12 hv0' hv1' hv2', hk1, hk2] at h1
    exact hne h1
  have hnf1_ne : ∀ (a c : BitCircuit β) (v₀ v₁ v₂ : β),
      IsNF1 a → v₀ ≠ v₁ → v₀ ≠ v₂ → v₁ ≠ v₂ →
      (∀ v, IsEssentialVar c v ↔ v = v₀ ∨ v = v₁ ∨ v = v₂) → ¬ LogEquiv a c :=
    fun _ _ _ _ _ ha h01 h02 h12 he =>
      not_logEquiv_nf1_of_three_ess ha h01 h02 h12
        ((he _).mpr (Or.inl rfl)) ((he _).mpr (Or.inr (Or.inl rfl)))
        ((he _).mpr (Or.inr (Or.inr rfl)))
  cases h₁ with
  | nf1 ha =>
    cases h₂ with
    | nf1 hb => exact (sep_NF1 ha hb hlog).mono B1_subset_B2
    | or3 _ _ _ h01 h02 h12 =>
      exact (hnf1_ne _ _ _ _ _ ha h01 h02 h12 (isEssentialVar_or3_iff h01 h02 h12) hlog).elim
    | notOr3 _ _ _ h01 h02 h12 =>
      exact (hnf1_ne _ _ _ _ _ ha h01 h02 h12
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff h01 h02 h12 v))
        hlog).elim
    | negOr2Or _ _ _ h01 h02 h12 =>
      exact (hnf1_ne _ _ _ _ _ ha h01 h02 h12 (isEssentialVar_negOr2Or_iff h01 h02 h12) hlog).elim
    | notNegOr2Or _ _ _ h01 h02 h12 =>
      exact (hnf1_ne _ _ _ _ _ ha h01 h02 h12
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_negOr2Or_iff h01 h02 h12 v))
        hlog).elim
  | or3 l₀ l₁ l₂ hl01 hl02 hl12 =>
    cases h₂ with
    | nf1 hb =>
      exact (hnf1_ne _ _ _ _ _ hb hl01 hl02 hl12 (isEssentialVar_or3_iff hl01 hl02 hl12)
        (logEquiv_symm hlog)).elim
    | or3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact congr_B2_of_logEquiv_or3 hl01 hl02 hl12 hm01 hm02 hm12 hlog
    | notOr3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (hcnt_ne _ _ _ _ _ _ _ _ 7 1 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_or3_iff hl01 hl02 hl12)
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff hm01 hm02 hm12 v))
        (trueCount3_or3 hl01 hl02 hl12) (trueCount3_notOr3 hm01 hm02 hm12) (by decide) hlog).elim
    | negOr2Or m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (hcnt_ne _ _ _ _ _ _ _ _ 7 5 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_or3_iff hl01 hl02 hl12)
        (isEssentialVar_negOr2Or_iff hm01 hm02 hm12)
        (trueCount3_or3 hl01 hl02 hl12) (trueCount3_negOr2Or hm01 hm02 hm12) (by decide) hlog).elim
    | notNegOr2Or m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (hcnt_ne _ _ _ _ _ _ _ _ 7 3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_or3_iff hl01 hl02 hl12)
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_negOr2Or_iff hm01 hm02 hm12 v))
        (trueCount3_or3 hl01 hl02 hl12) (trueCount3_notNegOr2Or hm01 hm02 hm12) (by decide)
        hlog).elim
  | notOr3 l₀ l₁ l₂ hl01 hl02 hl12 =>
    cases h₂ with
    | nf1 hb =>
      exact (hnf1_ne _ _ _ _ _ hb hl01 hl02 hl12
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff hl01 hl02 hl12 v))
        (logEquiv_symm hlog)).elim
    | or3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (hcnt_ne _ _ _ _ _ _ _ _ 1 7 hl01 hl02 hl12 hm01 hm02 hm12
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff hl01 hl02 hl12 v))
        (isEssentialVar_or3_iff hm01 hm02 hm12)
        (trueCount3_notOr3 hl01 hl02 hl12) (trueCount3_or3 hm01 hm02 hm12) (by decide) hlog).elim
    | notOr3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (congr_B2_of_logEquiv_or3 hl01 hl02 hl12 hm01 hm02 hm12 (logEquiv_of_not hlog)).not
    | negOr2Or m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (hcnt_ne _ _ _ _ _ _ _ _ 1 5 hl01 hl02 hl12 hm01 hm02 hm12
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff hl01 hl02 hl12 v))
        (isEssentialVar_negOr2Or_iff hm01 hm02 hm12)
        (trueCount3_notOr3 hl01 hl02 hl12) (trueCount3_negOr2Or hm01 hm02 hm12) (by decide)
        hlog).elim
    | notNegOr2Or m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (hcnt_ne _ _ _ _ _ _ _ _ 1 3 hl01 hl02 hl12 hm01 hm02 hm12
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff hl01 hl02 hl12 v))
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_negOr2Or_iff hm01 hm02 hm12 v))
        (trueCount3_notOr3 hl01 hl02 hl12) (trueCount3_notNegOr2Or hm01 hm02 hm12) (by decide)
        hlog).elim
  | negOr2Or l₀ l₁ l₂ hl01 hl02 hl12 =>
    cases h₂ with
    | nf1 hb =>
      exact (hnf1_ne _ _ _ _ _ hb hl01 hl02 hl12 (isEssentialVar_negOr2Or_iff hl01 hl02 hl12)
        (logEquiv_symm hlog)).elim
    | or3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (hcnt_ne _ _ _ _ _ _ _ _ 5 7 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_negOr2Or_iff hl01 hl02 hl12)
        (isEssentialVar_or3_iff hm01 hm02 hm12)
        (trueCount3_negOr2Or hl01 hl02 hl12) (trueCount3_or3 hm01 hm02 hm12) (by decide) hlog).elim
    | notOr3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (hcnt_ne _ _ _ _ _ _ _ _ 5 1 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_negOr2Or_iff hl01 hl02 hl12)
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff hm01 hm02 hm12 v))
        (trueCount3_negOr2Or hl01 hl02 hl12) (trueCount3_notOr3 hm01 hm02 hm12) (by decide)
        hlog).elim
    | negOr2Or m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact congr_B2_of_logEquiv_negOr2Or hl01 hl02 hl12 hm01 hm02 hm12 hlog
    | notNegOr2Or m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (hcnt_ne _ _ _ _ _ _ _ _ 5 3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_negOr2Or_iff hl01 hl02 hl12)
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_negOr2Or_iff hm01 hm02 hm12 v))
        (trueCount3_negOr2Or hl01 hl02 hl12) (trueCount3_notNegOr2Or hm01 hm02 hm12) (by decide)
        hlog).elim
  | notNegOr2Or l₀ l₁ l₂ hl01 hl02 hl12 =>
    cases h₂ with
    | nf1 hb =>
      exact (hnf1_ne _ _ _ _ _ hb hl01 hl02 hl12
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_negOr2Or_iff hl01 hl02 hl12 v))
        (logEquiv_symm hlog)).elim
    | or3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (hcnt_ne _ _ _ _ _ _ _ _ 3 7 hl01 hl02 hl12 hm01 hm02 hm12
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_negOr2Or_iff hl01 hl02 hl12 v))
        (isEssentialVar_or3_iff hm01 hm02 hm12)
        (trueCount3_notNegOr2Or hl01 hl02 hl12) (trueCount3_or3 hm01 hm02 hm12) (by decide)
        hlog).elim
    | notOr3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (hcnt_ne _ _ _ _ _ _ _ _ 3 1 hl01 hl02 hl12 hm01 hm02 hm12
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_negOr2Or_iff hl01 hl02 hl12 v))
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff hm01 hm02 hm12 v))
        (trueCount3_notNegOr2Or hl01 hl02 hl12) (trueCount3_notOr3 hm01 hm02 hm12) (by decide)
        hlog).elim
    | negOr2Or m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (hcnt_ne _ _ _ _ _ _ _ _ 3 5 hl01 hl02 hl12 hm01 hm02 hm12
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_negOr2Or_iff hl01 hl02 hl12 v))
        (isEssentialVar_negOr2Or_iff hm01 hm02 hm12)
        (trueCount3_notNegOr2Or hl01 hl02 hl12) (trueCount3_negOr2Or hm01 hm02 hm12) (by decide)
        hlog).elim
    | notNegOr2Or m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (congr_B2_of_logEquiv_negOr2Or hl01 hl02 hl12 hm01 hm02 hm12
        (logEquiv_of_not hlog)).not

/-- Theorem 3 (`main.tex:464-466`): `(Σ, B₂, Δ₂)` is complete for `L_2`. -/
theorem complete_L2 {β : Type u} : IsCompleteOn (β := β) B₂ Δ₂ (Lang 2) :=
  completeness_of_nf_set_mod (NF := {n | IsNF2 n}) preservesLogEquiv_B2 preservesLogEquiv_Δ2
    (fun _ hc => reduce_L2 hc)
    (fun _ h₁ _ h₂ hlog => sep_NF2 h₁ h₂ hlog)

/-- Soundness and completeness biconditional for `(Σ, B₂, Δ₂)` on `L_2`. -/
theorem sound_and_complete_L2 {β : Type u} :
    ∀ c₁ ∈ (Lang 2 : Set (BitCircuit β)), ∀ c₂ ∈ Lang 2,
      LogEquiv c₁ c₂ ↔ RewritesToSameNF B₂ Δ₂ c₁ c₂ :=
  fun _ hc₁ _ hc₂ => ⟨complete_L2.apply hc₁ hc₂, (sound_E2 (Lang 2)).apply hc₁ hc₂⟩

end Papers.arxiv_2507_21731

end
