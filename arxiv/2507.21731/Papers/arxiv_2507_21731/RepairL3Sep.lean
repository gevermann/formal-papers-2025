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

public import Papers.arxiv_2507_21731.RepairL3SepSmall
import Mathlib.Tactic.Tauto

/-!
# Semantic Separation and Completeness of the Repaired `L_3` System `(Σ, B₃, Δ₃Repair)`

This module completes the proof that adding the single sound, terminating, `B₃`-compatible rule
`ruleNegComplDistr` (`¬(¬(b₀ ∨ b₁) ∨ ¬(¬b₀ ∨ b₂)) → ¬(b₀ ∨ ¬b₁) ∨ ¬(¬b₀ ∨ ¬b₂)`) to `(Σ, B₃, Δ₃)`
yields a complete rewrite system for `L_3` (circuits of size `≤ 3`).

## Main results

- `sep_NF3Repair`: two logically equivalent `IsNF3Repair` normal forms are `B₃`-equivalent (AC).
- `complete_L3_repair`: `(Σ, B₃, Δ₃Repair)` is complete for `L_3`.
- `sound_and_complete_L3_repair`: soundness and completeness biconditional for
  `(Σ, B₃, Δ₃Repair)` on `L_3`.
-/

namespace Papers.arxiv_2507_21731

public section

universe u

/-! ### Bucket C (`4` Essential Variables): Essential Variables & Truth-Table Weights -/

private theorem lit_bvars_toTerm' {β : Type u} [DecidableEq β] (l : Lit β) :
    l.toTerm.bvars = {l.var} := by
  cases l <;> simp

/-- Essential variables of any 4-variable circuit expressed via `f (l₀) (l₁) (l₂) (l₃)`. -/
private theorem isEssentialVar_of_lits4 {β : Type u} {c : BitCircuit β} {l₀ l₁ l₂ l₃ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var)
    (f : Bool → Bool → Bool → Bool → Bool)
    (hf : ∀ V : β → Bool, c.eval V = f (l₀.eval V) (l₁.eval V) (l₂.eval V) (l₃.eval V))
    (hbv : ∀ [DecidableEq β], ∀ v ∈ c.bvars,
      v = l₀.var ∨ v = l₁.var ∨ v = l₂.var ∨ v = l₃.var)
    (h0 : ∃ a b e d, f a b e d ≠ f (!a) b e d)
    (h1 : ∃ a b e d, f a b e d ≠ f a (!b) e d)
    (h2 : ∃ a b e d, f a b e d ≠ f a b (!e) d)
    (h3 : ∃ a b e d, f a b e d ≠ f a b e (!d)) (v : β) :
    IsEssentialVar c v ↔ v = l₀.var ∨ v = l₁.var ∨ v = l₂.var ∨ v = l₃.var := by
  classical
  constructor
  · intro hv; exact hbv v (mem_bvars_of_isEssentialVar hv)
  · rintro (rfl | rfl | rfl | rfl)
    · rcases h0 with ⟨a, b, e, d, hne⟩
      refine IsEssentialVar.intro (assignLit4 l₀ l₁ l₂ l₃ a b e d) ?_
      rw [flip_assignLit4_first, hf, hf,
        Lit.eval_assignLit4_first, Lit.eval_assignLit4_second h01,
        Lit.eval_assignLit4_third h02 h12, Lit.eval_assignLit4_fourth h03 h13 h23,
        Lit.eval_assignLit4_first, Lit.eval_assignLit4_second h01,
        Lit.eval_assignLit4_third h02 h12, Lit.eval_assignLit4_fourth h03 h13 h23]
      exact hne
    · rcases h1 with ⟨a, b, e, d, hne⟩
      refine IsEssentialVar.intro (assignLit4 l₀ l₁ l₂ l₃ a b e d) ?_
      rw [flip_assignLit4_second h01, hf, hf,
        Lit.eval_assignLit4_first, Lit.eval_assignLit4_second h01,
        Lit.eval_assignLit4_third h02 h12, Lit.eval_assignLit4_fourth h03 h13 h23,
        Lit.eval_assignLit4_first, Lit.eval_assignLit4_second h01,
        Lit.eval_assignLit4_third h02 h12, Lit.eval_assignLit4_fourth h03 h13 h23]
      exact hne
    · rcases h2 with ⟨a, b, e, d, hne⟩
      refine IsEssentialVar.intro (assignLit4 l₀ l₁ l₂ l₃ a b e d) ?_
      rw [flip_assignLit4_third h02 h12, hf, hf,
        Lit.eval_assignLit4_first, Lit.eval_assignLit4_second h01,
        Lit.eval_assignLit4_third h02 h12, Lit.eval_assignLit4_fourth h03 h13 h23,
        Lit.eval_assignLit4_first, Lit.eval_assignLit4_second h01,
        Lit.eval_assignLit4_third h02 h12, Lit.eval_assignLit4_fourth h03 h13 h23]
      exact hne
    · rcases h3 with ⟨a, b, e, d, hne⟩
      refine IsEssentialVar.intro (assignLit4 l₀ l₁ l₂ l₃ a b e d) ?_
      rw [flip_assignLit4_fourth h03 h13 h23, hf, hf,
        Lit.eval_assignLit4_first, Lit.eval_assignLit4_second h01,
        Lit.eval_assignLit4_third h02 h12, Lit.eval_assignLit4_fourth h03 h13 h23,
        Lit.eval_assignLit4_first, Lit.eval_assignLit4_second h01,
        Lit.eval_assignLit4_third h02 h12, Lit.eval_assignLit4_fourth h03 h13 h23]
      exact hne

theorem isEssentialVar_or4_iff {β : Type u} {l₀ l₁ l₂ l₃ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) (v : β) :
    IsEssentialVar (.or (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm) l₃.toTerm) v ↔
      v = l₀.var ∨ v = l₁.var ∨ v = l₂.var ∨ v = l₃.var :=
  isEssentialVar_of_lits4 h01 h02 h03 h12 h13 h23
    (fun a b e d => ((a || b) || e) || d) (fun V => by simp [Lit.eval_toTerm])
    (fun v hv => by simp [lit_bvars_toTerm'] at hv; tauto)
    ⟨false, false, false, false, by decide⟩ ⟨false, false, false, false, by decide⟩
    ⟨false, false, false, false, by decide⟩ ⟨false, false, false, false, by decide⟩ v

theorem isEssentialVar_negOr2Or2_iff {β : Type u} {l₀ l₁ l₂ l₃ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) (v : β) :
    IsEssentialVar (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm) l₃.toTerm) v ↔
      v = l₀.var ∨ v = l₁.var ∨ v = l₂.var ∨ v = l₃.var :=
  isEssentialVar_of_lits4 h01 h02 h03 h12 h13 h23
    (fun a b e d => (!(a || b) || e) || d) (fun V => by simp [Lit.eval_toTerm])
    (fun v hv => by simp [lit_bvars_toTerm'] at hv; tauto)
    ⟨false, false, false, false, by decide⟩ ⟨false, false, false, false, by decide⟩
    ⟨true, false, false, false, by decide⟩ ⟨true, false, false, false, by decide⟩ v

theorem isEssentialVar_dual31Or_iff {β : Type u} {l₀ l₁ l₂ l₃ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) (v : β) :
    IsEssentialVar (.or (.or (.not (.or l₀.toTerm l₁.toTerm))
      (.not (.or l₀.toTerm l₂.toTerm))) l₃.toTerm) v ↔
      v = l₀.var ∨ v = l₁.var ∨ v = l₂.var ∨ v = l₃.var :=
  isEssentialVar_of_lits4 h01 h02 h03 h12 h13 h23
    (fun a b e d => (!(a || b) || !(a || e)) || d) (fun V => by simp [Lit.eval_toTerm])
    (fun v hv => by simp [lit_bvars_toTerm'] at hv; tauto)
    ⟨false, false, false, false, by decide⟩ ⟨false, true, true, false, by decide⟩
    ⟨false, true, true, false, by decide⟩ ⟨true, false, false, false, by decide⟩ v

theorem isEssentialVar_negOr3Or_iff {β : Type u} {l₀ l₁ l₂ l₃ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) (v : β) :
    IsEssentialVar (.or (.not (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)) l₃.toTerm) v ↔
      v = l₀.var ∨ v = l₁.var ∨ v = l₂.var ∨ v = l₃.var :=
  isEssentialVar_of_lits4 h01 h02 h03 h12 h13 h23
    (fun a b e d => !((a || b) || e) || d) (fun V => by simp [Lit.eval_toTerm])
    (fun v hv => by simp [lit_bvars_toTerm'] at hv; tauto)
    ⟨false, false, false, false, by decide⟩ ⟨false, false, false, false, by decide⟩
    ⟨false, false, false, false, by decide⟩ ⟨true, false, false, false, by decide⟩ v

theorem isEssentialVar_negOr2NegOr2_iff {β : Type u} {l₀ l₁ l₂ l₃ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) (v : β) :
    IsEssentialVar (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₂.toTerm l₃.toTerm))) v ↔
      v = l₀.var ∨ v = l₁.var ∨ v = l₂.var ∨ v = l₃.var :=
  isEssentialVar_of_lits4 h01 h02 h03 h12 h13 h23
    (fun a b e d => !(a || b) || !(e || d)) (fun V => by simp [Lit.eval_toTerm])
    (fun v hv => by simp [lit_bvars_toTerm'] at hv; tauto)
    ⟨false, false, true, false, by decide⟩ ⟨false, false, true, false, by decide⟩
    ⟨true, false, false, false, by decide⟩ ⟨true, false, false, false, by decide⟩ v

theorem trueCount4_or4 {β : Type u} {l₀ l₁ l₂ l₃ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) :
    trueCount4 (.or (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm) l₃.toTerm)
      l₀.var l₁.var l₂.var l₃.var = 15 := by
  rw [trueCount4_eq_of_lits _ l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23
    (fun a b e d => ((a || b) || e) || d) (fun V => by simp [Lit.eval_toTerm])]
  decide

theorem trueCount4_negOr2Or2 {β : Type u} {l₀ l₁ l₂ l₃ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) :
    trueCount4 (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm) l₃.toTerm)
      l₀.var l₁.var l₂.var l₃.var = 13 := by
  rw [trueCount4_eq_of_lits _ l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23
    (fun a b e d => (!(a || b) || e) || d) (fun V => by simp [Lit.eval_toTerm])]
  decide

theorem trueCount4_dual31Or {β : Type u} {l₀ l₁ l₂ l₃ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) :
    trueCount4 (.or (.or (.not (.or l₀.toTerm l₁.toTerm))
      (.not (.or l₀.toTerm l₂.toTerm))) l₃.toTerm) l₀.var l₁.var l₂.var l₃.var = 11 := by
  rw [trueCount4_eq_of_lits _ l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23
    (fun a b e d => (!(a || b) || !(a || e)) || d) (fun V => by simp [Lit.eval_toTerm])]
  decide

theorem trueCount4_negOr3Or {β : Type u} {l₀ l₁ l₂ l₃ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) :
    trueCount4 (.or (.not (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)) l₃.toTerm)
      l₀.var l₁.var l₂.var l₃.var = 9 := by
  rw [trueCount4_eq_of_lits _ l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23
    (fun a b e d => !((a || b) || e) || d) (fun V => by simp [Lit.eval_toTerm])]
  decide

theorem trueCount4_negOr2NegOr2 {β : Type u} {l₀ l₁ l₂ l₃ : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) :
    trueCount4 (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₂.toTerm l₃.toTerm)))
      l₀.var l₁.var l₂.var l₃.var = 7 := by
  rw [trueCount4_eq_of_lits _ l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23
    (fun a b e d => !(a || b) || !(e || d)) (fun V => by simp [Lit.eval_toTerm])]
  decide

/-! ### Same-Shape Reconstructions for All 5 Positive 4-Variable Shapes -/

/-- Two logically equivalent `or4` normal forms are `B₃`-equivalent. -/
theorem congr_B3_of_logEquiv_or4 {β : Type u} {l₀ l₁ l₂ l₃ m₀ m₁ m₂ m₃ : Lit β}
    (hl01 : l₀.var ≠ l₁.var) (hl02 : l₀.var ≠ l₂.var) (hl03 : l₀.var ≠ l₃.var)
    (hl12 : l₁.var ≠ l₂.var) (hl13 : l₁.var ≠ l₃.var) (hl23 : l₂.var ≠ l₃.var)
    (hm01 : m₀.var ≠ m₁.var) (hm02 : m₀.var ≠ m₂.var) (hm03 : m₀.var ≠ m₃.var)
    (hm12 : m₁.var ≠ m₂.var) (hm13 : m₁.var ≠ m₃.var) (hm23 : m₂.var ≠ m₃.var)
    (hlog : LogEquiv (.or (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm) l₃.toTerm)
      (.or (.or (.or m₀.toTerm m₁.toTerm) m₂.toTerm) m₃.toTerm)) :
    CongrEquiv B₃ (.or (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm) l₃.toTerm)
      (.or (.or (.or m₀.toTerm m₁.toTerm) m₂.toTerm) m₃.toTerm) := by
  classical
  let V := assignLit4 l₀ l₁ l₂ l₃ false false false false
  have hVl : (Term.or (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm) l₃.toTerm).eval V = false := by
    simp only [V, Term.eval_or, Lit.eval_toTerm, Lit.eval_assignLit4_first,
      Lit.eval_assignLit4_second hl01, Lit.eval_assignLit4_third hl02 hl12,
      Lit.eval_assignLit4_fourth hl03 hl13 hl23]
    rfl
  have hVm : (Term.or (.or (.or m₀.toTerm m₁.toTerm) m₂.toTerm) m₃.toTerm).eval V = false :=
    (hlog.eval_eq V).symm.trans hVl
  simp only [Term.eval_or, Lit.eval_toTerm, Bool.or_eq_false_iff] at hVm
  have hmem : ∀ m : Lit β, m.eval V = false →
      IsEssentialVar (.or (.or (.or m₀.toTerm m₁.toTerm) m₂.toTerm) m₃.toTerm) m.var →
      m ∈ ({l₀, l₁, l₂, l₃} : Finset (Lit β)) := by
    intro m hmV hmE
    have hv := (isEssentialVar_or4_iff hl01 hl02 hl03 hl12 hl13 hl23 m.var).mp
      ((isEssentialVar_congr hlog m.var).mpr hmE)
    have hEqLit : ∀ l : Lit β, m.var = l.var → l.eval V = false → m = l := by
      intro l hvl hlV
      rw [Lit.eval_eq_false_iff] at hmV hlV
      rw [hvl] at hmV
      exact (Lit.eq_iff m l).mpr ⟨hvl, Bool.not_inj (hmV.symm.trans hlV)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hv with h | h | h | h
    · exact Or.inl (hEqLit l₀ h (Lit.eval_assignLit4_first l₀ l₁ l₂ l₃ false false false false))
    · exact Or.inr (Or.inl (hEqLit l₁ h (Lit.eval_assignLit4_second hl01 false false false false)))
    · exact Or.inr (Or.inr (Or.inl
        (hEqLit l₂ h (Lit.eval_assignLit4_third hl02 hl12 false false false false))))
    · exact Or.inr (Or.inr (Or.inr
        (hEqLit l₃ h (Lit.eval_assignLit4_fourth hl03 hl13 hl23 false false false false))))
  let S : Finset (Lit β) := {l₀, l₁, l₂, l₃}
  let T : Finset (Lit β) := {m₀, m₁, m₂, m₃}
  have hsub : T ⊆ S := by
    intro m hm
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hmem m hVm.1.1.1 ((isEssentialVar_or4_iff hm01 hm02 hm03 hm12 hm13 hm23 _).mpr
        (Or.inl rfl))
    · exact hmem m hVm.1.1.2 ((isEssentialVar_or4_iff hm01 hm02 hm03 hm12 hm13 hm23 _).mpr
        (Or.inr (Or.inl rfl)))
    · exact hmem m hVm.1.2 ((isEssentialVar_or4_iff hm01 hm02 hm03 hm12 hm13 hm23 _).mpr
        (Or.inr (Or.inr (Or.inl rfl))))
    · exact hmem m hVm.2 ((isEssentialVar_or4_iff hm01 hm02 hm03 hm12 hm13 hm23 _).mpr
        (Or.inr (Or.inr (Or.inr rfl))))
  have hlne : ∀ {a b : Lit β}, a.var ≠ b.var → a ≠ b := fun h hab => h (congrArg Lit.var hab)
  have hS : S.card = 4 := by
    simp [S, Finset.card_insert_of_notMem, hlne hl01, hlne hl02, hlne hl03,
      hlne hl12, hlne hl13, hlne hl23]
  have hT : T.card = 4 := by
    simp [T, Finset.card_insert_of_notMem, hlne hm01, hlne hm02, hlne hm03,
      hlne hm12, hlne hm13, hlne hm23]
  have hTS : T = S := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hval : S.val.map Lit.toTerm = T.val.map Lit.toTerm :=
    congrArg (fun X : Finset (Lit β) => X.val.map Lit.toTerm) hTS.symm
  have hSv : S.val = {l₀, l₁, l₂, l₃} := by
    simp [S, hlne hl01, hlne hl02, hlne hl03, hlne hl12, hlne hl13, hlne hl23]
  have hTv : T.val = {m₀, m₁, m₂, m₃} := by
    simp [T, hlne hm01, hlne hm02, hlne hm03, hlne hm12, hlne hm13, hlne hm23]
  rw [hSv, hTv] at hval
  exact congr_or4_perm (by simpa [Multiset.insert_eq_cons] using hval)

/-- If `l ≠ m` and `V` maps `m.var` to `l.pol` when `m.var = l.var` and to `!m.pol` otherwise,
then `m` evaluates to `false` under `V`. -/
private lemma eval_false_of_ne_override {β : Type u} [DecidableEq β]
    {V : β → Bool} {l m : Lit β} (hne : l ≠ m)
    (hV : V m.var = if m.var = l.var then l.pol else !m.pol) :
    m.eval V = false := by
  rw [Lit.eval_eq_false_iff, hV]
  split_ifs with h
  · cases hl : l.pol <;> cases hm : m.pol
    · exact (hne ((Lit.eq_iff l m).mpr ⟨h.symm, hl.trans hm.symm⟩)).elim
    · rfl
    · rfl
    · exact (hne ((Lit.eq_iff l m).mpr ⟨h.symm, hl.trans hm.symm⟩)).elim
  · rfl

/-- Falsifying `(¬(l₀ ∨ l₁) ∨ l₂) ∨ l₃` shows `l₂, l₃` are the unique literals forcing `true`. -/
theorem forcesVal_negOr2Or2_iff {β : Type u} {l₀ l₁ l₂ l₃ l : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) :
    ForcesVal (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm) l₃.toTerm) l true ↔
      l = l₂ ∨ l = l₃ := by
  classical
  constructor
  · intro hf
    by_contra hno
    push Not at hno
    -- Valuation setting `l = true`, `l₂ = false`, `l₃ = false`, and `l₀ ∨ l₁ = true`.
    let V : β → Bool := fun b =>
      if b = l.var then l.pol
      else if b = l₂.var then !l₂.pol
      else if b = l₃.var then !l₃.pol
      else if b = l₀.var then l₀.pol
      else if b = l₁.var then l₁.pol else false
    have hlT : l.eval V = true := (Lit.eval_eq_true_iff V l).mpr (by simp [V])
    have hl2F : l₂.eval V = false := eval_false_of_ne_override hno.1 (by simp [V])
    have hl3F : l₃.eval V = false := eval_false_of_ne_override hno.2 (by simp [V, h23.symm])
    have h01T : (l₀.eval V || l₁.eval V) = true := by
      by_cases h0 : l₀.var = l.var
      · have h1 : l₁.var ≠ l.var := fun h => h01 (h0.trans h.symm)
        have : l₁.eval V = true :=
          (Lit.eval_eq_true_iff V l₁).mpr (by simp [V, h1, h12, h13, h01.symm])
        simp [this]
      · have : l₀.eval V = true :=
          (Lit.eval_eq_true_iff V l₀).mpr (by simp [V, h0, h02, h03])
        simp [this]
    have hV := hf.apply V hlT
    simp [Lit.eval_toTerm, hl2F, hl3F, h01T] at hV
  · rintro (rfl | rfl)
    · exact ForcesVal.intro fun V hV => by simp [Lit.eval_toTerm, hV]
    · exact ForcesVal.intro fun V hV => by simp [Lit.eval_toTerm, hV]

/-- Two logically equivalent `negOr2Or2` normal forms are `B₃`-equivalent. -/
theorem congr_B3_of_logEquiv_negOr2Or2 {β : Type u} {l₀ l₁ l₂ l₃ m₀ m₁ m₂ m₃ : Lit β}
    (hl01 : l₀.var ≠ l₁.var) (hl02 : l₀.var ≠ l₂.var) (hl03 : l₀.var ≠ l₃.var)
    (hl12 : l₁.var ≠ l₂.var) (hl13 : l₁.var ≠ l₃.var) (hl23 : l₂.var ≠ l₃.var)
    (hm01 : m₀.var ≠ m₁.var) (hm02 : m₀.var ≠ m₂.var) (hm03 : m₀.var ≠ m₃.var)
    (hm12 : m₁.var ≠ m₂.var) (hm13 : m₁.var ≠ m₃.var) (hm23 : m₂.var ≠ m₃.var)
    (hlog : LogEquiv (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm) l₃.toTerm)
      (.or (.or (.not (.or m₀.toTerm m₁.toTerm)) m₂.toTerm) m₃.toTerm)) :
    CongrEquiv B₃ (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm) l₃.toTerm)
      (.or (.or (.not (.or m₀.toTerm m₁.toTerm)) m₂.toTerm) m₃.toTerm) := by
  classical
  have h2 : l₂ = m₂ ∨ l₂ = m₃ :=
    (forcesVal_negOr2Or2_iff hm01 hm02 hm03 hm12 hm13 hm23).mp
      ((forcesVal_congr hlog l₂ true).mp
        ((forcesVal_negOr2Or2_iff hl01 hl02 hl03 hl12 hl13 hl23).mpr (Or.inl rfl)))
  have h3 : l₃ = m₂ ∨ l₃ = m₃ :=
    (forcesVal_negOr2Or2_iff hm01 hm02 hm03 hm12 hm13 hm23).mp
      ((forcesVal_congr hlog l₃ true).mp
        ((forcesVal_negOr2Or2_iff hl01 hl02 hl03 hl12 hl13 hl23).mpr (Or.inr rfl)))
  have haligned : ∀ (a b : Lit β), a.var ≠ b.var →
      a.var ≠ l₂.var → a.var ≠ l₃.var → b.var ≠ l₂.var → b.var ≠ l₃.var →
      LogEquiv (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm) l₃.toTerm)
        (.or (.or (.not (.or a.toTerm b.toTerm)) l₂.toTerm) l₃.toTerm) →
      CongrEquiv B₃ (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm) l₃.toTerm)
        (.or (.or (.not (.or a.toTerm b.toTerm)) l₂.toTerm) l₃.toTerm) := by
    intro a b hab ha2 ha3 hb2 hb3 hlg
    have hlog2 : LogEquiv (.or l₀.toTerm l₁.toTerm) (.or a.toTerm b.toTerm) := by
      refine LogEquiv.intro fun V => ?_
      let V' : β → Bool := fun v =>
        if v = l₂.var then !l₂.pol else if v = l₃.var then !l₃.pol else V v
      have hV' := hlg.eval_eq V'
      have hl2f : l₂.eval V' = false := by cases l₂ <;> simp [V']
      have hl3f : l₃.eval V' = false := by
        cases l₃ <;> (simp only [Lit.var_pos, Lit.var_neg] at hl23; simp [V', hl23.symm])
      have hlit_eq : ∀ l : Lit β, l.var ≠ l₂.var → l.var ≠ l₃.var → l.eval V' = l.eval V := by
        intro l h2' h3'; have hv : V' l.var = V l.var := by simp [V', h2', h3']
        cases l <;> simpa using hv
      simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, hl2f, hl3f, Bool.or_false,
        Bool.not_inj_iff, hlit_eq l₀ hl02 hl03, hlit_eq l₁ hl12 hl13,
        hlit_eq a ha2 ha3, hlit_eq b hb2 hb3] at hV'
      simpa [Term.eval_or, Lit.eval_toTerm] using hV'
    exact ((((congr_B1_of_logEquiv_or2 hl01 hab hlog2).mono
      (B1_subset_B2.trans B2_subset_B3)).not).or (.refl _)).or (.refl _)
  rcases h2 with rfl | rfl <;> rcases h3 with h3 | h3
  · exact (hl23 (congrArg Lit.var h3.symm)).elim
  · subst h3; exact haligned m₀ m₁ hm01 hm02 hm03 hm12 hm13 hlog
  · subst h3
    have hsw : CongrEquiv B₃
        (.or (.or (.not (.or m₀.toTerm m₁.toTerm)) l₃.toTerm) l₂.toTerm)
        (.or (.or (.not (.or m₀.toTerm m₁.toTerm)) l₂.toTerm) l₃.toTerm) :=
      congr_or_right_comm _ _ _
    have hlog' := logEquiv_trans hlog (CongrEquiv.logEquiv_of_preserves preservesLogEquiv_B3 hsw)
    exact (haligned m₀ m₁ hm01 hm03 hm02 hm13 hm12 hlog').trans hsw.symm
  · exact (hl23 (congrArg Lit.var h3.symm)).elim

/-- In `dual31Or l₀ l₁ l₂ l₃`, `l₃` is the unique literal forcing `true`. -/
theorem forcesVal_dual31Or_iff {β : Type u} {l₀ l₁ l₂ l₃ l : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) :
    ForcesVal (.or (.or (.not (.or l₀.toTerm l₁.toTerm))
      (.not (.or l₀.toTerm l₂.toTerm))) l₃.toTerm) l true ↔ l = l₃ := by
  classical
  constructor
  · intro hf
    by_contra hne
    let V : β → Bool := fun b =>
      if b = l.var then l.pol
      else if b = l₃.var then !l₃.pol
      else if b = l₀.var then l₀.pol
      else if b = l₁.var then l₁.pol
      else if b = l₂.var then l₂.pol else false
    have hlT : l.eval V = true := (Lit.eval_eq_true_iff V l).mpr (by simp [V])
    have hl3F : l₃.eval V = false := eval_false_of_ne_override hne (by simp [V])
    have h01T : (l₀.eval V || l₁.eval V) = true := by
      by_cases h0 : l₀.var = l.var
      · have h1 : l₁.var ≠ l.var := fun h => h01 (h0.trans h.symm)
        have : l₁.eval V = true :=
          (Lit.eval_eq_true_iff V l₁).mpr (by simp [V, h1, h13, h01.symm])
        simp [this]
      · have : l₀.eval V = true := (Lit.eval_eq_true_iff V l₀).mpr (by simp [V, h0, h03])
        simp [this]
    have h02T : (l₀.eval V || l₂.eval V) = true := by
      by_cases h0 : l₀.var = l.var
      · have h2 : l₂.var ≠ l.var := fun h => h02 (h0.trans h.symm)
        have : l₂.eval V = true :=
          (Lit.eval_eq_true_iff V l₂).mpr (by simp [V, h2, h23, h02.symm, h12.symm])
        simp [this]
      · have : l₀.eval V = true := (Lit.eval_eq_true_iff V l₀).mpr (by simp [V, h0, h03])
        simp [this]
    have hV := hf.apply V hlT
    simp [Lit.eval_toTerm, hl3F, h01T, h02T] at hV
  · rintro rfl
    exact ForcesVal.intro fun V hV => by simp [Lit.eval_toTerm, hV]

/-- Two logically equivalent `dual31Or` normal forms are `B₃`-equivalent. -/
theorem congr_B3_of_logEquiv_dual31Or {β : Type u} {l₀ l₁ l₂ l₃ m₀ m₁ m₂ m₃ : Lit β}
    (hl01 : l₀.var ≠ l₁.var) (hl02 : l₀.var ≠ l₂.var) (hl03 : l₀.var ≠ l₃.var)
    (hl12 : l₁.var ≠ l₂.var) (hl13 : l₁.var ≠ l₃.var) (hl23 : l₂.var ≠ l₃.var)
    (hm01 : m₀.var ≠ m₁.var) (hm02 : m₀.var ≠ m₂.var) (hm03 : m₀.var ≠ m₃.var)
    (hm12 : m₁.var ≠ m₂.var) (hm13 : m₁.var ≠ m₃.var) (hm23 : m₂.var ≠ m₃.var)
    (hlog : LogEquiv (.or (.or (.not (.or l₀.toTerm l₁.toTerm))
        (.not (.or l₀.toTerm l₂.toTerm))) l₃.toTerm)
      (.or (.or (.not (.or m₀.toTerm m₁.toTerm))
        (.not (.or m₀.toTerm m₂.toTerm))) m₃.toTerm)) :
    CongrEquiv B₃ (.or (.or (.not (.or l₀.toTerm l₁.toTerm))
        (.not (.or l₀.toTerm l₂.toTerm))) l₃.toTerm)
      (.or (.or (.not (.or m₀.toTerm m₁.toTerm))
        (.not (.or m₀.toTerm m₂.toTerm))) m₃.toTerm) := by
  classical
  have hl3_eq : l₃ = m₃ :=
    (forcesVal_dual31Or_iff hm01 hm02 hm03 hm12 hm13 hm23).mp
      ((forcesVal_congr hlog l₃ true).mp
        ((forcesVal_dual31Or_iff hl01 hl02 hl03 hl12 hl13 hl23).mpr rfl))
  subst hl3_eq
  have hlog3 : LogEquiv (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.toTerm l₂.toTerm)))
      (.or (.not (.or m₀.toTerm m₁.toTerm)) (.not (.or m₀.toTerm m₂.toTerm))) := by
    refine LogEquiv.intro fun V => ?_
    let V' : β → Bool := fun b => if b = l₃.var then !l₃.pol else V b
    have hV' := hlog.eval_eq V'
    have hl3f : l₃.eval V' = false := by cases l₃ <;> simp [V']
    have hlit_eq : ∀ l : Lit β, l.var ≠ l₃.var → l.eval V' = l.eval V := by
      intro l hl; have hv : V' l.var = V l.var := by simp [V', hl]
      cases l <;> simpa using hv
    simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, hl3f, Bool.or_false,
      hlit_eq l₀ hl03, hlit_eq l₁ hl13, hlit_eq l₂ hl23,
      hlit_eq m₀ hm03, hlit_eq m₁ hm13, hlit_eq m₂ hm23] at hV'
    simpa [Term.eval_or, Term.eval_not, Lit.eval_toTerm] using hV'
  exact (congr_B3_of_logEquiv_dual31 hl01 hl02 hl12 hm01 hm02 hm12 hlog3).or (.refl _)

/-- In `negOr3Or l₀ l₁ l₂ l₃`, `l₃` is the unique literal forcing `true`. -/
theorem forcesVal_negOr3Or_iff {β : Type u} {l₀ l₁ l₂ l₃ l : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h03 : l₀.var ≠ l₃.var)
    (h13 : l₁.var ≠ l₃.var) :
    ForcesVal (.or (.not (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)) l₃.toTerm) l true ↔
      l = l₃ := by
  classical
  constructor
  · intro hf
    by_contra hne
    let V : β → Bool := fun b =>
      if b = l.var then l.pol
      else if b = l₃.var then !l₃.pol
      else if b = l₀.var then l₀.pol
      else if b = l₁.var then l₁.pol else false
    have hlT : l.eval V = true := (Lit.eval_eq_true_iff V l).mpr (by simp [V])
    have hl3F : l₃.eval V = false := eval_false_of_ne_override hne (by simp [V])
    have h01T : (l₀.eval V || l₁.eval V) = true := by
      by_cases h0 : l₀.var = l.var
      · have h1 : l₁.var ≠ l.var := fun h => h01 (h0.trans h.symm)
        have : l₁.eval V = true :=
          (Lit.eval_eq_true_iff V l₁).mpr (by simp [V, h1, h13, h01.symm])
        simp [this]
      · have : l₀.eval V = true := (Lit.eval_eq_true_iff V l₀).mpr (by simp [V, h0, h03])
        simp [this]
    have hV := hf.apply V hlT
    simp [Lit.eval_toTerm, hl3F, h01T] at hV
  · rintro rfl
    exact ForcesVal.intro fun V hV => by simp [Lit.eval_toTerm, hV]

/-- Two logically equivalent `negOr3Or` normal forms are `B₃`-equivalent. -/
theorem congr_B3_of_logEquiv_negOr3Or {β : Type u} {l₀ l₁ l₂ l₃ m₀ m₁ m₂ m₃ : Lit β}
    (hl01 : l₀.var ≠ l₁.var) (hl02 : l₀.var ≠ l₂.var) (hl03 : l₀.var ≠ l₃.var)
    (hl12 : l₁.var ≠ l₂.var) (hl13 : l₁.var ≠ l₃.var) (hl23 : l₂.var ≠ l₃.var)
    (hm01 : m₀.var ≠ m₁.var) (hm02 : m₀.var ≠ m₂.var) (hm03 : m₀.var ≠ m₃.var)
    (hm12 : m₁.var ≠ m₂.var) (hm13 : m₁.var ≠ m₃.var) (hm23 : m₂.var ≠ m₃.var)
    (hlog : LogEquiv (.or (.not (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)) l₃.toTerm)
      (.or (.not (.or (.or m₀.toTerm m₁.toTerm) m₂.toTerm)) m₃.toTerm)) :
    CongrEquiv B₃ (.or (.not (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)) l₃.toTerm)
      (.or (.not (.or (.or m₀.toTerm m₁.toTerm) m₂.toTerm)) m₃.toTerm) := by
  classical
  have hl3_eq : l₃ = m₃ :=
    (forcesVal_negOr3Or_iff hm01 hm03 hm13).mp
      ((forcesVal_congr hlog l₃ true).mp
        ((forcesVal_negOr3Or_iff hl01 hl03 hl13).mpr rfl))
  subst hl3_eq
  have hlog3 : LogEquiv (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)
      (.or (.or m₀.toTerm m₁.toTerm) m₂.toTerm) := by
    refine LogEquiv.intro fun V => ?_
    let V' : β → Bool := fun b => if b = l₃.var then !l₃.pol else V b
    have hV' := hlog.eval_eq V'
    have hl3f : l₃.eval V' = false := by cases l₃ <;> simp [V']
    have hlit_eq : ∀ l : Lit β, l.var ≠ l₃.var → l.eval V' = l.eval V := by
      intro l hl; have hv : V' l.var = V l.var := by simp [V', hl]
      cases l <;> simpa using hv
    simp only [Term.eval_or, Term.eval_not, Lit.eval_toTerm, hl3f, Bool.or_false,
      Bool.not_inj_iff, hlit_eq l₀ hl03, hlit_eq l₁ hl13, hlit_eq l₂ hl23,
      hlit_eq m₀ hm03, hlit_eq m₁ hm13, hlit_eq m₂ hm23] at hV'
    simpa [Term.eval_or, Lit.eval_toTerm] using hV'
  exact (((congr_B2_of_logEquiv_or3 hl01 hl02 hl12 hm01 hm02 hm12 hlog3).mono
    B2_subset_B3).not).or (.refl _)

/-- Two literals `x, y` jointly force circuit `c` to `false`. -/
def ForcesPairFalse {β : Type u} (c : BitCircuit β) (x y : Lit β) : Prop :=
  ∀ V : β → Bool, x.eval V = true → y.eval V = true → c.eval V = false

/-- Construct a `ForcesPairFalse` proof. -/
theorem ForcesPairFalse.intro {β : Type u} {c : BitCircuit β} {x y : Lit β}
    (h : ∀ V : β → Bool, x.eval V = true → y.eval V = true → c.eval V = false) :
    ForcesPairFalse c x y := h

/-- Apply a `ForcesPairFalse` hypothesis. -/
theorem ForcesPairFalse.apply {β : Type u} {c : BitCircuit β} {x y : Lit β}
    (h : ForcesPairFalse c x y) (V : β → Bool) (hx : x.eval V = true) (hy : y.eval V = true) :
    c.eval V = false := h V hx hy

/-- `LogEquiv` preserves `ForcesPairFalse`. -/
theorem forcesPairFalse_congr {β : Type u} {c₁ c₂ : BitCircuit β} (h : LogEquiv c₁ c₂)
    (x y : Lit β) : ForcesPairFalse c₁ x y ↔ ForcesPairFalse c₂ x y :=
  ⟨fun hf => ForcesPairFalse.intro fun V hx hy => (h.eval_eq V).symm.trans (hf.apply V hx hy),
   fun hf => ForcesPairFalse.intro fun V hx hy => (h.eval_eq V).trans (hf.apply V hx hy)⟩

/-- For `x.var ≠ y.var`, `x` and `y` jointly force `¬(l₀ ∨ l₁) ∨ ¬(l₂ ∨ l₃)` to `false` iff they
pick one literal from `{l₀, l₁}` and one literal from `{l₂, l₃}`. -/
theorem forcesPairFalse_negOr2NegOr2_iff {β : Type u} {l₀ l₁ l₂ l₃ x y : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var)
    (hxy : x.var ≠ y.var) :
    ForcesPairFalse (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₂.toTerm l₃.toTerm))) x y ↔
      ((x = l₀ ∨ x = l₁) ∧ (y = l₂ ∨ y = l₃)) ∨ ((x = l₂ ∨ x = l₃) ∧ (y = l₀ ∨ y = l₁)) := by
  classical
  constructor
  · intro hf
    -- Helper: if neither `x` nor `y` equals `a` or `b` (`a.var ≠ b.var`), we can make `x, y = T`
    -- and `a, b = F` simultaneously.
    have hsat : ∀ (a b : Lit β), a.var ≠ b.var → x ≠ a → x ≠ b → y ≠ a → y ≠ b →
        ∃ V : β → Bool, x.eval V = true ∧ y.eval V = true ∧
          a.eval V = false ∧ b.eval V = false := by
      intro a b hab hxa hxb hya hyb
      let V : β → Bool := fun v =>
        if v = x.var then x.pol
        else if v = y.var then y.pol
        else if v = a.var then !a.pol
        else if v = b.var then !b.pol else false
      refine ⟨V, (Lit.eval_eq_true_iff V x).mpr (by simp [V]),
        (Lit.eval_eq_true_iff V y).mpr (by simp [V, hxy.symm]), ?_, ?_⟩
      · rw [Lit.eval_eq_false_iff]
        by_cases hax : a.var = x.var
        · have hpol : x.pol = !a.pol := by
            cases hx : x.pol <;> cases ha : a.pol
            · exact (hxa ((Lit.eq_iff x a).mpr ⟨hax.symm, hx.trans ha.symm⟩)).elim
            · rfl
            · rfl
            · exact (hxa ((Lit.eq_iff x a).mpr ⟨hax.symm, hx.trans ha.symm⟩)).elim
          simp [V, hax, hpol]
        · by_cases hay : a.var = y.var
          · have hpol : y.pol = !a.pol := by
              cases hy : y.pol <;> cases ha : a.pol
              · exact (hya ((Lit.eq_iff y a).mpr ⟨hay.symm, hy.trans ha.symm⟩)).elim
              · rfl
              · rfl
              · exact (hya ((Lit.eq_iff y a).mpr ⟨hay.symm, hy.trans ha.symm⟩)).elim
            simp [V, hay, hxy.symm, hpol]
          · simp [V, hax, hay]
      · rw [Lit.eval_eq_false_iff]
        by_cases hbx : b.var = x.var
        · have hpol : x.pol = !b.pol := by
            cases hx : x.pol <;> cases hb : b.pol
            · exact (hxb ((Lit.eq_iff x b).mpr ⟨hbx.symm, hx.trans hb.symm⟩)).elim
            · rfl
            · rfl
            · exact (hxb ((Lit.eq_iff x b).mpr ⟨hbx.symm, hx.trans hb.symm⟩)).elim
          simp [V, hbx, hpol]
        · by_cases hby : b.var = y.var
          · have hpol : y.pol = !b.pol := by
              cases hy : y.pol <;> cases hb : b.pol
              · exact (hyb ((Lit.eq_iff y b).mpr ⟨hby.symm, hy.trans hb.symm⟩)).elim
              · rfl
              · rfl
              · exact (hyb ((Lit.eq_iff y b).mpr ⟨hby.symm, hy.trans hb.symm⟩)).elim
            simp [V, hby, hxy.symm, hpol]
          · simp [V, hbx, hby, hab.symm]
    by_contra hno
    have hdisj : (x ≠ l₀ ∧ x ≠ l₁ ∧ y ≠ l₀ ∧ y ≠ l₁) ∨ (x ≠ l₂ ∧ x ≠ l₃ ∧ y ≠ l₂ ∧ y ≠ l₃) := by
      have hne02 : l₀ ≠ l₂ := fun h => h02 (congrArg Lit.var h)
      have hne03 : l₀ ≠ l₃ := fun h => h03 (congrArg Lit.var h)
      have hne12 : l₁ ≠ l₂ := fun h => h12 (congrArg Lit.var h)
      have hne13 : l₁ ≠ l₃ := fun h => h13 (congrArg Lit.var h)
      by_cases hx01 : x = l₀ ∨ x = l₁
      · right
        have hx23 : x ≠ l₂ ∧ x ≠ l₃ := by
          rcases hx01 with rfl | rfl
          · exact ⟨hne02, hne03⟩
          · exact ⟨hne12, hne13⟩
        have hy23 : y ≠ l₂ ∧ y ≠ l₃ := ⟨fun h => hno (Or.inl ⟨hx01, Or.inl h⟩),
          fun h => hno (Or.inl ⟨hx01, Or.inr h⟩)⟩
        exact ⟨hx23.1, hx23.2, hy23.1, hy23.2⟩
      · push Not at hx01
        by_cases hy01 : y = l₀ ∨ y = l₁
        · right
          have hy23 : y ≠ l₂ ∧ y ≠ l₃ := by
            rcases hy01 with rfl | rfl
            · exact ⟨hne02, hne03⟩
            · exact ⟨hne12, hne13⟩
          have hx23 : x ≠ l₂ ∧ x ≠ l₃ := ⟨fun h => hno (Or.inr ⟨Or.inl h, hy01⟩),
            fun h => hno (Or.inr ⟨Or.inr h, hy01⟩)⟩
          exact ⟨hx23.1, hx23.2, hy23.1, hy23.2⟩
        · push Not at hy01; left; exact ⟨hx01.1, hx01.2, hy01.1, hy01.2⟩
    rcases hdisj with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · obtain ⟨V, hxT, hyT, h0F, h1F⟩ := hsat l₀ l₁ h01 h1 h2 h3 h4
      have hV := hf.apply V hxT hyT
      simp [Lit.eval_toTerm, h0F, h1F] at hV
    · obtain ⟨V, hxT, hyT, h2F, h3F⟩ := hsat l₂ l₃ h23 h1 h2 h3 h4
      have hV := hf.apply V hxT hyT
      simp [Lit.eval_toTerm, h2F, h3F] at hV
  · intro h
    refine ForcesPairFalse.intro fun V hx hy => ?_
    rcases h with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
      simp [Lit.eval_toTerm, hx, hy]

/-- No single literal forces `¬(l₀ ∨ l₁) ∨ ¬(l₂ ∨ l₃)` to `false`. -/
theorem not_forcesVal_negOr2NegOr2_false {β : Type u} {l₀ l₁ l₂ l₃ l : Lit β}
    (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var) (h03 : l₀.var ≠ l₃.var)
    (h12 : l₁.var ≠ l₂.var) (h13 : l₁.var ≠ l₃.var) (h23 : l₂.var ≠ l₃.var) :
    ¬ ForcesVal (.or (.not (.or l₀.toTerm l₁.toTerm))
      (.not (.or l₂.toTerm l₃.toTerm))) l false := by
  classical
  intro hf
  by_cases h01v : l.var = l₀.var ∨ l.var = l₁.var
  · have hl2 : l₂.var ≠ l.var := by
      rcases h01v with h | h <;> rw [h] <;> [exact h02.symm; exact h12.symm]
    have hl3 : l₃.var ≠ l.var := by
      rcases h01v with h | h <;> rw [h] <;> [exact h03.symm; exact h13.symm]
    let V : β → Bool := fun v =>
      if v = l.var then l.pol
      else if v = l₂.var then !l₂.pol else if v = l₃.var then !l₃.pol else false
    have hlT : l.eval V = true := (Lit.eval_eq_true_iff V l).mpr (by simp [V])
    have hl2F : l₂.eval V = false := (Lit.eval_eq_false_iff V l₂).mpr (by simp [V, hl2])
    have hl3F : l₃.eval V = false := (Lit.eval_eq_false_iff V l₃).mpr (by simp [V, hl3, h23.symm])
    have hV := hf.apply V hlT
    simp [Lit.eval_toTerm, hl2F, hl3F] at hV
  · push Not at h01v
    let V : β → Bool := fun v =>
      if v = l.var then l.pol
      else if v = l₀.var then !l₀.pol else if v = l₁.var then !l₁.pol else false
    have hlT : l.eval V = true := (Lit.eval_eq_true_iff V l).mpr (by simp [V])
    have hl0F : l₀.eval V = false := (Lit.eval_eq_false_iff V l₀).mpr (by simp [V, h01v.1.symm])
    have hl1F : l₁.eval V = false :=
      (Lit.eval_eq_false_iff V l₁).mpr (by simp [V, h01v.2.symm, h01.symm])
    have hV := hf.apply V hlT
    simp [Lit.eval_toTerm, hl0F, hl1F] at hV

/-- Two logically equivalent `negOr2NegOr2` normal forms are `B₃`-equivalent. -/
theorem congr_B3_of_logEquiv_negOr2NegOr2 {β : Type u} {l₀ l₁ l₂ l₃ m₀ m₁ m₂ m₃ : Lit β}
    (hl01 : l₀.var ≠ l₁.var) (hl02 : l₀.var ≠ l₂.var) (hl03 : l₀.var ≠ l₃.var)
    (hl12 : l₁.var ≠ l₂.var) (hl13 : l₁.var ≠ l₃.var) (hl23 : l₂.var ≠ l₃.var)
    (hm01 : m₀.var ≠ m₁.var) (hm02 : m₀.var ≠ m₂.var) (hm03 : m₀.var ≠ m₃.var)
    (hm12 : m₁.var ≠ m₂.var) (hm23 : m₂.var ≠ m₃.var)
    (hlog : LogEquiv (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₂.toTerm l₃.toTerm)))
      (.or (.not (.or m₀.toTerm m₁.toTerm)) (.not (.or m₂.toTerm m₃.toTerm)))) :
    CongrEquiv B₃ (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₂.toTerm l₃.toTerm)))
      (.or (.not (.or m₀.toTerm m₁.toTerm)) (.not (.or m₂.toTerm m₃.toTerm))) := by
  have hComm : eqComm ∈ B₃ := Or.inl rfl
  have hpair : ∀ x y : Lit β, x.var ≠ y.var →
      ForcesPairFalse (.or (.not (.or m₀.toTerm m₁.toTerm)) (.not (.or m₂.toTerm m₃.toTerm))) x y →
      ((x = l₀ ∨ x = l₁) ∧ (y = l₂ ∨ y = l₃)) ∨ ((x = l₂ ∨ x = l₃) ∧ (y = l₀ ∨ y = l₁)) :=
    fun x y hxy hf => (forcesPairFalse_negOr2NegOr2_iff hl01 hl02 hl03 hl12 hl13 hl23 hxy).mp
      ((forcesPairFalse_congr hlog x y).mpr hf)
  have hp02 := hpair m₀ m₂ hm02
    (ForcesPairFalse.intro fun V h0 h2 => by simp [Lit.eval_toTerm, h0, h2])
  have hp03 := hpair m₀ m₃ hm03
    (ForcesPairFalse.intro fun V h0 h3 => by simp [Lit.eval_toTerm, h0, h3])
  have hp12 := hpair m₁ m₂ hm12
    (ForcesPairFalse.intro fun V h1 h2 => by simp [Lit.eval_toTerm, h1, h2])
  have hdisj : ∀ l : Lit β, (l = l₀ ∨ l = l₁) → ¬ (l = l₂ ∨ l = l₃) := by
    rintro l (rfl | rfl) (h | h)
    · exact hl02 (congrArg Lit.var h)
    · exact hl03 (congrArg Lit.var h)
    · exact hl12 (congrArg Lit.var h)
    · exact hl13 (congrArg Lit.var h)
  have hpair_congr : ∀ (a b c d : Lit β), c.var ≠ d.var →
      (c = a ∨ c = b) → (d = a ∨ d = b) →
      CongrEquiv B₃ (.or a.toTerm b.toTerm) (.or c.toTerm d.toTerm) := by
    intro a b c d hcd hc hd
    rcases hc with rfl | rfl <;> rcases hd with h | h
    · exact (hcd (congrArg Lit.var h.symm)).elim
    · rw [h]; exact .refl _
    · rw [h]; exact congr_comm hComm _ _
    · exact (hcd (congrArg Lit.var h.symm)).elim
  rcases hp02 with ⟨hm0, hm2⟩ | ⟨hm0, hm2⟩
  · have hm3 : m₃ = l₂ ∨ m₃ = l₃ := by
      rcases hp03 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact (hdisj m₀ hm0 h).elim
    have hm1 : m₁ = l₀ ∨ m₁ = l₁ := by
      rcases hp12 with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · exact (hdisj m₂ h hm2).elim
    exact (hpair_congr l₀ l₁ m₀ m₁ hm01 hm0 hm1).not.or (hpair_congr l₂ l₃ m₂ m₃ hm23 hm2 hm3).not
  · have hm3 : m₃ = l₀ ∨ m₃ = l₁ := by
      rcases hp03 with ⟨h, _⟩ | ⟨_, h⟩
      · exact (hdisj m₀ h hm0).elim
      · exact h
    have hm1 : m₁ = l₂ ∨ m₁ = l₃ := by
      rcases hp12 with ⟨_, h⟩ | ⟨h, _⟩
      · exact (hdisj m₂ hm2 h).elim
      · exact h
    exact (congr_comm hComm _ _).trans
      ((hpair_congr l₂ l₃ m₀ m₁ hm01 hm0 hm1).not.or (hpair_congr l₀ l₁ m₂ m₃ hm23 hm2 hm3).not)

/-! ### Full Separation Across All 21 `IsNF3Repair` Shapes and Repaired Completeness -/

private theorem not_logEquiv_of_trueCount3 {β : Type u} {c₁ c₂ : BitCircuit β}
    {u₀ u₁ u₂ v₀ v₁ v₂ : β} {k₁ k₂ : ℕ}
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hv01 : v₀ ≠ v₁) (hv02 : v₀ ≠ v₂) (hv12 : v₁ ≠ v₂)
    (he1 : ∀ v, IsEssentialVar c₁ v ↔ v = u₀ ∨ v = u₁ ∨ v = u₂)
    (he2 : ∀ v, IsEssentialVar c₂ v ↔ v = v₀ ∨ v = v₁ ∨ v = v₂)
    (hk1 : trueCount3 c₁ u₀ u₁ u₂ = k₁) (hk2 : trueCount3 c₂ v₀ v₁ v₂ = k₂) (hne : k₁ ≠ k₂) :
    ¬ LogEquiv c₁ c₂ := by
  intro hlg
  have hv0' : v₀ = u₀ ∨ v₀ = u₁ ∨ v₀ = u₂ :=
    (he1 v₀).mp ((isEssentialVar_congr hlg v₀).mpr ((he2 v₀).mpr (Or.inl rfl)))
  have hv1' : v₁ = u₀ ∨ v₁ = u₁ ∨ v₁ = u₂ :=
    (he1 v₁).mp ((isEssentialVar_congr hlg v₁).mpr ((he2 v₁).mpr (Or.inr (Or.inl rfl))))
  have hv2' : v₂ = u₀ ∨ v₂ = u₁ ∨ v₂ = u₂ :=
    (he1 v₂).mp ((isEssentialVar_congr hlg v₂).mpr ((he2 v₂).mpr (Or.inr (Or.inr rfl))))
  have h1 := trueCount3_congr hlg v₀ v₁ v₂
  rw [trueCount3_perm c₁ hu01 hu02 hu12 hv01 hv02 hv12 hv0' hv1' hv2', hk1, hk2] at h1
  exact hne h1

private theorem not_logEquiv_of_trueCount4 {β : Type u} {c₁ c₂ : BitCircuit β}
    {u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : β} {k₁ k₂ : ℕ}
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu03 : u₀ ≠ u₃)
    (hu12 : u₁ ≠ u₂) (hu13 : u₁ ≠ u₃) (hu23 : u₂ ≠ u₃)
    (hv01 : v₀ ≠ v₁) (hv02 : v₀ ≠ v₂) (hv03 : v₀ ≠ v₃)
    (hv12 : v₁ ≠ v₂) (hv13 : v₁ ≠ v₃) (hv23 : v₂ ≠ v₃)
    (he1 : ∀ v, IsEssentialVar c₁ v ↔ v = u₀ ∨ v = u₁ ∨ v = u₂ ∨ v = u₃)
    (he2 : ∀ v, IsEssentialVar c₂ v ↔ v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃)
    (hk1 : trueCount4 c₁ u₀ u₁ u₂ u₃ = k₁) (hk2 : trueCount4 c₂ v₀ v₁ v₂ v₃ = k₂) (hne : k₁ ≠ k₂) :
    ¬ LogEquiv c₁ c₂ := by
  intro hlg
  have hv0' : v₀ = u₀ ∨ v₀ = u₁ ∨ v₀ = u₂ ∨ v₀ = u₃ :=
    (he1 v₀).mp ((isEssentialVar_congr hlg v₀).mpr ((he2 v₀).mpr (Or.inl rfl)))
  have hv1' : v₁ = u₀ ∨ v₁ = u₁ ∨ v₁ = u₂ ∨ v₁ = u₃ :=
    (he1 v₁).mp ((isEssentialVar_congr hlg v₁).mpr ((he2 v₁).mpr (Or.inr (Or.inl rfl))))
  have hv2' : v₂ = u₀ ∨ v₂ = u₁ ∨ v₂ = u₂ ∨ v₂ = u₃ :=
    (he1 v₂).mp ((isEssentialVar_congr hlg v₂).mpr ((he2 v₂).mpr (Or.inr (Or.inr (Or.inl rfl)))))
  have hv3' : v₃ = u₀ ∨ v₃ = u₁ ∨ v₃ = u₂ ∨ v₃ = u₃ :=
    (he1 v₃).mp ((isEssentialVar_congr hlg v₃).mpr ((he2 v₃).mpr (Or.inr (Or.inr (Or.inr rfl)))))
  have h1 := trueCount4_congr hlg v₀ v₁ v₂ v₃
  rw [trueCount4_perm c₁ hu01 hu02 hu03 hu12 hu13 hu23 hv01 hv02 hv03 hv12 hv13 hv23
    hv0' hv1' hv2' hv3', hk1, hk2] at h1
  exact hne h1

/-- Extract the 4-variable signature `(u₀, u₁, u₂, u₃, tc4)` of any `IsNF3Pos4` circuit. -/
private theorem isNF3Pos4_info {β : Type u} {n : BitCircuit β} (hn : IsNF3Pos4 n) :
    ∃ (u₀ u₁ u₂ u₃ : β) (k : ℕ),
      u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₀ ≠ u₃ ∧ u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ ∧
      (∀ v, IsEssentialVar n v ↔ v = u₀ ∨ v = u₁ ∨ v = u₂ ∨ v = u₃) ∧
      7 ≤ k ∧ trueCount4 n u₀ u₁ u₂ u₃ = k := by
  cases hn with
  | or4 l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23 =>
    exact ⟨_, _, _, _, 15, h01, h02, h03, h12, h13, h23,
      isEssentialVar_or4_iff h01 h02 h03 h12 h13 h23, by decide,
      trueCount4_or4 h01 h02 h03 h12 h13 h23⟩
  | negOr2Or2 l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23 =>
    exact ⟨_, _, _, _, 13, h01, h02, h03, h12, h13, h23,
      isEssentialVar_negOr2Or2_iff h01 h02 h03 h12 h13 h23, by decide,
      trueCount4_negOr2Or2 h01 h02 h03 h12 h13 h23⟩
  | dual31Or l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23 =>
    exact ⟨_, _, _, _, 11, h01, h02, h03, h12, h13, h23,
      isEssentialVar_dual31Or_iff h01 h02 h03 h12 h13 h23, by decide,
      trueCount4_dual31Or h01 h02 h03 h12 h13 h23⟩
  | negOr3Or l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23 =>
    exact ⟨_, _, _, _, 9, h01, h02, h03, h12, h13, h23,
      isEssentialVar_negOr3Or_iff h01 h02 h03 h12 h13 h23, by decide,
      trueCount4_negOr3Or h01 h02 h03 h12 h13 h23⟩
  | negOr2NegOr2 l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23 =>
    exact ⟨_, _, _, _, 7, h01, h02, h03, h12, h13, h23,
      isEssentialVar_negOr2NegOr2_iff h01 h02 h03 h12 h13 h23, by decide,
      trueCount4_negOr2NegOr2 h01 h02 h03 h12 h13 h23⟩

/-- Pairwise separation of all 5 positive 4-variable `IsNF3Pos4` shapes modulo `B₃`. -/
theorem sep_NF3Pos4 {β : Type u} {n₁ n₂ : BitCircuit β}
    (h₁ : IsNF3Pos4 n₁) (h₂ : IsNF3Pos4 n₂) (hlog : LogEquiv n₁ n₂) : CongrEquiv B₃ n₁ n₂ := by
  cases h₁ with
  | or4 l₀ l₁ l₂ l₃ hl01 hl02 hl03 hl12 hl13 hl23 =>
    cases h₂ with
    | or4 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact congr_B3_of_logEquiv_or4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 hlog
    | negOr2Or2 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_or4_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr2Or2_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_or4 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr2Or2 hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | dual31Or m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_or4_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_dual31Or_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_or4 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_dual31Or hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | negOr3Or m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_or4_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr3Or_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_or4 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr3Or hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | negOr2NegOr2 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_or4_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr2NegOr2_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_or4 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr2NegOr2 hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
  | negOr2Or2 l₀ l₁ l₂ l₃ hl01 hl02 hl03 hl12 hl13 hl23 =>
    cases h₂ with
    | or4 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_negOr2Or2_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_or4_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr2Or2 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_or4 hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | negOr2Or2 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact congr_B3_of_logEquiv_negOr2Or2 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 hlog
    | dual31Or m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_negOr2Or2_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_dual31Or_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr2Or2 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_dual31Or hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | negOr3Or m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_negOr2Or2_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr3Or_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr2Or2 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr3Or hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | negOr2NegOr2 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_negOr2Or2_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr2NegOr2_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr2Or2 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr2NegOr2 hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
  | dual31Or l₀ l₁ l₂ l₃ hl01 hl02 hl03 hl12 hl13 hl23 =>
    cases h₂ with
    | or4 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_dual31Or_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_or4_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_dual31Or hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_or4 hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | negOr2Or2 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_dual31Or_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr2Or2_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_dual31Or hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr2Or2 hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | dual31Or m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact congr_B3_of_logEquiv_dual31Or hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 hlog
    | negOr3Or m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_dual31Or_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr3Or_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_dual31Or hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr3Or hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | negOr2NegOr2 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_dual31Or_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr2NegOr2_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_dual31Or hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr2NegOr2 hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
  | negOr3Or l₀ l₁ l₂ l₃ hl01 hl02 hl03 hl12 hl13 hl23 =>
    cases h₂ with
    | or4 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_negOr3Or_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_or4_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr3Or hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_or4 hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | negOr2Or2 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_negOr3Or_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr2Or2_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr3Or hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr2Or2 hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | dual31Or m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_negOr3Or_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_dual31Or_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr3Or hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_dual31Or hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | negOr3Or m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact congr_B3_of_logEquiv_negOr3Or hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 hlog
    | negOr2NegOr2 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23 (isEssentialVar_negOr3Or_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr2NegOr2_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr3Or hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr2NegOr2 hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
  | negOr2NegOr2 l₀ l₁ l₂ l₃ hl01 hl02 hl03 hl12 hl13 hl23 =>
    cases h₂ with
    | or4 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23
        (isEssentialVar_negOr2NegOr2_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_or4_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr2NegOr2 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_or4 hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | negOr2Or2 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23
        (isEssentialVar_negOr2NegOr2_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr2Or2_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr2NegOr2 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr2Or2 hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | dual31Or m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23
        (isEssentialVar_negOr2NegOr2_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_dual31Or_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr2NegOr2 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_dual31Or hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | negOr3Or m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact (not_logEquiv_of_trueCount4 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm13 hm23
        (isEssentialVar_negOr2NegOr2_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr3Or_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr2NegOr2 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr3Or hm01 hm02 hm03 hm12 hm13 hm23) (by decide) hlog).elim
    | negOr2NegOr2 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 _ hm23 =>
      exact congr_B3_of_logEquiv_negOr2NegOr2 hl01 hl02 hl03 hl12 hl13 hl23
        hm01 hm02 hm03 hm12 hm23 hlog

/-- No positive 4-variable shape `IsNF3Pos4` is logically equivalent to a negated 4-variable
shape `.not (IsNF3Pos4)`. -/
theorem not_logEquiv_pos4_neg4 {β : Type u} {n₁ n₂ : BitCircuit β}
    (h₁ : IsNF3Pos4 n₁) (h₂ : IsNF3Pos4 n₂) : ¬ LogEquiv n₁ (.not n₂) := by
  intro hlog
  -- Handle the 2 weight-tie pairs (`9` vs `9` and `7` vs `7`) via `ForcesVal`.
  have htie : ∀ {l₀ l₁ l₂ l₃ m₀ m₁ m₂ m₃ : Lit β},
      l₀.var ≠ l₁.var → l₀.var ≠ l₃.var → l₁.var ≠ l₃.var →
      m₀.var ≠ m₁.var → m₀.var ≠ m₂.var → m₀.var ≠ m₃.var →
      m₁.var ≠ m₂.var → m₁.var ≠ m₃.var → m₂.var ≠ m₃.var →
      ¬ LogEquiv (.or (.not (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)) l₃.toTerm)
        (.not (.or (.not (.or m₀.toTerm m₁.toTerm)) (.not (.or m₂.toTerm m₃.toTerm)))) := by
    intro l₀ l₁ l₂ l₃ m₀ m₁ m₂ m₃ hl01 hl03 hl13 hm01 hm02 hm03 hm12 hm13 hm23 hlg
    have hf : ForcesVal (.not (.or (.not (.or m₀.toTerm m₁.toTerm))
        (.not (.or m₂.toTerm m₃.toTerm)))) l₃ true :=
      (forcesVal_congr hlg l₃ true).mp ((forcesVal_negOr3Or_iff hl01 hl03 hl13).mpr rfl)
    have hf' : ForcesVal (.or (.not (.or m₀.toTerm m₁.toTerm))
        (.not (.or m₂.toTerm m₃.toTerm))) l₃ false :=
      ForcesVal.intro fun V hV => by
        have h0 := hf.apply V hV
        simp only [Term.eval_not, Bool.not_eq_true'] at h0
        exact h0
    exact not_forcesVal_negOr2NegOr2_false hm01 hm02 hm03 hm12 hm13 hm23 hf'
  have hdiff : ∀ {u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ : β} {k₁ k₂ : ℕ},
      u₀ ≠ u₁ → u₀ ≠ u₂ → u₀ ≠ u₃ → u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
      v₀ ≠ v₁ → v₀ ≠ v₂ → v₀ ≠ v₃ → v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ →
      (∀ v, IsEssentialVar n₁ v ↔ v = u₀ ∨ v = u₁ ∨ v = u₂ ∨ v = u₃) →
      (∀ v, IsEssentialVar n₂ v ↔ v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃) →
      trueCount4 n₁ u₀ u₁ u₂ u₃ = k₁ → trueCount4 n₂ v₀ v₁ v₂ v₃ = k₂ → k₁ + k₂ ≠ 16 → False := by
    intro u₀ u₁ u₂ u₃ v₀ v₁ v₂ v₃ k₁ k₂ hu01 hu02 hu03 hu12 hu13 hu23
      hv01 hv02 hv03 hv12 hv13 hv23 he1 he2 hk1 hk2 hsum
    have hnot : trueCount4 (.not n₂) v₀ v₁ v₂ v₃ = 16 - k₂ := by
      have := trueCount4_not n₂ v₀ v₁ v₂ v₃; omega
    have hne : k₁ ≠ 16 - k₂ := by
      have := trueCount4_not n₂ v₀ v₁ v₂ v₃; omega
    exact not_logEquiv_of_trueCount4 hu01 hu02 hu03 hu12 hu13 hu23
      hv01 hv02 hv03 hv12 hv13 hv23 he1 (fun v => (isEssentialVar_not_iff n₂ v).trans (he2 v))
      hk1 hnot hne hlog
  cases h₁ with
  | negOr3Or l₀ l₁ l₂ l₃ hl01 hl02 hl03 hl12 hl13 hl23 =>
    cases h₂ with
    | negOr2NegOr2 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact htie hl01 hl03 hl13 hm01 hm02 hm03 hm12 hm13 hm23 hlog
    | or4 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact hdiff hl01 hl02 hl03 hl12 hl13 hl23 hm01 hm02 hm03 hm12 hm13 hm23
        (isEssentialVar_negOr3Or_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_or4_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr3Or hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_or4 hm01 hm02 hm03 hm12 hm13 hm23) (by decide)
    | negOr2Or2 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact hdiff hl01 hl02 hl03 hl12 hl13 hl23 hm01 hm02 hm03 hm12 hm13 hm23
        (isEssentialVar_negOr3Or_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr2Or2_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr3Or hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr2Or2 hm01 hm02 hm03 hm12 hm13 hm23) (by decide)
    | dual31Or m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact hdiff hl01 hl02 hl03 hl12 hl13 hl23 hm01 hm02 hm03 hm12 hm13 hm23
        (isEssentialVar_negOr3Or_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_dual31Or_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr3Or hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_dual31Or hm01 hm02 hm03 hm12 hm13 hm23) (by decide)
    | negOr3Or m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact hdiff hl01 hl02 hl03 hl12 hl13 hl23 hm01 hm02 hm03 hm12 hm13 hm23
        (isEssentialVar_negOr3Or_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr3Or_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr3Or hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr3Or hm01 hm02 hm03 hm12 hm13 hm23) (by decide)
  | negOr2NegOr2 l₀ l₁ l₂ l₃ hl01 hl02 hl03 hl12 hl13 hl23 =>
    cases h₂ with
    | negOr3Or m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      have hlog' : LogEquiv (.or (.not (.or (.or m₀.toTerm m₁.toTerm) m₂.toTerm)) m₃.toTerm)
          (.not (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₂.toTerm l₃.toTerm)))) :=
        LogEquiv.intro fun V => by
          have hV := hlog.eval_eq V
          simp only [Term.eval_not] at hV ⊢
          rw [hV, Bool.not_not]
      exact htie hm01 hm03 hm13 hl01 hl02 hl03 hl12 hl13 hl23 hlog'
    | or4 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact hdiff hl01 hl02 hl03 hl12 hl13 hl23 hm01 hm02 hm03 hm12 hm13 hm23
        (isEssentialVar_negOr2NegOr2_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_or4_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr2NegOr2 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_or4 hm01 hm02 hm03 hm12 hm13 hm23) (by decide)
    | negOr2Or2 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact hdiff hl01 hl02 hl03 hl12 hl13 hl23 hm01 hm02 hm03 hm12 hm13 hm23
        (isEssentialVar_negOr2NegOr2_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr2Or2_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr2NegOr2 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr2Or2 hm01 hm02 hm03 hm12 hm13 hm23) (by decide)
    | dual31Or m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact hdiff hl01 hl02 hl03 hl12 hl13 hl23 hm01 hm02 hm03 hm12 hm13 hm23
        (isEssentialVar_negOr2NegOr2_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_dual31Or_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr2NegOr2 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_dual31Or hm01 hm02 hm03 hm12 hm13 hm23) (by decide)
    | negOr2NegOr2 m₀ m₁ m₂ m₃ hm01 hm02 hm03 hm12 hm13 hm23 =>
      exact hdiff hl01 hl02 hl03 hl12 hl13 hl23 hm01 hm02 hm03 hm12 hm13 hm23
        (isEssentialVar_negOr2NegOr2_iff hl01 hl02 hl03 hl12 hl13 hl23)
        (isEssentialVar_negOr2NegOr2_iff hm01 hm02 hm03 hm12 hm13 hm23)
        (trueCount4_negOr2NegOr2 hl01 hl02 hl03 hl12 hl13 hl23)
        (trueCount4_negOr2NegOr2 hm01 hm02 hm03 hm12 hm13 hm23) (by decide)
  | or4 l₀ l₁ l₂ l₃ hl01 hl02 hl03 hl12 hl13 hl23 =>
    obtain ⟨v₀, v₁, v₂, v₃, k₂, hv01, hv02, hv03, hv12, hv13, hv23, he2, hk2_ge, hk2⟩ :=
      isNF3Pos4_info h₂
    exact hdiff hl01 hl02 hl03 hl12 hl13 hl23 hv01 hv02 hv03 hv12 hv13 hv23
      (isEssentialVar_or4_iff hl01 hl02 hl03 hl12 hl13 hl23) he2
      (trueCount4_or4 hl01 hl02 hl03 hl12 hl13 hl23) hk2 (by omega)
  | negOr2Or2 l₀ l₁ l₂ l₃ hl01 hl02 hl03 hl12 hl13 hl23 =>
    obtain ⟨v₀, v₁, v₂, v₃, k₂, hv01, hv02, hv03, hv12, hv13, hv23, he2, hk2_ge, hk2⟩ :=
      isNF3Pos4_info h₂
    exact hdiff hl01 hl02 hl03 hl12 hl13 hl23 hv01 hv02 hv03 hv12 hv13 hv23
      (isEssentialVar_negOr2Or2_iff hl01 hl02 hl03 hl12 hl13 hl23) he2
      (trueCount4_negOr2Or2 hl01 hl02 hl03 hl12 hl13 hl23) hk2 (by omega)
  | dual31Or l₀ l₁ l₂ l₃ hl01 hl02 hl03 hl12 hl13 hl23 =>
    obtain ⟨v₀, v₁, v₂, v₃, k₂, hv01, hv02, hv03, hv12, hv13, hv23, he2, hk2_ge, hk2⟩ :=
      isNF3Pos4_info h₂
    exact hdiff hl01 hl02 hl03 hl12 hl13 hl23 hv01 hv02 hv03 hv12 hv13 hv23
      (isEssentialVar_dual31Or_iff hl01 hl02 hl03 hl12 hl13 hl23) he2
      (trueCount4_dual31Or hl01 hl02 hl03 hl12 hl13 hl23) hk2 (by omega)

/-- Auxiliary partition of `IsNF3Repair` into essential-variable buckets `≤ 2`, `3`, and `4`. -/
private inductive Bucket3 {β : Type u} : BitCircuit β → Prop
  | or3 (l₀ l₁ l₂ : Lit β) (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var)
      (h12 : l₁.var ≠ l₂.var) : Bucket3 (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)
  | notOr3 (l₀ l₁ l₂ : Lit β) (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var)
      (h12 : l₁.var ≠ l₂.var) : Bucket3 (.not (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm))
  | negOr2Or (l₀ l₁ l₂ : Lit β) (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var)
      (h12 : l₁.var ≠ l₂.var) : Bucket3 (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm)
  | dual31 (l₀ l₁ l₂ : Lit β) (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var)
      (h12 : l₁.var ≠ l₂.var) :
      Bucket3 (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.toTerm l₂.toTerm)))
  | mux34 (l₀ l₁ l₂ : Lit β) (h01 : l₀.var ≠ l₁.var) (h02 : l₀.var ≠ l₂.var)
      (h12 : l₁.var ≠ l₂.var) :
      Bucket3 (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.flip.toTerm l₂.toTerm)))

private theorem sep_bucket3 {β : Type u} {n₁ n₂ : BitCircuit β}
    (h₁ : Bucket3 n₁) (h₂ : Bucket3 n₂) (hlog : LogEquiv n₁ n₂) : CongrEquiv B₃ n₁ n₂ := by
  cases h₁ with
  | or3 l₀ l₁ l₂ hl01 hl02 hl12 =>
    cases h₂ with
    | or3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (congr_B2_of_logEquiv_or3 hl01 hl02 hl12 hm01 hm02 hm12 hlog).mono B2_subset_B3
    | notOr3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_or3_iff hl01 hl02 hl12)
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff hm01 hm02 hm12 v))
        (trueCount3_or3 hl01 hl02 hl12) (trueCount3_notOr3 hm01 hm02 hm12) (by decide) hlog).elim
    | negOr2Or m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_or3_iff hl01 hl02 hl12) (isEssentialVar_negOr2Or_iff hm01 hm02 hm12)
        (trueCount3_or3 hl01 hl02 hl12) (trueCount3_negOr2Or hm01 hm02 hm12) (by decide) hlog).elim
    | dual31 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_or3_iff hl01 hl02 hl12) (isEssentialVar_dual31_iff hm01 hm02 hm12)
        (trueCount3_or3 hl01 hl02 hl12) (trueCount3_dual31 hm01 hm02 hm12) (by decide) hlog).elim
    | mux34 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_or3_iff hl01 hl02 hl12) (isEssentialVar_mux34_iff hm01 hm02 hm12)
        (trueCount3_or3 hl01 hl02 hl12) (trueCount3_mux34 hm01 hm02 hm12) (by decide) hlog).elim
  | notOr3 l₀ l₁ l₂ hl01 hl02 hl12 =>
    cases h₂ with
    | or3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff hl01 hl02 hl12 v))
        (isEssentialVar_or3_iff hm01 hm02 hm12)
        (trueCount3_notOr3 hl01 hl02 hl12) (trueCount3_or3 hm01 hm02 hm12) (by decide) hlog).elim
    | notOr3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact ((congr_B2_of_logEquiv_or3 hl01 hl02 hl12 hm01 hm02 hm12
        (logEquiv_of_not hlog)).mono B2_subset_B3).not
    | negOr2Or m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff hl01 hl02 hl12 v))
        (isEssentialVar_negOr2Or_iff hm01 hm02 hm12)
        (trueCount3_notOr3 hl01 hl02 hl12) (trueCount3_negOr2Or hm01 hm02 hm12)
        (by decide) hlog).elim
    | dual31 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff hl01 hl02 hl12 v))
        (isEssentialVar_dual31_iff hm01 hm02 hm12)
        (trueCount3_notOr3 hl01 hl02 hl12) (trueCount3_dual31 hm01 hm02 hm12) (by decide) hlog).elim
    | mux34 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff hl01 hl02 hl12 v))
        (isEssentialVar_mux34_iff hm01 hm02 hm12)
        (trueCount3_notOr3 hl01 hl02 hl12) (trueCount3_mux34 hm01 hm02 hm12) (by decide) hlog).elim
  | negOr2Or l₀ l₁ l₂ hl01 hl02 hl12 =>
    cases h₂ with
    | or3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_negOr2Or_iff hl01 hl02 hl12) (isEssentialVar_or3_iff hm01 hm02 hm12)
        (trueCount3_negOr2Or hl01 hl02 hl12) (trueCount3_or3 hm01 hm02 hm12) (by decide) hlog).elim
    | notOr3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_negOr2Or_iff hl01 hl02 hl12)
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff hm01 hm02 hm12 v))
        (trueCount3_negOr2Or hl01 hl02 hl12) (trueCount3_notOr3 hm01 hm02 hm12)
        (by decide) hlog).elim
    | negOr2Or m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (congr_B2_of_logEquiv_negOr2Or hl01 hl02 hl12 hm01 hm02 hm12 hlog).mono B2_subset_B3
    | dual31 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_negOr2Or_iff hl01 hl02 hl12) (isEssentialVar_dual31_iff hm01 hm02 hm12)
        (trueCount3_negOr2Or hl01 hl02 hl12) (trueCount3_dual31 hm01 hm02 hm12)
        (by decide) hlog).elim
    | mux34 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_negOr2Or_iff hl01 hl02 hl12) (isEssentialVar_mux34_iff hm01 hm02 hm12)
        (trueCount3_negOr2Or hl01 hl02 hl12) (trueCount3_mux34 hm01 hm02 hm12)
        (by decide) hlog).elim
  | dual31 l₀ l₁ l₂ hl01 hl02 hl12 =>
    cases h₂ with
    | or3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_dual31_iff hl01 hl02 hl12) (isEssentialVar_or3_iff hm01 hm02 hm12)
        (trueCount3_dual31 hl01 hl02 hl12) (trueCount3_or3 hm01 hm02 hm12) (by decide) hlog).elim
    | notOr3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_dual31_iff hl01 hl02 hl12)
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff hm01 hm02 hm12 v))
        (trueCount3_dual31 hl01 hl02 hl12) (trueCount3_notOr3 hm01 hm02 hm12) (by decide) hlog).elim
    | negOr2Or m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_dual31_iff hl01 hl02 hl12) (isEssentialVar_negOr2Or_iff hm01 hm02 hm12)
        (trueCount3_dual31 hl01 hl02 hl12) (trueCount3_negOr2Or hm01 hm02 hm12)
        (by decide) hlog).elim
    | dual31 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact congr_B3_of_logEquiv_dual31 hl01 hl02 hl12 hm01 hm02 hm12 hlog
    | mux34 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_dual31_iff hl01 hl02 hl12) (isEssentialVar_mux34_iff hm01 hm02 hm12)
        (trueCount3_dual31 hl01 hl02 hl12) (trueCount3_mux34 hm01 hm02 hm12) (by decide) hlog).elim
  | mux34 l₀ l₁ l₂ hl01 hl02 hl12 =>
    cases h₂ with
    | or3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_mux34_iff hl01 hl02 hl12) (isEssentialVar_or3_iff hm01 hm02 hm12)
        (trueCount3_mux34 hl01 hl02 hl12) (trueCount3_or3 hm01 hm02 hm12) (by decide) hlog).elim
    | notOr3 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_mux34_iff hl01 hl02 hl12)
        (fun v => (isEssentialVar_not_iff _ v).trans (isEssentialVar_or3_iff hm01 hm02 hm12 v))
        (trueCount3_mux34 hl01 hl02 hl12) (trueCount3_notOr3 hm01 hm02 hm12) (by decide) hlog).elim
    | negOr2Or m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_mux34_iff hl01 hl02 hl12) (isEssentialVar_negOr2Or_iff hm01 hm02 hm12)
        (trueCount3_mux34 hl01 hl02 hl12) (trueCount3_negOr2Or hm01 hm02 hm12)
        (by decide) hlog).elim
    | dual31 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact (not_logEquiv_of_trueCount3 hl01 hl02 hl12 hm01 hm02 hm12
        (isEssentialVar_mux34_iff hl01 hl02 hl12) (isEssentialVar_dual31_iff hm01 hm02 hm12)
        (trueCount3_mux34 hl01 hl02 hl12) (trueCount3_dual31 hm01 hm02 hm12) (by decide) hlog).elim
    | mux34 m₀ m₁ m₂ hm01 hm02 hm12 =>
      exact congr_B3_of_logEquiv_mux34 hl01 hl02 hl12 hm01 hm02 hm12 hlog

private inductive Bucket2 {β : Type u} : BitCircuit β → Prop
  | nf1 {n : BitCircuit β} (h : IsNF1 n) : Bucket2 n
  | xor2 (l₀ l₁ : Lit β) (h01 : l₀.var ≠ l₁.var) :
      Bucket2 (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.flip.toTerm l₁.flip.toTerm)))

private inductive Bucket4 {β : Type u} : BitCircuit β → Prop
  | pos {n : BitCircuit β} (h : IsNF3Pos4 n) : Bucket4 n
  | neg {n : BitCircuit β} (h : IsNF3Pos4 n) : Bucket4 (.not n)

private theorem sep_bucket2 {β : Type u} {n₁ n₂ : BitCircuit β}
    (h₁ : Bucket2 n₁) (h₂ : Bucket2 n₂) (hlog : LogEquiv n₁ n₂) : CongrEquiv B₃ n₁ n₂ := by
  cases h₁ with
  | nf1 ha =>
    cases h₂ with
    | nf1 hb => exact (sep_NF1 ha hb hlog).mono (B1_subset_B2.trans B2_subset_B3)
    | xor2 _ _ h01 => exact (not_logEquiv_nf1_xor2 ha h01 hlog).elim
  | xor2 l₀ l₁ hl =>
    cases h₂ with
    | nf1 hb => exact (not_logEquiv_nf1_xor2 hb hl (logEquiv_symm hlog)).elim
    | xor2 m₀ m₁ hm => exact congr_B3_of_logEquiv_xor2 hl hm hlog

private theorem sep_bucket4 {β : Type u} {n₁ n₂ : BitCircuit β}
    (h₁ : Bucket4 n₁) (h₂ : Bucket4 n₂) (hlog : LogEquiv n₁ n₂) : CongrEquiv B₃ n₁ n₂ := by
  cases h₁ with
  | pos ha =>
    cases h₂ with
    | pos hb => exact sep_NF3Pos4 ha hb hlog
    | neg hb => exact (not_logEquiv_pos4_neg4 ha hb hlog).elim
  | neg ha =>
    cases h₂ with
    | pos hb => exact (not_logEquiv_pos4_neg4 hb ha (logEquiv_symm hlog)).elim
    | neg hb => exact (sep_NF3Pos4 ha hb (logEquiv_of_not hlog)).not

private theorem bucket2_bvars_le {β : Type u} [DecidableEq β] {n : BitCircuit β}
    (h : Bucket2 n) : n.bvars.card ≤ 2 := by
  cases h with
  | nf1 h1 =>
    have hsz : n.size ≤ 1 := by
      cases h1 with
      | nf0 h0 => cases h0 <;> simp
      | or2 _ _ _ | notOr2 _ _ _ => simp
    have := Term.card_bvars_le_size_add_one n; omega
  | xor2 l₀ l₁ _ =>
    have hsub : (Term.or (.not (.or l₀.toTerm l₁.toTerm))
        (.not (.or l₀.flip.toTerm l₁.flip.toTerm))).bvars ⊆ {l₀.var, l₁.var} := by
      intro x hx
      simp [lit_bvars_toTerm'] at hx ⊢; tauto
    calc _ ≤ ({l₀.var, l₁.var} : Finset β).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

private theorem bucket3_bvars_le {β : Type u} [DecidableEq β] {n : BitCircuit β}
    (h : Bucket3 n) : n.bvars.card ≤ 3 := by
  cases h with
  | or3 l₀ l₁ l₂ _ _ _ | notOr3 l₀ l₁ l₂ _ _ _ | negOr2Or l₀ l₁ l₂ _ _ _
  | dual31 l₀ l₁ l₂ _ _ _ | mux34 l₀ l₁ l₂ _ _ _ =>
    refine le_trans (Finset.card_le_card (t := {l₀.var, l₁.var, l₂.var}) ?_) Finset.card_le_three
    intro x hx
    simp [lit_bvars_toTerm'] at hx ⊢; tauto

private theorem bucket3_three_ess {β : Type u} {n : BitCircuit β} (h : Bucket3 n) :
    ∃ v₀ v₁ v₂ : β, v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂ ∧
      IsEssentialVar n v₀ ∧ IsEssentialVar n v₁ ∧ IsEssentialVar n v₂ := by
  cases h with
  | or3 l₀ l₁ l₂ h01 h02 h12 =>
    exact ⟨_, _, _, h01, h02, h12, (isEssentialVar_or3_iff h01 h02 h12 _).mpr (Or.inl rfl),
      (isEssentialVar_or3_iff h01 h02 h12 _).mpr (Or.inr (Or.inl rfl)),
      (isEssentialVar_or3_iff h01 h02 h12 _).mpr (Or.inr (Or.inr rfl))⟩
  | notOr3 l₀ l₁ l₂ h01 h02 h12 =>
    exact ⟨_, _, _, h01, h02, h12,
      (isEssentialVar_not_iff _ _).mpr ((isEssentialVar_or3_iff h01 h02 h12 _).mpr (Or.inl rfl)),
      (isEssentialVar_not_iff _ _).mpr
        ((isEssentialVar_or3_iff h01 h02 h12 _).mpr (Or.inr (Or.inl rfl))),
      (isEssentialVar_not_iff _ _).mpr
        ((isEssentialVar_or3_iff h01 h02 h12 _).mpr (Or.inr (Or.inr rfl)))⟩
  | negOr2Or l₀ l₁ l₂ h01 h02 h12 =>
    exact ⟨_, _, _, h01, h02, h12, (isEssentialVar_negOr2Or_iff h01 h02 h12 _).mpr (Or.inl rfl),
      (isEssentialVar_negOr2Or_iff h01 h02 h12 _).mpr (Or.inr (Or.inl rfl)),
      (isEssentialVar_negOr2Or_iff h01 h02 h12 _).mpr (Or.inr (Or.inr rfl))⟩
  | dual31 l₀ l₁ l₂ h01 h02 h12 =>
    exact ⟨_, _, _, h01, h02, h12, (isEssentialVar_dual31_iff h01 h02 h12 _).mpr (Or.inl rfl),
      (isEssentialVar_dual31_iff h01 h02 h12 _).mpr (Or.inr (Or.inl rfl)),
      (isEssentialVar_dual31_iff h01 h02 h12 _).mpr (Or.inr (Or.inr rfl))⟩
  | mux34 l₀ l₁ l₂ h01 h02 h12 =>
    exact ⟨_, _, _, h01, h02, h12, (isEssentialVar_mux34_iff h01 h02 h12 _).mpr (Or.inl rfl),
      (isEssentialVar_mux34_iff h01 h02 h12 _).mpr (Or.inr (Or.inl rfl)),
      (isEssentialVar_mux34_iff h01 h02 h12 _).mpr (Or.inr (Or.inr rfl))⟩

private theorem bucket4_four_ess {β : Type u} {n : BitCircuit β} (h : Bucket4 n) :
    ∃ v₀ v₁ v₂ v₃ : β, v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      IsEssentialVar n v₀ ∧ IsEssentialVar n v₁ ∧ IsEssentialVar n v₂ ∧ IsEssentialVar n v₃ := by
  cases h with
  | pos h4 =>
    obtain ⟨v₀, v₁, v₂, v₃, _, h01, h02, h03, h12, h13, h23, he, _, _⟩ := isNF3Pos4_info h4
    exact ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, (he _).mpr (Or.inl rfl),
      (he _).mpr (Or.inr (Or.inl rfl)), (he _).mpr (Or.inr (Or.inr (Or.inl rfl))),
      (he _).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
  | neg h4 =>
    obtain ⟨v₀, v₁, v₂, v₃, _, h01, h02, h03, h12, h13, h23, he, _, _⟩ := isNF3Pos4_info h4
    exact ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23,
      (isEssentialVar_not_iff _ _).mpr ((he _).mpr (Or.inl rfl)),
      (isEssentialVar_not_iff _ _).mpr ((he _).mpr (Or.inr (Or.inl rfl))),
      (isEssentialVar_not_iff _ _).mpr ((he _).mpr (Or.inr (Or.inr (Or.inl rfl)))),
      (isEssentialVar_not_iff _ _).mpr ((he _).mpr (Or.inr (Or.inr (Or.inr rfl))))⟩

private theorem not_logEquiv_bvars_le2_ess3 {β : Type u} {c₁ c₂ : BitCircuit β}
    (hle : ∀ [DecidableEq β], c₁.bvars.card ≤ 2)
    (h3 : ∃ v₀ v₁ v₂ : β, v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂ ∧
      IsEssentialVar c₂ v₀ ∧ IsEssentialVar c₂ v₁ ∧ IsEssentialVar c₂ v₂) : ¬ LogEquiv c₁ c₂ := by
  classical
  intro hlog
  rcases h3 with ⟨v₀, v₁, v₂, h01, h02, h12, e0, e1, e2⟩
  have hsub : ({v₀, v₁, v₂} : Finset β) ⊆ c₁.bvars := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_bvars_of_isEssentialVar ((isEssentialVar_congr hlog _).mpr e0)
    · exact mem_bvars_of_isEssentialVar ((isEssentialVar_congr hlog _).mpr e1)
    · exact mem_bvars_of_isEssentialVar ((isEssentialVar_congr hlog _).mpr e2)
  have hc : 3 ≤ c₁.bvars.card := calc
    3 = ({v₀, v₁, v₂} : Finset β).card := by simp [Finset.card_insert_of_notMem, h01, h02, h12]
    _ ≤ c₁.bvars.card := Finset.card_le_card hsub
  have := hle
  omega

private theorem not_logEquiv_bvars_le3_ess4 {β : Type u} {c₁ c₂ : BitCircuit β}
    (hle : ∀ [DecidableEq β], c₁.bvars.card ≤ 3)
    (h4 : ∃ v₀ v₁ v₂ v₃ : β, v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      IsEssentialVar c₂ v₀ ∧ IsEssentialVar c₂ v₁ ∧ IsEssentialVar c₂ v₂ ∧
      IsEssentialVar c₂ v₃) : ¬ LogEquiv c₁ c₂ := by
  classical
  intro hlog
  rcases h4 with ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, e0, e1, e2, e3⟩
  have hsub : ({v₀, v₁, v₂, v₃} : Finset β) ⊆ c₁.bvars := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_bvars_of_isEssentialVar ((isEssentialVar_congr hlog _).mpr e0)
    · exact mem_bvars_of_isEssentialVar ((isEssentialVar_congr hlog _).mpr e1)
    · exact mem_bvars_of_isEssentialVar ((isEssentialVar_congr hlog _).mpr e2)
    · exact mem_bvars_of_isEssentialVar ((isEssentialVar_congr hlog _).mpr e3)
  have hc : 4 ≤ c₁.bvars.card := calc
    4 = ({v₀, v₁, v₂, v₃} : Finset β).card := by
        simp [Finset.card_insert_of_notMem, h01, h02, h03, h12, h13, h23]
    _ ≤ c₁.bvars.card := Finset.card_le_card hsub
  have := hle
  omega

private theorem isNF3Repair_bucket {β : Type u} {n : BitCircuit β} (h : IsNF3Repair n) :
    Bucket2 n ∨ Bucket3 n ∨ Bucket4 n := by
  cases h with
  | nf2r h2 =>
    cases h2 with
    | nf1 h1 => exact Or.inl (.nf1 h1)
    | or3 l₀ l₁ l₂ h01 h02 h12 => exact Or.inr (Or.inl (.or3 l₀ l₁ l₂ h01 h02 h12))
    | notOr3 l₀ l₁ l₂ h01 h02 h12 => exact Or.inr (Or.inl (.notOr3 l₀ l₁ l₂ h01 h02 h12))
    | negOr2Or l₀ l₁ l₂ h01 h02 h12 => exact Or.inr (Or.inl (.negOr2Or l₀ l₁ l₂ h01 h02 h12))
    | dual31 l₀ l₁ l₂ h01 h02 h12 => exact Or.inr (Or.inl (.dual31 l₀ l₁ l₂ h01 h02 h12))
  | xor2 l₀ l₁ h01 => exact Or.inl (.xor2 l₀ l₁ h01)
  | mux34 l₀ l₁ l₂ h01 h02 h12 => exact Or.inr (Or.inl (.mux34 l₀ l₁ l₂ h01 h02 h12))
  | pos4 h4 => exact Or.inr (Or.inr (.pos h4))
  | neg4 h4 => exact Or.inr (Or.inr (.neg h4))

/-- Pairwise semantic distinctness of all 21 `IsNF3Repair` normal-form shapes modulo `B₃`. -/
theorem sep_NF3Repair {β : Type u} {n₁ n₂ : BitCircuit β}
    (h₁ : IsNF3Repair n₁) (h₂ : IsNF3Repair n₂) (hlog : LogEquiv n₁ n₂) :
    CongrEquiv B₃ n₁ n₂ := by
  rcases isNF3Repair_bucket h₁ with b1 | b1 | b1 <;>
  rcases isNF3Repair_bucket h₂ with b2 | b2 | b2
  · exact sep_bucket2 b1 b2 hlog
  · exact (not_logEquiv_bvars_le2_ess3 (bucket2_bvars_le b1) (bucket3_three_ess b2) hlog).elim
  · exact (not_logEquiv_bvars_le3_ess4 (le_trans (bucket2_bvars_le b1) (by decide))
      (bucket4_four_ess b2) hlog).elim
  · exact (not_logEquiv_bvars_le2_ess3 (bucket2_bvars_le b2) (bucket3_three_ess b1)
      (logEquiv_symm hlog)).elim
  · exact sep_bucket3 b1 b2 hlog
  · exact (not_logEquiv_bvars_le3_ess4 (bucket3_bvars_le b1) (bucket4_four_ess b2) hlog).elim
  · exact (not_logEquiv_bvars_le3_ess4 (le_trans (bucket2_bvars_le b2) (by decide))
      (bucket4_four_ess b1) (logEquiv_symm hlog)).elim
  · exact (not_logEquiv_bvars_le3_ess4 (bucket3_bvars_le b2) (bucket4_four_ess b1)
      (logEquiv_symm hlog)).elim
  · exact sep_bucket4 b1 b2 hlog

/-- Repaired Theorem 4: the single-rule extension `(Σ, B₃, Δ₃Repair)` (`Δ₃` plus
`ruleNegComplDistr`) is complete for `L_3`. -/
theorem complete_L3_repair {β : Type u} : IsCompleteOn (β := β) B₃ Δ₃Repair (Lang 3) :=
  completeness_of_nf_set_mod (NF := {n | IsNF3Repair n})
    preservesLogEquiv_B3 preservesLogEquiv_Δ3Repair
    (fun _ hc => reduce_L3_repair hc)
    (fun _ h₁ _ h₂ hlog => sep_NF3Repair h₁ h₂ hlog)

/-- Soundness and completeness biconditional for the repaired system `(Σ, B₃, Δ₃Repair)`
on `L_3`. -/
theorem sound_and_complete_L3_repair {β : Type u} :
    ∀ c₁ ∈ (Lang 3 : Set (BitCircuit β)), ∀ c₂ ∈ Lang 3,
      LogEquiv c₁ c₂ ↔ RewritesToSameNF B₃ Δ₃Repair c₁ c₂ :=
  fun _ hc₁ _ hc₂ => ⟨complete_L3_repair.apply hc₁ hc₂, (sound_E3Repair (Lang 3)).apply hc₁ hc₂⟩

/-- Concrete non-degenerate witness on `β = ℕ`: `xorNeg 0 1` and `xorPos 0 1` rewrite to the
same normal form modulo `B₃` under the repaired system `(Σ, B₃, Δ₃Repair)`. -/
theorem xor_rewritesToSameNF_E3Repair :
    RewritesToSameNF B₃ Δ₃Repair (xorPos (0 : ℕ) 1) (xorNeg (0 : ℕ) 1) :=
  (sound_and_complete_L3_repair _ (xorPos_mem_lang3 0 1) _ (xorNeg_mem_lang3 0 1)).mp
    (xorPos_logEquiv_xorNeg 0 1)


end

end Papers.arxiv_2507_21731
