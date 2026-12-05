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

public import Papers.arxiv_2507_21731.RepairL3Normal

/-!
# Reduction of `L_3` to `IsNF3Repair` Normal Forms under `(Σ, B₃, Δ₃Repair)`

This module establishes the reduction half of completeness for the 1-rule repaired rewrite
system `(Σ, B₃, Δ₃Repair)` on `L_3`: every circuit `c ∈ Lang 3` rewrites modulo `B₃` to a
normal form `B₃`-equivalent to an `IsNF3Repair` canonical representative.

## Main results

- `reduce_L2_repair`: reduction of `L_2` under `(Σ, B₃, Δ₃Repair)` to `IsNF2R`.
- `reduce_not_nf3Repair`: closure of `IsNF3Repair` under negation via `Δ₃Repair`.
- `reduce_or_nf2r_nf0`, `reduce_or_notOr2_notOr2`, `reduce_or_nf1_nf1`: Appendix B
  `2 + 0` and `1 + 1` case analyses.
- `reduce_L3_repair`: every `c ∈ Lang 3` rewrites to an `IsNF3Repair` normal form.
-/

public section

namespace Papers.arxiv_2507_21731

universe u

/-! ### Direct Rewrite-Step Helpers for `Δ₃Repair` -/

/-- `ruleDistr` on literals: `¬(¬(l₀ ∨ l₁) ∨ l₂) →* ¬(l₂ ∨ l₀.flip) ∨ ¬(l₂ ∨ l₁.flip)`. -/
theorem stepStar_not_negOr2Or {β : Type u} (l₀ l₁ l₂ : Lit β) :
    StepModStar B₃ Δ₃Repair (.not (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm))
      (.or (.not (.or l₂.toTerm l₀.flip.toTerm)) (.not (.or l₂.toTerm l₁.flip.toTerm))) := by
  have hDN : ruleDoubleNeg ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Δ2_subset_Δ3 (Δ1_subset_Δ2 (Or.inl rfl)))
  have hDistr : ruleDistr ∈ Δ₃Repair := Δ3_subset_Δ3Repair (Or.inr (Or.inl rfl))
  have h1 : StepMod B₃ Δ₃Repair (.not (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm))
      (.or (.not (.or l₂.toTerm (.not l₀.toTerm))) (.not (.or l₂.toTerm (.not l₁.toTerm)))) := by
    refine StepMod.of_congrEquiv_left (congr_comm (Or.inl rfl) _ _).not ?_
    let σ := mkBSubst (β := β) (γ := Empty) l₂.toTerm l₀.toTerm l₁.toTerm
      l₂.leastSort_toTerm l₀.leastSort_toTerm l₁.leastSort_toTerm
    simpa [σ] using StepMod.of_rule (B := B₃) hDistr σ
  exact (Relation.ReflTransGen.single h1).trans
    (((stepStar_not_lit hDN l₀).orRight.not).or ((stepStar_not_lit hDN l₁).orRight.not))

/-- `ruleDistrDual` on literals: `¬(¬(l₀ ∨ l₁) ∨ ¬(l₀ ∨ l₂)) →* ¬(l₁.flip ∨ l₂.flip) ∨ l₀`. -/
theorem stepStar_not_dual31 {β : Type u} (l₀ l₁ l₂ : Lit β) :
    StepModStar B₃ Δ₃Repair
      (.not (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.toTerm l₂.toTerm))))
      (.or (.not (.or l₁.flip.toTerm l₂.flip.toTerm)) l₀.toTerm) := by
  have hDN : ruleDoubleNeg ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Δ2_subset_Δ3 (Δ1_subset_Δ2 (Or.inl rfl)))
  have hDD : ruleDistrDual ∈ Δ₃Repair := Δ3_subset_Δ3Repair (Or.inr (Or.inr (Or.inl rfl)))
  have h1 : StepMod B₃ Δ₃Repair
      (.not (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.toTerm l₂.toTerm))))
      (.or (.not (.or (.not l₁.toTerm) (.not l₂.toTerm))) l₀.toTerm) := by
    refine StepMod.of_congrEquiv_right ?_ (congr_comm (Or.inl rfl) _ _)
    let σ := mkBSubst (β := β) (γ := Empty) l₀.toTerm l₁.toTerm l₂.toTerm
      l₀.leastSort_toTerm l₁.leastSort_toTerm l₂.leastSort_toTerm
    simpa [σ] using StepMod.of_rule (B := B₃) hDD σ
  exact (Relation.ReflTransGen.single h1).trans
    (((stepStar_not_lit hDN l₁).or (stepStar_not_lit hDN l₂)).not.orLeft)

/-- `ruleNegComplDistr` on arbitrary literals (handling both polarities of `l₀`):
`¬(¬(l₀ ∨ l₁) ∨ ¬(l₀.flip ∨ l₂)) →* ¬(l₀ ∨ l₁.flip) ∨ ¬(l₀.flip ∨ l₂.flip)`. -/
theorem stepStar_not_negComplDistr {β : Type u} (l₀ l₁ l₂ : Lit β) :
    StepModStar B₃ Δ₃Repair
      (.not (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.flip.toTerm l₂.toTerm))))
      (.or (.not (.or l₀.toTerm l₁.flip.toTerm)) (.not (.or l₀.flip.toTerm l₂.flip.toTerm))) := by
  have hDN : ruleDoubleNeg ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Δ2_subset_Δ3 (Δ1_subset_Δ2 (Or.inl rfl)))
  have hNCD : ruleNegComplDistr ∈ Δ₃Repair := Or.inr rfl
  cases l₀ with
  | pos b =>
    have h1 : StepMod B₃ Δ₃Repair
        (.not (.or (.not (.or (.bvar b) l₁.toTerm)) (.not (.or (.not (.bvar b)) l₂.toTerm))))
        (.or (.not (.or (.bvar b) (.not l₁.toTerm)))
          (.not (.or (.not (.bvar b)) (.not l₂.toTerm)))) := by
      let σ := mkBSubst (β := β) (γ := Empty) (.bvar b) l₁.toTerm l₂.toTerm
        (Term.leastSort_bvar b) l₁.leastSort_toTerm l₂.leastSort_toTerm
      simpa [σ] using StepMod.of_rule (B := B₃) hNCD σ
    exact (Relation.ReflTransGen.single h1).trans
      (((stepStar_not_lit hDN l₁).orRight.not).or ((stepStar_not_lit hDN l₂).orRight.not))
  | neg b =>
    have h1 : StepMod B₃ Δ₃Repair
        (.not (.or (.not (.or (.not (.bvar b)) l₁.toTerm)) (.not (.or (.bvar b) l₂.toTerm))))
        (.or (.not (.or (.not (.bvar b)) (.not l₁.toTerm)))
          (.not (.or (.bvar b) (.not l₂.toTerm)))) := by
      refine StepMod.of_congrEquiv_left (congr_comm (Or.inl rfl) _ _).not ?_
      refine StepMod.of_congrEquiv_right ?_ (congr_comm (Or.inl rfl) _ _)
      let σ := mkBSubst (β := β) (γ := Empty) (.bvar b) l₂.toTerm l₁.toTerm
        (Term.leastSort_bvar b) l₂.leastSort_toTerm l₁.leastSort_toTerm
      simpa [σ] using StepMod.of_rule (B := B₃) hNCD σ
    exact (Relation.ReflTransGen.single h1).trans
      (((stepStar_not_lit hDN l₁).orRight.not).or ((stepStar_not_lit hDN l₂).orRight.not))

/-- `ruleIdem1` on literals: `¬(l₀ ∨ l₁) ∨ ¬(l₀ ∨ l₁) → ¬(l₀ ∨ l₁)`. -/
theorem stepMod_idem1 {β : Type u} (l₀ l₁ : Lit β) :
    StepMod B₃ Δ₃Repair
      (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.toTerm l₁.toTerm)))
      (.not (.or l₀.toTerm l₁.toTerm)) := by
  have hI1 : ruleIdem1 ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  let σ := mkBSubst (β := β) (γ := Empty) l₀.toTerm l₁.toTerm .top
    l₀.leastSort_toTerm l₁.leastSort_toTerm Term.leastSort_top
  simpa [σ] using StepMod.of_rule (B := B₃) hI1 σ

/-- `ruleDistr1` on literals (both polarities of `l₀`):
`¬(l₀ ∨ l₁) ∨ ¬(l₀.flip ∨ l₁) →* l₁.flip`. -/
theorem stepStar_distr1 {β : Type u} (l₀ l₁ : Lit β) :
    StepModStar B₃ Δ₃Repair
      (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.flip.toTerm l₁.toTerm)))
      l₁.flip.toTerm := by
  have hDN : ruleDoubleNeg ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Δ2_subset_Δ3 (Δ1_subset_Δ2 (Or.inl rfl)))
  have hD1 : ruleDistr1 ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  cases l₀ with
  | pos b =>
    have h1 : StepMod B₃ Δ₃Repair
        (.or (.not (.or (.bvar b) l₁.toTerm)) (.not (.or (.not (.bvar b)) l₁.toTerm)))
        (.not l₁.toTerm) := by
      let σ := mkBSubst (β := β) (γ := Empty) (.bvar b) l₁.toTerm .top
        (Term.leastSort_bvar b) l₁.leastSort_toTerm Term.leastSort_top
      simpa [σ] using StepMod.of_rule (B := B₃) hD1 σ
    exact (Relation.ReflTransGen.single h1).trans (stepStar_not_lit hDN l₁)
  | neg b =>
    have h1 : StepMod B₃ Δ₃Repair
        (.or (.not (.or (.not (.bvar b)) l₁.toTerm)) (.not (.or (.bvar b) l₁.toTerm)))
        (.not l₁.toTerm) := by
      refine StepMod.of_congrEquiv_left (congr_comm (Or.inl rfl) _ _) ?_
      let σ := mkBSubst (β := β) (γ := Empty) (.bvar b) l₁.toTerm .top
        (Term.leastSort_bvar b) l₁.leastSort_toTerm Term.leastSort_top
      simpa [σ] using StepMod.of_rule (B := B₃) hD1 σ
    exact (Relation.ReflTransGen.single h1).trans (stepStar_not_lit hDN l₁)

/-- `ruleDistr2` on literals: `¬((l₀ ∨ l₁) ∨ l₂) ∨ l₀ → ¬(l₁ ∨ l₂) ∨ l₀`. -/
theorem stepMod_distr2 {β : Type u} (l₀ l₁ l₂ : Lit β) :
    StepMod B₃ Δ₃Repair
      (.or (.not (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)) l₀.toTerm)
      (.or (.not (.or l₁.toTerm l₂.toTerm)) l₀.toTerm) := by
  have hD2 : ruleDistr2 ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  refine StepMod.of_congrEquiv_right ?_ (congr_comm (Or.inl rfl) _ _)
  let σ := mkBSubst (β := β) (γ := Empty) l₀.toTerm l₁.toTerm l₂.toTerm
    l₀.leastSort_toTerm l₁.leastSort_toTerm l₂.leastSort_toTerm
  simpa [σ] using StepMod.of_rule (B := B₃) hD2 σ

/-- `ruleAbs2`/`ruleAbs2Dual` on literals: `¬((l₀ ∨ l₁) ∨ l₂) ∨ l₀.flip → l₀.flip`. -/
theorem stepMod_abs2 {β : Type u} (l₀ l₁ l₂ : Lit β) :
    StepMod B₃ Δ₃Repair
      (.or (.not (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)) l₀.flip.toTerm)
      l₀.flip.toTerm := by
  have hA2 : ruleAbs2 ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have hA2D : ruleAbs2Dual ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  cases l₀ with
  | pos b =>
    let σ := mkBSubst (β := β) (γ := Empty) (.bvar b) l₁.toTerm l₂.toTerm
      (Term.leastSort_bvar b) l₁.leastSort_toTerm l₂.leastSort_toTerm
    simpa [σ] using StepMod.of_rule (B := B₃) hA2 σ
  | neg b =>
    let σ := mkBSubst (β := β) (γ := Empty) (.bvar b) l₁.toTerm l₂.toTerm
      (Term.leastSort_bvar b) l₁.leastSort_toTerm l₂.leastSort_toTerm
    simpa [σ] using StepMod.of_rule (B := B₃) hA2D σ

/-! ### Complete Reduction of `L_3` to `IsNF3Repair` Normal Forms -/

/-- Lift a `B₃`-equivalence and a `StepModStar B₃ Δ₃Repair` reduction to a normal form
`B₃`-equivalent to an `IsNF3Repair` representative. -/
theorem stepModStar_of_congrEquiv_nf3r {β : Type u} {t u m : BitCircuit β}
    (hB : CongrEquiv B₃ t u) (hred : StepModStar B₃ Δ₃Repair u m) (hm : IsNF3Repair m) :
    ∃ n m' : BitCircuit β, StepModStar B₃ Δ₃Repair t n ∧ Relation.Normal (StepMod B₃ Δ₃Repair) n ∧
      CongrEquiv B₃ n m' ∧ IsNF3Repair m' := by
  rcases Relation.ReflTransGen.cases_head hred with rfl | ⟨z, hz, hrest⟩
  · exact ⟨t, u, .refl, StepMod.normal_of_congrEquiv hB.symm (isNF3Repair_normal hm), hB, hm⟩
  · exact ⟨m, m, Relation.ReflTransGen.head (StepMod.of_congrEquiv_left hB hz) hrest,
      isNF3Repair_normal hm, .refl m, hm⟩

/-- Lift a `B₃`-equivalence and a `StepModStar B₃ Δ₃Repair` reduction into an `IsNF2R` target. -/
private theorem stepModStar_of_congrEquiv_nf2r {β : Type u} {t u m : BitCircuit β}
    (hB : CongrEquiv B₃ t u) (hred : StepModStar B₃ Δ₃Repair u m) (hm : IsNF2R m) :
    ∃ n m' : BitCircuit β, StepModStar B₃ Δ₃Repair t n ∧ Relation.Normal (StepMod B₃ Δ₃Repair) n ∧
      CongrEquiv B₃ n m' ∧ IsNF2R m' := by
  rcases Relation.ReflTransGen.cases_head hred with rfl | ⟨z, hz, hrest⟩
  · exact ⟨t, u, .refl, StepMod.normal_of_congrEquiv hB.symm (isNF2R_normal hm), hB, hm⟩
  · exact ⟨m, m, Relation.ReflTransGen.head (StepMod.of_congrEquiv_left hB hz) hrest,
      isNF2R_normal hm, .refl m, hm⟩

/-- Every circuit of size `≤ 2` rewrites under `(Σ, B₃, Δ₃Repair)` to a normal form
`B₃`-equivalent to an `IsNF2R` representative. -/
theorem reduce_L2_repair {β : Type u} {c : BitCircuit β} (hc : c ∈ Lang 2) :
    ∃ n m : BitCircuit β, StepModStar B₃ Δ₃Repair c n ∧ Relation.Normal (StepMod B₃ Δ₃Repair) n ∧
      CongrEquiv B₃ n m ∧ IsNF2R m := by
  obtain ⟨n, m, hred, _, hB, hm⟩ := reduce_L2 hc
  have hred' : StepModStar B₃ Δ₃Repair c n :=
    hred.mono subset_rfl (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair)
  cases hm with
  | nf1 h1 =>
    exact ⟨n, m, hred', StepMod.normal_of_congrEquiv hB.symm (isNF2R_normal (.nf1 h1)), hB, .nf1 h1⟩
  | or3 l₀ l₁ l₂ h01 h02 h12 =>
    exact ⟨n, _, hred',
      StepMod.normal_of_congrEquiv hB.symm (isNF2R_normal (.or3 l₀ l₁ l₂ h01 h02 h12)),
      hB, .or3 l₀ l₁ l₂ h01 h02 h12⟩
  | notOr3 l₀ l₁ l₂ h01 h02 h12 =>
    exact ⟨n, _, hred',
      StepMod.normal_of_congrEquiv hB.symm (isNF2R_normal (.notOr3 l₀ l₁ l₂ h01 h02 h12)),
      hB, .notOr3 l₀ l₁ l₂ h01 h02 h12⟩
  | negOr2Or l₀ l₁ l₂ h01 h02 h12 =>
    exact ⟨n, _, hred',
      StepMod.normal_of_congrEquiv hB.symm (isNF2R_normal (.negOr2Or l₀ l₁ l₂ h01 h02 h12)),
      hB, .negOr2Or l₀ l₁ l₂ h01 h02 h12⟩
  | notNegOr2Or l₀ l₁ l₂ h01 h02 h12 =>
    have hstep := stepStar_not_negOr2Or l₀ l₁ l₂
    have hm' : IsNF2R (.or (.not (.or l₂.toTerm l₀.flip.toTerm))
        (.not (.or l₂.toTerm l₁.flip.toTerm))) :=
      .dual31 l₂ l₀.flip l₁.flip (by simpa using h02.symm) (by simpa using h12.symm)
        (by simpa using h01)
    obtain ⟨n', m', hred2, hn', hB', hm''⟩ := stepModStar_of_congrEquiv_nf2r hB hstep hm'
    exact ⟨n', m', hred'.trans hred2, hn', hB', hm''⟩

/-- Negating any `IsNF3Repair` representative reduces under `(Σ, B₃, Δ₃Repair)` to an
`IsNF3Repair` representative. -/
theorem reduce_not_nf3Repair {β : Type u} {m : BitCircuit β} (hm : IsNF3Repair m) :
    ∃ m' : BitCircuit β, IsNF3Repair m' ∧ StepModStar B₃ Δ₃Repair (.not m) m' := by
  have hDN : ruleDoubleNeg ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Δ2_subset_Δ3 (Δ1_subset_Δ2 (Or.inl rfl)))
  cases hm with
  | nf2r h2 =>
    cases h2 with
    | nf1 h1 =>
      obtain ⟨m', hm', hred⟩ := reduce_not_nf1 h1
      exact ⟨m', .nf2r (.nf1 hm'),
        hred.mono (Set.empty_subset _) (Δ0_subset_Δ1.trans (Δ1_subset_Δ2.trans
          (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair)))⟩
    | or3 l₀ l₁ l₂ h01 h02 h12 => exact ⟨_, .nf2r (.notOr3 l₀ l₁ l₂ h01 h02 h12), .refl⟩
    | notOr3 l₀ l₁ l₂ h01 h02 h12 =>
      exact ⟨_, .nf2r (.or3 l₀ l₁ l₂ h01 h02 h12), .single (stepMod_doubleNeg hDN _)⟩
    | negOr2Or l₀ l₁ l₂ h01 h02 h12 =>
      exact ⟨_, .nf2r (.dual31 l₂ l₀.flip l₁.flip (by simpa using h02.symm)
        (by simpa using h12.symm) (by simpa using h01)), stepStar_not_negOr2Or l₀ l₁ l₂⟩
    | dual31 l₀ l₁ l₂ h01 h02 h12 =>
      exact ⟨_, .nf2r (.negOr2Or l₁.flip l₂.flip l₀ (by simpa using h12)
        (by simpa using h01.symm) (by simpa using h02.symm)), stepStar_not_dual31 l₀ l₁ l₂⟩
  | xor2 l₀ l₁ h01 =>
    exact ⟨_, .xor2 l₀ l₁.flip (by simpa using h01),
      by simpa only [Lit.flip_flip] using stepStar_not_negComplDistr l₀ l₁ l₁.flip⟩
  | mux34 l₀ l₁ l₂ h01 h02 h12 =>
    exact ⟨_, .mux34 l₀ l₁.flip l₂.flip (by simpa using h01) (by simpa using h02)
      (by simpa using h12), stepStar_not_negComplDistr l₀ l₁ l₂⟩
  | pos4 h4 => exact ⟨_, .neg4 h4, .refl⟩
  | neg4 h4 => exact ⟨_, .pos4 h4, .single (stepMod_doubleNeg hDN _)⟩

/-- Helper: reduce `m ∨ l` where `m` is `IsNF2R` and `l` is `IsNF0` to a normal form
`B₃`-equivalent to an `IsNF3Repair` representative (`2 + 0` case of Appendix B). -/
theorem reduce_or_nf2r_nf0 {β : Type u} {c₀ c₁ : BitCircuit β} (h0 : IsNF2R c₀) (h1 : IsNF0 c₁) :
    ∃ n m : BitCircuit β, StepModStar B₃ Δ₃Repair (.or c₀ c₁) n ∧
      Relation.Normal (StepMod B₃ Δ₃Repair) n ∧ CongrEquiv B₃ n m ∧ IsNF3Repair m := by
  have hComm : eqComm ∈ B₃ := Or.inl rfl
  have hAssoc : eqAssoc ∈ B₃ := Or.inr rfl
  have hDN : ruleDoubleNeg ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Δ2_subset_Δ3 (Δ1_subset_Δ2 (Or.inl rfl)))
  have hAnn : ruleAnnihilation ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Δ2_subset_Δ3 (Δ1_subset_Δ2 (Or.inr (Or.inl rfl))))
  have hId : ruleIdentity ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Δ2_subset_Δ3 (Δ1_subset_Δ2 (Or.inr (Or.inr (Or.inl rfl)))))
  have hIdem0 : ruleIdem0 ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Δ2_subset_Δ3 (Δ1_subset_Δ2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hCompl : ruleCompl ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Δ2_subset_Δ3 (Δ1_subset_Δ2 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have hDC : ruleDistrCompl ∈ Δ₃Repair := Δ3_subset_Δ3Repair (Δ2_subset_Δ3 (Or.inr (Or.inl rfl)))
  have hAbs : ruleAbsorption ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Δ2_subset_Δ3 (Or.inr (Or.inr (Or.inl rfl))))
  have hAbsD : ruleAbsorptionDual ∈ Δ₃Repair :=
    Δ3_subset_Δ3Repair (Δ2_subset_Δ3 (Or.inr (Or.inr (Or.inr rfl))))
  -- Handle `c₁ = ⊤` and `c₁ = ¬⊤` uniformly for all `IsNF2R`!
  cases h1 with
  | top =>
    exact ⟨.top, .top, .single (stepMod_annihil_right hAnn _),
      isNF3Repair_normal (.nf2r (.nf1 (.nf0 .top))), .refl _, .nf2r (.nf1 (.nf0 .top))⟩
  | notTop =>
    exact ⟨c₀, c₀, .single (stepMod_ident_right hId _),
      isNF2R_normal h0, .refl _, .nf2r h0⟩
  | lit l₃ =>
    -- Now `c₁ = l₃.toTerm`; case-split on `c₀ : IsNF2R`.
    cases h0 with
    | nf1 h1a =>
      obtain ⟨m, hm, hred⟩ := reduce_or_nf1_nf0 h1a (.lit l₃)
      have hred' : StepModStar B₃ Δ₃Repair (.or c₀ l₃.toTerm) m :=
        hred.mono subset_rfl (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair)
      -- Note: `reduce_or_nf1_nf0` returns `IsNF2`, whose `notNegOr2Or` reduces via `ruleDistr`.
      cases hm with
      | nf1 h1m => exact ⟨m, m, hred', isNF2R_normal (.nf1 h1m), .refl _, .nf2r (.nf1 h1m)⟩
      | or3 a b c hab hac hbc =>
        exact ⟨_, _, hred', isNF2R_normal (.or3 a b c hab hac hbc), .refl _,
          .nf2r (.or3 a b c hab hac hbc)⟩
      | notOr3 a b c hab hac hbc =>
        exact ⟨_, _, hred', isNF2R_normal (.notOr3 a b c hab hac hbc), .refl _,
          .nf2r (.notOr3 a b c hab hac hbc)⟩
      | negOr2Or a b c hab hac hbc =>
        exact ⟨_, _, hred', isNF2R_normal (.negOr2Or a b c hab hac hbc), .refl _,
          .nf2r (.negOr2Or a b c hab hac hbc)⟩
      | notNegOr2Or a b c hab hac hbc =>
        exact ⟨_, _, hred'.trans (stepStar_not_negOr2Or a b c),
          isNF2R_normal (.dual31 c a.flip b.flip (by simpa using hac.symm)
            (by simpa using hbc.symm) (by simpa using hab)),
          .refl _, .nf2r (.dual31 c a.flip b.flip (by simpa using hac.symm)
            (by simpa using hbc.symm) (by simpa using hab))⟩
    | or3 l₀ l₁ l₂ h01 h02 h12 =>
      -- Helper: if `l₃.var = lᵢ.var`, bring `lᵢ` next to `l₃` by `B₃` and use `Idem0` or `Compl`.
      have hcoll : ∀ (a b c : Lit β), a.var ≠ b.var → a.var ≠ c.var → b.var ≠ c.var →
          CongrEquiv B₃ (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)
            (.or (.or a.toTerm b.toTerm) c.toTerm) →
          c.var = l₃.var →
          ∃ n m : BitCircuit β,
            StepModStar B₃ Δ₃Repair (.or (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm) l₃.toTerm) n ∧
            Relation.Normal (StepMod B₃ Δ₃Repair) n ∧ CongrEquiv B₃ n m ∧ IsNF3Repair m := by
        intro a b c hab hac hbc hperm hcv
        have hB : CongrEquiv B₃ (.or (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm) l₃.toTerm)
            (.or (.or a.toTerm b.toTerm) (.or c.toTerm l₃.toTerm)) :=
          (hperm.or (.refl _)).trans (congr_assoc hAssoc _ _ _)
        rcases Lit.eq_or_eq_flip_of_var_eq hcv with rfl | hfl
        · exact stepModStar_of_congrEquiv_nf3r hB
            (StepModStar.orRight (Relation.ReflTransGen.single (stepMod_idem0 hIdem0
              c.leastSort_toTerm)))
            (.nf2r (.or3 a b c hab hac hbc))
        · have hl3 : l₃ = c.flip := by rw [hfl, Lit.flip_flip]
          rw [hl3] at hB ⊢
          have hred := (stepStar_lit_or_flip (B := B₃) (R := Δ₃Repair) hComm hCompl c).orRight.tail
            (stepMod_annihil_right hAnn (.or a.toTerm b.toTerm))
          exact stepModStar_of_congrEquiv_nf3r hB hred (.nf2r (.nf1 (.nf0 .top)))
      by_cases h23 : l₂.var = l₃.var
      · exact hcoll l₀ l₁ l₂ h01 h02 h12 (.refl _) h23
      · by_cases h13 : l₁.var = l₃.var
        · exact hcoll l₀ l₂ l₁ h02 h01 h12.symm (congr_or_right_comm _ _ _) h13
        · by_cases h03 : l₀.var = l₃.var
          · exact hcoll l₁ l₂ l₀ h12 h01.symm h02.symm
              (congr_or3_perm (by
                simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl))
              h03
          · exact ⟨_, _, .refl, isNF3Pos4_normal (.or4 l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23),
              .refl _, .pos4 (.or4 l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23)⟩
    | notOr3 l₀ l₁ l₂ h01 h02 h12 =>
      have hcoll : ∀ (a b c : Lit β), a.var ≠ b.var → a.var ≠ c.var → b.var ≠ c.var →
          CongrEquiv B₃ (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)
            (.or (.or a.toTerm b.toTerm) c.toTerm) →
          a.var = l₃.var →
          ∃ n m : BitCircuit β,
            StepModStar B₃ Δ₃Repair
              (.or (.not (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)) l₃.toTerm) n ∧
            Relation.Normal (StepMod B₃ Δ₃Repair) n ∧ CongrEquiv B₃ n m ∧ IsNF3Repair m := by
        intro a b c hab hac hbc hperm hav
        have hB : CongrEquiv B₃ (.or (.not (.or (.or l₀.toTerm l₁.toTerm) l₂.toTerm)) l₃.toTerm)
            (.or (.not (.or (.or a.toTerm b.toTerm) c.toTerm)) l₃.toTerm) := hperm.not.or (.refl _)
        rcases Lit.eq_or_eq_flip_of_var_eq hav with rfl | hfl
        · exact stepModStar_of_congrEquiv_nf3r hB
            (.single (stepMod_distr2 a b c)) (.nf2r (.negOr2Or b c a hbc hab.symm hac.symm))
        · have hl3 : l₃ = a.flip := by rw [hfl, Lit.flip_flip]
          rw [hl3] at hB ⊢
          exact stepModStar_of_congrEquiv_nf3r hB
            (.single (stepMod_abs2 a b c)) (.nf2r (.nf1 (.nf0 (.lit a.flip))))
      by_cases h03 : l₀.var = l₃.var
      · exact hcoll l₀ l₁ l₂ h01 h02 h12 (.refl _) h03
      · by_cases h13 : l₁.var = l₃.var
        · exact hcoll l₁ l₀ l₂ h01.symm h12 h02 ((congr_comm hComm _ _).or (.refl _)) h13
        · by_cases h23 : l₂.var = l₃.var
          · exact hcoll l₂ l₀ l₁ h02.symm h12.symm h01
              (congr_or3_perm (by
                simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]; ac_rfl))
              h23
          · exact ⟨_, _, .refl, isNF3Pos4_normal (.negOr3Or l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23),
              .refl _, .pos4 (.negOr3Or l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23)⟩
    | negOr2Or l₀ l₁ l₂ h01 h02 h12 =>
      by_cases h23 : l₂.var = l₃.var
      · have hB : CongrEquiv B₃ (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm) l₃.toTerm)
            (.or (.not (.or l₀.toTerm l₁.toTerm)) (.or l₂.toTerm l₃.toTerm)) :=
          congr_assoc hAssoc _ _ _
        rcases Lit.eq_or_eq_flip_of_var_eq h23 with rfl | hfl
        · exact stepModStar_of_congrEquiv_nf3r hB
            (StepModStar.orRight (Relation.ReflTransGen.single (stepMod_idem0 hIdem0
              l₂.leastSort_toTerm)))
            (.nf2r (.negOr2Or l₀ l₁ l₂ h01 h02 h12))
        · have hl3 : l₃ = l₂.flip := by rw [hfl, Lit.flip_flip]
          rw [hl3] at hB ⊢
          have hred := (stepStar_lit_or_flip (B := B₃) (R := Δ₃Repair) hComm hCompl l₂).orRight.tail
            (stepMod_annihil_right hAnn (.not (.or l₀.toTerm l₁.toTerm)))
          exact stepModStar_of_congrEquiv_nf3r hB hred (.nf2r (.nf1 (.nf0 .top)))
      · have hcoll01 : ∀ (a b : Lit β), a.var ≠ b.var → a.var ≠ l₂.var → b.var ≠ l₂.var →
            CongrEquiv B₃ (.or l₀.toTerm l₁.toTerm) (.or a.toTerm b.toTerm) →
            a.var = l₃.var →
            ∃ n m : BitCircuit β,
              StepModStar B₃ Δ₃Repair
                (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm) l₃.toTerm) n ∧
              Relation.Normal (StepMod B₃ Δ₃Repair) n ∧ CongrEquiv B₃ n m ∧ IsNF3Repair m := by
          intro a b hab ha2 hb2 hsw hav
          have hB : CongrEquiv B₃
              (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) l₂.toTerm) l₃.toTerm)
              (.or (.or (.not (.or a.toTerm b.toTerm)) l₃.toTerm) l₂.toTerm) :=
            ((hsw.not.or (.refl _)).or (.refl _)).trans (congr_or_right_comm _ _ _)
          rcases Lit.eq_or_eq_flip_of_var_eq hav with rfl | hfl
          · exact stepModStar_of_congrEquiv_nf3r hB
              (stepStar_not_or_lit_eq (B := B₃) (R := Δ₃Repair) hDN hDC a b).orLeft
              (.nf2r (.or3 a b.flip l₂ (by simpa using hab) ha2 (by simpa using hb2)))
          · have hl3 : l₃ = a.flip := by rw [hfl, Lit.flip_flip]
            rw [hl3] at hB ⊢
            exact stepModStar_of_congrEquiv_nf3r hB
              (stepStar_not_or_lit_flip (B := B₃) (R := Δ₃Repair) hAbs hAbsD a b).orLeft
              (.nf2r (.nf1 (.or2 a.flip l₂ (by simpa using ha2))))
        by_cases h03 : l₀.var = l₃.var
        · exact hcoll01 l₀ l₁ h01 h02 h12 (.refl _) h03
        · by_cases h13 : l₁.var = l₃.var
          · exact hcoll01 l₁ l₀ h01.symm h12 h02 (congr_comm hComm _ _) h13
          · exact ⟨_, _, .refl,
              isNF3Pos4_normal (.negOr2Or2 l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23),
              .refl _, .pos4 (.negOr2Or2 l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23)⟩
    | dual31 l₀ l₁ l₂ h01 h02 h12 =>
      by_cases h03 : l₀.var = l₃.var
      · rcases Lit.eq_or_eq_flip_of_var_eq h03 with rfl | hfl
        · -- `(¬(l₀ ∨ l₁) ∨ ¬(l₀ ∨ l₂)) ∨ l₀ →* (l₀ ∨ l₁.flip) ∨ l₂.flip`!
          have hB1 : CongrEquiv B₃
              (.or (.or (.not (.or l₀.toTerm l₁.toTerm))
                (.not (.or l₀.toTerm l₂.toTerm))) l₀.toTerm)
              (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) l₀.toTerm)
                (.not (.or l₀.toTerm l₂.toTerm))) :=
            congr_or_right_comm _ _ _
          have h1 : StepModStar B₃ Δ₃Repair
              (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) l₀.toTerm)
                (.not (.or l₀.toTerm l₂.toTerm)))
              (.or (.or l₀.toTerm l₁.flip.toTerm) (.not (.or l₀.toTerm l₂.toTerm))) :=
            (stepStar_not_or_lit_eq (B := B₃) (R := Δ₃Repair) hDN hDC l₀ l₁).orLeft
          have hB2 : CongrEquiv B₃
              (.or (.or l₀.toTerm l₁.flip.toTerm) (.not (.or l₀.toTerm l₂.toTerm)))
              (.or (.or (.not (.or l₀.toTerm l₂.toTerm)) l₀.toTerm) l₁.flip.toTerm) :=
            (congr_or_right_comm _ _ _).trans ((congr_comm hComm _ _).or (.refl _))
          have h2 : StepModStar B₃ Δ₃Repair
              (.or (.or (.not (.or l₀.toTerm l₂.toTerm)) l₀.toTerm) l₁.flip.toTerm)
              (.or (.or l₀.toTerm l₂.flip.toTerm) l₁.flip.toTerm) :=
            (stepStar_not_or_lit_eq (B := B₃) (R := Δ₃Repair) hDN hDC l₀ l₂).orLeft
          have hstep1 : StepModStar B₃ Δ₃Repair
              (.or (.or (.not (.or l₀.toTerm l₁.toTerm))
                (.not (.or l₀.toTerm l₂.toTerm))) l₀.toTerm)
              (.or (.or l₀.toTerm l₁.flip.toTerm) (.not (.or l₀.toTerm l₂.toTerm))) := by
            rcases Relation.ReflTransGen.cases_head h1 with h | ⟨z, hz, hrest⟩
            · exfalso; have := congrArg Term.size h; simp at this
            · exact Relation.ReflTransGen.head (StepMod.of_congrEquiv_left hB1 hz) hrest
          obtain ⟨n, m, hred2, hn, hBn, hm⟩ := stepModStar_of_congrEquiv_nf3r hB2 h2
            (.nf2r (.or3 l₀ l₂.flip l₁.flip (by simpa using h02) (by simpa using h01)
              (by simpa using h12.symm)))
          exact ⟨n, m, hstep1.trans hred2, hn, hBn, hm⟩
        · have hl3 : l₃ = l₀.flip := by rw [hfl, Lit.flip_flip]
          rw [hl3]
          have hB1 : CongrEquiv B₃
              (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.toTerm l₂.toTerm)))
                l₀.flip.toTerm)
              (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) l₀.flip.toTerm)
                (.not (.or l₀.toTerm l₂.toTerm))) :=
            congr_or_right_comm _ _ _
          have h1 : StepModStar B₃ Δ₃Repair
              (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) l₀.flip.toTerm)
                (.not (.or l₀.toTerm l₂.toTerm)))
              (.or l₀.flip.toTerm (.not (.or l₀.toTerm l₂.toTerm))) :=
            (stepStar_not_or_lit_flip (B := B₃) (R := Δ₃Repair) hAbs hAbsD l₀ l₁).orLeft
          have hstep1 : StepModStar B₃ Δ₃Repair
              (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.toTerm l₂.toTerm)))
                l₀.flip.toTerm)
              (.or l₀.flip.toTerm (.not (.or l₀.toTerm l₂.toTerm))) := by
            rcases Relation.ReflTransGen.cases_head h1 with h | ⟨z, hz, hrest⟩
            · exfalso; have := congrArg Term.size h; simp at this
            · exact Relation.ReflTransGen.head (StepMod.of_congrEquiv_left hB1 hz) hrest
          obtain ⟨n, m, hred2, hn, hBn, hm⟩ := stepModStar_of_congrEquiv_nf3r
            (congr_comm hComm _ _)
            (stepStar_not_or_lit_flip (B := B₃) (R := Δ₃Repair) hAbs hAbsD l₀ l₂)
            (.nf2r (.nf1 (.nf0 (.lit l₀.flip))))
          exact ⟨n, m, hstep1.trans hred2, hn, hBn, hm⟩
      · -- Helper for `l₃.var = l₁.var` or `l₃.var = l₂.var`.
        have hcoll12 : ∀ (a b : Lit β), l₀.var ≠ a.var → l₀.var ≠ b.var → a.var ≠ b.var →
            CongrEquiv B₃
              (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or l₀.toTerm l₂.toTerm)))
              (.or (.not (.or a.toTerm l₀.toTerm)) (.not (.or l₀.toTerm b.toTerm))) →
            a.var = l₃.var →
            ∃ n m : BitCircuit β,
              StepModStar B₃ Δ₃Repair
                (.or (.or (.not (.or l₀.toTerm l₁.toTerm))
                  (.not (.or l₀.toTerm l₂.toTerm))) l₃.toTerm) n ∧
              Relation.Normal (StepMod B₃ Δ₃Repair) n ∧ CongrEquiv B₃ n m ∧ IsNF3Repair m := by
          intro a b h0a h0b hab hsw hav
          have hB1 : CongrEquiv B₃
              (.or (.or (.not (.or l₀.toTerm l₁.toTerm))
                (.not (.or l₀.toTerm l₂.toTerm))) l₃.toTerm)
              (.or (.or (.not (.or a.toTerm l₀.toTerm)) l₃.toTerm)
                (.not (.or l₀.toTerm b.toTerm))) :=
            (hsw.or (.refl _)).trans (congr_or_right_comm _ _ _)
          rcases Lit.eq_or_eq_flip_of_var_eq hav with rfl | hfl
          · have h1 : StepModStar B₃ Δ₃Repair
                (.or (.or (.not (.or a.toTerm l₀.toTerm)) a.toTerm)
                  (.not (.or l₀.toTerm b.toTerm)))
                (.or (.or a.toTerm l₀.flip.toTerm) (.not (.or l₀.toTerm b.toTerm))) :=
              (stepStar_not_or_lit_eq (B := B₃) (R := Δ₃Repair) hDN hDC a l₀).orLeft
            have hstep1 : StepModStar B₃ Δ₃Repair
                (.or (.or (.not (.or l₀.toTerm l₁.toTerm))
                  (.not (.or l₀.toTerm l₂.toTerm))) a.toTerm)
                (.or (.or a.toTerm l₀.flip.toTerm) (.not (.or l₀.toTerm b.toTerm))) := by
              rcases Relation.ReflTransGen.cases_head h1 with h | ⟨z, hz, hrest⟩
              · exfalso; have := congrArg Term.size h; simp at this
              · exact Relation.ReflTransGen.head (StepMod.of_congrEquiv_left hB1 hz) hrest
            have hB2 : CongrEquiv B₃
                (.or (.or a.toTerm l₀.flip.toTerm) (.not (.or l₀.toTerm b.toTerm)))
                (.or a.toTerm (.or (.not (.or l₀.toTerm b.toTerm)) l₀.flip.toTerm)) :=
              (congr_assoc hAssoc _ _ _).trans ((CongrEquiv.refl _).or (congr_comm hComm _ _))
            obtain ⟨n, m, hred2, hn, hBn, hm⟩ := stepModStar_of_congrEquiv_nf3r hB2
              (stepStar_not_or_lit_flip (B := B₃) (R := Δ₃Repair) hAbs hAbsD l₀ b).orRight
              (.nf2r (.nf1 (.or2 a l₀.flip (by simpa using h0a.symm))))
            exact ⟨n, m, hstep1.trans hred2, hn, hBn, hm⟩
          · have hl3 : l₃ = a.flip := by rw [hfl, Lit.flip_flip]
            rw [hl3] at hB1 ⊢
            have h1 : StepModStar B₃ Δ₃Repair
                (.or (.or (.not (.or a.toTerm l₀.toTerm)) a.flip.toTerm)
                  (.not (.or l₀.toTerm b.toTerm)))
                (.or a.flip.toTerm (.not (.or l₀.toTerm b.toTerm))) :=
              (stepStar_not_or_lit_flip (B := B₃) (R := Δ₃Repair) hAbs hAbsD a l₀).orLeft
            have hstep1 : StepModStar B₃ Δ₃Repair
                (.or (.or (.not (.or l₀.toTerm l₁.toTerm))
                  (.not (.or l₀.toTerm l₂.toTerm))) a.flip.toTerm)
                (.or a.flip.toTerm (.not (.or l₀.toTerm b.toTerm))) := by
              rcases Relation.ReflTransGen.cases_head h1 with h | ⟨z, hz, hrest⟩
              · exfalso; have := congrArg Term.size h; simp at this
              · exact Relation.ReflTransGen.head (StepMod.of_congrEquiv_left hB1 hz) hrest
            exact ⟨_, _, hstep1,
              StepMod.normal_of_congrEquiv (congr_comm hComm _ _)
                (isNF2R_normal (.negOr2Or l₀ b a.flip h0b (by simpa using h0a)
                  (by simpa using hab.symm))),
              congr_comm hComm _ _,
              .nf2r (.negOr2Or l₀ b a.flip h0b (by simpa using h0a) (by simpa using hab.symm))⟩
        by_cases h13 : l₁.var = l₃.var
        · exact hcoll12 l₁ l₂ h01 h02 h12 ((congr_comm hComm _ _).not.or (.refl _)) h13
        · by_cases h23 : l₂.var = l₃.var
          · exact hcoll12 l₂ l₁ h02 h01 h12.symm
              ((congr_comm hComm _ _).trans ((congr_comm hComm _ _).not.or (.refl _))) h23
          · exact ⟨_, _, .refl,
              isNF3Pos4_normal (.dual31Or l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23),
              .refl _, .pos4 (.dual31Or l₀ l₁ l₂ l₃ h01 h02 h03 h12 h13 h23)⟩

/-- Helper: reduce `¬(l₀ ∨ l₁) ∨ ¬(m₀ ∨ m₁)` (`1 + 1` both-negated case of Appendix B). -/
theorem reduce_or_notOr2_notOr2 {β : Type u} {l₀ l₁ m₀ m₁ : Lit β}
    (hl : l₀.var ≠ l₁.var) (hm : m₀.var ≠ m₁.var) :
    ∃ n m : BitCircuit β,
      StepModStar B₃ Δ₃Repair
        (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or m₀.toTerm m₁.toTerm))) n ∧
      Relation.Normal (StepMod B₃ Δ₃Repair) n ∧ CongrEquiv B₃ n m ∧ IsNF3Repair m := by
  have hComm : eqComm ∈ B₃ := Or.inl rfl
  -- Helper handling the case where `a₀.var = b₀.var` (after commuting inner pairs to front).
  have hshared : ∀ (a₀ a₁ b₀ b₁ : Lit β), a₀.var ≠ a₁.var → b₀.var ≠ b₁.var →
      CongrEquiv B₃
        (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or m₀.toTerm m₁.toTerm)))
        (.or (.not (.or a₀.toTerm a₁.toTerm)) (.not (.or b₀.toTerm b₁.toTerm))) →
      a₀.var = b₀.var →
      ∃ n m : BitCircuit β,
        StepModStar B₃ Δ₃Repair
          (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or m₀.toTerm m₁.toTerm))) n ∧
        Relation.Normal (StepMod B₃ Δ₃Repair) n ∧ CongrEquiv B₃ n m ∧ IsNF3Repair m := by
    intro a₀ a₁ b₀ b₁ ha hb hsw h0eq
    by_cases h1eq : a₁.var = b₁.var
    · -- Both variables match! 4 polarity combinations.
      rcases Lit.eq_or_eq_flip_of_var_eq h0eq with rfl | h0fl <;>
      rcases Lit.eq_or_eq_flip_of_var_eq h1eq with rfl | h1fl
      · -- `a₀ = b₀, a₁ = b₁`: `ruleIdem1`!
        exact stepModStar_of_congrEquiv_nf3r hsw (.single (stepMod_idem1 a₀ a₁))
          (.nf2r (.nf1 (.notOr2 a₀ a₁ ha)))
      · -- `a₀ = b₀, b₁ = a₁.flip`: `ruleDistr1`!
        have hb1 : b₁ = a₁.flip := by rw [h1fl, Lit.flip_flip]
        rw [hb1] at hsw
        have hsw' : CongrEquiv B₃
            (.or (.not (.or l₀.toTerm l₁.toTerm)) (.not (.or m₀.toTerm m₁.toTerm)))
            (.or (.not (.or a₁.toTerm a₀.toTerm)) (.not (.or a₁.flip.toTerm a₀.toTerm))) :=
          hsw.trans ((congr_comm hComm _ _).not.or (congr_comm hComm _ _).not)
        exact stepModStar_of_congrEquiv_nf3r hsw' (stepStar_distr1 a₁ a₀)
          (.nf2r (.nf1 (.nf0 (.lit a₀.flip))))
      · -- `b₀ = a₀.flip, a₁ = b₁`: `ruleDistr1`!
        have hb0 : b₀ = a₀.flip := by rw [h0fl, Lit.flip_flip]
        rw [hb0] at hsw
        exact stepModStar_of_congrEquiv_nf3r hsw (stepStar_distr1 a₀ a₁)
          (.nf2r (.nf1 (.nf0 (.lit a₁.flip))))
      · -- `b₀ = a₀.flip, b₁ = a₁.flip`: `xor2`!
        have hb0 : b₀ = a₀.flip := by rw [h0fl, Lit.flip_flip]
        have hb1 : b₁ = a₁.flip := by rw [h1fl, Lit.flip_flip]
        rw [hb0, hb1] at hsw
        exact stepModStar_of_congrEquiv_nf3r hsw Relation.ReflTransGen.refl (.xor2 a₀ a₁ ha)
    · -- Only `a₀.var = b₀.var` shared; `a₁.var ≠ b₁.var`!
      rcases Lit.eq_or_eq_flip_of_var_eq h0eq with rfl | h0fl
      · exact stepModStar_of_congrEquiv_nf3r hsw Relation.ReflTransGen.refl
          (.nf2r (.dual31 a₀ a₁ b₁ ha hb h1eq))
      · have hb0 : b₀ = a₀.flip := by rw [h0fl, Lit.flip_flip]
        have ha0b1 : a₀.var ≠ b₁.var := by rw [h0eq]; exact hb
        rw [hb0] at hsw
        exact stepModStar_of_congrEquiv_nf3r hsw Relation.ReflTransGen.refl
          (.mux34 a₀ a₁ b₁ ha ha0b1 h1eq)
  by_cases h00 : l₀.var = m₀.var
  · exact hshared l₀ l₁ m₀ m₁ hl hm (.refl _) h00
  · by_cases h01' : l₀.var = m₁.var
    · exact hshared l₀ l₁ m₁ m₀ hl hm.symm ((CongrEquiv.refl _).or (congr_comm hComm _ _).not) h01'
    · by_cases h10 : l₁.var = m₀.var
      · exact hshared l₁ l₀ m₀ m₁ hl.symm hm ((congr_comm hComm _ _).not.or (.refl _)) h10
      · by_cases h11 : l₁.var = m₁.var
        · exact hshared l₁ l₀ m₁ m₀ hl.symm hm.symm
            ((congr_comm hComm _ _).not.or (congr_comm hComm _ _).not) h11
        · exact ⟨_, _, .refl,
            isNF3Pos4_normal (.negOr2NegOr2 l₀ l₁ m₀ m₁ hl h00 h01' h10 h11 hm),
            .refl _, .pos4 (.negOr2NegOr2 l₀ l₁ m₀ m₁ hl h00 h01' h10 h11 hm)⟩

/-- Helper: reduce `c₀ ∨ c₁` where both `c₀` and `c₁` are `IsNF1` (`1 + 1` case of Appendix B). -/
theorem reduce_or_nf1_nf1 {β : Type u} {c₀ c₁ : BitCircuit β} (h0 : IsNF1 c₀) (h1 : IsNF1 c₁) :
    ∃ n m : BitCircuit β, StepModStar B₃ Δ₃Repair (.or c₀ c₁) n ∧
      Relation.Normal (StepMod B₃ Δ₃Repair) n ∧ CongrEquiv B₃ n m ∧ IsNF3Repair m := by
  have hComm : eqComm ∈ B₃ := Or.inl rfl
  have hAssoc : eqAssoc ∈ B₃ := Or.inr rfl
  cases h0 with
  | nf0 ha =>
    obtain ⟨n, m, hred, hn, hB, hm⟩ := reduce_or_nf2r_nf0 (.nf1 h1) ha
    have hsw : CongrEquiv B₃ (.or c₀ c₁) (.or c₁ c₀) := congr_comm hComm _ _
    rcases Relation.ReflTransGen.cases_head hred with rfl | ⟨z, hz, hrest⟩
    · exact ⟨_, m, .refl, StepMod.normal_of_congrEquiv hsw.symm hn, hsw.trans hB, hm⟩
    · exact ⟨n, m, Relation.ReflTransGen.head (StepMod.of_congrEquiv_left hsw hz) hrest, hn, hB, hm⟩
  | or2 l₀ l₁ hl =>
    -- `(l₀ ∨ l₁) ∨ c₁ =_{B₃} (c₁ ∨ l₀) ∨ l₁`!
    obtain ⟨m1, hm1, hred1⟩ := reduce_or_nf1_nf0 h1 (.lit l₀)
    have hred1' : StepModStar B₃ Δ₃Repair (.or c₁ l₀.toTerm) m1 :=
      hred1.mono subset_rfl (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair)
    -- Convert `m1 : IsNF2` to `IsNF2R`.
    have hm1r : ∃ m1' : BitCircuit β, IsNF2R m1' ∧ StepModStar B₃ Δ₃Repair m1 m1' := by
      cases hm1 with
      | nf1 h => exact ⟨_, .nf1 h, .refl⟩
      | or3 a b c hab hac hbc => exact ⟨_, .or3 a b c hab hac hbc, .refl⟩
      | notOr3 a b c hab hac hbc => exact ⟨_, .notOr3 a b c hab hac hbc, .refl⟩
      | negOr2Or a b c hab hac hbc => exact ⟨_, .negOr2Or a b c hab hac hbc, .refl⟩
      | notNegOr2Or a b c hab hac hbc =>
        exact ⟨_, .dual31 c a.flip b.flip (by simpa using hac.symm) (by simpa using hbc.symm)
          (by simpa using hab), stepStar_not_negOr2Or a b c⟩
    obtain ⟨m1', hm1', hred1''⟩ := hm1r
    obtain ⟨n, m, hred2, hn, hB, hm⟩ := reduce_or_nf2r_nf0 hm1' (.lit l₁)
    have hB0 : CongrEquiv B₃ (.or (.or l₀.toTerm l₁.toTerm) c₁)
        (.or (.or c₁ l₀.toTerm) l₁.toTerm) :=
      (congr_comm hComm _ _).trans (congr_assoc hAssoc _ _ _).symm
    have htot : StepModStar B₃ Δ₃Repair (.or (.or c₁ l₀.toTerm) l₁.toTerm) n :=
      (StepModStar.orLeft (hred1'.trans hred1'')).trans hred2
    rcases Relation.ReflTransGen.cases_head htot with rfl | ⟨z, hz, hrest⟩
    · exact ⟨_, m, .refl, StepMod.normal_of_congrEquiv hB0.symm hn, hB0.trans hB, hm⟩
    · exact ⟨n, m, Relation.ReflTransGen.head (StepMod.of_congrEquiv_left hB0 hz) hrest, hn, hB, hm⟩
  | notOr2 l₀ l₁ hl =>
    cases h1 with
    | nf0 hb => exact reduce_or_nf2r_nf0 (.nf1 (.notOr2 l₀ l₁ hl)) hb
    | or2 m₀ m₁ hm =>
      -- `¬(l₀ ∨ l₁) ∨ (m₀ ∨ m₁) =_{B₃} (¬(l₀ ∨ l₁) ∨ m₀) ∨ m₁`!
      obtain ⟨m1, hm1, hred1⟩ := reduce_or_nf1_nf0 (.notOr2 l₀ l₁ hl) (.lit m₀)
      have hred1' : StepModStar B₃ Δ₃Repair (.or (.not (.or l₀.toTerm l₁.toTerm)) m₀.toTerm) m1 :=
        hred1.mono subset_rfl (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair)
      have hm1r : ∃ m1' : BitCircuit β, IsNF2R m1' ∧ StepModStar B₃ Δ₃Repair m1 m1' := by
        cases hm1 with
        | nf1 h => exact ⟨_, .nf1 h, .refl⟩
        | or3 a b c hab hac hbc => exact ⟨_, .or3 a b c hab hac hbc, .refl⟩
        | notOr3 a b c hab hac hbc => exact ⟨_, .notOr3 a b c hab hac hbc, .refl⟩
        | negOr2Or a b c hab hac hbc => exact ⟨_, .negOr2Or a b c hab hac hbc, .refl⟩
        | notNegOr2Or a b c hab hac hbc =>
          exact ⟨_, .dual31 c a.flip b.flip (by simpa using hac.symm) (by simpa using hbc.symm)
            (by simpa using hab), stepStar_not_negOr2Or a b c⟩
      obtain ⟨m1', hm1', hred1''⟩ := hm1r
      obtain ⟨n, m, hred2, hn, hB, hm'⟩ := reduce_or_nf2r_nf0 hm1' (.lit m₁)
      have hB0 : CongrEquiv B₃ (.or (.not (.or l₀.toTerm l₁.toTerm)) (.or m₀.toTerm m₁.toTerm))
          (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) m₀.toTerm) m₁.toTerm) :=
        (congr_assoc hAssoc _ _ _).symm
      have htot : StepModStar B₃ Δ₃Repair
          (.or (.or (.not (.or l₀.toTerm l₁.toTerm)) m₀.toTerm) m₁.toTerm) n :=
        (StepModStar.orLeft (hred1'.trans hred1'')).trans hred2
      rcases Relation.ReflTransGen.cases_head htot with rfl | ⟨z, hz, hrest⟩
      · exact ⟨_, m, .refl, StepMod.normal_of_congrEquiv hB0.symm hn, hB0.trans hB, hm'⟩
      · exact ⟨n, m, Relation.ReflTransGen.head (StepMod.of_congrEquiv_left hB0 hz) hrest,
          hn, hB, hm'⟩
    | notOr2 m₀ m₁ hm => exact reduce_or_notOr2_notOr2 hl hm

/-- Every circuit of size `≤ 3` rewrites under `(Σ, B₃, Δ₃Repair)` to a normal form
`B₃`-equivalent to an `IsNF3Repair` representative. -/
theorem reduce_L3_repair {β : Type u} {c : BitCircuit β} (hc : c ∈ Lang 3) :
    ∃ n m : BitCircuit β, StepModStar B₃ Δ₃Repair c n ∧ Relation.Normal (StepMod B₃ Δ₃Repair) n ∧
      CongrEquiv B₃ n m ∧ IsNF3Repair m := by
  rw [mem_lang_iff] at hc
  induction c with
  | top =>
    exact ⟨.top, .top, .refl, isNF3Repair_normal (.nf2r (.nf1 (.nf0 .top))), .refl _,
      .nf2r (.nf1 (.nf0 .top))⟩
  | bvar b =>
    exact ⟨(Lit.pos b).toTerm, (Lit.pos b).toTerm, .refl,
      isNF3Repair_normal (.nf2r (.nf1 (.nf0 (.lit (.pos b))))), .refl _,
      .nf2r (.nf1 (.nf0 (.lit (.pos b))))⟩
  | cvar e => exact Empty.elim e
  | not t ih =>
    simp only [Term.size_not] at hc
    obtain ⟨nt, mt, hredt, _, hBt, hmt⟩ := ih hc
    obtain ⟨m', hm', hnot⟩ := reduce_not_nf3Repair hmt
    obtain ⟨n', m'', hred2, hn', hB2, hm''⟩ := stepModStar_of_congrEquiv_nf3r hBt.not hnot hm'
    exact ⟨n', m'', hredt.not.trans hred2, hn', hB2, hm''⟩
  | or a b _ _ =>
    simp only [Term.size_or] at hc
    by_cases h20 : a.size ≤ 2 ∧ b.size = 0
    · obtain ⟨na, ma, hreda, _, hBa, hma⟩ :=
        reduce_L2_repair (c := a) (by rw [mem_lang_iff]; exact h20.1)
      obtain ⟨nb, hnb, hredb⟩ := reduce_L0 (c := b) (by rw [mem_lang_iff]; omega)
      have hredb' : StepModStar B₃ Δ₃Repair b nb :=
        hredb.mono (Set.empty_subset _) (Δ0_subset_Δ1.trans (Δ1_subset_Δ2.trans
          (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair)))
      obtain ⟨n, m, hredm, hn, hBm, hm⟩ := reduce_or_nf2r_nf0 hma hnb
      have hB0 : CongrEquiv B₃ (.or na nb) (.or ma nb) := hBa.or (.refl _)
      rcases Relation.ReflTransGen.cases_head hredm with rfl | ⟨z, hz, hrest⟩
      · exact ⟨_, m, hreda.or hredb', StepMod.normal_of_congrEquiv hB0.symm hn, hB0.trans hBm, hm⟩
      · exact ⟨n, m, (hreda.or hredb').trans
          (Relation.ReflTransGen.head (StepMod.of_congrEquiv_left hB0 hz) hrest), hn, hBm, hm⟩
    · by_cases h02 : a.size = 0 ∧ b.size ≤ 2
      · obtain ⟨na, hna, hreda⟩ := reduce_L0 (c := a) (by rw [mem_lang_iff]; omega)
        obtain ⟨nb, mb, hredb, _, hBb, hmb⟩ :=
          reduce_L2_repair (c := b) (by rw [mem_lang_iff]; exact h02.2)
        have hreda' : StepModStar B₃ Δ₃Repair a na :=
          hreda.mono (Set.empty_subset _) (Δ0_subset_Δ1.trans (Δ1_subset_Δ2.trans
            (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair)))
        obtain ⟨n, m, hredm, hn, hBm, hm⟩ := reduce_or_nf2r_nf0 hmb hna
        have hB0 : CongrEquiv B₃ (.or na nb) (.or mb na) :=
          (congr_comm (Or.inl rfl) na nb).trans (hBb.or (.refl _))
        rcases Relation.ReflTransGen.cases_head hredm with rfl | ⟨z, hz, hrest⟩
        · exact ⟨_, m, hreda'.or hredb, StepMod.normal_of_congrEquiv hB0.symm hn, hB0.trans hBm, hm⟩
        · exact ⟨n, m, (hreda'.or hredb).trans
            (Relation.ReflTransGen.head (StepMod.of_congrEquiv_left hB0 hz) hrest), hn, hBm, hm⟩
      · have h11 : a.size ≤ 1 ∧ b.size ≤ 1 := by omega
        obtain ⟨na, hna, hreda⟩ := reduce_L1 (c := a) (by rw [mem_lang_iff]; exact h11.1)
        obtain ⟨nb, hnb, hredb⟩ := reduce_L1 (c := b) (by rw [mem_lang_iff]; exact h11.2)
        have hreda' : StepModStar B₃ Δ₃Repair a na :=
          hreda.mono B1_subset_B2 (Δ1_subset_Δ2.trans (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair))
        have hredb' : StepModStar B₃ Δ₃Repair b nb :=
          hredb.mono B1_subset_B2 (Δ1_subset_Δ2.trans (Δ2_subset_Δ3.trans Δ3_subset_Δ3Repair))
        obtain ⟨n, m, hredm, hn, hBm, hm⟩ := reduce_or_nf1_nf1 hna hnb
        exact ⟨n, m, (hreda'.or hredb').trans hredm, hn, hBm, hm⟩

end Papers.arxiv_2507_21731

end
