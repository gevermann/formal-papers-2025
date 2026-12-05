module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Márton Hajdu, Laura Kovács, Andrei
   Voronkov, "Partial Redundancy in Saturation", arXiv:2505.22213,
   https://arxiv.org/abs/2505.22213. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_22213.Counterexamples

/-!
# Extended Counterexample (`LiteralPaRCSingleEqFac`) and Live `RepairedPaRC` Refutation

This module extends `Counterexamples` in two directions on the same 3-constant instance
`Σ₃ = {a, b, c}`, `c ≻ b ≻ a`, `S₀ = {c ≈ b ∨ c ≈ a, c ≉ b, c ≉ a}`:

1. Even if Figure 1's `EqFac` rule is modified to underline only the first positive literal
   (`LiteralPaRCSingleEqFac`, matching `main.tex:607`), we construct an explicit 6-step fair
   saturation `singleEqFacFairSat` that still fails to derive `□ \ ⊥`, proving
   `literal_singleEqFac_completeness_false`.
2. In contrast, under `RepairedPaRC` (replacing Figure 1's conditions (5)–(6) with standard
   literal-ordering maximality), we exhibit a 4-step refutation `repairedPaRC_refutes_cxInitSet`
   deriving `□ \ ⊥` at stage 4.

## Main definitions

- `cxC4`, `cxC5`, `cxC6`, `cxC7`, `cxC8`, `cxC8Top`: clauses derived in the 6-step
  `LiteralPaRCSingleEqFac` saturation.
- `singleEqFacStage`, `singleEqFacFairSat`: fair saturation of `S₀` under
  `LiteralPaRCSingleEqFac` with `maximalSelection ord3`.

## Main results

- `literal_singleEqFac_completeness_false`: refutation of literal Theorem 1 (`main.tex:380-382`)
  persisting under single-underlined `EqFac` (`main.tex:607`).
- `repairedPaRC_refutes_cxInitSet`: `RepairedPaRC` derives `□ \ ⊥` from `S₀` in 4 steps.
-/

public section

namespace Papers.arxiv_2505_22213

open FirstOrder Language

/-! ### Disproof persisting under single-underlined `EqFac` (`main.tex:607`) -/

/-- `C₄ = c ≈ b ∨ b ≉ a` (derived by single-underlined `EqFac` on `C₁`). -/
@[expose] def cxC4 : Clause lang3 ℕ := Literal.pos tC tB ::ₘ Literal.neg tB tA ::ₘ 0

/-- `C₅ = b ≉ b ∨ b ≉ a` (derived by `Sup(C₄, C₂)`). -/
@[expose] def cxC5 : Clause lang3 ℕ := Literal.neg tB tB ::ₘ Literal.neg tB tA ::ₘ 0

/-- `C₆ = b ≉ a` (derived by `EqRes(C₅)`). -/
@[expose] def cxC6 : Clause lang3 ℕ := {Literal.neg tB tA}

/-- `C₇ = b ≉ a ∨ b ≉ a` (derived by `Sup(C₄, C₃)`). -/
@[expose] def cxC7 : Clause lang3 ℕ := Literal.neg tB tA ::ₘ Literal.neg tB tA ::ₘ 0

/-- `C₈ = b ≈ b ∨ b ≉ a ∨ b ≉ a` (tautology derived by `Sup(C₄, C₄)`, marked `⊤` at stage 6). -/
@[expose] def cxC8 : Clause lang3 ℕ :=
  Literal.pos tB tB ::ₘ Literal.neg tB tA ::ₘ Literal.neg tB tA ::ₘ 0

/-- Partial clause `C₈ \ (⊥ ∨ ⊤)`. -/
@[expose] def cxC8Top : PartialClause lang3 ℕ :=
  (PartialClause.ofClause cxC8).orFormula ⊤ (fun _ h ↦ False.elim (by
    change HasFreeVar _ (BoundedFormula.falsum.imp BoundedFormula.falsum) at h
    exact h.elim id id))

private lemma maximalSelection_pair {l₁ l₂ : Literal lang3 ℕ}
    (hgt : ord3.litGt (l₁.subst (fun _ ↦ gA)) (l₂.subst (fun _ ↦ gA))) :
    maximalSelection ord3 (l₁ ::ₘ l₂ ::ₘ 0) l₁ := by
  refine ⟨Multiset.mem_cons_self _ _, fun _ ↦ gA,
    Multiset.mem_map_of_mem _ (Multiset.mem_cons_self _ _), fun L' hL' hlt ↦ ?_⟩
  simp only [Clause.subst_cons, Clause.subst_zero, Multiset.mem_cons,
    Multiset.notMem_zero, or_false] at hL'
  rcases hL' with rfl | rfl
  · exact ord3.litLt_irrefl _ hlt
  · exact ord3.litLt_asymm hgt hlt

private lemma maximalSelection_cxC1_cB : maximalSelection ord3 cxC1 (Literal.pos tC tB) := by
  apply maximalSelection_pair
  have h1 : (Literal.pos tC tB).subst (fun _ ↦ gA) = Literal.pos gC gB := by simp
  have h2 : (Literal.pos tC tA).subst (fun _ ↦ gA) = Literal.pos gC gA := by simp
  rw [h1, h2, Literal.pos_comm gC gB, Literal.pos_comm gC gA]
  exact ord3.litGt_pos_of_gt_left gt_gB_gA

private lemma maximalSelection_cxC4_cB : maximalSelection ord3 cxC4 (Literal.pos tC tB) := by
  apply maximalSelection_pair
  have h1 : (Literal.pos tC tB).subst (fun _ ↦ gA) = Literal.pos gC gB := by simp
  have h2 : (Literal.neg tB tA).subst (fun _ ↦ gA) = Literal.neg gB gA := by simp
  rw [h1, h2]
  refine ord3.litGt_of_mem_gt_all (u := gC) (Sym2.mem_mk_left _ _) fun w hw ↦ ?_
  simp only [Literal.neg_terms, Sym2.mem_iff] at hw
  rcases hw with rfl | rfl
  · exact gt_gC_gB
  · exact gt_gC_gA

private lemma maximalSelection_singleton (lit : Literal lang3 ℕ) :
    maximalSelection ord3 {lit} lit := by
  refine ⟨Multiset.mem_singleton_self _, fun _ ↦ gA,
    Multiset.mem_map_of_mem _ (Multiset.mem_singleton_self _), fun L' hL' hgt ↦ ?_⟩
  simp only [Clause.subst_singleton, Multiset.mem_singleton] at hL'
  exact ord3.litLt_irrefl _ (hL' ▸ hgt)

private lemma maximalSelection_cxC5_bB : maximalSelection ord3 cxC5 (Literal.neg tB tB) := by
  apply maximalSelection_pair
  have h1 : (Literal.neg tB tB).subst (fun _ ↦ gA) = Literal.neg gB gB := by simp
  have h2 : (Literal.neg tB tA).subst (fun _ ↦ gA) = Literal.neg gB gA := by simp
  rw [h1, h2, Literal.neg_comm gB gB, Literal.neg_comm gB gA]
  exact ord3.litGt_neg_of_gt_left gt_gB_gA

private lemma singleEqFac_sup_from_C4 (pol : Bool) (gt : GroundTerm lang3) (hgt : ord3.gt gC gt)
    (C₂ : Clause lang3 ℕ)
    (hsel₂ : maximalSelection ord3 (Literal.mkPol pol tC (ofGroundTerm gt) ::ₘ C₂)
      (Literal.mkPol pol tC (ofGroundTerm gt)))
    (hC₂_lt : pol = true → ∀ lit ∈ C₂, ∀ u ∈ lit.terms, u = tB ∨ u = tA) :
    LiteralPaRCSingleEqFac struct3 (maximalSelection ord3)
      [PartialClause.ofClause cxC4,
       PartialClause.ofClause (Literal.mkPol pol tC (ofGroundTerm gt) ::ₘ C₂)]
      [cxC4, Clause.relabel (Equiv.refl ℕ) (Literal.mkPol pol tC (ofGroundTerm gt) ::ₘ C₂)]
      Subst.id (Literal.mkPol pol tB (ofGroundTerm gt) ::ₘ (Literal.neg tB tA ::ₘ C₂)) := by
  have hgr_C4 : IsGroundClause3 cxC4 := by
    intro lit hlit u hu
    simp only [cxC4, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hlit
    rcases hlit with rfl | rfl <;>
      (simp only [Literal.pos_terms, Literal.neg_terms, Sym2.mem_iff] at hu
       rcases hu with rfl | rfl <;> exact isGroundTerm_ofGroundTerm _)
  have hconc_eq :
      Clause.subst (Subst.id (L := lang3) (V := ℕ))
        (Literal.mkPol pol ((TermContext.hole.relabel (Equiv.refl ℕ)).fill tB)
          ((ofGroundTerm gt).relabel (Equiv.refl ℕ)) ::ₘ
          ((Literal.neg tB tA ::ₘ 0) + Clause.relabel (Equiv.refl ℕ) C₂)) =
        Literal.mkPol pol tB (ofGroundTerm gt) ::ₘ (Literal.neg tB tA ::ₘ C₂) := by
    rw [clause_subst_id_eq, clause_relabel_refl, relabel_ofGround_eq]
    simp [TermContext.relabel_hole, TermContext.fill_hole]
  rw [← hconc_eq]
  refine LiteralPaRCSingleEqFac.ofLiteral
    (LiteralPaRC.sup (PartialClause.ofClause cxC4)
      (PartialClause.ofClause (Literal.mkPol pol tC (ofGroundTerm gt) ::ₘ C₂))
      tC tB (Literal.neg tB tA ::ₘ 0) pol .hole tC (ofGroundTerm gt) C₂ (Equiv.refl ℕ)
      Subst.id rfl maximalSelection_cxC4_cB rfl hsel₂
      (fun x hx _ ↦ not_clauseHasVar_of_ground hgr_C4 x hx)
      (by rw [tC_relabel]; exact idMGU_refl tC)
      (by intro x heq; rw [tC_relabel] at heq; exact tC_ne_var x heq)
      ?_ ?_ ?_ ?_ ?_ ?_)
  · refine not_substModels_of_ground_false _ fun h ↦ ?_
    rw [struct3.groundModels_geFormula] at h
    simp only [tB_subst_ground, tC_subst_ground] at h
    exact ord3.not_ge_iff_gt.mpr gt_gC_gB h
  · refine not_substModels_of_ground_false _ fun h ↦ ?_
    rw [struct3.groundModels_geFormula] at h
    simp only [TermContext.relabel_hole, TermContext.fill_hole, tC_relabel, tC_subst_ground,
      relabel_ofGround_eq, subst_ground_lang3] at h
    exact ord3.not_ge_iff_gt.mpr hgt h
  · refine not_substModels_of_ground_false _ fun h ↦ ?_
    rw [struct3.groundModels_clauseGeFormula] at h
    obtain ⟨lit, hlit, u, hu, hge⟩ := h
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hlit; subst hlit
    simp only [Literal.neg_terms, Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · simp only [tB_subst_ground, tC_subst_ground] at hge
      exact ord3.not_ge_iff_gt.mpr gt_gC_gB hge
    · simp only [tA_subst_ground, tC_subst_ground] at hge
      exact ord3.not_ge_iff_gt.mpr gt_gC_gA hge
  · intro hpol
    refine not_substModels_of_ground_false _ fun h ↦ ?_
    rw [struct3.groundModels_clauseGeFormula, clause_relabel_refl] at h
    obtain ⟨lit, hlit, u, hu, hge⟩ := h
    simp only [TermContext.relabel_hole, TermContext.fill_hole, tC_relabel,
      tC_subst_ground] at hge
    rcases hC₂_lt hpol lit hlit u hu with rfl | rfl
    · simp only [tB_subst_ground] at hge
      exact ord3.not_ge_iff_gt.mpr gt_gC_gB hge
    · simp only [tA_subst_ground] at hge
      exact ord3.not_ge_iff_gt.mpr gt_gC_gA hge
  · exact struct3.not_substModels_bot _
  · refine not_substModels_of_ground_false _ fun h ↦ ?_
    have hrel := (struct3.groundModels_relabelEquiv (Equiv.refl ℕ) _ _).mp h
    let _ : lang3.Structure (GroundTerm lang3) := struct3.struct
    exact Formula.realize_bot.mp hrel

/-- The 6-step fair saturation of `S₀` under `LiteralPaRCSingleEqFac` with
`maximalSelection ord3`. -/
noncomputable def singleEqFacStage : ℕ → Set (PartialClause lang3 ℕ)
  | 0 => {PartialClause.ofClause cxC1, cxC2Bot 0, PartialClause.ofClause cxC3}
  | 1 => insert (PartialClause.ofClause cxC4) (singleEqFacStage 0)
  | 2 => insert (PartialClause.ofClause cxC5) (singleEqFacStage 1)
  | 3 => insert (PartialClause.ofClause cxC6) (singleEqFacStage 2)
  | 4 => insert (PartialClause.ofClause cxC7) (singleEqFacStage 3)
  | 5 => insert (PartialClause.ofClause cxC8) (singleEqFacStage 4)
  | 6 => insert cxC8Top (singleEqFacStage 5 \ {PartialClause.ofClause cxC8})
  | n + 7 => insert (cxC2Bot (n + 1)) (singleEqFacStage (n + 6) \ {cxC2Bot n})

private lemma cxC2Bot_mem_stage (k : ℕ) : cxC2Bot k ∈ singleEqFacStage (k + 6) := by
  induction k with
  | zero =>
    have hne : cxC2Bot 0 ≠ PartialClause.ofClause cxC8 := by
      intro h; have := congrArg (fun P ↦ Multiset.card P.clause) h
      simp [cxC8] at this
    exact Set.mem_insert_of_mem _ ⟨by simp [singleEqFacStage], hne⟩
  | succ k _ => exact Set.mem_insert _ _

private lemma singleEqFacStage_step (i : ℕ) :
    SaturationStep struct3 (LiteralPaRCSingleEqFac struct3 (maximalSelection (V := ℕ) ord3))
      (singleEqFacStage i) (singleEqFacStage (i + 1)) := by
  match i with
  | 0 =>
    left
    refine ⟨[PartialClause.ofClause cxC1], [cxC1], Subst.id, cxC4,
      fun P hP ↦ by
        simp only [List.mem_singleton] at hP; subst hP; simp [singleEqFacStage],
      ?_, rfl⟩
    have hconc : Clause.subst (Subst.id (L := lang3) (V := ℕ))
        (Literal.pos tC tB ::ₘ Literal.neg tB tA ::ₘ 0) = cxC4 := clause_subst_id_eq cxC4
    rw [← hconc]
    refine LiteralPaRCSingleEqFac.eqFacSingle (PartialClause.ofClause cxC1) tC tB tC tA 0 Subst.id
      rfl maximalSelection_cxC1_cB (idMGU_refl tC) ?_ ?_ ?_ (struct3.not_substModels_bot _)
    · refine not_substModels_of_ground_false _ fun h ↦ ?_
      rw [struct3.groundModels_geFormula] at h
      simp only [tB_subst_ground, tC_subst_ground] at h
      exact ord3.not_ge_iff_gt.mpr gt_gC_gB h
    · refine not_substModels_of_ground_false _ fun h ↦ ?_
      rw [struct3.groundModels_gtFormula] at h
      simp only [tA_subst_ground, tB_subst_ground] at h
      exact ord3.asymm gt_gB_gA h
    · refine not_substModels_of_ground_false _ fun h ↦ ?_
      rw [struct3.groundModels_clauseGtFormula] at h
      obtain ⟨lit, hlit, _⟩ := h; exact Multiset.notMem_zero lit hlit
  | 1 =>
    left
    refine ⟨[PartialClause.ofClause cxC4, cxC2Bot 0],
      [cxC4, Clause.relabel (Equiv.refl ℕ) cxC2], Subst.id, cxC5,
      fun P hP ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl <;> simp [singleEqFacStage], ?_, rfl⟩
    have hC2eq :
        cxC2Bot 0 = PartialClause.ofClause (Literal.mkPol false tC (ofGroundTerm gB) ::ₘ 0) :=
      by ext <;> rfl
    rw [hC2eq]
    exact singleEqFac_sup_from_C4 false gB gt_gC_gB 0 (maximalSelection_singleton _)
      (by intro h; cases h)
  | 2 =>
    left
    refine ⟨[PartialClause.ofClause cxC5], [cxC5], Subst.id, cxC6,
      fun P hP ↦ by
        simp only [List.mem_singleton] at hP; subst hP; simp [singleEqFacStage],
      ?_, rfl⟩
    have hconc : Clause.subst (Subst.id (L := lang3) (V := ℕ)) {Literal.neg tB tA} = cxC6 :=
      clause_subst_id_eq cxC6
    rw [← hconc]
    exact LiteralPaRCSingleEqFac.ofLiteral
      (LiteralPaRC.eqRes (PartialClause.ofClause cxC5) tB tB {Literal.neg tB tA} Subst.id
        rfl maximalSelection_cxC5_bB (idMGU_refl tB) (struct3.not_substModels_bot _))
  | 3 =>
    left
    refine ⟨[PartialClause.ofClause cxC4, PartialClause.ofClause cxC3],
      [cxC4, Clause.relabel (Equiv.refl ℕ) cxC3], Subst.id, cxC7,
      fun P hP ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl <;> simp [singleEqFacStage], ?_, rfl⟩
    exact singleEqFac_sup_from_C4 false gA gt_gC_gA 0 (maximalSelection_singleton _)
      (by intro h; cases h)
  | 4 =>
    left
    refine ⟨[PartialClause.ofClause cxC4, PartialClause.ofClause cxC4],
      [cxC4, Clause.relabel (Equiv.refl ℕ) cxC4], Subst.id, cxC8,
      fun P hP ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl <;> simp [singleEqFacStage], ?_, rfl⟩
    exact singleEqFac_sup_from_C4 true gB gt_gC_gB {Literal.neg tB tA} maximalSelection_cxC4_cB
      fun _ lit hlit u hu ↦ by
        simp only [Multiset.mem_singleton] at hlit; subst hlit
        simp only [Literal.neg_terms, Sym2.mem_iff] at hu; exact hu
  | 5 =>
    right
    have hR₂ : ∀ x, HasFreeVar x (⊤ : RedundancyFormula lang3 ℕ) → ClauseHasVar x cxC8 := by
      intro x hx
      change HasFreeVar x (BoundedFormula.falsum.imp BoundedFormula.falsum) at hx
      exact False.elim (hx.elim id id)
    refine ⟨PartialClause.ofClause cxC8, ⊤, hR₂, by simp [singleEqFacStage], ?_, rfl⟩
    intro θ hθ _
    rw [Clause.toGround_subst_eq_groundSubst]
    have hmem : Literal.pos gB gB ∈ Clause.subst θ.toGroundAssign cxC8 := by
      simp [cxC8]
    exact isRedundant_of_mem_pos_refl ord3 hmem _
  | n + 6 =>
    right
    refine ⟨cxC2Bot n, ⊥, fun _ h ↦ False.elim h, cxC2Bot_mem_stage n, isAdmissible_bot _ _, ?_⟩
    have heq : (cxC2Bot n).orFormula ⊥ (fun _ h ↦ False.elim h) = cxC2Bot (n + 1) := by
      ext <;> rfl
    rw [heq]; rfl

/-- Fair saturation of `S₀` under `LiteralPaRCSingleEqFac` with `maximalSelection ord3`. -/
noncomputable def singleEqFacFairSat :
    Saturation (V := ℕ) struct3
      (LiteralPaRCSingleEqFac struct3 (maximalSelection (V := ℕ) ord3)) where
  stage := singleEqFacStage
  init_bot P hP := by rcases hP with rfl | rfl | rfl <;> rfl
  step := singleEqFacStage_step

private lemma singleEqFacStage_mem_clauses (i : ℕ) {P : PartialClause lang3 ℕ}
    (hP : P ∈ singleEqFacStage i) :
    P.clause ∈ ({cxC1, cxC2, cxC3, cxC4, cxC5, cxC6, cxC7, cxC8} : Set (Clause lang3 ℕ)) := by
  induction i generalizing P with
  | zero => rcases hP with rfl | rfl | rfl <;> simp
  | succ i ih =>
    match i with
    | 0 =>
      rcases Set.mem_insert_iff.mp hP with rfl | h
      · simp
      · exact ih h
    | 1 =>
      rcases Set.mem_insert_iff.mp hP with rfl | h
      · simp
      · exact ih h
    | 2 =>
      rcases Set.mem_insert_iff.mp hP with rfl | h
      · simp
      · exact ih h
    | 3 =>
      rcases Set.mem_insert_iff.mp hP with rfl | h
      · simp
      · exact ih h
    | 4 =>
      rcases Set.mem_insert_iff.mp hP with rfl | h
      · simp
      · exact ih h
    | 5 =>
      rcases Set.mem_insert_iff.mp hP with rfl | ⟨h, _⟩
      · simp [cxC8Top]
      · exact ih h
    | n + 6 =>
      rcases Set.mem_insert_iff.mp hP with rfl | ⟨h, _⟩
      · simp
      · exact ih h

private lemma cxC8_not_persistent :
    Clause.subst (fun _ : ℕ ↦ gA) cxC8 ∉ singleEqFacFairSat.Limit := by
  rintro ⟨i, hi⟩
  obtain ⟨P, hP, hPg⟩ := hi (max i 6) (le_max_left i 6)
  rw [PartialClause.mem_partialGroundInstances_iff] at hPg
  obtain ⟨ρ, hPρ, hnotR⟩ := hPg
  have hcard : P.clause.card = 3 := by
    have := congrArg Multiset.card hPρ; simpa [Clause.card_subst, cxC8] using this
  have honly : ∀ d : ℕ, ∀ Q ∈ singleEqFacStage (d + 6), Q.clause.card = 3 → Q = cxC8Top := by
    intro d
    induction d with
    | zero =>
      intro Q hQ hQc
      rcases Set.mem_insert_iff.mp hQ with rfl | ⟨hQ5, hne8⟩
      · rfl
      · exfalso
        simp only [singleEqFacStage, Set.mem_insert_iff, Set.mem_singleton_iff] at hQ5
        rcases hQ5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hne8 rfl
        all_goals (simp [cxC4, cxC5, cxC6, cxC7] at hQc)
    | succ d ih =>
      intro Q hQ hQc
      rcases Set.mem_insert_iff.mp hQ with rfl | ⟨hprev, _⟩
      · simp at hQc
      · exact ih Q hprev hQc
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right i 6)
  have hP8 : P = cxC8Top := honly d P (by rwa [show d + 6 = max i 6 by omega]) hcard
  subst hP8
  apply hnotR
  let _ : lang3.Structure (GroundTerm lang3) := struct3.struct
  change (⊥ ⊔ (⊤ : RedundancyFormula lang3 ℕ)).Realize ρ
  rw [Formula.realize_sup]
  exact Or.inr (Formula.realize_top.mpr trivial)

private lemma singleEqFacFairSat_isFairUnion : singleEqFacFairSat.IsFairUnion := by
  intro ps cs σ conc ρ hps hinf hlim
  have hne_cxC8 : ∀ C ∈ cs, C ≠ cxC8 := by
    intro C hC rfl
    have hground_eq : Clause.subst (fun x ↦ (σ x).subst ρ) cxC8 =
        Clause.subst (fun _ : ℕ ↦ gA) cxC8 := by
      simp [cxC8]
    exact cxC8_not_persistent (hground_eq ▸ hlim cxC8 hC)
  have hcl_mem : ∀ P ∈ ps,
      P.clause ∈ ({cxC1, cxC2, cxC3, cxC4, cxC5, cxC6, cxC7, cxC8} : Set (Clause lang3 ℕ)) := by
    intro P hP
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hps P hP)
    exact singleEqFacStage_mem_clauses i hi
  have hgr_all : ∀ C,
      C ∈ ({cxC1, cxC2, cxC3, cxC4, cxC5, cxC6, cxC7, cxC8} : Set (Clause lang3 ℕ)) →
      IsGroundClause3 C := by
    intro C hC lit hlit u hu
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [mem_cxC1_iff, mem_cxC2_iff, mem_cxC3_iff, cxC4, cxC5, cxC6, cxC7, cxC8,
        Multiset.mem_cons, Multiset.mem_singleton, Multiset.notMem_zero, or_false] at hlit
       rcases hlit with rfl | rfl | rfl <;>
         (simp only [Literal.pos_terms, Literal.neg_terms, Sym2.mem_iff] at hu
          rcases hu with rfl | rfl <;> exact isGroundTerm_ofGroundTerm _))
  have hnoPos : ∀ {C : Clause lang3 ℕ} {l r : lang3.Term ℕ},
      C ∈ ({cxC2, cxC3, cxC5, cxC6, cxC7} : Set (Clause lang3 ℕ)) → Literal.pos l r ∉ C := by
    intro C l r hC hm
    have hall_neg : ∀ lit ∈ C, lit.polarity = false := by
      intro lit hlit
      rcases hC with rfl | rfl | rfl | rfl | rfl <;>
        (simp only [mem_cxC2_iff, mem_cxC3_iff, cxC5, cxC6, cxC7, Multiset.mem_cons,
          Multiset.mem_singleton, Multiset.notMem_zero, or_false] at hlit
         rcases hlit with rfl | rfl <;> rfl)
    exact absurd (hall_neg _ hm) (by simp)
  have hEqFac : ∀ (P₀ : PartialClause lang3 ℕ) (s t s' t' : lang3.Term ℕ) (C : Clause lang3 ℕ),
      P₀ ∈ ps → P₀.clause ∈ cs → P₀.clause = Literal.pos s t ::ₘ Literal.pos s' t' ::ₘ C →
      IsIdempotentMGU σ s s' →
      ¬ struct3.SubstModels σ (struct3.geFormula t s) →
      ¬ struct3.SubstModels σ (struct3.gtFormula t' t) →
      ∃ j, PartialClause.ofClause (Clause.subst σ (Literal.pos s t ::ₘ Literal.neg t t' ::ₘ C)) ∈
        singleEqFacStage j := by
    intro P₀ s t s' t' C hP₀ hP₀c hde hmgu hc2 hc3
    have hP₀_cl : P₀.clause = cxC1 := by
      rcases hcl_mem P₀ hP₀ with h | h | h | h | h | h | h | h
      · exact h
      · exact False.elim (hnoPos (by simp) (h ▸ hde ▸ Multiset.mem_cons_self _ _))
      · exact False.elim (hnoPos (by simp) (h ▸ hde ▸ Multiset.mem_cons_self _ _))
      · exfalso
        have h2p : (P₀.clause.filter fun l ↦ l.polarity = true).card ≥ 2 := by
          rw [hde, Multiset.filter_cons_of_pos _ (by simp), Multiset.filter_cons_of_pos _ (by simp)]
          simp
        rw [h] at h2p
        have h1p : (cxC4.filter fun l ↦ l.polarity = true).card = 1 := by
          rw [cxC4, Multiset.filter_cons_of_pos _ (by simp),
            Multiset.filter_cons_of_neg _ (by simp)]
          simp
        omega
      · exact False.elim (hnoPos (by simp) (h ▸ hde ▸ Multiset.mem_cons_self _ _))
      · exact False.elim (hnoPos (by simp) (h ▸ hde ▸ Multiset.mem_cons_self _ _))
      · exact False.elim (hnoPos (by simp) (h ▸ hde ▸ Multiset.mem_cons_self _ _))
      · exact False.elim (hne_cxC8 P₀.clause hP₀c h)
    have hC0 : C = 0 := Multiset.card_eq_zero.mp (by
      have hc := congrArg Multiset.card (hP₀_cl.symm.trans hde)
      simp only [card_cxC1, Multiset.card_cons] at hc; omega)
    subst hC0
    have hgr_raw : IsGroundClause3 (Literal.pos s t ::ₘ Literal.neg t t' ::ₘ 0) := by
      obtain ⟨h1, h2⟩ := isGround3_of_mem_cons (hde ▸ hP₀_cl ▸ hgr_all cxC1 (by simp))
      obtain ⟨h3, _⟩ := isGround3_of_mem_cons h2
      intro lit hlit u hu
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hlit
      rcases hlit with rfl | rfl
      · exact h1 u hu
      · simp only [Literal.neg_terms, Sym2.mem_iff] at hu
        rcases hu with hu | hu
        · exact hu ▸ h1 t (Sym2.mem_mk_right _ _)
        · exact hu ▸ h3 t' (Sym2.mem_mk_right _ _)
    rw [clause_subst_of_isGround3 hgr_raw]
    rcases cxC1_pos_cases (hP₀_cl.symm.trans hde) with ⟨rfl, rfl, h2⟩ | ⟨rfl, rfl, _⟩ |
        ⟨rfl, rfl, h2⟩ | ⟨rfl, rfl, _⟩
    · have h2' : Literal.pos s' t' = Literal.pos tC tA := Multiset.singleton_inj.mp h2
      rcases Sym2.eq_iff.mp (congrArg Literal.terms h2') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨1, Set.mem_insert _ _⟩
      · exfalso; have hu := hmgu.1.1; simp only [isUnifier_iff, tC_subst, tA_subst] at hu
        exact tTerm_lang3_ne.2.1 hu.symm
    · exfalso; apply hc2; rw [struct3.substModels_iff_groundModels]; intro ρ'
      rw [struct3.groundModels_geFormula]; simp only [tB_subst_ground, tC_subst_ground]
      exact Or.inl gt_gC_gB
    · have h2' : Literal.pos s' t' = Literal.pos tC tB := Multiset.singleton_inj.mp h2
      rcases Sym2.eq_iff.mp (congrArg Literal.terms h2') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exfalso; apply hc3; rw [struct3.substModels_iff_groundModels]; intro ρ'
        rw [struct3.groundModels_gtFormula]; simp only [tA_subst_ground, tB_subst_ground]
        exact gt_gB_gA
      · exfalso; have hu := hmgu.1.1; simp only [isUnifier_iff, tC_subst, tB_subst] at hu
        exact tTerm_lang3_ne.2.2 hu.symm
    · exfalso; apply hc2; rw [struct3.substModels_iff_groundModels]; intro ρ'
      rw [struct3.groundModels_geFormula]; simp only [tA_subst_ground, tC_subst_ground]
      exact Or.inl gt_gC_gA
  cases hinf with
  | eqFacSingle P₀ s t s' t' C σ hP₀ _ hmgu hc2 hc3 _ _ =>
    exact hEqFac P₀ s t s' t' C (by simp) (by simp) hP₀ hmgu hc2 hc3
  | ofLiteral hlit =>
    cases hlit with
    | eqFac P₀ s t s' t' C σ hP₀ _ _ hmgu hc2 hc3 _ _ =>
      exact hEqFac P₀ s t s' t' C (by simp) (by simp) hP₀ hmgu hc2 hc3
    | eqRes P₀ s t C σ hP₀ _ hmgu _ =>
      have hst : s.subst σ = t.subst σ := hmgu.1.1
      have hne_pair : ∀ (g₁ g₂ : GroundTerm lang3), g₁ ≠ g₂ →
          s(s, t) = s(ofGroundTerm g₁, ofGroundTerm g₂) → False := by
        intro g₁ g₂ hne heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [subst_ofGround_eq] at hst; exact hne (ofGroundTerm_injective hst)
        · simp only [subst_ofGround_eq] at hst; exact hne (ofGroundTerm_injective hst.symm)
      rcases hcl_mem P₀ (by simp) with h | h | h | h | h | h | h | h
      · exfalso; have hm : Literal.neg s t ∈ cxC1 := h ▸ hP₀ ▸ Multiset.mem_cons_self _ _
        rw [mem_cxC1_iff] at hm
        rcases hm with e | e <;>
          exact absurd (congrArg Literal.polarity e) (by simp)
      · exfalso; have hm : Literal.neg s t ∈ cxC2 := h ▸ hP₀ ▸ Multiset.mem_cons_self _ _
        rw [mem_cxC2_iff] at hm
        exact hne_pair gC gB groundTerm_lang3_ne.2.2.symm (congrArg Literal.terms hm)
      · exfalso; have hm : Literal.neg s t ∈ cxC3 := h ▸ hP₀ ▸ Multiset.mem_cons_self _ _
        rw [mem_cxC3_iff] at hm
        exact hne_pair gC gA groundTerm_lang3_ne.2.1.symm (congrArg Literal.terms hm)
      · exfalso; have hm : Literal.neg s t ∈ cxC4 := h ▸ hP₀ ▸ Multiset.mem_cons_self _ _
        simp only [cxC4, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
        rcases hm with e | e
        · exact absurd (congrArg Literal.polarity e) (by simp)
        · exact hne_pair gB gA groundTerm_lang3_ne.1.symm (congrArg Literal.terms e)
      · have hm : Literal.neg s t ∈ cxC5 := h ▸ hP₀ ▸ Multiset.mem_cons_self _ _
        simp only [cxC5, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
        rcases hm with e | e
        · have hC : C = cxC6 := by
            have h1 : Literal.neg tB tB ::ₘ Literal.neg tB tA ::ₘ 0 = Literal.neg tB tB ::ₘ C := by
              simpa [cxC5, e] using h.symm.trans hP₀
            exact ((Multiset.cons_inj_right (Literal.neg tB tB)).mp h1).symm
          rw [hC, clause_subst_of_isGround3 (hgr_all cxC6 (by simp))]
          exact ⟨3, Set.mem_insert _ _⟩
        · exact False.elim (hne_pair gB gA groundTerm_lang3_ne.1.symm (congrArg Literal.terms e))
      · exfalso; have hm : Literal.neg s t ∈ cxC6 := h ▸ hP₀ ▸ Multiset.mem_cons_self _ _
        simp only [cxC6, Multiset.mem_singleton] at hm
        exact hne_pair gB gA groundTerm_lang3_ne.1.symm (congrArg Literal.terms hm)
      · exfalso; have hm : Literal.neg s t ∈ cxC7 := h ▸ hP₀ ▸ Multiset.mem_cons_self _ _
        simp only [cxC7, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
        rcases hm with e | e <;>
          exact hne_pair gB gA groundTerm_lang3_ne.1.symm (congrArg Literal.terms e)
      · exact False.elim (hne_cxC8 P₀.clause (by simp) h)
    | sup P₁ P₂ l r C₁ pol ctx l' t C₂ π σ hP₁ _ hP₂ _ _ hmgu _ hc3 hc4 hc5 hc6 _ _ =>
      have hctx : ctx = .hole := termContext_lang3_eq_hole ctx
      subst hctx
      simp only [TermContext.relabel_hole, TermContext.fill_hole] at hP₂ hc4 hc6 ⊢
      have hgrP₂ : IsGroundClause3 P₂.clause := hgr_all P₂.clause (hcl_mem P₂ (by simp))
      have hrelP₂ : Clause.relabel π P₂.clause = P₂.clause := clause_relabel_of_isGround3 hgrP₂ π
      have hne8₂ : P₂.clause ≠ cxC8 := by
        have := hne_cxC8 (Clause.relabel π P₂.clause) (by simp); rwa [hrelP₂] at this
      have hP₁_C4 : l = tC ∧ r = tB ∧ C₁ = {Literal.neg tB tA} := by
        rcases hcl_mem P₁ (by simp) with h | h | h | h | h | h | h | h
        · exact False.elim (cxC1_sup_blocked (h.symm.trans hP₁) hc3 hc5)
        · exact False.elim (hnoPos (by simp) (h ▸ hP₁ ▸ Multiset.mem_cons_self _ _))
        · exact False.elim (hnoPos (by simp) (h ▸ hP₁ ▸ Multiset.mem_cons_self _ _))
        · have hm : Literal.pos l r ∈ cxC4 := h ▸ hP₁ ▸ Multiset.mem_cons_self _ _
          simp only [cxC4, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
          rcases hm with heq | heq
          · have hC₁ : C₁ = {Literal.neg tB tA} := by
              have h1 : Literal.pos tC tB ::ₘ Literal.neg tB tA ::ₘ 0 =
                  Literal.pos tC tB ::ₘ C₁ := by
                simpa [cxC4, heq] using h.symm.trans hP₁
              exact ((Multiset.cons_inj_right (Literal.pos tC tB)).mp h1).symm
            rcases Sym2.eq_iff.mp (congrArg Literal.terms heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨rfl, rfl, hC₁⟩
            · exfalso; apply hc3; rw [struct3.substModels_iff_groundModels]; intro ρ'
              rw [struct3.groundModels_geFormula]; simp only [tB_subst_ground, tC_subst_ground]
              exact Or.inl gt_gC_gB
          · exact absurd (congrArg Literal.polarity heq) (by simp)
        · exact False.elim (hnoPos (by simp) (h ▸ hP₁ ▸ Multiset.mem_cons_self _ _))
        · exact False.elim (hnoPos (by simp) (h ▸ hP₁ ▸ Multiset.mem_cons_self _ _))
        · exact False.elim (hnoPos (by simp) (h ▸ hP₁ ▸ Multiset.mem_cons_self _ _))
        · exact False.elim (hne_cxC8 P₁.clause (by simp) h)
      obtain ⟨rfl, rfl, rfl⟩ := hP₁_C4
      obtain ⟨hgr_l't, hgr_C₂⟩ := isGround3_of_mem_cons (hP₂ ▸ hgrP₂)
      have hrel_C₂ : Clause.relabel π C₂ = C₂ := clause_relabel_of_isGround3 hgr_C₂ π
      obtain ⟨gl', rfl⟩ := hgr_l't l' (Sym2.mem_mk_left _ _)
      obtain ⟨gt, rfl⟩ := hgr_l't t (Sym2.mem_mk_right _ _)
      rw [relabel_ofGround_eq gl' π] at hmgu hc4 hc6
      rw [relabel_ofGround_eq gt π] at hc4 ⊢
      rw [hrel_C₂] at hc6 ⊢
      have hgl' : gl' = gC := by
        have hu := hmgu.1.1; simp only [isUnifier_iff, tC_subst, subst_ofGround_eq] at hu
        exact (ofGroundTerm_injective hu).symm
      subst hgl'
      have hnoC : ∀ (u v : lang3.Term ℕ), u ≠ tC → v ≠ tC →
          s(tC, ofGroundTerm gt) = s(u, v) → False := by
        intro u v hu hv heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hu h1.symm
        · exact hv h1.symm
      rcases hcl_mem P₂ (by simp) with h | h | h | h | h | h | h | h
      · exfalso
        have hm : Literal.mkPol pol tC (ofGroundTerm gt) ∈ cxC1 :=
          h ▸ hP₂ ▸ Multiset.mem_cons_self _ _
        rw [mem_cxC1_iff] at hm
        have hpol : pol = true := by
          rcases hm with heq | heq <;>
            simpa using congrArg Literal.polarity heq
        subst hpol
        rcases cxC1_pos_cases (h.symm.trans hP₂) with ⟨_, _, hC₂⟩ | ⟨hct, _, _⟩ |
            ⟨_, _, hC₂⟩ | ⟨hct, _, _⟩
        · apply hc6 rfl; rw [struct3.substModels_iff_groundModels]; intro ρ'
          rw [struct3.groundModels_clauseGeFormula]
          exact ⟨Literal.pos tC tA, hC₂ ▸ Multiset.mem_singleton_self _, tC,
            Sym2.mem_mk_left _ _, Or.inr rfl⟩
        · exact tTerm_lang3_ne.2.2 hct.symm
        · apply hc6 rfl; rw [struct3.substModels_iff_groundModels]; intro ρ'
          rw [struct3.groundModels_clauseGeFormula]
          exact ⟨Literal.pos tC tB, hC₂ ▸ Multiset.mem_singleton_self _, tC,
            Sym2.mem_mk_left _ _, Or.inr rfl⟩
        · exact tTerm_lang3_ne.2.1 hct.symm
      · have hm : Literal.mkPol pol tC (ofGroundTerm gt) ∈ cxC2 :=
          h ▸ hP₂ ▸ Multiset.mem_cons_self _ _
        rw [mem_cxC2_iff] at hm
        have hpol : pol = false := by
          simpa using congrArg Literal.polarity hm
        subst hpol
        have hgt_eq : gt = gB := by
          rcases Sym2.eq_iff.mp (congrArg Literal.terms hm) with ⟨_, h1⟩ | ⟨h1, _⟩
          · exact ofGroundTerm_injective h1
          · exact False.elim (tTerm_lang3_ne.2.2 h1.symm)
        subst hgt_eq
        have hC₂ : C₂ = 0 := Multiset.card_eq_zero.mp (by
          have hc := congrArg Multiset.card (h.symm.trans hP₂)
          simp only [card_cxC2, Multiset.card_cons] at hc; omega)
        subst hC₂
        have heq : Clause.subst σ (Literal.mkPol false tB (ofGroundTerm gB) ::ₘ
            ({Literal.neg tB tA} + 0)) = cxC5 :=
          clause_subst_of_isGround3 (hgr_all cxC5 (by simp)) σ
        rw [heq]; exact ⟨2, Set.mem_insert _ _⟩
      · have hm : Literal.mkPol pol tC (ofGroundTerm gt) ∈ cxC3 :=
          h ▸ hP₂ ▸ Multiset.mem_cons_self _ _
        rw [mem_cxC3_iff] at hm
        have hpol : pol = false := by
          simpa using congrArg Literal.polarity hm
        subst hpol
        have hgt_eq : gt = gA := by
          rcases Sym2.eq_iff.mp (congrArg Literal.terms hm) with ⟨_, h1⟩ | ⟨h1, _⟩
          · exact ofGroundTerm_injective h1
          · exact False.elim (tTerm_lang3_ne.2.1 h1.symm)
        subst hgt_eq
        have hC₂ : C₂ = 0 := Multiset.card_eq_zero.mp (by
          have hc := congrArg Multiset.card (h.symm.trans hP₂)
          simp only [card_cxC3, Multiset.card_cons] at hc; omega)
        subst hC₂
        have heq : Clause.subst σ (Literal.mkPol false tB (ofGroundTerm gA) ::ₘ
            ({Literal.neg tB tA} + 0)) = cxC7 :=
          clause_subst_of_isGround3 (hgr_all cxC7 (by simp)) σ
        rw [heq]; exact ⟨4, Set.mem_insert _ _⟩
      · have hm : Literal.mkPol pol tC (ofGroundTerm gt) ∈ cxC4 :=
          h ▸ hP₂ ▸ Multiset.mem_cons_self _ _
        simp only [cxC4, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
        rcases hm with heq | heq
        · have hpol : pol = true := by
            simpa using congrArg Literal.polarity heq
          subst hpol
          have hgt_eq : gt = gB := by
            rcases Sym2.eq_iff.mp (congrArg Literal.terms heq) with ⟨_, h1⟩ | ⟨h1, _⟩
            · exact ofGroundTerm_injective h1
            · exact False.elim (tTerm_lang3_ne.2.2 h1.symm)
          subst hgt_eq
          have hC₂ : C₂ = {Literal.neg tB tA} := by
            have h1 : Literal.pos tC tB ::ₘ Literal.neg tB tA ::ₘ 0 =
                Literal.pos tC tB ::ₘ C₂ := h.symm.trans hP₂
            exact ((Multiset.cons_inj_right (Literal.pos tC tB)).mp h1).symm
          subst hC₂
          have heq' : Clause.subst σ (Literal.mkPol true tB (ofGroundTerm gB) ::ₘ
              ({Literal.neg tB tA} + {Literal.neg tB tA})) = cxC8 :=
            clause_subst_of_isGround3 (hgr_all cxC8 (by simp)) σ
          rw [heq']; exact ⟨5, Set.mem_insert _ _⟩
        · exact False.elim (hnoC tB tA tTerm_lang3_ne.2.2 tTerm_lang3_ne.2.1
            (congrArg Literal.terms heq))
      · exfalso; have hm : Literal.mkPol pol tC (ofGroundTerm gt) ∈ cxC5 :=
          h ▸ hP₂ ▸ Multiset.mem_cons_self _ _
        simp only [cxC5, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
        rcases hm with e | e
        · exact hnoC tB tB tTerm_lang3_ne.2.2 tTerm_lang3_ne.2.2 (congrArg Literal.terms e)
        · exact hnoC tB tA tTerm_lang3_ne.2.2 tTerm_lang3_ne.2.1 (congrArg Literal.terms e)
      · exfalso; have hm : Literal.mkPol pol tC (ofGroundTerm gt) ∈ cxC6 :=
          h ▸ hP₂ ▸ Multiset.mem_cons_self _ _
        simp only [cxC6, Multiset.mem_singleton] at hm
        exact hnoC tB tA tTerm_lang3_ne.2.2 tTerm_lang3_ne.2.1 (congrArg Literal.terms hm)
      · exfalso; have hm : Literal.mkPol pol tC (ofGroundTerm gt) ∈ cxC7 :=
          h ▸ hP₂ ▸ Multiset.mem_cons_self _ _
        simp only [cxC7, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
        rcases hm with e | e <;>
          exact hnoC tB tA tTerm_lang3_ne.2.2 tTerm_lang3_ne.2.1 (congrArg Literal.terms e)
      · exact False.elim (hne8₂ h)

/-- Refutation of literal Theorem 1 (`thm:parc:compl`, `main.tex:380-382`) persisting even when
`EqFac` underlines only the first positive literal (`LiteralPaRCSingleEqFac`, `main.tex:607`). -/
theorem literal_singleEqFac_completeness_false :
    ∃ (S : Saturation struct3 (LiteralPaRCSingleEqFac struct3 (maximalSelection (V := ℕ) ord3))),
      IsValidSelection struct3.ord (maximalSelection (V := ℕ) ord3) ∧
      S.IsFairUnion ∧
      S.IsFairAtStep ∧
      ¬ Satisfiable S.initialClauses ∧
      ∀ i : ℕ, PartialClause.ofClause (emptyClause : Clause lang3 ℕ) ∉ S.stage i := by
  have hinit_eq : singleEqFacFairSat.initialClauses = ({cxC1, cxC2, cxC3} : Set _) := by
    ext C
    simp only [Saturation.mem_initialClauses, occursIn_iff, singleEqFacFairSat,
      singleEqFacStage, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨P, rfl | rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨PartialClause.ofClause cxC1, Or.inl rfl, rfl⟩
      · exact ⟨cxC2Bot 0, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨PartialClause.ofClause cxC3, Or.inr (Or.inr rfl), rfl⟩
  refine ⟨singleEqFacFairSat, isValidSelection_maximalSelection ord3,
    singleEqFacFairSat_isFairUnion,
    singleEqFacFairSat.isFairAtStep_of_isFairUnion singleEqFacFairSat_isFairUnion,
    hinit_eq ▸ cxInitSet_unsat, ?_⟩
  exact literal_parc_never_derives_empty (maximalSelection ord3) singleEqFacFairSat
    fun P hP ↦ by rcases hP with rfl | rfl | rfl <;> simp

/-! ### Live contrast: `RepairedPaRC` refutes `S₀ = {c ≈ b ∨ c ≈ a, c ≉ b, c ≉ a}` in 4 steps -/

private def repD1 : Clause lang3 ℕ := Literal.neg tB tB ::ₘ Literal.pos tC tA ::ₘ 0
private def repD2 : Clause lang3 ℕ := Literal.neg tA tA ::ₘ Literal.neg tB tB ::ₘ 0
private def repD3 : Clause lang3 ℕ := {Literal.neg tA tA}

private def repStage : ℕ → Set (PartialClause lang3 ℕ)
  | 0 => {PartialClause.ofClause cxC1, PartialClause.ofClause cxC2, PartialClause.ofClause cxC3}
  | 1 => insert (PartialClause.ofClause repD1) (repStage 0)
  | 2 => insert (PartialClause.ofClause repD2) (repStage 1)
  | 3 => insert (PartialClause.ofClause repD3) (repStage 2)
  | 4 => insert (PartialClause.ofClause emptyClause) (repStage 3)
  | n + 5 => insert (PartialClause.ofClause emptyClause) (repStage (n + 4))

/-- `RepairedPaRC` derives `□ \ ⊥` from `S₀ = {c ≈ b ∨ c ≈ a, c ≉ b, c ≉ a}` in 4 inference steps
(`Sup(C₁, C₂) → b ≉ b ∨ c ≈ a`, `Sup(D₁, C₃) → a ≉ a ∨ b ≉ b`, `EqRes → a ≉ a`, `EqRes → □`),
confirming that replacing Figure 1's conditions (5)–(6) with standard literal-ordering maximality
resolves the counterexample. -/
theorem repairedPaRC_refutes_cxInitSet :
    ∃ S : Saturation struct3 (RepairedPaRC struct3 (maximalSelection (V := ℕ) ord3)),
      S.initialClauses = ({cxC1, cxC2, cxC3} : Set (Clause lang3 ℕ)) ∧
      PartialClause.ofClause (emptyClause : Clause lang3 ℕ) ∈ S.stage 4 := by
  have hgr_C1 : IsGroundClause3 cxC1 := cxClauseInv_init.1.1
  have hgr_D1 : IsGroundClause3 repD1 := fun lit hlit u hu ↦ by
    simp only [repD1, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hlit
    rcases hlit with rfl | rfl <;>
      (simp only [Literal.pos_terms, Literal.neg_terms, Sym2.mem_iff] at hu
       rcases hu with rfl | rfl <;> exact isGroundTerm_ofGroundTerm _)
  have hsel_D1_cA : maximalSelection ord3 repD1 (Literal.pos tC tA) := by
    rw [show repD1 = Literal.pos tC tA ::ₘ Literal.neg tB tB ::ₘ 0 from
      Multiset.cons_swap _ _ _]
    apply maximalSelection_pair
    have h1 : (Literal.pos tC tA).subst (fun _ ↦ gA) = Literal.pos gC gA := by simp
    have h2 : (Literal.neg tB tB).subst (fun _ ↦ gA) = Literal.neg gB gB := by simp
    rw [h1, h2]
    refine ord3.litGt_of_mem_gt_all (u := gC) (Sym2.mem_mk_left _ _) fun w hw ↦ ?_
    simp only [Literal.neg_terms, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl <;> exact gt_gC_gB
  have hsel_D2_bB : maximalSelection ord3 repD2 (Literal.neg tB tB) := by
    rw [show repD2 = Literal.neg tB tB ::ₘ Literal.neg tA tA ::ₘ 0 from
      Multiset.cons_swap _ _ _]
    apply maximalSelection_pair
    have h1 : (Literal.neg tB tB).subst (fun _ ↦ gA) = Literal.neg gB gB := by simp
    have h2 : (Literal.neg tA tA).subst (fun _ ↦ gA) = Literal.neg gA gA := by simp
    rw [h1, h2]
    refine ord3.litGt_of_mem_gt_all (u := gB) (Sym2.mem_mk_left _ _) fun w hw ↦ ?_
    simp only [Literal.neg_terms, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl <;> exact gt_gB_gA
  have hbot : ¬ struct3.GroundModels (fun _ ↦ gA) (⊥ : RedundancyFormula lang3 ℕ) := by
    let _ : lang3.Structure (GroundTerm lang3) := struct3.struct
    exact Formula.realize_bot.not.mpr not_false
  have hbot_rel2 : ¬ struct3.GroundModels (fun _ ↦ gA)
      ((PartialClause.ofClause cxC2).relabelPerm (Equiv.refl ℕ)).formula := fun h ↦
    hbot ((struct3.groundModels_relabelEquiv (Equiv.refl ℕ) _ _).mp h)
  have hbot_rel3 : ¬ struct3.GroundModels (fun _ ↦ gA)
      ((PartialClause.ofClause cxC3).relabelPerm (Equiv.refl ℕ)).formula := fun h ↦
    hbot ((struct3.groundModels_relabelEquiv (Equiv.refl ℕ) _ _).mp h)
  have hstep_eqRes_D3 :
      RepairedPaRC struct3 (maximalSelection ord3) [PartialClause.ofClause repD3] [repD3] Subst.id
        emptyClause := by
    have heq : Clause.subst (Subst.id (L := lang3) (V := ℕ)) (0 : Clause lang3 ℕ) = emptyClause :=
      clause_subst_id_eq 0
    rw [← heq]
    exact RepairedPaRC.eqRes (PartialClause.ofClause repD3) tA tA 0 Subst.id rfl
      (maximalSelection_singleton _) (idMGU_refl tA) (struct3.not_substModels_bot _)
  have hstep : ∀ i : ℕ,
      SaturationStep struct3 (RepairedPaRC struct3 (maximalSelection (V := ℕ) ord3))
        (repStage i) (repStage (i + 1)) := by
    intro i
    match i with
    | 0 =>
      left
      refine ⟨[PartialClause.ofClause cxC1, PartialClause.ofClause cxC2],
        [cxC1, Clause.relabel (Equiv.refl ℕ) cxC2], Subst.id, repD1,
        fun P hP ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
          rcases hP with rfl | rfl <;> simp [repStage], ?_, rfl⟩
      have hconc : Clause.subst (Subst.id (L := lang3) (V := ℕ))
          (Literal.mkPol false ((TermContext.hole.relabel (Equiv.refl ℕ)).fill tB)
            (tB.relabel (Equiv.refl ℕ)) ::ₘ
            ((Literal.pos tC tA ::ₘ 0) + Clause.relabel (Equiv.refl ℕ) 0)) = repD1 := by
        rw [clause_subst_id_eq, clause_relabel_refl, tB_relabel]
        simp only [TermContext.relabel_hole, TermContext.fill_hole, add_zero]
        rfl
      rw [← hconc]
      refine RepairedPaRC.sup (PartialClause.ofClause cxC1) (PartialClause.ofClause cxC2)
        tC tB (Literal.pos tC tA ::ₘ 0) false .hole tC tB 0 (Equiv.refl ℕ) Subst.id
        rfl maximalSelection_cxC1_cB rfl (maximalSelection_singleton _)
        (fun x hx _ ↦ not_clauseHasVar_of_ground hgr_C1 x hx)
        (by rw [tC_relabel]; exact idMGU_refl tC)
        (by intro x heq; rw [tC_relabel] at heq; exact tC_ne_var x heq)
        ⟨fun _ ↦ gA, ?_⟩
      have hθ := subst_id_ground (fun _ ↦ gA)
      refine ⟨?_, ?_, ?_, (fun h ↦ by cases h), ?_, ?_⟩
      · rw [hθ]; change ord3.gt _ _
        simpa using gt_gC_gB
      · rw [hθ]; change ord3.gt _ _
        simpa [TermContext.relabel_hole, TermContext.fill_hole] using gt_gC_gB
      · intro L' hL'
        rw [hθ] at hL' ⊢
        simp only [Clause.subst_cons, Clause.subst_zero, Multiset.mem_cons,
          Multiset.notMem_zero, or_false] at hL'
        subst hL'
        have h1 : (Literal.pos tC tB).subst (fun _ ↦ gA) = Literal.pos gC gB := by simp
        have h2 : (Literal.pos tC tA).subst (fun _ ↦ gA) = Literal.pos gC gA := by simp
        rw [h1, h2, Literal.pos_comm gC gB, Literal.pos_comm gC gA]
        exact ord3.litGt_pos_of_gt_left gt_gB_gA
      · rw [hθ]; exact hbot
      · rw [hθ]; exact hbot_rel2
    | 1 =>
      left
      refine ⟨[PartialClause.ofClause repD1, PartialClause.ofClause cxC3],
        [repD1, Clause.relabel (Equiv.refl ℕ) cxC3], Subst.id, repD2,
        fun P hP ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
          rcases hP with rfl | rfl <;> simp [repStage], ?_, rfl⟩
      have hconc : Clause.subst (Subst.id (L := lang3) (V := ℕ))
          (Literal.mkPol false ((TermContext.hole.relabel (Equiv.refl ℕ)).fill tA)
            (tA.relabel (Equiv.refl ℕ)) ::ₘ
            ((Literal.neg tB tB ::ₘ 0) + Clause.relabel (Equiv.refl ℕ) 0)) = repD2 := by
        rw [clause_subst_id_eq, clause_relabel_refl, tA_relabel]
        simp only [TermContext.relabel_hole, TermContext.fill_hole, add_zero]
        rfl
      rw [← hconc]
      refine RepairedPaRC.sup (PartialClause.ofClause repD1) (PartialClause.ofClause cxC3)
        tC tA (Literal.neg tB tB ::ₘ 0) false .hole tC tA 0 (Equiv.refl ℕ) Subst.id
        (by
          change Literal.neg tB tB ::ₘ Literal.pos tC tA ::ₘ 0 = _
          exact Multiset.cons_swap _ _ _)
        hsel_D1_cA rfl (maximalSelection_singleton _)
        (fun x hx _ ↦ not_clauseHasVar_of_ground hgr_D1 x hx)
        (by rw [tC_relabel]; exact idMGU_refl tC)
        (by intro x heq; rw [tC_relabel] at heq; exact tC_ne_var x heq)
        ⟨fun _ ↦ gA, ?_⟩
      have hθ := subst_id_ground (fun _ ↦ gA)
      refine ⟨?_, ?_, ?_, (fun h ↦ by cases h), ?_, ?_⟩
      · rw [hθ]; change ord3.gt _ _
        simpa using gt_gC_gA
      · rw [hθ]; change ord3.gt _ _
        simpa [TermContext.relabel_hole, TermContext.fill_hole] using gt_gC_gA
      · intro L' hL'
        rw [hθ] at hL' ⊢
        simp only [Clause.subst_cons, Clause.subst_zero, Multiset.mem_cons,
          Multiset.notMem_zero, or_false] at hL'
        subst hL'
        have h1 : (Literal.pos tC tA).subst (fun _ ↦ gA) = Literal.pos gC gA := by simp
        have h2 : (Literal.neg tB tB).subst (fun _ ↦ gA) = Literal.neg gB gB := by simp
        rw [h1, h2]
        refine ord3.litGt_of_mem_gt_all (u := gC) (Sym2.mem_mk_left _ _) fun w hw ↦ ?_
        simp only [Literal.neg_terms, Sym2.mem_iff] at hw
        rcases hw with rfl | rfl <;> exact gt_gC_gB
      · rw [hθ]; exact hbot
      · rw [hθ]; exact hbot_rel3
    | 2 =>
      left
      refine ⟨[PartialClause.ofClause repD2], [repD2], Subst.id, repD3,
        fun P hP ↦ by simp only [List.mem_singleton] at hP; subst hP; simp [repStage], ?_, rfl⟩
      have hconc : Clause.subst (Subst.id (L := lang3) (V := ℕ)) {Literal.neg tA tA} = repD3 :=
        clause_subst_id_eq repD3
      rw [← hconc]
      exact RepairedPaRC.eqRes (PartialClause.ofClause repD2) tB tB {Literal.neg tA tA} Subst.id
        (by
          change Literal.neg tA tA ::ₘ Literal.neg tB tB ::ₘ 0 = _
          exact Multiset.cons_swap _ _ _)
        hsel_D2_bB (idMGU_refl tB) (struct3.not_substModels_bot _)
    | 3 =>
      left
      refine ⟨[PartialClause.ofClause repD3], [repD3], Subst.id, emptyClause,
        fun P hP ↦ by simp only [List.mem_singleton] at hP; subst hP; simp [repStage],
        hstep_eqRes_D3, rfl⟩
    | n + 4 =>
      left
      have hD3_mem : ∀ k, PartialClause.ofClause repD3 ∈ repStage (k + 4) := by
        intro k
        induction k with
        | zero => simp [repStage]
        | succ k ih => exact Set.mem_insert_of_mem _ ih
      refine ⟨[PartialClause.ofClause repD3], [repD3], Subst.id, emptyClause,
        fun P hP ↦ by simp only [List.mem_singleton] at hP; subst hP; exact hD3_mem n,
        hstep_eqRes_D3, rfl⟩
  refine ⟨⟨repStage, fun P hP ↦ by rcases hP with rfl | rfl | rfl <;> rfl, hstep⟩, ?_,
    Set.mem_insert _ _⟩
  ext C
  simp only [Saturation.mem_initialClauses, occursIn_iff, repStage,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨P, rfl | rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨PartialClause.ofClause cxC1, Or.inl rfl, rfl⟩
    · exact ⟨PartialClause.ofClause cxC2, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨PartialClause.ofClause cxC3, Or.inr (Or.inr rfl), rfl⟩

end Papers.arxiv_2505_22213

end
