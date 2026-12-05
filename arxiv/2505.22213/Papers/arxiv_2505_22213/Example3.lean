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

public import Papers.arxiv_2505_22213.Examples

import TauCeti.ModelTheory.Term.Substitution

/-!
# Example 3 (`ex:ground-joinability`) and Intended-Domain Non-Vacuity Witness

This module completes Section 6 of `arXiv:2505.22213` by formalizing:

1. **Example 3 (`ex:ground-joinability`, `main.tex:962-1056`)**: a full 7-step `RepairedPaRC`
   saturation `ex3Sat` demonstrating ground joinability of `g(f(x, a)) ≈ g(f(a, x))` modulo
   commutativity `f(z, u) ≈ f(u, z)` using `demodulation_admissible` and
   `trivial_joinability_admissible`.
2. **Intended-domain non-vacuity (`nonvacuity_repairedPaRC_completeness`)**: a concrete non-ground
   fair `RepairedPaRC` saturation of `{g(x) ≈ a, g(b) ≉ a}` over `kboStruct` jointly inhabiting all
   hypotheses of `repairedPaRC_completeness` and `repairedPaRCSep_completeness`.

## Main definitions

- `ex3C1`, `ex3C2`, `ex3C3`, `ex3C4`, `ex3Stage`, `ex3Sat`: clauses and full saturation of
  Example 3.
- `nvC1`, `nvC2`, `nvC3`: non-ground unsatisfiable clause set `{g(x) ≈ a, g(b) ≉ a}`.

## Main results

- `example3_ground_joinability`: at stage `S₇` of `ex3Sat`, every partial clause other than
  commutativity `f(z, u) ≈ f(u, z)` has empty non-redundant groundings.
- `nonvacuity_repairedPaRC_completeness`: non-degenerate infinite-domain joint non-vacuity witness
  for `repairedPaRC_completeness`.
-/

public section

namespace Papers.arxiv_2505_22213

open FirstOrder Language

/-! ### Example 3 (`ex:ground-joinability`, `main.tex:962-1056`): ground joinability -/

/-- Example 3 clause 1: `f(z, u) ≈ f(u, z)` (`z = 2, u = 3`). -/
@[expose] def ex3C1 : Clause langEx ℕ :=
  {Literal.pos (tF (tVar 2) (tVar 3)) (tF (tVar 3) (tVar 2))}

/-- Example 3 clause 2: `g(f(x, a)) ≈ g(f(a, x))` (`x = 0`). -/
@[expose] def ex3C2 : Clause langEx ℕ :=
  {Literal.pos (tG (tF (tVar 0) tA_ex)) (tG (tF tA_ex (tVar 0)))}

/-- Example 3 clause 3: `g(f(a, x)) ≈ g(f(a, x))`. -/
@[expose] def ex3C3 : Clause langEx ℕ :=
  {Literal.pos (tG (tF tA_ex (tVar 0))) (tG (tF tA_ex (tVar 0)))}

/-- Example 3 clause 4: `g(f(x, a)) ≈ g(f(x, a))`. -/
@[expose] def ex3C4 : Clause langEx ℕ :=
  {Literal.pos (tG (tF (tVar 0) tA_ex)) (tG (tF (tVar 0) tA_ex))}

private def ex3Sig1 : Subst langEx ℕ :=
  Subst.ofFinsetFun {2, 3} (fun n ↦ if n = 2 then tVar 0 else tA_ex)

private def ex3Sig2 : Subst langEx ℕ :=
  Subst.ofFinsetFun {2, 3} (fun n ↦ if n = 2 then tA_ex else tVar 0)

private lemma ex3Sig1_mgu :
    IsIdempotentMGU ex3Sig1 (tF (tVar 2) (tVar 3)) (tF (tVar 0) tA_ex) := by
  have h2 : ex3Sig1 2 = tVar 0 := by simp [ex3Sig1]
  have h3 : ex3Sig1 3 = tA_ex := by simp [ex3Sig1]
  have h0 : ex3Sig1 0 = tVar 0 := by simp [ex3Sig1, tVar_eq_var]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [isUnifier_iff, h0, h2, h3]
  · intro η hη
    have hη' : tF (η 2) (η 3) = tF (η 0) tA_ex := by simpa [isUnifier_iff] using hη
    obtain ⟨hη2, hη3⟩ := tF_inj hη'
    refine ⟨η, ?_⟩
    ext z
    rw [Subst.comp_apply]
    by_cases hz2 : z = 2
    · subst hz2; rw [h2, tVar_subst]; exact hη2.symm
    · by_cases hz3 : z = 3
      · subst hz3; rw [h3, tA_ex_subst]; exact hη3.symm
      · have hnot : z ∉ ({2, 3} : Finset ℕ) := by simp [hz2, hz3]
        rw [ex3Sig1, Subst.ofFinsetFun_of_notMem hnot]; rfl
  · ext z
    rw [Subst.comp_apply]
    by_cases hz2 : z = 2
    · subst hz2; rw [h2, tVar_subst, h0]
    · by_cases hz3 : z = 3
      · subst hz3; rw [h3, tA_ex_subst]
      · have hnot : z ∉ ({2, 3} : Finset ℕ) := by simp [hz2, hz3]
        rw [ex3Sig1, Subst.ofFinsetFun_of_notMem hnot]
        exact Subst.ofFinsetFun_of_notMem hnot

private lemma ex3Sig2_mgu :
    IsIdempotentMGU ex3Sig2 (tF (tVar 2) (tVar 3)) (tF tA_ex (tVar 0)) := by
  have h2 : ex3Sig2 2 = tA_ex := by simp [ex3Sig2]
  have h3 : ex3Sig2 3 = tVar 0 := by simp [ex3Sig2]
  have h0 : ex3Sig2 0 = tVar 0 := by simp [ex3Sig2, tVar_eq_var]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [isUnifier_iff, h0, h2, h3]
  · intro η hη
    have hη' : tF (η 2) (η 3) = tF tA_ex (η 0) := by simpa [isUnifier_iff] using hη
    obtain ⟨hη2, hη3⟩ := tF_inj hη'
    refine ⟨η, ?_⟩
    ext z
    rw [Subst.comp_apply]
    by_cases hz2 : z = 2
    · subst hz2; rw [h2, tA_ex_subst]; exact hη2.symm
    · by_cases hz3 : z = 3
      · subst hz3; rw [h3, tVar_subst]; exact hη3.symm
      · have hnot : z ∉ ({2, 3} : Finset ℕ) := by simp [hz2, hz3]
        rw [ex3Sig2, Subst.ofFinsetFun_of_notMem hnot]; rfl
  · ext z
    rw [Subst.comp_apply]
    by_cases hz2 : z = 2
    · subst hz2; rw [h2, tA_ex_subst]
    · by_cases hz3 : z = 3
      · subst hz3; rw [h3, tVar_subst, h0]
      · have hnot : z ∉ ({2, 3} : Finset ℕ) := by simp [hz2, hz3]
        rw [ex3Sig2, Subst.ofFinsetFun_of_notMem hnot]
        exact Subst.ofFinsetFun_of_notMem hnot

private lemma ex3C2_free_gtXA (z : ℕ) (hz : HasFreeVar z (kboStruct.gtFormula (tVar 0) tA_ex)) :
    ClauseHasVar z ex3C2 := by
  rw [kboStruct.hasFreeVar_gtFormula] at hz
  rcases hz with h0 | ha
  · rw [hasFreeVarTerm_tVar_iff] at h0; subst h0
    change ClauseHasVar 0
      (Literal.mkPol true (tG (tF (tVar 0) tA_ex)) (tG (tF tA_ex (tVar 0))) ::ₘ 0)
    rw [clauseHasVar_unit_iff]
    left; simp [hasFreeVarTerm_tG_iff, hasFreeVarTerm_tF_iff, hasFreeVarTerm_tVar_iff]
  · exact False.elim (hasFreeVarTerm_tA_ex z ha)

private lemma ex3C2_free_gtAX (z : ℕ) (hz : HasFreeVar z (kboStruct.gtFormula tA_ex (tVar 0))) :
    ClauseHasVar z ex3C2 := by
  rw [kboStruct.hasFreeVar_gtFormula] at hz
  rcases hz with ha | h0
  · exact False.elim (hasFreeVarTerm_tA_ex z ha)
  · rw [hasFreeVarTerm_tVar_iff] at h0; subst h0
    change ClauseHasVar 0
      (Literal.mkPol true (tG (tF (tVar 0) tA_ex)) (tG (tF tA_ex (tVar 0))) ::ₘ 0)
    rw [clauseHasVar_unit_iff]
    left; simp [hasFreeVarTerm_tG_iff, hasFreeVarTerm_tF_iff, hasFreeVarTerm_tVar_iff]

private def ex3P2Gt : PartialClause langEx ℕ :=
  (PartialClause.ofClause ex3C2).orFormula (kboStruct.gtFormula (tVar 0) tA_ex) ex3C2_free_gtXA

private def ex3P3Top : PartialClause langEx ℕ :=
  (PartialClause.ofClause ex3C3).orFormula ⊤ (fun z h ↦ False.elim (hasFreeVar_top_ex z h))

private def ex3P2Both : PartialClause langEx ℕ :=
  ex3P2Gt.orFormula (kboStruct.gtFormula tA_ex (tVar 0)) ex3C2_free_gtAX

private def ex3P4Top : PartialClause langEx ℕ :=
  (PartialClause.ofClause ex3C4).orFormula ⊤ (fun z h ↦ False.elim (hasFreeVar_top_ex z h))

private def ex3P2Top : PartialClause langEx ℕ :=
  ex3P2Both.orFormula ⊤ (fun z h ↦ False.elim (hasFreeVar_top_ex z h))

private def ex3BotChain : ℕ → RedundancyFormula langEx ℕ
  | 0 => ⊥
  | n + 1 => ex3BotChain n ⊔ ⊥

private lemma hasFreeVar_ex3BotChain (n z : ℕ) : ¬ HasFreeVar z (ex3BotChain n) := by
  induction n with
  | zero => exact id
  | succ n ih =>
    intro h
    change HasFreeVar z (((ex3BotChain n).imp ⊥).imp ⊥) at h
    rcases h with (h1 | h2) | h3
    · exact ih h1
    · exact h2
    · exact h3

private def ex3C1Bot (n : ℕ) : PartialClause langEx ℕ where
  clause := ex3C1
  formula := ex3BotChain n
  freeVars_subset z hz := False.elim (hasFreeVar_ex3BotChain n z hz)

/-- Stages `S₀, …, S₇` (and trailing no-op steps) of Example 3 (`main.tex:962-1056`). -/
noncomputable def ex3Stage : ℕ → Set (PartialClause langEx ℕ)
  | 0 => {ex3C1Bot 0, PartialClause.ofClause ex3C2}
  | 1 => insert (PartialClause.ofClause ex3C3) (ex3Stage 0)
  | 2 => insert ex3P2Gt (ex3Stage 1 \ {PartialClause.ofClause ex3C2})
  | 3 => insert ex3P3Top (ex3Stage 2 \ {PartialClause.ofClause ex3C3})
  | 4 => insert (PartialClause.ofClause ex3C4) (ex3Stage 3)
  | 5 => insert ex3P2Both (ex3Stage 4 \ {ex3P2Gt})
  | 6 => insert ex3P4Top (ex3Stage 5 \ {PartialClause.ofClause ex3C4})
  | 7 => insert ex3P2Top (ex3Stage 6 \ {ex3P2Both})
  | n + 8 => insert (ex3C1Bot (n + 1)) (ex3Stage (n + 7) \ {ex3C1Bot n})

private lemma ex3C1_ne_others (P : PartialClause langEx ℕ)
    (hP : P.clause = ex3C2 ∨ P.clause = ex3C3 ∨ P.clause = ex3C4) : ex3C1Bot 0 ≠ P := by
  intro heq
  have hc : ex3C1 = P.clause := congrArg PartialClause.clause heq
  have h1 : Literal.pos (tF (tVar 2) (tVar 3)) (tF (tVar 3) (tVar 2)) ∈ P.clause :=
    hc ▸ Multiset.mem_singleton_self _
  rcases hP with h | h | h <;>
    (rw [h] at h1
     simp only [ex3C2, ex3C3, ex3C4, Multiset.mem_singleton] at h1
     rcases Sym2.eq_iff.mp (congrArg Literal.terms h1) with ⟨hl, _⟩ | ⟨hl, _⟩ <;> cases hl)

private lemma ex3C2_ne_C34 (P Q : PartialClause langEx ℕ)
    (hP : P.clause = ex3C2) (hQ : Q.clause = ex3C3 ∨ Q.clause = ex3C4) : P ≠ Q := by
  intro heq
  have h1 : ex3C2 = Q.clause := hP ▸ congrArg PartialClause.clause heq
  rcases hQ with h | h
  · rw [h] at h1
    have hlit : Literal.pos (tG (tF (tVar 0) tA_ex)) (tG (tF tA_ex (tVar 0))) =
        Literal.pos (tG (tF tA_ex (tVar 0))) (tG (tF tA_ex (tVar 0))) :=
      Multiset.singleton_inj.mp h1
    rcases Sym2.eq_iff.mp (congrArg Literal.terms hlit) with ⟨hl, _⟩ | ⟨hl, _⟩
    · have := (tF_inj (tG_inj hl)).1; cases this
    · have := (tF_inj (tG_inj hl)).1; cases this
  · rw [h] at h1
    have hlit : Literal.pos (tG (tF (tVar 0) tA_ex)) (tG (tF tA_ex (tVar 0))) =
        Literal.pos (tG (tF (tVar 0) tA_ex)) (tG (tF (tVar 0) tA_ex)) :=
      Multiset.singleton_inj.mp h1
    rcases Sym2.eq_iff.mp (congrArg Literal.terms hlit) with ⟨_, hr⟩ | ⟨_, hr⟩
    · have := (tF_inj (tG_inj hr)).1; cases this
    · have := (tF_inj (tG_inj hr)).1; cases this

private lemma ex3_disj_C1_C2 :
    ∀ z, ClauseHasVar z ex3C1 → ¬ ClauseHasVar z (Clause.relabel (Equiv.refl ℕ) ex3C2) := by
  intro z hz1 hz2
  rw [clause_relabel_refl_ex] at hz2
  change ClauseHasVar z (Literal.mkPol true (tF (tVar 2) (tVar 3)) (tF (tVar 3) (tVar 2)) ::ₘ 0)
    at hz1
  change ClauseHasVar z
    (Literal.mkPol true (tG (tF (tVar 0) tA_ex)) (tG (tF tA_ex (tVar 0))) ::ₘ 0) at hz2
  rw [clauseHasVar_unit_iff] at hz1 hz2
  simp only [hasFreeVarTerm_tF_iff, hasFreeVarTerm_tG_iff, hasFreeVarTerm_tA_ex,
    hasFreeVarTerm_tVar_iff, or_false, false_or, or_self] at hz1 hz2
  omega

private lemma ex3_adm_gtXA {S : Set (PartialClause langEx ℕ)}
    (h1 : OccursIn ex3C1 S) (h3 : OccursIn ex3C3 S) :
    IsAdmissible kboStruct S ex3C2 (kboStruct.gtFormula (tVar 0) tA_ex) := by
  have hconc_eq :
      Clause.subst ex3Sig1
        (Literal.mkPol true ((ctxG .hole).fill (tF (tVar 3) (tVar 2)))
          (tG (tF tA_ex (tVar 0))) ::ₘ 0) = ex3C3 := by
    have h0 : ex3Sig1 0 = tVar 0 := by simp [ex3Sig1, tVar_eq_var]
    have h2 : ex3Sig1 2 = tVar 0 := by simp [ex3Sig1]
    have h3' : ex3Sig1 3 = tA_ex := by simp [ex3Sig1]
    simp [ex3C3, h0, h2, h3']
  have hadm_raw := demodulation_admissible_of_occurs kboStruct S
    (tF (tVar 2) (tVar 3)) (tF (tVar 3) (tVar 2)) true (ctxG .hole) (tF (tVar 0) tA_ex)
    (tG (tF tA_ex (tVar 0))) 0 ex3Sig1 [2, 3] ex3Sig1_mgu.1 h1 (hconc_eq.symm ▸ h3)
    (by
      intro y hy hvar
      rw [ctxG_hole_fill, clauseHasVar_unit_iff] at hvar
      simp only [hasFreeVarTerm_tG_iff, hasFreeVarTerm_tF_iff, hasFreeVarTerm_tA_ex,
        hasFreeVarTerm_tVar_iff, or_false, false_or, or_self] at hvar
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
    (by
      intro y hy _
      simp only [hasFreeVarTerm_tF_iff, hasFreeVarTerm_tVar_iff] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  refine IsAdmissible.of_groundImp (by simpa [ex3C2] using hadm_raw) ?_
  intro ρ hρ
  rw [kboStruct.groundModels_gtFormula] at hρ
  have hgt_xa : kboOrd.gt (ρ 0) gA_ex := by simpa using hρ
  rw [groundModels_demodulationFormula]
  let ρ' : ℕ → GroundTerm langEx :=
    fun n ↦ if n = 2 then ρ 0 else if n = 3 then gA_ex else ρ n
  refine ⟨ρ', ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    simp [ρ', hz.1, hz.2]
  · simp [ρ']
  · simp only [kboStruct_ord, tF_subst_ground, tVar_subst_ground, ρ', ↓reduceIte,
      show (3 : ℕ) ≠ 2 by decide]
    exact (kboOrd_gt_gF_swap (ρ 0) gA_ex).mpr hgt_xa
  · refine ⟨Literal.pos (tG (tF (tVar 0) tA_ex)) (tG (tF tA_ex (tVar 0))),
      Multiset.mem_singleton_self _, tG (tF (tVar 0) tA_ex), Sym2.mem_mk_left _ _, ?_⟩
    simp only [kboStruct_ord, tG_subst_ground, tF_subst_ground, tA_ex_subst_ground,
      tVar_subst_ground, ρ', show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 3 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    exact kboOrd_gt_of_weight_lt (by simp)

private lemma ex3_adm_gtAX {S : Set (PartialClause langEx ℕ)}
    (h1 : OccursIn ex3C1 S) (h4 : OccursIn ex3C4 S) :
    IsAdmissible kboStruct S ex3C2 (kboStruct.gtFormula tA_ex (tVar 0)) := by
  have hC2_eq : ex3C2 =
      Literal.mkPol true ((ctxG .hole).fill (tF tA_ex (tVar 0)))
        (tG (tF (tVar 0) tA_ex)) ::ₘ 0 := by
    simp [ex3C2, Literal.pos_comm]
  have hconc_eq :
      Clause.subst ex3Sig2
        (Literal.mkPol true ((ctxG .hole).fill (tF (tVar 3) (tVar 2)))
          (tG (tF (tVar 0) tA_ex)) ::ₘ 0) = ex3C4 := by
    have h0 : ex3Sig2 0 = tVar 0 := by simp [ex3Sig2, tVar_eq_var]
    have h2 : ex3Sig2 2 = tA_ex := by simp [ex3Sig2]
    have h3 : ex3Sig2 3 = tVar 0 := by simp [ex3Sig2]
    simp [ex3C4, h0, h2, h3]
  have hadm_raw := demodulation_admissible_of_occurs kboStruct S
    (tF (tVar 2) (tVar 3)) (tF (tVar 3) (tVar 2)) true (ctxG .hole) (tF tA_ex (tVar 0))
    (tG (tF (tVar 0) tA_ex)) 0 ex3Sig2 [2, 3] ex3Sig2_mgu.1 h1 (hconc_eq.symm ▸ h4)
    (by
      intro y hy hvar
      rw [ctxG_hole_fill, clauseHasVar_unit_iff] at hvar
      simp only [hasFreeVarTerm_tG_iff, hasFreeVarTerm_tF_iff, hasFreeVarTerm_tA_ex,
        hasFreeVarTerm_tVar_iff, or_false, false_or, or_self] at hvar
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; omega)
    (by
      intro y hy _
      simp only [hasFreeVarTerm_tF_iff, hasFreeVarTerm_tVar_iff] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  refine IsAdmissible.of_groundImp (by rw [hC2_eq]; exact hadm_raw) ?_
  intro ρ hρ
  rw [kboStruct.groundModels_gtFormula] at hρ
  have hgt_ax : kboOrd.gt gA_ex (ρ 0) := by simpa using hρ
  rw [groundModels_demodulationFormula]
  let ρ' : ℕ → GroundTerm langEx :=
    fun n ↦ if n = 2 then gA_ex else if n = 3 then ρ 0 else ρ n
  refine ⟨ρ', ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    simp [ρ', hz.1, hz.2]
  · simp [ρ']
  · simp only [kboStruct_ord, tF_subst_ground, tVar_subst_ground, ρ', ↓reduceIte,
      show (3 : ℕ) ≠ 2 by decide]
    exact (kboOrd_gt_gF_swap gA_ex (ρ 0)).mpr hgt_ax
  · refine ⟨Literal.mkPol true ((ctxG .hole).fill (tF tA_ex (tVar 0)))
        (tG (tF (tVar 0) tA_ex)), Multiset.mem_cons_self _ _,
      tG (tF tA_ex (tVar 0)), by simp, ?_⟩
    simp only [kboStruct_ord, tG_subst_ground, tF_subst_ground, tA_ex_subst_ground,
      tVar_subst_ground, ρ', show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 3 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    exact kboOrd_gt_of_weight_lt (by simp)

private lemma ex3C1_mem_stage6 : ex3C1Bot 0 ∈ ex3Stage 6 :=
  Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _
    ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      ⟨Set.mem_insert_of_mem _ ⟨by simp [ex3Stage], ex3C1_ne_others _ (Or.inl rfl)⟩,
        ex3C1_ne_others _ (Or.inr (Or.inl rfl))⟩),
      ex3C1_ne_others _ (Or.inl rfl)⟩,
    ex3C1_ne_others _ (Or.inr (Or.inr rfl))⟩

private lemma ex3P3Top_mem_stage6 : ex3P3Top ∈ ex3Stage 6 :=
  Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _
    ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _),
      (ex3C2_ne_C34 _ _ rfl (Or.inl rfl)).symm⟩,
    fun h ↦ by
      have hc := congrArg PartialClause.clause h
      have hlit : Literal.pos (tG (tF tA_ex (tVar 0))) (tG (tF tA_ex (tVar 0))) =
          Literal.pos (tG (tF (tVar 0) tA_ex)) (tG (tF (tVar 0) tA_ex)) :=
        Multiset.singleton_inj.mp hc
      rcases Sym2.eq_iff.mp (congrArg Literal.terms hlit) with ⟨hl, _⟩ | ⟨hl, _⟩
      · have := (tF_inj (tG_inj hl)).1; cases this
      · have := (tF_inj (tG_inj hl)).1; cases this⟩

private lemma ex3Stage_step (i : ℕ) :
    SaturationStep kboStruct (RepairedPaRC kboStruct (maximalSelection (V := ℕ) kboOrd))
      (ex3Stage i) (ex3Stage (i + 1)) := by
  match i with
  | 0 =>
    left
    refine ⟨[ex3C1Bot 0, PartialClause.ofClause ex3C2],
      [ex3C1, Clause.relabel (Equiv.refl ℕ) ex3C2], ex3Sig1, ex3C3,
      fun P hP ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl <;> simp [ex3Stage], ?_, rfl⟩
    have hP2 : (PartialClause.ofClause ex3C2).clause =
        Literal.mkPol true ((ctxG .hole).fill (tF (tVar 0) tA_ex))
          (tG (tF tA_ex (tVar 0))) ::ₘ 0 := by
      simp [ex3C2]
    have hconc : Clause.subst ex3Sig1
        (Literal.mkPol true
          ((TermContext.relabel (Equiv.refl ℕ) (ctxG .hole)).fill (tF (tVar 3) (tVar 2)))
          ((tG (tF tA_ex (tVar 0))).relabel (Equiv.refl ℕ)) ::ₘ
          (0 + Clause.relabel (Equiv.refl ℕ) 0)) = ex3C3 := by
      rw [ctxG_relabel_fill, clause_relabel_refl_ex]
      have h0 : ex3Sig1 0 = tVar 0 := by simp [ex3Sig1, tVar_eq_var]
      have h2 : ex3Sig1 2 = tVar 0 := by simp [ex3Sig1]
      have h3 : ex3Sig1 3 = tA_ex := by simp [ex3Sig1]
      simp [ex3C3, h0, h2, h3]
    rw [← hconc]
    refine RepairedPaRC.sup (ex3C1Bot 0) (PartialClause.ofClause ex3C2)
      (tF (tVar 2) (tVar 3)) (tF (tVar 3) (tVar 2)) 0 true (ctxG .hole) (tF (tVar 0) tA_ex)
      (tG (tF tA_ex (tVar 0))) 0 (Equiv.refl ℕ) ex3Sig1 rfl (maximalSelection_unit_ex _)
      hP2 (by rw [hP2]; exact maximalSelection_unit_ex _)
      ex3_disj_C1_C2 (by simpa using ex3Sig1_mgu)
      (by intro z heq; rw [tF_relabel] at heq; cases heq) ⟨fun _ ↦ gG gA_ex, ?_⟩
    have hgt_ga : kboOrd.gt (gG gA_ex) gA_ex := kboOrd_gt_of_weight_lt (by simp)
    refine ⟨?_, ?_, fun _ h ↦ by simp at h,
      fun _ ↦ by
        rw [kboStruct_ord, clause_relabel_refl_ex]
        exact isMaximalLit_unit_ex _ _,
      not_groundModels_bot_ex _, not_groundModels_bot_relabel_ex _ _ _⟩
    · simp only [kboStruct_ord, tF_subst_ground, tVar_subst_ground, ex3Sig1,
        Subst.ofFinsetFun_of_mem (by decide : (2 : ℕ) ∈ ({2, 3} : Finset ℕ)),
        Subst.ofFinsetFun_of_mem (by decide : (3 : ℕ) ∈ ({2, 3} : Finset ℕ)),
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, tA_ex_subst_ground]
      exact (kboOrd_gt_gF_swap (gG gA_ex) gA_ex).mpr hgt_ga
    · simp only [kboStruct_ord, ctxG_relabel_fill, tG_relabel, tF_relabel, tA_ex_relabel,
        tVar_relabel, Equiv.refl_apply, tG_subst_ground, tF_subst_ground, tA_ex_subst_ground,
        tVar_subst_ground, ex3Sig1,
        Subst.ofFinsetFun_of_notMem (by decide : (0 : ℕ) ∉ ({2, 3} : Finset ℕ)), Term.subst]
      simpa only [ctxG_hole_fill_ground] using
        kboOrd.context_mono (ctxG .hole) ((kboOrd_gt_gF_swap (gG gA_ex) gA_ex).mpr hgt_ga)
  | 1 =>
    right
    refine ⟨PartialClause.ofClause ex3C2, kboStruct.gtFormula (tVar 0) tA_ex, ex3C2_free_gtXA,
      by simp [ex3Stage], ex3_adm_gtXA ⟨ex3C1Bot 0, by simp [ex3Stage], rfl⟩
        ⟨PartialClause.ofClause ex3C3, by simp [ex3Stage], rfl⟩, rfl⟩
  | 2 =>
    right
    have hmem3 : PartialClause.ofClause ex3C3 ∈ ex3Stage 2 :=
      Set.mem_insert_of_mem _ ⟨by simp [ex3Stage], (ex3C2_ne_C34 _ _ rfl (Or.inl rfl)).symm⟩
    refine ⟨PartialClause.ofClause ex3C3, ⊤, fun z h ↦ False.elim (hasFreeVar_top_ex z h),
      hmem3, ?_, rfl⟩
    intro θ hθ _
    rw [Clause.toGround_subst_eq_groundSubst]
    have hmem : Literal.pos ((tG (tF tA_ex (tVar 0))).subst θ.toGroundAssign)
        ((tG (tF tA_ex (tVar 0))).subst θ.toGroundAssign) ∈
        Clause.subst θ.toGroundAssign ex3C3 := by
      simp [ex3C3]
    exact isRedundant_of_mem_pos_refl kboOrd hmem _
  | 3 =>
    left
    have hmem1 : ex3C1Bot 0 ∈ ex3Stage 3 :=
      Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨by simp [ex3Stage],
        ex3C1_ne_others _ (Or.inl rfl)⟩, ex3C1_ne_others _ (Or.inr (Or.inl rfl))⟩
    have hmem2 : ex3P2Gt ∈ ex3Stage 3 :=
      Set.mem_insert_of_mem _ ⟨Set.mem_insert _ _, ex3C2_ne_C34 _ _ rfl (Or.inl rfl)⟩
    refine ⟨[ex3C1Bot 0, ex3P2Gt], [ex3C1, Clause.relabel (Equiv.refl ℕ) ex3C2], ex3Sig2, ex3C4,
      fun P hP ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl
        · exact hmem1
        · exact hmem2,
      ?_, rfl⟩
    have hP2 : ex3P2Gt.clause =
        Literal.mkPol true ((ctxG .hole).fill (tF tA_ex (tVar 0)))
          (tG (tF (tVar 0) tA_ex)) ::ₘ 0 := by
      simp [ex3P2Gt, ex3C2, Literal.pos_comm]
    have hconc : Clause.subst ex3Sig2
        (Literal.mkPol true
          ((TermContext.relabel (Equiv.refl ℕ) (ctxG .hole)).fill (tF (tVar 3) (tVar 2)))
          ((tG (tF (tVar 0) tA_ex)).relabel (Equiv.refl ℕ)) ::ₘ
          (0 + Clause.relabel (Equiv.refl ℕ) 0)) = ex3C4 := by
      rw [ctxG_relabel_fill, clause_relabel_refl_ex]
      have h0 : ex3Sig2 0 = tVar 0 := by simp [ex3Sig2, tVar_eq_var]
      have h2 : ex3Sig2 2 = tA_ex := by simp [ex3Sig2]
      have h3 : ex3Sig2 3 = tVar 0 := by simp [ex3Sig2]
      simp [ex3C4, h0, h2, h3]
    rw [← hconc]
    refine RepairedPaRC.sup (ex3C1Bot 0) ex3P2Gt
      (tF (tVar 2) (tVar 3)) (tF (tVar 3) (tVar 2)) 0 true (ctxG .hole) (tF tA_ex (tVar 0))
      (tG (tF (tVar 0) tA_ex)) 0 (Equiv.refl ℕ) ex3Sig2 rfl (maximalSelection_unit_ex _)
      hP2 (by rw [hP2]; exact maximalSelection_unit_ex _) ex3_disj_C1_C2
      (by simpa using ex3Sig2_mgu)
      (by intro z heq; rw [tF_relabel] at heq; cases heq) ⟨fun _ ↦ gB_ex, ?_⟩
    refine ⟨?_, ?_, fun _ h ↦ by simp at h,
      fun _ ↦ by
        rw [kboStruct_ord, clause_relabel_refl_ex]
        exact isMaximalLit_unit_ex _ _,
      not_groundModels_bot_ex _, ?_⟩
    · simp only [kboStruct_ord, tF_subst_ground, tVar_subst_ground, ex3Sig2,
        Subst.ofFinsetFun_of_mem (by decide : (2 : ℕ) ∈ ({2, 3} : Finset ℕ)),
        Subst.ofFinsetFun_of_mem (by decide : (3 : ℕ) ∈ ({2, 3} : Finset ℕ)),
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, tA_ex_subst_ground]
      exact (kboOrd_gt_gF_swap gA_ex gB_ex).mpr kboOrd_gt_gA_gB
    · simp only [kboStruct_ord, ctxG_relabel_fill, tG_relabel, tF_relabel, tA_ex_relabel,
        tVar_relabel, Equiv.refl_apply, tG_subst_ground, tF_subst_ground, tA_ex_subst_ground,
        tVar_subst_ground, ex3Sig2,
        Subst.ofFinsetFun_of_notMem (by decide : (0 : ℕ) ∉ ({2, 3} : Finset ℕ)), Term.subst]
      simpa only [ctxG_hole_fill_ground] using
        kboOrd.context_mono (ctxG .hole) ((kboOrd_gt_gF_swap gA_ex gB_ex).mpr kboOrd_gt_gA_gB)
    · intro hmod
      have h1 := (kboStruct.groundModels_relabelEquiv (Equiv.refl ℕ) _ _).mp hmod
      let _ : langEx.Structure (GroundTerm langEx) := kboStruct.struct
      change (⊥ ⊔ kboStruct.gtFormula (tVar 0) tA_ex).Realize _ at h1
      rw [Formula.realize_sup] at h1
      rcases h1 with hb | hgt
      · exact Formula.realize_bot.mp hb
      · have hgt' := (kboStruct.groundModels_gtFormula _ _ _).mp hgt
        simp only [kboStruct_ord, Function.comp_apply, Equiv.refl_apply, tVar_subst_ground,
          tA_ex_subst_ground, ex3Sig2,
          Subst.ofFinsetFun_of_notMem (by decide : (0 : ℕ) ∉ ({2, 3} : Finset ℕ))] at hgt'
        exact kboOrd.asymm kboOrd_gt_gA_gB hgt'
  | 4 =>
    right
    have hmem1 : ex3C1Bot 0 ∈ ex3Stage 4 :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨by simp [ex3Stage],
        ex3C1_ne_others _ (Or.inl rfl)⟩, ex3C1_ne_others _ (Or.inr (Or.inl rfl))⟩)
    have hmem2 : ex3P2Gt ∈ ex3Stage 4 :=
      Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨Set.mem_insert _ _,
        ex3C2_ne_C34 _ _ rfl (Or.inl rfl)⟩)
    refine ⟨ex3P2Gt, kboStruct.gtFormula tA_ex (tVar 0), ex3C2_free_gtAX, hmem2,
      ex3_adm_gtAX ⟨ex3C1Bot 0, hmem1, rfl⟩ ⟨PartialClause.ofClause ex3C4, by simp [ex3Stage], rfl⟩,
      rfl⟩
  | 5 =>
    right
    have hmem4 : PartialClause.ofClause ex3C4 ∈ ex3Stage 5 :=
      Set.mem_insert_of_mem _ ⟨Set.mem_insert _ _, (ex3C2_ne_C34 _ _ rfl (Or.inr rfl)).symm⟩
    refine ⟨PartialClause.ofClause ex3C4, ⊤, fun z h ↦ False.elim (hasFreeVar_top_ex z h),
      hmem4, ?_, rfl⟩
    intro θ hθ _
    rw [Clause.toGround_subst_eq_groundSubst]
    have hmem : Literal.pos ((tG (tF (tVar 0) tA_ex)).subst θ.toGroundAssign)
        ((tG (tF (tVar 0) tA_ex)).subst θ.toGroundAssign) ∈
        Clause.subst θ.toGroundAssign ex3C4 := by
      simp [ex3C4]
    exact isRedundant_of_mem_pos_refl kboOrd hmem _
  | 6 =>
    right
    have hmem2b : ex3P2Both ∈ ex3Stage 6 :=
      Set.mem_insert_of_mem _ ⟨Set.mem_insert _ _, ex3C2_ne_C34 _ _ rfl (Or.inr rfl)⟩
    refine ⟨ex3P2Both, ⊤, fun z h ↦ False.elim (hasFreeVar_top_ex z h), hmem2b, ?_, rfl⟩
    intro θ hθ _
    have h0_mem : (0 : ℕ) ∈ Clause.varFinset ex3C2 := by
      rw [← clauseHasVar_iff_mem_varFinset]
      change ClauseHasVar 0
        (Literal.mkPol true (tG (tF (tVar 0) tA_ex)) (tG (tF tA_ex (tVar 0))) ::ₘ 0)
      rw [clauseHasVar_unit_iff]
      left; simp [hasFreeVarTerm_tG_iff, hasFreeVarTerm_tF_iff, hasFreeVarTerm_tVar_iff]
    have hgr0 : IsGroundTerm (θ 0) := (Clause.isGroundingFor_iff_varFinset θ ex3C2).mp hθ 0 h0_mem
    have hθ0_eq : ofGroundTerm (θ.toGroundAssign 0) = θ 0 :=
      Subst.ofGroundTerm_toGroundAssign_of_isGround θ hgr0
    have hsub0 : ∀ ρ : ℕ → GroundTerm langEx, (θ 0).subst ρ = θ.toGroundAssign 0 := fun ρ ↦ by
      rw [← hθ0_eq, ofGroundTerm_subst_ground]
    rcases kboOrd.total (θ.toGroundAssign 0) gA_ex with heq | hgt | hlt
    · rw [Clause.toGround_subst_eq_groundSubst]
      have hmem : Literal.pos (gG (gF gA_ex gA_ex)) (gG (gF gA_ex gA_ex)) ∈
          Clause.subst θ.toGroundAssign ex3C2 := by
        simp [ex3C2, heq]
      exact isRedundant_of_mem_pos_refl kboOrd hmem _
    · have hadm := ex3_adm_gtXA ⟨ex3C1Bot 0, ex3C1_mem_stage6, rfl⟩
        ⟨ex3P3Top, ex3P3Top_mem_stage6, rfl⟩
      refine hadm θ hθ ?_
      rw [kboStruct.substModels_iff_groundModels]
      intro ρ
      rw [kboStruct.groundModels_gtFormula]
      simpa [hsub0 ρ] using hgt
    · have hadm := ex3_adm_gtAX ⟨ex3C1Bot 0, ex3C1_mem_stage6, rfl⟩
        ⟨ex3P4Top, Set.mem_insert _ _, rfl⟩
      refine hadm θ hθ ?_
      rw [kboStruct.substModels_iff_groundModels]
      intro ρ
      rw [kboStruct.groundModels_gtFormula]
      simpa [hsub0 ρ] using hlt
  | n + 7 =>
    right
    have hmem_c1 : ∀ k, ex3C1Bot k ∈ ex3Stage (k + 7) := by
      intro k
      induction k with
      | zero => exact Set.mem_insert_of_mem _ ⟨ex3C1_mem_stage6, ex3C1_ne_others _ (Or.inl rfl)⟩
      | succ k _ => exact Set.mem_insert _ _
    refine ⟨ex3C1Bot n, ⊥, fun _ h ↦ False.elim h, hmem_c1 n, isAdmissible_bot_ex _ _, ?_⟩
    have heq : (ex3C1Bot n).orFormula ⊥ (fun _ h ↦ False.elim h) = ex3C1Bot (n + 1) := by
      ext <;> rfl
    rw [heq]; rfl

/-- Full `RepairedPaRC` saturation for Example 3 (`ex:ground-joinability`, `main.tex:962-1056`). -/
noncomputable def ex3Sat :
    Saturation (V := ℕ) kboStruct (RepairedPaRC kboStruct (maximalSelection (V := ℕ) kboOrd)) where
  stage := ex3Stage
  init_bot P hP := by rcases hP with rfl | rfl <;> rfl
  step := ex3Stage_step

/-- Example 3 (`main.tex:1055`): at stage `S₇` of `ex3Sat`, every partial clause except the
commutativity axiom `f(z, u) ≈ f(u, z)` has empty non-redundant groundings
(`partialGroundInstances kboStruct = ∅`). -/
theorem example3_ground_joinability :
    ∀ P ∈ ex3Sat.stage 7, P.clause ≠ ex3C1 → P.partialGroundInstances kboStruct = ∅ := by
  intro P hP hne
  ext G
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hG
  rw [PartialClause.mem_partialGroundInstances_iff] at hG
  obtain ⟨ρ, _, hnotR⟩ := hG
  have htop : ∀ Q : PartialClause langEx ℕ,
      (Q = ex3P2Top ∨ Q = ex3P3Top ∨ Q = ex3P4Top) → kboStruct.GroundModels ρ Q.formula := by
    intro Q hQ
    let _ : langEx.Structure (GroundTerm langEx) := kboStruct.struct
    rcases hQ with rfl | rfl | rfl <;>
      (change (_ ⊔ (⊤ : RedundancyFormula langEx ℕ)).Realize ρ
       rw [Formula.realize_sup]
       exact Or.inr (Formula.realize_top.mpr trivial))
  apply hnotR
  simp only [ex3Sat, ex3Stage, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hP
  rcases hP with rfl | ⟨hP6, hne2b⟩
  · exact htop _ (Or.inl rfl)
  · rcases hP6 with rfl | ⟨hP5, hne4⟩
    · exact htop _ (Or.inr (Or.inr rfl))
    · rcases hP5 with rfl | ⟨hP4, hne2g⟩
      · exact False.elim (hne2b rfl)
      · rcases hP4 with rfl | hP3
        · exact False.elim (hne4 rfl)
        · rcases hP3 with rfl | ⟨hP2, hne3⟩
          · exact htop _ (Or.inr (Or.inl rfl))
          · rcases hP2 with rfl | ⟨hP1, hne2⟩
            · exact False.elim (hne2g rfl)
            · rcases hP1 with rfl | rfl | rfl
              · exact False.elim (hne3 rfl)
              · exact False.elim (hne rfl)
              · exact False.elim (hne2 rfl)

/-! ### Intended-domain non-vacuity witness for `repairedPaRC_completeness` -/

/-- Non-ground unit clause `g(x) ≈ a` (`x = 0`). -/
@[expose] def nvC1 : Clause langEx ℕ := {Literal.pos (tG (tVar 0)) tA_ex}

/-- Ground unit clause `g(b) ≉ a`. -/
@[expose] def nvC2 : Clause langEx ℕ := {Literal.neg (tG tB_ex) tA_ex}

/-- Derived clause `a ≉ a`. -/
@[expose] def nvC3 : Clause langEx ℕ := {Literal.neg tA_ex tA_ex}

private def nvP1Top : PartialClause langEx ℕ :=
  (PartialClause.ofClause nvC1).orFormula ⊤ (fun z h ↦ False.elim (hasFreeVar_top_ex z h))

private def nvP2Top : PartialClause langEx ℕ :=
  (PartialClause.ofClause nvC2).orFormula ⊤ (fun z h ↦ False.elim (hasFreeVar_top_ex z h))

private def nvP3Top : PartialClause langEx ℕ :=
  (PartialClause.ofClause nvC3).orFormula ⊤ (fun z h ↦ False.elim (hasFreeVar_top_ex z h))

private def nvEmptyBot (n : ℕ) : PartialClause langEx ℕ where
  clause := emptyClause
  formula := ex3BotChain n
  freeVars_subset z hz := False.elim (hasFreeVar_ex3BotChain n z hz)

private def nvStage : ℕ → Set (PartialClause langEx ℕ)
  | 0 => {PartialClause.ofClause nvC1, PartialClause.ofClause nvC2}
  | 1 => insert (PartialClause.ofClause nvC3) (nvStage 0)
  | 2 => insert (nvEmptyBot 0) (nvStage 1)
  | 3 => insert nvP1Top (nvStage 2 \ {PartialClause.ofClause nvC1})
  | 4 => insert nvP2Top (nvStage 3 \ {PartialClause.ofClause nvC2})
  | 5 => insert nvP3Top (nvStage 4 \ {PartialClause.ofClause nvC3})
  | n + 6 => insert (nvEmptyBot (n + 1)) (nvStage (n + 5) \ {nvEmptyBot n})

private lemma isAdmissible_top_of_empty {S : Set (PartialClause langEx ℕ)}
    (hempty : PartialClause.ofClause (emptyClause : Clause langEx ℕ) ∈ S)
    {C : Clause langEx ℕ} (hne : C ≠ 0) : IsAdmissible kboStruct S C ⊤ := by
  intro θ hθ _
  rw [Clause.toGround_subst_eq_groundSubst]
  refine ⟨{0}, ?_, ?_, ?_⟩
  · intro D hD
    simp only [Finset.mem_singleton] at hD; subst hD
    exact ⟨PartialClause.ofClause emptyClause, hempty, fun _ ↦ gA_ex, by simp⟩
  · intro D hD
    simp only [Finset.mem_singleton] at hD; subst hD
    have hne_g : Clause.subst θ.toGroundAssign C ≠ 0 := by
      intro h0
      have := congrArg Multiset.card h0
      rw [Clause.card_subst, Multiset.card_zero] at this
      exact hne (Multiset.card_eq_zero.mp this)
    obtain ⟨L, hL⟩ := Multiset.exists_mem_of_ne_zero hne_g
    exact kboOrd.clauseGt_of_mem_litGt hL (fun _ h ↦ False.elim (Multiset.notMem_zero _ h))
  · intro M _ _ hM
    exact False.elim (Clause.not_realize_empty _ (hM 0 (by simp)))

private lemma nv_clauses_ne :
    nvC1 ≠ nvC2 ∧ nvC1 ≠ nvC3 ∧ nvC2 ≠ nvC3 ∧
    nvC1 ≠ emptyClause ∧ nvC2 ≠ emptyClause ∧ nvC3 ≠ emptyClause := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact Literal.pos_ne_neg _ _ _ _ (Multiset.singleton_inj.mp h)
  · intro h; exact Literal.pos_ne_neg _ _ _ _ (Multiset.singleton_inj.mp h)
  · intro h
    have hlit := Multiset.singleton_inj.mp h
    rcases Sym2.eq_iff.mp (congrArg Literal.terms hlit) with ⟨hl, _⟩ | ⟨hl, _⟩
    · cases hl
    · cases hl
  · intro h; have := congrArg Multiset.card h; simp [nvC1] at this
  · intro h; have := congrArg Multiset.card h; simp [nvC2] at this
  · intro h; have := congrArg Multiset.card h; simp [nvC3] at this

private lemma nvStage_step (i : ℕ) :
    SaturationStep kboStruct (RepairedPaRC kboStruct (maximalSelection (V := ℕ) kboOrd))
      (nvStage i) (nvStage (i + 1)) := by
  have hemb : nvEmptyBot 0 = PartialClause.ofClause emptyClause := by ext <;> rfl
  match i with
  | 0 =>
    left
    refine ⟨[PartialClause.ofClause nvC1, PartialClause.ofClause nvC2],
      [nvC1, Clause.relabel (Equiv.refl ℕ) nvC2], Subst.single 0 tB_ex, nvC3,
      fun P hP ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
        rcases hP with rfl | rfl <;> simp [nvStage], ?_, rfl⟩
    have hconc : Clause.subst (Subst.single 0 tB_ex)
        (Literal.mkPol false ((TermContext.relabel (Equiv.refl ℕ) .hole).fill tA_ex)
          (tA_ex.relabel (Equiv.refl ℕ)) ::ₘ (0 + Clause.relabel (Equiv.refl ℕ) 0)) = nvC3 := by
      rw [clause_relabel_refl_ex]
      simp [nvC3]
    rw [← hconc]
    refine RepairedPaRC.sup (PartialClause.ofClause nvC1) (PartialClause.ofClause nvC2)
      (tG (tVar 0)) tA_ex 0 false .hole (tG tB_ex) tA_ex 0 (Equiv.refl ℕ) (Subst.single 0 tB_ex)
      rfl (maximalSelection_unit_ex _) rfl (maximalSelection_unit_ex _) ?_ ?_ ?_ ⟨fun _ ↦ gA_ex, ?_⟩
    · intro z _ hz2
      rw [clause_relabel_refl_ex, PartialClause.clause_ofClause] at hz2
      change ClauseHasVar z (Literal.mkPol false (tG tB_ex) tA_ex ::ₘ 0) at hz2
      rw [clauseHasVar_unit_iff] at hz2
      simp [hasFreeVarTerm_tG_iff] at hz2
    · have hbase := isIdempotentMGU_single_var (v := 0) (t := tB_ex) (hasFreeVarTerm_tB_ex 0)
      refine ⟨⟨?_, ?_⟩, hbase.2⟩
      · simp [isUnifier_iff]
      · intro η hη
        have hη' : η 0 = tB_ex := tG_inj (by simpa [isUnifier_iff] using hη)
        exact hbase.1.2 η (by simpa [isUnifier_iff] using hη')
    · intro z heq; rw [tG_relabel] at heq; cases heq
    · refine ⟨?_, ?_, fun _ h ↦ by simp at h,
        (fun h ↦ by cases h), not_groundModels_bot_ex _, not_groundModels_bot_relabel_ex _ _ _⟩
      · simp only [kboStruct_ord, tG_subst_ground, tA_ex_subst_ground, tVar_subst_ground,
          Subst.single_self, tB_ex_subst_ground]
        exact kboOrd_gt_of_weight_lt (by simp)
      · simp only [kboStruct_ord, TermContext.relabel_hole, TermContext.fill_hole, tG_relabel,
          tB_ex_relabel, tA_ex_relabel, tG_subst_ground, tB_ex_subst_ground, tA_ex_subst_ground]
        exact kboOrd_gt_of_weight_lt (by simp)
  | 1 =>
    left
    refine ⟨[PartialClause.ofClause nvC3], [nvC3], Subst.id, emptyClause,
      fun P hP ↦ by simp only [List.mem_singleton] at hP; subst hP; simp [nvStage], ?_,
      by change insert (nvEmptyBot 0) (nvStage 1) = _; rw [hemb]⟩
    have hconc :
        Clause.subst (Subst.id (L := langEx) (V := ℕ)) (0 : Clause langEx ℕ) = emptyClause :=
      clause_subst_id_ex 0
    rw [← hconc]
    exact RepairedPaRC.eqRes (PartialClause.ofClause nvC3) tA_ex tA_ex 0 Subst.id rfl
      (maximalSelection_unit_ex _)
      ⟨⟨rfl, fun η _ ↦ ⟨η, Subst.id_comp η⟩⟩, Subst.id_comp Subst.id⟩
      (kboStruct.not_substModels_bot _)
  | 2 =>
    right
    refine ⟨PartialClause.ofClause nvC1, ⊤, fun z h ↦ False.elim (hasFreeVar_top_ex z h),
      by simp [nvStage],
      isAdmissible_top_of_empty (hemb ▸ Set.mem_insert _ _) nv_clauses_ne.2.2.2.1, rfl⟩
  | 3 =>
    right
    have hempty3 : PartialClause.ofClause emptyClause ∈ nvStage 3 :=
      Set.mem_insert_of_mem _ ⟨hemb ▸ Set.mem_insert _ _,
        fun h ↦ nv_clauses_ne.2.2.2.1 (congrArg PartialClause.clause h).symm⟩
    have hmem2 : PartialClause.ofClause nvC2 ∈ nvStage 3 :=
      Set.mem_insert_of_mem _ ⟨by simp [nvStage],
        fun h ↦ nv_clauses_ne.1 (congrArg PartialClause.clause h).symm⟩
    refine ⟨PartialClause.ofClause nvC2, ⊤, fun z h ↦ False.elim (hasFreeVar_top_ex z h),
      hmem2, isAdmissible_top_of_empty hempty3 nv_clauses_ne.2.2.2.2.1, rfl⟩
  | 4 =>
    right
    have hempty4 : PartialClause.ofClause emptyClause ∈ nvStage 4 :=
      Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨hemb ▸ Set.mem_insert _ _,
        fun h ↦ nv_clauses_ne.2.2.2.1 (congrArg PartialClause.clause h).symm⟩,
        fun h ↦ nv_clauses_ne.2.2.2.2.1 (congrArg PartialClause.clause h).symm⟩
    have hmem3 : PartialClause.ofClause nvC3 ∈ nvStage 4 :=
      Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨by simp [nvStage],
        fun h ↦ nv_clauses_ne.2.1 (congrArg PartialClause.clause h).symm⟩,
        fun h ↦ nv_clauses_ne.2.2.1 (congrArg PartialClause.clause h).symm⟩
    refine ⟨PartialClause.ofClause nvC3, ⊤, fun z h ↦ False.elim (hasFreeVar_top_ex z h),
      hmem3, isAdmissible_top_of_empty hempty4 nv_clauses_ne.2.2.2.2.2, rfl⟩
  | n + 5 =>
    right
    have hmem_e : ∀ k, nvEmptyBot k ∈ nvStage (k + 5) := by
      intro k
      induction k with
      | zero =>
        exact Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _ ⟨Set.mem_insert_of_mem _
          ⟨Set.mem_insert _ _,
            fun h ↦ nv_clauses_ne.2.2.2.1 (congrArg PartialClause.clause h).symm⟩,
          fun h ↦ nv_clauses_ne.2.2.2.2.1 (congrArg PartialClause.clause h).symm⟩,
          fun h ↦ nv_clauses_ne.2.2.2.2.2 (congrArg PartialClause.clause h).symm⟩
      | succ k _ => exact Set.mem_insert _ _
    refine ⟨nvEmptyBot n, ⊥, fun _ h ↦ False.elim h, hmem_e n, isAdmissible_bot_ex _ _, ?_⟩
    have heq : (nvEmptyBot n).orFormula ⊥ (fun _ h ↦ False.elim h) = nvEmptyBot (n + 1) := by
      ext <;> rfl
    rw [heq]; rfl

/-- Joint non-vacuity witness for `repairedPaRC_completeness` (and `repairedPaRCSep_completeness`)
on the non-ground infinite-domain KBO clause set `{g(x) ≈ a, g(b) ≉ a}`: all hypotheses hold
simultaneously and `□ \ ⊥` is derived at stage 2. -/
theorem nonvacuity_repairedPaRC_completeness :
    ∃ S : Saturation (V := ℕ) kboStruct
        (RepairedPaRC kboStruct (maximalSelection (V := ℕ) kboOrd)),
      IsValidSelection kboStruct.ord (maximalSelection (V := ℕ) kboOrd) ∧
      S.IsFairUnion ∧
      ¬ Satisfiable S.initialClauses ∧
      PartialClause.ofClause (emptyClause : Clause langEx ℕ) ∈ S.stage 2 := by
  let S : Saturation (V := ℕ) kboStruct
      (RepairedPaRC kboStruct (maximalSelection (V := ℕ) kboOrd)) :=
    { stage := nvStage
      init_bot := fun P hP ↦ by rcases hP with rfl | rfl <;> rfl
      step := nvStage_step }
  have hlim_empty : ∀ G ∈ S.Limit, G = 0 := by
    intro G ⟨i, hi⟩
    obtain ⟨P, hP, hPg⟩ := hi (max i 5) (le_max_left i 5)
    rw [PartialClause.mem_partialGroundInstances_iff] at hPg
    obtain ⟨ρ, rfl, hnotR⟩ := hPg
    have honly : ∀ d : ℕ, ∀ Q ∈ nvStage (d + 5),
        Q.clause = 0 ∨ Q = nvP1Top ∨ Q = nvP2Top ∨ Q = nvP3Top := by
      intro d
      induction d with
      | zero =>
        intro Q hQ
        simp only [nvStage, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hQ
        rcases hQ with rfl | ⟨rfl | ⟨rfl | ⟨rfl | rfl | rfl | rfl, hne1⟩, hne2⟩, hne3⟩
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact False.elim (hne3 rfl)
        · exact False.elim (hne1 rfl)
        · exact False.elim (hne2 rfl)
      | succ d ih =>
        intro Q hQ
        rcases Set.mem_insert_iff.mp hQ with rfl | ⟨hprev, _⟩
        · exact Or.inl rfl
        · exact ih Q hprev
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right i 5)
    rcases honly d P (by rwa [show d + 5 = max i 5 by omega]) with hc0 | h1 | h2 | h3
    · simp [hc0]
    · exfalso; apply hnotR; subst h1
      let _ : langEx.Structure (GroundTerm langEx) := kboStruct.struct
      change (⊥ ⊔ (⊤ : RedundancyFormula langEx ℕ)).Realize ρ
      rw [Formula.realize_sup]; exact Or.inr (Formula.realize_top.mpr trivial)
    · exfalso; apply hnotR; subst h2
      let _ : langEx.Structure (GroundTerm langEx) := kboStruct.struct
      change (⊥ ⊔ (⊤ : RedundancyFormula langEx ℕ)).Realize ρ
      rw [Formula.realize_sup]; exact Or.inr (Formula.realize_top.mpr trivial)
    · exfalso; apply hnotR; subst h3
      let _ : langEx.Structure (GroundTerm langEx) := kboStruct.struct
      change (⊥ ⊔ (⊤ : RedundancyFormula langEx ℕ)).Realize ρ
      rw [Formula.realize_sup]; exact Or.inr (Formula.realize_top.mpr trivial)
  have hfair : S.IsFairUnion := by
    intro ps cs σ conc ρ _ hinf hlim
    exfalso
    cases hinf with
    | sup P₁ _ l r C₁ _ _ _ _ _ _ _ hP₁ _ _ _ _ _ _ _ =>
      have h0 := hlim_empty _ (hlim P₁.clause (by simp))
      have := congrArg Multiset.card h0
      rw [Clause.card_subst, hP₁] at this
      simp at this
    | eqRes P₀ s t C _ hP₀ _ _ _ =>
      have h0 := hlim_empty _ (hlim P₀.clause (by simp))
      have := congrArg Multiset.card h0
      rw [Clause.card_subst, hP₀] at this
      simp at this
    | eqFac P₀ s t s' t' C _ hP₀ _ _ _ =>
      have h0 := hlim_empty _ (hlim P₀.clause (by simp))
      have := congrArg Multiset.card h0
      rw [Clause.card_subst, hP₀] at this
      simp at this
  have hunsat : ¬ Satisfiable S.initialClauses := by
    rintro ⟨M, ⟨m₀⟩, hstr, hM⟩
    have h1 := hM nvC1 ⟨PartialClause.ofClause nvC1, by simp [S, nvStage], rfl⟩
      (fun _ ↦ tB_ex.realize (fun _ ↦ m₀))
    have h2 := hM nvC2 ⟨PartialClause.ofClause nvC2, by simp [S, nvStage], rfl⟩ (fun _ ↦ m₀)
    obtain ⟨l1, hl1, hr1⟩ := h1
    simp only [nvC1, Multiset.mem_singleton] at hl1; subst hl1
    obtain ⟨l2, hl2, hr2⟩ := h2
    simp only [nvC2, Multiset.mem_singleton] at hl2; subst hl2
    have heq1 : (tG (tVar 0)).realize (fun _ ↦ tB_ex.realize (fun _ ↦ m₀)) =
        tA_ex.realize (fun _ ↦ tB_ex.realize (fun _ ↦ m₀)) := by
      simpa using hr1
    have hne2 : (tG tB_ex).realize (fun _ ↦ m₀) ≠ tA_ex.realize (fun _ ↦ m₀) := by
      simpa using hr2
    have hg_eq : (tG (tVar 0)).realize (fun _ ↦ tB_ex.realize (fun _ ↦ m₀)) =
        (tG tB_ex).realize (fun _ ↦ m₀) := by
      rw [tG_realize, tG_realize, tVar_eq_var, Term.realize_var]
    have ha_eq : tA_ex.realize (fun _ ↦ tB_ex.realize (fun _ ↦ m₀)) =
        tA_ex.realize (fun _ ↦ m₀) := by
      rw [tA_ex_realize, tA_ex_realize]
    exact hne2 (hg_eq.symm.trans (heq1.trans ha_eq))
  refine ⟨S, isValidSelection_maximalSelection kboOrd, hfair, hunsat, ?_⟩
  have hemb : nvEmptyBot 0 = PartialClause.ofClause emptyClause := by ext <;> rfl
  exact hemb ▸ Set.mem_insert _ _

end Papers.arxiv_2505_22213

end
