module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev, Dima Grigoriev, and Edward
   A. Hirsch, "Tropical Proof Systems: Between R(CP) and Resolution", lipics-stacs-2025-8, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2025.8. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2025_8.Defs
public import Papers.lipics_stacs_2025_8.Reconstruct
public import Papers.lipics_stacs_2025_8.Nullstellensatz
public import Papers.lipics_stacs_2025_8.MPPC
public import Papers.lipics_stacs_2025_8.TropicalBounds
public import Papers.lipics_stacs_2025_8.TropicalPowers
public import Papers.lipics_stacs_2025_8.LowerBounds
public import Papers.lipics_stacs_2025_8.StaticSimulations
public import Papers.lipics_stacs_2025_8.ResSimulation
public import Papers.lipics_stacs_2025_8.PHPGadgets
public import Papers.lipics_stacs_2025_8.PHP
public import Papers.lipics_stacs_2025_8.ResLP
public import Papers.lipics_stacs_2025_8.ResLPForward
public import Papers.lipics_stacs_2025_8.ResLPForwardSim
public import Papers.lipics_stacs_2025_8.ResLPBackward
public import Papers.lipics_stacs_2025_8.ResLPBackwardSim
public import Papers.lipics_stacs_2025_8.ResLPEquiv
public import Papers.lipics_stacs_2025_8.ResInfty
public import Papers.lipics_stacs_2025_8.ResInftyEquiv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Tropical Proof Systems: Between R(CP) and Resolution (`lipics-stacs-2025-8`)

Root module re-exporting all 19 submodules of the Lean 4 formalization of
*Tropical Proof Systems: Between R(CP) and Resolution* (STACS 2025), together with
compiling joint non-vacuity witnesses for Theorems 5, 6, and 20–27.
-/

public section

namespace Papers.lipics_stacs_2025_8

open MvPolynomial Cslib.Logic.PL

section NonVacuityWitnesses

/-- Concrete unsatisfiable 1-variable CNF formula `(x) ∧ (¬x)`. -/
@[expose] def witnessCNF : CNF Unit := [[((), true)], [((), false)]]

private theorem strictSucc_ofRat_one_one {V : Type*} :
    strictSucc (C (ofRat (1 : ℚ)) : TropPoly V) 1 := by
  classical
  rw [strictSucc_iff]
  intro m hm
  rw [MvPolynomial.C_apply] at hm ⊢
  have hm0 : m = 0 := Finset.mem_singleton.1 <|
    MvPolynomial.support_monomial_subset (MvPolynomial.mem_support_iff.2 hm)
  subst hm0
  simp only [MvPolynomial.coeff_monomial, MvPolynomial.coeff_one, ↓reduceIte]
  change ((0 : ℚ) : WithTop ℚ) < ((1 : ℚ) : WithTop ℚ)
  exact_mod_cast (by norm_num : (0 : ℚ) < 1)

private theorem zero_mem_support_one {V : Type*} :
    (0 : V →₀ ℕ) ∈ (1 : TropPoly V).support := by
  rw [MvPolynomial.support_one]
  exact Finset.mem_singleton_self 0

/-- Joint non-vacuity witness for **Theorems 5 & 6** on the concrete unsatisfiable symmetric
system `{1 = 0}` over `Unit`. -/
theorem witness_theorem5_theorem6 :
    ∃ comb : AlgCombination Unit,
      comb.UsesFrom {I | I ∈ ({(C (ofRat 1), (1 : TropPoly Unit)),
        ((1 : TropPoly Unit), C (ofRat 1))} : Finset (TropIneq Unit))} ∧
      strictSucc comb.lhs comb.rhs ∧ (0 : Unit →₀ ℕ) ∈ comb.rhs.support := by
  let F : Finset (TropIneq Unit) :=
    {(C (ofRat 1), (1 : TropPoly Unit)), ((1 : TropPoly Unit), C (ofRat 1))}
  have hsym : ∀ I ∈ F, (I.2, I.1) ∈ F := by
    intro I hI
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hI ⊢
    rcases hI with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hno : ¬ ∃ x : Unit → TropVal, ∀ I ∈ F, IsEqRoot x I := by
    rintro ⟨x, hx⟩
    have h1 := hx (C (ofRat 1), 1) (by simp [F])
    rw [isEqRoot_iff, evalTrop_C, evalTrop_one] at h1
    have h1' : ((1 : ℚ) : WithTop ℚ) = ((0 : ℚ) : WithTop ℚ) := congrArg MinTropical.untrop h1
    norm_num at h1'
  exact (theorem5_nullstellensatz F hsym).1 hno

/-- Joint non-vacuity witness for **Theorem 20** (`MP-NS` simulates treelike `MP-PC`). -/
theorem witness_theorem20 :
    ∃ comb : AlgCombination Unit,
      IsMPNSRefutation {(C (ofRat 1), (1 : TropPoly Unit))} comb ∧
      comb.size ≤ 3 := by
  classical
  let S : Set (TropIneq Unit) := {(C (ofRat 1), (1 : TropPoly Unit))}
  let τ : TreeMPPC false S (C (ofRat 1), 1) := TreeMPPC.ax (Set.mem_singleton _)
  have hbit : τ.BitSizeLe 2 := by
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · rw [MvPolynomial.C_apply] at hm ⊢
      have hm0 : m = 0 := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hm)
      subst hm0
      exact ⟨1, by simp, by decide⟩
    · rw [MvPolynomial.support_one, Finset.mem_singleton] at hm
      subst hm
      exact ⟨0, by simp [ofRat_zero], by decide⟩
  obtain ⟨comb, href, hsz, _, _⟩ :=
    theorem20_mpns_simulates_treeMPPC τ hbit strictSucc_ofRat_one_one zero_mem_support_one
  refine ⟨comb, href, ?_⟩
  have h1 : numTerms (C (ofRat (1 : ℚ)) : TropPoly Unit) ≤ 1 := by
    rw [numTerms_def, MvPolynomial.C_apply]
    exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
  have h2 : numTerms (1 : TropPoly Unit) ≤ 1 := by
    rw [numTerms_def, MvPolynomial.support_one]; simp
  have h3 : τ.totalTerms + τ.numNodes ≤ 3 := by
    simp only [τ, TreeMPPC.totalTerms_ax, TreeMPPC.numNodes_ax]
    omega
  exact hsz.trans h3

/-- Joint non-vacuity witness for **Theorem 21** (`MP-NSR` simulates daglike Resolution) on
`witnessCNF = (x) ∧ (¬x)`. -/
theorem witness_theorem21 :
    ∃ comb : AlgCombination (Literal Unit),
      IsMPNSRefutation (cnfToI witnessCNF ∪ bool01Axioms Unit) comb ∧
      comb.size ≤ 17 := by
  have hnd : ∀ c ∈ witnessCNF, c.Nodup := by
    intro c hc
    simp only [witnessCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp
  let ls : List (Clause Unit) := [[], [((), false)], [((), true)]]
  have hproof : witnessCNF.IsProof ls := by
    have hp1 : witnessCNF.IsProof [[((), true)]] :=
      CNF.IsProof.mem CNF.IsProof.nil (by simp [witnessCNF])
    have hp2 : witnessCNF.IsProof [[((), false)], [((), true)]] :=
      CNF.IsProof.mem hp1 (by simp [witnessCNF])
    have hres : Clause.resolvent [((), true)] [((), false)] () = [] := by
      simp [Clause.resolvent]
    have hp3 : witnessCNF.IsProof
        (Clause.resolvent [((), true)] [((), false)] () :: [[((), false)], [((), true)]]) :=
      CNF.IsProof.resolvent () hp2 (by simp) (by simp) (by simp) (by simp)
    simpa [ls, hres] using hp3
  have hφw : ∀ c ∈ witnessCNF, c.width ≤ 1 := by
    intro c hc
    simp only [witnessCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp [Clause.width]
  have hlsw : ∀ c ∈ ls, c.width ≤ 1 := by
    intro c hc
    simp only [ls, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp [Clause.width]
  obtain ⟨comb, href, hsz, _, _⟩ :=
    theorem21_mpnsr_simulates_resolution hnd hproof List.mem_cons_self hφw hlsw
  exact ⟨comb, href, hsz.trans (by simp [witnessCNF, ls])⟩

/-- Joint non-vacuity witness for **Theorem 22** (`PHP^2_1` refutation and swapped-parameter
unsoundness witness for `m = 1 ≤ 2 = n`). -/
theorem witness_theorem22 :
    (∃ comb : AlgCombination (Literal (Fin 2 × Fin 1)),
      IsMPNSRefutation (cnfToI (CNF.pigeonhole 2 1) ∪ bool01Axioms (Fin 2 × Fin 1)) comb) ∧
    (∀ comb : AlgCombination (Literal (Fin 1 × Fin 2)),
      ¬ IsMPNSRefutation (cnfToI (CNF.pigeonhole 1 2) ∪ bool01Axioms (Fin 1 × Fin 2)) comb) := by
  obtain ⟨comb, href, _, _, _⟩ := theorem22_php_mpnsr_refutation (m := 2) (n := 1) (by decide)
  obtain ⟨x, hx⟩ := theorem22_swapped_param_unsound 1 2 (by decide)
  exact ⟨⟨comb, href⟩, fun comb' href' => not_isRoot_of_isMPNSRefutation href' x hx⟩

/-- Joint non-vacuity witness for **Theorem 23** (`Res(LP)` ↔ `MP-PCR + (⊙RES)` over `{0, 1}`)
on `witnessCNF = (x) ∧ (¬x)`. -/
theorem witness_theorem23 :
    ∃ ls : List (TropIneq (Literal Unit)),
      IsMPPCRefutation true (bool01Axioms Unit ∪ cnfToI witnessCNF) ls := by
  let s0 : ResLPStep Unit := .init [((), true)]
  let s1 : ResLPStep Unit := .init [((), false)]
  let f0 : AffForm Unit := clauseToAff [((), true)]
  let f1 : AffForm Unit := clauseToAff [((), false)]
  let s2 : ResLPStep Unit := .posRes f0 f1 [] 1 1 (by decide) (by decide)
  let s3 : ResLPStep Unit := .dropNegConst (-1) (by norm_num) []
  let steps : List (ResLPStep Unit) := [s0, s1, s2, s3]
  have hf_add : AffForm.add (f0.smul 1) (f1.smul 1) = ⟨0, -1⟩ := by
    dsimp only [AffForm.add_def, AffForm.smul_def, f0, f1, clauseToAff_def, litAff_def]
    congr 1
    · ext; simp
    · simp
  have hseq : IsResLPSeq witnessCNF steps := by
    intro i hi
    simp only [steps, List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact ⟨by simp [steps, s0, ResLPStep.sideCond_def, witnessCNF],
        fun p hp => by simp [steps, s0, ResLPStep.prems_def] at hp⟩
    · exact ⟨by simp [steps, s1, ResLPStep.sideCond_def, witnessCNF],
        fun p hp => by simp [steps, s1, ResLPStep.prems_def] at hp⟩
    · refine ⟨trivial, fun p hp => ?_⟩
      simp only [steps, s2, List.getElem_cons_succ, List.getElem_cons_zero, ResLPStep.prems_def,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
    · refine ⟨trivial, fun p hp => ?_⟩
      simp only [steps, s3, List.getElem_cons_succ, List.getElem_cons_zero, ResLPStep.prems_def,
        List.mem_singleton] at hp
      subst hp
      exact ⟨2, by decide, by simp [steps, s2, ResLPStep.concl_def, hf_add]⟩
  have href : IsResLPRefutation witnessCNF steps :=
    ⟨hseq, 3, by simp [steps], rfl⟩
  have hf0_bd : f0.coeff.support.card ≤ 1 ∧ ratBitSize f0.const ≤ 2 ∧
      ∀ v : Unit, (f0.coeff v).natAbs.size ≤ 2 := by
    refine ⟨?_, ?_, ?_⟩
    · have : f0.coeff = Finsupp.single () 1 := by
        ext; simp [f0, clauseToAff_def, litAff_def, AffForm.add_def]
      rw [this]; simp
    · have : f0.const = -1 := by simp [f0, clauseToAff_def, litAff_def, AffForm.add_def]
      rw [this]; decide
    · intro v; cases v
      have : f0.coeff () = 1 := by simp [f0, clauseToAff_def, litAff_def, AffForm.add_def]
      rw [this]; decide
  have hf1_bd : f1.coeff.support.card ≤ 1 ∧ ratBitSize f1.const ≤ 2 ∧
      ∀ v : Unit, (f1.coeff v).natAbs.size ≤ 2 := by
    refine ⟨?_, ?_, ?_⟩
    · have : f1.coeff = Finsupp.single () (-1) := by
        ext; simp [f1, clauseToAff_def, litAff_def, AffForm.add_def]
      rw [this]; simp
    · have : f1.const = 0 := by simp [f1, clauseToAff_def, litAff_def, AffForm.add_def]
      rw [this]; decide
    · intro v; cases v
      have : f1.coeff () = -1 := by simp [f1, clauseToAff_def, litAff_def, AffForm.add_def]
      rw [this]; decide
  let hC : ResLPComplexity witnessCNF steps :=
    { maxVars := 1
      maxClauseLen := 1
      maxBit := 2
      maxBit_pos := by decide
      init_bound := fun c hc => by
        simp only [witnessCNF, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp
      step_vars := fun s hs f hf => by
        simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · simp only [s0, ResLPStep.concl_def, List.mem_singleton] at hf; subst hf; exact hf0_bd.1
        · simp only [s1, ResLPStep.concl_def, List.mem_singleton] at hf; subst hf; exact hf1_bd.1
        · simp only [s2, ResLPStep.concl_def, hf_add, List.mem_singleton] at hf; subst hf; simp
        · simp [s3, ResLPStep.concl_def] at hf
      step_clause_len := fun s hs => by
        simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> simp [s0, s1, s2, s3, ResLPStep.concl_def]
      step_coeff_bit := fun s hs f hf => by
        simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · simp only [s0, ResLPStep.concl_def, List.mem_singleton] at hf; subst hf; exact hf0_bd.2
        · simp only [s1, ResLPStep.concl_def, List.mem_singleton] at hf; subst hf; exact hf1_bd.2
        · simp only [s2, ResLPStep.concl_def, hf_add, List.mem_singleton] at hf; subst hf
          exact ⟨by decide, fun _ => by
            simp only [Finsupp.coe_zero, Pi.zero_apply, Int.natAbs_zero]; decide⟩
        · simp [s3, ResLPStep.concl_def] at hf
      step_rule_bit := fun s hs => by
        simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl
        · trivial
        · trivial
        · exact ⟨by decide, by decide, hf0_bd.1, hf1_bd.1,
            hf0_bd.2.1, hf0_bd.2.2, hf1_bd.2.1, hf1_bd.2.2⟩
        · decide }
  obtain ⟨ls, hmp, _, _⟩ := (theorem23_mpPCR_res_equiv_resLP witnessCNF).1 steps hC href
  exact ⟨ls, hmp⟩

/-- Joint non-vacuity witness for **Theorem 24** (`Res(∞)` ↔ `MP-PCR` over `{0, ∞}`) on
`witnessCNF = (x) ∧ (¬x)`, round-tripping forward (`Res(∞) → MP-PCR`) and verifying the
equivalence statement. -/
theorem witness_theorem24 :
    ∃ ls : List (TropIneq (Literal Unit)),
      IsMPPCRefutation false (bool0InftyAxioms Unit ∪ cnfToD witnessCNF) ls ∧
      MPPC0InftyBounded 4 ls := by
  let s0 : ResInftyStep Unit := .init [((), true)]
  let s1 : ResInftyStep Unit := .init [((), false)]
  let s2 : ResInftyStep Unit := .cut [((), true)] []
  let steps : List (ResInftyStep Unit) := [s0, s1, s2]
  have hseq : IsResInftySeq witnessCNF steps := by
    intro i hi
    simp only [steps, List.length_cons, List.length_nil] at hi
    interval_cases i
    · exact ⟨by simp [steps, s0, ResInftyStep.sideCond_def, witnessCNF],
        fun p hp => by simp [steps, s0, ResInftyStep.prems_def] at hp⟩
    · exact ⟨by simp [steps, s1, ResInftyStep.sideCond_def, witnessCNF],
        fun p hp => by simp [steps, s1, ResInftyStep.prems_def] at hp⟩
    · refine ⟨trivial, fun p hp => ?_⟩
      simp only [steps, s2, List.getElem_cons_succ, List.getElem_cons_zero, ResInftyStep.prems_def,
        List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, by simp [steps, s1, ResInftyStep.concl_def, Std.Sat.Literal.negate]⟩
  have href : IsResInftyRefutation witnessCNF steps :=
    ⟨hseq, 2, by simp [steps], rfl⟩
  let hC : ResInftyComplexity steps :=
    { maxClauseLen := 1
      maxTermLen := 1
      step_clause_len := fun s hs => by
        simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl <;> simp [s0, s1, s2, ResInftyStep.concl_def]
      step_term_len := fun s hs t ht => by
        simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · simp only [s0, ResInftyStep.concl_def, List.map_cons, List.map_nil,
            List.mem_singleton] at ht
          subst ht; simp
        · simp only [s1, ResInftyStep.concl_def, List.map_cons, List.map_nil,
            List.mem_singleton] at ht
          subst ht; simp
        · simp [s2, ResInftyStep.concl_def] at ht }
  obtain ⟨ls, hmp, _, hbd⟩ := (theorem24_mpPCR_0Infty_equiv_resInfty witnessCNF).1 steps hC href
  exact ⟨ls, hmp, hbd⟩

/-- Joint non-vacuity witness for **Theorem 25** (`MP-NSR` refutation size lower bound `> 3` for
`x^3 = 1/2`). -/
theorem witness_theorem25 (comb : AlgCombination (Literal Unit))
    (href : IsMPNSRefutation (bvpAxioms 3 (1 / 2)) comb) : 3 < comb.size :=
  theorem25_bvp_size_lower_bound 3 (1 / 2) comb href

/-- Joint non-vacuity witness for **Theorems 26 & 27** (non-derivability in `MP-NS` / `MP-NSR`). -/
theorem witness_theorem26_theorem27 :
    (∀ comb : AlgCombination Unit, comb.UsesFrom (mpnsSystem eq01Axioms) →
      comb.lhs = C (ofRat 1) + C (ofRat 2) → comb.rhs = X () + 1 → False) ∧
    (∀ comb : AlgCombination (Literal Unit), comb.UsesFrom (mpnsSystem (bool01Axioms Unit)) →
      comb.lhs = C (ofRat 1) + X ((), true) ^ 2 → comb.rhs = 1 + 1 → False) :=
  ⟨fun comb hu hl hr =>
      theorem26_eq01_non_derivable (ofRat 2) strictSucc_ofRat_one_one comb hu hl hr,
   fun comb hu hl hr =>
      theorem27_square_non_derivable strictSucc_ofRat_one_one comb hu hl hr⟩

end NonVacuityWitnesses

end Papers.lipics_stacs_2025_8
