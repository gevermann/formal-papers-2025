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

public import Papers.arxiv_2505_22213.KBO

import TauCeti.ModelTheory.Term.Substitution

/-!
# Section 6 Examples 1 and 2 (`main.tex:743-881`)

This module formalizes Examples 1 and 2 of Section 6 of `arXiv:2505.22213` over the constant-weight
KBO structure `kboStruct` (`KBO.lean`):

1. **Example 1 (`main.tex:743-808`)**: partial redundancy `x = a` attached to `g(f(x, b)) ≉ a`
   via `demodulation_admissible`, skipping of `Sup(f(a, b) ≈ b, g(f(x, b)) ≉ a \ x = a)` (condition
   (8) `σ ⊨ x = a`), and the alternative derivation of `g(b) ≉ a` via `g(b) ≈ b`.
2. **Example 2 (`ex:redundant-orientation`, `main.tex:813-881`)**: demodulation step attaching
   `x ≻ y` to `f(g(y), y) ≈ g(h(x, y))`, together with the sharp distinction between separate vs.
   conjunctive side conditions:
   - `example2_separate_conditions_not_skipped`: under Figure 1's separate conditions (3) and (7)
     (`LiteralPaRC` and `RepairedPaRCSep`), the self-superposition on `main.tex:874-878` is NOT
     skipped.
   - `example2_conjunctive_conditions_skipped`: under conjunctive `RepairedPaRC`, every
     right-to-left superposition with `f(g(y), y) ≈ g(h(x, y)) \ (x ≻ y)` IS skipped.

Example 3 (`ex:ground-joinability`) and the non-ground completeness non-vacuity witness are in
`Example3.lean`.

## Main results

- `example1_sup_step`, `example1_demod_admissible`, `example1_sup_skipped`,
  `example1_alternative_derivation`: Example 1 (`main.tex:743-808`).
- `example2_sup_step`, `example2_demod_admissible`, `example2_separate_conditions_not_skipped`,
  `example2_conjunctive_conditions_skipped`: Example 2 (`main.tex:813-881`).
-/

public section

namespace Papers.arxiv_2505_22213

open FirstOrder Language

/-! ### Shared helpers over `langEx` and `kboStruct` -/

/-- Injectivity of the unary constructor `tG`. -/
theorem tG_inj {s t : langEx.Term ℕ} (h : tG s = tG t) : s = t := by
  have h1 := (Term.func.inj h).2.2
  have h2 : arg1 s = arg1 t := eq_of_heq h1
  exact congrFun h2 0

/-- Injectivity of the binary constructor `tF`. -/
theorem tF_inj {s₁ s₂ t₁ t₂ : langEx.Term ℕ} (h : tF s₁ s₂ = tF t₁ t₂) :
    s₁ = t₁ ∧ s₂ = t₂ := by
  have h1 := (Term.func.inj h).2.2
  have h2 : arg2 s₁ s₂ = arg2 t₁ t₂ := eq_of_heq h1
  exact ⟨congrFun h2 0, congrFun h2 1⟩

/-- Injectivity of the binary constructor `tH`. -/
theorem tH_inj {s₁ s₂ t₁ t₂ : langEx.Term ℕ} (h : tH s₁ s₂ = tH t₁ t₂) :
    s₁ = t₁ ∧ s₂ = t₂ := by
  have h1 := (Term.func.inj h).2.2
  have h2 : arg2 s₁ s₂ = arg2 t₁ t₂ := eq_of_heq h1
  exact ⟨congrFun h2 0, congrFun h2 1⟩

/-- Every unit clause over `langEx` selects its sole literal under `maximalSelection kboOrd`. -/
theorem maximalSelection_unit_ex (lit : Literal langEx ℕ) :
    maximalSelection kboOrd {lit} lit := by
  refine ⟨Multiset.mem_singleton_self _, fun _ ↦ gA_ex,
    Multiset.mem_map_of_mem _ (Multiset.mem_singleton_self _), fun L' hL' hgt ↦ ?_⟩
  simp only [Clause.subst_singleton, Multiset.mem_singleton] at hL'
  exact kboOrd.litLt_irrefl _ (hL' ▸ hgt)

/-- Every ground unit clause's sole literal is maximal in that clause under `kboOrd`. -/
theorem isMaximalLit_unit_ex (θ : ℕ → GroundTerm langEx) (lit : Literal langEx ℕ) :
    kboOrd.IsMaximalLit (lit.subst θ) (Clause.subst θ (lit ::ₘ 0)) := by
  refine ⟨Multiset.mem_map_of_mem _ (Multiset.mem_cons_self _ _), fun L' hL' hlt ↦ ?_⟩
  simp only [Clause.subst_cons, Clause.subst_zero, Multiset.mem_cons,
    Multiset.notMem_zero, or_false] at hL'
  exact kboOrd.litLt_irrefl _ (hL' ▸ hlt)

/-- Applying `Subst.id` to any `langEx`-clause leaves it unchanged. -/
theorem clause_subst_id_ex (C : Clause langEx ℕ) :
    Clause.subst (Subst.id (L := langEx) (V := ℕ)) C = C := by
  have hfun : (⇑(Subst.id (L := langEx) (V := ℕ)) : ℕ → langEx.Term ℕ) = Term.var :=
    funext Subst.id_apply
  rw [hfun, Clause.subst_var]

/-- Relabeling any `langEx`-clause by `Equiv.refl ℕ` leaves it unchanged. -/
theorem clause_relabel_refl_ex (C : Clause langEx ℕ) :
    Clause.relabel (Equiv.refl ℕ) C = C := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons lit C ih =>
    rw [Clause.relabel_cons, ih]
    congr 1
    rcases lit with ⟨p, pol⟩
    induction p using Sym2.ind with | _ s t =>
    change (Literal.mkPol pol s t).relabel id = Literal.mkPol pol s t
    rw [Literal.relabel_mkPol, Term.relabel_id, Term.relabel_id]

/-- `⊥` is never modeled in `kboStruct`. -/
theorem not_groundModels_bot_ex (ρ : ℕ → GroundTerm langEx) :
    ¬ kboStruct.GroundModels ρ (⊥ : RedundancyFormula langEx ℕ) := by
  let _ : langEx.Structure (GroundTerm langEx) := kboStruct.struct
  exact Formula.realize_bot.not.mpr not_false

/-- Relabeling `⊥` is never modeled in `kboStruct`. -/
theorem not_groundModels_bot_relabel_ex (π : Equiv.Perm ℕ) (ρ : ℕ → GroundTerm langEx)
    (C : Clause langEx ℕ) :
    ¬ kboStruct.GroundModels ρ ((PartialClause.ofClause C).relabelPerm π).formula := fun h ↦
  not_groundModels_bot_ex _ ((kboStruct.groundModels_relabelEquiv π _ _).mp h)

/-- No variable occurs free in `⊤`. -/
theorem hasFreeVar_top_ex (x : ℕ) : ¬ HasFreeVar x (⊤ : RedundancyFormula langEx ℕ) := by
  intro h
  change HasFreeVar x (BoundedFormula.falsum.imp BoundedFormula.falsum) at h
  exact h.elim id id

/-- `⊥` is trivially admissible for any partial-clause set and clause over `langEx`. -/
theorem isAdmissible_bot_ex (S : Set (PartialClause langEx ℕ)) (C : Clause langEx ℕ) :
    IsAdmissible kboStruct S C ⊥ :=
  fun θ _ hmod ↦ False.elim (kboStruct.not_substModels_bot θ hmod)

/-- `tA_ex` has no free variables. -/
theorem hasFreeVarTerm_tA_ex (x : ℕ) : ¬ HasFreeVarTerm x tA_ex :=
  not_hasFreeVarTerm_tA_ex x

/-- `tB_ex` has no free variables. -/
theorem hasFreeVarTerm_tB_ex (x : ℕ) : ¬ HasFreeVarTerm x tB_ex :=
  not_hasFreeVarTerm_tB_ex x

/-- Free variable characterization for a unit clause `Literal.mkPol pol s t ::ₘ 0`. -/
theorem clauseHasVar_unit_iff (x : ℕ) (pol : Bool) (s t : langEx.Term ℕ) :
    ClauseHasVar x (Literal.mkPol pol s t ::ₘ 0 : Clause langEx ℕ) ↔
      HasFreeVarTerm x s ∨ HasFreeVarTerm x t := by
  constructor
  · rintro ⟨lit, hlit, u, hu, hxu⟩
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hlit; subst hlit
    simp only [Literal.mkPol_terms, Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · exact Or.inl hxu
    · exact Or.inr hxu
  · rintro (hs | ht)
    · exact ⟨Literal.mkPol pol s t, Multiset.mem_cons_self _ _, s, Sym2.mem_mk_left _ _, hs⟩
    · exact ⟨Literal.mkPol pol s t, Multiset.mem_cons_self _ _, t, Sym2.mem_mk_right _ _, ht⟩

/-- When `v` does not occur in `t`, `{v ↦ t}` is an idempotent MGU of `tVar v` and `t`. -/
theorem isIdempotentMGU_single_var {v : ℕ} {t : langEx.Term ℕ} (hno : ¬ HasFreeVarTerm v t) :
    IsIdempotentMGU (Subst.single v t) (tVar v) t := by
  have htsub : t.subst (Subst.single v t) = t := by
    have h1 : t.subst (Subst.single v t) = t.subst (Term.var : ℕ → langEx.Term ℕ) := by
      apply term_subst_eq_of_eq_on_varFinset
      intro z hz
      have hne : z ≠ v := fun h ↦ hno ((hasFreeVarTerm_iff_mem_varFinset v t).mpr (h ▸ hz))
      exact Subst.single_of_ne hne t
    rw [h1, Term.subst_var]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [isUnifier_iff, htsub]
  · intro η hη
    refine ⟨η, ?_⟩
    ext z
    rw [Subst.comp_apply]
    by_cases hzv : z = v
    · subst hzv
      rw [Subst.single_self]
      exact hη.symm
    · rw [Subst.single_of_ne hzv t]; rfl
  · ext z
    rw [Subst.comp_apply]
    by_cases hzv : z = v
    · subst hzv; rw [Subst.single_self, htsub]
    · rw [Subst.single_of_ne hzv t]; exact Subst.single_of_ne hzv t

/-! ### Example 1 (`main.tex:743-808`): partial redundancy `x = a` -/

/-- Example 1 clause 1: `f(a, b) ≈ b`. -/
@[expose] def ex1C1 : Clause langEx ℕ := {Literal.pos (tF tA_ex tB_ex) tB_ex}

/-- Example 1 clause 2: `f(a, y) ≈ g(y)` (`y = 1`). -/
@[expose] def ex1C2 : Clause langEx ℕ := {Literal.pos (tF tA_ex (tVar 1)) (tG (tVar 1))}

/-- Example 1 clause 3: `g(f(x, b)) ≉ a` (`x = 0`). -/
@[expose] def ex1C3 : Clause langEx ℕ := {Literal.neg (tG (tF (tVar 0) tB_ex)) tA_ex}

/-- Example 1 clause 4: `g(g(b)) ≉ a` (derived by `Sup(2, 3)`). -/
@[expose] def ex1C4 : Clause langEx ℕ := {Literal.neg (tG (tG tB_ex)) tA_ex}

/-- Example 1 auxiliary clause `g(b) ≈ b` (derived by `Sup(1, 2)`). -/
@[expose] def ex1C5 : Clause langEx ℕ := {Literal.pos (tG tB_ex) tB_ex}

/-- Example 1 alternative conclusion `g(b) ≉ a` (derived by `Sup(g(b) ≈ b, 4)`). -/
@[expose] def ex1C6 : Clause langEx ℕ := {Literal.neg (tG tB_ex) tA_ex}

/-- Substitution `σ₁ = {x ↦ a, y ↦ b}` unifying `f(a, y)` and `f(x, b)`. -/
def ex1Sigma : Subst langEx ℕ :=
  Subst.ofFinsetFun {0, 1} (fun n ↦ if n = 0 then tA_ex else tB_ex)

private lemma ex1Sigma_mgu :
    IsIdempotentMGU ex1Sigma (tF tA_ex (tVar 1)) (tF (tVar 0) tB_ex) := by
  have h0 : ex1Sigma 0 = tA_ex := by simp [ex1Sigma]
  have h1 : ex1Sigma 1 = tB_ex := by simp [ex1Sigma]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [isUnifier_iff, h0, h1]
  · intro η hη
    have hη' : tF tA_ex (η 1) = tF (η 0) tB_ex := by simpa [isUnifier_iff] using hη
    obtain ⟨hη0, hη1⟩ := tF_inj hη'
    refine ⟨η, ?_⟩
    ext z
    rw [Subst.comp_apply]
    by_cases hz0 : z = 0
    · subst hz0; rw [h0, tA_ex_subst]; exact hη0
    · by_cases hz1 : z = 1
      · subst hz1; rw [h1, tB_ex_subst]; exact hη1.symm
      · have hnot : z ∉ ({0, 1} : Finset ℕ) := by simp [hz0, hz1]
        rw [ex1Sigma, Subst.ofFinsetFun_of_notMem hnot]; rfl
  · ext z
    rw [Subst.comp_apply]
    by_cases hz0 : z = 0
    · subst hz0; rw [h0, tA_ex_subst]
    · by_cases hz1 : z = 1
      · subst hz1; rw [h1, tB_ex_subst]
      · have hnot : z ∉ ({0, 1} : Finset ℕ) := by simp [hz0, hz1]
        rw [ex1Sigma, Subst.ofFinsetFun_of_notMem hnot]
        exact Subst.ofFinsetFun_of_notMem hnot

/-- Example 1 (`main.tex:784-791`): `Sup(ex1C2, ex1C3)` derives `ex1C4 = g(g(b)) ≉ a` in
`RepairedPaRC` (hence also in `RepairedPaRCSep`). -/
theorem example1_sup_step :
    RepairedPaRC kboStruct (maximalSelection kboOrd)
      [PartialClause.ofClause ex1C2, PartialClause.ofClause ex1C3]
      [ex1C2, Clause.relabel (Equiv.refl ℕ) ex1C3] ex1Sigma ex1C4 := by
  have hP3 : (PartialClause.ofClause ex1C3).clause =
      Literal.mkPol false ((ctxG .hole).fill (tF (tVar 0) tB_ex)) tA_ex ::ₘ 0 := by
    simp [ex1C3]
  have hconc : Clause.subst ex1Sigma
      (Literal.mkPol false ((TermContext.relabel (Equiv.refl ℕ) (ctxG .hole)).fill (tG (tVar 1)))
        (tA_ex.relabel (Equiv.refl ℕ)) ::ₘ (0 + Clause.relabel (Equiv.refl ℕ) 0)) = ex1C4 := by
    rw [ctxG_relabel_fill, tA_ex_relabel, clause_relabel_refl_ex]
    simp [ex1C4, ex1Sigma]
  rw [← hconc]
  refine RepairedPaRC.sup (PartialClause.ofClause ex1C2) (PartialClause.ofClause ex1C3)
    (tF tA_ex (tVar 1)) (tG (tVar 1)) 0 false (ctxG .hole) (tF (tVar 0) tB_ex) tA_ex 0
    (Equiv.refl ℕ) ex1Sigma rfl (maximalSelection_unit_ex _)
    hP3 (by rw [hP3]; exact maximalSelection_unit_ex _)
    ?_ ?_ ?_ ⟨fun _ ↦ gA_ex, ?_⟩
  · intro z hz2 hz3
    rw [clause_relabel_refl_ex, PartialClause.clause_ofClause] at hz3
    rw [PartialClause.clause_ofClause] at hz2
    change ClauseHasVar z (Literal.mkPol true (tF tA_ex (tVar 1)) (tG (tVar 1)) ::ₘ 0) at hz2
    change ClauseHasVar z (Literal.mkPol false (tG (tF (tVar 0) tB_ex)) tA_ex ::ₘ 0) at hz3
    rw [clauseHasVar_unit_iff] at hz2 hz3
    simp only [hasFreeVarTerm_tF_iff, hasFreeVarTerm_tG_iff, hasFreeVarTerm_tA_ex,
      hasFreeVarTerm_tB_ex, hasFreeVarTerm_tVar_iff, false_or, or_false, or_self] at hz2 hz3
    omega
  · simpa using ex1Sigma_mgu
  · intro z heq; rw [tF_relabel] at heq; cases heq
  · refine ⟨?_, ?_, fun _ h ↦ by simp at h,
      (fun h ↦ by cases h), not_groundModels_bot_ex _, not_groundModels_bot_relabel_ex _ _ _⟩
    · simp only [kboStruct_ord, tF_subst_ground, tG_subst_ground, tA_ex_subst_ground,
        tVar_subst_ground]
      have h1 : (ex1Sigma 1).subst (fun _ ↦ gA_ex) = gB_ex := by simp [ex1Sigma]
      rw [h1]; exact kboOrd_gt_of_weight_lt (by simp)
    · simp only [kboStruct_ord, ctxG_relabel_fill, tF_relabel, tVar_relabel, tB_ex_relabel,
        tA_ex_relabel, Equiv.refl_apply, tG_subst_ground, tF_subst_ground, tA_ex_subst_ground,
        tB_ex_subst_ground, tVar_subst_ground]
      have h0 : (ex1Sigma 0).subst (fun _ ↦ gA_ex) = gA_ex := by simp [ex1Sigma]
      rw [h0]; exact kboOrd_gt_of_weight_lt (by simp)

/-- Example 1 (`main.tex:793-797`): the simplified redundancy formula `x = a` is admissible for
`S₁ = {ex1C1, ex1C2, ex1C3, ex1C4}` and `ex1C3 = g(f(x, b)) ≉ a`. -/
theorem example1_demod_admissible :
    let S₁ : Set (PartialClause langEx ℕ) :=
      {PartialClause.ofClause ex1C1, PartialClause.ofClause ex1C2,
       PartialClause.ofClause ex1C3, PartialClause.ofClause ex1C4}
    IsAdmissible kboStruct S₁ ex1C3 (eqFormula (tVar 0) tA_ex) := by
  intro S₁
  have hconc_eq :
      Clause.subst ex1Sigma (Literal.mkPol false ((ctxG .hole).fill (tG (tVar 1))) tA_ex ::ₘ 0) =
        ex1C4 := by
    simp [ex1C4, ex1Sigma]
  have hadm_raw := demodulation_admissible_of_occurs kboStruct S₁
    (tF tA_ex (tVar 1)) (tG (tVar 1)) false (ctxG .hole) (tF (tVar 0) tB_ex) tA_ex 0
    ex1Sigma [1] ex1Sigma_mgu.1
    ⟨PartialClause.ofClause ex1C2, by simp [S₁], rfl⟩
    ⟨PartialClause.ofClause ex1C4, by simp [S₁], hconc_eq.symm⟩
    (by
      intro y hy hvar
      simp only [List.mem_singleton] at hy; subst hy
      rw [ctxG_hole_fill, clauseHasVar_unit_iff] at hvar
      simp only [hasFreeVarTerm_tG_iff, hasFreeVarTerm_tF_iff, hasFreeVarTerm_tA_ex,
        hasFreeVarTerm_tB_ex, hasFreeVarTerm_tVar_iff, or_false] at hvar
      omega)
    (by
      intro y hy _
      simp only [hasFreeVarTerm_tF_iff, hasFreeVarTerm_tG_iff, hasFreeVarTerm_tA_ex,
        hasFreeVarTerm_tVar_iff, false_or, or_self] at hy
      simp [hy])
  refine IsAdmissible.of_groundImp (by simpa [ex1C3] using hadm_raw) ?_
  intro ρ hρ
  rw [kboStruct.groundModels_eqFormula] at hρ
  have hρ0 : ρ 0 = gA_ex := by simpa using hρ
  rw [groundModels_demodulationFormula]
  refine ⟨Function.update ρ 1 gB_ex, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hne : z ≠ 1 := by simpa using hz
    exact Function.update_of_ne hne gB_ex ρ
  · simp [hρ0]
  · simp only [kboStruct_ord, tF_subst_ground, tG_subst_ground, tA_ex_subst_ground,
      tVar_subst_ground, Function.update_self]
    exact kboOrd_gt_of_weight_lt (by simp)
  · refine ⟨Literal.neg (tG (tF (tVar 0) tB_ex)) tA_ex, Multiset.mem_singleton_self _,
      tG (tF (tVar 0) tB_ex), Sym2.mem_mk_left _ _, ?_⟩
    simp only [kboStruct_ord, tG_subst_ground, tF_subst_ground, tA_ex_subst_ground,
      tB_ex_subst_ground, tVar_subst_ground, Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), hρ0]
    exact kboOrd_gt_of_weight_lt (by simp)

/-- Partial clause `g(f(x, b)) ≉ a \ (x = a)` in Example 1's stage `S₂`. -/
@[expose] def ex1P3Red : PartialClause langEx ℕ where
  clause := ex1C3
  formula := eqFormula (tVar 0) tA_ex
  freeVars_subset z hz := by
    rw [RedundancyStructure.hasFreeVar_eqFormula] at hz
    rcases hz with h1 | h2
    · rw [hasFreeVarTerm_tVar_iff] at h1; subst h1
      refine ⟨Literal.neg (tG (tF (tVar 0) tB_ex)) tA_ex, Multiset.mem_singleton_self _,
        tG (tF (tVar 0) tB_ex), Sym2.mem_mk_left _ _, ?_⟩
      simp [hasFreeVarTerm_tG_iff, hasFreeVarTerm_tF_iff, hasFreeVarTerm_tVar_iff]
    · exact False.elim (hasFreeVarTerm_tA_ex z h2)

/-- Example 1 (`main.tex:799-807`): for any permutation `π` and unifier `σ` of `f(a, b)` with
`f(x, b)π`, condition (8) (`σ ⊭ (x = a)π`) is violated, so the superposition `Sup(1, 3)` into
`ex1P3Red` is skipped in both `LiteralPaRC` and `RepairedPaRC`. -/
theorem example1_sup_skipped (π : Equiv.Perm ℕ) (σ : Subst langEx ℕ)
    (hunif : IsUnifier σ (tF tA_ex tB_ex) ((tF (tVar 0) tB_ex).relabel π)) :
    kboStruct.SubstModels σ (ex1P3Red.relabelPerm π).formula := by
  have h1 : tF tA_ex tB_ex = tF (σ (π 0)) tB_ex := by simpa [isUnifier_iff] using hunif
  have hσ : σ (π 0) = tA_ex := (tF_inj h1).1.symm
  rw [kboStruct.substModels_iff_groundModels]
  intro ρ
  rw [PartialClause.formula_relabelPerm, kboStruct.groundModels_relabelEquiv]
  rw [show ex1P3Red.formula = eqFormula (tVar 0) tA_ex from rfl, kboStruct.groundModels_eqFormula]
  simp [hσ]

/-- Example 1 (`main.tex:807`): `g(b) ≉ a` is still derivable via `Sup(1, 2) → g(b) ≈ b` followed
by `Sup(g(b) ≈ b, 4) → g(b) ≉ a`. -/
theorem example1_alternative_derivation :
    RepairedPaRC kboStruct (maximalSelection kboOrd)
      [PartialClause.ofClause ex1C1, PartialClause.ofClause ex1C2]
      [ex1C1, Clause.relabel (Equiv.refl ℕ) ex1C2] (Subst.single 1 tB_ex) ex1C5 ∧
    RepairedPaRC kboStruct (maximalSelection kboOrd)
      [PartialClause.ofClause ex1C5, PartialClause.ofClause ex1C4]
      [ex1C5, Clause.relabel (Equiv.refl ℕ) ex1C4] Subst.id ex1C6 := by
  constructor
  · have hconc : Clause.subst (Subst.single 1 tB_ex)
        (Literal.mkPol true ((TermContext.relabel (Equiv.refl ℕ) .hole).fill tB_ex)
          ((tG (tVar 1)).relabel (Equiv.refl ℕ)) ::ₘ (0 + Clause.relabel (Equiv.refl ℕ) 0)) =
        ex1C5 := by
      rw [clause_relabel_refl_ex]
      simp [ex1C5, Literal.pos_comm]
    rw [← hconc]
    refine RepairedPaRC.sup (PartialClause.ofClause ex1C1) (PartialClause.ofClause ex1C2)
      (tF tA_ex tB_ex) tB_ex 0 true .hole (tF tA_ex (tVar 1)) (tG (tVar 1)) 0 (Equiv.refl ℕ)
      (Subst.single 1 tB_ex) rfl (maximalSelection_unit_ex _) rfl (maximalSelection_unit_ex _)
      ?_ ?_ ?_ ⟨fun _ ↦ gA_ex, ?_⟩
    · intro z hz _
      rw [PartialClause.clause_ofClause] at hz
      change ClauseHasVar z (Literal.mkPol true (tF tA_ex tB_ex) tB_ex ::ₘ 0) at hz
      rw [clauseHasVar_unit_iff] at hz
      simp [hasFreeVarTerm_tF_iff] at hz
    · have hmgu := isIdempotentMGU_single_var (v := 1) (t := tB_ex) (hasFreeVarTerm_tB_ex 1)
      refine ⟨⟨?_, ?_⟩, hmgu.2⟩
      · simp [isUnifier_iff]
      · intro η hη
        have hη' : tF tA_ex tB_ex = tF tA_ex (η 1) := by simpa [isUnifier_iff] using hη
        exact hmgu.1.2 η (by simpa [isUnifier_iff] using (tF_inj hη').2.symm)
    · intro z heq; rw [tF_relabel] at heq; cases heq
    · refine ⟨?_, ?_, fun _ h ↦ by simp at h,
        fun _ ↦ by
          rw [kboStruct_ord, clause_relabel_refl_ex]
          exact isMaximalLit_unit_ex _ _,
        not_groundModels_bot_ex _, not_groundModels_bot_relabel_ex _ _ _⟩
      · simp only [kboStruct_ord, tF_subst_ground, tA_ex_subst_ground, tB_ex_subst_ground]
        exact kboOrd_gt_of_weight_lt (by simp)
      · simp only [kboStruct_ord, TermContext.relabel_hole, TermContext.fill_hole, tF_relabel,
          tG_relabel, tA_ex_relabel, tVar_relabel, Equiv.refl_apply, tF_subst_ground,
          tG_subst_ground, tA_ex_subst_ground, tVar_subst_ground, Subst.single_self,
          tB_ex_subst_ground]
        exact kboOrd_gt_of_weight_lt (by simp)
  · have hP4 : (PartialClause.ofClause ex1C4).clause =
        Literal.mkPol false ((ctxG .hole).fill (tG tB_ex)) tA_ex ::ₘ 0 := by
      simp [ex1C4]
    have hconc : Clause.subst (Subst.id (L := langEx) (V := ℕ))
        (Literal.mkPol false ((TermContext.relabel (Equiv.refl ℕ) (ctxG .hole)).fill tB_ex)
          (tA_ex.relabel (Equiv.refl ℕ)) ::ₘ (0 + Clause.relabel (Equiv.refl ℕ) 0)) = ex1C6 := by
      rw [clause_subst_id_ex, ctxG_relabel_fill, tA_ex_relabel, clause_relabel_refl_ex]
      rfl
    rw [← hconc]
    refine RepairedPaRC.sup (PartialClause.ofClause ex1C5) (PartialClause.ofClause ex1C4)
      (tG tB_ex) tB_ex 0 false (ctxG .hole) (tG tB_ex) tA_ex 0 (Equiv.refl ℕ) Subst.id
      rfl (maximalSelection_unit_ex _) hP4 (by rw [hP4]; exact maximalSelection_unit_ex _)
      ?_ ?_ ?_ ⟨fun _ ↦ gA_ex, ?_⟩
    · intro z hz _
      rw [PartialClause.clause_ofClause] at hz
      change ClauseHasVar z (Literal.mkPol true (tG tB_ex) tB_ex ::ₘ 0) at hz
      rw [clauseHasVar_unit_iff] at hz
      simp [hasFreeVarTerm_tG_iff] at hz
    · rw [tG_relabel, tB_ex_relabel]
      exact ⟨⟨rfl, fun η _ ↦ ⟨η, Subst.id_comp η⟩⟩, Subst.id_comp Subst.id⟩
    · intro z heq; rw [tG_relabel] at heq; cases heq
    · refine ⟨?_, ?_, fun _ h ↦ by simp at h,
        (fun h ↦ by cases h), not_groundModels_bot_ex _, not_groundModels_bot_relabel_ex _ _ _⟩
      · simp only [kboStruct_ord, tG_subst_ground, tB_ex_subst_ground]
        exact kboOrd_gt_of_weight_lt (by simp)
      · simp only [kboStruct_ord, ctxG_relabel_fill, tG_relabel, tB_ex_relabel, tA_ex_relabel,
          tG_subst_ground, tA_ex_subst_ground, tB_ex_subst_ground]
        exact kboOrd_gt_of_weight_lt (by simp)

/-! ### Example 2 (`ex:redundant-orientation`, `main.tex:813-881`): redundant orientation -/

/-- Example 2 clause 1: `h(z, u) ≈ h(u, z)` (`z = 2, u = 3`). -/
@[expose] def ex2C1 : Clause langEx ℕ :=
  {Literal.pos (tH (tVar 2) (tVar 3)) (tH (tVar 3) (tVar 2))}

/-- Example 2 clause 2: `f(g(y), y) ≈ g(h(x, y))` (`x = 0, y = 1`). -/
@[expose] def ex2C2 : Clause langEx ℕ :=
  {Literal.pos (tF (tG (tVar 1)) (tVar 1)) (tG (tH (tVar 0) (tVar 1)))}

/-- Example 2 clause 3: `f(g(y), y) ≈ g(h(y, x))` (derived by `Sup(1, 2)`). -/
@[expose] def ex2C3 : Clause langEx ℕ :=
  {Literal.pos (tF (tG (tVar 1)) (tVar 1)) (tG (tH (tVar 1) (tVar 0)))}

/-- Substitution `σ₂ = {z ↦ x, u ↦ y}` unifying `h(z, u)` and `h(x, y)`. -/
def ex2Sigma : Subst langEx ℕ :=
  Subst.ofFinsetFun {2, 3} (fun n ↦ if n = 2 then tVar 0 else tVar 1)

private lemma ex2Sigma_mgu :
    IsIdempotentMGU ex2Sigma (tH (tVar 2) (tVar 3)) (tH (tVar 0) (tVar 1)) := by
  have h2 : ex2Sigma 2 = tVar 0 := by simp [ex2Sigma]
  have h3 : ex2Sigma 3 = tVar 1 := by simp [ex2Sigma]
  have h0 : ex2Sigma 0 = tVar 0 := by simp [ex2Sigma, tVar_eq_var]
  have h1 : ex2Sigma 1 = tVar 1 := by simp [ex2Sigma, tVar_eq_var]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [isUnifier_iff, h0, h1, h2, h3]
  · intro η hη
    have hη' : tH (η 2) (η 3) = tH (η 0) (η 1) := by simpa [isUnifier_iff] using hη
    obtain ⟨hη2, hη3⟩ := tH_inj hη'
    refine ⟨η, ?_⟩
    ext z
    rw [Subst.comp_apply]
    by_cases hz2 : z = 2
    · subst hz2; rw [h2, tVar_subst]; exact hη2.symm
    · by_cases hz3 : z = 3
      · subst hz3; rw [h3, tVar_subst]; exact hη3.symm
      · have hnot : z ∉ ({2, 3} : Finset ℕ) := by simp [hz2, hz3]
        rw [ex2Sigma, Subst.ofFinsetFun_of_notMem hnot]; rfl
  · ext z
    rw [Subst.comp_apply]
    by_cases hz2 : z = 2
    · subst hz2; rw [h2, tVar_subst, h0]
    · by_cases hz3 : z = 3
      · subst hz3; rw [h3, tVar_subst, h1]
      · have hnot : z ∉ ({2, 3} : Finset ℕ) := by simp [hz2, hz3]
        rw [ex2Sigma, Subst.ofFinsetFun_of_notMem hnot]
        exact Subst.ofFinsetFun_of_notMem hnot

/-- Example 2 (`main.tex:853-859`): `Sup(ex2C1, ex2C2)` derives `ex2C3` in `RepairedPaRC`. -/
theorem example2_sup_step :
    RepairedPaRC kboStruct (maximalSelection kboOrd)
      [PartialClause.ofClause ex2C1, PartialClause.ofClause ex2C2]
      [ex2C1, Clause.relabel (Equiv.refl ℕ) ex2C2] ex2Sigma ex2C3 := by
  have hP2 : (PartialClause.ofClause ex2C2).clause =
      Literal.mkPol true ((ctxG .hole).fill (tH (tVar 0) (tVar 1)))
        (tF (tG (tVar 1)) (tVar 1)) ::ₘ 0 := by
    simp [ex2C2, Literal.pos_comm]
  have hconc : Clause.subst ex2Sigma
      (Literal.mkPol true
        ((TermContext.relabel (Equiv.refl ℕ) (ctxG .hole)).fill (tH (tVar 3) (tVar 2)))
        ((tF (tG (tVar 1)) (tVar 1)).relabel (Equiv.refl ℕ)) ::ₘ
        (0 + Clause.relabel (Equiv.refl ℕ) 0)) = ex2C3 := by
    rw [ctxG_relabel_fill, clause_relabel_refl_ex]
    have h1 : ex2Sigma 1 = tVar 1 := by simp [ex2Sigma, tVar_eq_var]
    have h2 : ex2Sigma 2 = tVar 0 := by simp [ex2Sigma]
    have h3 : ex2Sigma 3 = tVar 1 := by simp [ex2Sigma]
    simp [h1, h2, h3, ex2C3, Literal.pos_comm]
  rw [← hconc]
  refine RepairedPaRC.sup (PartialClause.ofClause ex2C1) (PartialClause.ofClause ex2C2)
    (tH (tVar 2) (tVar 3)) (tH (tVar 3) (tVar 2)) 0 true (ctxG .hole) (tH (tVar 0) (tVar 1))
    (tF (tG (tVar 1)) (tVar 1)) 0 (Equiv.refl ℕ) ex2Sigma rfl (maximalSelection_unit_ex _)
    hP2 (by rw [hP2]; exact maximalSelection_unit_ex _) ?_ ?_ ?_
    ⟨fun n ↦ if n = 0 then gG gA_ex else gA_ex, ?_⟩
  · intro z hz1 hz2
    rw [clause_relabel_refl_ex, PartialClause.clause_ofClause] at hz2
    rw [PartialClause.clause_ofClause] at hz1
    change ClauseHasVar z (Literal.mkPol true (tH (tVar 2) (tVar 3)) (tH (tVar 3) (tVar 2)) ::ₘ 0)
      at hz1
    change ClauseHasVar z
      (Literal.mkPol true (tF (tG (tVar 1)) (tVar 1)) (tG (tH (tVar 0) (tVar 1))) ::ₘ 0) at hz2
    rw [clauseHasVar_unit_iff] at hz1 hz2
    simp only [hasFreeVarTerm_tH_iff, hasFreeVarTerm_tF_iff, hasFreeVarTerm_tG_iff,
      hasFreeVarTerm_tVar_iff] at hz1 hz2
    omega
  · simpa using ex2Sigma_mgu
  · intro z heq; rw [tH_relabel] at heq; cases heq
  · refine ⟨?_, ?_, fun _ h ↦ by simp at h,
      fun _ ↦ by
        rw [kboStruct_ord, clause_relabel_refl_ex]
        exact isMaximalLit_unit_ex _ _,
      not_groundModels_bot_ex _, not_groundModels_bot_relabel_ex _ _ _⟩
    · simp only [kboStruct_ord, tH_subst_ground, tVar_subst_ground, ex2Sigma,
        Subst.ofFinsetFun_of_mem (by decide : (2 : ℕ) ∈ ({2, 3} : Finset ℕ)),
        Subst.ofFinsetFun_of_mem (by decide : (3 : ℕ) ∈ ({2, 3} : Finset ℕ)),
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
      exact (kboOrd_gt_gH_swap (gG gA_ex) gA_ex).mpr (kboOrd_gt_of_weight_lt (by simp))
    · simp only [kboStruct_ord, ctxG_relabel_fill, tH_relabel, tF_relabel, tG_relabel,
        tVar_relabel, Equiv.refl_apply, tG_subst_ground, tH_subst_ground, tF_subst_ground,
        tVar_subst_ground, ex2Sigma,
        Subst.ofFinsetFun_of_notMem (by decide : (0 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Subst.ofFinsetFun_of_notMem (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ))]
      exact kboOrd_gt_of_weight_lt (by simp)

/-- Example 2 (`main.tex:861-865`): `x ≻ y` is admissible for `S₁ = {ex2C1, ex2C2, ex2C3}` and
`ex2C2 = f(g(y), y) ≈ g(h(x, y))`. -/
theorem example2_demod_admissible :
    let S₁ : Set (PartialClause langEx ℕ) :=
      {PartialClause.ofClause ex2C1, PartialClause.ofClause ex2C2, PartialClause.ofClause ex2C3}
    IsAdmissible kboStruct S₁ ex2C2 (kboStruct.gtFormula (tVar 0) (tVar 1)) := by
  intro S₁
  have hC2_eq : ex2C2 =
      Literal.mkPol true ((ctxG .hole).fill (tH (tVar 0) (tVar 1)))
        (tF (tG (tVar 1)) (tVar 1)) ::ₘ 0 := by
    simp [ex2C2, Literal.pos_comm]
  have hconc_eq :
      Clause.subst ex2Sigma
        (Literal.mkPol true ((ctxG .hole).fill (tH (tVar 3) (tVar 2)))
          (tF (tG (tVar 1)) (tVar 1)) ::ₘ 0) = ex2C3 := by
    have h1 : ex2Sigma 1 = tVar 1 := by simp [ex2Sigma, tVar_eq_var]
    have h2 : ex2Sigma 2 = tVar 0 := by simp [ex2Sigma]
    have h3 : ex2Sigma 3 = tVar 1 := by simp [ex2Sigma]
    simp [h1, h2, h3, ex2C3, Literal.pos_comm]
  have hadm_raw := demodulation_admissible_of_occurs kboStruct S₁
    (tH (tVar 2) (tVar 3)) (tH (tVar 3) (tVar 2)) true (ctxG .hole) (tH (tVar 0) (tVar 1))
    (tF (tG (tVar 1)) (tVar 1)) 0 ex2Sigma [2, 3] ex2Sigma_mgu.1
    ⟨PartialClause.ofClause ex2C1, by simp [S₁], rfl⟩
    ⟨PartialClause.ofClause ex2C3, by simp [S₁], hconc_eq.symm⟩
    (by
      intro y hy hvar
      rw [ctxG_hole_fill, clauseHasVar_unit_iff] at hvar
      simp only [hasFreeVarTerm_tG_iff, hasFreeVarTerm_tH_iff, hasFreeVarTerm_tF_iff,
        hasFreeVarTerm_tVar_iff] at hvar
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      omega)
    (by
      intro y hy _
      simp only [hasFreeVarTerm_tH_iff, hasFreeVarTerm_tVar_iff] at hy
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)
  refine IsAdmissible.of_groundImp (by rw [hC2_eq]; exact hadm_raw) ?_
  intro ρ hρ
  rw [kboStruct.groundModels_gtFormula] at hρ
  have hgt_01 : kboOrd.gt (ρ 0) (ρ 1) := by simpa using hρ
  rw [groundModels_demodulationFormula]
  let ρ' : ℕ → GroundTerm langEx :=
    fun n ↦ if n = 2 then ρ 0 else if n = 3 then ρ 1 else ρ n
  refine ⟨ρ', ?_, ?_, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
    simp [ρ', hz.1, hz.2]
  · simp [ρ']
  · simp only [kboStruct_ord, tH_subst_ground, tVar_subst_ground, ρ', ↓reduceIte,
      show (3 : ℕ) ≠ 2 by decide]
    exact (kboOrd_gt_gH_swap (ρ 0) (ρ 1)).mpr hgt_01
  · refine ⟨Literal.mkPol true ((ctxG .hole).fill (tH (tVar 0) (tVar 1)))
        (tF (tG (tVar 1)) (tVar 1)), Multiset.mem_cons_self _ _,
      tG (tH (tVar 0) (tVar 1)), by simp, ?_⟩
    simp only [kboStruct_ord, tG_subst_ground, tH_subst_ground, tVar_subst_ground, ρ',
      show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 3 by decide,
      show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    exact kboOrd_gt_of_weight_lt (by simp)

/-- Partial clause `f(g(y), y) ≈ g(h(x, y)) \ (x ≻ y)` in Example 2's stage `S₂`. -/
@[expose] def ex2P2Red : PartialClause langEx ℕ where
  clause := ex2C2
  formula := kboStruct.gtFormula (tVar 0) (tVar 1)
  freeVars_subset z hz := by
    rw [kboStruct.hasFreeVar_gtFormula] at hz
    change ClauseHasVar z
      (Literal.mkPol true (tF (tG (tVar 1)) (tVar 1)) (tG (tH (tVar 0) (tVar 1))) ::ₘ 0)
    rw [clauseHasVar_unit_iff]
    simp only [hasFreeVarTerm_tF_iff, hasFreeVarTerm_tG_iff, hasFreeVarTerm_tH_iff,
      hasFreeVarTerm_tVar_iff] at hz ⊢
    tauto

/-- Example 2 discrepancy (`main.tex:868-878`): under Figure 1's SEPARATE side conditions (3)
`σ ⊭ r ⪰ l` and (7) `σ ⊭ R₁` (`LiteralPaRC` and `RepairedPaRCSep`), the self-superposition of
`ex2P2Red` into itself (`main.tex:874-878`) with unifier `σ = {y₂ ↦ h(x₁, y₁)}` is NOT skipped
(witnesses `{x₁ ↦ g(a), y₁ ↦ a}` for condition (3) and `{x₁ ↦ a, y₁ ↦ a}` for condition (7)). -/
theorem example2_separate_conditions_not_skipped :
    let π : Equiv.Perm ℕ := Equiv.swap 0 2 * Equiv.swap 1 3
    let σ : Subst langEx ℕ := Subst.single 3 (tH (tVar 0) (tVar 1))
    let conc : Clause langEx ℕ :=
      {Literal.pos (tF (tF (tG (tVar 1)) (tVar 1)) (tH (tVar 0) (tVar 1)))
        (tG (tH (tVar 2) (tH (tVar 0) (tVar 1))))}
    LiteralPaRC kboStruct (maximalSelection kboOrd)
      [ex2P2Red, ex2P2Red] [ex2P2Red.clause, Clause.relabel π ex2P2Red.clause] σ conc ∧
    RepairedPaRCSep kboStruct (maximalSelection kboOrd)
      [ex2P2Red, ex2P2Red] [ex2P2Red.clause, Clause.relabel π ex2P2Red.clause] σ conc := by
  intro π σ conc
  have hπ0 : π 0 = 2 := by simp [π, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have hπ1 : π 1 = 3 := by simp [π, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have hP1 : ex2P2Red.clause =
      Literal.pos (tG (tH (tVar 0) (tVar 1))) (tF (tG (tVar 1)) (tVar 1)) ::ₘ 0 := by
    simp [ex2P2Red, ex2C2, Literal.pos_comm]
  have hP2 : ex2P2Red.clause =
      Literal.mkPol true ((ctxFL .hole (tVar 1)).fill (tG (tVar 1)))
        (tG (tH (tVar 0) (tVar 1))) ::ₘ 0 := by
    simp [ex2P2Red, ex2C2]
  have hrel_ctx : ∀ s : langEx.Term ℕ,
      (TermContext.relabel π (ctxFL .hole (tVar 1))).fill s = tF s (tVar 3) := by
    intro s
    rw [ctxFL_relabel_fill, tVar_relabel, hπ1]
  have hconc : Clause.subst σ
      (Literal.mkPol true
        ((TermContext.relabel π (ctxFL .hole (tVar 1))).fill (tF (tG (tVar 1)) (tVar 1)))
        ((tG (tH (tVar 0) (tVar 1))).relabel π) ::ₘ (0 + Clause.relabel π 0)) = conc := by
    rw [hrel_ctx]
    simp [conc, σ, hπ0, hπ1, tVar_eq_var]
  have hdisj : ∀ z, ClauseHasVar z ex2P2Red.clause →
      ¬ ClauseHasVar z (Clause.relabel π ex2P2Red.clause) := by
    intro z hz1 hz2
    have hrel_eq : Clause.relabel π ex2P2Red.clause =
        Literal.mkPol true (tF (tG (tVar 3)) (tVar 3)) (tG (tH (tVar 2) (tVar 3))) ::ₘ 0 := by
      simp [ex2P2Red, ex2C2, hπ0, hπ1]
    change ClauseHasVar z
      (Literal.mkPol true (tF (tG (tVar 1)) (tVar 1)) (tG (tH (tVar 0) (tVar 1))) ::ₘ 0) at hz1
    rw [hrel_eq] at hz2
    rw [clauseHasVar_unit_iff] at hz1 hz2
    simp only [hasFreeVarTerm_tF_iff, hasFreeVarTerm_tG_iff, hasFreeVarTerm_tH_iff,
      hasFreeVarTerm_tVar_iff] at hz1 hz2
    omega
  have hmgu : IsIdempotentMGU σ (tG (tH (tVar 0) (tVar 1))) ((tG (tVar 1)).relabel π) := by
    have hno3 : ¬ HasFreeVarTerm 3 (tH (tVar 0) (tVar 1)) := by
      simp [hasFreeVarTerm_tH_iff, hasFreeVarTerm_tVar_iff]
    have hbase := isIdempotentMGU_single_var (v := 3) (t := tH (tVar 0) (tVar 1)) hno3
    refine ⟨⟨?_, ?_⟩, hbase.2⟩
    · simp [isUnifier_iff, σ, hπ1, tVar_eq_var]
    · intro η hη
      have hη' : (tH (tVar 0) (tVar 1)).subst η = η 3 := by
        have hg : tG ((tH (tVar 0) (tVar 1)).subst η) = tG (η 3) := by
          simpa [isUnifier_iff, hπ1] using hη
        exact tG_inj hg
      exact hbase.1.2 η (by simpa [isUnifier_iff] using hη'.symm)
  have hnonvar : ∀ z, (tG (tVar 1)).relabel π ≠ Term.var z := by
    intro z heq; rw [tG_relabel] at heq; cases heq
  have hc3 : ¬ kboStruct.SubstModels σ
      (kboStruct.geFormula (tF (tG (tVar 1)) (tVar 1)) (tG (tH (tVar 0) (tVar 1)))) := by
    rw [kboStruct.substModels_iff_groundModels]
    intro hall
    have h := (kboStruct.groundModels_geFormula _ _ _).mp
      (hall (fun n ↦ if n = 0 then gG gA_ex else gA_ex))
    have hgt : kboOrd.gt
        ((tG (tH (tVar 0) (tVar 1))).subst (fun x ↦ (σ x).subst
          (fun n ↦ if n = 0 then gG gA_ex else gA_ex)))
        ((tF (tG (tVar 1)) (tVar 1)).subst (fun x ↦ (σ x).subst
          (fun n ↦ if n = 0 then gG gA_ex else gA_ex))) := by
      simp only [tG_subst_ground, tH_subst_ground, tF_subst_ground, tVar_subst_ground, σ,
        Subst.single_of_ne (by decide : (0 : ℕ) ≠ 3),
        Subst.single_of_ne (by decide : (1 : ℕ) ≠ 3)]
      exact kboOrd_gt_of_weight_lt (by simp)
    exact kboOrd.not_ge_iff_gt.mpr hgt h
  have hc4 : ¬ kboStruct.SubstModels σ
      (kboStruct.geFormula ((tG (tH (tVar 0) (tVar 1))).relabel π)
        ((TermContext.relabel π (ctxFL .hole (tVar 1))).fill ((tG (tVar 1)).relabel π))) := by
    rw [kboStruct.substModels_iff_groundModels]
    intro hall
    have h := (kboStruct.groundModels_geFormula _ _ _).mp (hall (fun _ ↦ gA_ex))
    rw [hrel_ctx] at h
    have hgt : kboOrd.gt
        ((tF ((tG (tVar 1)).relabel π) (tVar 3)).subst (fun x ↦ (σ x).subst (fun _ ↦ gA_ex)))
        (((tG (tH (tVar 0) (tVar 1))).relabel π).subst (fun x ↦ (σ x).subst (fun _ ↦ gA_ex))) := by
      simp only [tF_subst_ground, tG_relabel, tH_relabel, tG_subst_ground, tH_subst_ground,
        tVar_relabel, hπ0, hπ1, tVar_subst_ground, σ, Subst.single_self,
        Subst.single_of_ne (by decide : (2 : ℕ) ≠ 3)]
      exact kboOrd_gt_of_weight_lt (by simp)
    exact kboOrd.not_ge_iff_gt.mpr hgt h
  have hc7 : ¬ kboStruct.SubstModels σ ex2P2Red.formula := by
    rw [kboStruct.substModels_iff_groundModels]
    intro hall
    have h := (kboStruct.groundModels_gtFormula _ _ _).mp (hall (fun _ ↦ gA_ex))
    simp only [kboStruct_ord, tVar_subst_ground, σ,
      Subst.single_of_ne (by decide : (0 : ℕ) ≠ 3),
      Subst.single_of_ne (by decide : (1 : ℕ) ≠ 3)] at h
    exact kboOrd.irrefl gA_ex h
  have hc8 : ¬ kboStruct.SubstModels σ (ex2P2Red.relabelPerm π).formula := by
    rw [kboStruct.substModels_iff_groundModels]
    intro hall
    have h := (kboStruct.groundModels_relabelEquiv π _ _).mp (hall (fun _ ↦ gA_ex))
    rw [show ex2P2Red.formula = kboStruct.gtFormula (tVar 0) (tVar 1) from rfl,
      kboStruct.groundModels_gtFormula] at h
    simp only [kboStruct_ord, tVar_subst_ground, Function.comp_apply, hπ0, hπ1, σ,
      Subst.single_self, Subst.single_of_ne (by decide : (2 : ℕ) ≠ 3), tH_subst_ground] at h
    exact kboOrd.asymm (kboOrd_gt_of_weight_lt (by simp)) h
  rw [← hconc]
  constructor
  · exact LiteralPaRC.sup ex2P2Red ex2P2Red (tG (tH (tVar 0) (tVar 1)))
      (tF (tG (tVar 1)) (tVar 1)) 0 true (ctxFL .hole (tVar 1)) (tG (tVar 1))
      (tG (tH (tVar 0) (tVar 1))) 0 π σ hP1 (by rw [hP1]; exact maximalSelection_unit_ex _)
      hP2 (by rw [hP2]; exact maximalSelection_unit_ex _) hdisj hmgu hnonvar hc3 hc4
      (by
        rw [kboStruct.substModels_iff_groundModels]; intro hall
        obtain ⟨lit, hlit, _⟩ :=
          (kboStruct.groundModels_clauseGeFormula _ _ _).mp (hall (fun _ ↦ gA_ex))
        exact Multiset.notMem_zero lit hlit)
      (fun _ ↦ by
        rw [kboStruct.substModels_iff_groundModels]; intro hall
        obtain ⟨lit, hlit, _⟩ :=
          (kboStruct.groundModels_clauseGeFormula _ _ _).mp (hall (fun _ ↦ gA_ex))
        simp at hlit)
      hc7 hc8
  · exact RepairedPaRCSep.sup ex2P2Red ex2P2Red (tG (tH (tVar 0) (tVar 1)))
      (tF (tG (tVar 1)) (tVar 1)) 0 true (ctxFL .hole (tVar 1)) (tG (tVar 1))
      (tG (tH (tVar 0) (tVar 1))) 0 π σ hP1 (by rw [hP1]; exact maximalSelection_unit_ex _)
      hP2 (by rw [hP2]; exact maximalSelection_unit_ex _) hdisj hmgu hnonvar hc3 hc4
      ⟨fun _ ↦ gA_ex, fun _ h ↦ by simp at h⟩
      (fun _ ↦ ⟨fun _ ↦ gA_ex, by
        rw [kboStruct_ord, show Clause.relabel π (0 : Clause langEx ℕ) = 0 from rfl]
        exact isMaximalLit_unit_ex _ _⟩)
      hc7 hc8

/-- Example 2 under conjunctive `RepairedPaRC` (`main.tex:867-878`): EVERY right-to-left
superposition using `ex2P2Red` (as left premise OR as right premise, for any partner clause,
context, permutation, and unifier) IS skipped, because any ground witness `ρ` satisfying
`g(h(x, y))σρ ≻ f(g(y), y)σρ` automatically satisfies `xσρ ≻ yσρ`. -/
theorem example2_conjunctive_conditions_skipped :
    (∀ σ : Subst langEx ℕ,
      ¬ ∃ ρ : ℕ → GroundTerm langEx,
        let θ : ℕ → GroundTerm langEx := fun x ↦ (σ x).subst ρ
        kboStruct.ord.gt ((tG (tH (tVar 0) (tVar 1))).subst θ)
          ((tF (tG (tVar 1)) (tVar 1)).subst θ) ∧
        ¬ kboStruct.GroundModels θ ex2P2Red.formula) ∧
    (∀ (π : Equiv.Perm ℕ) (σ : Subst langEx ℕ),
      ¬ ∃ ρ : ℕ → GroundTerm langEx,
        let θ : ℕ → GroundTerm langEx := fun x ↦ (σ x).subst ρ
        kboStruct.ord.gt (((tG (tH (tVar 0) (tVar 1))).relabel π).subst θ)
          (((tF (tG (tVar 1)) (tVar 1)).relabel π).subst θ) ∧
        ¬ kboStruct.GroundModels θ (ex2P2Red.relabelPerm π).formula) := by
  constructor
  · intro _ ⟨ρ, hgt, hnot⟩
    apply hnot
    rw [show ex2P2Red.formula = kboStruct.gtFormula (tVar 0) (tVar 1) from rfl,
      kboStruct.groundModels_gtFormula]
    simp only [kboStruct_ord, tG_subst_ground, tH_subst_ground, tF_subst_ground,
      tVar_subst_ground] at hgt ⊢
    exact kboOrd_example2_orientation _ _ hgt
  · intro π σ ⟨ρ, hgt, hnot⟩
    apply hnot
    rw [PartialClause.formula_relabelPerm, kboStruct.groundModels_relabelEquiv,
      show ex2P2Red.formula = kboStruct.gtFormula (tVar 0) (tVar 1) from rfl,
      kboStruct.groundModels_gtFormula]
    simp only [kboStruct_ord, tG_relabel, tH_relabel, tF_relabel, tVar_relabel, tG_subst_ground,
      tH_subst_ground, tF_subst_ground, tVar_subst_ground, Function.comp_apply] at hgt ⊢
    exact kboOrd_example2_orientation _ _ hgt

end Papers.arxiv_2505_22213

end
