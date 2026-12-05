module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Ayala-Rincón, Thaynara Arielly de
   Lima, Georg Ehling, Temur Kutsia, "Graded Quantitative Narrowing", arXiv:2507.19630,
   https://arxiv.org/abs/2507.19630. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19630.Examples

import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Further Counterexamples and Joint Non-Vacuity Witnesses

This module formalizes the remaining Section 5 counterexamples of *Graded Quantitative Narrowing*
(`arXiv:2507.19630`): the non-right-linear linear-problem counterexample (`main.tex:945-948`),
the non-balanced basic-narrowing counterexample (`main.tex:996-1002`), and innermost rewriting
sub-optimality (`main.tex:1011-1014`). It also provides a counterexample witness showing that
`lem:unifSetEquations` (`main.tex:813`) requires the Remark 4 fixpoint invariant, together with an
unconditional non-degenerate joint-hypothesis non-vacuity witness for the main theorems.

## Main definitions

* `nonRLSig`, `nonRLTRS`: non-right-linear counterexample on a linear problem (`main.tex:945-948`).
* `nonBalSig`, `nonBalTRS`: non-balanced basic-narrowing counterexample (`main.tex:996-1002`).
* `innerSig`, `innerTRS`: innermost sub-optimality example (`main.tex:1011-1014`).
* `witnessSig`, `witnessTRS`: non-degenerate confluent, balanced, right-ground TRS with
  non-identity sensitivity `(1, 2)` on `LawvereQuantale`.

## Main results

* `nonRL_problem_isLinear`, `nonRL_solution_c_deg3`: linear-problem counterexample without
  right-linearity (`main.tex:945-948`).
* `nonBalTRS_not_isBalancedRel`, `nonBal_gradedEq_deg1`, `nonBal_basic_narrowing_deg3`,
  `nonBal_basic_narrowing_ge3`: proof that no basic narrowing derivation attains degree `1`
  without balancedness (`main.tex:996-1002`).
* `inner_outermost_deg0`, `inner_innermost_deg2`, `inner_deg2_lt_deg0`: innermost sub-optimality
  (`main.tex:1011-1014`).
* `unifSetEquations_counterexample_without_fixpoint`: 1-step `SU` witness for `lem:unifSetEquations`
  (`main.tex:813`).
* `headline_theorems_nonvacuous`: unconditional joint-hypothesis non-vacuity witness for
  `bqNarrow_weak_completeness_gradedEq`, `bqNarrow_weak_completeness_convertible`, and
  `bqNarrow_sound_unifier`.
-/

public section

namespace Papers.arxiv_2507_19630

open FirstOrder FirstOrder.Language

private theorem isLinear_eqTerm_of_ground_right {L : FirstOrder.Language.{0, 0}}
    {t s : L.Term ℕ} (ht : IsLinear t) (hs : IsGround s) :
    IsLinear (eqTerm (embedTerm t) (embedTerm s)) := by
  have hs_no_var : ∀ (r : Position) (x : ℕ), subtermAt s r ≠ some (.var x) := by
    intro r x hr
    have hmem : x ∈ s.varFinset := (mem_varFinset_iff_exists_subtermAt s x).mpr ⟨r, hr⟩
    rw [isGround_iff.mp hs] at hmem
    exact Finset.notMem_empty x hmem
  have hsub_left : ∀ (p : Position) (x : ℕ),
      subtermAt (eqTerm (embedTerm t) (embedTerm s)) p = some (.var x) →
      ∃ p' : Position, p = 0 :: p' ∧ subtermAt t p' = some (.var x) := by
    intro p x hp
    cases p with
    | nil => rw [subtermAt_nil, Option.some.injEq] at hp; cases hp
    | cons i p' =>
      cases i with
      | zero =>
        rw [subtermAt_eqTerm_left, embedTerm_subtermAt] at hp
        cases htp : subtermAt t p' with
        | none => rw [htp, Option.map_none] at hp; cases hp
        | some u =>
          rw [htp, Option.map_some, Option.some.injEq] at hp
          have hu : u = .var x := embedTerm_injective (hp.trans (embedTerm_var x).symm)
          exact ⟨p', rfl, hu ▸ htp⟩
      | succ i' =>
        cases i' with
        | zero =>
          rw [subtermAt_eqTerm_right, embedTerm_subtermAt] at hp
          cases hsp : subtermAt s p' with
          | none => rw [hsp, Option.map_none] at hp; cases hp
          | some u =>
            rw [hsp, Option.map_some, Option.some.injEq] at hp
            have hu : u = .var x := embedTerm_injective (hp.trans (embedTerm_var x).symm)
            exact absurd (hu ▸ hsp) (hs_no_var p' x)
        | succ m =>
          rw [subtermAt_eqTerm_ge_two _ _ (Nat.le_add_left 2 m)] at hp; cases hp
  rw [isLinear_iff_pos]
  intro p q x hp hq
  rcases hsub_left p x hp with ⟨p', rfl, htp⟩
  rcases hsub_left q x hq with ⟨q', rfl, htq⟩
  rw [(isLinear_iff_pos t).mp ht p' q' x htp htq]

/-! ### Example 4: Non-Right-Linear TRS on a Linear Problem (`main.tex:945-948`) -/

section NonRightLinearExample

/-- Signature extending `cubicLang` with unary `g : (id)` (`main.tex:946`). -/
abbrev nonRLLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => CubicConst
    | 1 => Unit
    | 3 => Unit
    | 2 | _ + 4 => PEmpty
  Relations _ := PEmpty

/-- Graded signature for the non-right-linear example (`main.tex:946`). -/
noncomputable abbrev nonRLSig : GradedSignature.{0, 0, 0} LawvereQuantale where
  lang := nonRLLang
  sensitivity _ _ := CBE.id LawvereQuantale

/-- Nullary constant term in `nonRLLang`. -/
abbrev nonRLConst (k : CubicConst) : nonRLLang.Term ℕ := .func (l := 0) k Fin.elim0

/-- Unary constructor `g(t)` in `nonRLLang`. -/
abbrev nonRLG (t : nonRLLang.Term ℕ) : nonRLLang.Term ℕ := .func (l := 1) () ![t]

/-- Ternary constructor `f(t₁, t₂, t₃)` in `nonRLLang`. -/
abbrev nonRLF (t₁ t₂ t₃ : nonRLLang.Term ℕ) : nonRLLang.Term ℕ :=
  .func (l := 3) () ![t₁, t₂, t₃]

private theorem nonRLConst_subst (k : CubicConst) (σ : Subst nonRLLang ℕ) :
    (nonRLConst k).subst σ = nonRLConst k := by
  simp only [Term.subst]; congr 1; funext i; exact i.elim0

private theorem nonRLG_subst (t : nonRLLang.Term ℕ) (σ : Subst nonRLLang ℕ) :
    (nonRLG t).subst σ = nonRLG (t.subst σ) := by
  simp only [Term.subst]; congr 1; funext i; fin_cases i; rfl

private theorem nonRLF_subst (t₁ t₂ t₃ : nonRLLang.Term ℕ) (σ : Subst nonRLLang ℕ) :
    (nonRLF t₁ t₂ t₃).subst σ = nonRLF (t₁.subst σ) (t₂.subst σ) (t₃.subst σ) := by
  simp only [Term.subst]; congr 1; funext i; fin_cases i <;> rfl

/-- Rules `R ∪ {0 ⊢ g(x) ↦ f(x, x, x)}` (`main.tex:946`). -/
inductive nonRLRules : QRel LawvereQuantale (nonRLLang.Term ℕ) (nonRLLang.Term ℕ) where
  | ac : nonRLRules (nonRLConst .a) (LawvereQuantale.ofENNReal 1) (nonRLConst .c)
  | bc : nonRLRules (nonRLConst .b) (LawvereQuantale.ofENNReal 1) (nonRLConst .c)
  | cd : nonRLRules (nonRLConst .c) (LawvereQuantale.ofENNReal 1) (nonRLConst .d)
  | gf : nonRLRules (nonRLG (.var 0)) 1 (nonRLF (.var 0) (.var 0) (.var 0))

/-- Non-right-linear graded TRS `R ∪ {0 ⊢ g(x) ↦ f(x, x, x)}` (`main.tex:946`). -/
noncomputable abbrev nonRLTRS : GradedTRS nonRLSig ℕ where
  rules := nonRLRules
  lhs_not_var := by intro l ε r hr; cases hr <;> rfl
  vars_rhs_subset := by
    intro l ε r hr
    cases hr with
    | ac | bc | cd => simp [Term.varFinset]
    | gf =>
      intro z hz
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz ⊢
      rcases hz with ⟨i, hi⟩
      fin_cases i <;> exact ⟨0, by simpa [Term.varFinset] using hi⟩

/-- The unification problem `g(x) =? f(a, b, d)` is linear (`main.tex:947`). -/
theorem nonRL_problem_isLinear :
    IsLinear (eqTerm (embedTerm (nonRLG (.var 0)))
      (embedTerm (nonRLF (nonRLConst .a) (nonRLConst .b) (nonRLConst .d)))) := by
  have hg : IsLinear (nonRLG (.var 0)) := by
    rw [isLinear_func_iff]
    exact ⟨fun i ↦ by fin_cases i; exact isLinear_var 0,
      fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij⟩
  have hf : IsGround (nonRLF (nonRLConst .a) (nonRLConst .b) (nonRLConst .d)) := by
    rw [isGround_iff, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨i, hi⟩
    fin_cases i <;> simp [Term.varFinset] at hi
  exact isLinear_eqTerm_of_ground_right hg hf

/-- `{x ↦ c}` is a degree-3 solution of the linear problem `g(x) =? f(a, b, d)` (`main.tex:947`). -/
theorem nonRL_solution_c_deg3 :
    IsEUnifier nonRLSig nonRLTRS.rules (LawvereQuantale.ofENNReal 3)
      (nonRLG (.var 0)) (nonRLF (nonRLConst .a) (nonRLConst .b) (nonRLConst .d))
      (Subst.single 0 (nonRLConst .c)) := by
  rw [isEUnifier_iff, nonRLG_subst, nonRLF_subst, nonRLConst_subst, nonRLConst_subst,
    nonRLConst_subst]
  simp only [Term.subst, Subst.single_apply_self]
  have hgf : GradedEq nonRLSig nonRLTRS.rules 1
      (nonRLG (nonRLConst .c)) (nonRLF (nonRLConst .c) (nonRLConst .c) (nonRLConst .c)) := by
    have h := GradedEq.subst (Subst.single 0 (nonRLConst .c))
      (GradedEq.ax (S := nonRLSig) nonRLRules.gf)
    rw [nonRLG_subst, nonRLF_subst] at h
    simpa only [Term.subst, Subst.single_apply_self] using h
  have hamp := GradedEq.ampl (S := nonRLSig) (E := nonRLTRS.rules) (n := 3) ()
    (εs := fun _ ↦ LawvereQuantale.ofENNReal 1)
    (ts := ![nonRLConst .c, nonRLConst .c, nonRLConst .c])
    (ss := ![nonRLConst .a, nonRLConst .b, nonRLConst .d])
    (fun i ↦ by
      fin_cases i
      · exact (GradedEq.ax (S := nonRLSig) nonRLRules.ac).sym
      · exact (GradedEq.ax (S := nonRLSig) nonRLRules.bc).sym
      · exact GradedEq.ax (S := nonRLSig) nonRLRules.cd)
  have hdeg : (∏ i : Fin 3, nonRLSig.sensitivity () i (LawvereQuantale.ofENNReal 1)) =
      LawvereQuantale.ofENNReal 3 := by
    apply LawvereQuantale.ext
    simp only [Fin.prod_univ_three, CBE.id_apply, LawvereQuantale.mul_val,
      LawvereQuantale.ofENNReal_val]
    norm_num
  rw [hdeg] at hamp
  simpa only [one_mul] using hgf.trans hamp

end NonRightLinearExample

/-! ### Example 5: Non-Balanced Basic Narrowing Counterexample (`main.tex:996-1002`) -/

section NonBalancedExample

/-- Constants `a, b` for the non-balanced counterexample (`main.tex:997`). -/
inductive NonBalConst : Type where
  | a | b
  deriving DecidableEq

/-- Unary symbols `f, g` for the non-balanced counterexample (`main.tex:997`). -/
inductive NonBalUnary : Type where
  | f | g
  deriving DecidableEq

/-- First-order language `{a, b, f, g}` for the non-balanced counterexample (`main.tex:997`). -/
abbrev nonBalLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => NonBalConst
    | 1 => NonBalUnary
    | _ + 2 => PEmpty
  Relations _ := PEmpty

/-- Graded signature `{f : (3·_), g : (id), a : (), b : ()}` over `LawvereQuantale`
(`main.tex:997`). -/
noncomputable abbrev nonBalSig : GradedSignature.{0, 0, 0} LawvereQuantale where
  lang := nonBalLang
  sensitivity {n} f i :=
    match n, f, i with
    | 1, .f, _ => LawvereQuantale.scaleCBE 3
    | 1, .g, _ => CBE.id LawvereQuantale
    | 0, _, j => j.elim0
    | _ + 2, h, _ => PEmpty.elim h

/-- Constant `a` in `nonBalLang`. -/
abbrev nbA : nonBalLang.Term ℕ := .func (l := 0) .a Fin.elim0

/-- Constant `b` in `nonBalLang`. -/
abbrev nbB : nonBalLang.Term ℕ := .func (l := 0) .b Fin.elim0

/-- Unary constructor `f(t)` in `nonBalLang`. -/
abbrev nbF (t : nonBalLang.Term ℕ) : nonBalLang.Term ℕ := .func (l := 1) .f ![t]

/-- Unary constructor `g(t)` in `nonBalLang`. -/
abbrev nbG (t : nonBalLang.Term ℕ) : nonBalLang.Term ℕ := .func (l := 1) .g ![t]

private theorem nbA_subst (σ : Subst nonBalLang ℕ) : nbA.subst σ = nbA := by
  simp only [Term.subst]; congr 1; funext i; exact i.elim0

private theorem nbB_subst (σ : Subst nonBalLang ℕ) : nbB.subst σ = nbB := by
  simp only [Term.subst]; congr 1; funext i; exact i.elim0

private theorem nbF_subst (t : nonBalLang.Term ℕ) (σ : Subst nonBalLang ℕ) :
    (nbF t).subst σ = nbF (t.subst σ) := by
  simp only [Term.subst]; congr 1; funext i; fin_cases i; rfl

private theorem nbG_subst (t : nonBalLang.Term ℕ) (σ : Subst nonBalLang ℕ) :
    (nbG t).subst σ = nbG (t.subst σ) := by
  simp only [Term.subst]; congr 1; funext i; fin_cases i; rfl

/-- Rules `{0 ⊢ f(x) ↦ g(x), 1 ⊢ a ↦ b}` (`main.tex:997`). -/
inductive nonBalRules : QRel LawvereQuantale (nonBalLang.Term ℕ) (nonBalLang.Term ℕ) where
  | fg : nonBalRules (nbF (.var 0)) 1 (nbG (.var 0))
  | ab : nonBalRules nbA (LawvereQuantale.ofENNReal 1) nbB

private theorem nonBalRules_iff {l r : nonBalLang.Term ℕ} {ε : LawvereQuantale} :
    nonBalRules l ε r ↔
      (l = nbF (.var 0) ∧ ε = 1 ∧ r = nbG (.var 0)) ∨
      (l = nbA ∧ ε = LawvereQuantale.ofENNReal 1 ∧ r = nbB) := by
  constructor
  · intro h; cases h with
    | fg => exact Or.inl ⟨rfl, rfl, rfl⟩
    | ab => exact Or.inr ⟨rfl, rfl, rfl⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact nonBalRules.fg
    · exact nonBalRules.ab

/-- Non-balanced graded TRS `{0 ⊢ f(x) ↦ g(x), 1 ⊢ a ↦ b}` (`main.tex:997`). -/
noncomputable abbrev nonBalTRS : GradedTRS nonBalSig ℕ where
  rules := nonBalRules
  lhs_not_var := by intro l ε r hr; cases hr <;> rfl
  vars_rhs_subset := by
    intro l ε r hr
    cases hr with
    | fg =>
      intro z hz
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz ⊢
      rcases hz with ⟨i, hi⟩; fin_cases i; exact ⟨0, hi⟩
    | ab => simp [Term.varFinset]

theorem nonBalTRS_isRightLinear : IsRightLinear nonBalTRS := by
  rw [isRightLinear_iff]
  intro l ε r hr
  cases hr with
  | fg =>
    rw [isLinear_func_iff]
    exact ⟨fun i ↦ by fin_cases i; exact isLinear_var 0,
      fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij⟩
  | ab =>
    exact isLinear_of_isGround (isGround_iff.mpr (by simp [Term.varFinset]))

/-- `nonBalTRS` is not balanced because `∂_0(f(x)) = 3·_` while `∂_0(g(x)) = id`. -/
theorem nonBalTRS_not_isBalancedRel : ¬ IsBalancedRel nonBalSig nonBalTRS.rules := by
  intro hbal
  have h0 := (isBalancedRel_iff.mp hbal) _ _ _ nonBalRules.fg 0
  have heval := congrArg (fun φ : LawvereQuantale →* LawvereQuantale ↦
    (φ (LawvereQuantale.ofENNReal 1)).val) h0
  rw [varGrade_func, varGrade_func] at heval
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, varGrade_var, ↓reduceIte,
    MonoidHom.comp_id, CBE.toMonoidHom_apply] at heval
  change (LawvereQuantale.scaleCBE 3 (LawvereQuantale.ofENNReal 1)).val =
    (CBE.id LawvereQuantale (LawvereQuantale.ofENNReal 1)).val at heval
  rw [LawvereQuantale.scaleCBE_pos_apply (show (3 : NNReal) ≠ 0 by norm_num),
    CBE.id_apply, LawvereQuantale.ofENNReal_val] at heval
  norm_num at heval

/-- `1 ⊢ f(a) =_R g(b)` via `f(a) →_0 g(a) →_1 g(b)` (`main.tex:999`). -/
theorem nonBal_gradedEq_deg1 :
    GradedEq nonBalSig nonBalTRS.rules (LawvereQuantale.ofENNReal 1) (nbF nbA) (nbG nbB) := by
  have h1 : GradedEq nonBalSig nonBalTRS.rules 1 (nbF nbA) (nbG nbA) := by
    have h := GradedEq.subst (Subst.single 0 nbA) (GradedEq.ax (S := nonBalSig) nonBalRules.fg)
    rw [nbF_subst, nbG_subst] at h
    simpa only [Term.subst, Subst.single_apply_self] using h
  have h2 : GradedEq nonBalSig nonBalTRS.rules (LawvereQuantale.ofENNReal 1)
      (nbG nbA) (nbG nbB) := by
    have h := GradedEq.ampl (S := nonBalSig) (E := nonBalTRS.rules) (n := 1) .g
      (εs := fun _ ↦ LawvereQuantale.ofENNReal 1) (ts := ![nbA]) (ss := ![nbB])
      (fun i ↦ by fin_cases i; exact GradedEq.ax (S := nonBalSig) nonBalRules.ab)
    simpa [CBE.id_apply] using h
  simpa only [one_mul] using h1.trans h2

/-- Explicit basic narrowing derivation `f(a) ⇝_3 f(b) ⇝_0 g(b)` (`main.tex:1001`). -/
theorem nonBal_basic_narrowing_deg3 :
    ∃ (σ : Subst nonBalLang ℕ) (D : NarrowDerivation nonBalSig nonBalTRS (nbF nbA) σ
      (LawvereQuantale.ofENNReal 3) (nbG nbB)), IsBasic D := by
  have hdisj_fa : ∀ t : nonBalLang.Term ℕ, Disjoint (nbF nbA).varFinset t.varFinset := fun t ↦ by
    simp [Term.varFinset]
  have hdisj_fb : ∀ t : nonBalLang.Term ℕ, Disjoint (nbF nbB).varFinset t.varFinset := fun t ↦ by
    simp [Term.varFinset]
  have hstep1_mgu : IsPairMGU nbA (nbA.subst Subst.id) Subst.id := by
    rw [Subst.subst_id, isPairMGU_iff_isMGU]
    exact isMGU_id_of_eq fun p hp ↦ by rcases List.mem_singleton.mp hp with rfl; rfl
  let step1 : NarrowStepData nonBalSig nonBalTRS (nbF nbA) :=
    { l := nbA
      r := nbB
      ruleDeg := LawvereQuantale.ofENNReal 1
      hrule := nonBalRules.ab
      ρ := Subst.id
      hren := Subst.isRenaming_id
      hdisj_l := hdisj_fa _
      hdisj_r := hdisj_fa _
      p := [0]
      hp := (mem_nvposFinset_iff _ _).mpr ⟨0, .a, Fin.elim0, by
        rw [subtermAt_func_cons]; simp [subtermAt_nil]⟩
      sub := nbA
      hsub := by rw [subtermAt_func_cons]; simp [subtermAt_nil]
      σ := Subst.id
      hmgu := hstep1_mgu }
  have ht1 : step1.target = nbF nbB := by
    rw [NarrowStepData.target_eq, Subst.subst_id, Subst.subst_id]
    change replaceAt (nbF nbA) [0] nbB = nbF nbB
    rw [replaceAt_func_cons]; congr 1; funext i; fin_cases i; exact replaceAt_nil _ _
  have hd1 : step1.degree = LawvereQuantale.ofENNReal 3 := by
    rw [NarrowStepData.degree_eq]
    change posGrade nonBalSig [0] (nbF nbA) (LawvereQuantale.ofENNReal 1) = _
    rw [posGrade_func_cons]
    simp only [Nat.zero_lt_succ, ↓reduceDIte, posGrade_nil, CBE.comp_apply, CBE.id_apply]
    change LawvereQuantale.scaleCBE 3 (LawvereQuantale.ofENNReal 1) = LawvereQuantale.ofENNReal 3
    rw [LawvereQuantale.scaleCBE_pos_apply (show (3 : NNReal) ≠ 0 by norm_num)]
    apply LawvereQuantale.ext; simp only [LawvereQuantale.ofENNReal_val]; norm_num
  have hstep2_mgu : IsPairMGU (nbF nbB) ((nbF (.var 0)).subst Subst.id) (Subst.single 0 nbB) := by
    rw [Subst.subst_id, isPairMGU_iff]
    refine ⟨?_, fun τ hτ ↦ Subst.le_iff.mpr ⟨τ, ?_⟩⟩
    · rw [nbF_subst, nbF_subst, nbB_subst]; simp only [Term.subst, Subst.single_apply_self]
    · rw [nbF_subst, nbF_subst, nbB_subst] at hτ
      injection hτ with _ _ hts
      have h0 := congrFun hts 0
      change nbB = τ 0 at h0
      ext y
      change (Subst.single 0 nbB).comp τ y = τ y
      rw [Subst.comp_apply]
      by_cases hy : y = 0
      · subst hy; rw [Subst.single_apply_self, nbB_subst, h0]
      · rw [Subst.single_apply_ne _ hy, Term.subst]
  let step2 : NarrowStepData nonBalSig nonBalTRS (nbF nbB) :=
    { l := nbF (.var 0)
      r := nbG (.var 0)
      ruleDeg := 1
      hrule := nonBalRules.fg
      ρ := Subst.id
      hren := Subst.isRenaming_id
      hdisj_l := hdisj_fb _
      hdisj_r := hdisj_fb _
      p := []
      hp := (mem_nvposFinset_iff _ _).mpr ⟨1, .f, ![nbB], subtermAt_nil _⟩
      sub := nbF nbB
      hsub := subtermAt_nil _
      σ := Subst.single 0 nbB
      hmgu := hstep2_mgu }
  have ht2 : step2.target = nbG nbB := by
    rw [NarrowStepData.target_eq, Subst.subst_id]
    change (replaceAt (nbF nbB) [] (nbG (.var 0))).subst (Subst.single 0 nbB) = nbG nbB
    rw [replaceAt_nil, nbG_subst]; simp only [Term.subst, Subst.single_apply_self]
  have hd2 : step2.degree = 1 := by
    rw [NarrowStepData.degree_eq]; simp [step2, posGrade_nil]
  have hcast_t : ∀ {t₁ t₂ : nonBalSig.lang.Term ℕ} {σ' : Subst nonBalSig.lang ℕ}
      {ε' : LawvereQuantale} (ht : t₁ = t₂)
      (D' : NarrowDerivation nonBalSig nonBalTRS t₂ σ' ε' (nbG nbB)) (B : Finset Position),
      IsBasicFrom B D' →
      ∃ D'' : NarrowDerivation nonBalSig nonBalTRS t₁ σ' ε' (nbG nbB), IsBasicFrom B D'' := by
    rintro t₁ _ _ _ rfl D' B h; exact ⟨D', h⟩
  have hcast_d : ∀ {σ' : Subst nonBalSig.lang ℕ} {d₁ d₂ : LawvereQuantale} (hd : d₁ = d₂)
      (D' : NarrowDerivation nonBalSig nonBalTRS (nbF nbA) σ' d₁ (nbG nbB)),
      IsBasic D' →
      ∃ D'' : NarrowDerivation nonBalSig nonBalTRS (nbF nbA) σ' d₂ (nbG nbB), IsBasic D'' := by
    rintro _ d₁ _ rfl D' h; exact ⟨D', h⟩
  let B1 := basicStep (nvposFinset (nbF nbA)) step1.p (step1.r.subst step1.ρ)
  let B2 := basicStep B1 step2.p (step2.r.subst step2.ρ)
  rcases hcast_t ht2 (NarrowDerivation.nil (S := nonBalSig) (R := nonBalTRS) (nbG nbB)) B2
      isBasicFrom_nil with ⟨D_tail, hbas_tail⟩
  have hstep2_B1 : step2.p ∈ B1 := by
    rw [mem_basicStep_iff]
    left
    refine ⟨(mem_nvposFinset_iff _ _).mpr ⟨1, .f, ![nbA], subtermAt_nil _⟩, ?_⟩
    rintro ⟨q, hq⟩; cases hq
  let D2 := NarrowDerivation.cons step2 D_tail
  have hbas2 : IsBasicFrom B1 D2 := isBasicFrom_cons_iff.mpr ⟨hstep2_B1, hbas_tail⟩
  rcases hcast_t ht1 D2 B1 hbas2 with ⟨D2', hbas2'⟩
  let D1 := NarrowDerivation.cons step1 D2'
  have hbas1 : IsBasic D1 := isBasic_iff.mpr (isBasicFrom_cons_iff.mpr ⟨step1.hp, hbas2'⟩)
  have hdeg_tot : step1.degree * (step2.degree * 1) = LawvereQuantale.ofENNReal 3 := by
    rw [hd1, hd2, mul_one, mul_one]
  rcases hcast_d hdeg_tot D1 hbas1 with ⟨D_fin, hbas_fin⟩
  exact ⟨_, D_fin, hbas_fin⟩

/-- Full negative basic-narrowing counterexample (`main.tex:996-1002`): EVERY basic narrowing
derivation `f(a) ⇝*_{σ, ε} g(b)` has `3 ≤ ε.val`, so none attains the optimal degree `1`. -/
theorem nonBal_basic_narrowing_ge3 {σ : Subst nonBalLang ℕ} {ε : LawvereQuantale}
    (D : NarrowDerivation nonBalSig nonBalTRS (nbF nbA) σ ε (nbG nbB)) (hbas : IsBasic D) :
    ¬ (LawvereQuantale.ofENNReal 1 ≤ ε) := by
  have hno_ga : ∀ {t u : nonBalSig.lang.Term ℕ} {σ' : Subst nonBalSig.lang ℕ} {ε' : LawvereQuantale}
      (D' : NarrowDerivation nonBalSig nonBalTRS t σ' ε' u) (B : Finset Position),
      t = nbG nbA → u = nbG nbB → (∀ p ∈ B, p = []) → IsBasicFrom B D' → False := by
    intro t u σ' ε' D' B ht hu hB hbas'
    cases D' with
    | nil _ =>
      rw [ht] at hu
      injection hu with _ _ hts
      have h0 := congrFun hts 0
      change nbA = nbB at h0
      injection h0 with _ hfg _
      cases hfg
    | cons step rest =>
      subst ht
      rcases isBasicFrom_cons_iff.mp hbas' with ⟨hpB, _⟩
      have hp_nil : step.p = [] := hB step.p hpB
      have hsub := step.hsub
      rw [hp_nil, subtermAt_nil, Option.some.injEq] at hsub
      have hunif := (isPairMGU_iff.mp step.hmgu).1
      rw [← hsub] at hunif
      rcases nonBalRules_iff.mp step.hrule with ⟨hl, _, _⟩ | ⟨hl, _, _⟩
      · rw [hl, nbG_subst, nbF_subst, nbF_subst] at hunif; cases hunif
      · rw [hl, nbG_subst, nbA_subst, nbA_subst] at hunif; cases hunif
  have hfa : ∀ {t u : nonBalSig.lang.Term ℕ} {σ' : Subst nonBalSig.lang ℕ} {ε' : LawvereQuantale}
      (D' : NarrowDerivation nonBalSig nonBalTRS t σ' ε' u),
      t = nbF nbA → u = nbG nbB → IsBasic D' → (3 : ENNReal) ≤ ε'.val := by
    intro t u σ' ε' D' ht hu hbas'
    cases D' with
    | nil _ => rw [ht] at hu; cases hu
    | @cons _ _ _ ε₂ step rest =>
      subst ht; subst hu
      rcases isBasicFrom_cons_iff.mp (isBasic_iff.mp hbas') with ⟨hpB, hbas_rest⟩
      have hsub := step.hsub
      cases hp0 : step.p with
      | nil =>
        exfalso
        rw [hp0, subtermAt_nil, Option.some.injEq] at hsub
        have hunif := (isPairMGU_iff.mp step.hmgu).1
        rw [← hsub] at hunif
        rcases nonBalRules_iff.mp step.hrule with ⟨hl, _, hr⟩ | ⟨hl, _, _⟩
        · rcases Subst.isRenaming_iff.mp step.hren with ⟨e_perm, he_perm⟩
          rw [hl, nbF_subst, nbF_subst, nbF_subst, nbA_subst] at hunif
          simp only [Term.subst, he_perm] at hunif
          injection hunif with _ _ hts
          have h0 := congrFun hts 0
          change nbA = step.σ (e_perm 0) at h0
          have htarg : step.target = nbG nbA := by
            rw [NarrowStepData.target_eq, hp0, hr, replaceAt_nil, nbG_subst, nbG_subst]
            simp only [Term.subst, he_perm]; rw [← h0]
          have hBsub : ∀ q ∈ basicStep (nvposFinset (nbF nbA)) step.p (step.r.subst step.ρ),
              q = [] := by
            intro q hq
            rw [hp0, mem_basicStep_iff] at hq
            rcases hq with ⟨_, hnot⟩ | ⟨q', hq', rfl⟩
            · exact absurd List.nil_prefix hnot
            · rw [List.nil_append]
              rcases (mem_nvposFinset_iff _ _).mp hq' with ⟨m, f', ts', hfn⟩
              cases q' with
              | nil => rfl
              | cons k r' =>
                rw [hr, nbG_subst] at hfn
                simp only [Term.subst, he_perm] at hfn
                rw [subtermAt_func_cons] at hfn
                split_ifs at hfn with hk
                have hk0 : (⟨k, hk⟩ : Fin 1) = 0 := Subsingleton.elim _ _
                rw [hk0, Matrix.cons_val_zero] at hfn
                cases r' with
                | nil => rw [subtermAt_nil, Option.some.injEq] at hfn; cases hfn
                | cons _ _ => rw [subtermAt_var_cons] at hfn; cases hfn
          exact hno_ga rest _ htarg rfl hBsub hbas_rest
        · rw [hl, nbF_subst, nbA_subst, nbA_subst] at hunif; cases hunif
      | cons i p' =>
        cases i with
        | zero =>
          cases p' with
          | nil =>
            rw [hp0, subtermAt_func_cons] at hsub
            simp only [Nat.zero_lt_succ, ↓reduceDIte, subtermAt_nil, Option.some.injEq] at hsub
            change nbA = step.sub at hsub
            have hunif := (isPairMGU_iff.mp step.hmgu).1
            rw [← hsub] at hunif
            rcases nonBalRules_iff.mp step.hrule with ⟨hl, _, _⟩ | ⟨_, hdeg, _⟩
            · rw [hl, nbA_subst, nbF_subst, nbF_subst] at hunif; cases hunif
            · have hdeg3 : step.degree = LawvereQuantale.ofENNReal 3 := by
                rw [NarrowStepData.degree_eq, hp0, hdeg, posGrade_func_cons]
                simp only [Nat.zero_lt_succ, ↓reduceDIte, posGrade_nil, CBE.comp_apply,
                  CBE.id_apply]
                change LawvereQuantale.scaleCBE 3 (LawvereQuantale.ofENNReal 1) =
                  LawvereQuantale.ofENNReal 3
                rw [LawvereQuantale.scaleCBE_pos_apply (show (3 : NNReal) ≠ 0 by norm_num)]
                apply LawvereQuantale.ext; simp only [LawvereQuantale.ofENNReal_val]; norm_num
              have hle := mul_le_left_of_integral step.degree ε₂
              rw [LawvereQuantale.le_iff, hdeg3, LawvereQuantale.ofENNReal_val] at hle
              rwa [hdeg3]
          | cons j p'' =>
            rw [hp0, subtermAt_func_cons] at hsub
            simp only [Nat.zero_lt_succ, ↓reduceDIte] at hsub
            change subtermAt nbA (j :: p'') = some step.sub at hsub
            rw [subtermAt_func_cons] at hsub
            simp only [Nat.not_lt_zero, ↓reduceDIte, reduceCtorEq] at hsub
        | succ _ =>
          rw [hp0, subtermAt_func_cons] at hsub
          simp only [Nat.succ_lt_succ_iff, Nat.not_lt_zero, ↓reduceDIte, reduceCtorEq] at hsub
  have h3 : (3 : ENNReal) ≤ ε.val := hfa D rfl rfl hbas
  intro hle
  rw [LawvereQuantale.le_iff, LawvereQuantale.ofENNReal_val] at hle
  have h31 : (3 : ENNReal) ≤ 1 := h3.trans hle
  norm_num at h31

end NonBalancedExample

/-! ### Example 6: Innermost Rewriting Sub-Optimality (`main.tex:1011-1014`) -/

section InnermostExample

/-- Signature `{f : (id), a : (), b : ()}` over `LawvereQuantale` (`main.tex:1012`). -/
abbrev innerLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => NonBalConst
    | 1 => Unit
    | _ + 2 => PEmpty
  Relations _ := PEmpty

/-- Graded signature for the innermost sub-optimality example (`main.tex:1012`). -/
noncomputable abbrev innerSig : GradedSignature.{0, 0, 0} LawvereQuantale where
  lang := innerLang
  sensitivity _ _ := CBE.id LawvereQuantale

/-- Constant `a` in `innerLang`. -/
abbrev inA : innerLang.Term ℕ := .func (l := 0) .a Fin.elim0

/-- Constant `b` in `innerLang`. -/
abbrev inB : innerLang.Term ℕ := .func (l := 0) .b Fin.elim0

/-- Unary constructor `f(t)` in `innerLang`. -/
abbrev inF (t : innerLang.Term ℕ) : innerLang.Term ℕ := .func (l := 1) () ![t]

/-- Rules `{0 ⊢ f(a) ↦ f(b), 2 ⊢ a ↦ b}` (`main.tex:1012`). -/
inductive innerRules : QRel LawvereQuantale (innerLang.Term ℕ) (innerLang.Term ℕ) where
  | fafb : innerRules (inF inA) 1 (inF inB)
  | ab : innerRules inA (LawvereQuantale.ofENNReal 2) inB

/-- Graded TRS for the innermost sub-optimality example (`main.tex:1012`). -/
noncomputable abbrev innerTRS : GradedTRS innerSig ℕ where
  rules := innerRules
  lhs_not_var := by intro l ε r hr; cases hr <;> rfl
  vars_rhs_subset := by
    intro l ε r hr
    cases hr with
    | fafb => simp [Term.varFinset]
    | ab => simp [Term.varFinset]

/-- Outermost rewrite step `f(a) →_0 f(b)` (`main.tex:1012-1013`). -/
theorem inner_outermost_deg0 :
    RewriteStep innerSig innerTRS (inF inA) 1 (inF inB) := by
  have h := RewriteStep.mk (S := innerSig) (R := innerTRS) (t := inF inA) (p := []) Subst.id
    (by rw [Subst.subst_id, subtermAt_nil]) innerRules.fafb
  rwa [posGrade_nil, CBE.id_apply, Subst.subst_id, replaceAt_nil] at h

/-- Innermost rewrite step `f(a) →_2 f(b)` (`main.tex:1013`), strictly worse than degree `0`. -/
theorem inner_innermost_deg2 :
    RewriteStep innerSig innerTRS (inF inA) (LawvereQuantale.ofENNReal 2) (inF inB) := by
  have h := RewriteStep.mk (S := innerSig) (R := innerTRS) (t := inF inA) (p := [0]) Subst.id
    (by rw [Subst.subst_id, subtermAt_func_cons]; simp [subtermAt_nil]) innerRules.ab
  have hdeg : posGrade innerSig [0] (inF inA) (LawvereQuantale.ofENNReal 2) =
      LawvereQuantale.ofENNReal 2 := by
    rw [posGrade_func_cons]; simp [posGrade_nil]
  have hrep : replaceAt (inF inA) [0] (inB.subst Subst.id) = inF inB := by
    rw [Subst.subst_id, replaceAt_func_cons]
    congr 1; funext i; fin_cases i; exact replaceAt_nil _ _
  rwa [hdeg, hrep] at h

theorem inner_deg2_lt_deg0 : LawvereQuantale.ofENNReal 2 < (1 : LawvereQuantale) := by
  rw [lt_iff_le_not_ge, LawvereQuantale.le_iff, LawvereQuantale.le_iff,
    LawvereQuantale.one_val, LawvereQuantale.ofENNReal_val]
  exact ⟨zero_le, by norm_num⟩

end InnermostExample

/-! ### Non-Degenerate Joint-Hypothesis Witness & `lem:unifSetEquations` Counterexample -/

section JointNonVacuityWitness

/-- Three distinct constants `a, b, c` and a binary symbol `g` with non-identity sensitivity
`(id, scaleCBE 2)` over `LawvereQuantale`. -/
inductive WitnessConst : Type where
  | a | b | c
  deriving DecidableEq

/-- First-order language `{a, b, c, g}` for the joint non-vacuity witness. -/
abbrev witnessLang : FirstOrder.Language.{0, 0} where
  Functions
    | 0 => WitnessConst
    | 2 => Unit
    | 1 | _ + 3 => PEmpty
  Relations _ := PEmpty

/-- Graded signature with non-identity sensitivity `(id, scaleCBE 2)` on `g`. -/
noncomputable abbrev witnessSig : GradedSignature.{0, 0, 0} LawvereQuantale where
  lang := witnessLang
  sensitivity {n} f i :=
    match n, f, i with
    | 2, (), ⟨0, _⟩ => CBE.id LawvereQuantale
    | 2, (), ⟨1, _⟩ => LawvereQuantale.scaleCBE 2
    | 0, _, j => j.elim0
    | 1, h, _ => PEmpty.elim h
    | _ + 3, h, _ => PEmpty.elim h

/-- Constant `a` in `witnessLang`. -/
abbrev witA : witnessLang.Term ℕ := .func (l := 0) .a Fin.elim0

/-- Constant `b` in `witnessLang`. -/
abbrev witB : witnessLang.Term ℕ := .func (l := 0) .b Fin.elim0

/-- Constant `c` in `witnessLang`. -/
abbrev witC : witnessLang.Term ℕ := .func (l := 0) .c Fin.elim0

/-- Binary constructor `g(t, s)` in `witnessLang`. -/
abbrev witG (t s : witnessLang.Term ℕ) : witnessLang.Term ℕ := .func (l := 2) () ![t, s]

private theorem witA_subst (σ : Subst witnessLang ℕ) : witA.subst σ = witA := by
  simp only [Term.subst]; congr 1; funext i; exact i.elim0

private theorem witG_subst (t s : witnessLang.Term ℕ) (σ : Subst witnessLang ℕ) :
    (witG t s).subst σ = witG (t.subst σ) (s.subst σ) := by
  simp only [Term.subst]; congr 1; funext i; fin_cases i <;> rfl

/-- Single rule `{1 ⊢ a ↦ b}`. -/
inductive witnessRules : QRel LawvereQuantale (witnessLang.Term ℕ) (witnessLang.Term ℕ) where
  | ab : witnessRules witA (LawvereQuantale.ofENNReal 1) witB

/-- Non-degenerate confluent right-ground graded TRS `{1 ⊢ a ↦ b}` over `witnessSig`. -/
noncomputable abbrev witnessTRS : GradedTRS witnessSig ℕ where
  rules := witnessRules
  lhs_not_var := by intro l ε r hr; cases hr; rfl
  vars_rhs_subset := by intro l ε r hr; cases hr; simp [Term.varFinset]

theorem witnessTRS_isConfluent : IsConfluent witnessSig witnessTRS := by
  refine isConfluent_of_const_rules (fun l ε r hr ↦ ?_) (fun l ε₁ r₁ ε₂ r₂ h1 h2 ↦ ?_)
  · cases hr; exact ⟨.a, rfl⟩
  · cases h1; cases h2; rfl

theorem witnessTRS_isRightGround : IsRightGround witnessTRS := by
  rw [isRightGround_iff]
  intro l ε r hr
  cases hr
  exact isGround_iff.mpr (by simp [Term.varFinset])

theorem witnessTRS_isBalanced : IsBalancedRel witnessSig witnessTRS.rules := by
  rw [isBalancedRel_iff]
  intro l ε r hr x
  cases hr
  rw [varGrade_of_notMem witnessSig (by simp [Term.varFinset]),
    varGrade_of_notMem witnessSig (by simp [Term.varFinset])]

/-- Counterexample witness for `lem:unifSetEquations` (`main.tex:813`) without the Remark 4
fixpoint invariant: with `C = [(x, a)]` and `σ = {x ↦ b}`, a single `SU` step reaches
`true; ∅; {x ↦ b}; 1`, yet `{x ↦ b}` does not unify `C`. -/
theorem unifSetEquations_counterexample_without_fixpoint :
    let C : List ((extLang witnessLang).Term ℕ × (extLang witnessLang).Term ℕ) :=
      [(.var 0, embedTerm witA)]
    let σ : Subst (extLang witnessLang) ℕ := Subst.single 0 (embedTerm witB)
    let ρ : Subst (extLang witnessLang) ℕ := Subst.single 0 (embedTerm witA)
    BQNarrowStar witnessSig witnessTRS (.state trueTerm C σ 1) 1
      (.state trueTerm [] (σ.comp ρ) 1) ∧
    ¬ Unifies C (σ.comp ρ) := by
  intro C σ ρ
  have hgA : IsGround (embedTerm witA) :=
    (isGround_embedTerm witA).mpr (isGround_iff.mpr (by simp [Term.varFinset]))
  have hmgu : IsMGU C ρ := isPairMGU_iff_isMGU.mp (isPairMGU_var_ground 0 hgA)
  refine ⟨bqNarrowStar_single (BQNarrowStep.su (List.cons_ne_nil _ _) hmgu), fun hunif ↦ ?_⟩
  have h0 := unifies_iff.mp hunif _ List.mem_cons_self
  simp only [Term.subst, Subst.comp_apply, σ, ρ, Subst.single_apply_self] at h0
  have hsubB : (embedTerm witB).subst (Subst.single 0 (embedTerm witA)) = embedTerm witB :=
    (subst_congr fun z hz ↦ by
      rw [embedTerm_varFinset] at hz; simp [Term.varFinset] at hz).trans (Subst.subst_id _)
  have hsubA2 : (embedTerm witA).subst ((Subst.single 0 (embedTerm witB)).comp
      (Subst.single 0 (embedTerm witA))) = embedTerm witA :=
    (subst_congr fun z hz ↦ absurd (isGround_iff.mp hgA ▸ hz) (Finset.notMem_empty z)).trans
      (Subst.subst_id _)
  rw [hsubB, hsubA2] at h0
  have hba : witB = witA := embedTerm_injective h0
  injection hba with _ hfg _
  cases hfg

/-- Unconditional non-degenerate joint-hypothesis non-vacuity witness on `LawvereQuantale`
(`V = ℕ`, nontrivial sensitivity `(1, 2)`, non-ground linear equation `g(a, x) =? g(b, c)`):
simultaneously satisfies all hypotheses of `narrowing_weak_completeness`,
`bqNarrow_weak_completeness_convertible`, `bqNarrow_weak_completeness_gradedEq`, and
`bqNarrow_sound_unifier`, producing a genuine non-identity `(R, δ)`-unifier with
`ofENNReal 1 ≤ δ`. -/
theorem headline_theorems_nonvacuous :
    IsConfluent witnessSig witnessTRS ∧
    IsRightGround witnessTRS ∧
    IsBalancedRel witnessSig witnessTRS.rules ∧
    IsLinear (eqTerm (embedTerm (witG witA (.var 0))) (embedTerm (witG witB witC))) ∧
    (∃ (σ : Subst (extLang witnessLang) ℕ) (σ₀ : Subst witnessLang ℕ) (δ : LawvereQuantale),
      BQNarrowStar witnessSig witnessTRS
        (.state (eqTerm (embedTerm (witG witA (.var 0))) (embedTerm (witG witB witC)))
          [] Subst.id 1) δ (.state trueTerm [] σ δ) ∧
      LawvereQuantale.ofENNReal 1 ≤ δ ∧
      σ = embedSubst σ₀ ∧
      IsEUnifier witnessSig witnessTRS.rules δ (witG witA (.var 0)) (witG witB witC) σ₀) := by
  have hgA : IsGround witA := isGround_iff.mpr (by simp [Term.varFinset])
  have hgB : IsGround witB := isGround_iff.mpr (by simp [Term.varFinset])
  have hgC : IsGround witC := isGround_iff.mpr (by simp [Term.varFinset])
  have hlin_lhs : IsLinear (witG witA (.var 0)) := by
    rw [isLinear_func_iff]
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact isLinear_of_isGround hgA
      · exact isLinear_var 0
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [isGround_iff.mp hgA]
      · simp [isGround_iff.mp hgA]
      · exact absurd rfl hij
  have hg_rhs : IsGround (witG witB witC) := by
    rw [isGround_iff, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz
    rcases hz with ⟨i, hi⟩
    fin_cases i <;> simp [Term.varFinset] at hi
  have hlin_eq : IsLinear (eqTerm (embedTerm (witG witA (.var 0)))
      (embedTerm (witG witB witC))) :=
    isLinear_eqTerm_of_ground_right hlin_lhs hg_rhs
  let τ : Subst witnessLang ℕ := Subst.single 0 witC
  have hge : GradedEq witnessSig witnessTRS.rules (LawvereQuantale.ofENNReal 1)
      ((witG witA (.var 0)).subst τ) ((witG witB witC).subst τ) := by
    have hL : (witG witA (.var 0)).subst τ = witG witA witC := by
      rw [witG_subst, witA_subst]; simp only [τ, Term.subst, Subst.single_apply_self]
    have hR : (witG witB witC).subst τ = witG witB witC :=
      (subst_congr fun z hz ↦ absurd (isGround_iff.mp hg_rhs ▸ hz) (Finset.notMem_empty z)).trans
        (Subst.subst_id _)
    rw [hL, hR]
    have hamp := GradedEq.ampl (S := witnessSig) (E := witnessTRS.rules) (n := 2) ()
      (εs := ![LawvereQuantale.ofENNReal 1, 1]) (ts := ![witA, witC]) (ss := ![witB, witC])
      (fun i ↦ by
        fin_cases i
        · exact GradedEq.ax (S := witnessSig) witnessRules.ab
        · exact GradedEq.refl (S := witnessSig) witC)
    have hdeg : (∏ i : Fin 2, witnessSig.sensitivity () i (![LawvereQuantale.ofENNReal 1, 1] i)) =
        LawvereQuantale.ofENNReal 1 := by
      rw [Fin.prod_univ_two]
      change (CBE.id LawvereQuantale (LawvereQuantale.ofENNReal 1)) *
        (LawvereQuantale.scaleCBE 2 1) = LawvereQuantale.ofENNReal 1
      rw [CBE.id_apply, CBE.map_one, mul_one]
    rwa [hdeg] at hamp
  rcases bqNarrow_weak_completeness_gradedEq LawvereQuantale.total_le
      witnessTRS_isConfluent witnessTRS_isRightGround hlin_eq hge with ⟨σ, δ, hbq, hle⟩
  rcases bqNarrow_sound_unifier hbq with ⟨σ₀, hσeq, hunif⟩
  exact ⟨witnessTRS_isConfluent, witnessTRS_isRightGround, witnessTRS_isBalanced, hlin_eq,
    ⟨σ, σ₀, δ, hbq, hle, hσeq, hunif⟩⟩

end JointNonVacuityWitness

end Papers.arxiv_2507_19630
