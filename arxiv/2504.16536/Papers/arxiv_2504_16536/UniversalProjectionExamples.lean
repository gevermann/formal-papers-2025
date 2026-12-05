module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petra Hozzová, Nikolaj Bjørner, "Synthesiz3
   This: an SMT-Based Approach for Synthesis with Uncomputable Symbols", arXiv:2504.16536,
   https://arxiv.org/abs/2504.16536. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16536.UniversalProjection

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-!
# Worked Examples for Universal Model-Based Projection (Section 4.2, Examples 8–9)

This module formalizes Examples 8 and 9 from Section 4.2 of Hozzová and Bjørner
(arXiv:2504.16536):

* **Example 8** (`ex:fu_is_a`, lines 788–796): `Φ := f(u) ≃ a → f(u) ≃ y` with `c = {f, a}` and
  `u = {u}`, proving `U ∧ Φ` unsat, the cover implication `(∃ u, U) → a ≄ y` (and why `a ≄ y`
  is a cover rather than an under-approximating Definition-3 `∃MBP` when `a ∉ range(f)`), Step-7
  soundness `a ≃ y → ∀ u, Φ`, and the total realizer `⟨⊤, a⟩`.
* **Example 9** (`ex:workshop-umbp`, lines 799–813): a complete 2-iteration execution of
  Algorithm 3 (`UProjExec`) on the Workshop specification returning `π^∀ := ¬Mon ∧ ¬Sun`, together
  with the witness showing why the unsat core must include `¬Mon` (or `w(V)`).

## Main definitions

* `Papers.arxiv_2504_16536.ex8CompLang`, `Papers.arxiv_2504_16536.ex8UncompLang`
* `Papers.arxiv_2504_16536.ex9CompLang`, `Papers.arxiv_2504_16536.ex9UncompLang`

## Main results

* `Papers.arxiv_2504_16536.example_8_fu_is_a` — Example 8 (`ex:fu_is_a`).
* `Papers.arxiv_2504_16536.example_9_workshop` — Example 9 (`ex:workshop-umbp`).

## References

* Petra Hozzová, Nikolaj Bjørner, *Synthesiz3 This: an SMT-Based Approach for Synthesis with
  Uncomputable Symbols*, arXiv:2504.16536 (2025).
-/

public section

namespace Papers.arxiv_2504_16536

open FirstOrder FirstOrder.Language

/-! ### Example 8 (`ex:fu_is_a`, lines 788–796) -/

/-- Signature `{f, a}` for Example 8 (`ex:fu_is_a`). -/
@[expose]
def ex8CompLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | 1 => Unit
    | _ + 2 => PEmpty
  Relations _ := PEmpty

/-- Uncomputable constant `{u}` for Example 8 (`ex:fu_is_a`). -/
@[expose]
def ex8UncompLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | _ + 1 => PEmpty
  Relations _ := PEmpty

/-- **Example 8 (`ex:fu_is_a`, lines 788–796)**:
for `c = {f, a}`, `u = {u}`, and `Φ := f(u) ≃ a → f(u) ≃ y`:
1. `U := {f(u) ≃ a, f(u) ≄ y}` satisfies `U ∧ Φ` unsat;
2. `a ≄ y` is a cover (consequence) of `∃ u, U`, i.e., `(∃ u, U) → a ≄ y`, though it is NOT an
   under-approximating `∃MBP` (`a ≄ y → ∃ u, U` fails when `a` is not in the range of `f`);
3. adding `a ≃ y` to `O` makes `(a ≃ y) ∧ ¬Φ` unsat, so Step 7 returns `π^∀ := (a ≃ y)`;
4. `⟨⊤, a⟩` is a total realizer (`IsTotalRealizer`) for `Φ`. -/
theorem example_8_fu_is_a :
    let L_c := ex8CompLang
    let L_u := ex8UncompLang
    let aT : L_c.Term Empty := Term.func (l := 0) () Fin.elim0
    let aComp : L_c.Term Unit := aT.relabel Empty.elim
    let aFull : (L_c.sum L_u).Term Unit :=
      (LHom.sumInl (L := L_c) (L' := L_u)).onTerm aComp
    let uFull : (L_c.sum L_u).Term Unit :=
      Term.func (l := 0) (Sum.inr ()) Fin.elim0
    let fuFull : (L_c.sum L_u).Term Unit :=
      Term.func (l := 1) (Sum.inl ()) ![uFull]
    let Φ : (L_c.sum L_u).Formula Unit :=
      (fuFull.equal aFull) ⟹ (fuFull.equal (Term.var ()))
    let hΦ_qf : Φ.IsQF :=
      BoundedFormula.IsQF.imp
        (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))
        (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))
    let U : List (Literal (L_c.sum L_u) Unit) :=
      [Literal.eq fuFull aFull, Literal.neq fuFull (Term.var ())]
    let projC : List (Literal L_c Unit) := [Literal.neq aComp (Term.var ())]
    let piAll : L_c.Formula Unit := aComp.equal (Term.var ())
    (∀ M ∈ allModels.{0, 0, 0} L_c, ∀ (S_u : L_u.Structure M.carrier) (a : M.carrier),
      ¬ (HoldsWithUncomp M S_u (conjLiterals U) a ∧ HoldsWithUncomp M S_u Φ a)) ∧
    (∀ M ∈ allModels.{0, 0, 0} L_c, ∀ a : M.carrier,
      (∃ S_u : L_u.Structure M.carrier, HoldsWithUncomp M S_u (conjLiterals U) a) →
        M.ModelsAt (conjLiterals projC) a) ∧
    (∀ (M : CompModel.{0, 0, 0} L_c) (a : M.carrier),
      ¬ IsEMBPUncomp (allModels.{0, 0, 0} L_c) M a (conjLiterals U) (conjLiterals projC)) ∧
    (∀ M ∈ allModels.{0, 0, 0} L_c, ∀ a : M.carrier,
      M.ModelsAt piAll a → HoldsForallUncomp M Φ a) ∧
    IsTotalRealizer (allModels.{0, 0, 0} L_c) ⟨Φ, hΦ_qf⟩ (CaseProgram.single aT) := by
  intro L_c L_u aT aComp aFull uFull fuFull Φ hΦ_qf U projC piAll
  have haFull_real : ∀ (M : CompModel.{0, 0, 0} L_c) (S_u : L_u.Structure M.carrier)
      (a : M.carrier),
      @Term.realize (L_c.sum L_u) M.carrier
        (@Language.sumStructure L_c L_u M.carrier M.struc S_u) Unit (fun _ => a) aFull =
        M.evalTerm aT := by
    intro M S_u a
    let : (L_c.sum L_u).Structure M.carrier :=
      @Language.sumStructure L_c L_u M.carrier M.struc S_u
    rw [CompModel.evalTerm_eq]
    change M.struc.funMap (n := 0) () _ = M.struc.funMap (n := 0) () _
    congr 1; funext i; exact Fin.elim0 i
  have haComp_real : ∀ (M : CompModel.{0, 0, 0} L_c) (a : M.carrier),
      @Term.realize L_c M.carrier M.struc Unit (fun _ => a) aComp = M.evalTerm aT := by
    intro M a
    rw [CompModel.evalTerm_eq]
    change M.struc.funMap (n := 0) () _ = M.struc.funMap (n := 0) () _
    congr 1; funext i; exact Fin.elim0 i
  have hΦ_iff : ∀ (M : CompModel.{0, 0, 0} L_c) (S_u : L_u.Structure M.carrier) (a : M.carrier),
      HoldsWithUncomp M S_u Φ a ↔
        (@Term.realize (L_c.sum L_u) M.carrier
          (@Language.sumStructure L_c L_u M.carrier M.struc S_u) Unit (fun _ => a) fuFull =
          M.evalTerm aT →
        @Term.realize (L_c.sum L_u) M.carrier
          (@Language.sumStructure L_c L_u M.carrier M.struc S_u) Unit (fun _ => a) fuFull = a) := by
    intro M S_u a
    rw [holdsWithUncomp_iff]
    let : (L_c.sum L_u).Structure M.carrier :=
      @Language.sumStructure L_c L_u M.carrier M.struc S_u
    simp only [Φ, Formula.Realize, Term.equal, BoundedFormula.realize_imp,
      BoundedFormula.realize_bdEqual, Term.realize_relabel, Sum.elim_comp_inl, Term.realize_var]
    rw [haFull_real M S_u a]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro M _ S_u a ⟨hU, hΦ⟩
    let : (L_c.sum L_u).Structure M.carrier :=
      @Language.sumStructure L_c L_u M.carrier M.struc S_u
    rw [holdsWithUncomp_iff, realize_conjLiterals_iff] at hU
    have h1 := (Literal.realize_eq_iff _ _ _).mp (hU _ List.mem_cons_self)
    have h2 := (Literal.realize_neq_iff _ _ _).mp
      (hU _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    rw [haFull_real M S_u a] at h1
    exact h2 ((hΦ_iff M S_u a).mp hΦ h1)
  · intro M _ a ⟨S_u, hU⟩
    let : (L_c.sum L_u).Structure M.carrier :=
      @Language.sumStructure L_c L_u M.carrier M.struc S_u
    rw [holdsWithUncomp_iff, realize_conjLiterals_iff] at hU
    have h1 := (Literal.realize_eq_iff _ _ _).mp (hU _ List.mem_cons_self)
    have h2 := (Literal.realize_neq_iff _ _ _).mp
      (hU _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    let : L_c.Structure M.carrier := M.struc
    rw [CompModel.modelsAt_iff, realize_conjLiterals_iff]
    intro ℓ hℓ
    rw [List.mem_singleton] at hℓ; subst hℓ
    rw [Literal.realize_neq_iff]
    intro hEq
    have hEq' : M.evalTerm aT = a := by simpa [haComp_real M a] using hEq
    exact h2 (h1.trans ((haFull_real M S_u a).trans hEq'))
  · intro M₀ a₀ hembp
    let M : CompModel.{0, 0, 0} L_c :=
      { carrier := Fin 2, nonempty := ⟨0⟩
        struc :=
          { funMap := fun {n} fn _ =>
              match n, fn with | 0, () => (0 : Fin 2) | 1, () => (1 : Fin 2)
            RelMap := fun r => PEmpty.elim r } }
    have hM_proj : M.ModelsAt (conjLiterals projC) (1 : Fin 2) := by
      let : L_c.Structure (Fin 2) := M.struc
      rw [CompModel.modelsAt_iff, realize_conjLiterals_iff]
      intro ℓ hℓ; rw [List.mem_singleton] at hℓ; subst hℓ
      rw [Literal.realize_neq_iff]; change (0 : Fin 2) ≠ 1; decide
    obtain ⟨S_u, hU⟩ :=
      ((isEMBPUncomp_iff (allModels.{0, 0, 0} L_c) M₀ a₀ (conjLiterals U)
        (conjLiterals projC)).mp hembp).2.2 M (mem_allModels M) (1 : Fin 2) hM_proj
    let : (L_c.sum L_u).Structure (Fin 2) :=
      @Language.sumStructure L_c L_u (Fin 2) M.struc S_u
    rw [holdsWithUncomp_iff, realize_conjLiterals_iff] at hU
    have h1 := (Literal.realize_eq_iff _ _ _).mp (hU _ List.mem_cons_self)
    exact absurd (show (1 : Fin 2) = 0 from h1) (by decide)
  · intro M _ a hpi
    rw [CompModel.modelsAt_iff] at hpi
    let : L_c.Structure M.carrier := M.struc
    simp only [piAll, Formula.Realize, Term.equal, BoundedFormula.realize_bdEqual,
      Term.realize_relabel, Sum.elim_comp_inl, Term.realize_var] at hpi
    have ha_eq : M.evalTerm aT = a := by simpa [haComp_real M a] using hpi
    rw [holdsForallUncomp_iff]
    intro S_u; rw [hΦ_iff]; intro hfu; exact hfu.trans ha_eq
  · rw [isTotalRealizer_iff]
    have hne : CaseProgram.single aT ≠ [] := by
      intro h
      let M₂ : CompModel.{0, 0, 0} L_c :=
        { carrier := Fin 2, nonempty := ⟨0⟩
          struc :=
            { funMap := fun {n} fn _ => match n, fn with | 0, () => (0 : Fin 2) | 1, () => 0
              RelMap := fun r => PEmpty.elim r } }
      have hev := congrArg (fun R => CaseProgram.eval M₂ R (1 : Fin 2)) h
      rw [CaseProgram.eval_single, CaseProgram.eval_nil, CompModel.evalTerm_eq] at hev
      exact absurd hev (by decide)
    refine ⟨hne, CaseProgram.isQF_single aT, fun M _ => ?_⟩
    rw [programRealizesSpec_single_iff, holdsForallUncomp_iff]
    intro S_u; rw [hΦ_iff]; exact id

/-! ### Example 9 (`ex:workshop-umbp`, lines 799–813) -/

/-- Computable Workshop signature `{A, V, Sun, Mon}` for Example 9 (`ex:workshop-umbp`). -/
@[expose]
def ex9CompLang : Language.{0, 0} where
  Functions
    | 0 => Bool
    | _ + 1 => PEmpty
  Relations
    | 0 => Bool
    | _ + 1 => PEmpty

/-- Uncomputable Workshop signature `{w}` (unary predicate) for Example 9. -/
@[expose]
def ex9UncompLang : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 1 => Unit
    | 0 => PEmpty
    | _ + 2 => PEmpty

/-- **Example 9 (`ex:workshop-umbp`, lines 799–813)**:
complete 2-iteration execution of Algorithm 3 (`UProjExec`) on the Workshop specification
`Φ := ((Mon ∨ Sun) ∧ (Mon → w(V)) ∧ (Sun → w(A))) → w(y)` with `u = {w}`:
* Iteration 1 (Step 4): `U₁ = {¬Mon, Sun, w(A), w(V), ¬w(y)}`, genuine unsat core
  `C = {¬Mon, Sun, w(A), ¬w(y)}` (note that `{Sun, w(A), ¬w(y)}` alone is satisfiable with `Φ`
  when `Mon = ⊤` and `w(V) = ⊥`), `∃MBP` projection `{¬Mon, Sun, A ≄ y}` (satisfying
  `IsEMBPUncomp`), adding projection clause `Mon ∨ ¬Sun ∨ A ≃ y` to `O`.
* Iteration 2 (Step 7): `U₂ = {¬Mon, ¬Sun, w(A), w(V), ¬w(y)}`, witnessed by `M'` on `Fin 3`
  with `Sun ↦ ⊥, Mon ↦ ⊥, A ↦ 0, V ↦ 1, y ↦ 2, w(v) ↔ v ≠ 2`, yielding `L_c^⊤ = {¬Mon, ¬Sun}`
  and returning `π^∀ := ¬Mon ∧ ¬Sun`.
Also records the witness that `{Sun, w(A), ¬w(y)} ∧ Φ` is satisfiable without `¬Mon` or `w(V)`. -/
theorem example_9_workshop :
    let L_c := ex9CompLang
    let L_u := ex9UncompLang
    let aT : L_c.Term Unit := Term.func (l := 0) false Fin.elim0
    let vT : L_c.Term Unit := Term.func (l := 0) true Fin.elim0
    let aFull : (L_c.sum L_u).Term Unit := (LHom.sumInl (L := L_c) (L' := L_u)).onTerm aT
    let vFull : (L_c.sum L_u).Term Unit := (LHom.sumInl (L := L_c) (L' := L_u)).onTerm vT
    let sunLit : Literal L_c Unit := Literal.rel (n := 0) false Fin.elim0
    let monLit : Literal L_c Unit := Literal.rel (n := 0) true Fin.elim0
    let wALit : Literal (L_c.sum L_u) Unit := Literal.rel (n := 1) (Sum.inr ()) ![aFull]
    let wVLit : Literal (L_c.sum L_u) Unit := Literal.rel (n := 1) (Sum.inr ()) ![vFull]
    let nwyLit : Literal (L_c.sum L_u) Unit := Literal.nrel (n := 1) (Sum.inr ()) ![Term.var ()]
    let sunF : (L_c.sum L_u).Formula Unit := sunLit.liftComp.toFormula
    let monF : (L_c.sum L_u).Formula Unit := monLit.liftComp.toFormula
    let Φ : (L_c.sum L_u).Formula Unit :=
      ((monF ⊔ sunF) ⊓ (monF ⟹ wVLit.toFormula) ⊓ (sunF ⟹ wALit.toFormula)) ⟹
        (Relations.formula (n := 1) (Sum.inr ()) ![Term.var ()])
    let s₀ : UProjState L_c L_u :=
      UProjState.init Φ [wALit, wVLit, nwyLit] [monLit.compl, sunLit, sunLit.compl]
    UProjExec (allModels.{0, 0, 0} L_c) s₀ (.proj (conjLiterals [monLit.compl, sunLit.compl])) ∧
    (∃ (M : CompModel.{0, 0, 0} L_c) (S_u : L_u.Structure M.carrier) (a : M.carrier),
      HoldsWithUncomp M S_u (conjLiterals [sunLit.liftComp, wALit, nwyLit]) a ∧
      HoldsWithUncomp M S_u Φ a) := by
  intro L_c L_u aT vT aFull vFull sunLit monLit wALit wVLit nwyLit sunF monF Φ s₀
  have hrel0 : ∀ (M : CompModel.{0, 0, 0} L_c) (S_u : L_u.Structure M.carrier)
      (b : Bool) (y : M.carrier),
      HoldsWithUncomp M S_u (Literal.rel (n := 0) b Fin.elim0).liftComp.toFormula y ↔
        M.struc.RelMap (n := 0) b Fin.elim0 := by
    intro M S_u b y
    rw [Literal.realize_liftComp, CompModel.modelsAt_iff]
    let : L_c.Structure M.carrier := M.struc
    refine (Literal.realize_rel_iff (L := ex9CompLang) (n := 0) b Fin.elim0 (fun _ => y)).trans ?_
    apply iff_of_eq; congr 1; funext i; exact Fin.elim0 i
  have hrel0_comp : ∀ (M : CompModel.{0, 0, 0} L_c) (b : Bool) (y : M.carrier),
      @Formula.Realize L_c M.carrier M.struc Unit (Literal.rel (n := 0) b Fin.elim0).toFormula
        (fun _ => y) ↔ M.struc.RelMap (n := 0) b Fin.elim0 := by
    intro M b y
    let : L_c.Structure M.carrier := M.struc
    refine (Literal.realize_rel_iff (L := ex9CompLang) (n := 0) b Fin.elim0 (fun _ => y)).trans ?_
    apply iff_of_eq; congr 1; funext i; exact Fin.elim0 i
  have hnrel0 : ∀ (M : CompModel.{0, 0, 0} L_c) (S_u : L_u.Structure M.carrier)
      (b : Bool) (y : M.carrier),
      HoldsWithUncomp M S_u (Literal.nrel (n := 0) b Fin.elim0).liftComp.toFormula y ↔
        ¬ M.struc.RelMap (n := 0) b Fin.elim0 := by
    intro M S_u b y
    rw [Literal.realize_liftComp, CompModel.modelsAt_iff]
    let : L_c.Structure M.carrier := M.struc
    refine (Literal.realize_nrel_iff (L := ex9CompLang) (n := 0) b Fin.elim0 (fun _ => y)).trans ?_
    apply iff_of_eq; congr 2; funext i; exact Fin.elim0 i
  have hwA_iff : ∀ (M : CompModel.{0, 0, 0} L_c) (S_u : L_u.Structure M.carrier) (y : M.carrier),
      HoldsWithUncomp M S_u wALit.toFormula y ↔
        S_u.RelMap (n := 1) () ![M.struc.funMap (n := 0) false Fin.elim0] := by
    intro M S_u y; rw [holdsWithUncomp_iff]
    let : (ex9CompLang.sum ex9UncompLang).Structure M.carrier :=
      @Language.sumStructure ex9CompLang ex9UncompLang M.carrier M.struc S_u
    refine (Literal.realize_rel_iff (L := ex9CompLang.sum ex9UncompLang) (n := 1)
      (Sum.inr ()) ![aFull] (fun _ => y)).trans ?_
    change S_u.RelMap (n := 1) () _ ↔ S_u.RelMap (n := 1) () _
    apply iff_of_eq; congr 1; funext i; fin_cases i
    change M.struc.funMap (n := 0) false _ = M.struc.funMap (n := 0) false Fin.elim0
    congr 1; funext j; exact Fin.elim0 j
  have hwV_iff : ∀ (M : CompModel.{0, 0, 0} L_c) (S_u : L_u.Structure M.carrier) (y : M.carrier),
      HoldsWithUncomp M S_u wVLit.toFormula y ↔
        S_u.RelMap (n := 1) () ![M.struc.funMap (n := 0) true Fin.elim0] := by
    intro M S_u y; rw [holdsWithUncomp_iff]
    let : (ex9CompLang.sum ex9UncompLang).Structure M.carrier :=
      @Language.sumStructure ex9CompLang ex9UncompLang M.carrier M.struc S_u
    refine (Literal.realize_rel_iff (L := ex9CompLang.sum ex9UncompLang) (n := 1)
      (Sum.inr ()) ![vFull] (fun _ => y)).trans ?_
    change S_u.RelMap (n := 1) () _ ↔ S_u.RelMap (n := 1) () _
    apply iff_of_eq; congr 1; funext i; fin_cases i
    change M.struc.funMap (n := 0) true _ = M.struc.funMap (n := 0) true Fin.elim0
    congr 1; funext j; exact Fin.elim0 j
  have hnwy_iff : ∀ (M : CompModel.{0, 0, 0} L_c) (S_u : L_u.Structure M.carrier) (y : M.carrier),
      HoldsWithUncomp M S_u nwyLit.toFormula y ↔ ¬ S_u.RelMap (n := 1) () ![y] := by
    intro M S_u y; rw [holdsWithUncomp_iff]
    let : (ex9CompLang.sum ex9UncompLang).Structure M.carrier :=
      @Language.sumStructure ex9CompLang ex9UncompLang M.carrier M.struc S_u
    refine (Literal.realize_nrel_iff (L := ex9CompLang.sum ex9UncompLang) (n := 1)
      (Sum.inr ()) ![Term.var ()] (fun _ => y)).trans ?_
    change ¬ S_u.RelMap (n := 1) () _ ↔ ¬ S_u.RelMap (n := 1) () ![y]
    apply not_congr; apply iff_of_eq; congr 1; funext i; fin_cases i; rfl
  have hΦ_iff : ∀ (M : CompModel.{0, 0, 0} L_c) (S_u : L_u.Structure M.carrier) (y : M.carrier),
      HoldsWithUncomp M S_u Φ y ↔
        ((M.struc.RelMap (n := 0) true Fin.elim0 ∨ M.struc.RelMap (n := 0) false Fin.elim0) ∧
          (M.struc.RelMap (n := 0) true Fin.elim0 →
            S_u.RelMap (n := 1) () ![M.struc.funMap (n := 0) true Fin.elim0]) ∧
          (M.struc.RelMap (n := 0) false Fin.elim0 →
            S_u.RelMap (n := 1) () ![M.struc.funMap (n := 0) false Fin.elim0])) →
        S_u.RelMap (n := 1) () ![y] := by
    intro M S_u y
    have hsun := hrel0 M S_u false y
    have hmon := hrel0 M S_u true y
    have hwA := hwA_iff M S_u y
    have hwV := hwV_iff M S_u y
    rw [holdsWithUncomp_iff] at hsun hmon hwA hwV ⊢
    let : (ex9CompLang.sum ex9UncompLang).Structure M.carrier :=
      @Language.sumStructure ex9CompLang ex9UncompLang M.carrier M.struc S_u
    simp only [Φ, Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_sup]
    have hmon' : monF.Realize (fun _ => y) ↔ M.struc.RelMap (n := 0) true Fin.elim0 := hmon
    have hsun' : sunF.Realize (fun _ => y) ↔ M.struc.RelMap (n := 0) false Fin.elim0 := hsun
    simp only [Formula.Realize] at hmon' hsun' hwA hwV
    rw [hmon', hsun', hwV, hwA]
    have hwy : (Relations.formula (L := ex9CompLang.sum ex9UncompLang) (n := 1)
        (Sum.inr ()) ![Term.var ()]).Realize (fun _ => y) ↔ S_u.RelMap (n := 1) () ![y] := by
      simp only [Formula.Realize, Relations.formula]
      change S_u.RelMap (n := 1) () _ ↔ S_u.RelMap (n := 1) () ![y]
      apply iff_of_eq; congr 1; funext i; fin_cases i; rfl
    simp only [Formula.Realize] at hwy
    rw [hwy]
    exact ⟨fun h ⟨h1, h2, h3⟩ => h ⟨⟨h1, h2⟩, h3⟩, fun h ⟨⟨h1, h2⟩, h3⟩ => h ⟨h1, h2, h3⟩⟩
  have hconj_uncomp : ∀ (M : CompModel.{0, 0, 0} L_c) (S_u : L_u.Structure M.carrier)
      (ls : List (Literal (L_c.sum L_u) Unit)) (y : M.carrier),
      HoldsWithUncomp M S_u (conjLiterals ls) y ↔
        ∀ ℓ ∈ ls, HoldsWithUncomp M S_u ℓ.toFormula y := by
    intro M S_u ls y
    rw [holdsWithUncomp_iff]
    let : (L_c.sum L_u).Structure M.carrier :=
      @Language.sumStructure L_c L_u M.carrier M.struc S_u
    rw [realize_conjLiterals_iff]
    exact forall₂_congr fun ℓ _ => (holdsWithUncomp_iff M S_u ℓ.toFormula y).symm
  let mkM (sunP monP : Prop) : CompModel.{0, 0, 0} L_c :=
    { carrier := Fin 3, nonempty := ⟨0⟩
      struc :=
        { funMap := fun {n} fn _ =>
            match n, fn with | 0, false => (0 : Fin 3) | 0, true => (1 : Fin 3)
          RelMap := fun {n} r _ =>
            match n, r with | 0, false => sunP | 0, true => monP } }
  let U₁ : List (Literal (L_c.sum L_u) Unit) :=
    [monLit.compl.liftComp, sunLit.liftComp, wALit, wVLit, nwyLit]
  let C : List (Literal (L_c.sum L_u) Unit) :=
    [monLit.compl.liftComp, sunLit.liftComp, wALit, nwyLit]
  let C_proj : List (Literal L_c Unit) := [monLit.compl, sunLit, Literal.neq aT (Term.var ())]
  let newLits : List (Literal L_c Unit) := [monLit, Literal.eq aT (Term.var ())]
  let M₁ := mkM True False
  let S₁ : L_u.Structure (Fin 3) :=
    { funMap := fun fn => PEmpty.elim fn
      RelMap := fun {n} r xs => match n, r with | 1, () => xs 0 ≠ (2 : Fin 3) }
  let s₁ : UProjState L_c L_u :=
    { spec := s₀.spec
      projClauses := (C_proj.map Literal.compl) :: s₀.projClauses
      corrSets := s₀.corrSets.map (fun cl => cl ++ newLits.map Literal.liftComp)
      uncompLits := s₀.uncompLits
      compLits := s₀.compLits ++ C_proj.map Literal.compl }
  have hstep1 : UProjStep (allModels.{0, 0, 0} L_c) s₀ s₁ := by
    refine UProjStep.stepCore s₀ U₁ ?_ M₁ (mem_allModels M₁) S₁ (2 : Fin 3) ?_ ?_ ?_
      C ?_ C_proj ?_ newLits ?_
    · intro ℓ hℓ
      rw [UProjState.mem_allLits_iff]
      simp only [U₁, s₀, UProjState.init_uncompLits, UProjState.init_compLits,
        List.mem_cons, List.not_mem_nil, or_false] at hℓ ⊢
      rcases hℓ with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨monLit.compl, Or.inl rfl, rfl⟩
      · exact Or.inr ⟨sunLit, Or.inr (Or.inl rfl), rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
    · rw [hconj_uncomp]; intro ℓ hℓ
      simp only [U₁, List.mem_cons, List.not_mem_nil, or_false] at hℓ
      rcases hℓ with rfl | rfl | rfl | rfl | rfl
      · rw [show monLit.compl = Literal.nrel (n := 0) true Fin.elim0 from Literal.compl_rel _ _]
        exact (hnrel0 M₁ S₁ true 2).mpr (fun h => h)
      · exact (hrel0 M₁ S₁ false 2).mpr trivial
      · exact (hwA_iff M₁ S₁ 2).mpr (by change (0 : Fin 3) ≠ 2; decide)
      · exact (hwV_iff M₁ S₁ 2).mpr (by change (1 : Fin 3) ≠ 2; decide)
      · exact (hnwy_iff M₁ S₁ 2).mpr (by change ¬ ((2 : Fin 3) ≠ 2); decide)
    · intro N _ T_u b _
      rw [holdsProjClauses_iff, holdsCorrSets_iff]
      exact ⟨fun _ h => by simp [s₀] at h, fun _ h => by simp [s₀] at h⟩
    · intro N _ T_u b ⟨hU, hΦ⟩
      simp only [s₀, UProjState.init_spec] at hΦ
      rw [hconj_uncomp] at hU
      have hnm : ¬ N.struc.RelMap (n := 0) true Fin.elim0 := by
        have h := hU monLit.compl.liftComp (by simp [U₁])
        rw [show monLit.compl = Literal.nrel (n := 0) true Fin.elim0 from
          Literal.compl_rel _ _] at h
        exact (hnrel0 N T_u true b).mp h
      exact (hnwy_iff N T_u b).mp (hU nwyLit (by simp [U₁]))
        ((hΦ_iff N T_u b).mp hΦ
          ⟨Or.inr ((hrel0 N T_u false b).mp (hU sunLit.liftComp (by simp [U₁]))),
            fun hm => absurd hm hnm, fun _ => (hwA_iff N T_u b).mp (hU wALit (by simp [U₁]))⟩)
    · rw [isUnsatCore_iff]
      refine ⟨fun ℓ hℓ => by
          simp only [C, U₁, List.mem_cons, List.not_mem_nil, or_false] at hℓ ⊢; tauto,
        fun N _ T_u b ⟨hC, hΦ⟩ => ?_⟩
      simp only [s₀, UProjState.init_spec] at hΦ
      rw [hconj_uncomp] at hC
      have hnm : ¬ N.struc.RelMap (n := 0) true Fin.elim0 := by
        have h := hC monLit.compl.liftComp (by simp [C])
        rw [show monLit.compl = Literal.nrel (n := 0) true Fin.elim0 from
          Literal.compl_rel _ _] at h
        exact (hnrel0 N T_u true b).mp h
      exact (hnwy_iff N T_u b).mp (hC nwyLit (by simp [C]))
        ((hΦ_iff N T_u b).mp hΦ
          ⟨Or.inr ((hrel0 N T_u false b).mp (hC sunLit.liftComp (by simp [C]))),
            fun hm => absurd hm hnm, fun _ => (hwA_iff N T_u b).mp (hC wALit (by simp [C]))⟩)
    · rw [isEMBPUncomp_iff]
      refine ⟨isQF_conjLiterals C_proj, ?_, ?_⟩
      · let : L_c.Structure (Fin 3) := M₁.struc
        rw [CompModel.modelsAt_iff, realize_conjLiterals_iff]
        intro ℓ hℓ
        simp only [C_proj, List.mem_cons, List.not_mem_nil, or_false] at hℓ
        rcases hℓ with rfl | rfl | rfl
        · rw [Literal.realize_compl, hrel0_comp M₁ true 2]; exact fun h => h
        · exact (hrel0_comp M₁ false 2).mpr trivial
        · rw [Literal.realize_neq_iff]; change (0 : Fin 3) ≠ 2; decide
      · intro N _ b hCp
        let : L_c.Structure N.carrier := N.struc
        rw [CompModel.modelsAt_iff, realize_conjLiterals_iff] at hCp
        have hnm : ¬ N.struc.RelMap (n := 0) true Fin.elim0 := by
          have h := hCp monLit.compl List.mem_cons_self
          rw [Literal.realize_compl, hrel0_comp N true b] at h; exact h
        have hsun : N.struc.RelMap (n := 0) false Fin.elim0 :=
          (hrel0_comp N false b).mp (hCp sunLit (List.mem_cons_of_mem _ List.mem_cons_self))
        have hneq : N.struc.funMap (n := 0) false Fin.elim0 ≠ b := by
          have h := (Literal.realize_neq_iff aT (Term.var ()) (fun _ => b)).mp
            (hCp (Literal.neq aT (Term.var ()))
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))
          intro hEq; apply h; change N.struc.funMap (n := 0) false _ = b
          exact (congrArg (N.struc.funMap (n := 0) false) (funext fun i => Fin.elim0 i)).trans hEq
        let T_u : L_u.Structure N.carrier :=
          { funMap := fun fn => PEmpty.elim fn
            RelMap := fun {n} r xs =>
              match n, r with | 1, () => xs 0 = N.struc.funMap (n := 0) false Fin.elim0 }
        refine ⟨T_u, ?_⟩
        rw [hconj_uncomp]; intro ℓ hℓ
        simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hℓ
        rcases hℓ with rfl | rfl | rfl | rfl
        · rw [show monLit.compl = Literal.nrel (n := 0) true Fin.elim0 from Literal.compl_rel _ _]
          exact (hnrel0 N T_u true b).mpr hnm
        · exact (hrel0 N T_u false b).mpr hsun
        · exact (hwA_iff N T_u b).mpr rfl
        · exact (hnwy_iff N T_u b).mpr (Ne.symm hneq)
    · intro ℓ
      have hmc : monLit.compl = Literal.nrel (L := ex9CompLang) (n := 0) true Fin.elim0 :=
        Literal.compl_rel _ _
      have hsc : sunLit.compl = Literal.nrel (L := ex9CompLang) (n := 0) false Fin.elim0 :=
        Literal.compl_rel _ _
      simp only [newLits, C_proj, s₀, UProjState.init_compLits, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false, Literal.compl_compl, Literal.compl_neq]
      constructor
      · rintro (rfl | rfl)
        · refine ⟨Or.inl rfl, ?_⟩
          rintro (h | h | h)
          · rw [hmc] at h; dsimp only [monLit] at h; cases h
          · dsimp only [sunLit, monLit] at h; cases h
          · rw [hsc] at h; dsimp only [monLit] at h; cases h
        · refine ⟨Or.inr (Or.inr rfl), ?_⟩
          rintro (h | h | h)
          · rw [hmc] at h; cases h
          · dsimp only [sunLit] at h; cases h
          · rw [hsc] at h; cases h
      · rintro ⟨rfl | rfl | rfl, hnot⟩
        · exact Or.inl rfl
        · exact absurd (Or.inr (Or.inr rfl)) hnot
        · exact Or.inr rfl
  let U₂ : List (Literal (L_c.sum L_u) Unit) :=
    [monLit.compl.liftComp, sunLit.compl.liftComp, wALit, wVLit, nwyLit]
  let M₂ := mkM False False
  refine ⟨(uprojExec_iff _ _ _).mpr ⟨s₁, Relation.ReflTransGen.single hstep1, ?_⟩, ?_⟩
  · refine UProjReturn.retProj s₁ U₂ ?_ M₂ (mem_allModels M₂) S₁ (2 : Fin 3) ?_ ?_ ?_
      [monLit.compl, sunLit.compl] ?_ ?_
    · intro ℓ hℓ
      rw [UProjState.mem_allLits_iff]
      simp only [U₂, s₁, s₀, UProjState.init_uncompLits, UProjState.init_compLits,
        List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hℓ ⊢
      rcases hℓ with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr ⟨monLit.compl, Or.inl (Or.inl rfl), rfl⟩
      · exact Or.inr ⟨sunLit.compl, Or.inl (Or.inr (Or.inr rfl)), rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
    · rw [hconj_uncomp]; intro ℓ hℓ
      simp only [U₂, List.mem_cons, List.not_mem_nil, or_false] at hℓ
      rcases hℓ with rfl | rfl | rfl | rfl | rfl
      · rw [show monLit.compl = Literal.nrel (n := 0) true Fin.elim0 from Literal.compl_rel _ _]
        exact (hnrel0 M₂ S₁ true 2).mpr (fun h => h)
      · rw [show sunLit.compl = Literal.nrel (n := 0) false Fin.elim0 from Literal.compl_rel _ _]
        exact (hnrel0 M₂ S₁ false 2).mpr (fun h => h)
      · exact (hwA_iff M₂ S₁ 2).mpr (by change (0 : Fin 3) ≠ 2; decide)
      · exact (hwV_iff M₂ S₁ 2).mpr (by change (1 : Fin 3) ≠ 2; decide)
      · exact (hnwy_iff M₂ S₁ 2).mpr (by change ¬ ((2 : Fin 3) ≠ 2); decide)
    · simp only [s₁, s₀, UProjState.init_spec]
      rw [hΦ_iff]; rintro ⟨h | h, _, _⟩ <;> exact False.elim h
    · intro N _ T_u b hU₂
      rw [holdsProjClauses_iff, holdsCorrSets_iff]
      refine ⟨fun cl hcl => ?_, fun _ h => by simp [s₁, s₀] at h⟩
      simp only [s₁, s₀, UProjState.init_projClauses, List.mem_singleton] at hcl; subst hcl
      refine ⟨sunLit.compl, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      rw [hconj_uncomp] at hU₂
      exact (CompModel.modelsAt_iff N sunLit.compl.toFormula b).mp
        ((Literal.realize_liftComp N T_u sunLit.compl b).mp
          (hU₂ sunLit.compl.liftComp (by simp [U₂])))
    · intro ℓ hℓ
      rw [mem_trueCompLits_iff]; let : L_c.Structure (Fin 3) := M₂.struc
      rcases List.mem_cons.mp hℓ with rfl | hℓ'
      · exact ⟨by simp [s₁, s₀], by
          rw [Literal.realize_compl, hrel0_comp M₂ true 2]; exact fun h => h⟩
      · rw [List.mem_singleton] at hℓ'; subst hℓ'
        exact ⟨by simp [s₁, s₀], by
          rw [Literal.realize_compl, hrel0_comp M₂ false 2]; exact fun h => h⟩
    · intro N _ T_u b ⟨hcore, hnotΦ⟩
      apply hnotΦ; simp only [s₁, s₀, UProjState.init_spec]; rw [hΦ_iff]
      let : L_c.Structure N.carrier := N.struc
      rw [CompModel.modelsAt_iff, realize_conjLiterals_iff] at hcore
      have hnm : ¬ N.struc.RelMap (n := 0) true Fin.elim0 := by
        have h := hcore monLit.compl List.mem_cons_self
        rw [Literal.realize_compl] at h; exact (hrel0_comp N true b).not.mp h
      have hns : ¬ N.struc.RelMap (n := 0) false Fin.elim0 := by
        have h := hcore sunLit.compl (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        rw [Literal.realize_compl] at h; exact (hrel0_comp N false b).not.mp h
      rintro ⟨hm | hs, _, _⟩
      · exact absurd hm hnm
      · exact absurd hs hns
  · let M₃ := mkM True True
    let S₃ : L_u.Structure (Fin 3) :=
      { funMap := fun fn => PEmpty.elim fn
        RelMap := fun {n} r xs => match n, r with | 1, () => xs 0 = (0 : Fin 3) }
    refine ⟨M₃, S₃, (2 : Fin 3), ?_, ?_⟩
    · rw [hconj_uncomp]; intro ℓ hℓ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hℓ
      rcases hℓ with rfl | rfl | rfl
      · exact (hrel0 M₃ S₃ false 2).mpr trivial
      · exact (hwA_iff M₃ S₃ 2).mpr rfl
      · exact (hnwy_iff M₃ S₃ 2).mpr (by change ¬ ((2 : Fin 3) = 0); decide)
    · rw [hΦ_iff]; rintro ⟨_, hmon_wV, _⟩
      exact absurd (show (1 : Fin 3) = 0 from hmon_wV trivial) (by decide)

end Papers.arxiv_2504_16536
