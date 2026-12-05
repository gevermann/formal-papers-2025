module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mariami Gamsakhurdia, Matthias Baaz, Anela
   Lolic, "Skolemization and Decidability of the Bernays-Schoenfinkel Class in Goedel Logics",
   arXiv:2512.05772, https://arxiv.org/abs/2512.05772. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05772.PrelimProps
public import Papers.arxiv_2512_05772.Skolemization
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Herbrand's Theorem, Propositional Collapse, and BS-Class Corollaries

This module formalizes Section 5 (`Validity in the BS class`, `main.tex:967-1056`) of
`arXiv:2512.05772`.

## Main definitions

* `termConstants`, `formulaConstants`: finite lists of constant symbols occurring in a term or
  formula.
* `formulaUnaryRels`: finite list of unary relation symbols occurring in a formula.
* `atomCount`: upper bound on the number of atomic subformulas of a formula.
* `herbrandDisj`, `herbrandConj`: finite Herbrand disjunction / conjunction of ground constant
  instances of a quantifier-free matrix.

## Main results

* `valid_isExPrenex_iff_fin_const_domain`: constant-domain countermodel reduction (proof of
  Theorem 5, `main.tex:995-998`).
* `valid_exs_iff_valid_herbrandDisj`, `exists_herbrandDisj_of_isBSValid`: **Corollary 2(1)**
  (`cor`, `main.tex:1007-1008`): Herbrand's theorem for existential constant-only formulas and
  Skolemized BS formulas across all Gödel logics.
* `valid_qf_iff_VFin_of_infinite`, `valid_qf_iff_of_infinite`: finite-value collapse and
  coincidence of quantifier-free (propositional) validity across all infinite Gödel logics.
* `entails_bs_iff_of_infinite`, `valid_bs_iff_of_infinite`: sharp repaired **Corollary 2(2)**
  (`main.tex:1009-1011`) for validity and finite function-free universal premises, plus compiling
  counterexamples `not_cor2_unrestricted_gamma_fo` and `not_cor2_unrestricted_gamma_prop` showing
  that unrestricted `Γ` fails.
* `bs_sat₁_coincide`, `bs_valid_coincide_infinite`, `bs_valid_VFin_ssuperset_succ`,
  `bs_valid_VFin_ssuperset_infinite`: **Corollary 3** (`main.tex:1028-1035`).
* `bs_sat₁_eq_iInter_VFin`, `bs_valid_eq_iInter_VFin`: **Corollary 4** (`main.tex:1038-1050`).
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language

universe u v

/-! ### Syntactic extraction of constants, unary predicates, and atom counts -/

section SyntacticExtractors

variable {L : Language.{u, v}}

/-- Extract the list of constant symbols (0-ary function symbols) appearing in a term. -/
def termConstants {β : Type*} : L.Term β → List L.Constants
  | .var _ => []
  | @Term.func _ _ 0 c _ => [c]
  | @Term.func _ _ (k + 1) _ ts => (List.finRange (k + 1)).flatMap fun i ↦ termConstants (ts i)

/-- Extract the list of constant symbols appearing in a formula. -/
def formulaConstants {α : Type*} : ∀ {n : ℕ}, GFormula L α n → List L.Constants
  | _, .bot => []
  | _, .rel _ ts => (List.finRange _).flatMap fun i ↦ termConstants (ts i)
  | _, .and φ ψ => formulaConstants φ ++ formulaConstants ψ
  | _, .or φ ψ => formulaConstants φ ++ formulaConstants ψ
  | _, .imp φ ψ => formulaConstants φ ++ formulaConstants ψ
  | _, .all φ => formulaConstants φ
  | _, .ex φ => formulaConstants φ

/-- Extract the list of unary relation symbols (`L.Relations 1`) appearing in a formula. -/
def formulaUnaryRels {α : Type*} : ∀ {n : ℕ}, GFormula L α n → List (L.Relations 1)
  | _, .bot => []
  | _, @GFormula.rel _ _ _ 1 R _ => [R]
  | _, @GFormula.rel _ _ _ _ _ _ => []
  | _, .and φ ψ => formulaUnaryRels φ ++ formulaUnaryRels ψ
  | _, .or φ ψ => formulaUnaryRels φ ++ formulaUnaryRels ψ
  | _, .imp φ ψ => formulaUnaryRels φ ++ formulaUnaryRels ψ
  | _, .all φ => formulaUnaryRels φ
  | _, .ex φ => formulaUnaryRels φ

/-- Upper bound on the number of atomic subformulas occurring in a formula. -/
def atomCount {α : Type*} : ∀ {n : ℕ}, GFormula L α n → ℕ
  | _, .bot => 0
  | _, .rel _ _ => 1
  | _, .and φ ψ => atomCount φ + atomCount ψ
  | _, .or φ ψ => atomCount φ + atomCount ψ
  | _, .imp φ ψ => atomCount φ + atomCount ψ
  | _, .all φ => atomCount φ
  | _, .ex φ => atomCount φ

theorem mem_termConstants_const {β : Type*} (c : L.Constants) (ts : Fin 0 → L.Term β) :
    c ∈ termConstants (Term.func c ts) := by
  simp [termConstants]

theorem mem_formulaConstants_rel {α : Type*} {n k : ℕ} {R : L.Relations k}
    {ts : Fin k → L.Term (α ⊕ Fin n)} {i : Fin k} {c : L.Constants}
    (hc : c ∈ termConstants (ts i)) :
    c ∈ formulaConstants (GFormula.rel R ts) := by
  simp only [formulaConstants, List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨i, hc⟩

theorem mem_formulaUnaryRels_rel {α : Type*} {n : ℕ} (R : L.Relations 1)
    (ts : Fin 1 → L.Term (α ⊕ Fin n)) :
    R ∈ formulaUnaryRels (GFormula.rel R ts) := by
  simp [formulaUnaryRels]

@[simp] theorem termConstants_var {β : Type*} (x : β) :
    termConstants (Term.var x : L.Term β) = [] := by rfl
@[simp] theorem termConstants_const {β : Type*} (c : L.Constants) (ts : Fin 0 → L.Term β) :
    termConstants (Term.func c ts) = [c] := by rfl
@[simp] theorem termConstants_func_succ {β : Type*} {k : ℕ} (f : L.Functions (k + 1))
    (ts : Fin (k + 1) → L.Term β) :
    termConstants (Term.func f ts) =
      (List.finRange (k + 1)).flatMap fun i ↦ termConstants (ts i) := by
  rfl

@[simp] theorem formulaConstants_bot {α : Type*} {n : ℕ} :
    formulaConstants (GFormula.bot : GFormula L α n) = [] := by rfl
@[simp] theorem formulaConstants_rel {α : Type*} {n k : ℕ} (R : L.Relations k)
    (ts : Fin k → L.Term (α ⊕ Fin n)) :
    formulaConstants (GFormula.rel R ts) =
      (List.finRange k).flatMap fun i ↦ termConstants (ts i) := by
  rfl
@[simp] theorem formulaConstants_and {α : Type*} {n : ℕ} (φ ψ : GFormula L α n) :
    formulaConstants (φ.and ψ) = formulaConstants φ ++ formulaConstants ψ := by rfl
@[simp] theorem formulaConstants_or {α : Type*} {n : ℕ} (φ ψ : GFormula L α n) :
    formulaConstants (φ.or ψ) = formulaConstants φ ++ formulaConstants ψ := by rfl
@[simp] theorem formulaConstants_imp {α : Type*} {n : ℕ} (φ ψ : GFormula L α n) :
    formulaConstants (φ.imp ψ) = formulaConstants φ ++ formulaConstants ψ := by rfl
@[simp] theorem formulaConstants_all {α : Type*} {n : ℕ} (φ : GFormula L α (n + 1)) :
    formulaConstants φ.all = formulaConstants φ := by rfl
@[simp] theorem formulaConstants_ex {α : Type*} {n : ℕ} (φ : GFormula L α (n + 1)) :
    formulaConstants φ.ex = formulaConstants φ := by rfl

@[simp] theorem formulaUnaryRels_bot {α : Type*} {n : ℕ} :
    formulaUnaryRels (GFormula.bot : GFormula L α n) = [] := by rfl
@[simp] theorem formulaUnaryRels_rel_zero {α : Type*} {n : ℕ} (R : L.Relations 0)
    (ts : Fin 0 → L.Term (α ⊕ Fin n)) :
    formulaUnaryRels (GFormula.rel R ts) = [] := by rfl
@[simp] theorem formulaUnaryRels_rel_one {α : Type*} {n : ℕ} (R : L.Relations 1)
    (ts : Fin 1 → L.Term (α ⊕ Fin n)) :
    formulaUnaryRels (GFormula.rel R ts) = [R] := by rfl
@[simp] theorem formulaUnaryRels_rel_succ_succ {α : Type*} {n k : ℕ} (R : L.Relations (k + 2))
    (ts : Fin (k + 2) → L.Term (α ⊕ Fin n)) :
    formulaUnaryRels (GFormula.rel R ts) = [] := by rfl
@[simp] theorem formulaUnaryRels_and {α : Type*} {n : ℕ} (φ ψ : GFormula L α n) :
    formulaUnaryRels (φ.and ψ) = formulaUnaryRels φ ++ formulaUnaryRels ψ := by rfl
@[simp] theorem formulaUnaryRels_or {α : Type*} {n : ℕ} (φ ψ : GFormula L α n) :
    formulaUnaryRels (φ.or ψ) = formulaUnaryRels φ ++ formulaUnaryRels ψ := by rfl
@[simp] theorem formulaUnaryRels_imp {α : Type*} {n : ℕ} (φ ψ : GFormula L α n) :
    formulaUnaryRels (φ.imp ψ) = formulaUnaryRels φ ++ formulaUnaryRels ψ := by rfl
@[simp] theorem formulaUnaryRels_all {α : Type*} {n : ℕ} (φ : GFormula L α (n + 1)) :
    formulaUnaryRels φ.all = formulaUnaryRels φ := by rfl
@[simp] theorem formulaUnaryRels_ex {α : Type*} {n : ℕ} (φ : GFormula L α (n + 1)) :
    formulaUnaryRels φ.ex = formulaUnaryRels φ := by rfl

@[simp] theorem atomCount_bot {α : Type*} {n : ℕ} :
    atomCount (GFormula.bot : GFormula L α n) = 0 := by rfl
@[simp] theorem atomCount_rel {α : Type*} {n k : ℕ} (R : L.Relations k)
    (ts : Fin k → L.Term (α ⊕ Fin n)) :
    atomCount (GFormula.rel R ts) = 1 := by rfl
@[simp] theorem atomCount_and {α : Type*} {n : ℕ} (φ ψ : GFormula L α n) :
    atomCount (φ.and ψ) = atomCount φ + atomCount ψ := by rfl
@[simp] theorem atomCount_or {α : Type*} {n : ℕ} (φ ψ : GFormula L α n) :
    atomCount (φ.or ψ) = atomCount φ + atomCount ψ := by rfl
@[simp] theorem atomCount_imp {α : Type*} {n : ℕ} (φ ψ : GFormula L α n) :
    atomCount (φ.imp ψ) = atomCount φ + atomCount ψ := by rfl
@[simp] theorem atomCount_all {α : Type*} {n : ℕ} (φ : GFormula L α (n + 1)) :
    atomCount φ.all = atomCount φ := by rfl
@[simp] theorem atomCount_ex {α : Type*} {n : ℕ} (φ : GFormula L α (n + 1)) :
    atomCount φ.ex = atomCount φ := by rfl

theorem formulaConstants_alls {α : Type*} :
    ∀ {n : ℕ} (k : ℕ) (φ : GFormula L α (n + k)),
      formulaConstants (GFormula.alls k φ) = formulaConstants φ
  | _, 0, _ => by simp [GFormula.alls_zero]
  | _, k + 1, φ => by
    simp only [GFormula.alls_succ, formulaConstants_alls k φ.all, formulaConstants]

theorem formulaConstants_exs {α : Type*} :
    ∀ {n : ℕ} (k : ℕ) (φ : GFormula L α (n + k)),
      formulaConstants (GFormula.exs k φ) = formulaConstants φ
  | _, 0, _ => by simp [GFormula.exs_zero]
  | _, k + 1, φ => by
    simp only [GFormula.exs_succ, formulaConstants_exs k φ.ex, formulaConstants]

theorem isFuncFree_of_exs {n : ℕ} :
    ∀ (k : ℕ) {ψ : GFormula L Empty (n + k)},
      (GFormula.exs k ψ).IsFuncFree → ψ.IsFuncFree
  | 0, _, h => by simpa [GFormula.exs_zero] using h
  | k + 1, ψ, h =>
    GFormula.isFuncFree_ex_iff.mp (isFuncFree_of_exs k (by simpa [GFormula.exs_succ] using h))

theorem isFuncFree_of_alls {n : ℕ} :
    ∀ (k : ℕ) {ψ : GFormula L Empty (n + k)},
      (GFormula.alls k ψ).IsFuncFree → ψ.IsFuncFree
  | 0, _, h => by simpa [GFormula.alls_zero] using h
  | k + 1, ψ, h =>
    GFormula.isFuncFree_all_iff.mp (isFuncFree_of_alls k (by simpa [GFormula.alls_succ] using h))

/-- Evaluation helper for iterated existential quantifiers `GFormula.exs k φ`. -/
theorem eval_exs_eq_sSup {V : GoedelSet} {M : Type*} [Nonempty M] (I : GInterp L V M) :
    ∀ (k : ℕ) {n : ℕ} (v : Empty → M) (xs : Fin n → M) (φ : GFormula L Empty (n + k)),
      I.eval v xs (GFormula.exs k φ) =
        sSup (Set.range fun ys : Fin k → M ↦ I.eval v (Fin.append xs ys) φ)
  | 0, n, v, xs, φ => by
    simp only [GFormula.exs_zero]
    have hconst : (fun ys : Fin 0 → M ↦ I.eval v (Fin.append xs ys) φ) =
        fun _ ↦ I.eval v xs φ := by
      funext ys; congr 1; funext i; exact Fin.append_left xs ys i
    rw [hconst, Set.range_const, csSup_singleton]
  | k + 1, n, v, xs, φ => by
    simp only [GFormula.exs_succ]
    rw [eval_exs_eq_sSup I k v xs φ.ex]
    apply le_antisymm
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨ys, rfl⟩
      simp only [GInterp.eval_ex]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨u, rfl⟩
      have hmem : I.eval v (Fin.snoc (Fin.append xs ys) u) φ ∈
          Set.range fun zs : Fin (k + 1) → M ↦ I.eval v (Fin.append xs zs) φ := by
        refine ⟨Fin.snoc ys u, ?_⟩
        dsimp only; congr 1; funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · change Fin.append xs (Fin.snoc ys u) (Fin.last (n + k)) =
            Fin.snoc (α := fun _ ↦ M) (Fin.append xs ys) u (Fin.last (n + k))
          rw [Fin.snoc_last]
          have hlast : Fin.last (n + k) = Fin.natAdd n (Fin.last k) := by ext; simp
          rw [hlast, Fin.append_right, Fin.snoc_last]
        · change Fin.append xs (Fin.snoc ys u) j.castSucc =
            Fin.snoc (α := fun _ ↦ M) (Fin.append xs ys) u j.castSucc
          rw [Fin.snoc_castSucc]
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
          · have h1 : (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a := rfl
            rw [h1, Fin.append_left, Fin.append_left]
          · have h2 : (Fin.natAdd n b).castSucc = Fin.natAdd n b.castSucc := by ext; simp
            rw [h2, Fin.append_right, Fin.append_right, Fin.snoc_castSucc]
      exact le_csSup (V.bddAbove_range fun zs ↦ I.eval_mem _ _ _) hmem
    · refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨zs, rfl⟩
      have h1 : I.eval v (Fin.append xs zs) φ ≤
          I.eval v (Fin.append xs (Fin.init zs)) φ.ex := by
        simp only [GInterp.eval_ex]
        have hsnoc : Fin.append xs zs =
            Fin.snoc (Fin.append xs (Fin.init zs)) (zs (Fin.last k)) := by
          funext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · change Fin.append xs zs (Fin.last (n + k)) =
              Fin.snoc (α := fun _ ↦ M) (Fin.append xs (Fin.init zs))
                (zs (Fin.last k)) (Fin.last (n + k))
            rw [Fin.snoc_last]
            have hlast : Fin.last (n + k) = Fin.natAdd n (Fin.last k) := by ext; simp
            rw [hlast, Fin.append_right]
          · change Fin.append xs zs j.castSucc =
              Fin.snoc (α := fun _ ↦ M) (Fin.append xs (Fin.init zs))
                (zs (Fin.last k)) j.castSucc
            rw [Fin.snoc_castSucc]
            refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
            · have h1 : (Fin.castAdd k a).castSucc = Fin.castAdd (k + 1) a := rfl
              rw [h1, Fin.append_left, Fin.append_left]
            · have h2 : (Fin.natAdd n b).castSucc = Fin.natAdd n b.castSucc := by ext; simp
              rw [h2, Fin.append_right, Fin.append_right]; rfl
        rw [hsnoc]
        exact le_csSup (V.bddAbove_range fun u ↦ I.eval_mem _ _ _)
          (Set.mem_range_self (zs (Fin.last k)))
      exact le_trans h1
        (le_csSup (V.bddAbove_range fun ys ↦ I.eval_mem _ _ _)
          (Set.mem_range_self (Fin.init zs)))

/-- Strict-upper-bound characterization for `GFormula.bigOr`. -/
theorem eval_bigOr_lt_one_iff {V : GoedelSet} {M : Type*} [Nonempty M] (I : GInterp L V M)
    {n : ℕ} (v : Empty → M) (xs : Fin n → M) (l : List (GFormula L Empty n)) :
    I.eval v xs (GFormula.bigOr l) < 1 ↔ ∀ φ ∈ l, I.eval v xs φ < 1 := by
  induction l with
  | nil => simp [GFormula.bigOr_nil]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [GFormula.bigOr_singleton]
    | cons ψ tail =>
      simp only [GFormula.bigOr_cons_cons, GInterp.eval_or, max_lt_iff]
      rw [ih]
      simp only [List.mem_cons, forall_eq_or_imp]

end SyntacticExtractors

/-! ### Constant-domain restriction and Herbrand's Theorem (Corollary 2(1)) -/

section ConstantDomainHerbrand

variable {L : Language.{u, v}}

/-- Pull back a `V`-interpretation `I` on `M` to a finite constant domain `Fin (cs.length + 1)`
along the canonical interpretation map of constants `cs`. -/
private noncomputable def restrictToConsts {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp L V M) (cs : List L.Constants) :
    (Fin (cs.length + 1) → M) × GInterp L V (Fin (cs.length + 1)) := by
  classical
  let emb : Fin (cs.length + 1) → M := fun i ↦
    if h : i.1 < cs.length then I.funMap (cs[i.1]'h) Fin.elim0
    else Classical.arbitrary M
  let I' : GInterp L V (Fin (cs.length + 1)) :=
    { funMap := fun {k} f _ ↦
        match k, f with
        | 0, c =>
          if hex : ∃ i : Fin cs.length, cs[i.1] = c then
            ⟨(Classical.choose hex).1, by omega⟩
          else ⟨0, by omega⟩
        | _ + 1, _ => ⟨0, by omega⟩
      relMap := fun R xs ↦ I.relMap R (emb ∘ xs)
      relMap_mem := fun R xs ↦ I.relMap_mem R (emb ∘ xs) }
  exact (emb, I')

private theorem restrictToConsts_realizeTerm {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp L V M) (cs : List L.Constants) {n : ℕ} (xs : Fin n → Fin (cs.length + 1))
    {t : L.Term (Empty ⊕ Fin n)} (hff : GFormula.TermIsFuncFree t)
    (hcs : ∀ c ∈ termConstants t, c ∈ cs) :
    (restrictToConsts I cs).1
        ((restrictToConsts I cs).2.realizeTerm (Sum.elim Empty.elim xs) t) =
      I.realizeTerm (Sum.elim Empty.elim ((restrictToConsts I cs).1 ∘ xs)) t := by
  cases t with
  | var x =>
    cases x with
    | inl e => exact Empty.elim e
    | inr i => simp [GInterp.realizeTerm_var]
  | @func k f ts =>
    cases k with
    | zero =>
      have hf_mem : f ∈ cs := hcs f (mem_termConstants_const f ts)
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hf_mem
      have hex : ∃ i : Fin cs.length, cs[i.1] = f := ⟨⟨idx, hidx_lt⟩, hidx_eq⟩
      simp only [GInterp.realizeTerm_func, restrictToConsts]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hlt : (Classical.choose hex).1 < cs.length := (Classical.choose hex).2
      rw [dite_eq_left_of_eq_true (eq_true hlt), Classical.choose_spec hex]
      congr 1; funext i; exact Fin.elim0 i
    | succ k => exact False.elim (GFormula.not_termIsFuncFree_func_succ f ts hff)

private theorem restrictToConsts_eval_qf {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp L V M) (cs : List L.Constants) {n : ℕ} (xs : Fin n → Fin (cs.length + 1))
    {φ : GFormula L Empty n} (hqf : φ.IsQF) (hff : φ.IsFuncFree)
    (hcs : ∀ c ∈ formulaConstants φ, c ∈ cs) :
    (restrictToConsts I cs).2.eval Empty.elim xs φ =
      I.eval Empty.elim ((restrictToConsts I cs).1 ∘ xs) φ := by
  induction φ with
  | bot => simp [GInterp.eval_bot]
  | rel R ts =>
    simp only [GInterp.eval_rel]
    change I.relMap R ((restrictToConsts I cs).1 ∘ fun i ↦ _) = _
    congr 1; funext i
    exact restrictToConsts_realizeTerm I cs xs (GFormula.isFuncFree_rel_iff.mp hff i)
      (fun c hc ↦ hcs c (mem_formulaConstants_rel hc))
  | and a b ih₁ ih₂ =>
    simp only [GInterp.eval_and]
    rw [ih₁ xs (GFormula.isQF_and_iff.mp hqf).1 (GFormula.isFuncFree_and_iff.mp hff).1
          (fun c hc ↦ hcs c (by simp [formulaConstants, hc])),
        ih₂ xs (GFormula.isQF_and_iff.mp hqf).2 (GFormula.isFuncFree_and_iff.mp hff).2
          (fun c hc ↦ hcs c (by simp [formulaConstants, hc]))]
  | or a b ih₁ ih₂ =>
    simp only [GInterp.eval_or]
    rw [ih₁ xs (GFormula.isQF_or_iff.mp hqf).1 (GFormula.isFuncFree_or_iff.mp hff).1
          (fun c hc ↦ hcs c (by simp [formulaConstants, hc])),
        ih₂ xs (GFormula.isQF_or_iff.mp hqf).2 (GFormula.isFuncFree_or_iff.mp hff).2
          (fun c hc ↦ hcs c (by simp [formulaConstants, hc]))]
  | imp a b ih₁ ih₂ =>
    simp only [GInterp.eval_imp]
    rw [ih₁ xs (GFormula.isQF_imp_iff.mp hqf).1 (GFormula.isFuncFree_imp_iff.mp hff).1
          (fun c hc ↦ hcs c (by simp [formulaConstants, hc])),
        ih₂ xs (GFormula.isQF_imp_iff.mp hqf).2 (GFormula.isFuncFree_imp_iff.mp hff).2
          (fun c hc ↦ hcs c (by simp [formulaConstants, hc]))]
  | all a => exact False.elim (GFormula.not_isQF_all a hqf)
  | ex a => exact False.elim (GFormula.not_isQF_ex a hqf)

private theorem eval_restrictToConsts_le_of_isExPrenex {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp L V M) (cs : List L.Constants) {n : ℕ} (xs : Fin n → Fin (cs.length + 1))
    {φ : GFormula L Empty n} (hex : φ.IsExPrenex) (hff : φ.IsFuncFree)
    (hcs : ∀ c ∈ formulaConstants φ, c ∈ cs) :
    (restrictToConsts I cs).2.eval Empty.elim xs φ ≤
      I.eval Empty.elim ((restrictToConsts I cs).1 ∘ xs) φ := by
  induction hex with
  | of_isQF hqf => exact le_of_eq (restrictToConsts_eval_qf I cs xs hqf hff hcs)
  | @ex k ψ _ ih =>
    simp only [GInterp.eval_ex]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨u, rfl⟩
    have hcomp : (restrictToConsts I cs).1 ∘ Fin.snoc xs u =
        Fin.snoc ((restrictToConsts I cs).1 ∘ xs) ((restrictToConsts I cs).1 u) := by
      funext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
    refine le_trans (ih (Fin.snoc xs u) (GFormula.isFuncFree_ex_iff.mp hff) hcs) ?_
    rw [hcomp]
    exact le_csSup (V.bddAbove_range fun w ↦ I.eval_mem _ _ _)
      (Set.mem_range_self ((restrictToConsts I cs).1 u))

/-- **Constant-domain countermodel reduction** (proof of Theorem 5, `main.tex:995-998`):
a function-free purely existential sentence `φ` is valid in `G_V` iff it holds in every
`V`-interpretation whose domain is `Fin ((formulaConstants φ).length + 1)`. -/
theorem valid_isExPrenex_iff_fin_const_domain (V : GoedelSet) {φ : GSentence L}
    (hex : φ.IsExPrenex) (hff : φ.IsFuncFree) :
    Valid V φ ↔
      ∀ I : GInterp L V (Fin ((formulaConstants φ).length + 1)), I.evalSentence φ = 1 := by
  constructor
  · intro hval I
    have h1 := (valid_iff V φ).mp hval (ULift.{max u v} (Fin ((formulaConstants φ).length + 1)))
      (I.mapDomain (Equiv.ulift.{max u v}).symm)
    rwa [GInterp.evalSentence_mapDomain] at h1
  · intro hfin
    rw [valid_iff]
    intro M _ I
    let res := restrictToConsts I (formulaConstants φ)
    have h1 : res.2.evalSentence φ = 1 := hfin res.2
    have hle := eval_restrictToConsts_le_of_isExPrenex I (formulaConstants φ) Fin.elim0
      hex hff (fun _ h ↦ h)
    have helim : res.1 ∘ (Fin.elim0 : Fin 0 → Fin ((formulaConstants φ).length + 1)) =
        Fin.elim0 := funext fun i ↦ Fin.elim0 i
    rw [helim, ← GInterp.evalSentence_eq, ← GInterp.evalSentence_eq, h1] at hle
    exact le_antisymm (by rw [GInterp.evalSentence_eq]; exact I.eval_le_one _ _ _) hle

/-- All `k`-tuples of elements from a list `cs : List α`. -/
def listTuples {α : Type*} (cs : List α) : (k : ℕ) → List (Fin k → α)
  | 0 => [Fin.elim0]
  | k + 1 => (listTuples cs k).flatMap fun tup ↦ cs.map fun a ↦ Fin.snoc tup a

theorem mem_listTuples_iff {α : Type*} {cs : List α} :
    ∀ {k : ℕ} (f : Fin k → α), f ∈ listTuples cs k ↔ ∀ i, f i ∈ cs
  | 0, f => by
    simp only [listTuples, List.mem_singleton]
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ funext fun i ↦ Fin.elim0 i⟩
  | k + 1, f => by
    simp only [listTuples, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨tup, htup, a, ha, rfl⟩ i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa [Fin.snoc_last] using ha
      · simpa [Fin.snoc_castSucc] using (mem_listTuples_iff tup).mp htup j
    · intro hf
      refine ⟨Fin.init f, (mem_listTuples_iff (Fin.init f)).mpr (fun j ↦ hf j.castSucc),
        f (Fin.last k), hf (Fin.last k), ?_⟩
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc, Fin.init]

/-- Ground instance of `ψ : GFormula L Empty k` substituting a tuple of constants `τ`. -/
def instConsts {k : ℕ} (ψ : GFormula L Empty k) (τ : Fin k → L.Constants) : GSentence L :=
  GFormula.subst (Sum.elim Empty.elim fun i ↦ Term.func (τ i) Fin.elim0) ψ

theorem isQF_instConsts {k : ℕ} {ψ : GFormula L Empty k} (hqf : ψ.IsQF)
    (τ : Fin k → L.Constants) : (instConsts ψ τ).IsQF :=
  GFormula.isQF_subst hqf

theorem eval_instConsts {V : GoedelSet} {M : Type*} [Nonempty M] (I : GInterp L V M)
    {k : ℕ} (ψ : GFormula L Empty k) (τ : Fin k → L.Constants) :
    I.evalSentence (instConsts ψ τ) =
      I.eval Empty.elim (fun i ↦ I.funMap (τ i) Fin.elim0) ψ := by
  rw [GInterp.evalSentence_eq, instConsts, GInterp.eval_subst]
  congr 1
  · funext e; exact Empty.elim e
  · funext i
    simp only [Sum.elim_inr, GInterp.realizeTerm_func]
    congr 1; funext j; exact Fin.elim0 j

/-- The finite Herbrand disjunction `⋁_{τ : Fin k → cs} ψ(τ)` for an existential matrix `ψ`. -/
def herbrandDisj (cs : List L.Constants) {k : ℕ} (ψ : GFormula L Empty k) : GSentence L :=
  GFormula.bigOr ((listTuples cs k).map (instConsts ψ))

theorem evalSentence_herbrandDisj_lt_one_iff {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp L V M) (cs : List L.Constants) {k : ℕ} (ψ : GFormula L Empty k) :
    I.evalSentence (herbrandDisj cs ψ) < 1 ↔
      ∀ τ ∈ listTuples cs k, I.evalSentence (instConsts ψ τ) < 1 := by
  rw [GInterp.evalSentence_eq, herbrandDisj, eval_bigOr_lt_one_iff]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    ← GInterp.evalSentence_eq]

theorem isQF_herbrandDisj (cs : List L.Constants) {k : ℕ} {ψ : GFormula L Empty k}
    (hqf : ψ.IsQF) : (herbrandDisj cs ψ).IsQF :=
  GFormula.isQF_bigOr (by
    intro χ hχ; rcases List.mem_map.mp hχ with ⟨τ, _, rfl⟩; exact isQF_instConsts hqf τ)

/-- The finite Herbrand conjunction `⋀_{τ : Fin k → cs} ψ(τ)` for a universal matrix `ψ`. -/
def herbrandConj (cs : List L.Constants) {k : ℕ} (ψ : GFormula L Empty k) : GSentence L :=
  GFormula.bigAnd ((listTuples cs k).map (instConsts ψ))

theorem isQF_herbrandConj (cs : List L.Constants) {k : ℕ} {ψ : GFormula L Empty k}
    (hqf : ψ.IsQF) : (herbrandConj cs ψ).IsQF :=
  GFormula.isQF_bigAnd (by
    intro χ hχ; rcases List.mem_map.mp hχ with ⟨τ, _, rfl⟩; exact isQF_instConsts hqf τ)

/-- **Corollary 2(1) (Herbrand's Theorem for existential constant-only formulas)**
(`cor`, `main.tex:1007-1008`): for EVERY Gödel logic `G_V`, a function-free existential sentence
`∃ y_1 … y_k, ψ(y_1, …, y_k)` (over any nonempty constant list `cs` covering `ψ`) is valid in
`G_V` if and only if its finite Herbrand disjunction `herbrandDisj cs ψ` is valid in `G_V`. -/
theorem valid_exs_iff_valid_herbrandDisj (V : GoedelSet) (cs : List L.Constants)
    (hcs_ne : cs ≠ []) {k : ℕ} {ψ : GFormula L Empty k}
    (hqf : ψ.IsQF) (hff : ψ.IsFuncFree)
    (hcs : ∀ c ∈ formulaConstants ψ, c ∈ cs) :
    Valid V (GFormula.exs k (GFormula.castBound (Nat.zero_add k).symm ψ)) ↔
      Valid V (herbrandDisj cs ψ) := by
  have hpos : 0 < cs.length := List.length_pos_iff.mpr hcs_ne
  constructor
  · intro hval
    rw [valid_iff]
    intro M _ I
    by_contra hne
    have hlt : I.evalSentence (herbrandDisj cs ψ) < 1 :=
      lt_of_le_of_ne (by rw [GInterp.evalSentence_eq]; exact I.eval_le_one _ _ _) hne
    rw [GInterp.evalSentence_eq, herbrandDisj, eval_bigOr_lt_one_iff] at hlt
    classical
    let emb : Fin cs.length → M := fun i ↦ I.funMap (cs[i.1]) Fin.elim0
    let I' : GInterp L V (Fin cs.length) :=
      { funMap := fun {r} f _ ↦
          match r, f with
          | 0, c =>
            if hex : ∃ i : Fin cs.length, cs[i.1] = c then Classical.choose hex
            else ⟨0, hpos⟩
          | _ + 1, _ => ⟨0, hpos⟩
        relMap := fun R xs ↦ I.relMap R (emb ∘ xs)
        relMap_mem := fun R xs ↦ I.relMap_mem R (emb ∘ xs) }
    have : Nonempty (Fin cs.length) := ⟨⟨0, hpos⟩⟩
    have : Nonempty (ULift.{max u v} (Fin cs.length)) := ⟨⟨⟨0, hpos⟩⟩⟩
    have hfin1 := (valid_iff V _).mp hval (ULift.{max u v} (Fin cs.length))
      (I'.mapDomain (Equiv.ulift.{max u v}).symm)
    rw [GInterp.evalSentence_mapDomain, GInterp.evalSentence_eq, eval_exs_eq_sSup] at hfin1
    have hreal : ∀ {n : ℕ} (xs : Fin n → Fin cs.length) {t : L.Term (Empty ⊕ Fin n)},
        GFormula.TermIsFuncFree t → (∀ c ∈ termConstants t, c ∈ cs) →
        emb (I'.realizeTerm (Sum.elim Empty.elim xs) t) =
          I.realizeTerm (Sum.elim Empty.elim (emb ∘ xs)) t := by
      intro n xs t ht hct
      cases t with
      | var x =>
        cases x with
        | inl e => exact Empty.elim e
        | inr i => simp [GInterp.realizeTerm_var]
      | @func r f ts =>
        cases r with
        | zero =>
          obtain ⟨idx, hidx_lt, hidx_eq⟩ :=
            List.getElem_of_mem (hct f (mem_termConstants_const f ts))
          have hex : ∃ i : Fin cs.length, cs[i.1] = f := ⟨⟨idx, hidx_lt⟩, hidx_eq⟩
          simp only [GInterp.realizeTerm_func, I', emb]
          rw [dite_eq_left_of_eq_true (eq_true hex), Classical.choose_spec hex]
          congr 1; funext i; exact Fin.elim0 i
        | succ r => exact False.elim (GFormula.not_termIsFuncFree_func_succ f ts ht)
    have heval_I' : ∀ {n : ℕ} (xs : Fin n → Fin cs.length) {χ : GFormula L Empty n},
        χ.IsQF → χ.IsFuncFree → (∀ c ∈ formulaConstants χ, c ∈ cs) →
        I'.eval Empty.elim xs χ = I.eval Empty.elim (emb ∘ xs) χ := by
      intro n xs χ hχq hχf hχc
      induction χ with
      | bot => simp [GInterp.eval_bot]
      | rel R ts =>
        simp only [GInterp.eval_rel]
        change I.relMap R (emb ∘ fun i ↦ _) = _
        congr 1; funext i
        exact hreal xs (GFormula.isFuncFree_rel_iff.mp hχf i)
          (fun c hc ↦ hχc c (mem_formulaConstants_rel hc))
      | and a b ih₁ ih₂ =>
        simp only [GInterp.eval_and]
        rw [ih₁ xs (GFormula.isQF_and_iff.mp hχq).1 (GFormula.isFuncFree_and_iff.mp hχf).1
              (fun c hc ↦ hχc c (by simp [formulaConstants, hc])),
            ih₂ xs (GFormula.isQF_and_iff.mp hχq).2 (GFormula.isFuncFree_and_iff.mp hχf).2
              (fun c hc ↦ hχc c (by simp [formulaConstants, hc]))]
      | or a b ih₁ ih₂ =>
        simp only [GInterp.eval_or]
        rw [ih₁ xs (GFormula.isQF_or_iff.mp hχq).1 (GFormula.isFuncFree_or_iff.mp hχf).1
              (fun c hc ↦ hχc c (by simp [formulaConstants, hc])),
            ih₂ xs (GFormula.isQF_or_iff.mp hχq).2 (GFormula.isFuncFree_or_iff.mp hχf).2
              (fun c hc ↦ hχc c (by simp [formulaConstants, hc]))]
      | imp a b ih₁ ih₂ =>
        simp only [GInterp.eval_imp]
        rw [ih₁ xs (GFormula.isQF_imp_iff.mp hχq).1 (GFormula.isFuncFree_imp_iff.mp hχf).1
              (fun c hc ↦ hχc c (by simp [formulaConstants, hc])),
            ih₂ xs (GFormula.isQF_imp_iff.mp hχq).2 (GFormula.isFuncFree_imp_iff.mp hχf).2
              (fun c hc ↦ hχc c (by simp [formulaConstants, hc]))]
      | all a => exact False.elim (GFormula.not_isQF_all a hχq)
      | ex a => exact False.elim (GFormula.not_isQF_ex a hχq)
    have hmax_lt : ∀ ys : Fin k → Fin cs.length,
        I'.eval Empty.elim (Fin.append Fin.elim0 ys)
          (GFormula.castBound (Nat.zero_add k).symm ψ) < 1 := by
      intro ys
      rw [GInterp.eval_castBound, heval_I' _ hqf hff hcs]
      let τ : Fin k → L.Constants := fun i ↦
        cs[((Fin.append Fin.elim0 ys ∘ Fin.cast (Nat.zero_add k).symm) i).1]
      have hτ_mem : τ ∈ listTuples cs k :=
        (mem_listTuples_iff τ).mpr (fun i ↦ List.getElem_mem _)
      have hinst_lt := hlt (instConsts ψ τ) (List.mem_map.mpr ⟨τ, hτ_mem, rfl⟩)
      rw [← GInterp.evalSentence_eq, eval_instConsts] at hinst_lt
      exact hinst_lt
    let S : Finset ℝ := Finset.univ.image fun ys : Fin k → Fin cs.length ↦
      I'.eval Empty.elim (Fin.append Fin.elim0 ys)
        (GFormula.castBound (Nat.zero_add k).symm ψ)
    have hSne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ fun _ ↦ ⟨0, hpos⟩)⟩
    have hrange : Set.range (fun ys : Fin k → Fin cs.length ↦
        I'.eval Empty.elim (Fin.append Fin.elim0 ys)
          (GFormula.castBound (Nat.zero_add k).symm ψ)) = (S : Set ℝ) := by
      ext x; simp [S]
    rw [hrange] at hfin1
    have hle : sSup (S : Set ℝ) ≤ S.max' hSne := csSup_le hSne (fun x hx ↦ S.le_max' x hx)
    obtain ⟨ys₀, _, hys₀⟩ := Finset.mem_image.mp (S.max'_mem hSne)
    linarith [hmax_lt ys₀]
  · intro hval
    rw [valid_iff]
    intro M _ I
    have h1 := (valid_iff V _).mp hval M I
    rw [GInterp.evalSentence_eq, herbrandDisj] at h1
    by_contra hne
    have hlt : I.evalSentence (GFormula.exs k (GFormula.castBound (Nat.zero_add k).symm ψ)) < 1 :=
      lt_of_le_of_ne (by rw [GInterp.evalSentence_eq]; exact I.eval_le_one _ _ _) hne
    rw [GInterp.evalSentence_eq, eval_exs_eq_sSup] at hlt
    have hdisj_lt : I.eval Empty.elim Fin.elim0 (GFormula.bigOr
        ((listTuples cs k).map (instConsts ψ))) < 1 := by
      rw [eval_bigOr_lt_one_iff]
      intro χ hχ
      rcases List.mem_map.mp hχ with ⟨τ, _, rfl⟩
      rw [← GInterp.evalSentence_eq, eval_instConsts]
      let ys : Fin k → M := fun i ↦ I.funMap (τ i) Fin.elim0
      have heq : I.eval Empty.elim (Fin.append Fin.elim0 ys)
          (GFormula.castBound (Nat.zero_add k).symm ψ) = I.eval Empty.elim ys ψ := by
        rw [GInterp.eval_castBound]
        congr 1; funext i
        have hcast : Fin.cast (Nat.zero_add k).symm i = Fin.natAdd 0 i := by ext; simp
        simp only [Function.comp_apply, hcast, Fin.append_right]
      exact lt_of_le_of_lt (heq ▸ le_csSup (V.bddAbove_range fun zs ↦ I.eval_mem _ _ _)
        (Set.mem_range_self ys)) hlt
    linarith

/-- **Herbrand's theorem for every BS sentence** (via Lemma 3 + Corollary 2(1),
`main.tex:989-1008`): for any BS sentence `φ`, there exists a quantifier-free sentence
`H` in `skolemExpansion L` (a finite Herbrand disjunction of ground instances of the Skolemized
matrix) such that `Valid V φ ↔ Valid V H` simultaneously for ALL Gödel sets `V`. -/
theorem exists_herbrandDisj_of_isBSValid {φ : GSentence L} (hbs : φ.IsBSValid) :
    ∃ H : GSentence (skolemExpansion L), H.IsQF ∧
      ∀ V : GoedelSet, Valid V φ ↔ Valid V H := by
  have hpre : φ.IsPrenex := hbs.isPrenex
  have hex : (skolemValid φ).IsExPrenex := isExPrenex_skolemValid hpre
  have hff : (skolemValid φ).IsFuncFree := isFuncFree_skolemValid_of_isBSValid hbs
  rcases GFormula.isExPrenex_iff_exists.mp hex with ⟨k, ψ, hqf, hEq⟩
  let ψ' : GFormula (skolemExpansion L) Empty k := GFormula.castBound (Nat.zero_add k) ψ
  have hψ'_qf : ψ'.IsQF := GFormula.isQF_castBound _ hqf
  have hψ'_ff : ψ'.IsFuncFree :=
    GFormula.isFuncFree_castBound _ (isFuncFree_of_exs k (hEq ▸ hff))
  let c₀ : (skolemExpansion L).Constants := skolemFunc L 0 0
  let cs : List (skolemExpansion L).Constants := c₀ :: formulaConstants ψ'
  refine ⟨herbrandDisj cs ψ', isQF_herbrandDisj cs hψ'_qf, fun V ↦ ?_⟩
  rw [valid_prenex_iff_skolemValid V hpre, hEq]
  have hcast : GFormula.castBound (Nat.zero_add k).symm ψ' = ψ := by
    simp only [ψ', GFormula.castBound_castBound, GFormula.castBound_rfl]
  rw [← hcast]
  exact valid_exs_iff_valid_herbrandDisj V cs (List.cons_ne_nil _ _) hψ'_qf hψ'_ff
    (fun c hc ↦ List.mem_cons_of_mem c₀ hc)

end ConstantDomainHerbrand

/-! ### Propositional finite-value collapse and coincidence across infinite Gödel logics -/

section PropositionalCollapse

variable {L : Language.{u, v}}

/-- Finite set of truth values assigned to atomic subformulas of a sentence under `I`. -/
private noncomputable def atomVals {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp L V M) : GSentence L → Finset ℝ
  | .bot => ∅
  | .rel R ts => {I.eval Empty.elim Fin.elim0 (.rel R ts)}
  | .and a b => atomVals I a ∪ atomVals I b
  | .or a b => atomVals I a ∪ atomVals I b
  | .imp a b => atomVals I a ∪ atomVals I b
  | .all _ => ∅
  | .ex _ => ∅

private theorem atomVals_subset_V {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp L V M) : ∀ φ : GSentence L, (atomVals I φ : Set ℝ) ⊆ V
  | .bot => by simp [atomVals]
  | .rel R ts => by
    simp only [atomVals, Finset.coe_singleton, Set.singleton_subset_iff]
    exact I.eval_mem Empty.elim Fin.elim0 (.rel R ts)
  | .and a b => by
    simp only [atomVals, Finset.coe_union]
    exact Set.union_subset (atomVals_subset_V I a) (atomVals_subset_V I b)
  | .or a b => by
    simp only [atomVals, Finset.coe_union]
    exact Set.union_subset (atomVals_subset_V I a) (atomVals_subset_V I b)
  | .imp a b => by
    simp only [atomVals, Finset.coe_union]
    exact Set.union_subset (atomVals_subset_V I a) (atomVals_subset_V I b)
  | .all _ => by simp [atomVals]
  | .ex _ => by simp [atomVals]

private theorem atomVals_card_le {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp L V M) : ∀ φ : GSentence L, (atomVals I φ).card ≤ atomCount φ
  | .bot => by simp [atomVals, atomCount]
  | .rel _ _ => by simp [atomVals, atomCount]
  | .and a b => by
    simp only [atomVals, atomCount]
    exact le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add (atomVals_card_le I a) (atomVals_card_le I b))
  | .or a b => by
    simp only [atomVals, atomCount]
    exact le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add (atomVals_card_le I a) (atomVals_card_le I b))
  | .imp a b => by
    simp only [atomVals, atomCount]
    exact le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add (atomVals_card_le I a) (atomVals_card_le I b))
  | .all _ => by simp [atomVals, atomCount]
  | .ex _ => by simp [atomVals, atomCount]

private theorem eval_mem_of_atomVals_subset {V : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp L V M) (S : Finset ℝ) (h0 : (0 : ℝ) ∈ S) (h1 : (1 : ℝ) ∈ S) :
    ∀ {φ : GSentence L}, φ.IsQF → atomVals I φ ⊆ S →
      I.eval Empty.elim Fin.elim0 φ ∈ S
  | .bot, _, _ => by simpa [GInterp.eval_bot] using h0
  | .rel R ts, _, hsub => hsub (by simp [atomVals])
  | .and a b, hqf, hsub => by
    simp only [atomVals] at hsub
    simp only [GInterp.eval_and]
    have ha := eval_mem_of_atomVals_subset I S h0 h1 (GFormula.isQF_and_iff.mp hqf).1
      (Finset.union_subset_left hsub)
    have hb := eval_mem_of_atomVals_subset I S h0 h1 (GFormula.isQF_and_iff.mp hqf).2
      (Finset.union_subset_right hsub)
    rcases le_total (I.eval Empty.elim Fin.elim0 a) (I.eval Empty.elim Fin.elim0 b) with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  | .or a b, hqf, hsub => by
    simp only [atomVals] at hsub
    simp only [GInterp.eval_or]
    have ha := eval_mem_of_atomVals_subset I S h0 h1 (GFormula.isQF_or_iff.mp hqf).1
      (Finset.union_subset_left hsub)
    have hb := eval_mem_of_atomVals_subset I S h0 h1 (GFormula.isQF_or_iff.mp hqf).2
      (Finset.union_subset_right hsub)
    rcases le_total (I.eval Empty.elim Fin.elim0 a) (I.eval Empty.elim Fin.elim0 b) with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  | .imp a b, hqf, hsub => by
    simp only [atomVals] at hsub
    simp only [GInterp.eval_imp]
    have hb := eval_mem_of_atomVals_subset I S h0 h1 (GFormula.isQF_imp_iff.mp hqf).2
      (Finset.union_subset_right hsub)
    by_cases hle : I.eval Empty.elim Fin.elim0 a ≤ I.eval Empty.elim Fin.elim0 b
    · rwa [goedelImp_of_le hle]
    · rwa [goedelImp_of_gt (lt_of_not_ge hle)]
  | .all a, hqf, _ => False.elim (GFormula.not_isQF_all a hqf)
  | .ex a, hqf, _ => False.elim (GFormula.not_isQF_ex a hqf)

/-- Evaluation preservation for quantifier-free sentences under an order isomorphism on a finite
set of truth values containing `0`, `1`, and all atomic values of the sentence. -/
private theorem eval_orderIso_qf {V V' W W' : GoedelSet} {M : Type*} [Nonempty M]
    (I : GInterp L V M) (I' : GInterp L V' M) (e : W ≃o W') (S : Finset ℝ)
    (hW : W.carrier = (S : Set ℝ)) (h0S : (0 : ℝ) ∈ S) (h1S : (1 : ℝ) ∈ S)
    (he0 : (e ⟨0, W.zero_mem⟩ : ℝ) = 0) (he1 : (e ⟨1, W.one_mem⟩ : ℝ) = 1)
    (hreal : ∀ (v : Empty ⊕ Fin 0 → M) (t : L.Term (Empty ⊕ Fin 0)),
      I'.realizeTerm v t = I.realizeTerm v t)
    (hrel : ∀ {k : ℕ} (R : L.Relations k) (xs : Fin k → M) (h : I.relMap R xs ∈ W),
      I'.relMap R xs = (e ⟨I.relMap R xs, h⟩ : ℝ)) :
    ∀ {χ : GSentence L} (hχqf : χ.IsQF) (hχsub : atomVals I χ ⊆ S),
      I'.eval Empty.elim Fin.elim0 χ =
        (e ⟨I.eval Empty.elim Fin.elim0 χ, by
          change I.eval Empty.elim Fin.elim0 χ ∈ W.carrier
          rw [hW]
          exact eval_mem_of_atomVals_subset I S h0S h1S hχqf hχsub⟩ : ℝ)
  | .bot, _, _ => by
    simp only [GInterp.eval_bot]
    exact he0.symm
  | .rel R ts, _, hsub => by
    simp only [GInterp.eval_rel, hreal]
    have hmem : I.relMap R (fun i ↦ I.realizeTerm (Sum.elim Empty.elim Fin.elim0) (ts i)) ∈ W := by
      have hS : I.eval Empty.elim Fin.elim0 (GFormula.rel R ts) ∈ S := hsub (by simp [atomVals])
      rw [GInterp.eval_rel] at hS
      change _ ∈ W.carrier; rw [hW]; exact hS
    exact hrel R _ hmem
  | .and a b, hqf', hsub => by
    simp only [atomVals] at hsub
    simp only [GInterp.eval_and]
    have ha : I.eval Empty.elim Fin.elim0 a ∈ W := by
      change _ ∈ W.carrier; rw [hW]
      exact eval_mem_of_atomVals_subset I S h0S h1S (GFormula.isQF_and_iff.mp hqf').1
        (Finset.union_subset_left hsub)
    have hb : I.eval Empty.elim Fin.elim0 b ∈ W := by
      change _ ∈ W.carrier; rw [hW]
      exact eval_mem_of_atomVals_subset I S h0S h1S (GFormula.isQF_and_iff.mp hqf').2
        (Finset.union_subset_right hsub)
    rw [eval_orderIso_qf I I' e S hW h0S h1S he0 he1 hreal hrel
          (GFormula.isQF_and_iff.mp hqf').1 (Finset.union_subset_left hsub),
        eval_orderIso_qf I I' e S hW h0S h1S he0 he1 hreal hrel
          (GFormula.isQF_and_iff.mp hqf').2 (Finset.union_subset_right hsub)]
    rcases le_total (I.eval Empty.elim Fin.elim0 a) (I.eval Empty.elim Fin.elim0 b) with h | h
    · have h' : (e ⟨I.eval Empty.elim Fin.elim0 a, ha⟩ : ℝ) ≤
          (e ⟨I.eval Empty.elim Fin.elim0 b, hb⟩ : ℝ) := e.map_rel_iff.mpr h
      rw [min_eq_left h']
      exact congrArg (fun w ↦ (e w : ℝ)) (Subtype.ext (min_eq_left h).symm)
    · have h' : (e ⟨I.eval Empty.elim Fin.elim0 b, hb⟩ : ℝ) ≤
          (e ⟨I.eval Empty.elim Fin.elim0 a, ha⟩ : ℝ) := e.map_rel_iff.mpr h
      rw [min_eq_right h']
      exact congrArg (fun w ↦ (e w : ℝ)) (Subtype.ext (min_eq_right h).symm)
  | .or a b, hqf', hsub => by
    simp only [atomVals] at hsub
    simp only [GInterp.eval_or]
    have ha : I.eval Empty.elim Fin.elim0 a ∈ W := by
      change _ ∈ W.carrier; rw [hW]
      exact eval_mem_of_atomVals_subset I S h0S h1S (GFormula.isQF_or_iff.mp hqf').1
        (Finset.union_subset_left hsub)
    have hb : I.eval Empty.elim Fin.elim0 b ∈ W := by
      change _ ∈ W.carrier; rw [hW]
      exact eval_mem_of_atomVals_subset I S h0S h1S (GFormula.isQF_or_iff.mp hqf').2
        (Finset.union_subset_right hsub)
    rw [eval_orderIso_qf I I' e S hW h0S h1S he0 he1 hreal hrel
          (GFormula.isQF_or_iff.mp hqf').1 (Finset.union_subset_left hsub),
        eval_orderIso_qf I I' e S hW h0S h1S he0 he1 hreal hrel
          (GFormula.isQF_or_iff.mp hqf').2 (Finset.union_subset_right hsub)]
    rcases le_total (I.eval Empty.elim Fin.elim0 a) (I.eval Empty.elim Fin.elim0 b) with h | h
    · have h' : (e ⟨I.eval Empty.elim Fin.elim0 a, ha⟩ : ℝ) ≤
          (e ⟨I.eval Empty.elim Fin.elim0 b, hb⟩ : ℝ) := e.map_rel_iff.mpr h
      rw [max_eq_right h']
      exact congrArg (fun w ↦ (e w : ℝ)) (Subtype.ext (max_eq_right h).symm)
    · have h' : (e ⟨I.eval Empty.elim Fin.elim0 b, hb⟩ : ℝ) ≤
          (e ⟨I.eval Empty.elim Fin.elim0 a, ha⟩ : ℝ) := e.map_rel_iff.mpr h
      rw [max_eq_left h']
      exact congrArg (fun w ↦ (e w : ℝ)) (Subtype.ext (max_eq_left h).symm)
  | .imp a b, hqf', hsub => by
    simp only [atomVals] at hsub
    simp only [GInterp.eval_imp]
    have ha : I.eval Empty.elim Fin.elim0 a ∈ W := by
      change _ ∈ W.carrier; rw [hW]
      exact eval_mem_of_atomVals_subset I S h0S h1S (GFormula.isQF_imp_iff.mp hqf').1
        (Finset.union_subset_left hsub)
    have hb : I.eval Empty.elim Fin.elim0 b ∈ W := by
      change _ ∈ W.carrier; rw [hW]
      exact eval_mem_of_atomVals_subset I S h0S h1S (GFormula.isQF_imp_iff.mp hqf').2
        (Finset.union_subset_right hsub)
    rw [eval_orderIso_qf I I' e S hW h0S h1S he0 he1 hreal hrel
          (GFormula.isQF_imp_iff.mp hqf').1 (Finset.union_subset_left hsub),
        eval_orderIso_qf I I' e S hW h0S h1S he0 he1 hreal hrel
          (GFormula.isQF_imp_iff.mp hqf').2 (Finset.union_subset_right hsub)]
    by_cases h : I.eval Empty.elim Fin.elim0 a ≤ I.eval Empty.elim Fin.elim0 b
    · have h' : (e ⟨I.eval Empty.elim Fin.elim0 a, ha⟩ : ℝ) ≤
          (e ⟨I.eval Empty.elim Fin.elim0 b, hb⟩ : ℝ) := e.map_rel_iff.mpr h
      rw [goedelImp_of_le h']
      exact he1.symm.trans (congrArg (fun w ↦ (e w : ℝ)) (Subtype.ext (goedelImp_of_le h).symm))
    · have hgt : I.eval Empty.elim Fin.elim0 b < I.eval Empty.elim Fin.elim0 a := lt_of_not_ge h
      have hgt' : (e ⟨I.eval Empty.elim Fin.elim0 b, hb⟩ : ℝ) <
          (e ⟨I.eval Empty.elim Fin.elim0 a, ha⟩ : ℝ) := e.strictMono hgt
      rw [goedelImp_of_gt hgt']
      exact congrArg (fun w ↦ (e w : ℝ)) (Subtype.ext (goedelImp_of_gt hgt).symm)
  | .all a, hqf', _ => False.elim (GFormula.not_isQF_all a hqf')
  | .ex a, hqf', _ => False.elim (GFormula.not_isQF_ex a hqf')

/-- **Propositional finite-value transfer**: if a quantifier-free sentence `φ` has a
countermodel in some Gödel set `V`, then it has a countermodel in every Gödel set `V'` that is
either infinite or has at least `atomCount φ + 2` elements. -/
theorem not_valid_qf_transfer {V V' : GoedelSet} {φ : GSentence L} (hqf : φ.IsQF)
    (hnot : ¬Valid V φ) (hsize : V'.carrier.Infinite ∨ atomCount φ + 2 ≤ V'.carrier.ncard) :
    ¬Valid V' φ := by
  classical
  rw [valid_iff] at hnot ⊢
  push Not at hnot
  rcases hnot with ⟨M, hM, I, hne⟩
  let S : Finset ℝ := insert 0 (insert 1 (atomVals I φ))
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self 0 _
  have h1S : (1 : ℝ) ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hS_sub_V : (S : Set ℝ) ⊆ V := by
    intro x hx
    simp only [S, Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | rfl | h
    · exact V.zero_mem
    · exact V.one_mem
    · exact atomVals_subset_V I φ h
  let W : GoedelSet :=
    { carrier := (S : Set ℝ)
      isClosed := S.finite_toSet.isClosed
      subset_Icc := hS_sub_V.trans V.subset_Icc
      zero_mem := h0S
      one_mem := h1S }
  have hWcard_ge2 : 2 ≤ W.carrier.ncard := by
    have hsub2 : ({0, 1} : Set ℝ) ⊆ W.carrier := by
      rintro x (rfl | rfl)
      · exact h0S
      · exact h1S
    have := Set.ncard_le_ncard hsub2 S.finite_toSet
    rwa [Set.ncard_pair (zero_ne_one (α := ℝ))] at this
  have hWcard_le : W.carrier.ncard ≤ atomCount φ + 2 := by
    change (S : Set ℝ).ncard ≤ atomCount φ + 2
    rw [Set.ncard_coe_finset]
    calc S.card ≤ (insert 1 (atomVals I φ)).card + 1 := Finset.card_insert_le _ _
      _ ≤ (atomVals I φ).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ atomCount φ + 2 := by linarith [atomVals_card_le I φ]
  set m := W.carrier.ncard
  have hV'_sub : ∃ W' : GoedelSet, (W' : Set ℝ) ⊆ V' ∧ W'.carrier.Finite ∧
      W'.carrier.ncard = m := by
    have hmid_ge : ∃ T : Set ℝ, T ⊆ V'.carrier \ {0, 1} ∧ T.Finite ∧ T.ncard = m - 2 := by
      rcases hsize with hinf | hge
      · exact (hinf.sdiff ((Set.finite_singleton 0).union
          (Set.finite_singleton 1))).exists_subset_ncard_eq (m - 2)
      · have hfinV' : V'.carrier.Finite := by
          by_contra hinf'
          exact absurd (Set.Infinite.ncard hinf') (by omega)
        have hpair_fin : ({0, 1} : Set ℝ).Finite :=
          (Set.finite_singleton 0).union (Set.finite_singleton 1)
        have hunion : (V'.carrier \ {0, 1}) ∪ {0, 1} = V'.carrier := by
          ext x
          simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro (⟨hx, _⟩ | rfl | rfl)
            · exact hx
            · exact V'.zero_mem
            · exact V'.one_mem
          · intro hx; by_cases h : x = 0 ∨ x = 1
            · exact Or.inr h
            · exact Or.inl ⟨hx, h⟩
        have hdisj0 : Disjoint (V'.carrier \ {0, 1}) {0, 1} :=
          Set.disjoint_left.mpr fun _ hx h2 ↦ hx.2 h2
        have hdiff_card : (V'.carrier \ {0, 1}).ncard + 2 = V'.carrier.ncard := by
          have := Set.ncard_union_eq hdisj0 (hfinV'.subset Set.sdiff_subset) hpair_fin
          rw [hunion, Set.ncard_pair (zero_ne_one (α := ℝ))] at this
          exact this.symm
        have hle' : m - 2 ≤ (V'.carrier \ {0, 1}).ncard := by omega
        obtain ⟨T, hTsub, hTcard⟩ := Set.exists_subset_card_eq hle'
        exact ⟨T, hTsub, (hfinV'.subset Set.sdiff_subset).subset hTsub, hTcard⟩
    rcases hmid_ge with ⟨T, hTsub, hTfin, hTcard⟩
    let W' : GoedelSet :=
      { carrier := {0, 1} ∪ T
        isClosed := (((Set.finite_singleton 0).union (Set.finite_singleton 1)).union hTfin).isClosed
        subset_Icc := Set.union_subset
          (Set.insert_subset (V'.subset_Icc V'.zero_mem)
            (Set.singleton_subset_iff.mpr (V'.subset_Icc V'.one_mem)))
          (hTsub.trans (Set.sdiff_subset.trans V'.subset_Icc))
        zero_mem := Or.inl (Set.mem_insert 0 {1})
        one_mem := Or.inl (Or.inr rfl) }
    have hdisj : Disjoint ({0, 1} : Set ℝ) T :=
      Set.disjoint_left.mpr fun x hx hxT ↦ (hTsub hxT).2 hx
    refine ⟨W', Set.union_subset
      (Set.insert_subset V'.zero_mem (Set.singleton_subset_iff.mpr V'.one_mem))
      (hTsub.trans Set.sdiff_subset),
      ((Set.finite_singleton 0).union (Set.finite_singleton 1)).union hTfin, ?_⟩
    change ({0, 1} ∪ T).ncard = m
    rw [Set.ncard_union_eq hdisj ((Set.finite_singleton 0).union (Set.finite_singleton 1)) hTfin,
      Set.ncard_pair (zero_ne_one (α := ℝ)), hTcard]
    omega
  rcases hV'_sub with ⟨W', hW'sub, hW'fin, hW'card⟩
  obtain ⟨e1⟩ := exists_orderIso_VFin hWcard_ge2 S.finite_toSet rfl
  obtain ⟨e2⟩ := exists_orderIso_VFin hWcard_ge2 hW'fin hW'card
  let e : W ≃o W' := e1.trans e2.symm
  have he0 : (e ⟨0, W.zero_mem⟩ : ℝ) = 0 := by
    apply le_antisymm _ (W'.nonneg (e ⟨0, W.zero_mem⟩).2)
    have hle : e ⟨0, W.zero_mem⟩ ≤ ⟨0, W'.zero_mem⟩ := by
      have h0 : (⟨0, W.zero_mem⟩ : W) ≤ e.symm ⟨0, W'.zero_mem⟩ := W.nonneg (e.symm _).2
      simpa using e.map_rel_iff.mpr h0
    exact hle
  have he1 : (e ⟨1, W.one_mem⟩ : ℝ) = 1 := by
    apply le_antisymm (W'.le_one (e ⟨1, W.one_mem⟩).2)
    have hle : (⟨1, W'.one_mem⟩ : W') ≤ e ⟨1, W.one_mem⟩ := by
      have h1 : e.symm ⟨1, W'.one_mem⟩ ≤ (⟨1, W.one_mem⟩ : W) := W.le_one (e.symm _).2
      simpa using e.map_rel_iff.mpr h1
    exact hle
  let I' : GInterp L V' M :=
    { funMap := I.funMap
      relMap := fun R xs ↦
        if h : I.relMap R xs ∈ W then (e ⟨I.relMap R xs, h⟩ : ℝ) else 0
      relMap_mem := fun R xs ↦ by
        split_ifs with h
        · exact hW'sub (e ⟨I.relMap R xs, h⟩).2
        · exact V'.zero_mem }
  have hreal : ∀ (v : Empty ⊕ Fin 0 → M) (t : L.Term (Empty ⊕ Fin 0)),
      I'.realizeTerm v t = I.realizeTerm v t := by
    intro v t
    induction t with
    | var _ => simp [GInterp.realizeTerm_var]
    | func f ts ih =>
      simp only [GInterp.realizeTerm_func, I']
      congr 1; funext i; exact ih i
  have hrel : ∀ {k : ℕ} (R : L.Relations k) (xs : Fin k → M) (h : I.relMap R xs ∈ W),
      I'.relMap R xs = (e ⟨I.relMap R xs, h⟩ : ℝ) := fun R xs h ↦ by
    simp only [I', h, ↓reduceDIte]
  intro hall
  have h1 := hall M I'
  rw [GInterp.evalSentence_eq,
    eval_orderIso_qf I I' e S rfl h0S h1S he0 he1 hreal hrel hqf
      (fun x hx ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))] at h1
  have heq1 : (⟨I.eval Empty.elim Fin.elim0 φ, _⟩ : W) = ⟨1, W.one_mem⟩ :=
    e.injective (Subtype.ext (h1.trans he1.symm))
  have hval1 : I.evalSentence φ = 1 := by
    rw [GInterp.evalSentence_eq]
    exact congrArg Subtype.val heq1
  exact hne hval1

/-- Quantifier-free validity in any infinite Gödel logic `G_V` coincides with validity in the
finite Gödel logic `G_{atomCount φ + 2}`. -/
theorem valid_qf_iff_VFin_of_infinite {V : GoedelSet} (hinf : V.carrier.Infinite)
    {φ : GSentence L} (hqf : φ.IsQF) :
    Valid V φ ↔ Valid (VFin (atomCount φ + 2) (by omega)) φ := by
  constructor
  · intro h
    exact (mem_goedelLogic_iff _ _).mp
      (goedelLogic_subset_VFin_of_infinite hinf (atomCount φ + 2) (by omega)
        ((mem_goedelLogic_iff _ _).mpr h))
  · intro h
    by_contra hnot
    exact not_valid_qf_transfer hqf hnot (Or.inr (by rw [VFin_ncard])) h

/-- Quantifier-free (propositional) validity coincides across ALL infinite Gödel logics. -/
theorem valid_qf_iff_of_infinite {V V' : GoedelSet} (hV : V.carrier.Infinite)
    (hV' : V'.carrier.Infinite) {φ : GSentence L} (hqf : φ.IsQF) :
    Valid V φ ↔ Valid V' φ := by
  rw [valid_qf_iff_VFin_of_infinite hV hqf, valid_qf_iff_VFin_of_infinite hV' hqf]

end PropositionalCollapse

/-! ### Corollaries 2(2), 3, and 4 (`main.tex:1009-1050`) + Counterexamples -/

section BSCorollaries

variable {L : Language.{u, v}}

/-- **Corollary 2(2) — Validity specialization** (`cor`, `main.tex:1009-1011`):
for all infinite Gödel sets `V, V'`, validity of BS sentences coincides:
`Valid V φ ↔ Valid V' φ`. -/
theorem valid_bs_iff_of_infinite {V V' : GoedelSet} (hV : V.carrier.Infinite)
    (hV' : V'.carrier.Infinite) {φ : GSentence L} (hbs : φ.IsBSValid) :
    Valid V φ ↔ Valid V' φ := by
  rcases exists_herbrandDisj_of_isBSValid hbs with ⟨H, hHqf, hH⟩
  rw [hH V, hH V']
  exact valid_qf_iff_of_infinite hV hV' hHqf

private theorem isAllPrenex_onLHom {L' : Language} (f : L →ᴸ L') {n : ℕ} {φ : GFormula L Empty n}
    (h : φ.IsAllPrenex) : (GFormula.onLHom f φ).IsAllPrenex := by
  induction h with
  | of_isQF hqf => exact .of_isQF (GFormula.isQF_onLHom f hqf)
  | all _ ih => rw [GFormula.onLHom_all]; exact .all ih

private theorem isFuncFree_onLHom {L' : Language} (f : L →ᴸ L') {n : ℕ} {φ : GFormula L Empty n}
    (h : φ.IsFuncFree) : (GFormula.onLHom f φ).IsFuncFree := by
  induction φ with
  | bot => rw [GFormula.onLHom_bot]; exact GFormula.isFuncFree_bot
  | rel R ts =>
    rw [GFormula.onLHom_rel]
    refine GFormula.isFuncFree_rel_iff.mpr fun i ↦ ?_
    have hi := GFormula.isFuncFree_rel_iff.mp h i
    cases hti : ts i with
    | var _ => simp [LHom.onTerm]
    | @func k g us =>
      cases k with
      | zero => simp [LHom.onTerm]
      | succ k => rw [hti] at hi; exact False.elim (GFormula.not_termIsFuncFree_func_succ g us hi)
  | and a b ih₁ ih₂ =>
    rw [GFormula.onLHom_and]
    exact GFormula.isFuncFree_and_iff.mpr
      ⟨ih₁ (GFormula.isFuncFree_and_iff.mp h).1, ih₂ (GFormula.isFuncFree_and_iff.mp h).2⟩
  | or a b ih₁ ih₂ =>
    rw [GFormula.onLHom_or]
    exact GFormula.isFuncFree_or_iff.mpr
      ⟨ih₁ (GFormula.isFuncFree_or_iff.mp h).1, ih₂ (GFormula.isFuncFree_or_iff.mp h).2⟩
  | imp a b ih₁ ih₂ =>
    rw [GFormula.onLHom_imp]
    exact GFormula.isFuncFree_imp_iff.mpr
      ⟨ih₁ (GFormula.isFuncFree_imp_iff.mp h).1, ih₂ (GFormula.isFuncFree_imp_iff.mp h).2⟩
  | all a ih =>
    rw [GFormula.onLHom_all]
    exact GFormula.isFuncFree_all_iff.mpr (ih (GFormula.isFuncFree_all_iff.mp h))
  | ex a ih =>
    rw [GFormula.onLHom_ex]
    exact GFormula.isFuncFree_ex_iff.mpr (ih (GFormula.isFuncFree_ex_iff.mp h))

/-- **Corollary 2(2) — Sharp repaired entailment form** (`cor`, `main.tex:1009-1011`):
for any finite list `Γ` of function-free purely universal (in particular, quantifier-free)
premises and any BS conclusion `φ`, `Γ ⊩_V φ ↔ Γ ⊩_{V'} φ` for all infinite Gödel sets `V, V'`. -/
theorem entails_bs_iff_of_infinite {V V' : GoedelSet} (hV : V.carrier.Infinite)
    (hV' : V'.carrier.Infinite) (Γ : List (GSentence L))
    (hΓ_all : ∀ γ ∈ Γ, γ.IsAllPrenex) (hΓ_ff : ∀ γ ∈ Γ, γ.IsFuncFree)
    {φ : GSentence L} (hbs : φ.IsBSValid) :
    Entails V {γ | γ ∈ Γ} φ ↔ Entails V' {γ | γ ∈ Γ} φ := by
  have hpre : φ.IsPrenex := hbs.isPrenex
  rw [entails_prenex_iff_skolemValid V _ hpre, entails_prenex_iff_skolemValid V' _ hpre]
  have himg : GFormula.onLHom (skolemInl L) '' {γ | γ ∈ Γ} =
      {χ | χ ∈ Γ.map (GFormula.onLHom (skolemInl L))} := by
    ext χ; simp
  rw [himg]
  let Γ' : List (GSentence (skolemExpansion L)) := Γ.map (GFormula.onLHom (skolemInl L))
  have hΓ'_all : ∀ γ ∈ Γ', γ.IsAllPrenex := by
    intro γ hγ; rcases List.mem_map.mp hγ with ⟨γ₀, hγ₀, rfl⟩
    exact isAllPrenex_onLHom _ (hΓ_all γ₀ hγ₀)
  have hΓ'_ff : ∀ γ ∈ Γ', γ.IsFuncFree := by
    intro γ hγ; rcases List.mem_map.mp hγ with ⟨γ₀, hγ₀, rfl⟩
    exact isFuncFree_onLHom _ (hΓ_ff γ₀ hγ₀)
  have hex : (skolemValid φ).IsExPrenex := isExPrenex_skolemValid hpre
  have hff : (skolemValid φ).IsFuncFree := isFuncFree_skolemValid_of_isBSValid hbs
  rcases GFormula.isExPrenex_iff_exists.mp hex with ⟨k, ψ, hqf, hEq⟩
  let ψ' : GFormula (skolemExpansion L) Empty k := GFormula.castBound (Nat.zero_add k) ψ
  have hψ'_qf : ψ'.IsQF := GFormula.isQF_castBound _ hqf
  have hψ'_ff : ψ'.IsFuncFree :=
    GFormula.isFuncFree_castBound _ (isFuncFree_of_exs k (hEq ▸ hff))
  let c₀ : (skolemExpansion L).Constants := skolemFunc L 0 0
  let cs : List (skolemExpansion L).Constants :=
    c₀ :: (formulaConstants ψ' ++ Γ'.flatMap formulaConstants)
  have hpos : 0 < cs.length := by simp [cs]
  have : Nonempty (Fin (max 1 cs.length)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (ULift.{max u v} (Fin (max 1 cs.length))) := ⟨⟨⟨0, by omega⟩⟩⟩
  have hdecomp : ∀ γ ∈ Γ', ∃ (r : ℕ) (θ : GFormula (skolemExpansion L) Empty r),
      θ.IsQF ∧ θ.IsFuncFree ∧ (∀ c ∈ formulaConstants θ, c ∈ cs) ∧
      γ = GFormula.alls r (GFormula.castBound (Nat.zero_add r).symm θ) := by
    intro γ hγ
    rcases GFormula.isAllPrenex_iff_exists.mp (hΓ'_all γ hγ) with ⟨r, θ₀, hθ₀_qf, hγ_eq⟩
    let θ : GFormula (skolemExpansion L) Empty r := GFormula.castBound (Nat.zero_add r) θ₀
    have hθ_qf : θ.IsQF := GFormula.isQF_castBound _ hθ₀_qf
    have hθ_ff : θ.IsFuncFree :=
      GFormula.isFuncFree_castBound _ (isFuncFree_of_alls r (hγ_eq ▸ hΓ'_ff γ hγ))
    have hθ_cs : ∀ c ∈ formulaConstants θ, c ∈ cs := by
      intro c hc
      have hcast_c : formulaConstants θ = formulaConstants θ₀ := by
        have aux : ∀ {a b : ℕ} (h : a = b) (χ : GFormula (skolemExpansion L) Empty a),
            formulaConstants (GFormula.castBound h χ) = formulaConstants χ := by
          intro a b h χ; subst h; simp [GFormula.castBound_rfl]
        exact aux _ θ₀
      have hγ_c : formulaConstants γ = formulaConstants θ₀ := by
        rw [hγ_eq, formulaConstants_alls]
      rw [hcast_c, ← hγ_c] at hc
      simp only [cs, List.mem_cons, List.mem_append, List.mem_flatMap]
      exact Or.inr (Or.inr ⟨γ, hγ, hc⟩)
    refine ⟨r, θ, hθ_qf, hθ_ff, hθ_cs, ?_⟩
    rw [hγ_eq]; congr 1
    simp only [θ, GFormula.castBound_castBound, GFormula.castBound_rfl]
  classical
  let groundPrem (γ : GSentence (skolemExpansion L)) : GSentence (skolemExpansion L) :=
    if h : γ ∈ Γ' then
      let θ := Classical.choose (Classical.choose_spec (hdecomp γ h))
      herbrandConj cs θ
    else GFormula.top
  let P : GSentence (skolemExpansion L) := GFormula.bigAnd (Γ'.map groundPrem)
  let H : GSentence (skolemExpansion L) := herbrandDisj cs ψ'
  have hP_qf : P.IsQF := GFormula.isQF_bigAnd (by
    intro χ hχ
    rcases List.mem_map.mp hχ with ⟨γ, hγ, rfl⟩
    simp only [groundPrem, hγ, ↓reduceDIte]
    exact isQF_herbrandConj cs (Classical.choose_spec (Classical.choose_spec (hdecomp γ hγ))).1)
  have hH_qf : H.IsQF := isQF_herbrandDisj cs hψ'_qf
  have hbridge : ∀ W : GoedelSet,
      Entails W {χ | χ ∈ Γ'} (skolemValid φ) ↔ Valid W (P.imp H) := by
    intro W
    rw [entails_iff, valid_iff]
    constructor
    · intro hent M _ I
      rw [GInterp.evalSentence_eq, GInterp.eval_imp_eq_one_iff]
      by_contra hnot
      have hlt : I.eval Empty.elim Fin.elim0 H < I.eval Empty.elim Fin.elim0 P := lt_of_not_ge hnot
      set ω := I.eval Empty.elim Fin.elim0 H
      have hω0 : 0 ≤ ω := I.eval_nonneg Empty.elim Fin.elim0 H
      let Ig := I.glue ω
      have hP1 : Ig.evalSentence P = 1 := by
        rw [GInterp.evalSentence_eq]
        change (I.glue ω).eval Empty.elim Fin.elim0 P = 1
        rw [I.eval_glue_of_isAllFree hω0 _ _ hP_qf.isAllFree, glue_of_gt hlt]
      have hHlt : Ig.evalSentence H < 1 := by
        rw [GInterp.evalSentence_eq]
        change (I.glue ω).eval Empty.elim Fin.elim0 H < 1
        rw [I.eval_glue_of_isAllFree hω0 _ _ hH_qf.isAllFree, glue_of_le le_rfl]
        exact lt_of_lt_of_le hlt (I.eval_le_one Empty.elim Fin.elim0 P)
      let emb : Fin cs.length → M := fun i ↦ Ig.funMap (cs[i.1]) Fin.elim0
      let I_fin : GInterp (skolemExpansion L) W (Fin cs.length) :=
        { funMap := fun {r} f _ ↦
            match r, f with
            | 0, c =>
              if hex : ∃ i : Fin cs.length, cs[i.1] = c then Classical.choose hex
              else ⟨0, hpos⟩
            | _ + 1, _ => ⟨0, hpos⟩
          relMap := fun R xs ↦ Ig.relMap R (emb ∘ xs)
          relMap_mem := fun R xs ↦ Ig.relMap_mem R (emb ∘ xs) }
      have : Nonempty (Fin cs.length) := ⟨⟨0, hpos⟩⟩
      have : Nonempty (ULift.{max u v} (Fin cs.length)) := ⟨⟨⟨0, hpos⟩⟩⟩
      have hreal_fin : ∀ {n : ℕ} (xs : Fin n → Fin cs.length)
          {t : (skolemExpansion L).Term (Empty ⊕ Fin n)},
          GFormula.TermIsFuncFree t → (∀ c ∈ termConstants t, c ∈ cs) →
          emb (I_fin.realizeTerm (Sum.elim Empty.elim xs) t) =
            Ig.realizeTerm (Sum.elim Empty.elim (emb ∘ xs)) t := by
        intro n xs t ht hct
        cases t with
        | var x =>
          cases x with
          | inl e => exact Empty.elim e
          | inr i => simp [GInterp.realizeTerm_var]
        | @func r f ts =>
          cases r with
          | zero =>
            obtain ⟨idx, hidx_lt, hidx_eq⟩ :=
              List.getElem_of_mem (hct f (mem_termConstants_const f ts))
            have hex : ∃ i : Fin cs.length, cs[i.1] = f := ⟨⟨idx, hidx_lt⟩, hidx_eq⟩
            simp only [GInterp.realizeTerm_func, I_fin, emb]
            rw [dite_eq_left_of_eq_true (eq_true hex), Classical.choose_spec hex]
            congr 1; funext i; exact Fin.elim0 i
          | succ r => exact False.elim (GFormula.not_termIsFuncFree_func_succ f ts ht)
      have heval_fin : ∀ {n : ℕ} (xs : Fin n → Fin cs.length)
          {χ : GFormula (skolemExpansion L) Empty n},
          χ.IsQF → χ.IsFuncFree → (∀ c ∈ formulaConstants χ, c ∈ cs) →
          I_fin.eval Empty.elim xs χ = Ig.eval Empty.elim (emb ∘ xs) χ := by
        intro n xs χ hχq hχf hχc
        induction χ with
        | bot => simp [GInterp.eval_bot]
        | rel R ts =>
          simp only [GInterp.eval_rel]
          change Ig.relMap R (emb ∘ fun i ↦ _) = _
          congr 1; funext i
          exact hreal_fin xs (GFormula.isFuncFree_rel_iff.mp hχf i)
            (fun c hc ↦ hχc c (mem_formulaConstants_rel hc))
        | and a b ih₁ ih₂ =>
          simp only [GInterp.eval_and]
          rw [ih₁ xs (GFormula.isQF_and_iff.mp hχq).1 (GFormula.isFuncFree_and_iff.mp hχf).1
                (fun c hc ↦ hχc c (by simp [formulaConstants, hc])),
              ih₂ xs (GFormula.isQF_and_iff.mp hχq).2 (GFormula.isFuncFree_and_iff.mp hχf).2
                (fun c hc ↦ hχc c (by simp [formulaConstants, hc]))]
        | or a b ih₁ ih₂ =>
          simp only [GInterp.eval_or]
          rw [ih₁ xs (GFormula.isQF_or_iff.mp hχq).1 (GFormula.isFuncFree_or_iff.mp hχf).1
                (fun c hc ↦ hχc c (by simp [formulaConstants, hc])),
              ih₂ xs (GFormula.isQF_or_iff.mp hχq).2 (GFormula.isFuncFree_or_iff.mp hχf).2
                (fun c hc ↦ hχc c (by simp [formulaConstants, hc]))]
        | imp a b ih₁ ih₂ =>
          simp only [GInterp.eval_imp]
          rw [ih₁ xs (GFormula.isQF_imp_iff.mp hχq).1 (GFormula.isFuncFree_imp_iff.mp hχf).1
                (fun c hc ↦ hχc c (by simp [formulaConstants, hc])),
              ih₂ xs (GFormula.isQF_imp_iff.mp hχq).2 (GFormula.isFuncFree_imp_iff.mp hχf).2
                (fun c hc ↦ hχc c (by simp [formulaConstants, hc]))]
        | all a => exact False.elim (GFormula.not_isQF_all a hχq)
        | ex a => exact False.elim (GFormula.not_isQF_ex a hχq)
      have hres_Γ' : ∀ γ ∈ Γ', I_fin.evalSentence γ = 1 := by
        intro γ hγ
        have hP1' := hP1
        rw [GInterp.evalSentence_eq] at hP1'
        dsimp only [P] at hP1'
        rw [Ig.eval_bigAnd_eq_one_iff] at hP1'
        have hγ_P := hP1' (groundPrem γ) (List.mem_map.mpr ⟨γ, hγ, rfl⟩)
        simp only [groundPrem, hγ, ↓reduceDIte] at hγ_P
        set r := Classical.choose (hdecomp γ hγ)
        set θ := Classical.choose (Classical.choose_spec (hdecomp γ hγ))
        rcases Classical.choose_spec (Classical.choose_spec (hdecomp γ hγ)) with
          ⟨hθ_qf, hθ_ff, hθ_cs, hγ_eq⟩
        rw [herbrandConj, Ig.eval_bigAnd_eq_one_iff] at hγ_P
        rw [GInterp.evalSentence_eq, hγ_eq, eval_alls_eq_one_iff]
        intro ys
        rw [GInterp.eval_castBound, heval_fin _ hθ_qf hθ_ff hθ_cs]
        let τ : Fin r → (skolemExpansion L).Constants := fun i ↦
          cs[((Fin.append Fin.elim0 ys ∘ Fin.cast (Nat.zero_add r).symm) i).1]
        have hτ_mem : τ ∈ listTuples cs r :=
          (mem_listTuples_iff τ).mpr (fun i ↦ List.getElem_mem _)
        have hinst1 := hγ_P (instConsts θ τ) (List.mem_map.mpr ⟨τ, hτ_mem, rfl⟩)
        rw [← GInterp.evalSentence_eq, eval_instConsts] at hinst1
        exact hinst1
      have hres_sk := hent (ULift.{max u v} (Fin cs.length))
        (I_fin.mapDomain (Equiv.ulift.{max u v}).symm) (by
          intro γ hγ; rw [GInterp.evalSentence_mapDomain]; exact hres_Γ' γ hγ)
      rw [GInterp.evalSentence_mapDomain, GInterp.evalSentence_eq, hEq, eval_exs_eq_sSup] at hres_sk
      rw [GInterp.evalSentence_eq] at hHlt
      dsimp only [H] at hHlt
      rw [herbrandDisj, eval_bigOr_lt_one_iff] at hHlt
      have hmax_lt : ∀ ys : Fin k → Fin cs.length,
          I_fin.eval Empty.elim (Fin.append Fin.elim0 ys) ψ < 1 := by
        intro ys
        have hcast : ψ = GFormula.castBound (Nat.zero_add k).symm ψ' := by
          simp only [ψ', GFormula.castBound_castBound, GFormula.castBound_rfl]
        rw [hcast, GInterp.eval_castBound, heval_fin _ hψ'_qf hψ'_ff
          (fun c hc ↦ List.mem_cons_of_mem c₀ (List.mem_append_left _ hc))]
        let τ : Fin k → (skolemExpansion L).Constants := fun i ↦
          cs[((Fin.append Fin.elim0 ys ∘ Fin.cast (Nat.zero_add k).symm) i).1]
        have hτ_mem : τ ∈ listTuples cs k :=
          (mem_listTuples_iff τ).mpr (fun i ↦ List.getElem_mem _)
        have hinst_lt := hHlt (instConsts ψ' τ) (List.mem_map.mpr ⟨τ, hτ_mem, rfl⟩)
        rw [← GInterp.evalSentence_eq, eval_instConsts] at hinst_lt
        exact hinst_lt
      let S : Finset ℝ := Finset.univ.image fun ys : Fin k → Fin cs.length ↦
        I_fin.eval Empty.elim (Fin.append Fin.elim0 ys) ψ
      have hSne : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ fun _ ↦ ⟨0, hpos⟩)⟩
      have hrange : Set.range (fun ys : Fin k → Fin cs.length ↦
          I_fin.eval Empty.elim (Fin.append Fin.elim0 ys) ψ) = (S : Set ℝ) := by
        ext x; simp [S]
      rw [hrange] at hres_sk
      have hle : sSup (S : Set ℝ) ≤ S.max' hSne := csSup_le hSne (fun x hx ↦ S.le_max' x hx)
      obtain ⟨ys₀, _, hys₀⟩ := Finset.mem_image.mp (S.max'_mem hSne)
      linarith [hmax_lt ys₀]
    · intro hval M _ I hΓ'I
      have hP1 : I.evalSentence P = 1 := by
        rw [GInterp.evalSentence_eq]
        dsimp only [P]
        rw [I.eval_bigAnd_eq_one_iff]
        intro χ hχ
        rcases List.mem_map.mp hχ with ⟨γ, hγ, rfl⟩
        simp only [groundPrem, hγ, ↓reduceDIte]
        set r := Classical.choose (hdecomp γ hγ)
        set θ := Classical.choose (Classical.choose_spec (hdecomp γ hγ))
        rcases Classical.choose_spec (Classical.choose_spec (hdecomp γ hγ)) with
          ⟨_, _, _, hγ_eq⟩
        rw [herbrandConj, I.eval_bigAnd_eq_one_iff]
        intro χ' hχ'
        rcases List.mem_map.mp hχ' with ⟨τ, _, rfl⟩
        rw [← GInterp.evalSentence_eq, eval_instConsts]
        have hγ1 := hΓ'I γ hγ
        rw [GInterp.evalSentence_eq, hγ_eq, eval_alls_eq_one_iff] at hγ1
        have hys := hγ1 (fun i ↦ I.funMap (τ i) Fin.elim0)
        rw [GInterp.eval_castBound] at hys
        convert hys using 2
        funext i
        have hcast : Fin.cast (Nat.zero_add r).symm i = Fin.natAdd 0 i := by ext; simp
        simp only [Function.comp_apply, hcast, Fin.append_right]
      have himp1 := hval M I
      rw [GInterp.evalSentence_eq, GInterp.eval_imp_eq_one_iff, ← GInterp.evalSentence_eq,
        ← GInterp.evalSentence_eq, hP1] at himp1
      have hH1 : I.evalSentence H = 1 :=
        le_antisymm (by rw [GInterp.evalSentence_eq]; exact I.eval_le_one _ _ _) himp1
      by_contra hne
      have hlt : I.evalSentence (skolemValid φ) < 1 :=
        lt_of_le_of_ne (by rw [GInterp.evalSentence_eq]; exact I.eval_le_one _ _ _) hne
      rw [GInterp.evalSentence_eq, hEq, eval_exs_eq_sSup] at hlt
      have hHlt : I.evalSentence H < 1 := by
        rw [GInterp.evalSentence_eq]
        dsimp only [H]
        rw [herbrandDisj, eval_bigOr_lt_one_iff]
        intro χ hχ
        rcases List.mem_map.mp hχ with ⟨τ, _, rfl⟩
        rw [← GInterp.evalSentence_eq, eval_instConsts]
        let ys : Fin k → M := fun i ↦ I.funMap (τ i) Fin.elim0
        have heq : I.eval Empty.elim (Fin.append Fin.elim0 ys) ψ = I.eval Empty.elim ys ψ' := by
          have hcast : ψ = GFormula.castBound (Nat.zero_add k).symm ψ' := by
            simp only [ψ', GFormula.castBound_castBound, GFormula.castBound_rfl]
          rw [hcast, GInterp.eval_castBound]
          congr 1; funext i
          have hcast' : Fin.cast (Nat.zero_add k).symm i = Fin.natAdd 0 i := by ext; simp
          simp only [Function.comp_apply, hcast', Fin.append_right]
        exact lt_of_le_of_lt (heq ▸ le_csSup (W.bddAbove_range fun zs ↦ I.eval_mem _ _ _)
          (Set.mem_range_self ys)) hlt
      linarith
  rw [hbridge V, hbridge V']
  exact valid_qf_iff_of_infinite hV hV' (GFormula.isQF_imp_iff.mpr ⟨hP_qf, hH_qf⟩)

/-- **Corollary 3(1)** (`main.tex:1028-1030`): all Gödel logics coincide on the BS class with
respect to 1-satisfiability. -/
theorem bs_sat₁_coincide (V V' : GoedelSet) {φ : GSentence L} (hbs : φ.IsBSSat) :
    Sat₁ V φ ↔ Sat₁ V' φ := by
  rw [sat₁_iff_classical_of_isPrenex V hbs.isPrenex,
    sat₁_iff_classical_of_isPrenex V' hbs.isPrenex]

/-- **Corollary 3(2)** (`main.tex:1030`): all infinite-valued Gödel logics coincide on the BS
class with respect to validity. -/
theorem bs_valid_coincide_infinite {V V' : GoedelSet} (hV : V.carrier.Infinite)
    (hV' : V'.carrier.Infinite) {φ : GSentence L} (hbs : φ.IsBSValid) :
    Valid V φ ↔ Valid V' φ :=
  valid_bs_iff_of_infinite hV hV' hbs

/-- **Corollary 3(3)** (`main.tex:1031`): the finite-valued Gödel logics have strictly fewer
valid BS formulas as the number of truth values increases:
`{φ : BS | Valid G_{m+1} φ} ⊂neq {φ : BS | Valid G_m φ}`. -/
theorem bs_valid_VFin_ssuperset_succ (P : L.Relations 1) (m : ℕ) (hm : 2 ≤ m) :
    {φ : GSentence L | φ.IsBSValid ∧ Valid (VFin (m + 1) (by omega)) φ} ⊂
      {φ : GSentence L | φ.IsBSValid ∧ Valid (VFin m hm) φ} := by
  refine ⟨fun φ ⟨hbs, hv⟩ ↦ ⟨hbs, valid_anti (VFin_subset_succ m hm) hv⟩, fun hsub ↦ ?_⟩
  have hmem := hsub ⟨isBSValid_finUnaryFormula P m, valid_finUnaryFormula_VFin P m hm⟩
  exact not_valid_finUnaryFormula_VFin_succ P m hm hmem.2

/-- **Corollary 3(3b)**: every finite Gödel logic strictly extends every infinite Gödel logic
already inside the BS class. -/
theorem bs_valid_VFin_ssuperset_infinite (P : L.Relations 1) {V : GoedelSet}
    (hinf : V.carrier.Infinite) (m : ℕ) (hm : 2 ≤ m) :
    {φ : GSentence L | φ.IsBSValid ∧ Valid V φ} ⊂
      {φ : GSentence L | φ.IsBSValid ∧ Valid (VFin m hm) φ} := by
  refine ⟨fun φ ⟨hbs, hv⟩ ↦ ⟨hbs, (mem_goedelLogic_iff _ _).mp
      (goedelLogic_subset_VFin_of_infinite hinf m hm ((mem_goedelLogic_iff _ _).mpr hv))⟩,
    fun hsub ↦ ?_⟩
  have hmem := hsub ⟨isBSValid_finUnaryFormula P m, valid_finUnaryFormula_VFin P m hm⟩
  have hsucc : Valid (VFin (m + 1) (by omega)) (finUnaryFormula P m) :=
    (mem_goedelLogic_iff _ _).mp
      (goedelLogic_subset_VFin_of_infinite hinf (m + 1) (by omega)
        ((mem_goedelLogic_iff _ _).mpr hmem.2))
  exact not_valid_finUnaryFormula_VFin_succ P m hm hsucc

/-- **Corollary 4(1)** (`main.tex:1038-1042`, 1-satisfiability):
for every Gödel logic `G_V`, the BS 1-satisfiable fragment equals the intersection of the
BS 1-satisfiable fragments of all finite Gödel logics `G_n` (`n ≥ 2`). -/
theorem bs_sat₁_eq_iInter_VFin {V : GoedelSet} :
    {φ : GSentence L | φ.IsBSSat ∧ Sat₁ V φ} =
      ⋂ (n : ℕ) (hn : 2 ≤ n), {φ : GSentence L | φ.IsBSSat ∧ Sat₁ (VFin n hn) φ} := by
  ext φ
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · rintro ⟨hbs, hs⟩ n hn
    exact ⟨hbs, (bs_sat₁_coincide V (VFin n hn) hbs).mp hs⟩
  · intro hall
    rcases hall 2 (le_refl 2) with ⟨hbs, h2⟩
    exact ⟨hbs, (bs_sat₁_coincide (VFin 2 (le_refl 2)) V hbs).mp h2⟩

/-- **Corollary 4(2)** (`main.tex:1038-1050`, validity):
for every infinite Gödel logic `G_V` (in particular `G_{[0,1]}`), the BS valid fragment equals the
intersection of the BS valid fragments of all finite Gödel logics `G_n` (`n ≥ 2`). -/
theorem bs_valid_eq_iInter_VFin {V : GoedelSet} (hinf : V.carrier.Infinite) :
    {φ : GSentence L | φ.IsBSValid ∧ Valid V φ} =
      ⋂ (n : ℕ) (hn : 2 ≤ n), {φ : GSentence L | φ.IsBSValid ∧ Valid (VFin n hn) φ} := by
  ext φ
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · rintro ⟨hbs, hv⟩ n hn
    exact ⟨hbs, (mem_goedelLogic_iff _ _).mp
      (goedelLogic_subset_VFin_of_infinite hinf n hn ((mem_goedelLogic_iff _ _).mpr hv))⟩
  · intro hall
    rcases hall 2 (le_refl 2) with ⟨hbs, _⟩
    refine ⟨hbs, ?_⟩
    rcases exists_herbrandDisj_of_isBSValid hbs with ⟨H, hHqf, hH⟩
    rw [hH V, valid_qf_iff_VFin_of_infinite hinf hHqf, ← hH (VFin (atomCount H + 2) (by omega))]
    exact (hall (atomCount H + 2) (by omega)).2

end BSCorollaries

end Papers.arxiv_2512_05772
