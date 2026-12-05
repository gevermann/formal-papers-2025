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

public import Papers.arxiv_2512_05772.SmallModels
public import Papers.arxiv_2512_05772.Encoding
public import Mathlib.Computability.RE
import CslibFrontier.Logics.FirstOrder.Raw.FinSat
import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Computability.Primrec.List
import Mathlib.Tactic.Linarith

/-!
# Decidability of Bernays–Schönfinkel and Monadic Fragments in Gödel Logics

This module establishes all decidability theorems of the paper over the canonical countable
first-order language `stdLang` (equipped with its `Primcodable (GSentence stdLang)` instance):

## Main results

* `decidable_prenex_sat₁_iff` & `prenex_sat₁_coincide` (**Theorem 3**, `main.tex:803-809`):
  for any prenex class `C`, 1-satisfiability is decidable in a Gödel logic `G_V` iff it is
  classically decidable, and 1-satisfiable sentences in `C` coincide across all Gödel logics.
* `computablePred_bs_sat₁` (**Theorem 4**, `theorem1` #1, `main.tex:811-817`):
  1-satisfiability in the Bernays–Schönfinkel class is decidable for every Gödel logic `G_V`.
* `computablePred_monadic_sat₁` (**Corollary 1**, `main.tex:819-821`):
  1-satisfiability in the monadic fragment is decidable for every Gödel logic `G_V` in which
  `0` is isolated.
* `computablePred_bs_valid` (**Theorem 5**, `theorem1` #2, `main.tex:985-999`):
  validity in the Bernays–Schönfinkel class is decidable for every Gödel logic `G_V`
  (both finite-valued and infinite-valued).
-/

public section

namespace Papers.arxiv_2512_05772

open FirstOrder FirstOrder.Language

universe u v

/-! ### Primitive recursive syntactic predicates and extractors on `RawGFormula` -/

section RawSyntax

open Primrec

private def rawTermConstants : RawGTerm → List ℕ
  | .var _ => []
  | .func c [] => [c]
  | .func _ (t :: ts) => (rawTermConstants t) ++ (ts.map rawTermConstants).flatten
termination_by t => sizeOf t
decreasing_by
  · simp only [RawGTerm.func.sizeOf_spec, List.cons.sizeOf_spec]; omega
  · have := List.sizeOf_lt_of_mem ‹_›
    simp only [RawGTerm.func.sizeOf_spec, List.cons.sizeOf_spec]
    omega

private theorem rawTermConstants_var (i : ℕ) : rawTermConstants (.var i) = [] := by
  rw [rawTermConstants]

private theorem rawTermConstants_func_nil (c : ℕ) : rawTermConstants (.func c []) = [c] := by
  rw [rawTermConstants]

private theorem rawTermConstants_func_cons (f : ℕ) (t : RawGTerm) (ts : List RawGTerm) :
    rawTermConstants (.func f (t :: ts)) =
      rawTermConstants t ++ (ts.map rawTermConstants).flatten := by
  rw [rawTermConstants]

private theorem primrec_rawTermConstants : Primrec rawTermConstants :=
  RawGTerm.primrec_of_rec rawTermConstants (const [])
    (list_casesOn snd (list_cons.comp fst (const []))
      (list_flatten.comp (list_cons.comp (fst.comp snd) (snd.comp snd))).to₂)
    (fun _ ↦ rawTermConstants_var _)
    (fun f args ↦ by
      cases args with
      | nil => exact rawTermConstants_func_nil f
      | cons t ts => simp [rawTermConstants_func_cons])

private theorem rawTermConstants_ofGTerm {n : ℕ} :
    ∀ t : stdLang.Term (Empty ⊕ Fin n), rawTermConstants (ofGTerm t) = termConstants t
  | .var (.inl e) => Empty.elim e
  | .var (.inr _) => by simp [rawTermConstants_var]
  | @Term.func _ _ 0 c ts => by
    simp [rawTermConstants_func_nil]
  | @Term.func _ _ (k + 1) f ts => by
    simp only [ofGTerm_func, List.ofFn_succ, rawTermConstants_func_cons, termConstants_func_succ,
      List.finRange_succ, List.flatMap_def, List.ofFn_eq_map, List.map_cons, List.map_map,
      List.flatten_cons]
    congr 1
    · exact rawTermConstants_ofGTerm (ts 0)
    · congr 1; apply List.map_congr_left
      intro i _; exact rawTermConstants_ofGTerm (ts i.succ)

/-- List of constant indices occurring in a `RawGFormula`. -/
def rawConstants : RawGFormula → List ℕ
  | .bot => []
  | .rel _ args => (args.map rawTermConstants).flatten
  | .and φ ψ => rawConstants φ ++ rawConstants ψ
  | .or φ ψ => rawConstants φ ++ rawConstants ψ
  | .imp φ ψ => rawConstants φ ++ rawConstants ψ
  | .all φ => rawConstants φ
  | .ex φ => rawConstants φ

theorem primrec_rawConstants : Primrec rawConstants :=
  RawGFormula.primrec_of_rec rawConstants []
    (list_flatten.comp (list_map snd (primrec_rawTermConstants.comp snd).to₂))
    (list_append.comp (fst.comp snd) (snd.comp snd))
    (list_append.comp (fst.comp snd) (snd.comp snd))
    (list_append.comp (fst.comp snd) (snd.comp snd))
    snd snd
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem rawConstants_ofGFormula {n : ℕ} :
    ∀ φ : GFormula stdLang Empty n, rawConstants (ofGFormula φ) = formulaConstants φ
  | .bot => by simp [rawConstants]
  | .rel _ ts => by
    simp only [ofGFormula_rel, rawConstants, formulaConstants_rel, List.flatMap_def,
      List.ofFn_eq_map, List.map_map]
    congr 1; apply List.map_congr_left
    intro i _; exact rawTermConstants_ofGTerm (ts i)
  | .and φ ψ => by
    simp only [ofGFormula_and, rawConstants, formulaConstants_and, rawConstants_ofGFormula]
  | .or φ ψ => by
    simp only [ofGFormula_or, rawConstants, formulaConstants_or, rawConstants_ofGFormula]
  | .imp φ ψ => by
    simp only [ofGFormula_imp, rawConstants, formulaConstants_imp, rawConstants_ofGFormula]
  | .all φ => by
    simp only [ofGFormula_all, rawConstants, formulaConstants_all, rawConstants_ofGFormula]
  | .ex φ => by
    simp only [ofGFormula_ex, rawConstants, formulaConstants_ex, rawConstants_ofGFormula]

private def rawUnaryRels : RawGFormula → List ℕ
  | .bot => []
  | .rel r args => if args.length = 1 then [r] else []
  | .and φ ψ => rawUnaryRels φ ++ rawUnaryRels ψ
  | .or φ ψ => rawUnaryRels φ ++ rawUnaryRels ψ
  | .imp φ ψ => rawUnaryRels φ ++ rawUnaryRels ψ
  | .all φ => rawUnaryRels φ
  | .ex φ => rawUnaryRels φ

private theorem primrec_rawUnaryRels : Primrec rawUnaryRels :=
  RawGFormula.primrec_of_rec rawUnaryRels []
    (Primrec.ite (Primrec.eq.comp (list_length.comp snd) (const 1))
      (list_cons.comp fst (const [])) (const []))
    (list_append.comp (fst.comp snd) (snd.comp snd))
    (list_append.comp (fst.comp snd) (snd.comp snd))
    (list_append.comp (fst.comp snd) (snd.comp snd))
    snd snd
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem rawUnaryRels_ofGFormula {n : ℕ} :
    ∀ φ : GFormula stdLang Empty n, rawUnaryRels (ofGFormula φ) = formulaUnaryRels φ
  | .bot => by simp [rawUnaryRels]
  | @GFormula.rel _ _ _ k R ts => by
    cases k with
    | zero => simp [rawUnaryRels]
    | succ k' =>
      cases k' with
      | zero => simp [rawUnaryRels]
      | succ k'' => simp [rawUnaryRels]
  | .and φ ψ => by
    simp only [ofGFormula_and, rawUnaryRels, formulaUnaryRels_and, rawUnaryRels_ofGFormula]
  | .or φ ψ => by
    simp only [ofGFormula_or, rawUnaryRels, formulaUnaryRels_or, rawUnaryRels_ofGFormula]
  | .imp φ ψ => by
    simp only [ofGFormula_imp, rawUnaryRels, formulaUnaryRels_imp, rawUnaryRels_ofGFormula]
  | .all φ => by
    simp only [ofGFormula_all, rawUnaryRels, formulaUnaryRels_all, rawUnaryRels_ofGFormula]
  | .ex φ => by
    simp only [ofGFormula_ex, rawUnaryRels, formulaUnaryRels_ex, rawUnaryRels_ofGFormula]

private theorem primrec_band {α : Type*} [Primcodable α] {f g : α → Bool}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a && g a :=
  (Primrec.ite (Primrec.eq.comp hf (const true)) hg (const false)).of_eq fun a ↦ by
    cases f a <;> rfl

/-- Boolean predicate testing whether a `RawGFormula` is quantifier-free. -/
def rawIsQF : RawGFormula → Bool
  | .bot => true
  | .rel _ _ => true
  | .and φ ψ => rawIsQF φ && rawIsQF ψ
  | .or φ ψ => rawIsQF φ && rawIsQF ψ
  | .imp φ ψ => rawIsQF φ && rawIsQF ψ
  | .all _ => false
  | .ex _ => false


@[simp] theorem rawIsQF_bot : rawIsQF .bot = true := by rfl
@[simp] theorem rawIsQF_rel (r : ℕ) (args : List RawGTerm) : rawIsQF (.rel r args) = true := by rfl
@[simp] theorem rawIsQF_and (φ ψ : RawGFormula) :
    rawIsQF (.and φ ψ) = (rawIsQF φ && rawIsQF ψ) := by rfl
@[simp] theorem rawIsQF_or (φ ψ : RawGFormula) :
    rawIsQF (.or φ ψ) = (rawIsQF φ && rawIsQF ψ) := by rfl
@[simp] theorem rawIsQF_imp (φ ψ : RawGFormula) :
    rawIsQF (.imp φ ψ) = (rawIsQF φ && rawIsQF ψ) := by rfl
@[simp] theorem rawIsQF_all (φ : RawGFormula) : rawIsQF (.all φ) = false := by rfl
@[simp] theorem rawIsQF_ex (φ : RawGFormula) : rawIsQF (.ex φ) = false := by rfl

theorem primrec_rawIsQF : Primrec rawIsQF :=
  RawGFormula.primrec_of_rec rawIsQF true (const true)
    (primrec_band (fst.comp snd) (snd.comp snd))
    (primrec_band (fst.comp snd) (snd.comp snd))
    (primrec_band (fst.comp snd) (snd.comp snd))
    (const false) (const false)
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem rawIsQF_ofGFormula {n : ℕ} :
    ∀ φ : GFormula stdLang Empty n, rawIsQF (ofGFormula φ) = true ↔ φ.IsQF
  | .bot => by simp [GFormula.isQF_bot]
  | .rel _ _ => by simp [GFormula.isQF_rel]
  | .and φ ψ => by
    simp [GFormula.isQF_and_iff, rawIsQF_ofGFormula]
  | .or φ ψ => by
    simp [GFormula.isQF_or_iff, rawIsQF_ofGFormula]
  | .imp φ ψ => by
    simp [GFormula.isQF_imp_iff, rawIsQF_ofGFormula]
  | .all φ => by simp [GFormula.not_isQF_all]
  | .ex φ => by simp [GFormula.not_isQF_ex]

private theorem isFuncFree_ofGTerm {n : ℕ} :
    ∀ t : stdLang.Term (Empty ⊕ Fin n),
      (ofGTerm t).isFuncFree = true ↔ GFormula.TermIsFuncFree t
  | .var (.inl e) => Empty.elim e
  | .var (.inr _) => by simp [GFormula.termIsFuncFree_var]
  | @Term.func _ _ 0 c ts => by
    simp [GFormula.termIsFuncFree_const]
  | @Term.func _ _ (k + 1) f ts => by
    simp [GFormula.not_termIsFuncFree_func_succ]

/-- Boolean predicate testing whether a `RawGFormula` is function-free. -/
def rawIsFuncFree : RawGFormula → Bool
  | .bot => true
  | .rel _ args => args.all RawGTerm.isFuncFree
  | .and φ ψ => rawIsFuncFree φ && rawIsFuncFree ψ
  | .or φ ψ => rawIsFuncFree φ && rawIsFuncFree ψ
  | .imp φ ψ => rawIsFuncFree φ && rawIsFuncFree ψ
  | .all φ => rawIsFuncFree φ
  | .ex φ => rawIsFuncFree φ


@[simp] theorem rawIsFuncFree_bot : rawIsFuncFree .bot = true := by rfl
@[simp] theorem rawIsFuncFree_rel (r : ℕ) (args : List RawGTerm) :
    rawIsFuncFree (.rel r args) = args.all RawGTerm.isFuncFree := by rfl
@[simp] theorem rawIsFuncFree_and (φ ψ : RawGFormula) :
    rawIsFuncFree (.and φ ψ) = (rawIsFuncFree φ && rawIsFuncFree ψ) := by rfl
@[simp] theorem rawIsFuncFree_or (φ ψ : RawGFormula) :
    rawIsFuncFree (.or φ ψ) = (rawIsFuncFree φ && rawIsFuncFree ψ) := by rfl
@[simp] theorem rawIsFuncFree_imp (φ ψ : RawGFormula) :
    rawIsFuncFree (.imp φ ψ) = (rawIsFuncFree φ && rawIsFuncFree ψ) := by rfl
@[simp] theorem rawIsFuncFree_all (φ : RawGFormula) :
    rawIsFuncFree (.all φ) = rawIsFuncFree φ := by rfl
@[simp] theorem rawIsFuncFree_ex (φ : RawGFormula) :
    rawIsFuncFree (.ex φ) = rawIsFuncFree φ := by rfl

theorem primrec_rawIsFuncFree : Primrec rawIsFuncFree :=
  RawGFormula.primrec_of_rec rawIsFuncFree true
    (list_all snd (RawGTerm.primrec_isFuncFree.comp snd).to₂)
    (primrec_band (fst.comp snd) (snd.comp snd))
    (primrec_band (fst.comp snd) (snd.comp snd))
    (primrec_band (fst.comp snd) (snd.comp snd))
    snd snd
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem rawIsFuncFree_ofGFormula {n : ℕ} :
    ∀ φ : GFormula stdLang Empty n, rawIsFuncFree (ofGFormula φ) = true ↔ φ.IsFuncFree
  | .bot => by simp [GFormula.isFuncFree_bot]
  | .rel _ ts => by
    simp only [ofGFormula_rel, rawIsFuncFree_rel, List.all_eq_true, List.mem_ofFn,
      forall_exists_index, forall_apply_eq_imp_iff, isFuncFree_ofGTerm,
      GFormula.isFuncFree_rel_iff]
  | .and φ ψ => by
    simp [GFormula.isFuncFree_and_iff, rawIsFuncFree_ofGFormula]
  | .or φ ψ => by
    simp [GFormula.isFuncFree_or_iff, rawIsFuncFree_ofGFormula]
  | .imp φ ψ => by
    simp [GFormula.isFuncFree_imp_iff, rawIsFuncFree_ofGFormula]
  | .all φ => by
    simp [GFormula.isFuncFree_all_iff, rawIsFuncFree_ofGFormula]
  | .ex φ => by
    simp [GFormula.isFuncFree_ex_iff, rawIsFuncFree_ofGFormula]

private def rawIsMonadic : RawGFormula → Bool
  | .bot => true
  | .rel _ args => decide (args.length ≤ 1) && args.all RawGTerm.isFuncFree
  | .and φ ψ => rawIsMonadic φ && rawIsMonadic ψ
  | .or φ ψ => rawIsMonadic φ && rawIsMonadic ψ
  | .imp φ ψ => rawIsMonadic φ && rawIsMonadic ψ
  | .all φ => rawIsMonadic φ
  | .ex φ => rawIsMonadic φ

private theorem primrec_rawIsMonadic : Primrec rawIsMonadic :=
  RawGFormula.primrec_of_rec rawIsMonadic true
    (primrec_band (Primrec.nat_le.decide.comp (list_length.comp snd) (const 1))
      (list_all snd (RawGTerm.primrec_isFuncFree.comp snd).to₂))
    (primrec_band (fst.comp snd) (snd.comp snd))
    (primrec_band (fst.comp snd) (snd.comp snd))
    (primrec_band (fst.comp snd) (snd.comp snd))
    snd snd
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem rawIsMonadic_ofGFormula {n : ℕ} :
    ∀ φ : GFormula stdLang Empty n, rawIsMonadic (ofGFormula φ) = true ↔ φ.IsMonadic
  | .bot => by simp [rawIsMonadic, GFormula.isMonadic_bot]
  | .rel _ ts => by
    simp only [ofGFormula_rel, rawIsMonadic, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn,
      List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
      isFuncFree_ofGTerm, GFormula.isMonadic_rel_iff]
  | .and φ ψ => by
    simp [rawIsMonadic, GFormula.isMonadic_and_iff, rawIsMonadic_ofGFormula]
  | .or φ ψ => by
    simp [rawIsMonadic, GFormula.isMonadic_or_iff, rawIsMonadic_ofGFormula]
  | .imp φ ψ => by
    simp [rawIsMonadic, GFormula.isMonadic_imp_iff, rawIsMonadic_ofGFormula]
  | .all φ => by
    simp [rawIsMonadic, GFormula.isMonadic_all_iff, rawIsMonadic_ofGFormula]
  | .ex φ => by
    simp [rawIsMonadic, GFormula.isMonadic_ex_iff, rawIsMonadic_ofGFormula]

private def rawIsAllPrenex : RawGFormula → Bool
  | .bot => true
  | .rel _ _ => true
  | .and φ ψ => rawIsQF φ && rawIsQF ψ
  | .or φ ψ => rawIsQF φ && rawIsQF ψ
  | .imp φ ψ => rawIsQF φ && rawIsQF ψ
  | .all φ => rawIsAllPrenex φ
  | .ex _ => false

private theorem primrec_rawIsAllPrenex : Primrec rawIsAllPrenex :=
  RawGFormula.primrec_of_rec rawIsAllPrenex true (const true)
    (primrec_band (primrec_rawIsQF.comp (fst.comp fst)) (primrec_rawIsQF.comp (snd.comp fst)))
    (primrec_band (primrec_rawIsQF.comp (fst.comp fst)) (primrec_rawIsQF.comp (snd.comp fst)))
    (primrec_band (primrec_rawIsQF.comp (fst.comp fst)) (primrec_rawIsQF.comp (snd.comp fst)))
    snd (const false)
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem rawIsAllPrenex_ofGFormula {n : ℕ} :
    ∀ φ : GFormula stdLang Empty n, rawIsAllPrenex (ofGFormula φ) = true ↔ φ.IsAllPrenex
  | .bot => by
    simp only [ofGFormula_bot, rawIsAllPrenex, true_iff]; exact .of_isQF GFormula.isQF_bot
  | .rel _ _ => by
    simp only [ofGFormula_rel, rawIsAllPrenex, true_iff]; exact .of_isQF (GFormula.isQF_rel _ _)
  | .and φ ψ => by
    simp only [ofGFormula_and, rawIsAllPrenex, Bool.and_eq_true, rawIsQF_ofGFormula]
    constructor
    · rintro ⟨h1, h2⟩; exact .of_isQF (GFormula.isQF_and_iff.mpr ⟨h1, h2⟩)
    · intro h; cases h with | of_isQF hqf => exact GFormula.isQF_and_iff.mp hqf
  | .or φ ψ => by
    simp only [ofGFormula_or, rawIsAllPrenex, Bool.and_eq_true, rawIsQF_ofGFormula]
    constructor
    · rintro ⟨h1, h2⟩; exact .of_isQF (GFormula.isQF_or_iff.mpr ⟨h1, h2⟩)
    · intro h; cases h with | of_isQF hqf => exact GFormula.isQF_or_iff.mp hqf
  | .imp φ ψ => by
    simp only [ofGFormula_imp, rawIsAllPrenex, Bool.and_eq_true, rawIsQF_ofGFormula]
    constructor
    · rintro ⟨h1, h2⟩; exact .of_isQF (GFormula.isQF_imp_iff.mpr ⟨h1, h2⟩)
    · intro h; cases h with | of_isQF hqf => exact GFormula.isQF_imp_iff.mp hqf
  | .all φ => by
    simp only [ofGFormula_all, rawIsAllPrenex, rawIsAllPrenex_ofGFormula]
    constructor
    · exact .all
    · intro h; cases h with
      | of_isQF hqf => exact False.elim (GFormula.not_isQF_all _ hqf)
      | all h' => exact h'
  | .ex φ => by
    simp only [ofGFormula_ex, rawIsAllPrenex, Bool.false_eq_true, false_iff]
    intro h; cases h with | of_isQF hqf => exact GFormula.not_isQF_ex _ hqf

private def rawIsExPrenex : RawGFormula → Bool
  | .bot => true
  | .rel _ _ => true
  | .and φ ψ => rawIsQF φ && rawIsQF ψ
  | .or φ ψ => rawIsQF φ && rawIsQF ψ
  | .imp φ ψ => rawIsQF φ && rawIsQF ψ
  | .all _ => false
  | .ex φ => rawIsExPrenex φ

private theorem primrec_rawIsExPrenex : Primrec rawIsExPrenex :=
  RawGFormula.primrec_of_rec rawIsExPrenex true (const true)
    (primrec_band (primrec_rawIsQF.comp (fst.comp fst)) (primrec_rawIsQF.comp (snd.comp fst)))
    (primrec_band (primrec_rawIsQF.comp (fst.comp fst)) (primrec_rawIsQF.comp (snd.comp fst)))
    (primrec_band (primrec_rawIsQF.comp (fst.comp fst)) (primrec_rawIsQF.comp (snd.comp fst)))
    (const false) snd
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem rawIsExPrenex_ofGFormula {n : ℕ} :
    ∀ φ : GFormula stdLang Empty n, rawIsExPrenex (ofGFormula φ) = true ↔ φ.IsExPrenex
  | .bot => by
    simp only [ofGFormula_bot, rawIsExPrenex, true_iff]; exact .of_isQF GFormula.isQF_bot
  | .rel _ _ => by
    simp only [ofGFormula_rel, rawIsExPrenex, true_iff]; exact .of_isQF (GFormula.isQF_rel _ _)
  | .and φ ψ => by
    simp only [ofGFormula_and, rawIsExPrenex, Bool.and_eq_true, rawIsQF_ofGFormula]
    constructor
    · rintro ⟨h1, h2⟩; exact .of_isQF (GFormula.isQF_and_iff.mpr ⟨h1, h2⟩)
    · intro h; cases h with | of_isQF hqf => exact GFormula.isQF_and_iff.mp hqf
  | .or φ ψ => by
    simp only [ofGFormula_or, rawIsExPrenex, Bool.and_eq_true, rawIsQF_ofGFormula]
    constructor
    · rintro ⟨h1, h2⟩; exact .of_isQF (GFormula.isQF_or_iff.mpr ⟨h1, h2⟩)
    · intro h; cases h with | of_isQF hqf => exact GFormula.isQF_or_iff.mp hqf
  | .imp φ ψ => by
    simp only [ofGFormula_imp, rawIsExPrenex, Bool.and_eq_true, rawIsQF_ofGFormula]
    constructor
    · rintro ⟨h1, h2⟩; exact .of_isQF (GFormula.isQF_imp_iff.mpr ⟨h1, h2⟩)
    · intro h; cases h with | of_isQF hqf => exact GFormula.isQF_imp_iff.mp hqf
  | .all φ => by
    simp only [ofGFormula_all, rawIsExPrenex, Bool.false_eq_true, false_iff]
    intro h; cases h with | of_isQF hqf => exact GFormula.not_isQF_all _ hqf
  | .ex φ => by
    simp only [ofGFormula_ex, rawIsExPrenex, rawIsExPrenex_ofGFormula]
    constructor
    · exact .ex
    · intro h; cases h with
      | of_isQF hqf => exact False.elim (GFormula.not_isQF_ex _ hqf)
      | ex h' => exact h'

private def rawIsExAllPrenex : RawGFormula → Bool
  | .bot => true
  | .rel _ _ => true
  | .and φ ψ => rawIsQF φ && rawIsQF ψ
  | .or φ ψ => rawIsQF φ && rawIsQF ψ
  | .imp φ ψ => rawIsQF φ && rawIsQF ψ
  | .all φ => rawIsAllPrenex φ
  | .ex φ => rawIsExAllPrenex φ

private theorem primrec_rawIsExAllPrenex : Primrec rawIsExAllPrenex :=
  RawGFormula.primrec_of_rec rawIsExAllPrenex true (const true)
    (primrec_band (primrec_rawIsQF.comp (fst.comp fst)) (primrec_rawIsQF.comp (snd.comp fst)))
    (primrec_band (primrec_rawIsQF.comp (fst.comp fst)) (primrec_rawIsQF.comp (snd.comp fst)))
    (primrec_band (primrec_rawIsQF.comp (fst.comp fst)) (primrec_rawIsQF.comp (snd.comp fst)))
    (primrec_rawIsAllPrenex.comp fst) snd
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem rawIsExAllPrenex_ofGFormula {n : ℕ} :
    ∀ φ : GFormula stdLang Empty n, rawIsExAllPrenex (ofGFormula φ) = true ↔ φ.IsExAllPrenex
  | .bot => by
    simp only [ofGFormula_bot, rawIsExAllPrenex, true_iff]
    exact .of_all (.of_isQF GFormula.isQF_bot)
  | .rel _ _ => by
    simp only [ofGFormula_rel, rawIsExAllPrenex, true_iff]
    exact .of_all (.of_isQF (GFormula.isQF_rel _ _))
  | .and φ ψ => by
    simp only [ofGFormula_and, rawIsExAllPrenex, Bool.and_eq_true, rawIsQF_ofGFormula]
    constructor
    · rintro ⟨h1, h2⟩; exact .of_all (.of_isQF (GFormula.isQF_and_iff.mpr ⟨h1, h2⟩))
    · intro h; cases h with
      | of_all ha => cases ha with | of_isQF hqf => exact GFormula.isQF_and_iff.mp hqf
  | .or φ ψ => by
    simp only [ofGFormula_or, rawIsExAllPrenex, Bool.and_eq_true, rawIsQF_ofGFormula]
    constructor
    · rintro ⟨h1, h2⟩; exact .of_all (.of_isQF (GFormula.isQF_or_iff.mpr ⟨h1, h2⟩))
    · intro h; cases h with
      | of_all ha => cases ha with | of_isQF hqf => exact GFormula.isQF_or_iff.mp hqf
  | .imp φ ψ => by
    simp only [ofGFormula_imp, rawIsExAllPrenex, Bool.and_eq_true, rawIsQF_ofGFormula]
    constructor
    · rintro ⟨h1, h2⟩; exact .of_all (.of_isQF (GFormula.isQF_imp_iff.mpr ⟨h1, h2⟩))
    · intro h; cases h with
      | of_all ha => cases ha with | of_isQF hqf => exact GFormula.isQF_imp_iff.mp hqf
  | .all φ => by
    simp only [ofGFormula_all, rawIsExAllPrenex, rawIsAllPrenex_ofGFormula]
    constructor
    · intro h; exact .of_all (.all h)
    · intro h; cases h with
      | of_all ha => cases ha with
        | of_isQF hqf => exact False.elim (GFormula.not_isQF_all _ hqf)
        | all h' => exact h'
  | .ex φ => by
    simp only [ofGFormula_ex, rawIsExAllPrenex, rawIsExAllPrenex_ofGFormula]
    constructor
    · exact .ex
    · intro h; cases h with
      | of_all ha => cases ha with
        | of_isQF hqf => exact False.elim (GFormula.not_isQF_ex _ hqf)
      | ex h' => exact h'

private def rawIsAllExPrenex : RawGFormula → Bool
  | .bot => true
  | .rel _ _ => true
  | .and φ ψ => rawIsQF φ && rawIsQF ψ
  | .or φ ψ => rawIsQF φ && rawIsQF ψ
  | .imp φ ψ => rawIsQF φ && rawIsQF ψ
  | .all φ => rawIsAllExPrenex φ
  | .ex φ => rawIsExPrenex φ

private theorem primrec_rawIsAllExPrenex : Primrec rawIsAllExPrenex :=
  RawGFormula.primrec_of_rec rawIsAllExPrenex true (const true)
    (primrec_band (primrec_rawIsQF.comp (fst.comp fst)) (primrec_rawIsQF.comp (snd.comp fst)))
    (primrec_band (primrec_rawIsQF.comp (fst.comp fst)) (primrec_rawIsQF.comp (snd.comp fst)))
    (primrec_band (primrec_rawIsQF.comp (fst.comp fst)) (primrec_rawIsQF.comp (snd.comp fst)))
    snd (primrec_rawIsExPrenex.comp fst)
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private theorem rawIsAllExPrenex_ofGFormula {n : ℕ} :
    ∀ φ : GFormula stdLang Empty n, rawIsAllExPrenex (ofGFormula φ) = true ↔ φ.IsAllExPrenex
  | .bot => by
    simp only [ofGFormula_bot, rawIsAllExPrenex, true_iff]
    exact .of_ex (.of_isQF GFormula.isQF_bot)
  | .rel _ _ => by
    simp only [ofGFormula_rel, rawIsAllExPrenex, true_iff]
    exact .of_ex (.of_isQF (GFormula.isQF_rel _ _))
  | .and φ ψ => by
    simp only [ofGFormula_and, rawIsAllExPrenex, Bool.and_eq_true, rawIsQF_ofGFormula]
    constructor
    · rintro ⟨h1, h2⟩; exact .of_ex (.of_isQF (GFormula.isQF_and_iff.mpr ⟨h1, h2⟩))
    · intro h; cases h with
      | of_ex he => cases he with | of_isQF hqf => exact GFormula.isQF_and_iff.mp hqf
  | .or φ ψ => by
    simp only [ofGFormula_or, rawIsAllExPrenex, Bool.and_eq_true, rawIsQF_ofGFormula]
    constructor
    · rintro ⟨h1, h2⟩; exact .of_ex (.of_isQF (GFormula.isQF_or_iff.mpr ⟨h1, h2⟩))
    · intro h; cases h with
      | of_ex he => cases he with | of_isQF hqf => exact GFormula.isQF_or_iff.mp hqf
  | .imp φ ψ => by
    simp only [ofGFormula_imp, rawIsAllExPrenex, Bool.and_eq_true, rawIsQF_ofGFormula]
    constructor
    · rintro ⟨h1, h2⟩; exact .of_ex (.of_isQF (GFormula.isQF_imp_iff.mpr ⟨h1, h2⟩))
    · intro h; cases h with
      | of_ex he => cases he with | of_isQF hqf => exact GFormula.isQF_imp_iff.mp hqf
  | .all φ => by
    simp only [ofGFormula_all, rawIsAllExPrenex, rawIsAllExPrenex_ofGFormula]
    constructor
    · exact .all
    · intro h; cases h with
      | of_ex he => cases he with
        | of_isQF hqf => exact False.elim (GFormula.not_isQF_all _ hqf)
      | all h' => exact h'
  | .ex φ => by
    simp only [ofGFormula_ex, rawIsAllExPrenex, rawIsExPrenex_ofGFormula]
    constructor
    · intro h; exact .of_ex (.ex h)
    · intro h; cases h with
      | of_ex he => cases he with
        | of_isQF hqf => exact False.elim (GFormula.not_isQF_ex _ hqf)
        | ex h' => exact h'

private def rawIsBSSat (φ : RawGFormula) : Bool := rawIsExAllPrenex φ && rawIsFuncFree φ

private theorem primrec_rawIsBSSat : Primrec rawIsBSSat :=
  primrec_band primrec_rawIsExAllPrenex primrec_rawIsFuncFree

private theorem rawIsBSSat_ofGFormula {n : ℕ} (φ : GFormula stdLang Empty n) :
    rawIsBSSat (ofGFormula φ) = true ↔ φ.IsBSSat := by
  simp only [rawIsBSSat, Bool.and_eq_true, rawIsExAllPrenex_ofGFormula, rawIsFuncFree_ofGFormula,
    GFormula.isBSSat_iff]

/-- Boolean predicate testing whether a `RawGFormula` is in the BS validity class. -/
def rawIsBSValid (φ : RawGFormula) : Bool := rawIsAllExPrenex φ && rawIsFuncFree φ

theorem primrec_rawIsBSValid : Primrec rawIsBSValid :=
  primrec_band primrec_rawIsAllExPrenex primrec_rawIsFuncFree

theorem rawIsBSValid_ofGFormula {n : ℕ} (φ : GFormula stdLang Empty n) :
    rawIsBSValid (ofGFormula φ) = true ↔ φ.IsBSValid := by
  simp only [rawIsBSValid, Bool.and_eq_true, rawIsAllExPrenex_ofGFormula, rawIsFuncFree_ofGFormula,
    GFormula.isBSValid_iff]

/-- Number of leading existential quantifiers in a `RawGFormula`. -/
def rawExPrefixLen : RawGFormula → ℕ
  | .ex φ => rawExPrefixLen φ + 1
  | _ => 0

theorem primrec_rawExPrefixLen : Primrec rawExPrefixLen :=
  RawGFormula.primrec_of_rec rawExPrefixLen 0 (const 0) (const 0) (const 0) (const 0) (const 0)
    (succ.comp snd)
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Number of leading universal quantifiers in a `RawGFormula`. -/
def rawAllPrefixLen : RawGFormula → ℕ
  | .all φ => rawAllPrefixLen φ + 1
  | _ => 0

theorem primrec_rawAllPrefixLen : Primrec rawAllPrefixLen :=
  RawGFormula.primrec_of_rec rawAllPrefixLen 0 (const 0) (const 0) (const 0) (const 0)
    (succ.comp snd) (const 0)
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Strips all leading universal quantifiers from a `RawGFormula`. -/
def rawStripAll : RawGFormula → RawGFormula
  | .all φ => rawStripAll φ
  | φ => φ

theorem primrec_rawStripAll : Primrec rawStripAll :=
  RawGFormula.primrec_of_rec rawStripAll .bot
    (RawGFormula.primrec_rel fst snd)
    (RawGFormula.primrec_and (fst.comp fst) (snd.comp fst))
    (RawGFormula.primrec_or (fst.comp fst) (snd.comp fst))
    (RawGFormula.primrec_imp (fst.comp fst) (snd.comp fst))
    snd
    (RawGFormula.primrec_ex fst)
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Strips all leading existential quantifiers from a `RawGFormula`. -/
def rawStripEx : RawGFormula → RawGFormula
  | .ex φ => rawStripEx φ
  | φ => φ

theorem primrec_rawStripEx : Primrec rawStripEx :=
  RawGFormula.primrec_of_rec rawStripEx .bot
    (RawGFormula.primrec_rel fst snd)
    (RawGFormula.primrec_and (fst.comp fst) (snd.comp fst))
    (RawGFormula.primrec_or (fst.comp fst) (snd.comp fst))
    (RawGFormula.primrec_imp (fst.comp fst) (snd.comp fst))
    (RawGFormula.primrec_all fst)
    snd
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

private def rawQDepth : RawGFormula → ℕ
  | .bot => 0
  | .rel _ _ => 0
  | .and φ ψ => max (rawQDepth φ) (rawQDepth ψ)
  | .or φ ψ => max (rawQDepth φ) (rawQDepth ψ)
  | .imp φ ψ => max (rawQDepth φ) (rawQDepth ψ)
  | .all φ => rawQDepth φ + 1
  | .ex φ => rawQDepth φ + 1

private theorem primrec_rawQDepth : Primrec rawQDepth :=
  RawGFormula.primrec_of_rec rawQDepth 0 (const 0)
    (nat_max.comp (fst.comp snd) (snd.comp snd))
    (nat_max.comp (fst.comp snd) (snd.comp snd))
    (nat_max.comp (fst.comp snd) (snd.comp snd))
    (succ.comp snd) (succ.comp snd)
    rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem ofGFormula_exs {n k : ℕ} (ψ : GFormula stdLang Empty (n + k)) :
    rawExPrefixLen (ofGFormula (GFormula.exs k ψ)) = k + rawExPrefixLen (ofGFormula ψ) ∧
      rawStripEx (ofGFormula (GFormula.exs k ψ)) = rawStripEx (ofGFormula ψ) := by
  induction k with
  | zero => simp [GFormula.exs_zero]
  | succ k ih =>
    simp only [GFormula.exs_succ]
    have h := ih (GFormula.ex ψ)
    simp only [ofGFormula_ex, rawExPrefixLen, rawStripEx] at h ⊢
    exact ⟨by omega, h.2⟩

theorem ofGFormula_alls {n k : ℕ} (ψ : GFormula stdLang Empty (n + k)) :
    rawAllPrefixLen (ofGFormula (GFormula.alls k ψ)) = k + rawAllPrefixLen (ofGFormula ψ) ∧
      rawStripAll (ofGFormula (GFormula.alls k ψ)) = rawStripAll (ofGFormula ψ) := by
  induction k with
  | zero => simp [GFormula.alls_zero]
  | succ k ih =>
    simp only [GFormula.alls_succ]
    have h := ih (GFormula.all ψ)
    simp only [ofGFormula_all, rawAllPrefixLen, rawStripAll] at h ⊢
    exact ⟨by omega, h.2⟩

private theorem rawExPrefixLen_alls_of_isQF {n m : ℕ} {ψ : GFormula stdLang Empty (n + m)}
    (hqf : ψ.IsQF) : rawExPrefixLen (ofGFormula (GFormula.alls m ψ)) = 0 := by
  cases m with
  | zero =>
    rw [GFormula.alls_zero]
    cases ψ with
    | ex _ => exact False.elim (GFormula.not_isQF_ex _ hqf)
    | _ => simp [rawExPrefixLen]
  | succ m' =>
    have h : ∀ {a b : ℕ} (χ : GFormula stdLang Empty (a + (b + 1))),
        rawExPrefixLen (ofGFormula (GFormula.alls (b + 1) χ)) = 0 := by
      intro a b χ
      induction b generalizing a with
      | zero => simp [GFormula.alls_succ, GFormula.alls_zero, rawExPrefixLen]
      | succ b ih => rw [GFormula.alls_succ]; exact ih (GFormula.all χ)
    exact h ψ

theorem rawExPrefixLen_of_isQF {n : ℕ} {ψ : GFormula stdLang Empty n} (hqf : ψ.IsQF) :
    rawExPrefixLen (ofGFormula ψ) = 0 ∧ rawStripEx (ofGFormula ψ) = ofGFormula ψ := by
  cases ψ with
  | ex _ => exact False.elim (GFormula.not_isQF_ex _ hqf)
  | _ => simp [rawExPrefixLen, rawStripEx]

theorem rawAllPrefixLen_exs_of_isQF {n m : ℕ} {ψ : GFormula stdLang Empty (n + m)}
    (hqf : ψ.IsQF) :
    rawAllPrefixLen (ofGFormula (GFormula.exs m ψ)) = 0 ∧
      rawStripAll (ofGFormula (GFormula.exs m ψ)) = ofGFormula (GFormula.exs m ψ) := by
  cases m with
  | zero =>
    rw [GFormula.exs_zero]
    cases ψ with
    | all _ => exact False.elim (GFormula.not_isQF_all _ hqf)
    | _ => simp [rawAllPrefixLen, rawStripAll]
  | succ m' =>
    have h : ∀ {a b : ℕ} (χ : GFormula stdLang Empty (a + (b + 1))),
        rawAllPrefixLen (ofGFormula (GFormula.exs (b + 1) χ)) = 0 ∧
          rawStripAll (ofGFormula (GFormula.exs (b + 1) χ)) =
            ofGFormula (GFormula.exs (b + 1) χ) := by
      intro a b χ
      induction b generalizing a with
      | zero => simp [GFormula.exs_succ, GFormula.exs_zero, rawAllPrefixLen, rawStripAll]
      | succ b ih => rw [GFormula.exs_succ]; exact ih (GFormula.ex χ)
    exact h ψ

end RawSyntax

/-! ### Translation to `Cslib.Logic.FO.RawFormula` and 1-satisfiability decidability -/

section SatDecidability

open Primrec Cslib.Logic.FO

private def rawTermToFOVar : RawGTerm → ℕ
  | .var i => 2 * i
  | .func c [] => 2 * c + 1
  | .func _ (_ :: _) => 0

private theorem primrec_rawTermToFOVar : Primrec rawTermToFOVar :=
  RawGTerm.primrec_of_rec rawTermToFOVar (nat_mul.comp (const 2) Primrec.id)
    (list_casesOn snd (nat_add.comp (nat_mul.comp (const 2) fst) (const 1)) (const 0).to₂)
    (fun _ ↦ rfl)
    (fun f args ↦ by cases args <;> rfl)

private def toRawFO (d : ℕ) : RawGFormula → RawFormula
  | .bot => .falsum
  | .rel r args => .rel r (args.map rawTermToFOVar)
  | .and φ ψ => .conj (toRawFO d φ) (toRawFO d ψ)
  | .or φ ψ => .disj (toRawFO d φ) (toRawFO d ψ)
  | .imp φ ψ => .imp (toRawFO d φ) (toRawFO d ψ)
  | .all φ => .all (2 * d) (toRawFO (d + 1) φ)
  | .ex φ => .ex (2 * d) (toRawFO (d + 1) φ)

private def toRawFOTable (B : ℕ) : RawGFormula → List RawFormula
  | .bot => (List.range (B + 1)).map fun _ ↦ .falsum
  | .rel r args => (List.range (B + 1)).map fun _ ↦ .rel r (args.map rawTermToFOVar)
  | .and φ ψ =>
    let t₁ := toRawFOTable B φ
    let t₂ := toRawFOTable B ψ
    (List.range (B + 1)).map fun d ↦ .conj (t₁.getD d .falsum) (t₂.getD d .falsum)
  | .or φ ψ =>
    let t₁ := toRawFOTable B φ
    let t₂ := toRawFOTable B ψ
    (List.range (B + 1)).map fun d ↦ .disj (t₁.getD d .falsum) (t₂.getD d .falsum)
  | .imp φ ψ =>
    let t₁ := toRawFOTable B φ
    let t₂ := toRawFOTable B ψ
    (List.range (B + 1)).map fun d ↦ .imp (t₁.getD d .falsum) (t₂.getD d .falsum)
  | .all φ =>
    let t := toRawFOTable B φ
    (List.range (B + 1)).map fun d ↦ .all (2 * d) (t.getD (d + 1) .falsum)
  | .ex φ =>
    let t := toRawFOTable B φ
    (List.range (B + 1)).map fun d ↦ .ex (2 * d) (t.getD (d + 1) .falsum)

private theorem primrec_rawFormula_disj {α : Type*} [Primcodable α] {f g : α → RawFormula}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ RawFormula.disj (f a) (g a) :=
  RawFormula.primrec_imp (RawFormula.primrec_neg hf) hg

private theorem primrec₂_toRawFOTable : Primrec₂ toRawFOTable := by
  have hrange : Primrec fun B : ℕ ↦ List.range (B + 1) := list_range.comp succ
  have hgetD : Primrec₂ fun (l : List RawFormula) (d : ℕ) ↦ l.getD d .falsum :=
    Primrec.list_getD RawFormula.falsum
  refine RawGFormula.primrec₂_of_rec toRawFOTable
    (list_map hrange (const RawFormula.falsum).to₂)
    (list_map (hrange.comp fst)
      (RawFormula.primrec_rel (fst.comp (snd.comp fst))
        (list_map (snd.comp (snd.comp fst)) (primrec_rawTermToFOVar.comp snd).to₂)).to₂).to₂
    (list_map (hrange.comp fst)
      (RawFormula.primrec_conj
        (hgetD.comp (fst.comp (snd.comp (snd.comp fst))) snd)
        (hgetD.comp (snd.comp (snd.comp (snd.comp fst))) snd)).to₂).to₂
    (list_map (hrange.comp fst)
      (primrec_rawFormula_disj
        (hgetD.comp (fst.comp (snd.comp (snd.comp fst))) snd)
        (hgetD.comp (snd.comp (snd.comp (snd.comp fst))) snd)).to₂).to₂
    (list_map (hrange.comp fst)
      (RawFormula.primrec_imp
        (hgetD.comp (fst.comp (snd.comp (snd.comp fst))) snd)
        (hgetD.comp (snd.comp (snd.comp (snd.comp fst))) snd)).to₂).to₂
    (list_map (hrange.comp fst)
      (RawFormula.primrec_all (nat_mul.comp (const 2) snd)
        (hgetD.comp (snd.comp (snd.comp fst)) (succ.comp snd))).to₂).to₂
    (list_map (hrange.comp fst)
      (RawFormula.primrec_ex (nat_mul.comp (const 2) snd)
        (hgetD.comp (snd.comp (snd.comp fst)) (succ.comp snd))).to₂).to₂
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private theorem toRawFOTable_getD (B : ℕ) :
    ∀ (φ : RawGFormula) (d : ℕ), d + rawQDepth φ ≤ B →
      (toRawFOTable B φ).getD d .falsum = toRawFO d φ
  | .bot, d, hd => by
    simp only [toRawFOTable, toRawFO, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range (by omega : d < B + 1), Option.map_some,
      Option.getD_some]
  | .rel r args, d, hd => by
    simp only [toRawFOTable, toRawFO, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range (by omega : d < B + 1), Option.map_some,
      Option.getD_some]
  | .and φ ψ, d, hd => by
    simp only [rawQDepth] at hd
    simp only [toRawFOTable, toRawFO, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range (by omega : d < B + 1), Option.map_some,
      Option.getD_some]
    rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
      toRawFOTable_getD B φ d (by omega), toRawFOTable_getD B ψ d (by omega)]
  | .or φ ψ, d, hd => by
    simp only [rawQDepth] at hd
    simp only [toRawFOTable, toRawFO, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range (by omega : d < B + 1), Option.map_some,
      Option.getD_some]
    rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
      toRawFOTable_getD B φ d (by omega), toRawFOTable_getD B ψ d (by omega)]
  | .imp φ ψ, d, hd => by
    simp only [rawQDepth] at hd
    simp only [toRawFOTable, toRawFO, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range (by omega : d < B + 1), Option.map_some,
      Option.getD_some]
    rw [← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD,
      toRawFOTable_getD B φ d (by omega), toRawFOTable_getD B ψ d (by omega)]
  | .all φ, d, hd => by
    simp only [rawQDepth] at hd
    simp only [toRawFOTable, toRawFO, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range (by omega : d < B + 1), Option.map_some,
      Option.getD_some]
    rw [← List.getD_eq_getElem?_getD, toRawFOTable_getD B φ (d + 1) (by omega)]
  | .ex φ, d, hd => by
    simp only [rawQDepth] at hd
    simp only [toRawFOTable, toRawFO, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range (by omega : d < B + 1), Option.map_some,
      Option.getD_some]
    rw [← List.getD_eq_getElem?_getD, toRawFOTable_getD B φ (d + 1) (by omega)]

private theorem primrec_toRawFO_zero : Primrec (toRawFO 0) :=
  ((Primrec.list_getD RawFormula.falsum).comp
    (primrec₂_toRawFOTable.comp primrec_rawQDepth Primrec.id) (const 0)).of_eq fun φ ↦
    toRawFOTable_getD (rawQDepth φ) φ 0 (by omega)

private theorem eval_eq_one_iff_realize_toRawFO {M : Type*} [Nonempty M]
    (I : GInterp stdLang (VFin 2 (le_refl 2)) M) (I_fo : ℕ → List M → Prop)
    (hrel : ∀ (k : ℕ) (R : ℕ) (xs : Fin k → M), I.relMap R xs = 1 ↔ I_fo R (List.ofFn xs)) :
    ∀ {n : ℕ} (xs : Fin n → M) (v : ℕ → M),
      (∀ i : Fin n, v (2 * i.1) = xs i) →
      (∀ c : ℕ, v (2 * c + 1) = I.funMap (n := 0) c Fin.elim0) →
      ∀ {φ : GFormula stdLang Empty n}, φ.IsFuncFree →
        (I.eval Empty.elim xs φ = 1 ↔ (toRawFO n (ofGFormula φ)).Realize I_fo v)
  | _, _, _, _, _, .bot, _ => by
    simp [GInterp.eval_bot, toRawFO, RawFormula.realize_falsum]
  | n, xs, v, hvar, hconst, @GFormula.rel _ _ _ k R ts, hff => by
    simp only [GInterp.eval_rel, ofGFormula_rel, toRawFO, RawFormula.realize_rel, hrel k R]
    have hlist : ((List.ofFn fun i ↦ ofGTerm (ts i)).map rawTermToFOVar).map v =
        List.ofFn (fun i : Fin k ↦ I.realizeTerm (Sum.elim Empty.elim xs) (ts i)) := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.getElem_map, List.getElem_ofFn]
        have hti := GFormula.isFuncFree_rel_iff.mp hff ⟨i, by simpa using hi₂⟩
        cases ht : ts ⟨i, by simpa using hi₂⟩ with
        | var x =>
          cases x with
          | inl e => exact Empty.elim e
          | inr j => simp [rawTermToFOVar, GInterp.realizeTerm_var, hvar j]
        | @func r f us =>
          cases r with
          | zero =>
            simp only [ofGTerm_func, List.ofFn_zero, rawTermToFOVar, GInterp.realizeTerm_func,
              hconst f]
            congr 1; funext j; exact Fin.elim0 j
          | succ r =>
            rw [ht] at hti
            exact False.elim (GFormula.not_termIsFuncFree_func_succ f us hti)
    rw [hlist]
  | n, xs, v, hvar, hconst, .and φ ψ, hff => by
    have hφ := eval_eq_one_iff_realize_toRawFO I I_fo hrel xs v hvar hconst
      (GFormula.isFuncFree_and_iff.mp hff).1
    have hψ := eval_eq_one_iff_realize_toRawFO I I_fo hrel xs v hvar hconst
      (GFormula.isFuncFree_and_iff.mp hff).2
    simp only [GInterp.eval_and, ofGFormula_and, toRawFO, RawFormula.realize_conj, ← hφ, ← hψ]
    rcases mem_VFin_two_iff.mp (I.eval_mem Empty.elim xs φ) with h1 | h1 <;>
    rcases mem_VFin_two_iff.mp (I.eval_mem Empty.elim xs ψ) with h2 | h2 <;>
      simp [h1, h2]
  | n, xs, v, hvar, hconst, .or φ ψ, hff => by
    have hφ := eval_eq_one_iff_realize_toRawFO I I_fo hrel xs v hvar hconst
      (GFormula.isFuncFree_or_iff.mp hff).1
    have hψ := eval_eq_one_iff_realize_toRawFO I I_fo hrel xs v hvar hconst
      (GFormula.isFuncFree_or_iff.mp hff).2
    simp only [GInterp.eval_or, ofGFormula_or, toRawFO, RawFormula.realize_disj, ← hφ, ← hψ]
    rcases mem_VFin_two_iff.mp (I.eval_mem Empty.elim xs φ) with h1 | h1 <;>
    rcases mem_VFin_two_iff.mp (I.eval_mem Empty.elim xs ψ) with h2 | h2 <;>
      simp [h1, h2]
  | n, xs, v, hvar, hconst, .imp φ ψ, hff => by
    have hφ := eval_eq_one_iff_realize_toRawFO I I_fo hrel xs v hvar hconst
      (GFormula.isFuncFree_imp_iff.mp hff).1
    have hψ := eval_eq_one_iff_realize_toRawFO I I_fo hrel xs v hvar hconst
      (GFormula.isFuncFree_imp_iff.mp hff).2
    simp only [GInterp.eval_imp_eq_one_iff, ofGFormula_imp, toRawFO, RawFormula.realize_imp,
      ← hφ, ← hψ]
    rcases mem_VFin_two_iff.mp (I.eval_mem Empty.elim xs φ) with h1 | h1 <;>
    rcases mem_VFin_two_iff.mp (I.eval_mem Empty.elim xs ψ) with h2 | h2 <;>
      simp [h1, h2]
  | n, xs, v, hvar, hconst, .all φ, hff => by
    simp only [GInterp.eval_all, ofGFormula_all, toRawFO, RawFormula.realize_all]
    have hall : sInf (Set.range fun u : M ↦ I.eval Empty.elim (Fin.snoc xs u) φ) = 1 ↔
        ∀ u : M, I.eval Empty.elim (Fin.snoc xs u) φ = 1 := by
      constructor
      · intro h u
        have hle1 := I.eval_le_one Empty.elim (Fin.snoc xs u) φ
        have hge1 : 1 ≤ I.eval Empty.elim (Fin.snoc xs u) φ :=
          h ▸ csInf_le ((VFin 2 (le_refl 2)).bddBelow_range fun _ ↦ I.eval_mem _ _ _)
            (Set.mem_range_self u)
        linarith
      · intro h; simp [h]
    rw [hall]
    refine forall_congr' fun u ↦ ?_
    refine eval_eq_one_iff_realize_toRawFO I I_fo hrel (Fin.snoc xs u)
      (Function.update v (2 * n) u) ?_ ?_ (GFormula.isFuncFree_all_iff.mp hff)
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [Fin.snoc_last]
      · have hne : 2 * j.1 ≠ 2 * n := by omega
        simp [Fin.snoc_castSucc, Function.update_of_ne hne, hvar j]
    · intro c
      have hne : 2 * c + 1 ≠ 2 * n := by omega
      simp [Function.update_of_ne hne, hconst c]
  | n, xs, v, hvar, hconst, .ex φ, hff => by
    simp only [GInterp.eval_ex, ofGFormula_ex, toRawFO, RawFormula.realize_ex]
    have hex : sSup (Set.range fun u : M ↦ I.eval Empty.elim (Fin.snoc xs u) φ) = 1 ↔
        ∃ u : M, I.eval Empty.elim (Fin.snoc xs u) φ = 1 := by
      constructor
      · intro h
        by_contra hall
        push Not at hall
        have h0 : ∀ u : M, I.eval Empty.elim (Fin.snoc xs u) φ = 0 := fun u ↦
          (mem_VFin_two_iff.mp (I.eval_mem Empty.elim (Fin.snoc xs u) φ)).resolve_right (hall u)
        simp [h0] at h
      · rintro ⟨u, hu⟩
        have hle1 := (VFin 2 (le_refl 2)).le_one
          ((VFin 2 (le_refl 2)).sSup_range_mem fun w ↦ I.eval_mem Empty.elim (Fin.snoc xs w) φ)
        have hge1 : 1 ≤ sSup (Set.range fun w : M ↦ I.eval Empty.elim (Fin.snoc xs w) φ) :=
          hu ▸ le_csSup ((VFin 2 (le_refl 2)).bddAbove_range fun _ ↦ I.eval_mem _ _ _)
            (Set.mem_range_self u)
        linarith
    rw [hex]
    refine exists_congr fun u ↦ ?_
    refine eval_eq_one_iff_realize_toRawFO I I_fo hrel (Fin.snoc xs u)
      (Function.update v (2 * n) u) ?_ ?_ (GFormula.isFuncFree_ex_iff.mp hff)
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [Fin.snoc_last]
      · have hne : 2 * j.1 ≠ 2 * n := by omega
        simp [Fin.snoc_castSucc, Function.update_of_ne hne, hvar j]
    · intro c
      have hne : 2 * c + 1 ≠ 2 * n := by omega
      simp [Function.update_of_ne hne, hconst c]

private theorem exists_fin_model_iff_satOnFin {φ : GSentence stdLang} (hff : φ.IsFuncFree) (n : ℕ) :
    (∃ I : GInterp stdLang (VFin 2 (le_refl 2)) (Fin (n + 1)), I.evalSentence φ = 1) ↔
      RawFormula.SatOnFin n (toRawFO 0 (ofGFormula φ)) := by
  rw [RawFormula.satOnFin_iff]
  constructor
  · rintro ⟨I, hI⟩
    let I_fo : ℕ → List (Fin (n + 1)) → Prop := fun R ms ↦
      I.relMap (n := ms.length) R (fun i ↦ ms[i.1]) = 1
    let v : ℕ → Fin (n + 1) := fun k ↦
      if k % 2 = 0 then ⟨0, Nat.succ_pos n⟩ else I.funMap (n := 0) (k / 2) Fin.elim0
    refine ⟨I_fo, v, ?_⟩
    rw [← eval_eq_one_iff_realize_toRawFO I I_fo ?_ Fin.elim0 v
      (fun i ↦ Fin.elim0 i) ?_ hff, ← GInterp.evalSentence_eq]
    · exact hI
    · intro k R xs
      simp only [I_fo]
      have hlen : (List.ofFn xs).length = k := List.length_ofFn
      have harg : ∀ (m : ℕ) (hm : m = k) (ys : Fin m → Fin (n + 1)),
          (∀ i : Fin m, ys i = xs (i.cast hm)) →
          I.relMap (n := m) R ys = I.relMap (n := k) R xs := by
        intro m hm ys hys; subst hm; congr 1; exact funext hys
      rw [harg _ hlen _ (fun i ↦ by simp; rfl)]
    · intro c
      have hodd : ¬ (2 * c + 1) % 2 = 0 := by omega
      have hdiv : (2 * c + 1) / 2 = c := by omega
      simp only [v, hodd, ↓reduceIte, hdiv]
  · rintro ⟨I_fo, v, hsat⟩
    classical
    let I : GInterp stdLang (VFin 2 (le_refl 2)) (Fin (n + 1)) :=
      { funMap := fun {l} f _ ↦
          match l with
          | 0 => v (2 * f + 1)
          | _ + 1 => ⟨0, Nat.succ_pos n⟩
        relMap := fun R xs ↦ if I_fo R (List.ofFn xs) then 1 else 0
        relMap_mem := fun R xs ↦ by
          split_ifs
          · exact (VFin 2 (le_refl 2)).one_mem
          · exact (VFin 2 (le_refl 2)).zero_mem }
    refine ⟨I, ?_⟩
    rw [GInterp.evalSentence_eq, eval_eq_one_iff_realize_toRawFO I I_fo ?_ Fin.elim0 v
      (fun i ↦ Fin.elim0 i) (fun _ ↦ rfl) hff]
    · exact hsat
    · intro k R xs
      simp only [I]
      split_ifs with h <;> simp [h]

/-- **Theorem 3(1)** (`main.tex:803-809`): for any prenex class `C` of sentences over `stdLang`,
1-satisfiability in `C` is decidable for a Gödel logic `G_V` if and only if it is classically
decidable. -/
theorem decidable_prenex_sat₁_iff (V : GoedelSet) (C : GSentence stdLang → Prop)
    (hC : ∀ φ, C φ → φ.IsPrenex) :
    ComputablePred (fun φ : GSentence stdLang ↦ C φ ∧ Sat₁ V φ) ↔
      ComputablePred (fun φ : GSentence stdLang ↦ C φ ∧ ClassicalSat φ) := by
  have heq : ∀ φ : GSentence stdLang, (C φ ∧ Sat₁ V φ) ↔ (C φ ∧ ClassicalSat φ) := fun φ ↦
    and_congr_right fun hφ ↦ sat₁_iff_classical_of_isPrenex V (hC φ hφ)
  exact ⟨fun h ↦ h.of_eq heq, fun h ↦ h.of_eq fun φ ↦ (heq φ).symm⟩

/-- **Theorem 3(2)** (`main.tex:807`): 1-satisfiable sentences in any prenex class `C` coincide
across all Gödel logics. -/
theorem prenex_sat₁_coincide {L : Language.{u, v}} (V V' : GoedelSet) (C : GSentence L → Prop)
    (hC : ∀ φ, C φ → φ.IsPrenex) :
    {φ : GSentence L | C φ ∧ Sat₁ V φ} = {φ : GSentence L | C φ ∧ Sat₁ V' φ} := by
  ext φ
  exact and_congr_right fun hφ ↦ by
    rw [sat₁_iff_classical_of_isPrenex V (hC φ hφ), sat₁_iff_classical_of_isPrenex V' (hC φ hφ)]

/-- **Theorem 4** (`theorem1` #1, `main.tex:811-817`):
1-satisfiability in the Bernays–Schönfinkel class is decidable (`ComputablePred`) for every
Gödel logic `G_V`. -/
theorem computablePred_bs_sat₁ (V : GoedelSet) :
    ComputablePred (fun φ : GSentence stdLang ↦ φ.IsBSSat ∧ Sat₁ V φ) := by
  let bound : RawGFormula → ℕ := fun r ↦ rawExPrefixLen r + (rawConstants r).length
  have hbound : Primrec bound :=
    nat_add.comp primrec_rawExPrefixLen (list_length.comp primrec_rawConstants)
  have hsat : PrimrecPred fun φ : GSentence stdLang ↦
      rawIsBSSat (ofGFormula φ) = true ∧
        RawFormula.SatOnFin (bound (ofGFormula φ)) (toRawFO 0 (ofGFormula φ)) :=
    (Primrec.eq.comp (primrec_rawIsBSSat.comp primrec_ofGFormula_sentence) (const true)).and
      (RawFormula.primrecRel_satOnFin.comp (hbound.comp primrec_ofGFormula_sentence)
        (primrec_toRawFO_zero.comp primrec_ofGFormula_sentence))
  refine hsat.computablePred.of_eq fun φ ↦ ?_
  rw [rawIsBSSat_ofGFormula]
  refine and_congr_right fun hbs ↦ ?_
  rw [sat₁_iff_classical_of_isPrenex V hbs.isPrenex]
  rcases GFormula.isBSSat_iff.mp hbs with ⟨hea, hff⟩
  rcases GFormula.isExAllPrenex_iff_exists.mp hea with ⟨k, m, ψ, hqf, rfl⟩
  have hψff : ψ.IsFuncFree := isFuncFree_of_alls m (isFuncFree_of_exs k hff)
  have hlen : bound (ofGFormula (GFormula.exs k (GFormula.alls m ψ))) =
      k + (formulaConstants ψ).length := by
    dsimp only [bound]
    rw [(ofGFormula_exs _).1, rawExPrefixLen_alls_of_isQF hqf, Nat.add_zero,
      rawConstants_ofGFormula, formulaConstants_exs, formulaConstants_alls]
  rw [hlen, classicalSat_iff_fin_model_of_exs_alls hqf hψff,
    exists_fin_model_iff_satOnFin hff]

private theorem isFuncFree_of_isMonadic {n : ℕ} :
    ∀ {φ : GFormula stdLang Empty n}, φ.IsMonadic → φ.IsFuncFree
  | .bot, _ => GFormula.isFuncFree_bot
  | .rel _ _, h => GFormula.isFuncFree_rel_iff.mpr (GFormula.isMonadic_rel_iff.mp h).2
  | .and _ _, h =>
    GFormula.isFuncFree_and_iff.mpr
      ⟨isFuncFree_of_isMonadic (GFormula.isMonadic_and_iff.mp h).1,
       isFuncFree_of_isMonadic (GFormula.isMonadic_and_iff.mp h).2⟩
  | .or _ _, h =>
    GFormula.isFuncFree_or_iff.mpr
      ⟨isFuncFree_of_isMonadic (GFormula.isMonadic_or_iff.mp h).1,
       isFuncFree_of_isMonadic (GFormula.isMonadic_or_iff.mp h).2⟩
  | .imp _ _, h =>
    GFormula.isFuncFree_imp_iff.mpr
      ⟨isFuncFree_of_isMonadic (GFormula.isMonadic_imp_iff.mp h).1,
       isFuncFree_of_isMonadic (GFormula.isMonadic_imp_iff.mp h).2⟩
  | .all _, h =>
    GFormula.isFuncFree_all_iff.mpr (isFuncFree_of_isMonadic (GFormula.isMonadic_all_iff.mp h))
  | .ex _, h =>
    GFormula.isFuncFree_ex_iff.mpr (isFuncFree_of_isMonadic (GFormula.isMonadic_ex_iff.mp h))

/-- **Corollary 1** (`main.tex:819-821`):
1-satisfiability in the monadic fragment is decidable (`ComputablePred`) for every Gödel logic
`G_V` in which `0` is isolated. -/
theorem computablePred_monadic_sat₁ {V : GoedelSet} (hiso : IsIsolatedIn V 0) :
    ComputablePred (fun φ : GSentence stdLang ↦ φ.IsMonadic ∧ Sat₁ V φ) := by
  let bound : RawGFormula → ℕ := fun r ↦ 2 ^ (rawUnaryRels r).length - 1
  have hpow : Primrec fun n : ℕ ↦ 2 ^ n :=
    (Primrec.nat_rec₁ (1 : ℕ) (nat_mul.comp (const 2) snd).to₂).of_eq fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => change 2 * Nat.rec 1 (fun _ acc ↦ 2 * acc) n = 2 ^ (n + 1); rw [ih]; ring
  have hbound : Primrec bound :=
    pred.comp (hpow.comp (list_length.comp primrec_rawUnaryRels))
  have hsat : PrimrecPred fun φ : GSentence stdLang ↦
      rawIsMonadic (ofGFormula φ) = true ∧
        RawFormula.SatOnFin (bound (ofGFormula φ)) (toRawFO 0 (ofGFormula φ)) :=
    (Primrec.eq.comp (primrec_rawIsMonadic.comp primrec_ofGFormula_sentence) (const true)).and
      (RawFormula.primrecRel_satOnFin.comp (hbound.comp primrec_ofGFormula_sentence)
        (primrec_toRawFO_zero.comp primrec_ofGFormula_sentence))
  refine hsat.computablePred.of_eq fun φ ↦ ?_
  rw [rawIsMonadic_ofGFormula]
  refine and_congr_right fun hmon ↦ ?_
  rw [sat₁_iff_classical_of_zero_isolated hiso φ, classicalSat_iff_fin_model_of_isMonadic hmon]
  have hpow_pos : 0 < 2 ^ (formulaUnaryRels φ).length := Nat.two_pow_pos _
  have hsucc : bound (ofGFormula φ) + 1 = 2 ^ (formulaUnaryRels φ).length := by
    dsimp only [bound]
    rw [rawUnaryRels_ofGFormula]
    omega
  rw [← exists_fin_model_iff_satOnFin (isFuncFree_of_isMonadic hmon) (bound (ofGFormula φ))]
  constructor
  · rintro ⟨I, hI⟩
    exact ⟨I.mapDomain (finCongr hsucc), by rw [GInterp.evalSentence_mapDomain]; exact hI⟩
  · rintro ⟨I, hI⟩
    exact ⟨I.mapDomain (finCongr hsucc.symm), by rw [GInterp.evalSentence_mapDomain]; exact hI⟩

end SatDecidability


end Papers.arxiv_2512_05772
