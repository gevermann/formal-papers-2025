module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenji Saotome, Koji Nakazawa,
   "Admissibility of Substitution Rule in Cyclic-Proof Systems", arXiv:2510.14749,
   https://arxiv.org/abs/2510.14749. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14749.Truncate
import Papers.arxiv_2510_14749.CLKIDSubstApp
import TauCeti.ModelTheory.Term.Substitution

/-!
# Admissibility of Substitution in Symbolic-Heap Separation Logic `CSL^ω` (Theorem 5)

This module formalizes Brotherston–Distefano–Petersen's cyclic-proof system `CSL^ω` for
symbolic-heap separation logic with inductive definitions and proves **Theorem 5**
(`thm: adm subst in CSLM`, `main.tex:961-966`) of Kenji Saotome and Koji Nakazawa,
*Admissibility of Substitution Rule in Cyclic-Proof Systems* (`arXiv:2510.14749`):

* **Language `slFuncLang`**: contains only the nullary constant `nil` and **no** positive-arity
  function symbols (`main.tex:223, 961`). Consequently every term (`slTerm_isAtomic`) and every
  substitution (`csl_subst_isAtomic`) is automatically atomic.
* **Symbolic heaps, productions, and `CSL^ω` rules** (`SymbolicHeap`, `SLProduction`, `SLSequent`,
  `CSLRule`, `ValidCSLRule`, `CSLTraceStep`, `cslSystem`): includes identity (`ax`), pure
  contradictions (`exFalsoNeq`), heap contradictions (`ptoNil`, `ptoDisj`), equality elimination
  (`eqElim`), reflexivity drop (`eqRefl`), case split (`caseEq`), weakening (`wk`), the
  separation-logic **Frame rule** (`frame`), `(Cut)`, `(Subst)`, and inductive predicate
  unfolding `(UL)` / `(UR)`.
* **Substitution-application property** (`csl_satisfiesSubstApp`): `cslSystem Φ` satisfies
  `SatisfiesSubstApp` over any infinite variable type `Var`.
* **Theorem 5** (`subst_admissible_csl`, `subst_admissible_csl_cutFree`, `main.tex:963-966`):
  `(Subst)` is admissible in both `CSL^ω` and cut-free `CSL^ω_-`, preserving all used rule kinds.
-/

namespace Papers.arxiv_2510_14749

open FirstOrder (Language)
open FirstOrder.Language (Term)

public section

universe u z

/-! ### Separation Logic Language (Constant `nil`, No Positive-Arity Function Symbols) -/

/-- First-order term language of symbolic-heap separation logic: a single nullary constant `nil`
and zero positive-arity function symbols (`main.tex:223, 961`). -/
@[expose]
def slFuncLang : Language.{0, 0} where
  Functions
    | 0 => Unit
    | _ + 1 => PEmpty
  Relations _ := PEmpty

/-- The separation-logic null constant `nil`. -/
@[expose]
def slNil {Var : Type z} : slFuncLang.Term Var :=
  .func (l := 0) () Fin.elim0

/-- Every term in symbolic-heap separation logic is atomic (a variable or the constant `nil`). -/
theorem slTerm_isAtomic {Var : Type z} (t : slFuncLang.Term Var) : TermIsAtomic t := by
  cases t with
  | var x => exact termIsAtomic_var x
  | func f ts =>
    rename_i l
    cases l with
    | zero => exact termIsAtomic_const f ts
    | succ _ => exact PEmpty.elim f

/-- Every substitution in `CSL^ω` is automatically atomic (`main.tex:961`). -/
theorem csl_subst_isAtomic {Var : Type z} (θ : Subst slFuncLang Var) : θ.IsAtomic :=
  Subst.isAtomic_iff_dom.mpr fun x _ => slTerm_isAtomic (θ x)

private theorem slTerm_subst_id {Var : Type z} (t : slFuncLang.Term Var) :
    t.subst Subst.id = t := by
  induction t with
  | var x => exact Subst.id_apply x
  | func f ts ih =>
    simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and]
    funext i; exact ih i

private theorem slTerm_subst_comp {Var : Type z} (t : slFuncLang.Term Var)
    (θ₁ θ₂ : Subst slFuncLang Var) :
    (t.subst θ₁).subst θ₂ = t.subst (θ₁.comp θ₂) := by
  rw [Term.subst_subst]
  congr 1; funext x; exact (Subst.comp_apply θ₁ θ₂ x).symm

/-! ### Symbolic Heaps, Inductive Definitions, and Entailments -/

/-- Signature for symbolic-heap separation logic with inductive predicates. -/
structure SLSignature where
  /-- Inductive predicate symbols. -/
  IndPred : Type u
  /-- Arity of each inductive predicate symbol. -/
  indArity : IndPred → ℕ

/-- An inductive predicate atom `P(t⃗)` in symbolic-heap separation logic. -/
@[ext]
structure SLIndAtom (S : SLSignature.{u}) (Var : Type z) where
  /-- Predicate symbol. -/
  pred : S.IndPred
  /-- Argument terms (variables or `nil`). -/
  args : Fin (S.indArity pred) → slFuncLang.Term Var

namespace SLIndAtom

variable {S : SLSignature.{u}} {Var : Type z}

/-- Free variables of an inductive predicate atom. -/
@[expose]
def fv [DecidableEq Var] (a : SLIndAtom S Var) : Finset Var :=
  Finset.univ.biUnion fun i => (a.args i).varFinset

/-- Apply a substitution to an inductive predicate atom. -/
@[expose]
def subst (a : SLIndAtom S Var) (θ : Subst slFuncLang Var) : SLIndAtom S Var where
  pred := a.pred
  args i := (a.args i).subst θ

@[simp]
theorem subst_id (a : SLIndAtom S Var) : a.subst Subst.id = a := by
  cases a with | mk P args =>
    unfold subst; congr 1; funext i; exact slTerm_subst_id _

theorem subst_comp (a : SLIndAtom S Var) (θ₁ θ₂ : Subst slFuncLang Var) :
    (a.subst θ₁).subst θ₂ = a.subst (θ₁.comp θ₂) := by
  cases a with | mk P args =>
    unfold subst; congr 1; funext i; exact slTerm_subst_comp _ _ _

theorem subst_congr [DecidableEq Var] (a : SLIndAtom S Var) {θ₁ θ₂ : Subst slFuncLang Var}
    (h : ∀ x ∈ a.fv, θ₁ x = θ₂ x) : a.subst θ₁ = a.subst θ₂ := by
  cases a with | mk P args =>
    unfold subst; congr 1; funext i
    apply subst_congr_varFinset
    intro x hx
    exact h x (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩)

theorem mem_fv_iff [DecidableEq Var] (a : SLIndAtom S Var) (x : Var) :
    x ∈ a.fv ↔ ∃ i : Fin (S.indArity a.pred), x ∈ (a.args i).varFinset := by
  simp [fv]

theorem subst_mk (P : S.IndPred) (args : Fin (S.indArity P) → slFuncLang.Term Var)
    (θ : Subst slFuncLang Var) :
    (⟨P, args⟩ : SLIndAtom S Var).subst θ = ⟨P, fun i => (args i).subst θ⟩ := rfl

theorem mem_fv_subst_iff [DecidableEq Var] (a : SLIndAtom S Var) (θ : Subst slFuncLang Var)
    (x : Var) : x ∈ (a.subst θ).fv ↔ ∃ y ∈ a.fv, x ∈ (θ y).varFinset := by
  simp only [mem_fv_iff, subst, varFinset_subst_eq, Finset.mem_biUnion]
  exact ⟨fun ⟨i, y, hy, hxy⟩ => ⟨y, ⟨i, hy⟩, hxy⟩, fun ⟨y, ⟨i, hy⟩, hxy⟩ => ⟨i, y, hy, hxy⟩⟩

end SLIndAtom

/-- Pure atomic formulas `t = u` and `t ≠ u` of symbolic-heap separation logic. -/
inductive PureAtom (Var : Type z) where
  | eq (t u : slFuncLang.Term Var)
  | neq (t u : slFuncLang.Term Var)

namespace PureAtom

variable {Var : Type z}

/-- Free variables of a pure atomic formula. -/
@[expose]
def fv [DecidableEq Var] : PureAtom Var → Finset Var
  | .eq t u => t.varFinset ∪ u.varFinset
  | .neq t u => t.varFinset ∪ u.varFinset

/-- Apply a substitution to a pure atomic formula. -/
@[expose]
def subst (θ : Subst slFuncLang Var) : PureAtom Var → PureAtom Var
  | .eq t u => .eq (t.subst θ) (u.subst θ)
  | .neq t u => .neq (t.subst θ) (u.subst θ)

@[simp]
theorem subst_id (p : PureAtom Var) : p.subst Subst.id = p := by
  cases p <;> simp [subst]

theorem subst_comp (p : PureAtom Var) (θ₁ θ₂ : Subst slFuncLang Var) :
    (p.subst θ₁).subst θ₂ = p.subst (θ₁.comp θ₂) := by
  cases p <;> simp only [subst, slTerm_subst_comp]

theorem subst_congr [DecidableEq Var] (p : PureAtom Var) {θ₁ θ₂ : Subst slFuncLang Var}
    (h : ∀ x ∈ p.fv, θ₁ x = θ₂ x) : p.subst θ₁ = p.subst θ₂ := by
  cases p with
  | eq t u =>
    exact congrArg₂ PureAtom.eq
      (subst_congr_varFinset fun x hx => h x (Finset.mem_union_left _ hx))
      (subst_congr_varFinset fun x hx => h x (Finset.mem_union_right _ hx))
  | neq t u =>
    exact congrArg₂ PureAtom.neq
      (subst_congr_varFinset fun x hx => h x (Finset.mem_union_left _ hx))
      (subst_congr_varFinset fun x hx => h x (Finset.mem_union_right _ hx))

theorem mem_fv_subst_iff [DecidableEq Var] (p : PureAtom Var) (θ : Subst slFuncLang Var)
    (x : Var) : x ∈ (p.subst θ).fv ↔ ∃ y ∈ p.fv, x ∈ (θ y).varFinset := by
  cases p <;>
    (simp only [fv, subst, Finset.mem_union, varFinset_subst_eq, Finset.mem_biUnion]
     exact ⟨by rintro (⟨y, hy, hx⟩ | ⟨y, hy, hx⟩); exacts [⟨y, Or.inl hy, hx⟩, ⟨y, Or.inr hy, hx⟩],
       by rintro ⟨y, hy | hy, hx⟩; exacts [Or.inl ⟨y, hy, hx⟩, Or.inr ⟨y, hy, hx⟩]⟩)

end PureAtom

/-- Spatial atomic formulas: points-to `t ↦ (u₁, ..., u_k)` and inductive predicate atoms
`P(t⃗)`. (The empty heap `emp` is represented by the empty multiset of spatial atoms.) -/
inductive SpatialAtom (S : SLSignature.{u}) (Var : Type z) where
  | pto (src : slFuncLang.Term Var) (dst : List (slFuncLang.Term Var))
  | ind (a : SLIndAtom S Var)

namespace SpatialAtom

variable {S : SLSignature.{u}} {Var : Type z}

/-- Free variables of a spatial atomic formula. -/
@[expose]
def fv [DecidableEq Var] : SpatialAtom S Var → Finset Var
  | .pto src dst => src.varFinset ∪ dst.foldr (fun t acc => t.varFinset ∪ acc) ∅
  | .ind a => a.fv

/-- Apply a substitution to a spatial atomic formula. -/
@[expose]
def subst (θ : Subst slFuncLang Var) : SpatialAtom S Var → SpatialAtom S Var
  | .pto src dst => .pto (src.subst θ) (dst.map (·.subst θ))
  | .ind a => .ind (a.subst θ)

@[simp]
theorem fv_ind [DecidableEq Var] (a : SLIndAtom S Var) :
    (SpatialAtom.ind a).fv = a.fv := rfl

@[simp]
theorem subst_ind (θ : Subst slFuncLang Var) (a : SLIndAtom S Var) :
    (SpatialAtom.ind a).subst θ = .ind (a.subst θ) := rfl

private theorem mem_foldr_varFinset [DecidableEq Var] (ts : List (slFuncLang.Term Var)) (x : Var) :
    x ∈ ts.foldr (fun t acc => t.varFinset ∪ acc) ∅ ↔ ∃ t ∈ ts, x ∈ t.varFinset := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

@[simp]
theorem subst_id (s : SpatialAtom S Var) : s.subst Subst.id = s := by
  cases s with
  | pto src dst =>
    simp only [subst, slTerm_subst_id, pto.injEq, true_and]
    induction dst with
    | nil => rfl
    | cons t ts ih => simp [ih]
  | ind a => simp [subst]

theorem subst_comp (s : SpatialAtom S Var) (θ₁ θ₂ : Subst slFuncLang Var) :
    (s.subst θ₁).subst θ₂ = s.subst (θ₁.comp θ₂) := by
  cases s with
  | pto src dst =>
    simp only [subst, slTerm_subst_comp, List.map_map, pto.injEq, true_and]
    exact List.map_congr_left fun t _ => slTerm_subst_comp t θ₁ θ₂
  | ind a => simp [subst, SLIndAtom.subst_comp]

theorem subst_congr [DecidableEq Var] (s : SpatialAtom S Var) {θ₁ θ₂ : Subst slFuncLang Var}
    (h : ∀ x ∈ s.fv, θ₁ x = θ₂ x) : s.subst θ₁ = s.subst θ₂ := by
  cases s with
  | pto src dst =>
    simp only [subst, pto.injEq]
    refine ⟨subst_congr_varFinset fun x hx => h x (Finset.mem_union_left _ hx), ?_⟩
    apply List.map_congr_left
    intro t ht
    apply subst_congr_varFinset
    intro x hx
    exact h x (Finset.mem_union_right _ ((mem_foldr_varFinset dst x).mpr ⟨t, ht, hx⟩))
  | ind a =>
    exact congrArg SpatialAtom.ind (SLIndAtom.subst_congr a h)

theorem mem_fv_subst_iff [DecidableEq Var] (s : SpatialAtom S Var) (θ : Subst slFuncLang Var)
    (x : Var) : x ∈ (s.subst θ).fv ↔ ∃ y ∈ s.fv, x ∈ (θ y).varFinset := by
  cases s with
  | pto src dst =>
    simp only [fv, subst, Finset.mem_union, mem_foldr_varFinset, List.mem_map]
    constructor
    · rintro (hx | ⟨_, ⟨t, ht, rfl⟩, hx⟩)
      · rcases Finset.mem_biUnion.mp (varFinset_subst_eq src θ ▸ hx) with ⟨y, hy, hxy⟩
        exact ⟨y, Or.inl hy, hxy⟩
      · rcases Finset.mem_biUnion.mp (varFinset_subst_eq t θ ▸ hx) with ⟨y, hy, hxy⟩
        exact ⟨y, Or.inr ⟨t, ht, hy⟩, hxy⟩
    · rintro ⟨y, hy | ⟨t, ht, hy⟩, hx⟩
      · left; rw [varFinset_subst_eq]; exact Finset.mem_biUnion.mpr ⟨y, hy, hx⟩
      · right; refine ⟨t.subst θ, ⟨t, ht, rfl⟩, ?_⟩
        rw [varFinset_subst_eq]; exact Finset.mem_biUnion.mpr ⟨y, hy, hx⟩
  | ind a => exact SLIndAtom.mem_fv_subst_iff a θ x

end SpatialAtom

/-- A symbolic heap `Π : Σ` consisting of a finite set of pure constraints `Π` and a multiset
(separating conjunction) of spatial atoms `Σ`. -/
@[ext]
structure SymbolicHeap (S : SLSignature.{u}) (Var : Type z) where
  /-- Pure conjuncts `Π`. -/
  pure : Finset (PureAtom Var)
  /-- Spatial separating conjuncts `Σ`. -/
  spatial : Multiset (SpatialAtom S Var)

namespace SymbolicHeap

variable {S : SLSignature.{u}} {Var : Type z}

/-- Separating conjunction `H₁ * H₂` of two symbolic heaps. -/
@[expose]
noncomputable def sepConj (H₁ H₂ : SymbolicHeap S Var) : SymbolicHeap S Var := by
  classical exact ⟨H₁.pure ∪ H₂.pure, H₁.spatial + H₂.spatial⟩

@[simp]
theorem sepConj_pure (H₁ H₂ : SymbolicHeap S Var) :
    (H₁.sepConj H₂).pure = by classical exact H₁.pure ∪ H₂.pure := rfl

@[simp]
theorem sepConj_spatial (H₁ H₂ : SymbolicHeap S Var) :
    (H₁.sepConj H₂).spatial = H₁.spatial + H₂.spatial := rfl

/-- Free variables of a symbolic heap. -/
noncomputable def fv [DecidableEq Var] (H : SymbolicHeap S Var) : Finset Var := by
  classical exact H.pure.biUnion PureAtom.fv ∪ H.spatial.toFinset.biUnion SpatialAtom.fv

theorem mem_fv_iff [DecidableEq Var] (H : SymbolicHeap S Var) (x : Var) :
    x ∈ H.fv ↔ (∃ p ∈ H.pure, x ∈ p.fv) ∨ (∃ s ∈ H.spatial, x ∈ s.fv) := by
  classical simp [fv]

/-- Apply a substitution to a symbolic heap. -/
noncomputable def subst (H : SymbolicHeap S Var) (θ : Subst slFuncLang Var) :
    SymbolicHeap S Var := by
  classical exact ⟨H.pure.image (PureAtom.subst θ), H.spatial.map (SpatialAtom.subst θ)⟩

@[simp]
theorem subst_pure (H : SymbolicHeap S Var) (θ : Subst slFuncLang Var) :
    (H.subst θ).pure = by classical exact H.pure.image (PureAtom.subst θ) := by
  rfl

@[simp]
theorem subst_spatial (H : SymbolicHeap S Var) (θ : Subst slFuncLang Var) :
    (H.subst θ).spatial = H.spatial.map (SpatialAtom.subst θ) := by
  rfl

@[simp]
theorem subst_id (H : SymbolicHeap S Var) : H.subst Subst.id = H := by
  classical
  ext x
  · simp [subst]
  · simp [subst]

theorem subst_comp (H : SymbolicHeap S Var) (θ₁ θ₂ : Subst slFuncLang Var) :
    (H.subst θ₁).subst θ₂ = H.subst (θ₁.comp θ₂) := by
  classical
  refine SymbolicHeap.ext ?_ ?_
  · ext x
    simp only [subst, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, (PureAtom.subst_comp p θ₁ θ₂).symm⟩
    · rintro ⟨p, hp, rfl⟩; exact ⟨p.subst θ₁, ⟨p, hp, rfl⟩, PureAtom.subst_comp p θ₁ θ₂⟩
  · simp only [subst, Multiset.map_map]
    exact Multiset.map_congr rfl fun s _ => SpatialAtom.subst_comp s θ₁ θ₂

theorem subst_congr [DecidableEq Var] (H : SymbolicHeap S Var) {θ₁ θ₂ : Subst slFuncLang Var}
    (h : ∀ x ∈ H.fv, θ₁ x = θ₂ x) : H.subst θ₁ = H.subst θ₂ := by
  classical
  ext x
  · simp only [subst, Finset.mem_image]
    constructor <;> rintro ⟨p, hp, rfl⟩
    · exact ⟨p, hp, (PureAtom.subst_congr p fun y hy => h y ((mem_fv_iff H y).mpr
        (Or.inl ⟨p, hp, hy⟩))).symm⟩
    · exact ⟨p, hp, PureAtom.subst_congr p fun y hy => h y ((mem_fv_iff H y).mpr
        (Or.inl ⟨p, hp, hy⟩))⟩
  · simp only [subst]
    rw [Multiset.map_congr rfl]
    intro s hs
    exact SpatialAtom.subst_congr s fun y hy => h y ((mem_fv_iff H y).mpr (Or.inr ⟨s, hs, hy⟩))

theorem mem_fv_subst_iff [DecidableEq Var] (H : SymbolicHeap S Var) (θ : Subst slFuncLang Var)
    (x : Var) : x ∈ (H.subst θ).fv ↔ ∃ y ∈ H.fv, x ∈ (θ y).varFinset := by
  classical
  simp only [mem_fv_iff, subst, Finset.mem_image, Multiset.mem_map]
  constructor
  · rintro (⟨_, ⟨p, hp, rfl⟩, hx⟩ | ⟨_, ⟨s, hs, rfl⟩, hx⟩)
    · rcases (PureAtom.mem_fv_subst_iff p θ x).mp hx with ⟨y, hy, hxy⟩
      exact ⟨y, Or.inl ⟨p, hp, hy⟩, hxy⟩
    · rcases (SpatialAtom.mem_fv_subst_iff s θ x).mp hx with ⟨y, hy, hxy⟩
      exact ⟨y, Or.inr ⟨s, hs, hy⟩, hxy⟩
  · rintro ⟨y, ⟨p, hp, hy⟩ | ⟨s, hs, hy⟩, hxy⟩
    · exact Or.inl ⟨p.subst θ, ⟨p, hp, rfl⟩, (PureAtom.mem_fv_subst_iff p θ x).mpr ⟨y, hy, hxy⟩⟩
    · exact Or.inr ⟨s.subst θ, ⟨s, hs, rfl⟩, (SpatialAtom.mem_fv_subst_iff s θ x).mpr ⟨y, hy, hxy⟩⟩

theorem sepConj_subst (H₁ H₂ : SymbolicHeap S Var) (θ : Subst slFuncLang Var) :
    (H₁.sepConj H₂).subst θ = (H₁.subst θ).sepConj (H₂.subst θ) := by
  classical
  ext x
  · simp [sepConj, subst, Finset.image_union]
  · simp [sepConj, subst, Multiset.map_add]

/-- The finite set of inductive predicate atoms occurring spatially in `H`. -/
noncomputable def indAtoms (H : SymbolicHeap S Var) : Finset (SLIndAtom S Var) := by
  classical
  exact H.spatial.toFinset.biUnion fun s =>
    match s with
    | .ind a => {a}
    | .pto .. => ∅

theorem mem_indAtoms_iff (H : SymbolicHeap S Var) (a : SLIndAtom S Var) :
    a ∈ H.indAtoms ↔ SpatialAtom.ind a ∈ H.spatial := by
  classical
  simp only [indAtoms, Finset.mem_biUnion, Multiset.mem_toFinset]
  constructor
  · rintro ⟨s, hs, ha⟩
    cases s with
    | pto => simp at ha
    | ind b => rw [Finset.mem_singleton.mp ha]; exact hs
  · intro ha
    exact ⟨.ind a, ha, Finset.mem_singleton_self a⟩

theorem subst_indAtoms_mem {H : SymbolicHeap S Var} {a : SLIndAtom S Var}
    (ha : a ∈ H.indAtoms) (θ : Subst slFuncLang Var) : a.subst θ ∈ (H.subst θ).indAtoms := by
  rw [mem_indAtoms_iff] at ha ⊢
  exact Multiset.mem_map.mpr ⟨.ind a, ha, rfl⟩

/-- Map a term valuation `σ : α → slFuncLang.Term Var` across a symbolic heap over `α`. -/
@[expose]
noncomputable def mapVars {α : Type*} (H : SymbolicHeap S α) (σ : α → slFuncLang.Term Var) :
    SymbolicHeap S Var := by
  classical
  exact
    { pure := H.pure.image fun p =>
        match p with
        | .eq t u => .eq (t.subst σ) (u.subst σ)
        | .neq t u => .neq (t.subst σ) (u.subst σ)
      spatial := H.spatial.map fun s =>
        match s with
        | .pto src dst => .pto (src.subst σ) (dst.map (·.subst σ))
        | .ind a => .ind ⟨a.pred, fun i => (a.args i).subst σ⟩ }

theorem mapVars_subst {α : Type*} (H : SymbolicHeap S α) (σ : α → slFuncLang.Term Var)
    (θ : Subst slFuncLang Var) :
    (H.mapVars σ).subst θ = H.mapVars (fun v => (σ v).subst θ) := by
  classical
  refine SymbolicHeap.ext ?_ ?_
  · ext x
    simp only [mapVars, subst, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      cases p <;> simp [PureAtom.subst, Term.subst_subst]
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, ⟨p, hp, rfl⟩, ?_⟩
      cases p <;> simp [PureAtom.subst, Term.subst_subst]
  · simp only [mapVars, subst, Multiset.map_map]
    refine Multiset.map_congr rfl fun s _ => ?_
    cases s with
    | pto src dst =>
      simp only [Function.comp_apply, SpatialAtom.subst, Term.subst_subst, List.map_map,
        SpatialAtom.pto.injEq, true_and]
      exact List.map_congr_left fun t _ => Term.subst_subst ..
    | ind a =>
      simp only [Function.comp_apply, SpatialAtom.subst, SLIndAtom.subst, SpatialAtom.ind.injEq,
        SLIndAtom.mk.injEq, heq_eq_eq, true_and]
      funext i; exact Term.subst_subst ..

end SymbolicHeap

/-- An inductive predicate production `P(x₁, ..., x_k) ⇐ ∃ y₁...y_m. (Π : Σ)` in `CSL^ω`
(Brotherston–Distefano–Petersen 2011). -/
structure SLProduction (S : SLSignature.{u}) where
  /-- Head inductive predicate symbol. -/
  headPred : S.IndPred
  /-- Number of existentially quantified body variables. -/
  numExist : ℕ
  /-- Symbolic-heap body over head parameters `Fin (indArity headPred)` and existential variables
  `Fin numExist`. -/
  body : SymbolicHeap S (Fin (S.indArity headPred) ⊕ Fin numExist)

namespace SLProduction

variable {S : SLSignature.{u}} {Var : Type z}

/-- Instantiate a production body with head arguments `us` and existential witnesses `vs`. -/
@[expose]
noncomputable def instBody (ρ : SLProduction S)
    (us : Fin (S.indArity ρ.headPred) → slFuncLang.Term Var)
    (vs : Fin ρ.numExist → slFuncLang.Term Var) : SymbolicHeap S Var :=
  ρ.body.mapVars (Sum.elim us vs)

theorem mem_instBody_pure_iff (ρ : SLProduction S)
    (us : Fin (S.indArity ρ.headPred) → slFuncLang.Term Var)
    (vs : Fin ρ.numExist → slFuncLang.Term Var) (p : PureAtom Var) :
    p ∈ (ρ.instBody us vs).pure ↔ ∃ q ∈ ρ.body.pure,
      (match q with
       | .eq t u => PureAtom.eq (t.subst (Sum.elim us vs)) (u.subst (Sum.elim us vs))
       | .neq t u => PureAtom.neq (t.subst (Sum.elim us vs)) (u.subst (Sum.elim us vs))) = p := by
  classical
  simp only [instBody, SymbolicHeap.mapVars, Finset.mem_image]
  exact exists_congr fun q => and_congr_right fun _ => by cases q <;> rfl

theorem instBody_spatial (ρ : SLProduction S)
    (us : Fin (S.indArity ρ.headPred) → slFuncLang.Term Var)
    (vs : Fin ρ.numExist → slFuncLang.Term Var) :
    (ρ.instBody us vs).spatial = ρ.body.spatial.map fun s =>
      match s with
      | .pto src dst => .pto (src.subst (Sum.elim us vs)) (dst.map (·.subst (Sum.elim us vs)))
      | .ind a => .ind ⟨a.pred, fun i => (a.args i).subst (Sum.elim us vs)⟩ := by
  classical
  simp only [instBody, SymbolicHeap.mapVars]
  exact Multiset.map_congr rfl fun s _ => by cases s <;> rfl

theorem instBody_subst (ρ : SLProduction S)
    (us : Fin (S.indArity ρ.headPred) → slFuncLang.Term Var)
    (vs : Fin ρ.numExist → slFuncLang.Term Var) (θ : Subst slFuncLang Var) :
    (ρ.instBody us vs).subst θ =
      ρ.instBody (fun i => (us i).subst θ) (fun j => (vs j).subst θ) := by
  unfold instBody
  rw [SymbolicHeap.mapVars_subst]
  congr 1; funext x; cases x <;> rfl

end SLProduction

/-- Finite inductive definition set `Φ` for `CSL^ω`. -/
abbrev SLIndDefSet (S : SLSignature.{u}) := Finset (SLProduction S)

/-- A symbolic-heap separation-logic sequent `H ⊢ Δ` (single LHS heap entailing a finite
disjunction `Δ` of RHS heaps). -/
@[ext]
structure SLSequent (S : SLSignature.{u}) (Var : Type z) where
  /-- Antecedent symbolic heap. -/
  lhs : SymbolicHeap S Var
  /-- Succedent finite disjunction of symbolic heaps. -/
  rhs : Finset (SymbolicHeap S Var)

namespace SLSequent

variable {S : SLSignature.{u}} {Var : Type z}

/-- Free variables of a separation-logic sequent. -/
noncomputable def fv [DecidableEq Var] (e : SLSequent S Var) : Finset Var :=
  e.lhs.fv ∪ e.rhs.biUnion SymbolicHeap.fv

theorem mem_fv_iff [DecidableEq Var] (e : SLSequent S Var) (x : Var) :
    x ∈ e.fv ↔ x ∈ e.lhs.fv ∨ ∃ H ∈ e.rhs, x ∈ H.fv := by
  simp [fv]

/-- Apply a substitution to a separation-logic sequent. -/
noncomputable def subst (e : SLSequent S Var) (θ : Subst slFuncLang Var) : SLSequent S Var := by
  classical exact ⟨e.lhs.subst θ, e.rhs.image (fun H => H.subst θ)⟩

@[simp]
theorem subst_lhs (e : SLSequent S Var) (θ : Subst slFuncLang Var) :
    (e.subst θ).lhs = e.lhs.subst θ := by
  rfl

@[simp]
theorem subst_rhs (e : SLSequent S Var) (θ : Subst slFuncLang Var) :
    (e.subst θ).rhs = by classical exact e.rhs.image (fun H => H.subst θ) := by
  rfl

@[simp]
theorem subst_id (e : SLSequent S Var) : e.subst Subst.id = e := by
  classical
  cases e with | mk l r =>
    refine SLSequent.ext ?_ ?_
    · exact SymbolicHeap.subst_id l
    · ext x; simp [subst]

theorem subst_comp (e : SLSequent S Var) (θ₁ θ₂ : Subst slFuncLang Var) :
    (e.subst θ₁).subst θ₂ = e.subst (θ₁.comp θ₂) := by
  classical
  cases e with | mk l r =>
    refine SLSequent.ext ?_ ?_
    · exact SymbolicHeap.subst_comp l θ₁ θ₂
    · ext x
      simp only [subst, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨H, hH, rfl⟩, rfl⟩; exact ⟨H, hH, (SymbolicHeap.subst_comp H θ₁ θ₂).symm⟩
      · rintro ⟨H, hH, rfl⟩; exact ⟨H.subst θ₁, ⟨H, hH, rfl⟩, SymbolicHeap.subst_comp H θ₁ θ₂⟩

theorem subst_congr [DecidableEq Var] (e : SLSequent S Var) {θ₁ θ₂ : Subst slFuncLang Var}
    (h : ∀ x ∈ e.fv, θ₁ x = θ₂ x) : e.subst θ₁ = e.subst θ₂ := by
  classical
  cases e with | mk l r =>
    have hl : l.subst θ₁ = l.subst θ₂ :=
      SymbolicHeap.subst_congr l fun x hx => h x ((mem_fv_iff ⟨l, r⟩ x).mpr (Or.inl hx))
    have hr : r.image (fun H => H.subst θ₁) = r.image (fun H => H.subst θ₂) := by
      ext H
      simp only [Finset.mem_image]
      constructor <;> rintro ⟨H₀, hH₀, rfl⟩
      · exact ⟨H₀, hH₀, (SymbolicHeap.subst_congr H₀ fun x hx =>
          h x ((mem_fv_iff ⟨l, r⟩ x).mpr (Or.inr ⟨H₀, hH₀, hx⟩))).symm⟩
      · exact ⟨H₀, hH₀, SymbolicHeap.subst_congr H₀ fun x hx =>
          h x ((mem_fv_iff ⟨l, r⟩ x).mpr (Or.inr ⟨H₀, hH₀, hx⟩))⟩
    exact SLSequent.ext hl hr

theorem mem_fv_subst_iff [DecidableEq Var] (e : SLSequent S Var) (θ : Subst slFuncLang Var)
    (x : Var) : x ∈ (e.subst θ).fv ↔ ∃ y ∈ e.fv, x ∈ (θ y).varFinset := by
  classical
  simp only [mem_fv_iff, subst_lhs, subst_rhs, Finset.mem_image]
  constructor
  · rintro (hx | ⟨_, ⟨H, hH, rfl⟩, hx⟩)
    · rcases (SymbolicHeap.mem_fv_subst_iff e.lhs θ x).mp hx with ⟨y, hy, hxy⟩
      exact ⟨y, Or.inl hy, hxy⟩
    · rcases (SymbolicHeap.mem_fv_subst_iff H θ x).mp hx with ⟨y, hy, hxy⟩
      exact ⟨y, Or.inr ⟨H, hH, hy⟩, hxy⟩
  · rintro ⟨y, hy | ⟨H, hH, hy⟩, hx⟩
    · exact Or.inl ((SymbolicHeap.mem_fv_subst_iff e.lhs θ x).mpr ⟨y, hy, hx⟩)
    · exact Or.inr ⟨H.subst θ, ⟨H, hH, rfl⟩, (SymbolicHeap.mem_fv_subst_iff H θ x).mpr ⟨y, hy, hx⟩⟩

end SLSequent

/-! ### `CSL^ω` Inference Rules, Traces, and `CyclicSystem` Instance -/

/-- Rule kinds of Brotherston–Distefano–Petersen's `CSL^ω` (`main.tex:961-966`). -/
inductive CSLRuleKind where
  | ax
  | exFalsoNeq
  | ptoNil
  | ptoDisj
  | eqElim
  | eqRefl
  | caseEq
  | wk
  | frame
  | cut
  | subst
  | ul
  | ur
  deriving DecidableEq

/-- Simultaneous two-variable substitution `[x ↦ t, y ↦ u]` in `slFuncLang`. -/
def slSwap {Var : Type z} [DecidableEq Var] (x y : Var) (t u : slFuncLang.Term Var) :
    Subst slFuncLang Var :=
  (Subst.single x t).update y u

private theorem slSwap_apply_x {Var : Type z} [DecidableEq Var] {x y : Var} (hxy : x ≠ y)
    (t u : slFuncLang.Term Var) : slSwap x y t u x = t := by
  unfold slSwap; rw [Subst.update_of_ne _ hxy, Subst.update_self]

private theorem slSwap_apply_y {Var : Type z} [DecidableEq Var] (x y : Var)
    (t u : slFuncLang.Term Var) : slSwap x y t u y = u := by
  unfold slSwap; exact Subst.update_self _ _ _

private theorem slSwap_apply_other {Var : Type z} [DecidableEq Var] {x y v : Var}
    (hvx : v ≠ x) (hvy : v ≠ y) (t u : slFuncLang.Term Var) : slSwap x y t u v = .var v := by
  unfold slSwap; rw [Subst.update_of_ne _ hvy, Subst.update_of_ne _ hvx, Subst.id_apply]

/-- Concrete inference rules of `CSL^ω`. -/
inductive CSLRule (S : SLSignature.{u}) (Var : Type z) where
  | ax
  | exFalsoNeq (t : slFuncLang.Term Var)
  | ptoNil (dst : List (slFuncLang.Term Var))
  | ptoDisj (t : slFuncLang.Term Var) (dst₁ dst₂ : List (slFuncLang.Term Var))
  | eqElim (H : SymbolicHeap S Var) (Δ : Finset (SymbolicHeap S Var))
      (x y : Var) (t u : slFuncLang.Term Var)
  | eqRefl (H : SymbolicHeap S Var) (Δ : Finset (SymbolicHeap S Var))
      (H' : SymbolicHeap S Var) (t : slFuncLang.Term Var)
  | caseEq (H : SymbolicHeap S Var) (Δ : Finset (SymbolicHeap S Var))
      (t u : slFuncLang.Term Var)
  | wk
  | frame (H : SymbolicHeap S Var) (Δ : Finset (SymbolicHeap S Var)) (F : SymbolicHeap S Var)
  | cut (Hcut : SymbolicHeap S Var)
  | subst (θ : Subst slFuncLang Var)
  | ul (H : SymbolicHeap S Var) (Δ : Finset (SymbolicHeap S Var))
      (P : S.IndPred) (u : Fin (S.indArity P) → slFuncLang.Term Var)
      (prods : List (SLProduction S))
      (ys : (i : Fin prods.length) → Fin (prods[i.val]).numExist → Var)
  | ur (H : SymbolicHeap S Var) (Δ : Finset (SymbolicHeap S Var))
      (H' : SymbolicHeap S Var) (ρ : SLProduction S)
      (us : Fin (S.indArity ρ.headPred) → slFuncLang.Term Var)
      (vs : Fin ρ.numExist → slFuncLang.Term Var)

namespace CSLRule

variable {S : SLSignature.{u}} {Var : Type z}

/-- Rule-name tag of a `CSLRule`. -/
@[expose]
def kind : CSLRule S Var → CSLRuleKind
  | .ax => .ax
  | .exFalsoNeq _ => .exFalsoNeq
  | .ptoNil _ => .ptoNil
  | .ptoDisj .. => .ptoDisj
  | .eqElim .. => .eqElim
  | .eqRefl .. => .eqRefl
  | .caseEq .. => .caseEq
  | .wk => .wk
  | .frame .. => .frame
  | .cut _ => .cut
  | .subst _ => .subst
  | .ul .. => .ul
  | .ur .. => .ur

/-- Substitution extractor: `some θ` iff the rule is `(Subst)` with `θ`. -/
@[expose]
def asSubst : CSLRule S Var → Option (Subst slFuncLang Var)
  | .subst θ => some θ
  | _ => none

end CSLRule

section CSLSystemDef

variable {S : SLSignature.{u}} {Var : Type z} [DecidableEq Var]

/-- Validity of a `CSL^ω` inference rule instance. -/
@[expose]
def ValidCSLRule (Φ : SLIndDefSet S) (r : CSLRule S Var) (concl : SLSequent S Var) {n : ℕ}
    (prems : Fin n → SLSequent S Var) : Prop := by
  classical
  exact match r with
  | .ax =>
      n = 0 ∧ concl.lhs ∈ concl.rhs
  | .exFalsoNeq t =>
      n = 0 ∧ PureAtom.neq t t ∈ concl.lhs.pure
  | .ptoNil dst =>
      n = 0 ∧ SpatialAtom.pto slNil dst ∈ concl.lhs.spatial
  | .ptoDisj t dst₁ dst₂ =>
      n = 0 ∧ ({SpatialAtom.pto t dst₁, SpatialAtom.pto t dst₂} : Multiset _) ≤ concl.lhs.spatial
  | .eqElim H Δ x y t u =>
      ∃ h : n = 1,
        x ≠ y ∧
        concl =
          ⟨⟨insert (.eq t u) (H.subst (slSwap x y t u)).pure, (H.subst (slSwap x y t u)).spatial⟩,
            Δ.image (fun K => K.subst (slSwap x y t u))⟩ ∧
        prems ⟨0, by omega⟩ =
          ⟨H.subst (slSwap x y u t), Δ.image (fun K => K.subst (slSwap x y u t))⟩
  | .eqRefl H Δ H' t =>
      ∃ h : n = 1,
        concl = ⟨H, insert ⟨insert (.eq t t) H'.pure, H'.spatial⟩ Δ⟩ ∧
        prems ⟨0, by omega⟩ = ⟨H, insert H' Δ⟩
  | .caseEq H Δ t u =>
      ∃ h : n = 2,
        concl = ⟨H, Δ⟩ ∧
        prems ⟨0, by omega⟩ = ⟨⟨insert (.eq t u) H.pure, H.spatial⟩, Δ⟩ ∧
        prems ⟨1, by omega⟩ = ⟨⟨insert (.neq t u) H.pure, H.spatial⟩, Δ⟩
  | .wk =>
      ∃ h : n = 1,
        (prems ⟨0, by omega⟩).lhs.pure ⊆ concl.lhs.pure ∧
        (prems ⟨0, by omega⟩).lhs.spatial = concl.lhs.spatial ∧
        (prems ⟨0, by omega⟩).rhs ⊆ concl.rhs
  | .frame H Δ F =>
      ∃ h : n = 1,
        concl = ⟨H.sepConj F, Δ.image (fun K => K.sepConj F)⟩ ∧
        prems ⟨0, by omega⟩ = ⟨H, Δ⟩
  | .cut Hcut =>
      ∃ h : n = 2,
        prems ⟨0, by omega⟩ = ⟨concl.lhs, insert Hcut concl.rhs⟩ ∧
        prems ⟨1, by omega⟩ = ⟨Hcut, concl.rhs⟩
  | .subst θ =>
      ∃ h : n = 1, concl = (prems ⟨0, by omega⟩).subst θ
  | .ul H Δ P u prods ys =>
      ∃ h : n = prods.length,
        concl = ⟨⟨H.pure, SpatialAtom.ind ⟨P, u⟩ ::ₘ H.spatial⟩, Δ⟩ ∧
        prods.Nodup ∧
        (∀ ρ, ρ ∈ prods ↔ ρ ∈ Φ ∧ ρ.headPred = P) ∧
        ∀ (i : Fin prods.length),
          ∃ (hP : (prods[i.val]).headPred = P),
            Function.Injective (ys i) ∧
            (∀ k, ys i k ∉ concl.fv) ∧
            prems ⟨i.val, by omega⟩ =
              ⟨((prods[i.val]).instBody (fun j => u (hP ▸ j)) (fun k => .var (ys i k))).sepConj H,
                Δ⟩
  | .ur H Δ H' ρ us vs =>
      ∃ h : n = 1,
        ρ ∈ Φ ∧
        concl = ⟨H, insert ⟨H'.pure, SpatialAtom.ind ⟨ρ.headPred, us⟩ ::ₘ H'.spatial⟩ Δ⟩ ∧
        prems ⟨0, by omega⟩ = ⟨H, insert ((ρ.instBody us vs).sepConj H') Δ⟩

/-- Single-step trace relation for `CSL^ω`. -/
@[expose]
def CSLTraceStep (r : CSLRule S Var) (concl : SLSequent S Var) {n : ℕ}
    (prems : Fin n → SLSequent S Var) (i : Fin n)
    (a b : SLIndAtom S Var) (prog : Bool) : Prop := by
  classical
  exact match r with
  | .subst θ =>
      prog = false ∧ b ∈ (prems i).lhs.indAtoms ∧ a = b.subst θ ∧ a ∈ concl.lhs.indAtoms
  | .eqElim H _ x y t u =>
      prog = false ∧
      ∃ a₀ ∈ H.indAtoms,
        a = a₀.subst (slSwap x y t u) ∧
        b = a₀.subst (slSwap x y u t) ∧
        a ∈ concl.lhs.indAtoms ∧ b ∈ (prems i).lhs.indAtoms
  | .ul H _ P u prods ys =>
      (prog = false ∧ a = b ∧ a ∈ H.indAtoms ∧
        a ∈ concl.lhs.indAtoms ∧ b ∈ (prems i).lhs.indAtoms) ∨
      (prog = true ∧ a = ⟨P, u⟩ ∧ a ∈ concl.lhs.indAtoms ∧ b ∈ (prems i).lhs.indAtoms ∧
        ∃ (hi : i.val < prods.length) (hP : (prods[i.val]).headPred = P),
          b ∈ ((prods[i.val]).instBody (fun j => u (hP ▸ j))
            (fun k => .var (ys ⟨i.val, hi⟩ k))).indAtoms)
  | _ =>
      prog = false ∧ a = b ∧ a ∈ concl.lhs.indAtoms ∧ b ∈ (prems i).lhs.indAtoms

/-- The `CSL^ω` cyclic-proof system for a finite inductive definition set `Φ`. -/
@[expose]
noncomputable def cslSystem (Φ : SLIndDefSet S) : CyclicSystem slFuncLang Var where
  Seq := SLSequent S Var
  Rule := CSLRule S Var
  RuleKind := CSLRuleKind
  IndAtom := SLIndAtom S Var
  ruleKind := CSLRule.kind
  asSubst := CSLRule.asSubst
  mkSubst := CSLRule.subst
  asSubst_mkSubst _ := rfl
  fv := SLSequent.fv
  substSeq := SLSequent.subst
  substSeq_id := SLSequent.subst_id
  substSeq_comp := SLSequent.subst_comp
  substSeq_congr e _ _ h := SLSequent.subst_congr e h
  antAtoms e := e.lhs.indAtoms
  substAtom := SLIndAtom.subst
  substAtom_id := SLIndAtom.subst_id
  substAtom_comp := SLIndAtom.subst_comp
  substAtom_congr {e a} _ _ ha h := by
    apply SLIndAtom.subst_congr
    intro x hx
    apply h
    rw [SLSequent.mem_fv_iff]
    exact Or.inl ((SymbolicHeap.mem_fv_iff _ _).mpr
      (Or.inr ⟨.ind a, (SymbolicHeap.mem_indAtoms_iff _ _).mp ha, hx⟩))
  substAtom_mem {e a} θ ha := by
    change a.subst θ ∈ (e.subst θ).lhs.indAtoms
    rw [SLSequent.subst_lhs]
    exact SymbolicHeap.subst_indAtoms_mem ha θ
  ValidRule := ValidCSLRule Φ
  validRule_subst_iff {r θ} hr {e n prems} := by
    cases r with
    | subst θ' =>
      simp only [CSLRule.asSubst, Option.some.injEq] at hr
      subst hr; rfl
    | _ => simp [CSLRule.asSubst] at hr
  TraceStep := CSLTraceStep
  traceStep_mem {r concl n prems i a b prog} h := by
    cases r with
    | subst θ => exact ⟨h.2.2.2, h.2.1⟩
    | eqElim => rcases h.2 with ⟨_, _, _, _, ha, hb⟩; exact ⟨ha, hb⟩
    | ul => rcases h with ⟨_, _, _, ha, hb⟩ | ⟨_, _, ha, hb, _⟩ <;> exact ⟨ha, hb⟩
    | _ => exact ⟨h.2.2.1, h.2.2.2⟩
  traceStep_subst_iff {r θ} hr {e n prems i a b prog} hval := by
    cases r with
    | subst θ' =>
      simp only [CSLRule.asSubst, Option.some.injEq] at hr
      subst hr
      rcases hval with ⟨rfl, rfl⟩
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hi
      simp only [CSLTraceStep]
      exact ⟨fun ⟨hp, hb, ha, _⟩ => ⟨hp, hb, ha⟩,
        fun ⟨hp, hb, ha⟩ => ⟨hp, hb, ha, ha ▸ by
          change b.subst θ' ∈ ((prems ⟨0, by omega⟩).subst θ').lhs.indAtoms
          rw [SLSequent.subst_lhs]
          exact SymbolicHeap.subst_indAtoms_mem hb θ'⟩⟩
    | _ => simp [CSLRule.asSubst] at hr

/-! ### Substitution-Application Property for `CSL^ω` and Theorem 5 -/

private def slRestrictSubst (θ : Subst slFuncLang Var) (A : Finset Var) :
    Subst slFuncLang Var where
  toFun x := if x ∈ A then θ x else .var x
  finite_support := A.finite_toSet.subset fun x hx => by
    simp only [Set.mem_ofPred_eq, Finset.mem_coe] at hx ⊢
    by_contra h
    simp [h] at hx

/-- Helper lifting a single-substitution stability witness on a non-`(UL)` `CSL^ω` rule into the
full `PSClosure` + free-variable containment form required by `SatisfiesSubstApp`. -/
private theorem csl_nonFresh_of_single (Φ : SLIndDefSet S)
    {r : CSLRule S Var} {concl : SLSequent S Var} {n : ℕ}
    {prems : Fin n → SLSequent S Var} {θ : Subst slFuncLang Var}
    (hsingle : ∀ σ : Subst slFuncLang Var,
      ∃ r' : CSLRule S Var,
        r'.kind = r.kind ∧
        r'.asSubst = none ∧
        ValidCSLRule Φ r' (concl.subst σ) (fun i => (prems i).subst σ) ∧
        ∀ (i : Fin n) (a b : SLIndAtom S Var) (prog : Bool),
          CSLTraceStep r concl prems i a b prog →
          CSLTraceStep r' (concl.subst σ) (fun j => (prems j).subst σ) i
            (a.subst σ) (b.subst σ) prog) :
    ∃ (r' : CSLRule S Var) (θs : Fin n → Subst slFuncLang Var),
      r'.kind = r.kind ∧
      r'.asSubst = none ∧
      ValidCSLRule Φ r' (concl.subst θ) (fun i => (prems i).subst (θs i)) ∧
      (∀ i, PSClosure {θ} ((prems i).fv ∪ concl.fv) (θs i)) ∧
      (∀ i, ((prems i).subst (θs i)).fv ⊆ (concl.subst θ).fv ∪ (prems i).fv ∪ concl.fv) ∧
      ∀ (i : Fin n) (a b : SLIndAtom S Var) (prog : Bool),
        CSLTraceStep r concl prems i a b prog →
        CSLTraceStep r' (concl.subst θ) (fun j => (prems j).subst (θs j)) i
          (a.subst θ) (b.subst (θs i)) prog := by
  classical
  let σ : Subst slFuncLang Var := slRestrictSubst θ concl.fv
  have hσ_mem : ∀ {x}, x ∈ concl.fv → σ x = θ x := fun hx => by
    change (if _ ∈ concl.fv then _ else _) = _; simp [hx]
  have hσ_not : ∀ {x}, x ∉ concl.fv → σ x = .var x := fun hx => by
    change (if _ ∈ concl.fv then _ else _) = _; simp [hx]
  have hconcl_σ : concl.subst σ = concl.subst θ :=
    SLSequent.subst_congr concl fun x hx => hσ_mem hx
  have hprem_pick : ∀ i : Fin n,
      ∃ θi : Subst slFuncLang Var,
        PSClosure {θ} ((prems i).fv ∪ concl.fv) θi ∧
        (∀ x ∈ concl.fv, θi x = θ x) ∧
        (∀ x ∈ (prems i).fv \ concl.fv, θi x = .var x) := by
    intro i
    have hunion : concl.fv ∪ ((prems i).fv \ concl.fv) = (prems i).fv ∪ concl.fv := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    rcases exists_atomic_id_on_extra θ concl.fv ((prems i).fv \ concl.fv)
        disjoint_sdiff_self_right with ⟨θi, hpsc, hA, hB⟩
    rw [hunion] at hpsc
    exact ⟨θi, hpsc, hA, hB⟩
  let θs : Fin n → Subst slFuncLang Var := fun i => Classical.choose (hprem_pick i)
  have hθs_spec : ∀ i, PSClosure {θ} ((prems i).fv ∪ concl.fv) (θs i) ∧
      (∀ x ∈ concl.fv, θs i x = θ x) ∧
      (∀ x ∈ (prems i).fv \ concl.fv, θs i x = .var x) :=
    fun i => Classical.choose_spec (hprem_pick i)
  have hθs_eq_σ : ∀ i x, x ∈ (prems i).fv → θs i x = σ x := by
    intro i x hx
    by_cases hc : x ∈ concl.fv
    · rw [(hθs_spec i).2.1 x hc, hσ_mem hc]
    · rw [(hθs_spec i).2.2 x (Finset.mem_sdiff.mpr ⟨hx, hc⟩), hσ_not hc]
  have hprems_σ : (fun i => (prems i).subst σ) = fun i => (prems i).subst (θs i) := by
    funext i
    exact SLSequent.subst_congr (prems i) fun x hx => (hθs_eq_σ i x hx).symm
  rcases hsingle σ with ⟨r', hkind, has, hval, htr⟩
  rw [hconcl_σ, hprems_σ] at hval htr
  refine ⟨r', θs, hkind, has, hval, fun i => (hθs_spec i).1, ?_, ?_⟩
  · intro i x hx
    rcases (SLSequent.mem_fv_subst_iff (prems i) (θs i) x).mp hx with ⟨y, hy, hxy⟩
    by_cases hyc : y ∈ concl.fv
    · rw [(hθs_spec i).2.1 y hyc] at hxy
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        ((SLSequent.mem_fv_subst_iff concl θ x).mpr ⟨y, hyc, hxy⟩))
    · rw [(hθs_spec i).2.2 y (Finset.mem_sdiff.mpr ⟨hy, hyc⟩)] at hxy
      have hxy' : x = y := by simpa [Term.varFinset] using hxy
      subst hxy'
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hy)
  · intro i a b prog hstep
    have hmem := (cslSystem Φ).traceStep_mem hstep
    have ha_eq : a.subst σ = a.subst θ := by
      apply SLIndAtom.subst_congr
      intro x hx
      apply hσ_mem
      rw [SLSequent.mem_fv_iff]
      exact Or.inl ((SymbolicHeap.mem_fv_iff _ _).mpr
        (Or.inr ⟨.ind a, (SymbolicHeap.mem_indAtoms_iff _ _).mp hmem.1, hx⟩))
    have hb_eq : b.subst σ = b.subst (θs i) := by
      apply SLIndAtom.subst_congr
      intro x hx
      refine (hθs_eq_σ i x ?_).symm
      rw [SLSequent.mem_fv_iff]
      exact Or.inl ((SymbolicHeap.mem_fv_iff _ _).mpr
        (Or.inr ⟨.ind b, (SymbolicHeap.mem_indAtoms_iff _ _).mp hmem.2, hx⟩))
    rw [← ha_eq, ← hb_eq]
    exact htr i a b prog hstep

/-- Every non-`(UL)`, non-`(Subst)` rule of `CSL^ω` is closed under uniform application of any
substitution `θ` (using fresh variables for `eqElim`). -/
private theorem csl_nonFresh_single [Infinite Var] (Φ : SLIndDefSet S)
    {r : CSLRule S Var} {concl : SLSequent S Var} {n : ℕ}
    {prems : Fin n → SLSequent S Var} (hns : r.asSubst = none)
    (hnotUL : ∀ H Δ P u prods ys, r ≠ .ul H Δ P u prods ys)
    (hval : ValidCSLRule Φ r concl prems) (θ : Subst slFuncLang Var) :
    ∃ r' : CSLRule S Var,
      r'.kind = r.kind ∧
      r'.asSubst = none ∧
      ValidCSLRule Φ r' (concl.subst θ) (fun i => (prems i).subst θ) ∧
      ∀ (i : Fin n) (a b : SLIndAtom S Var) (prog : Bool),
        CSLTraceStep r concl prems i a b prog →
        CSLTraceStep r' (concl.subst θ) (fun j => (prems j).subst θ) i
          (a.subst θ) (b.subst θ) prog := by
  classical
  have htr_id : ∀ (i : Fin n) (a b : SLIndAtom S Var) (prog : Bool),
      (prog = false ∧ a = b ∧ a ∈ concl.lhs.indAtoms ∧ b ∈ (prems i).lhs.indAtoms) →
      (prog = false ∧ a.subst θ = b.subst θ ∧ a.subst θ ∈ (concl.subst θ).lhs.indAtoms ∧
        b.subst θ ∈ ((prems i).subst θ).lhs.indAtoms) :=
    fun _ _ _ _ ⟨hp, hab, ha, hb⟩ => ⟨hp, hab ▸ rfl, SymbolicHeap.subst_indAtoms_mem ha θ,
      SymbolicHeap.subst_indAtoms_mem hb θ⟩
  cases r with
  | subst _ => simp [CSLRule.asSubst] at hns
  | ul H Δ P u prods ys => exact absurd rfl (hnotUL H Δ P u prods ys)
  | ax =>
    rcases hval with ⟨rfl, hmem⟩
    refine ⟨.ax, rfl, rfl, ⟨rfl, Finset.mem_image.mpr ⟨concl.lhs, hmem, rfl⟩⟩, fun i => i.elim0⟩
  | exFalsoNeq t =>
    rcases hval with ⟨rfl, hmem⟩
    refine ⟨.exFalsoNeq (t.subst θ), rfl, rfl,
      ⟨rfl, Finset.mem_image.mpr ⟨.neq t t, hmem, rfl⟩⟩, fun i => i.elim0⟩
  | ptoNil dst =>
    rcases hval with ⟨rfl, hmem⟩
    refine ⟨.ptoNil (dst.map (·.subst θ)), rfl, rfl, ⟨rfl, ?_⟩, fun i => i.elim0⟩
    have hnil : slNil.subst θ = slNil := by
      unfold slNil; simp only [Term.subst]
      congr 1; funext i; exact Fin.elim0 i
    exact Multiset.mem_map.mpr ⟨.pto slNil dst, hmem, by simp [SpatialAtom.subst, hnil]⟩
  | ptoDisj t dst₁ dst₂ =>
    rcases hval with ⟨rfl, hle⟩
    refine ⟨.ptoDisj (t.subst θ) (dst₁.map (·.subst θ)) (dst₂.map (·.subst θ)), rfl, rfl,
      ⟨rfl, ?_⟩, fun i => i.elim0⟩
    simpa [SLSequent.subst, SymbolicHeap.subst, SpatialAtom.subst] using
      Multiset.map_le_map (f := SpatialAtom.subst θ) hle
  | eqRefl H Δ H' t =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    refine ⟨.eqRefl (H.subst θ) (Δ.image (·.subst θ)) (H'.subst θ) (t.subst θ), rfl, rfl,
      ⟨rfl, SLSequent.ext rfl (by ext x; simp [SLSequent.subst_rhs, SymbolicHeap.subst,
          PureAtom.subst]),
        by dsimp only; rw [hp0]; exact SLSequent.ext rfl (by ext x; simp [SLSequent.subst_rhs])⟩,
      htr_id⟩
  | caseEq H Δ t u =>
    rcases hval with ⟨rfl, rfl, hp0, hp1⟩
    refine ⟨.caseEq (H.subst θ) (Δ.image (·.subst θ)) (t.subst θ) (u.subst θ), rfl, rfl,
      ⟨rfl, rfl,
        by dsimp only; rw [hp0]; exact SLSequent.ext
            (SymbolicHeap.ext (by ext x; simp [SymbolicHeap.subst, PureAtom.subst]) rfl) rfl,
        by dsimp only; rw [hp1]; exact SLSequent.ext
            (SymbolicHeap.ext (by ext x; simp [SymbolicHeap.subst, PureAtom.subst]) rfl) rfl⟩,
      htr_id⟩
  | wk =>
    rcases hval with ⟨rfl, hpure, hspat, hrhs⟩
    refine ⟨.wk, rfl, rfl, ⟨rfl, Finset.image_subset_image hpure, by
      dsimp only; rw [SLSequent.subst_lhs, SLSequent.subst_lhs, SymbolicHeap.subst_spatial,
        SymbolicHeap.subst_spatial, hspat], Finset.image_subset_image hrhs⟩, htr_id⟩
  | frame H Δ F =>
    rcases hval with ⟨rfl, rfl, hp0⟩
    refine ⟨.frame (H.subst θ) (Δ.image (·.subst θ)) (F.subst θ), rfl, rfl,
      ⟨rfl, SLSequent.ext (SymbolicHeap.sepConj_subst H F θ) ?_, by dsimp only; rw [hp0]; rfl⟩,
      htr_id⟩
    ext x; simp only [SLSequent.subst_rhs, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨K, hK, rfl⟩, rfl⟩
      exact ⟨K.subst θ, ⟨K, hK, rfl⟩, (SymbolicHeap.sepConj_subst K F θ).symm⟩
    · rintro ⟨_, ⟨K, hK, rfl⟩, rfl⟩
      exact ⟨K.sepConj F, ⟨K, hK, rfl⟩, SymbolicHeap.sepConj_subst K F θ⟩
  | cut Hcut =>
    rcases hval with ⟨rfl, hp0, hp1⟩
    refine ⟨.cut (Hcut.subst θ), rfl, rfl, ⟨rfl,
      by dsimp only; rw [hp0]; exact SLSequent.ext rfl (by ext x; simp [SLSequent.subst_rhs]),
      by dsimp only; rw [hp1]; rfl⟩, htr_id⟩
  | ur H Δ H' ρ us vs =>
    rcases hval with ⟨rfl, hρ, rfl, hp0⟩
    refine ⟨.ur (H.subst θ) (Δ.image (·.subst θ)) (H'.subst θ) ρ
      (fun j => (us j).subst θ) (fun k => (vs k).subst θ), rfl, rfl, ⟨rfl, hρ,
      SLSequent.ext rfl (by ext x; simp [SLSequent.subst_rhs, SymbolicHeap.subst,
        SpatialAtom.subst, SLIndAtom.subst]),
      by dsimp only; rw [hp0]; exact SLSequent.ext rfl (by ext x; simp [SLSequent.subst_rhs,
          SymbolicHeap.sepConj_subst, SLProduction.instBody_subst])⟩, htr_id⟩
  | eqElim H Δ x y t u =>
    rcases hval with ⟨rfl, hxy, rfl, hp0⟩
    let baseFV : Finset Var := H.fv ∪ Δ.biUnion SymbolicHeap.fv
    let avoid : Finset Var := baseFV ∪ baseFV.biUnion fun v => (θ v).varFinset
    obtain ⟨f, hf_inj, hf_avoid⟩ := exists_fresh_fin avoid 2
    let x' : Var := f 0
    let y' : Var := f 1
    have hx'y' : x' ≠ y' := fun h => by have := hf_inj h; simp at this
    let η : Subst slFuncLang Var :=
      Subst.mk
        (fun v => if v = x then .var x' else if v = y then .var y'
          else if v ∈ baseFV then θ v else .var v)
        (by
          refine (insert x (insert y baseFV)).finite_toSet.subset ?_
          intro v hv
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_insert] at hv ⊢
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hvx, hvy, hvB⟩
          simp [hvx, hvy, hvB] at hv)
    have hη_comp : ∀ (a b : slFuncLang.Term Var) (v : Var), v ∈ baseFV →
        (η.comp (slSwap x' y' (a.subst θ) (b.subst θ))) v = ((slSwap x y a b).comp θ) v := by
      intro a b v hv
      rw [Subst.comp_apply, Subst.comp_apply]
      change (if v = x then .var x' else if v = y then .var y'
        else if v ∈ baseFV then θ v else .var v).subst
        (slSwap x' y' (a.subst θ) (b.subst θ)) = _
      by_cases hvx : v = x
      · subst hvx; simp only [↓reduceIte, Term.subst, slSwap_apply_x hx'y', slSwap_apply_x hxy]
      · by_cases hvy : v = y
        · subst hvy; simp only [hvx, ↓reduceIte, Term.subst, slSwap_apply_y, slSwap_apply_y]
        · simp only [hvx, hvy, hv, ↓reduceIte, slSwap_apply_other hvx hvy, Term.subst]
          rw [subst_congr_varFinset (σ₂ := Term.var), Term.subst_var]
          intro w hw
          have hwx' : w ≠ x' := fun h => hf_avoid 0
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨v, hv, by dsimp only [x'] at h; rwa [← h]⟩))
          have hwy' : w ≠ y' := fun h => hf_avoid 1
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨v, hv, by dsimp only [y'] at h; rwa [← h]⟩))
          exact slSwap_apply_other hwx' hwy' _ _
    have hη_comp_tu := hη_comp t u
    have hη_comp_ut := hη_comp u t
    have hH_tu : (H.subst η).subst (slSwap x' y' (t.subst θ) (u.subst θ)) =
        (H.subst (slSwap x y t u)).subst θ := by
      rw [SymbolicHeap.subst_comp, SymbolicHeap.subst_comp]
      exact SymbolicHeap.subst_congr H fun v hv => hη_comp_tu v (Finset.mem_union_left _ hv)
    have hH_ut : (H.subst η).subst (slSwap x' y' (u.subst θ) (t.subst θ)) =
        (H.subst (slSwap x y u t)).subst θ := by
      rw [SymbolicHeap.subst_comp, SymbolicHeap.subst_comp]
      exact SymbolicHeap.subst_congr H fun v hv => hη_comp_ut v (Finset.mem_union_left _ hv)
    have hΔ_tu : (Δ.image (·.subst η)).image (·.subst (slSwap x' y' (t.subst θ) (u.subst θ))) =
        (Δ.image (·.subst (slSwap x y t u))).image (·.subst θ) := by
      ext K; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨K₀, hK₀, rfl⟩, rfl⟩
        refine ⟨K₀.subst (slSwap x y t u), ⟨K₀, hK₀, rfl⟩, ?_⟩
        rw [SymbolicHeap.subst_comp, SymbolicHeap.subst_comp]
        exact (SymbolicHeap.subst_congr K₀ fun v hv =>
          hη_comp_tu v (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K₀, hK₀, hv⟩))).symm
      · rintro ⟨_, ⟨K₀, hK₀, rfl⟩, rfl⟩
        refine ⟨K₀.subst η, ⟨K₀, hK₀, rfl⟩, ?_⟩
        rw [SymbolicHeap.subst_comp, SymbolicHeap.subst_comp]
        exact SymbolicHeap.subst_congr K₀ fun v hv =>
          hη_comp_tu v (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K₀, hK₀, hv⟩))
    have hΔ_ut : (Δ.image (·.subst η)).image (·.subst (slSwap x' y' (u.subst θ) (t.subst θ))) =
        (Δ.image (·.subst (slSwap x y u t))).image (·.subst θ) := by
      ext K; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨K₀, hK₀, rfl⟩, rfl⟩
        refine ⟨K₀.subst (slSwap x y u t), ⟨K₀, hK₀, rfl⟩, ?_⟩
        rw [SymbolicHeap.subst_comp, SymbolicHeap.subst_comp]
        exact (SymbolicHeap.subst_congr K₀ fun v hv =>
          hη_comp_ut v (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K₀, hK₀, hv⟩))).symm
      · rintro ⟨_, ⟨K₀, hK₀, rfl⟩, rfl⟩
        refine ⟨K₀.subst η, ⟨K₀, hK₀, rfl⟩, ?_⟩
        rw [SymbolicHeap.subst_comp, SymbolicHeap.subst_comp]
        exact SymbolicHeap.subst_congr K₀ fun v hv =>
          hη_comp_ut v (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨K₀, hK₀, hv⟩))
    refine ⟨.eqElim (H.subst η) (Δ.image (·.subst η)) x' y' (t.subst θ) (u.subst θ),
      rfl, rfl, ?_, ?_⟩
    · refine ⟨rfl, hx'y', ?_, ?_⟩
      · rw [hH_tu, hΔ_tu]
        refine SLSequent.ext ?_ rfl
        refine SymbolicHeap.ext ?_ rfl
        ext z; simp [SymbolicHeap.subst, PureAtom.subst]
      · dsimp only; rw [hp0, hH_ut, hΔ_ut]; rfl
    · intro i a b prog hts
      rcases hts with ⟨rfl, a₀, ha₀_mem, rfl, rfl, ha_mem, hb_mem⟩
      refine ⟨rfl, a₀.subst η, SymbolicHeap.subst_indAtoms_mem ha₀_mem η, ?_, ?_,
        SymbolicHeap.subst_indAtoms_mem ha_mem θ, SymbolicHeap.subst_indAtoms_mem hb_mem θ⟩
      · rw [SLIndAtom.subst_comp, SLIndAtom.subst_comp]
        exact (SLIndAtom.subst_congr a₀ fun v hv =>
          hη_comp_tu v (Finset.mem_union_left _ ((SymbolicHeap.mem_fv_iff H v).mpr
            (Or.inr ⟨.ind a₀, (SymbolicHeap.mem_indAtoms_iff _ _).mp ha₀_mem, hv⟩)))).symm
      · rw [SLIndAtom.subst_comp, SLIndAtom.subst_comp]
        exact (SLIndAtom.subst_congr a₀ fun v hv =>
          hη_comp_ut v (Finset.mem_union_left _ ((SymbolicHeap.mem_fv_iff H v).mpr
            (Or.inr ⟨.ind a₀, (SymbolicHeap.mem_indAtoms_iff _ _).mp ha₀_mem, hv⟩)))).symm

/-- `CSL^ω` satisfies the atomic substitution-application property (`main.tex:951-953, 961-966`). -/
theorem csl_satisfiesSubstApp [Infinite Var] (Φ : SLIndDefSet S) :
    (cslSystem (Var := Var) Φ).SatisfiesSubstApp := by
  classical
  rw [CyclicSystem.satisfiesSubstApp_iff]
  intro r concl n prems hr hval θ hθ
  dsimp only [cslSystem] at concl prems hr hval ⊢
  by_cases hnotUL : ∀ H Δ P u prods ys, r ≠ .ul H Δ P u prods ys
  · exact csl_nonFresh_of_single Φ fun σ => csl_nonFresh_single Φ hr hnotUL hval σ
  · push Not at hnotUL
    rcases hnotUL with ⟨H, Δ, P, u, prods, ys, rfl⟩
    rcases hval with ⟨rfl, hconcl_eq, hnodup, hprods, hcases⟩
    have hcase_i : ∀ i : Fin prods.length,
        ∃ (ys' : Fin (prods[i.val]).numExist → Var) (θi : Subst slFuncLang Var),
          PSClosure {θ} ((prems i).fv ∪ concl.fv) θi ∧
          (∀ v ∈ concl.fv, θi v = θ v) ∧
          (((prems i).subst θi).fv ⊆ (concl.subst θ).fv ∪ (prems i).fv ∪ concl.fv) ∧
          Function.Injective ys' ∧
          (∀ k, ys' k ∉ (concl.subst θ).fv) ∧
          (∃ hP : (prods[i.val]).headPred = P,
            ((prods[i.val]).instBody (fun j => u (hP ▸ j)) (fun k => .var (ys i k))).subst θi =
              (prods[i.val]).instBody (fun j => (u (hP ▸ j)).subst θ) (fun k => .var (ys' k)) ∧
            (prems i).subst θi =
              ⟨((prods[i.val]).instBody (fun j => (u (hP ▸ j)).subst θ)
                (fun k => .var (ys' k))).sepConj (H.subst θ),
                Δ.image (·.subst θ)⟩) := by
      intro i
      rcases hcases i with ⟨hP, hys_inj, hys_fresh, hprem_eq⟩
      let A : Finset Var := concl.fv
      let B : Finset Var := (Finset.univ.image (ys i)).filter fun y => y ∈ (prems i).fv
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_right]
        intro y hyB hyA
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hyB).1 with ⟨k, _, rfl⟩
        exact hys_fresh k hyA
      have hinl : ∀ {v : Var} (j : Fin (S.indArity (prods[i.val]).headPred)),
          v ∈ (u (hP ▸ j)).varFinset → v ∈ concl.fv := by
        intro v j hvw
        rw [hconcl_eq, SLSequent.mem_fv_iff]
        left; rw [SymbolicHeap.mem_fv_iff]; right
        refine ⟨.ind ⟨P, u⟩, Multiset.mem_cons_self _ _, ?_⟩
        exact Finset.mem_biUnion.mpr
          ⟨(hP ▸ j : Fin (S.indArity P)), Finset.mem_univ _, hvw⟩
      have hAB_eq : A ∪ B = (prems i).fv ∪ concl.fv := by
        ext v
        simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro (hvA | ⟨_, hvP⟩)
          · exact Or.inr hvA
          · exact Or.inl hvP
        · rintro (hvP | hvA)
          · by_cases hvC : v ∈ concl.fv
            · exact Or.inl hvC
            · right; refine ⟨?_, hvP⟩
              rw [hprem_eq, SLSequent.mem_fv_iff] at hvP
              rcases hvP with hL | ⟨K, hK, hvK⟩
              · rw [SymbolicHeap.mem_fv_iff] at hL
                rcases hL with ⟨p, hp, hvp⟩ | ⟨s, hs, hvs⟩
                · rcases Finset.mem_union.mp hp with hp_b | hp_H
                  · rcases Finset.mem_image.mp hp_b with ⟨p₀, _, rfl⟩
                    have hpair : ∀ {t₁ t₂ : slFuncLang.Term _},
                        v ∈ (t₁.subst (Sum.elim (fun j => u (hP ▸ j))
                          (fun k => .var (ys i k)))).varFinset ∨
                        v ∈ (t₂.subst (Sum.elim (fun j => u (hP ▸ j))
                          (fun k => .var (ys i k)))).varFinset →
                        ∃ k, ys i k = v := by
                      intro t₁ t₂ h
                      simp only [varFinset_subst_eq, Finset.mem_biUnion] at h
                      rcases h with ⟨w, _, hvw⟩ | ⟨w, _, hvw⟩ <;>
                        cases w with
                        | inl j => exact absurd (hinl j hvw) hvC
                        | inr k =>
                          simp only [Sum.elim_inr, Term.varFinset, Finset.mem_singleton] at hvw
                          exact ⟨k, hvw.symm⟩
                    cases p₀ with
                    | eq t₁ t₂ => exact hpair (by simpa [PureAtom.fv] using hvp)
                    | neq t₁ t₂ => exact hpair (by simpa [PureAtom.fv] using hvp)
                  · exact absurd (by
                      rw [hconcl_eq, SLSequent.mem_fv_iff]
                      exact Or.inl ((SymbolicHeap.mem_fv_iff _ _).mpr (Or.inl ⟨p, hp_H, hvp⟩))) hvC
                · rcases Multiset.mem_add.mp hs with hs_b | hs_H
                  · rcases Multiset.mem_map.mp hs_b with ⟨s₀, _, rfl⟩
                    cases s₀ with
                    | pto src dst =>
                      simp only [SpatialAtom.fv, Finset.mem_union,
                        SpatialAtom.mem_foldr_varFinset, List.mem_map] at hvs
                      rcases hvs with h1 | ⟨_, ⟨t₀, _, rfl⟩, h1⟩
                      · rw [varFinset_subst_eq, Finset.mem_biUnion] at h1
                        rcases h1 with ⟨w, _, hvw⟩
                        cases w with
                        | inl j => exact absurd (hinl j hvw) hvC
                        | inr k =>
                          simp only [Sum.elim_inr, Term.varFinset, Finset.mem_singleton] at hvw
                          exact ⟨k, hvw.symm⟩
                      · rw [varFinset_subst_eq, Finset.mem_biUnion] at h1
                        rcases h1 with ⟨w, _, hvw⟩
                        cases w with
                        | inl j => exact absurd (hinl j hvw) hvC
                        | inr k =>
                          simp only [Sum.elim_inr, Term.varFinset, Finset.mem_singleton] at hvw
                          exact ⟨k, hvw.symm⟩
                    | ind a₀ =>
                      simp only [SpatialAtom.fv, SLIndAtom.fv, varFinset_subst_eq,
                        Finset.mem_biUnion, Finset.mem_univ, true_and] at hvs
                      rcases hvs with ⟨_, w, _, hvw⟩
                      cases w with
                      | inl j => exact absurd (hinl j hvw) hvC
                      | inr k =>
                        simp only [Sum.elim_inr, Term.varFinset, Finset.mem_singleton] at hvw
                        exact ⟨k, hvw.symm⟩
                  · exact absurd (by
                      rw [hconcl_eq, SLSequent.mem_fv_iff]
                      exact Or.inl ((SymbolicHeap.mem_fv_iff _ _).mpr
                        (Or.inr ⟨s, Multiset.mem_cons_of_mem hs_H, hvs⟩))) hvC
              · exact absurd (by
                  rw [hconcl_eq, SLSequent.mem_fv_iff]
                  exact Or.inr ⟨K, hK, hvK⟩) hvC
          · exact Or.inl hvA
      rcases exists_atomic_fresh_rename hθ A B hdisj with
        ⟨θi, hpsc_i, hagreeA, f, hf_eq, hf_mem, hf_inj⟩
      obtain ⟨dum, hdum_inj, hdum_avoid⟩ := exists_fresh_fin
        ((concl.subst θ).fv ∪ B.image f) (prods[i.val]).numExist
      let ys' : Fin (prods[i.val]).numExist → Var := fun k =>
        if ys i k ∈ (prems i).fv then f (ys i k) else dum k
      have hys'_fresh : ∀ k, ys' k ∉ (concl.subst θ).fv := by
        intro k
        dsimp only [ys']
        by_cases hk : ys i k ∈ (prems i).fv
        · simp only [hk, ↓reduceIte]
          have hmemB : ys i k ∈ B := Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩
          have hnotV := (Finset.mem_sdiff.mp (hf_mem (ys i k) hmemB)).2
          rw [SLSequent.mem_fv_subst_iff]
          rintro ⟨a, ha, hfa⟩
          exact hnotV (Finset.mem_biUnion.mpr ⟨a, ha, hfa⟩)
        · simp only [hk, ↓reduceIte]
          exact fun h => hdum_avoid k (Finset.mem_union_left _ h)
      have hys'_inj : Function.Injective ys' := by
        intro k₁ k₂ hEq
        dsimp only [ys'] at hEq
        by_cases h1 : ys i k₁ ∈ (prems i).fv <;> by_cases h2 : ys i k₂ ∈ (prems i).fv
        · simp only [h1, h2, ↓reduceIte] at hEq
          have hm1 : ys i k₁ ∈ B := Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨k₁, Finset.mem_univ _, rfl⟩, h1⟩
          have hm2 : ys i k₂ ∈ B := Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨k₂, Finset.mem_univ _, rfl⟩, h2⟩
          exact hys_inj (hf_inj hm1 hm2 hEq)
        · simp only [h1, h2, ↓reduceIte] at hEq
          have hm1 : ys i k₁ ∈ B := Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨k₁, Finset.mem_univ _, rfl⟩, h1⟩
          exact absurd (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ys i k₁, hm1, hEq⟩))
            (hdum_avoid k₂)
        · simp only [h1, h2, ↓reduceIte] at hEq
          have hm2 : ys i k₂ ∈ B := Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨k₂, Finset.mem_univ _, rfl⟩, h2⟩
          exact absurd (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ys i k₂, hm2, hEq.symm⟩))
            (hdum_avoid k₁)
        · simp only [h1, h2, ↓reduceIte] at hEq
          exact hdum_inj hEq
      have hH_θi : H.subst θi = H.subst θ := by
        apply SymbolicHeap.subst_congr H
        intro v hv
        apply hagreeA v
        dsimp only [A]
        rw [hconcl_eq, SLSequent.mem_fv_iff]
        left
        rw [SymbolicHeap.mem_fv_iff] at hv ⊢
        rcases hv with ⟨p, hp, hvp⟩ | ⟨s, hs, hvs⟩
        · exact Or.inl ⟨p, hp, hvp⟩
        · exact Or.inr ⟨s, Multiset.mem_cons_of_mem hs, hvs⟩
      have hΔ_θi : Δ.image (·.subst θi) = Δ.image (·.subst θ) := by
        ext K; simp only [Finset.mem_image]
        constructor <;> rintro ⟨K₀, hK₀, rfl⟩
        · refine ⟨K₀, hK₀, (SymbolicHeap.subst_congr K₀ fun v hv => hagreeA v ?_).symm⟩
          dsimp only [A]; rw [hconcl_eq, SLSequent.mem_fv_iff]; exact Or.inr ⟨K₀, hK₀, hv⟩
        · refine ⟨K₀, hK₀, SymbolicHeap.subst_congr K₀ fun v hv => hagreeA v ?_⟩
          dsimp only [A]; rw [hconcl_eq, SLSequent.mem_fv_iff]; exact Or.inr ⟨K₀, hK₀, hv⟩
      have hu_θi : ∀ j, (u (hP ▸ j)).subst θi = (u (hP ▸ j)).subst θ := fun j =>
        subst_congr_varFinset fun v hv => hagreeA v (hinl j hv)
      have hbody_eq : ((prods[i.val]).instBody (fun j => u (hP ▸ j))
            (fun k => .var (ys i k))).subst θi =
          (prods[i.val]).instBody (fun j => (u (hP ▸ j)).subst θ) (fun k => .var (ys' k)) := by
        rw [SLProduction.instBody_subst]
        unfold SLProduction.instBody
        have hmap_congr : ∀ {α : Type} [DecidableEq α] (H₀ : SymbolicHeap S α)
            (σ₁ σ₂ : α → slFuncLang.Term Var),
            (∀ w ∈ H₀.fv, σ₁ w = σ₂ w) → H₀.mapVars σ₁ = H₀.mapVars σ₂ := by
          intro α _ H₀ σ₁ σ₂ hσ
          refine SymbolicHeap.ext ?_ ?_
          · apply Finset.image_congr
            intro p hp
            have hfv_p : ∀ w ∈ p.fv, σ₁ w = σ₂ w := fun w hw =>
              hσ w ((SymbolicHeap.mem_fv_iff H₀ w).mpr (Or.inl ⟨p, hp, hw⟩))
            cases p with
            | eq t₁ t₂ =>
              exact congrArg₂ PureAtom.eq
                (subst_congr_varFinset fun w hw => hfv_p w (Finset.mem_union_left _ hw))
                (subst_congr_varFinset fun w hw => hfv_p w (Finset.mem_union_right _ hw))
            | neq t₁ t₂ =>
              exact congrArg₂ PureAtom.neq
                (subst_congr_varFinset fun w hw => hfv_p w (Finset.mem_union_left _ hw))
                (subst_congr_varFinset fun w hw => hfv_p w (Finset.mem_union_right _ hw))
          · simp only [SymbolicHeap.mapVars]
            refine Multiset.map_congr rfl fun s hs => ?_
            cases s with
            | pto src dst =>
              simp only [SpatialAtom.pto.injEq]
              refine ⟨subst_congr_varFinset fun w hw => hσ w ((SymbolicHeap.mem_fv_iff H₀ w).mpr
                  (Or.inr ⟨.pto src dst, hs, Finset.mem_union_left _ hw⟩)), ?_⟩
              apply List.map_congr_left
              intro t₀ ht₀
              exact subst_congr_varFinset fun w hw => hσ w ((SymbolicHeap.mem_fv_iff H₀ w).mpr
                (Or.inr ⟨.pto src dst, hs, Finset.mem_union_right _
                  ((SpatialAtom.mem_foldr_varFinset dst w).mpr ⟨t₀, ht₀, hw⟩)⟩))
            | ind a₀ =>
              simp only [SpatialAtom.ind.injEq, SLIndAtom.mk.injEq, heq_eq_eq, true_and]
              funext idx
              exact subst_congr_varFinset fun w hw => hσ w ((SymbolicHeap.mem_fv_iff H₀ w).mpr
                (Or.inr ⟨.ind a₀, hs, Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ _, hw⟩⟩))
        apply hmap_congr
        intro w hw
        cases w with
        | inl j => exact hu_θi j
        | inr k =>
          have hk_mem : ys i k ∈ (prems i).fv := by
            rw [hprem_eq, SLSequent.mem_fv_iff]; left
            rw [SymbolicHeap.mem_fv_iff] at hw ⊢
            rcases hw with ⟨p₀, hp₀, hwp⟩ | ⟨s₀, hs₀, hws⟩
            · left
              refine ⟨_, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p₀, hp₀, rfl⟩), ?_⟩
              cases p₀ <;>
                (simp only [PureAtom.fv, Finset.mem_union, varFinset_subst_eq,
                  Finset.mem_biUnion] at hwp ⊢
                 rcases hwp with h1 | h2
                 · exact Or.inl ⟨.inr k, h1, by simp [Term.varFinset]⟩
                 · exact Or.inr ⟨.inr k, h2, by simp [Term.varFinset]⟩)
            · right
              refine ⟨_, Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨s₀, hs₀, rfl⟩)), ?_⟩
              cases s₀ with
              | pto src dst =>
                simp only [SpatialAtom.fv, Finset.mem_union, SpatialAtom.mem_foldr_varFinset,
                  List.mem_map] at hws ⊢
                rcases hws with h1 | ⟨t₀, ht₀, h2⟩
                · left; rw [varFinset_subst_eq, Finset.mem_biUnion]
                  exact ⟨.inr k, h1, by simp [Term.varFinset]⟩
                · right; refine ⟨_, ⟨t₀, ht₀, rfl⟩, ?_⟩
                  rw [varFinset_subst_eq, Finset.mem_biUnion]
                  exact ⟨.inr k, h2, by simp [Term.varFinset]⟩
              | ind a₀ =>
                simp only [SpatialAtom.fv, SLIndAtom.fv, Finset.mem_biUnion, Finset.mem_univ,
                  true_and, varFinset_subst_eq] at hws ⊢
                rcases hws with ⟨idx, h2⟩
                exact ⟨idx, .inr k, h2, by simp [Term.varFinset]⟩
          have hmB : ys i k ∈ B := Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk_mem⟩
          simp only [Sum.elim_inr, Term.subst, ys', hk_mem, ↓reduceIte]
          exact hf_eq (ys i k) hmB
      have hfv_i : ((prems i).subst θi).fv ⊆ (concl.subst θ).fv ∪ (prems i).fv ∪ concl.fv := by
        intro x hx
        rcases (SLSequent.mem_fv_subst_iff (prems i) θi x).mp hx with ⟨a, ha, hxa⟩
        have haAB : a ∈ A ∪ B := hAB_eq.symm ▸ Finset.mem_union_left _ ha
        rcases Finset.mem_union.mp haAB with haC | haB
        · rw [hagreeA a haC] at hxa
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            ((SLSequent.mem_fv_subst_iff concl θ x).mpr ⟨a, haC, hxa⟩))
        · rw [hf_eq a haB] at hxa
          have hxa' : x = f a := by simpa [Term.varFinset] using hxa
          subst hxa'
          have hfa_u := (Finset.mem_sdiff.mp (hf_mem a haB)).1
          rw [hAB_eq] at hfa_u
          rcases Finset.mem_union.mp hfa_u with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
          · exact Finset.mem_union_right _ h2
      refine ⟨ys', θi, hAB_eq ▸ hpsc_i, hagreeA, hfv_i, hys'_inj, hys'_fresh, hP, hbody_eq, ?_⟩
      rw [hprem_eq]
      refine SLSequent.ext ?_ hΔ_θi
      rw [SLSequent.subst_lhs, SymbolicHeap.sepConj_subst, hbody_eq, hH_θi]
    let ys' : (i : Fin prods.length) → Fin (prods[i.val]).numExist → Var :=
      fun i => Classical.choose (hcase_i i)
    let θs : Fin prods.length → Subst slFuncLang Var :=
      fun i => Classical.choose (Classical.choose_spec (hcase_i i))
    have hspec : ∀ i : Fin prods.length,
        PSClosure {θ} ((prems i).fv ∪ concl.fv) (θs i) ∧
        (∀ v ∈ concl.fv, θs i v = θ v) ∧
        (((prems i).subst (θs i)).fv ⊆ (concl.subst θ).fv ∪ (prems i).fv ∪ concl.fv) ∧
        Function.Injective (ys' i) ∧
        (∀ k, ys' i k ∉ (concl.subst θ).fv) ∧
        (∃ hP : (prods[i.val]).headPred = P,
          ((prods[i.val]).instBody (fun j => u (hP ▸ j)) (fun k => .var (ys i k))).subst (θs i) =
            (prods[i.val]).instBody (fun j => (u (hP ▸ j)).subst θ) (fun k => .var (ys' i k)) ∧
          (prems i).subst (θs i) =
            ⟨((prods[i.val]).instBody (fun j => (u (hP ▸ j)).subst θ)
              (fun k => .var (ys' i k))).sepConj (H.subst θ),
              Δ.image (·.subst θ)⟩) :=
      fun i => Classical.choose_spec (Classical.choose_spec (hcase_i i))
    refine ⟨.ul (H.subst θ) (Δ.image (·.subst θ)) P (fun j => (u j).subst θ) prods ys',
      θs, rfl, rfl, ?_, fun i => (hspec i).1, fun i => (hspec i).2.2.1, ?_⟩
    · refine ⟨rfl, ?_, hnodup, hprods, fun i => ?_⟩
      · rw [hconcl_eq]; refine SLSequent.ext (SymbolicHeap.ext rfl ?_) rfl
        simp [SLSequent.subst_lhs, SymbolicHeap.subst_spatial, SpatialAtom.subst, SLIndAtom.subst]
      · rcases (hspec i).2.2.2.2.2 with ⟨hP, _, hprem_i⟩
        exact ⟨hP, (hspec i).2.2.2.1, (hspec i).2.2.2.2.1, hprem_i⟩
    · intro i a b prog hts
      rcases hts with ⟨rfl, rfl, haH, ha_concl, hb_prem⟩ |
        ⟨rfl, rfl, ha_concl, hb_prem, hi, hP, hb_body⟩
      · left
        have ha_eq : a.subst (θs i) = a.subst θ := SLIndAtom.subst_congr a fun v hv =>
          (hspec i).2.1 v ((SLSequent.mem_fv_iff _ _).mpr
            (Or.inl ((SymbolicHeap.mem_fv_iff _ _).mpr
              (Or.inr ⟨.ind a, (SymbolicHeap.mem_indAtoms_iff _ _).mp ha_concl, hv⟩))))
        exact ⟨rfl, ha_eq.symm, SymbolicHeap.subst_indAtoms_mem haH θ,
          SymbolicHeap.subst_indAtoms_mem ha_concl θ,
          SymbolicHeap.subst_indAtoms_mem hb_prem (θs i)⟩
      · right
        rcases (hspec i).2.2.2.2.2 with ⟨hP', hbody_i, _⟩
        exact ⟨rfl, rfl, SymbolicHeap.subst_indAtoms_mem ha_concl θ,
          SymbolicHeap.subst_indAtoms_mem hb_prem (θs i), hi, hP',
          hbody_i ▸ SymbolicHeap.subst_indAtoms_mem hb_body (θs i)⟩

/-- **Theorem 5 (`thm: adm subst in CSLM`, `main.tex:963-966`): Admissibility of `(Subst)` in
`CSL^ω`**: Every `CSL^ω` proof yields a `(Subst)`-free `CSL^ω` proof of the same sequent using
only rule kinds already present. -/
theorem subst_admissible_csl [Infinite Var] (Φ : SLIndDefSet S)
    (P : CyclicProof (cslSystem (Var := Var) Φ)) :
    ∃ Q : CyclicProof (cslSystem (Var := Var) Φ),
      Q.pre.conclusion = P.pre.conclusion ∧
      Q.pre.IsSubstFree ∧
      Q.pre.usedRules ⊆ P.pre.usedRules :=
  atomic_subst_admissible_rules (csl_satisfiesSubstApp Φ) P
    ((CyclicPreProof.allSubstAtomic_iff _).mpr fun θ _ => csl_subst_isAtomic θ)

/-- **Theorem 5 (Cut-free `CSL^ω_-`, `main.tex:963-966`)**: Every cut-free `CSL^ω` proof yields a
`(Subst)`-free, cut-free `CSL^ω` proof of the same sequent using only rule kinds already
present. -/
theorem subst_admissible_csl_cutFree [Infinite Var] (Φ : SLIndDefSet S)
    (P : CyclicProof (cslSystem (Var := Var) Φ))
    (hCutFree : CSLRuleKind.cut ∉ P.pre.usedRules) :
    ∃ Q : CyclicProof (cslSystem (Var := Var) Φ),
      Q.pre.conclusion = P.pre.conclusion ∧
      Q.pre.IsSubstFree ∧
      CSLRuleKind.cut ∉ Q.pre.usedRules ∧
      Q.pre.usedRules ⊆ P.pre.usedRules := by
  rcases subst_admissible_csl Φ P with ⟨Q, hconcl, hfree, hsub⟩
  exact ⟨Q, hconcl, hfree, fun h => hCutFree (hsub h), hsub⟩

end CSLSystemDef

end

end Papers.arxiv_2510_14749
