module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leroy Chew, Tomáš Peitl, "Better Extension
   Variables in DQBF via Independence", arXiv:2505.20069, https://arxiv.org/abs/2505.20069.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.QBF
public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2505_20069.FregeClause
import Mathlib.Tactic.Linarith

/-!
# S-form DQBF Semantics, Independent Extension, and `IndExtFrege + ∀red`

This module formalizes Section 2.2 and Sections 3.1–3.2 of Chew and Peitl (`arXiv:2505.20069`):

- S-form DQBF prefixes (`DQBFPrefix`) with explicit dependency sets, Skolem-function semantics
  (`IsValidSkolem`, `DQBFTrue`), equivalence with dependent Skolem functions
  (`dqbfTrue_iff_skolemFuncs`), and exact correspondence with `Cslib.Logic.PL.QBF` on closed
  prenex QBFs (`qbf_eval_eq_true_iff_dqbfTrue`).
- Lemma `lem:redsound` (`mainlncs.tex:647`): soundness of universal reduction (`∀red`).
- Lemma `lem:IndExt` (`mainlncs.tex:693`): soundness of Independent Extension for arbitrary
  Boolean functions and for `IndExt-∧` / `IndExt-∨`.
- The refutational proof system `IndExtFrege + ∀red` (Figure 4, `mainlncs.tex:821–859`),
  incremental proof-growth combinators (`IndExtGrows`), dependency padding (`addPadDepSet`), and
  Theorem 2 (`mainlncs.tex:863`, `indExtFrege_sound`): soundness of `IndExtFrege + ∀red`.

## Main definitions

- `Papers.arxiv_2505_20069.DQBFPrefix`, `Papers.arxiv_2505_20069.depSet`,
  `Papers.arxiv_2505_20069.IsValidSkolem`, `Papers.arxiv_2505_20069.DQBFTrue`,
  `Papers.arxiv_2505_20069.PrenexPrefix`.
- `Papers.arxiv_2505_20069.IndExtFregeProof`, `Papers.arxiv_2505_20069.IndExtFregeRefutes`,
  `Papers.arxiv_2505_20069.IndExtGrows`.

## Main results

- `Papers.arxiv_2505_20069.lem_redsound`: Lemma `lem:redsound` (`mainlncs.tex:647`).
- `Papers.arxiv_2505_20069.lem_IndExt`: Lemma `lem:IndExt` (`mainlncs.tex:693`).
- `Papers.arxiv_2505_20069.indExtFrege_sound`: Theorem 2 (`mainlncs.tex:863`).
-/

public section

namespace Papers.arxiv_2505_20069

open Cslib.Logic.PL

variable {V : Type*}

theorem eval_neg (σ : V → Bool) (A : Proposition V) :
    (Proposition.neg A).eval σ = !(A.eval σ) := by
  change (A.imp .falsum).eval σ = !(A.eval σ)
  simp [Proposition.eval_imp_bool, Proposition.eval_falsum_bool]

theorem eval_verum (σ : V → Bool) :
    (Proposition.verum : Proposition V).eval σ = true := by
  change (Proposition.falsum.imp .falsum).eval σ = true
  simp [Proposition.eval_imp_bool, Proposition.eval_falsum_bool]

/-! ### S-form DQBF prefixes and dependency sets -/

/-- An S-form DQBF quantifier prefix `∀ U ∃ E` with explicit dependency sets `D_x ⊆ U` for each
existential variable `x ∈ E`. -/
@[ext]
structure DQBFPrefix (V : Type*) where
  /-- Universally quantified variables `U`. -/
  univVars : Finset V
  /-- Existentially quantified variables `E`. -/
  existVars : Finset V
  /-- `U` and `E` are disjoint. -/
  disjoint : Disjoint univVars existVars
  /-- Dependency set `D_x` of each existential variable `x`. -/
  deps : V → Finset V
  /-- Every dependency set is a subset of `U`. -/
  deps_subset : ∀ x, deps x ⊆ univVars
  /-- Non-existential variables have empty stored `deps`. -/
  deps_of_not_mem : ∀ x, x ∉ existVars → deps x = ∅

namespace DQBFPrefix

/-- All variables declared in `Π` (`U ∪ E`). -/
@[expose] def allVars [DecidableEq V] (pfx : DQBFPrefix V) : Finset V :=
  pfx.univVars ∪ pfx.existVars

theorem allVars_eq_union [DecidableEq V] (pfx : DQBFPrefix V) :
    pfx.allVars = pfx.univVars ∪ pfx.existVars := rfl

theorem mem_allVars_iff [DecidableEq V] {pfx : DQBFPrefix V} {v : V} :
    v ∈ pfx.allVars ↔ v ∈ pfx.univVars ∨ v ∈ pfx.existVars := Finset.mem_union

/-- The dependency set `D_v` of any variable `v`: `{v}` for `v ∈ U`, `Π.deps v` for `v ∈ E`,
and `∅` otherwise (`mainlncs.tex:618`). -/
def depSet [DecidableEq V] (pfx : DQBFPrefix V) (v : V) : Finset V :=
  if v ∈ pfx.univVars then {v}
  else if v ∈ pfx.existVars then pfx.deps v
  else ∅

theorem depSet_univ [DecidableEq V] (pfx : DQBFPrefix V) {u : V} (hu : u ∈ pfx.univVars) :
    pfx.depSet u = {u} := by
  simp [depSet, hu]

theorem depSet_exist [DecidableEq V] (pfx : DQBFPrefix V) {x : V} (hx : x ∈ pfx.existVars) :
    pfx.depSet x = pfx.deps x := by
  have hnu : x ∉ pfx.univVars := Finset.disjoint_right.1 pfx.disjoint hx
  simp [depSet, hnu, hx]

theorem depSet_subset_univ [DecidableEq V] (pfx : DQBFPrefix V) (v : V) :
    pfx.depSet v ⊆ pfx.univVars := by
  unfold depSet
  split_ifs with hu hx
  · exact Finset.singleton_subset_iff.2 hu
  · exact pfx.deps_subset v
  · exact Finset.empty_subset _

/-- Dependency set of a list of literals `⋃_{l ∈ c} D_{var(l)}`. -/
def litListDeps [DecidableEq V] (pfx : DQBFPrefix V) (c : List (Literal V)) : Finset V :=
  c.foldr (fun l s => pfx.depSet l.1 ∪ s) ∅

theorem mem_litListDeps [DecidableEq V] (pfx : DQBFPrefix V) {c : List (Literal V)} {u : V} :
    u ∈ pfx.litListDeps c ↔ ∃ l ∈ c, u ∈ pfx.depSet l.1 := by
  induction c with
  | nil => simp [litListDeps]
  | cons l c ih =>
    simp only [litListDeps, List.foldr_cons, Finset.mem_union, List.mem_cons] at ih ⊢
    constructor
    · rintro (hu | hu)
      · exact ⟨l, Or.inl rfl, hu⟩
      · obtain ⟨m, hm, hmu⟩ := ih.1 hu
        exact ⟨m, Or.inr hm, hmu⟩
    · rintro ⟨m, rfl | hm, hmu⟩
      · exact Or.inl hmu
      · exact Or.inr (ih.2 ⟨m, hm, hmu⟩)

theorem litListDeps_subset_univ [DecidableEq V] (pfx : DQBFPrefix V) (c : List (Literal V)) :
    pfx.litListDeps c ⊆ pfx.univVars := by
  intro u hu
  obtain ⟨l, _, hl⟩ := (pfx.mem_litListDeps).1 hu
  exact pfx.depSet_subset_univ l.1 hl

/-- Dependency set of a propositional formula `⋃_{v ∈ var(A)} D_v`. -/
def propDeps [DecidableEq V] (pfx : DQBFPrefix V) (A : Proposition V) : Finset V :=
  (propVars A).biUnion pfx.depSet

/-- `Π'` extends `Π` by adding new variables without modifying existing dependency sets. -/
@[expose] def Extends (pfx pfx' : DQBFPrefix V) : Prop :=
  pfx.univVars ⊆ pfx'.univVars ∧ pfx.existVars ⊆ pfx'.existVars ∧
    ∀ x ∈ pfx.existVars, pfx'.deps x = pfx.deps x

theorem Extends.refl (pfx : DQBFPrefix V) : pfx.Extends pfx :=
  ⟨Finset.Subset.rfl, Finset.Subset.rfl, fun _ _ => rfl⟩

theorem Extends.trans {pfx1 pfx2 pfx3 : DQBFPrefix V}
    (h1 : pfx1.Extends pfx2) (h2 : pfx2.Extends pfx3) : pfx1.Extends pfx3 :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1,
    fun x hx => (h2.2.2 x (h1.2.1 hx)).trans (h1.2.2 x hx)⟩

theorem Extends.depSet_eq [DecidableEq V] {pfx pfx' : DQBFPrefix V} (h : pfx.Extends pfx')
    {v : V} (hv : v ∈ pfx.allVars) : pfx'.depSet v = pfx.depSet v := by
  rcases Finset.mem_union.1 hv with hu | hx
  · rw [pfx'.depSet_univ (h.1 hu), pfx.depSet_univ hu]
  · rw [pfx'.depSet_exist (h.2.1 hx), pfx.depSet_exist hx, h.2.2 v hx]

/-- Add a fresh universal variable `u` to `Π`. -/
@[expose] def addUniv [DecidableEq V] (pfx : DQBFPrefix V) (u : V)
    (huE : u ∉ pfx.existVars) : DQBFPrefix V where
  univVars := insert u pfx.univVars
  existVars := pfx.existVars
  disjoint := Finset.disjoint_insert_left.2 ⟨huE, pfx.disjoint⟩
  deps := pfx.deps
  deps_subset := fun x => (pfx.deps_subset x).trans (Finset.subset_insert u _)
  deps_of_not_mem := pfx.deps_of_not_mem

theorem extends_addUniv [DecidableEq V] (pfx : DQBFPrefix V) (u : V) (huE : u ∉ pfx.existVars) :
    pfx.Extends (pfx.addUniv u huE) :=
  ⟨Finset.subset_insert u _, Finset.Subset.rfl, fun _ _ => rfl⟩

@[simp] theorem addUniv_univVars [DecidableEq V] (pfx : DQBFPrefix V) (u : V)
    (huE : u ∉ pfx.existVars) : (pfx.addUniv u huE).univVars = insert u pfx.univVars := rfl

@[simp] theorem addUniv_existVars [DecidableEq V] (pfx : DQBFPrefix V) (u : V)
    (huE : u ∉ pfx.existVars) : (pfx.addUniv u huE).existVars = pfx.existVars := rfl

@[simp] theorem addUniv_deps [DecidableEq V] (pfx : DQBFPrefix V) (u : V)
    (huE : u ∉ pfx.existVars) : (pfx.addUniv u huE).deps = pfx.deps := rfl

/-- Add a fresh existential variable `x` with dependency set `D ⊆ Π.univVars` to `Π`. -/
@[expose] def addExist [DecidableEq V] (pfx : DQBFPrefix V) (x : V) (D : Finset V)
    (hxU : x ∉ pfx.univVars) (hxE : x ∉ pfx.existVars) (hD : D ⊆ pfx.univVars) : DQBFPrefix V where
  univVars := pfx.univVars
  existVars := insert x pfx.existVars
  disjoint := Finset.disjoint_insert_right.2 ⟨hxU, pfx.disjoint⟩
  deps := Function.update pfx.deps x D
  deps_subset := fun y => by
    by_cases hy : y = x
    · subst hy; simpa using hD
    · simpa [hy] using pfx.deps_subset y
  deps_of_not_mem := fun y hy => by
    simp only [Finset.mem_insert, not_or] at hy
    simpa [hy.1] using pfx.deps_of_not_mem y hy.2

theorem extends_addExist [DecidableEq V] (pfx : DQBFPrefix V) (x : V) (D : Finset V)
    (hxU : x ∉ pfx.univVars) (hxE : x ∉ pfx.existVars) (hD : D ⊆ pfx.univVars) :
    pfx.Extends (pfx.addExist x D hxU hxE hD) := by
  refine ⟨Finset.Subset.rfl, Finset.subset_insert x _, fun y hy => ?_⟩
  have hne : y ≠ x := fun h => hxE (h ▸ hy)
  simp [addExist, hne]

@[simp] theorem deps_addExist_self [DecidableEq V] (pfx : DQBFPrefix V) (x : V) (D : Finset V)
    (hxU : x ∉ pfx.univVars) (hxE : x ∉ pfx.existVars) (hD : D ⊆ pfx.univVars) :
    (pfx.addExist x D hxU hxE hD).deps x = D := by
  simp [addExist]

@[simp] theorem addExist_univVars [DecidableEq V] (pfx : DQBFPrefix V) (x : V) (D : Finset V)
    (hxU : x ∉ pfx.univVars) (hxE : x ∉ pfx.existVars) (hD : D ⊆ pfx.univVars) :
    (pfx.addExist x D hxU hxE hD).univVars = pfx.univVars := rfl

@[simp] theorem addExist_existVars [DecidableEq V] (pfx : DQBFPrefix V) (x : V) (D : Finset V)
    (hxU : x ∉ pfx.univVars) (hxE : x ∉ pfx.existVars) (hD : D ⊆ pfx.univVars) :
    (pfx.addExist x D hxU hxE hD).existVars = insert x pfx.existVars := rfl

theorem addExist_deps_eq [DecidableEq V] (pfx : DQBFPrefix V) (x : V) (D : Finset V)
    (hxU : x ∉ pfx.univVars) (hxE : x ∉ pfx.existVars) (hD : D ⊆ pfx.univVars) :
    (pfx.addExist x D hxU hxE hD).deps = Function.update pfx.deps x D := rfl

theorem addExist_deps_of_ne [DecidableEq V] (pfx : DQBFPrefix V) (x : V) (D : Finset V)
    (hxU : x ∉ pfx.univVars) (hxE : x ∉ pfx.existVars) (hD : D ⊆ pfx.univVars)
    {y : V} (hy : y ≠ x) :
    (pfx.addExist x D hxU hxE hD).deps y = pfx.deps y := by
  rw [addExist_deps_eq, Function.update_of_ne hy]

/-- A canonically chosen fresh variable for prefixes over `ℕ`. -/
def freshVar (pfx : DQBFPrefix ℕ) : ℕ :=
  pfx.allVars.sup id + 1

theorem freshVar_not_mem_all (pfx : DQBFPrefix ℕ) : pfx.freshVar ∉ pfx.allVars := by
  intro h
  have hle : pfx.freshVar ≤ pfx.allVars.sup id := Finset.le_sup (f := id) h
  unfold freshVar at hle
  omega

theorem freshVar_not_mem (pfx : DQBFPrefix ℕ) : pfx.freshVar ∉ pfx.allVars :=
  pfx.freshVar_not_mem_all

theorem freshVar_not_mem_univ (pfx : DQBFPrefix ℕ) : pfx.freshVar ∉ pfx.univVars :=
  fun h => pfx.freshVar_not_mem_all (Finset.mem_union_left _ h)

theorem freshVar_not_mem_exist (pfx : DQBFPrefix ℕ) : pfx.freshVar ∉ pfx.existVars :=
  fun h => pfx.freshVar_not_mem_all (Finset.mem_union_right _ h)

end DQBFPrefix

/-! ### Skolem-function semantics for S-form DQBFs -/

/-- A Skolem-function family `σ : V → (V → Bool) → Bool` respects `Π` if for every existential
variable `x ∈ Π.existVars`, `σ x` depends only on the restriction of the universal assignment to
`Π.deps x`. -/
@[expose] def IsValidSkolem (pfx : DQBFPrefix V) (σ : V → (V → Bool) → Bool) : Prop :=
  ∀ x ∈ pfx.existVars, ∀ α β : V → Bool, (∀ u ∈ pfx.deps x, α u = β u) → σ x α = σ x β

/-- Complete Boolean assignment induced by universal assignment `α` and Skolem functions `σ`. -/
@[expose] def evalAssign [DecidableEq V] (pfx : DQBFPrefix V) (α : V → Bool)
    (σ : V → (V → Bool) → Bool) (v : V) : Bool :=
  if v ∈ pfx.existVars then σ v α else α v

theorem evalAssign_eq_ite [DecidableEq V] (pfx : DQBFPrefix V) (α : V → Bool)
    (σ : V → (V → Bool) → Bool) (v : V) :
    evalAssign pfx α σ v = if v ∈ pfx.existVars then σ v α else α v := rfl

theorem evalAssign_of_mem_existVars [DecidableEq V] {pfx : DQBFPrefix V} {α : V → Bool}
    {σ : V → (V → Bool) → Bool} {v : V} (hv : v ∈ pfx.existVars) :
    evalAssign pfx α σ v = σ v α := by
  simp [evalAssign, hv]

theorem evalAssign_of_not_mem_existVars [DecidableEq V] {pfx : DQBFPrefix V} {α : V → Bool}
    {σ : V → (V → Bool) → Bool} {v : V} (hv : v ∉ pfx.existVars) :
    evalAssign pfx α σ v = α v := by
  simp [evalAssign, hv]

/-- An S-form DQBF `Π φ` (with propositional formula matrix `φ`) is true iff it has a winning
set of Skolem functions (`mainlncs.tex:615–616`). -/
@[expose] def DQBFTrue [DecidableEq V] (pfx : DQBFPrefix V) (φ : Proposition V) : Prop :=
  ∃ σ, IsValidSkolem pfx σ ∧ ∀ α : V → Bool, φ.eval (evalAssign pfx α σ) = true

/-- An S-form DQBF with a list of conjuncts `φs` is true iff it has winning Skolem functions
satisfying every conjunct. -/
@[expose] def DQBFTrueLines [DecidableEq V] (pfx : DQBFPrefix V) (φs : List (Proposition V)) :
    Prop :=
  ∃ σ, IsValidSkolem pfx σ ∧ ∀ α : V → Bool, ∀ L ∈ φs, L.eval (evalAssign pfx α σ) = true

/-- An S-form DQBF with a CNF matrix `φ` is true iff it has winning Skolem functions. -/
@[expose] def DQBFTrueCNF [DecidableEq V] (pfx : DQBFPrefix V) (φ : CNF V) : Prop :=
  ∃ σ, IsValidSkolem pfx σ ∧ ∀ α : V → Bool, φ.eval (evalAssign pfx α σ) = true

theorem dqbfTrueCNF_iff_lines [DecidableEq V] (pfx : DQBFPrefix V) (φ : CNF V) :
    DQBFTrueCNF pfx φ ↔ DQBFTrueLines pfx (φ.map clauseToProp) := by
  refine exists_congr fun σ => and_congr_right fun _ => forall_congr' fun α => ?_
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro h L hL
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hL
    rw [eval_clauseToProp]
    exact h c hc
  · intro h c hc
    rw [← eval_clauseToProp]
    exact h (clauseToProp c) (List.mem_map_of_mem hc)

/-- Equivalence with explicit dependent Skolem functions
`f_x : (Π.deps x → Bool) → Bool` for each `x ∈ Π.existVars`. -/
theorem dqbfTrue_iff_skolemFuncs [DecidableEq V] (pfx : DQBFPrefix V) (φ : Proposition V) :
    DQBFTrue pfx φ ↔
      ∃ f : ∀ x : pfx.existVars, (pfx.deps x.1 → Bool) → Bool,
        ∀ α : V → Bool,
          φ.eval (fun v => if hv : v ∈ pfx.existVars then f ⟨v, hv⟩ (fun u => α u.1) else α v) =
            true := by
  constructor
  · rintro ⟨σ, hval, hsat⟩
    classical
    refine ⟨fun x γ => σ x.1 (fun u => if hu : u ∈ pfx.deps x.1 then γ ⟨u, hu⟩ else false),
      fun α => ?_⟩
    rw [← hsat α]
    refine prop_eval_congr fun v _ => ?_
    unfold evalAssign
    split_ifs with hv
    · exact hval v hv _ _ fun u hu => by simp [hu]
    · rfl
  · rintro ⟨f, hsat⟩
    refine ⟨fun v α => if hv : v ∈ pfx.existVars then f ⟨v, hv⟩ (fun u => α u.1) else false,
      fun x hx α β hab => ?_, fun α => ?_⟩
    · simp only [hx, ↓reduceDIte]
      congr 1
      funext u
      exact hab u.1 u.2
    · rw [← hsat α]
      refine prop_eval_congr fun v _ => ?_
      unfold evalAssign
      split_ifs with hv <;> simp [hv]

/-! ### Closed prenex QBFs and exact equivalence with `Cslib.Logic.PL.QBF` -/

/-- A prenex quantifier prefix `Q₁ x₁ ... Qₖ xₖ` with distinct variables (`false` = `∀`,
`true` = `∃`). -/
@[ext]
structure PrenexPrefix (V : Type*) where
  /-- List of `(isExistential, var)` binders from outermost to innermost. -/
  binders : List (Bool × V)
  /-- All quantified variables are distinct. -/
  nodup : (binders.map Prod.snd).Nodup

namespace PrenexPrefix

/-- Helper building the S-form DQBF prefix from a prenex binder list together with its exact
variable-set invariants. -/
@[expose] def toDQBFPrefixAux [DecidableEq V] (seenUniv : Finset V) :
    (bs : List (Bool × V)) → (bs.map Prod.snd).Nodup → (∀ p ∈ bs, p.2 ∉ seenUniv) →
    { d : DQBFPrefix V //
      d.univVars ∪ d.existVars = seenUniv ∪ (bs.map Prod.snd).toFinset ∧
      d.existVars ⊆ (bs.map Prod.snd).toFinset ∧
      seenUniv ⊆ d.univVars ∧
      ∀ x ∈ d.existVars, seenUniv ⊆ d.deps x }
  | [], _, _ =>
    ⟨{ univVars := seenUniv
       existVars := ∅
       disjoint := Finset.disjoint_empty_right _
       deps := fun _ => ∅
       deps_subset := fun _ => Finset.empty_subset _
       deps_of_not_mem := fun _ _ => rfl },
     by simp, Finset.empty_subset _, Finset.Subset.rfl, by simp⟩
  | (false, u) :: rest, hnd, hdisj =>
    have hnd' := List.nodup_cons.1 hnd
    let res := toDQBFPrefixAux (insert u seenUniv) rest hnd'.2 fun p hp => by
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => hnd'.1 (List.mem_map.2 ⟨p, hp, h⟩),
        hdisj p (List.mem_cons_of_mem _ hp)⟩
    ⟨res.1,
      by rw [res.2.1]; ext w; simp,
      res.2.2.1.trans (by intro w hw; simp [hw]),
      (Finset.subset_insert u seenUniv).trans res.2.2.2.1,
      fun x hx => (Finset.subset_insert u seenUniv).trans (res.2.2.2.2 x hx)⟩
  | (true, x) :: rest, hnd, hdisj =>
    have hnd' := List.nodup_cons.1 hnd
    let res := toDQBFPrefixAux seenUniv rest hnd'.2 fun p hp => hdisj p (List.mem_cons_of_mem _ hp)
    have hxnot : x ∉ res.1.univVars ∪ res.1.existVars := by
      rw [res.2.1]
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hdisj (true, x) List.mem_cons_self, hnd'.1⟩
    have hxU : x ∉ res.1.univVars := fun h => hxnot (Finset.mem_union_left _ h)
    have hxE : x ∉ res.1.existVars := fun h => hxnot (Finset.mem_union_right _ h)
    ⟨res.1.addExist x seenUniv hxU hxE res.2.2.2.1,
      by
        ext w
        have hw := Finset.ext_iff.1 res.2.1 w
        simp only [DQBFPrefix.addExist, Finset.mem_union, Finset.mem_insert, List.map_cons,
          List.toFinset_cons] at hw ⊢
        tauto,
      by
        intro w hw
        simp only [DQBFPrefix.addExist, Finset.mem_insert] at hw
        simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
        rcases hw with rfl | hw
        · exact Or.inl rfl
        · exact Or.inr (res.2.2.1 hw),
      res.2.2.2.1,
      by
        intro y hy
        simp only [DQBFPrefix.addExist, Finset.mem_insert] at hy ⊢
        rcases hy with rfl | hy
        · simp
        · have hne : y ≠ x := fun h => hxE (h ▸ hy)
          simpa [hne] using res.2.2.2.2 y hy⟩

/-- Convert a prenex prefix to its S-form DQBF prefix: each existential depends on all universal
variables occurring to its left (`mainlncs.tex:610`). -/
@[expose] def toDQBFPrefix [DecidableEq V] (P : PrenexPrefix V) : DQBFPrefix V :=
  (toDQBFPrefixAux ∅ P.binders P.nodup (by simp)).1

theorem toDQBFPrefix_eq_aux [DecidableEq V] (P : PrenexPrefix V) :
    P.toDQBFPrefix = (toDQBFPrefixAux ∅ P.binders P.nodup (by simp)).1 := rfl

theorem toDQBFPrefixAux_cons_false_val [DecidableEq V] (seenUniv : Finset V) (u : V)
    (rest : List (Bool × V)) (hnd : (((false, u) :: rest).map Prod.snd).Nodup)
    (hdisj : ∀ p ∈ (false, u) :: rest, p.2 ∉ seenUniv) :
    (toDQBFPrefixAux seenUniv ((false, u) :: rest) hnd hdisj).1 =
      (toDQBFPrefixAux (insert u seenUniv) rest (List.nodup_cons.1 hnd).2 fun p hp => by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => (List.nodup_cons.1 hnd).1 (List.mem_map.2 ⟨p, hp, h⟩),
          hdisj p (List.mem_cons_of_mem _ hp)⟩).1 := rfl

theorem toDQBFPrefixAux_cons_true_deps [DecidableEq V] (seenUniv : Finset V) (x : V)
    (rest : List (Bool × V)) (hnd : (((true, x) :: rest).map Prod.snd).Nodup)
    (hdisj : ∀ p ∈ (true, x) :: rest, p.2 ∉ seenUniv) :
    (toDQBFPrefixAux seenUniv ((true, x) :: rest) hnd hdisj).1.deps =
      Function.update
        (toDQBFPrefixAux seenUniv rest (List.nodup_cons.1 hnd).2
          (fun p hp => hdisj p (List.mem_cons_of_mem _ hp))).1.deps x seenUniv := rfl

private theorem mem_toDQBFPrefixAux [DecidableEq V] (seenUniv : Finset V)
    (bs : List (Bool × V)) (hnd : (bs.map Prod.snd).Nodup) (hdisj : ∀ p ∈ bs, p.2 ∉ seenUniv) :
    (∀ u, u ∈ (toDQBFPrefixAux seenUniv bs hnd hdisj).1.univVars ↔
      u ∈ seenUniv ∨ (false, u) ∈ bs) ∧
    (∀ x, x ∈ (toDQBFPrefixAux seenUniv bs hnd hdisj).1.existVars ↔ (true, x) ∈ bs) := by
  induction bs generalizing seenUniv with
  | nil => simp [toDQBFPrefixAux]
  | cons b rest ih =>
    rcases b with ⟨q, v⟩
    have hnd' := List.nodup_cons.1 hnd
    cases q
    · have hih := ih (insert v seenUniv) hnd'.2 fun p hp => by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun h => hnd'.1 (List.mem_map.2 ⟨p, hp, h⟩),
          hdisj p (List.mem_cons_of_mem _ hp)⟩
      constructor
      · intro u; simp only [toDQBFPrefixAux, hih.1, Finset.mem_insert, List.mem_cons,
          Prod.mk.injEq, true_and]; tauto
      · intro x; simp [toDQBFPrefixAux, hih.2]
    · have hih := ih seenUniv hnd'.2 fun p hp => hdisj p (List.mem_cons_of_mem _ hp)
      constructor
      · intro u; simp [toDQBFPrefixAux, hih.1]
      · intro x; simp [toDQBFPrefixAux, Finset.mem_insert, hih.2]

theorem mem_univVars_iff [DecidableEq V] (P : PrenexPrefix V) (u : V) :
    u ∈ P.toDQBFPrefix.univVars ↔ (false, u) ∈ P.binders := by
  simpa [toDQBFPrefix] using (mem_toDQBFPrefixAux ∅ P.binders P.nodup (by simp)).1 u

theorem mem_existVars_iff [DecidableEq V] (P : PrenexPrefix V) (x : V) :
    x ∈ P.toDQBFPrefix.existVars ↔ (true, x) ∈ P.binders := by
  simpa [toDQBFPrefix] using (mem_toDQBFPrefixAux ∅ P.binders P.nodup (by simp)).2 x

/-- Convert a propositional formula to a quantifier-free `Cslib.Logic.PL.QBF`. -/
def propToQBF : Proposition V → QBF V
  | .atom v => .var v
  | .falsum => .bot
  | .and A B => .and (propToQBF A) (propToQBF B)
  | .or A B => .or (propToQBF A) (propToQBF B)
  | .imp A B => .imp (propToQBF A) (propToQBF B)

@[simp] theorem eval_propToQBF [DecidableEq V] (σ : V → Bool) (A : Proposition V) :
    (propToQBF A).eval σ = A.eval σ := by
  induction A with
  | atom v => rfl
  | falsum => rfl
  | and A B ihA ihB => simp [propToQBF, ihA, ihB]
  | or A B ihA ihB => simp [propToQBF, ihA, ihB]
  | imp A B ihA ihB => simp [propToQBF, ihA, ihB]

/-- Wrap a `QBF` with the quantifiers of `P`. -/
def wrapQBF (bs : List (Bool × V)) (φ : QBF V) : QBF V :=
  bs.foldr (fun p acc => if p.1 then .ex p.2 acc else .all p.2 acc) φ

private theorem wrapQBF_nil (φ : QBF V) : wrapQBF [] φ = φ := rfl

private theorem wrapQBF_cons_false (v : V) (bs : List (Bool × V)) (φ : QBF V) :
    wrapQBF ((false, v) :: bs) φ = .all v (wrapQBF bs φ) := rfl

private theorem wrapQBF_cons_true (v : V) (bs : List (Bool × V)) (φ : QBF V) :
    wrapQBF ((true, v) :: bs) φ = .ex v (wrapQBF bs φ) := rfl

/-- Dual prefix `¬Π`: flips `∀ ↔ ∃` on every binder. -/
def dual (P : PrenexPrefix V) : PrenexPrefix V where
  binders := P.binders.map (fun p => (!p.1, p.2))
  nodup := by simpa [Function.comp_def] using P.nodup

/-- Substituting `v ↦ boolToProp b` commutes with `wrapQBF bs` whenever `v` is not bound in `bs`. -/
private theorem eval_wrapQBF_propSubstVar [DecidableEq V] (bs : List (Bool × V))
    (φ : Proposition V) (v : V) (b : Bool) (hv : v ∉ bs.map Prod.snd) (σ : V → Bool) :
    (wrapQBF bs (propToQBF (propSubstVar v (boolToProp b) φ))).eval σ =
      (wrapQBF bs (propToQBF φ)).eval (Function.update σ v b) := by
  induction bs generalizing σ with
  | nil =>
    simp only [wrapQBF_nil, eval_propToQBF, eval_propSubstVar_bool]
  | cons p bs ih =>
    rcases p with ⟨q, w⟩
    have hne : w ≠ v := fun h => hv (by simp [h])
    have hv' : v ∉ bs.map Prod.snd := fun h => hv (by simp [h])
    have hcomm : ∀ c, Function.update (Function.update σ w c) v b =
        Function.update (Function.update σ v b) w c := fun c => by
      funext z
      by_cases h1 : z = v <;> by_cases h2 : z = w <;> simp [Function.update, h1, h2, hne, hne.symm]
    cases q
    · simp only [wrapQBF_cons_false, QBF.eval_all]
      rw [ih hv' (Function.update σ w false), ih hv' (Function.update σ w true),
        hcomm false, hcomm true]
    · simp only [wrapQBF_cons_true, QBF.eval_ex]
      rw [ih hv' (Function.update σ w false), ih hv' (Function.update σ w true),
        hcomm false, hcomm true]

/-- **Exact QBF–DQBF equivalence**: for any closed prenex QBF `P φ` (`propVars φ ⊆ vars P`),
its `Cslib.Logic.PL.QBF` truth value coincides with S-form DQBF truth
`DQBFTrue P.toDQBFPrefix φ`. -/
theorem qbf_eval_eq_true_iff_dqbfTrue [DecidableEq V] (P : PrenexPrefix V) (φ : Proposition V)
    (hclosed : propVars φ ⊆ (P.binders.map Prod.snd).toFinset) :
    (wrapQBF P.binders (propToQBF φ)).eval (fun _ => false) = true ↔
      DQBFTrue P.toDQBFPrefix φ := by
  have hfv_go : ∀ (xs : List (Bool × V)) (ψ : QBF V),
      (wrapQBF xs ψ).freeVars = ψ.freeVars \ (xs.map Prod.snd).toFinset := by
    intro xs ψ
    induction xs with
    | nil => simp [wrapQBF_nil]
    | cons c xs ihx =>
      rcases c with ⟨qc, vc⟩
      cases qc
      · simp only [wrapQBF_cons_false, QBF.freeVars_all, List.map_cons, List.toFinset_cons]
        rw [ihx]; ext w; simp; tauto
      · simp only [wrapQBF_cons_true, QBF.freeVars_ex, List.map_cons, List.toFinset_cons]
        rw [ihx]; ext w; simp; tauto
  have hfv_prop : ∀ ψ : Proposition V, (propToQBF ψ).freeVars = propVars ψ := by
    intro ψ
    induction ψ with
    | atom _ => simp [propToQBF, propVars_atom]
    | falsum => simp [propToQBF, propVars_falsum]
    | and _ _ ih1 ih2 => simp [propToQBF, ih1, ih2]
    | or _ _ ih1 ih2 => simp [propToQBF, ih1, ih2]
    | imp _ _ ih1 ih2 => simp [propToQBF, ih1, ih2]
  have main : ∀ (bs : List (Bool × V)) (seenUniv : Finset V) (ψ : Proposition V)
      (hnd : (bs.map Prod.snd).Nodup)
      (hdisj : ∀ p ∈ bs, p.2 ∉ seenUniv)
      (hvars : propVars ψ ⊆ seenUniv ∪ (bs.map Prod.snd).toFinset)
      (α₀ : V → Bool),
      (∀ β : V → Bool, (∀ u ∈ seenUniv, β u = α₀ u) →
        (wrapQBF bs (propToQBF ψ)).eval β = true) ↔
        ∃ σ, IsValidSkolem (toDQBFPrefixAux seenUniv bs hnd hdisj).1 σ ∧
          ∀ α : V → Bool, (∀ u ∈ seenUniv, α u = α₀ u) →
            ψ.eval (evalAssign (toDQBFPrefixAux seenUniv bs hnd hdisj).1 α σ) = true := by
    intro bs
    induction bs with
    | nil =>
      intro seenUniv ψ hnd hdisj hvars α₀
      simp only [wrapQBF_nil, eval_propToQBF, toDQBFPrefixAux]
      constructor
      · intro h
        refine ⟨fun _ _ => false, fun _ hx => absurd hx (Finset.notMem_empty _), fun α hα => ?_⟩
        have heq : evalAssign
            { univVars := seenUniv, existVars := ∅, disjoint := Finset.disjoint_empty_right _,
              deps := fun _ => ∅, deps_subset := fun _ => Finset.empty_subset _,
              deps_of_not_mem := fun _ _ => rfl } α (fun _ _ => false) = α := by
          funext v; simp [evalAssign]
        rw [heq]; exact h α hα
      · rintro ⟨σ, _, hsat⟩ β hβ
        have heq : evalAssign
            { univVars := seenUniv, existVars := ∅, disjoint := Finset.disjoint_empty_right _,
              deps := fun _ => ∅, deps_subset := fun _ => Finset.empty_subset _,
              deps_of_not_mem := fun _ _ => rfl } β σ = β := by
          funext v; simp [evalAssign]
        simpa [heq] using hsat β hβ
    | cons b bs ih =>
      intro seenUniv ψ hnd hdisj hvars α₀
      rcases b with ⟨q, v⟩
      have hnd' := List.nodup_cons.1 hnd
      cases q
      · -- Universal quantifier `∀ v`
        simp only [wrapQBF_cons_false, toDQBFPrefixAux]
        have hdisj' : ∀ p ∈ bs, p.2 ∉ insert v seenUniv := fun p hp => by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hnd'.1 (List.mem_map.2 ⟨p, hp, h⟩),
            hdisj p (List.mem_cons_of_mem _ hp)⟩
        have hvars' : propVars ψ ⊆ insert v seenUniv ∪ (bs.map Prod.snd).toFinset := by
          intro w hw
          have := hvars hw
          simp only [Finset.mem_union, List.map_cons, List.toFinset_cons,
            Finset.mem_insert] at this ⊢
          tauto
        constructor
        · intro hall
          have hbranch : ∀ c : Bool,
              ∃ σ, IsValidSkolem (toDQBFPrefixAux (insert v seenUniv) bs hnd'.2 hdisj').1 σ ∧
                ∀ α, (∀ u ∈ insert v seenUniv, α u = Function.update α₀ v c u) →
                  ψ.eval (evalAssign (toDQBFPrefixAux (insert v seenUniv) bs hnd'.2 hdisj').1 α σ) =
                    true := fun c =>
            (ih (insert v seenUniv) ψ hnd'.2 hdisj' hvars'
              (Function.update α₀ v c)).1 fun β hβ => by
              have hvβ : β v = c := by simpa using hβ v (Finset.mem_insert_self v _)
              have hrest : ∀ u ∈ seenUniv, β u = α₀ u := fun u hu => by
                have hne : u ≠ v := fun h => hdisj (false, v) List.mem_cons_self (h ▸ hu)
                simpa [hne] using hβ u (Finset.mem_insert_of_mem hu)
              have h1 := (QBF.eval_all_eq_true_iff β v _).1 (hall β hrest) c
              rwa [show Function.update β v c = β from by
                funext w; by_cases hw : w = v <;> simp [hw, hvβ]] at h1
          obtain ⟨σ₀, hval₀, hsat₀⟩ := hbranch false
          obtain ⟨σ₁, hval₁, hsat₁⟩ := hbranch true
          refine ⟨fun x α => if α v then σ₁ x α else σ₀ x α, fun x hx α β hab => ?_, fun α hα => ?_⟩
          · have hv_dep : v ∈ (toDQBFPrefixAux (insert v seenUniv) bs hnd'.2 hdisj').1.deps x :=
              (toDQBFPrefixAux (insert v seenUniv) bs hnd'.2 hdisj').2.2.2.2 x hx
                (Finset.mem_insert_self v _)
            dsimp only
            rw [hab v hv_dep]
            cases hbv : β v
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact hval₀ x hx α β hab
            · simp only [↓reduceIte]; exact hval₁ x hx α β hab
          · cases hav : α v
            · have hagree : evalAssign (toDQBFPrefixAux (insert v seenUniv) bs hnd'.2 hdisj').1 α
                  (fun x α => if α v then σ₁ x α else σ₀ x α) =
                  evalAssign (toDQBFPrefixAux (insert v seenUniv) bs hnd'.2 hdisj').1 α σ₀ := by
                funext w; simp [evalAssign, hav]
              rw [hagree]
              exact hsat₀ α fun u hu => by
                rcases Finset.mem_insert.1 hu with rfl | hu
                · simp [hav]
                · have hne : u ≠ v := fun h => hdisj (false, v) List.mem_cons_self (h ▸ hu)
                  simpa [hne] using hα u hu
            · have hagree : evalAssign (toDQBFPrefixAux (insert v seenUniv) bs hnd'.2 hdisj').1 α
                  (fun x α => if α v then σ₁ x α else σ₀ x α) =
                  evalAssign (toDQBFPrefixAux (insert v seenUniv) bs hnd'.2 hdisj').1 α σ₁ := by
                funext w; simp [evalAssign, hav]
              rw [hagree]
              exact hsat₁ α fun u hu => by
                rcases Finset.mem_insert.1 hu with rfl | hu
                · simp [hav]
                · have hne : u ≠ v := fun h => hdisj (false, v) List.mem_cons_self (h ▸ hu)
                  simpa [hne] using hα u hu
        · rintro ⟨σ, hval, hsat⟩ β hβ
          rw [QBF.eval_all_eq_true_iff]
          intro c
          refine (ih (insert v seenUniv) ψ hnd'.2 hdisj' hvars' (Function.update α₀ v c)).2
            ⟨σ, hval, fun α hα => hsat α fun u hu => by
              have hne : u ≠ v := fun h => hdisj (false, v) List.mem_cons_self (h ▸ hu)
              simpa [hne] using hα u (Finset.mem_insert_of_mem hu)⟩
            (Function.update β v c) fun u hu => by
              rcases Finset.mem_insert.1 hu with rfl | hu
              · simp
              · have hne : u ≠ v := fun h => hdisj (false, v) List.mem_cons_self (h ▸ hu)
                simpa [hne] using hβ u hu
      · -- Existential quantifier `∃ v`
        simp only [wrapQBF_cons_true, toDQBFPrefixAux]
        have hdisj' : ∀ p ∈ bs, p.2 ∉ seenUniv := fun p hp => hdisj p (List.mem_cons_of_mem _ hp)
        set sub := (toDQBFPrefixAux seenUniv bs hnd'.2 hdisj').1
        have hv_not_all : v ∉ sub.univVars ∪ sub.existVars := by
          rw [(toDQBFPrefixAux seenUniv bs hnd'.2 hdisj').2.1]
          simp only [Finset.mem_union, List.mem_toFinset, not_or]
          exact ⟨hdisj (true, v) List.mem_cons_self, hnd'.1⟩
        have hvU_sub : v ∉ sub.univVars := fun h => hv_not_all (Finset.mem_union_left _ h)
        have hv_not_sub : v ∉ sub.existVars := fun h => hv_not_all (Finset.mem_union_right _ h)
        have hD_sub : seenUniv ⊆ sub.univVars :=
          (toDQBFPrefixAux seenUniv bs hnd'.2 hdisj').2.2.2.1
        have hvars_sub : ∀ c : Bool,
            propVars (propSubstVar v (boolToProp c) ψ) ⊆ seenUniv ∪ (bs.map Prod.snd).toFinset := by
          intro c w hw
          rw [propVars_propSubstVar_bool] at hw
          obtain ⟨hwne, hwψ⟩ := Finset.mem_erase.1 hw
          have := hvars hwψ
          simp only [Finset.mem_union, List.map_cons, List.toFinset_cons,
            Finset.mem_insert] at this ⊢
          rcases this with h | rfl | h
          · exact Or.inl h
          · exact absurd rfl hwne
          · exact Or.inr h
        have hfv : (wrapQBF bs (propToQBF ψ)).freeVars ⊆ insert v seenUniv := by
          rw [hfv_go, hfv_prop]
          intro w hw
          obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 hw
          have := hvars hw1
          simp only [Finset.mem_union, List.map_cons, List.toFinset_cons, Finset.mem_insert] at this
          rcases this with h | rfl | h
          · exact Finset.mem_insert_of_mem h
          · exact Finset.mem_insert_self w _
          · exact absurd h hw2
        constructor
        · intro hex
          obtain ⟨c, hc⟩ := (QBF.eval_ex_eq_true_iff α₀ v _).1 (hex α₀ fun _ _ => rfl)
          have hsub_ih := (ih seenUniv (propSubstVar v (boolToProp c) ψ) hnd'.2 hdisj'
            (hvars_sub c) α₀).1 fun β hβ => by
              rw [eval_wrapQBF_propSubstVar bs ψ v c hnd'.1 β, ← hc]
              refine QBF.eval_congr fun w hw => ?_
              rcases Finset.mem_insert.1 (hfv hw) with rfl | hw'
              · simp
              · have hne : w ≠ v := fun h => hdisj (true, v) List.mem_cons_self (h ▸ hw')
                simp [Function.update_of_ne hne, hβ w hw']
          obtain ⟨σ, hval, hsat⟩ := hsub_ih
          refine ⟨Function.update σ v (fun _ => c), fun x hx α β hab => ?_, fun α hα => ?_⟩
          · simp only [DQBFPrefix.addExist, Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · simp
            · have hne : x ≠ v := fun h => hv_not_sub (h ▸ hx)
              simp only [Function.update_of_ne hne]
              exact hval x hx α β fun u hu => hab u (by simpa [DQBFPrefix.addExist, hne] using hu)
          · have heq : evalAssign (sub.addExist v seenUniv hvU_sub hv_not_sub hD_sub) α
                (Function.update σ v fun _ => c) =
                Function.update (evalAssign sub α σ) v c := by
              funext w
              by_cases hw : w = v
              · subst hw; simp [evalAssign]
              · simp [evalAssign, hw]
            rw [heq, ← eval_propSubstVar_bool v c ψ (evalAssign sub α σ)]
            exact hsat α hα
        · rintro ⟨σ, hval, hsat⟩ β hβ
          rw [QBF.eval_ex_eq_true_iff]
          let c := σ v α₀
          refine ⟨c, ?_⟩
          rw [← eval_wrapQBF_propSubstVar bs ψ v c hnd'.1 β]
          refine (ih seenUniv (propSubstVar v (boolToProp c) ψ) hnd'.2 hdisj'
            (hvars_sub c) α₀).2 ⟨σ, fun x hx α γ hαγ => ?_, fun α hα => ?_⟩ β hβ
          · have hne : x ≠ v := fun h => hv_not_sub (h ▸ hx)
            exact hval x (Finset.mem_insert_of_mem hx) α γ fun u hu =>
              hαγ u (by simpa [DQBFPrefix.addExist, hne] using hu)
          · rw [eval_propSubstVar_bool]
            have hvc : σ v α = c := hval v (Finset.mem_insert_self v _) α α₀ fun u hu => by
              have hu' : u ∈ seenUniv := by simpa using hu
              exact hα u hu'
            have heq : Function.update (evalAssign sub α σ) v c =
                evalAssign (sub.addExist v seenUniv hvU_sub hv_not_sub hD_sub) α σ := by
              funext w
              by_cases hw : w = v
              · subst hw; simp [evalAssign, hvc]
              · simp [evalAssign, hw]
            rw [heq]
            exact hsat α hα
  have hmain := main P.binders ∅ φ P.nodup (by simp) (by simpa using hclosed) (fun _ => false)
  have hfv_closed : (wrapQBF P.binders (propToQBF φ)).Closed := by
    rw [QBF.Closed, hfv_go, hfv_prop, Finset.sdiff_eq_empty_iff_subset]
    exact hclosed
  constructor
  · intro h
    obtain ⟨σ, hval, hsat⟩ := hmain.1 fun β _ => by
      rwa [QBF.eval_eq_of_closed hfv_closed β (fun _ => false)]
    exact ⟨σ, hval, fun α => hsat α (by simp)⟩
  · rintro ⟨σ, hval, hsat⟩
    exact hmain.2 ⟨σ, hval, fun α _ => hsat α⟩ (fun _ => false) (by simp)

end PrenexPrefix

/-! ### Lemma `lem:redsound` (`mainlncs.tex:647`) and Lemma `lem:IndExt` (`mainlncs.tex:693`) -/

/-- **Lemma `lem:redsound` (`mainlncs.tex:647`)**: if `Π (φ ∧ L(u))` is a true S-form DQBF, `u`
is a universal variable of `Π`, and `L` contains no existential variable whose dependency set
contains `u`, then both `Π (φ ∧ L(u) ∧ L(0))` and `Π (φ ∧ L(u) ∧ L(1))` are true S-form DQBFs
(with the same Skolem functions). -/
theorem lem_redsound [DecidableEq V] {pfx : DQBFPrefix V} {φs : List (Proposition V)}
    {L : Proposition V} {u : V}
    (hu : u ∈ pfx.univVars)
    (htrue : DQBFTrueLines pfx (L :: φs))
    (hnodep : ∀ x ∈ propVars L, x ∈ pfx.existVars → u ∉ pfx.deps x) :
    DQBFTrueLines pfx (propSubstVar u (boolToProp false) L :: L :: φs) ∧
      DQBFTrueLines pfx (propSubstVar u (boolToProp true) L :: L :: φs) := by
  obtain ⟨σ, hval, hsat⟩ := htrue
  have huE : u ∉ pfx.existVars := Finset.disjoint_left.1 pfx.disjoint hu
  have hstep : ∀ b : Bool, DQBFTrueLines pfx (propSubstVar u (boolToProp b) L :: L :: φs) := by
    intro b
    refine ⟨σ, hval, fun α M hM => ?_⟩
    rcases List.mem_cons.1 hM with rfl | hM'
    · rw [eval_propSubstVar_bool]
      have hL := hsat (Function.update α u b) L List.mem_cons_self
      rw [← hL]
      refine prop_eval_congr fun v hv => ?_
      by_cases hvu : v = u
      · subst hvu; simp [evalAssign, huE]
      · simp only [Function.update_of_ne hvu, evalAssign]
        split_ifs with hvE
        · exact hval v hvE α (Function.update α u b) fun w hw => by
            have hwu : w ≠ u := fun h => hnodep v hv hvE (h ▸ hw)
            simp [Function.update_of_ne hwu]
        · simp
    · exact hsat α M hM'
  exact ⟨hstep false, hstep true⟩

/-- **Lemma `lem:IndExt` (`mainlncs.tex:693`), Skolem-preserving form**: given a valid Skolem
strategy `σ` for `(Π, φs)`, extending by a fresh existential variable `v` with dependency set
`D_v = (⋃_{y ∈ Y} D_y) \ var(α)` yields a valid Skolem strategy `σ'` agreeing with `σ` on all
existing existential variables and satisfying `α → (v ↔ b(Y))`. -/
theorem lem_IndExt_skolem [DecidableEq V] {pfx : DQBFPrefix V} {φs : List (Proposition V)}
    {α : List (Literal V)} {Y : Finset V} {v : V} {σ : V → (V → Bool) → Bool}
    (hvU : v ∉ pfx.univVars) (hvE : v ∉ pfx.existVars)
    (hY : ∀ y ∈ Y, y ∈ pfx.allVars)
    (hφ : ∀ L ∈ φs, v ∉ propVars L)
    (b : (V → Bool) → Bool)
    (hb : ∀ τ₁ τ₂ : V → Bool, (∀ y ∈ Y, τ₁ y = τ₂ y) → b τ₁ = b τ₂)
    (hval : IsValidSkolem pfx σ)
    (hsat : ∀ γ : V → Bool, ∀ L ∈ φs, L.eval (evalAssign pfx γ σ) = true) :
    let D_v : Finset V := Y.biUnion pfx.depSet \ (α.map Prod.fst).toFinset
    have hD : D_v ⊆ pfx.univVars :=
      Finset.sdiff_subset.trans (Finset.biUnion_subset.2 fun y _ => pfx.depSet_subset_univ y)
    let pfx' := pfx.addExist v D_v hvU hvE hD
    ∃ σ', IsValidSkolem pfx' σ' ∧
      (∀ x ∈ pfx.existVars, ∀ γ, σ' x γ = σ x γ) ∧
      (∀ γ : V → Bool, ∀ L ∈ φs, L.eval (evalAssign pfx' γ σ') = true) ∧
      (∀ γ : V → Bool, (∀ l ∈ α, γ l.1 = l.2) →
        σ' v γ = b (evalAssign pfx' γ σ')) := by
  intro D_v hD pfx'
  classical
  -- Check whether `α` is consistent (has a satisfying universal assignment).
  by_cases hcons : ∃ α₀ : V → Bool, ∀ l ∈ α, α₀ l.1 = l.2
  · obtain ⟨α₀, hα₀⟩ := hcons
    -- Define `σ_v(γ)` by evaluating `b` under the merged universal assignment that agrees with
    -- `α₀` on `var(α)` and with `γ` outside `var(α)` (in particular on `D_v`).
    let merge (γ : V → Bool) : V → Bool :=
      fun u => if u ∈ (α.map Prod.fst).toFinset then α₀ u else γ u
    let σ' : V → (V → Bool) → Bool := Function.update σ v (fun γ => b (evalAssign pfx (merge γ) σ))
    have hval' : IsValidSkolem pfx' σ' := by
      intro x hx γ₁ γ₂ hγ
      simp only [pfx', DQBFPrefix.addExist, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp only [σ', Function.update_self]
        refine hb _ _ fun y hy => ?_
        have hy_all := hY y hy
        have hmerge_dep : ∀ u ∈ pfx.depSet y, merge γ₁ u = merge γ₂ u := by
          intro u hu
          unfold merge
          split_ifs with huα
          · rfl
          · have huDv : u ∈ D_v := Finset.mem_sdiff.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, hu⟩, huα⟩
            exact hγ u (by simpa [pfx'] using huDv)
        unfold evalAssign
        split_ifs with hyE
        · rw [pfx.depSet_exist hyE] at hmerge_dep
          exact hval y hyE _ _ hmerge_dep
        · have hyU : y ∈ pfx.univVars := (Finset.mem_union.1 hy_all).resolve_right hyE
          rw [pfx.depSet_univ hyU] at hmerge_dep
          exact hmerge_dep y (Finset.mem_singleton_self y)
      · have hne : x ≠ v := fun h => hvE (h ▸ hx)
        simp only [σ', Function.update_of_ne hne]
        refine hval x hx γ₁ γ₂ fun u hu => ?_
        exact hγ u (by simpa [pfx', DQBFPrefix.addExist, hne] using hu)
    have heval_eq : ∀ (γ : V → Bool) (w : V), w ≠ v →
        evalAssign pfx' γ σ' w = evalAssign pfx γ σ w := by
      intro γ w hne
      simp only [evalAssign, pfx', DQBFPrefix.addExist, Finset.mem_insert, hne, false_or,
        σ', Function.update_of_ne hne]
    refine ⟨σ', hval', fun x hx _ => by
        have hne : x ≠ v := fun h => hvE (h ▸ hx)
        simp [σ', Function.update_of_ne hne],
      fun γ L hL => ?_, fun γ hγ => ?_⟩
    · rw [← hsat γ L hL]
      exact prop_eval_congr fun w hw => heval_eq γ w (fun h => hφ L hL (h ▸ hw))
    · simp only [σ', Function.update_self]
      refine hb _ _ fun y hy => ?_
      have hne : y ≠ v := fun h => by
        rcases Finset.mem_union.1 (hY y hy) with hU | hE
        · exact hvU (h ▸ hU)
        · exact hvE (h ▸ hE)
      rw [heval_eq γ y hne]
      have hmerge_eq : merge γ = γ := by
        funext u
        unfold merge
        split_ifs with huα
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 huα)
          rw [hα₀ l hl, hγ l hl]
        · rfl
      rw [hmerge_eq]
  · -- `α` is contradictory, so `α → (v ↔ b(Y))` holds vacuously for constant `σ_v = false`.
    let σ' : V → (V → Bool) → Bool := Function.update σ v (fun _ => false)
    have hval' : IsValidSkolem pfx' σ' := by
      intro x hx γ₁ γ₂ hγ
      simp only [pfx', DQBFPrefix.addExist, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp [σ']
      · have hne : x ≠ v := fun h => hvE (h ▸ hx)
        simp only [σ', Function.update_of_ne hne]
        exact hval x hx γ₁ γ₂ fun u hu => hγ u (by simpa [pfx', DQBFPrefix.addExist, hne] using hu)
    refine ⟨σ', hval', fun x hx _ => by
        have hne : x ≠ v := fun h => hvE (h ▸ hx)
        simp [σ', Function.update_of_ne hne],
      fun γ L hL => ?_, fun γ hγ => absurd ⟨γ, hγ⟩ hcons⟩
    rw [← hsat γ L hL]
    refine prop_eval_congr fun w hw => ?_
    have hne : w ≠ v := fun h => hφ L hL (h ▸ hw)
    simp only [evalAssign, pfx', DQBFPrefix.addExist, Finset.mem_insert, hne, false_or,
      σ', Function.update_of_ne hne]

/-- **Lemma `lem:IndExt` (`mainlncs.tex:693`), truth-preservation form**. -/
theorem lem_IndExt [DecidableEq V] {pfx : DQBFPrefix V} {φs : List (Proposition V)}
    {α : List (Literal V)} {Y : Finset V} {v : V}
    (hvU : v ∉ pfx.univVars) (hvE : v ∉ pfx.existVars)
    (hY : ∀ y ∈ Y, y ∈ pfx.allVars)
    (hφ : ∀ L ∈ φs, v ∉ propVars L)
    (b : (V → Bool) → Bool)
    (hb : ∀ τ₁ τ₂ : V → Bool, (∀ y ∈ Y, τ₁ y = τ₂ y) → b τ₁ = b τ₂)
    (htrue : DQBFTrueLines pfx φs) :
    let D_v : Finset V := Y.biUnion pfx.depSet \ (α.map Prod.fst).toFinset
    have hD : D_v ⊆ pfx.univVars :=
      Finset.sdiff_subset.trans (Finset.biUnion_subset.2 fun y _ => pfx.depSet_subset_univ y)
    let pfx' := pfx.addExist v D_v hvU hvE hD
    ∃ σ', IsValidSkolem pfx' σ' ∧
      (∀ γ : V → Bool, ∀ L ∈ φs, L.eval (evalAssign pfx' γ σ') = true) ∧
      (∀ γ : V → Bool, (∀ l ∈ α, γ l.1 = l.2) →
        σ' v γ = b (evalAssign pfx' γ σ')) := by
  obtain ⟨σ, hval, hsat⟩ := htrue
  obtain ⟨σ', hval', _, hsat', hdef'⟩ :=
    lem_IndExt_skolem hvU hvE hY hφ b hb hval hsat
  exact ⟨σ', hval', hsat', hdef'⟩

/-! ### `IndExtFrege + ∀red` (Figure 4, `mainlncs.tex:821–859`) -/

/-- Formula introduced by `(IndExt-∧)`: `α → (v ↔ ⋀_{y ∈ Y} y)`. -/
@[expose] def indExtAndFormula (α : List (Literal V)) (v : V) (Y : List (Literal V)) :
    Proposition V :=
  .imp (propConj (α.map litToProp)) (propIff (.atom v) (propConj (Y.map litToProp)))

theorem indExtAndFormula_eq_imp (α : List (Literal V)) (v : V) (Y : List (Literal V)) :
    indExtAndFormula α v Y =
      .imp (propConj (α.map litToProp)) (propIff (.atom v) (propConj (Y.map litToProp))) := rfl

/-- Formula introduced by `(IndExt-∨)`: `α → (v ↔ ⋁_{y ∈ Y} y)`. -/
@[expose] def indExtOrFormula (α : List (Literal V)) (v : V) (Y : List (Literal V)) :
    Proposition V :=
  .imp (propConj (α.map litToProp)) (propIff (.atom v) (propDisj (Y.map litToProp)))

theorem indExtOrFormula_eq_imp (α : List (Literal V)) (v : V) (Y : List (Literal V)) :
    indExtOrFormula α v Y =
      .imp (propConj (α.map litToProp)) (propIff (.atom v) (propDisj (Y.map litToProp))) := rfl

/-- Dependency set assigned to a fresh `IndExt` variable: `(⋃_{y ∈ Y} D_y) \ var(α)`. -/
@[expose] def indExtDepSet [DecidableEq V] (pfx : DQBFPrefix V) (α Y : List (Literal V)) :
    Finset V :=
  pfx.litListDeps Y \ (α.map Prod.fst).toFinset

theorem indExtDepSet_eq_sdiff [DecidableEq V] (pfx : DQBFPrefix V) (α Y : List (Literal V)) :
    indExtDepSet pfx α Y = pfx.litListDeps Y \ (α.map Prod.fst).toFinset := rfl

theorem indExtDepSet_subset_univ [DecidableEq V] (pfx : DQBFPrefix V) (α Y : List (Literal V)) :
    indExtDepSet pfx α Y ⊆ pfx.univVars :=
  Finset.sdiff_subset.trans (pfx.litListDeps_subset_univ Y)

/-- A valid derivation in **`IndExtFrege + ∀red`** (Figure 4, `mainlncs.tex:821–859`) starting
from initial DQBF `(Π₀, φ)`, producing extended prefix `Π`, derived lines `lines` (in reverse
chronological order), in `steps` rule applications. -/
inductive IndExtFregeProof [DecidableEq V] (pfx0 : DQBFPrefix V) (φ : List (Proposition V)) :
    DQBFPrefix V → List (Proposition V) → ℕ → Prop
  /-- Empty derivation at initial prefix `Π₀`. -/
  | nil : IndExtFregeProof pfx0 φ pfx0 [] 0
  /-- Matrix axiom `(Axiom)`: emit a conjunct `L ∈ φ`. -/
  | axiomLine {pfx lines steps L} :
      IndExtFregeProof pfx0 φ pfx lines steps → L ∈ φ →
      IndExtFregeProof pfx0 φ pfx (L :: lines) (steps + 1)
  /-- Frege axiom instance (`Cslib.Logic.PL.Frege.IsAxiom`). -/
  | fregeAx {pfx lines steps A} :
      IndExtFregeProof pfx0 φ pfx lines steps → Frege.IsAxiom A →
      IndExtFregeProof pfx0 φ pfx (A :: lines) (steps + 1)
  /-- Modus ponens from two earlier lines. -/
  | mp {pfx lines steps A B} :
      IndExtFregeProof pfx0 φ pfx lines steps → A ∈ lines → .imp A B ∈ lines →
      IndExtFregeProof pfx0 φ pfx (B :: lines) (steps + 1)
  /-- Prefix weakening: add a fresh universal variable not occurring in `Π` or `φ`. -/
  | weakenUniv {pfx lines steps u} :
      IndExtFregeProof pfx0 φ pfx lines steps →
      u ∉ pfx.univVars → (huE : u ∉ pfx.existVars) → (∀ L ∈ φ, u ∉ propVars L) →
      (∀ L ∈ lines, u ∉ propVars L) →
      IndExtFregeProof pfx0 φ (pfx.addUniv u huE) lines (steps + 1)
  /-- Prefix weakening: add a fresh existential variable not occurring in `Π` or `φ`. -/
  | weakenExist {pfx lines steps x D} :
      IndExtFregeProof pfx0 φ pfx lines steps →
      (hxU : x ∉ pfx.univVars) → (hxE : x ∉ pfx.existVars) → (hD : D ⊆ pfx.univVars) →
      (∀ L ∈ φ, x ∉ propVars L) → (∀ L ∈ lines, x ∉ propVars L) →
      IndExtFregeProof pfx0 φ (pfx.addExist x D hxU hxE hD) lines (steps + 1)
  /-- Independent extension `(IndExt-∧)`: add fresh `v` with `D_v = (⋃_{y ∈ Y} D_y) \ var(α)`
  and emit `α → (v ↔ ⋀ Y)`. -/
  | indExtAnd {pfx lines steps α v Y} :
      IndExtFregeProof pfx0 φ pfx lines steps →
      (hvU : v ∉ pfx.univVars) → (hvE : v ∉ pfx.existVars) →
      (∀ L ∈ φ, v ∉ propVars L) → (∀ L ∈ lines, v ∉ propVars L) →
      (∀ l ∈ α, l.1 ∈ pfx.univVars) → (∀ y ∈ Y, y.1 ∈ pfx.allVars) →
      IndExtFregeProof pfx0 φ
        (pfx.addExist v (indExtDepSet pfx α Y) hvU hvE (indExtDepSet_subset_univ pfx α Y))
        (indExtAndFormula α v Y :: lines) (steps + 1)
  /-- Independent extension `(IndExt-∨)`: add fresh `v` with `D_v = (⋃_{y ∈ Y} D_y) \ var(α)`
  and emit `α → (v ↔ ⋁ Y)`. -/
  | indExtOr {pfx lines steps α v Y} :
      IndExtFregeProof pfx0 φ pfx lines steps →
      (hvU : v ∉ pfx.univVars) → (hvE : v ∉ pfx.existVars) →
      (∀ L ∈ φ, v ∉ propVars L) → (∀ L ∈ lines, v ∉ propVars L) →
      (∀ l ∈ α, l.1 ∈ pfx.univVars) → (∀ y ∈ Y, y.1 ∈ pfx.allVars) →
      IndExtFregeProof pfx0 φ
        (pfx.addExist v (indExtDepSet pfx α Y) hvU hvE (indExtDepSet_subset_univ pfx α Y))
        (indExtOrFormula α v Y :: lines) (steps + 1)
  /-- Universal reduction `(0-red)` / `(1-red)`: substitute universal `u ↦ b` in line `L` when
  no existential variable in `L` depends on `u`. -/
  | forallRed {pfx lines steps L u b} :
      IndExtFregeProof pfx0 φ pfx lines steps →
      L ∈ lines → u ∈ pfx.univVars →
      (∀ x ∈ propVars L, x ∈ pfx.existVars → u ∉ pfx.deps x) →
      IndExtFregeProof pfx0 φ pfx (propSubstVar u (boolToProp b) L :: lines) (steps + 1)

/-- `(Π₀, φ)` is refutable in `IndExtFrege + ∀red` when `⊥` is derived. -/
@[expose] def IndExtFregeRefutes [DecidableEq V] (pfx0 : DQBFPrefix V) (φ : List (Proposition V)) :
    Prop :=
  ∃ pfx lines steps, IndExtFregeProof pfx0 φ pfx lines steps ∧ Proposition.falsum ∈ lines

/-- Every derived prefix extends the initial prefix `Π₀`. -/
theorem IndExtFregeProof.prefix_extends [DecidableEq V] {pfx0 pfx : DQBFPrefix V}
    {φ lines : List (Proposition V)} {steps : ℕ}
    (h : IndExtFregeProof pfx0 φ pfx lines steps) : pfx0.Extends pfx := by
  induction h with
  | nil => exact DQBFPrefix.Extends.refl _
  | axiomLine _ _ ih | fregeAx _ _ ih | mp _ _ _ ih | forallRed _ _ _ _ ih => exact ih
  | weakenUniv _ _ _ _ _ ih => exact ih.trans (DQBFPrefix.extends_addUniv _ _ _)
  | weakenExist _ _ _ _ _ _ ih => exact ih.trans (DQBFPrefix.extends_addExist _ _ _ _ _ _)
  | indExtAnd _ _ _ _ _ _ _ ih => exact ih.trans (DQBFPrefix.extends_addExist _ _ _ _ _ _)
  | indExtOr _ _ _ _ _ _ _ ih => exact ih.trans (DQBFPrefix.extends_addExist _ _ _ _ _ _)

/-- **Skolem-preserving soundness of `IndExtFrege + ∀red`**: given any winning Skolem strategy `σ`
for `(Π₀, φ)` and any derivation `IndExtFregeProof Π₀ φ Π lines steps`, there is a winning Skolem
strategy `σ'` for `(Π, lines ++ φ)` that agrees with `σ` on all original existential variables
`x ∈ Π₀.existVars`. -/
theorem indExtFrege_preserves_skolem [DecidableEq V] {pfx0 pfx : DQBFPrefix V}
    {φ lines : List (Proposition V)} {steps : ℕ} {σ₀ : V → (V → Bool) → Bool}
    (hproof : IndExtFregeProof pfx0 φ pfx lines steps)
    (hval₀ : IsValidSkolem pfx0 σ₀)
    (hsat₀ : ∀ α : V → Bool, ∀ L ∈ φ, L.eval (evalAssign pfx0 α σ₀) = true) :
    ∃ σ', IsValidSkolem pfx σ' ∧
      (∀ x ∈ pfx0.existVars, ∀ α, σ' x α = σ₀ x α) ∧
      (∀ α : V → Bool, ∀ L ∈ lines ++ φ, L.eval (evalAssign pfx α σ') = true) := by
  induction hproof with
  | nil => exact ⟨σ₀, hval₀, fun _ _ _ => rfl, hsat₀⟩
  | axiomLine _ hL ih =>
    obtain ⟨σ, hval, hagree, hsat⟩ := ih
    refine ⟨σ, hval, hagree, fun α M hM => ?_⟩
    rcases List.mem_cons.1 hM with rfl | hM'
    · exact hsat α _ (List.mem_append_right _ hL)
    · exact hsat α M hM'
  | fregeAx _ hax ih =>
    obtain ⟨σ, hval, hagree, hsat⟩ := ih
    refine ⟨σ, hval, hagree, fun α M hM => ?_⟩
    rcases List.mem_cons.1 hM with rfl | hM'
    · exact hax.eval _
    · exact hsat α M hM'
  | mp _ h1 h2 ih =>
    obtain ⟨σ, hval, hagree, hsat⟩ := ih
    refine ⟨σ, hval, hagree, fun α M hM => ?_⟩
    rcases List.mem_cons.1 hM with rfl | hM'
    · have e1 := hsat α _ (List.mem_append_left _ h1)
      have e2 := hsat α _ (List.mem_append_left _ h2)
      simp only [Proposition.eval_imp_bool, e1, Bool.not_true, Bool.false_or] at e2
      exact e2
    · exact hsat α M hM'
  | @weakenUniv pfx lines steps u _ huU huE hφu hlu ih =>
    obtain ⟨σ, hval, hagree, hsat⟩ := ih
    refine ⟨σ, hval, hagree, fun α M hM => ?_⟩
    have heq : evalAssign (pfx.addUniv u huE) α σ = evalAssign pfx α σ := by
      funext v; unfold evalAssign; simp only [DQBFPrefix.addUniv]; split_ifs <;> simp [*]
    rw [heq]
    exact hsat α M hM
  | @weakenExist pfx lines steps x D hprev hxU hxE hD hφx hlx ih =>
    obtain ⟨σ, hval, hagree, hsat⟩ := ih
    have hext0 := hprev.prefix_extends
    let σ' := Function.update σ x (fun _ => false)
    refine ⟨σ', fun y hy α β hab => ?_, fun y hy α => ?_, fun α M hM => ?_⟩
    · simp only [DQBFPrefix.addExist, Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · simp [σ']
      · have hne : y ≠ x := fun h => hxE (h ▸ hy)
        simp only [σ', Function.update_of_ne hne]
        exact hval y hy α β fun u hu => hab u (by simpa [DQBFPrefix.addExist, hne] using hu)
    · have hyPfx : y ∈ pfx.existVars := hext0.2.1 hy
      have hne : y ≠ x := fun h => hxE (h ▸ hyPfx)
      simp only [σ', Function.update_of_ne hne, hagree y hy α]
    · rw [← hsat α M hM]
      refine prop_eval_congr fun w hw => ?_
      have hne : w ≠ x := fun h => by
        rcases List.mem_append.1 hM with hM' | hM'
        · exact hlx M hM' (h ▸ hw)
        · exact hφx M hM' (h ▸ hw)
      simp only [evalAssign, DQBFPrefix.addExist, Finset.mem_insert, hne, false_or,
        σ', Function.update_of_ne hne]
  | @indExtAnd pfx lines steps α v Y hprev hvU hvE hφv hlv hαU hY ih =>
    obtain ⟨σ, hval, hagree, hsat⟩ := ih
    have hext0 := hprev.prefix_extends
    let Yvars : Finset V := (Y.map Prod.fst).toFinset
    have hYvars : ∀ y ∈ Yvars, y ∈ pfx.allVars := fun y hy => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      exact hY l hl
    have hD_eq : indExtDepSet pfx α Y = Yvars.biUnion pfx.depSet \ (α.map Prod.fst).toFinset := by
      ext u
      simp only [indExtDepSet, Finset.mem_sdiff, DQBFPrefix.mem_litListDeps, Finset.mem_biUnion,
        Yvars, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨⟨l, hl, hu⟩, hna⟩
        exact ⟨⟨l.1, ⟨l, hl, rfl⟩, hu⟩, hna⟩
      · rintro ⟨⟨y, ⟨l, hl, rfl⟩, hu⟩, hna⟩
        exact ⟨⟨l, hl, hu⟩, hna⟩
    have hφall : ∀ M ∈ lines ++ φ, v ∉ propVars M := fun M hM => by
      rcases List.mem_append.1 hM with h | h
      · exact hlv M h
      · exact hφv M h
    obtain ⟨σ', hval', hagree', hsat', hdef'⟩ := lem_IndExt_skolem hvU hvE hYvars hφall
      (fun τ => (propConj (Y.map litToProp)).eval τ)
      (fun τ₁ τ₂ hτ => prop_eval_congr fun w hw => by
        rw [propVars_propConj] at hw
        have hmem_aux : ∀ Z : List (Literal V),
            w ∈ List.foldr (fun A s => propVars A ∪ s) ∅ (Z.map litToProp) →
            w ∈ (Z.map Prod.fst).toFinset := by
          intro Z
          induction Z with
          | nil => intro h; simp at h
          | cons l Z ihZ =>
            intro h
            simp only [List.map_cons, List.foldr_cons, Finset.mem_union, propVars_litToProp,
              Finset.mem_singleton] at h
            simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
            rcases h with rfl | h
            · exact Or.inl rfl
            · exact Or.inr (ihZ h)
        exact hτ w (hmem_aux Y hw))
      hval hsat
    have hPfxEq : pfx.addExist v (indExtDepSet pfx α Y) hvU hvE (indExtDepSet_subset_univ pfx α Y) =
        pfx.addExist v (Yvars.biUnion pfx.depSet \ (α.map Prod.fst).toFinset) hvU hvE
          (Finset.sdiff_subset.trans (Finset.biUnion_subset.2 fun y _ => pfx.depSet_subset_univ y))
            := by
      congr 1
    rw [hPfxEq]
    refine ⟨σ', hval', fun y hy γ => (hagree' y (hext0.2.1 hy) γ).trans (hagree y hy γ),
      fun γ M hM => ?_⟩
    rcases List.mem_cons.1 hM with rfl | hM'
    · simp only [indExtAndFormula, Proposition.eval_imp_bool, eval_propIff,
        Proposition.eval_atom_bool, eval_propConj, List.all_map, Function.comp_def,
        eval_litToProp]
      cases hα : α.all (fun l => Literal.eval (evalAssign _ γ σ') l)
      · simp
      · simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
        set pfx' := pfx.addExist v (Yvars.biUnion pfx.depSet \ (α.map Prod.fst).toFinset)
          hvU hvE (Finset.sdiff_subset.trans (Finset.biUnion_subset.2 fun y _ =>
            pfx.depSet_subset_univ y))
        have hα_holds : ∀ l ∈ α, γ l.1 = l.2 := fun l hl => by
          have h1 := List.all_eq_true.1 hα l hl
          have hnotE : l.1 ∉ pfx'.existVars := by
            have hU := hαU l hl
            simp only [pfx', DQBFPrefix.addExist, Finset.mem_insert, not_or]
            exact ⟨fun h => hvU (h ▸ hU), Finset.disjoint_left.1 pfx.disjoint hU⟩
          rw [← eval_litToProp] at h1
          rcases l with ⟨u, b⟩
          have hu : evalAssign pfx' γ σ' u = γ u := by
            unfold evalAssign; split_ifs with hE
            · exact absurd hE hnotE
            · rfl
          cases b
          · rw [litToProp_false] at h1
            simp only [eval_neg, Proposition.eval_atom_bool, hu, Bool.not_eq_true'] at h1
            exact h1
          · rw [litToProp_true] at h1
            simp only [Proposition.eval_atom_bool, hu] at h1
            exact h1
        have hvE' : v ∈ pfx'.existVars := Finset.mem_insert_self v _
        have := hdef' γ hα_holds
        simpa [evalAssign, hvE', eval_propConj, List.all_map, Function.comp_def,
          eval_litToProp] using this
    · exact hsat' γ M hM'
  | @indExtOr pfx lines steps α v Y hprev hvU hvE hφv hlv hαU hY ih =>
    obtain ⟨σ, hval, hagree, hsat⟩ := ih
    have hext0 := hprev.prefix_extends
    let Yvars : Finset V := (Y.map Prod.fst).toFinset
    have hYvars : ∀ y ∈ Yvars, y ∈ pfx.allVars := fun y hy => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
      exact hY l hl
    have hD_eq : indExtDepSet pfx α Y = Yvars.biUnion pfx.depSet \ (α.map Prod.fst).toFinset := by
      ext u
      simp only [indExtDepSet, Finset.mem_sdiff, DQBFPrefix.mem_litListDeps, Finset.mem_biUnion,
        Yvars, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨⟨l, hl, hu⟩, hna⟩
        exact ⟨⟨l.1, ⟨l, hl, rfl⟩, hu⟩, hna⟩
      · rintro ⟨⟨y, ⟨l, hl, rfl⟩, hu⟩, hna⟩
        exact ⟨⟨l, hl, hu⟩, hna⟩
    have hφall : ∀ M ∈ lines ++ φ, v ∉ propVars M := fun M hM => by
      rcases List.mem_append.1 hM with h | h
      · exact hlv M h
      · exact hφv M h
    obtain ⟨σ', hval', hagree', hsat', hdef'⟩ := lem_IndExt_skolem hvU hvE hYvars hφall
      (fun τ => (propDisj (Y.map litToProp)).eval τ)
      (fun τ₁ τ₂ hτ => prop_eval_congr fun w hw => by
        rw [propVars_propDisj] at hw
        have hmem_aux : ∀ Z : List (Literal V),
            w ∈ List.foldr (fun A s => propVars A ∪ s) ∅ (Z.map litToProp) →
            w ∈ (Z.map Prod.fst).toFinset := by
          intro Z
          induction Z with
          | nil => intro h; simp at h
          | cons l Z ihZ =>
            intro h
            simp only [List.map_cons, List.foldr_cons, Finset.mem_union, propVars_litToProp,
              Finset.mem_singleton] at h
            simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert]
            rcases h with rfl | h
            · exact Or.inl rfl
            · exact Or.inr (ihZ h)
        exact hτ w (hmem_aux Y hw))
      hval hsat
    have hPfxEq : pfx.addExist v (indExtDepSet pfx α Y) hvU hvE (indExtDepSet_subset_univ pfx α Y) =
        pfx.addExist v (Yvars.biUnion pfx.depSet \ (α.map Prod.fst).toFinset) hvU hvE
          (Finset.sdiff_subset.trans (Finset.biUnion_subset.2 fun y _ => pfx.depSet_subset_univ y))
            := by
      congr 1
    rw [hPfxEq]
    refine ⟨σ', hval', fun y hy γ => (hagree' y (hext0.2.1 hy) γ).trans (hagree y hy γ),
      fun γ M hM => ?_⟩
    rcases List.mem_cons.1 hM with rfl | hM'
    · simp only [indExtOrFormula, Proposition.eval_imp_bool, eval_propIff,
        Proposition.eval_atom_bool, eval_propConj, eval_propDisj, List.all_map, List.any_map,
        Function.comp_def, eval_litToProp]
      cases hα : α.all (fun l => Literal.eval (evalAssign _ γ σ') l)
      · simp
      · simp only [Bool.not_true, Bool.false_or, beq_iff_eq]
        set pfx' := pfx.addExist v (Yvars.biUnion pfx.depSet \ (α.map Prod.fst).toFinset)
          hvU hvE (Finset.sdiff_subset.trans (Finset.biUnion_subset.2 fun y _ =>
            pfx.depSet_subset_univ y))
        have hα_holds : ∀ l ∈ α, γ l.1 = l.2 := fun l hl => by
          have h1 := List.all_eq_true.1 hα l hl
          have hnotE : l.1 ∉ pfx'.existVars := by
            have hU := hαU l hl
            simp only [pfx', DQBFPrefix.addExist, Finset.mem_insert, not_or]
            exact ⟨fun h => hvU (h ▸ hU), Finset.disjoint_left.1 pfx.disjoint hU⟩
          rw [← eval_litToProp] at h1
          rcases l with ⟨u, b⟩
          have hu : evalAssign pfx' γ σ' u = γ u := by
            unfold evalAssign; split_ifs with hE
            · exact absurd hE hnotE
            · rfl
          cases b
          · rw [litToProp_false] at h1
            simp only [eval_neg, Proposition.eval_atom_bool, hu, Bool.not_eq_true'] at h1
            exact h1
          · rw [litToProp_true] at h1
            simp only [Proposition.eval_atom_bool, hu] at h1
            exact h1
        have hvE' : v ∈ pfx'.existVars := Finset.mem_insert_self v _
        have := hdef' γ hα_holds
        simpa [evalAssign, hvE', eval_propDisj, List.any_map, Function.comp_def,
          eval_litToProp] using this
    · exact hsat' γ M hM'
  | @forallRed pfx lines steps L u b _ hL huU hnodep ih =>
    obtain ⟨σ, hval, hagree, hsat⟩ := ih
    have huE : u ∉ pfx.existVars := Finset.disjoint_left.1 pfx.disjoint huU
    refine ⟨σ, hval, hagree, fun α M hM => ?_⟩
    rcases List.mem_cons.1 hM with rfl | hM'
    · rw [eval_propSubstVar_bool]
      have hsatL := hsat (Function.update α u b) L (List.mem_append_left _ hL)
      rw [← hsatL]
      refine prop_eval_congr fun v hv => ?_
      by_cases hvu : v = u
      · subst hvu; simp [evalAssign, huE]
      · simp only [Function.update_of_ne hvu, evalAssign]
        split_ifs with hvE
        · exact hval v hvE α (Function.update α u b) fun w hw => by
            have hwu : w ≠ u := fun h => hnodep v hv hvE (h ▸ hw)
            simp [Function.update_of_ne hwu]
        · simp
    · exact hsat α M hM'

/-- **Theorem 2 (`mainlncs.tex:863`)**: `IndExtFrege + ∀red` is a sound refutational proof system.
If an S-form DQBF `(Π₀, φ)` is true, every derived line preserves truth of the extended DQBF, so
`⊥` can never be derived. -/
theorem indExtFrege_sound [DecidableEq V] {pfx0 : DQBFPrefix V} {φ : List (Proposition V)}
    (href : IndExtFregeRefutes pfx0 φ) : ¬ DQBFTrueLines pfx0 φ := by
  rintro ⟨σ₀, hval₀, hsat₀⟩
  obtain ⟨pfx, lines, steps, hproof, hbot⟩ := href
  obtain ⟨σ', _, _, hsat'⟩ := indExtFrege_preserves_skolem hproof hval₀ hsat₀
  have := hsat' (fun _ => false) .falsum (List.mem_append_left _ hbot)
  simp at this

end Papers.arxiv_2505_20069
