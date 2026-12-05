module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hagit Attiya, Constantin Enea, Enrique
   Román-Calvo, "Arbitration-Free Consistency is Available (and Vice Versa)", arXiv:2510.21304,
   https://arxiv.org/abs/2510.21304. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21304.Visibility

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Basic
import Mathlib.Tactic.Push

/-!
# Suffixes, Subsumption, and Consistency Models

This module formalizes visibility-formula suffixes, subsumption, finiteness of fixed-length simple
formulas, consistency models, visibility contexts `ctxt_x(e, [ξ, CMod])`, strength ordering
`CMod₁ ≼ CMod₂`, concrete consistency models (`RVC`, `CC`, `PC`, `SC`, `BS k`), simple-formula
unfolding, Lemma 6.4, and causal-suffix closure (Definition 7.2) from Attiya, Enea, and
Román-Calvo, *Arbitration-Free Consistency is Available (and Vice Versa)* (`arXiv:2510.21304`).

## Main definitions

- `VisibilityFormula.suffix`, `VisibilityFormula.Subsumes`,
  `VisibilityFormula.arFreeSuffixIndices`, `VisibilityFormula.numArFreeSuffixes`.
- `ConsistencyModel`, `ConsistencyModel.ctxtSet`, `ConsistencyModel.ctxt`,
  `ConsistencyModel.WeakerThan`, `ConsistencyModel.IncludesRVC`.
- `ConsistencyModel.RVC`, `ConsistencyModel.CC`, `ConsistencyModel.PC`, `ConsistencyModel.SC`,
  `ConsistencyModel.BS`.
- `ConsistencyModel.unfoldAll`, `ConsistencyModel.CausalSuffixClosed`.

## Main results

- `VisibilityFormula.suffix_holds_of_holdsAt`, `VisibilityFormula.holds_of_subsumes`,
  `VisibilityFormula.finite_simple_of_len`.
- `ConsistencyModel.weakerThan_cc_of_all_arFree`: Lemma 6.4 (every arbitration-free consistency
  model is weaker than `CC`).
- `ConsistencyModel.ctxtSet_unfoldAll`: unfolding all formulas preserves visibility contexts.
- `ConsistencyModel.causalSuffixClosed_of_basic`: every basic consistency model is causal-suffix
  closed.
-/

public section

namespace Papers.arxiv_2510_21304

universe u₁ u₂ u₃ u₄ u₅

namespace VisibilityFormula

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- For a simple visibility formula `v` that is not arbitration-free, the largest 1-based index
`d_v ∈ {1, ..., v.len}` such that step `d_v - 1` is `BaseRel.ar`. -/
noncomputable def lastArIdx (v : VisibilityFormula) (hv : v.IsSimple)
    (har : ¬ v.IsArbitrationFree) : ℕ :=
  let S : Finset (Fin v.rels.length) :=
    Finset.univ.filter (fun i ↦ v.rels[i] = RelExpr.base BaseRel.ar)
  have hS : S.Nonempty := by
    rw [isArbitrationFree_iff] at har
    push Not at har
    obtain ⟨i, hi⟩ := har
    obtain ⟨b, hb⟩ := isSimple_iff.mp hv i
    rw [hb, RelExpr.usesAr_base] at hi
    subst hi
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb⟩⟩
  (S.max' hS).val + 1

/-- `1 ≤ v.lastArIdx hv har`. -/
theorem lastArIdx_pos {v : VisibilityFormula} (hv : v.IsSimple) (har : ¬ v.IsArbitrationFree) :
    1 ≤ v.lastArIdx hv har :=
  Nat.succ_pos _

/-- `v.lastArIdx hv har ≤ v.rels.length`. -/
theorem lastArIdx_le {v : VisibilityFormula} (hv : v.IsSimple) (har : ¬ v.IsArbitrationFree) :
    v.lastArIdx hv har ≤ v.rels.length := by
  unfold lastArIdx
  exact Fin.isLt (Finset.max' _ _)

/-- Step `d_v - 1` of a simple non-arbitration-free formula is `BaseRel.ar`. -/
theorem lastArIdx_rel {v : VisibilityFormula} (hv : v.IsSimple) (har : ¬ v.IsArbitrationFree) :
    v.rels[v.lastArIdx hv har - 1]'(by
      have h1 := lastArIdx_pos hv har
      have h2 := lastArIdx_le hv har
      omega) = RelExpr.base BaseRel.ar := by
  unfold lastArIdx
  dsimp only
  have hm := Finset.max'_mem
    (Finset.univ.filter (fun i : Fin v.rels.length ↦ v.rels[i] = RelExpr.base BaseRel.ar))
    (by
      rw [isArbitrationFree_iff] at har
      push Not at har
      obtain ⟨i, hi⟩ := har
      obtain ⟨b, hb⟩ := isSimple_iff.mp hv i
      rw [hb, RelExpr.usesAr_base] at hi
      subst hi
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb⟩⟩)
  simpa using (Finset.mem_filter.mp hm).2

/-- Every step at index `j ≥ d_v` is not `BaseRel.ar`. -/
theorem lastArIdx_max {v : VisibilityFormula} (hv : v.IsSimple) (har : ¬ v.IsArbitrationFree)
    (j : Fin v.rels.length) (hj : v.lastArIdx hv har ≤ j.val) :
    v.rels[j] ≠ RelExpr.base BaseRel.ar := by
  intro heq
  unfold lastArIdx at hj
  dsimp only at hj
  have hle : j ≤ (Finset.univ.filter
      (fun i : Fin v.rels.length ↦ v.rels[i] = RelExpr.base BaseRel.ar)).max' _ :=
    Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
  have hle' : j.val ≤ ((Finset.univ.filter
      (fun i : Fin v.rels.length ↦ v.rels[i] = RelExpr.base BaseRel.ar)).max' _).val := hle
  omega

/-- Helper embedding lifting suffix indices into the full formula index range. -/
private def suffixLift (v : VisibilityFormula) (j : Fin (v.rels.length + 1))
    (hj : j.val < v.rels.length) (t : Fin ((v.rels.drop j.val).length + 1)) :
    Fin (v.rels.length + 1) :=
  ⟨j.val + t.val, by
    have ht := t.isLt
    have hd : (v.rels.drop j.val).length = v.rels.length - j.val := List.length_drop
    omega⟩

/-- Suffix of a simple visibility formula `v` starting at an index `j ∈ v.xConflict` with
`j.val < v.rels.length`. -/
def suffix (v : VisibilityFormula) (j : Fin (v.rels.length + 1)) (hj : j.val < v.rels.length)
    (hjx : j ∈ v.xConflict) : VisibilityFormula where
  rels := v.rels.drop j.val
  rels_ne_nil := by
    intro hnil
    have hlen : (v.rels.drop j.val).length = 0 := by rw [hnil]; rfl
    rw [List.length_drop] at hlen
    omega
  step_strict := by
    intro i
    have hlen : (v.rels.drop j.val).length = v.rels.length - j.val := List.length_drop
    have hij : j.val + i.val < v.rels.length := by omega
    change [] ∉ ((v.rels.drop j.val)[i.val]'i.isLt).words
    rw [List.getElem_drop]
    exact v.step_strict ⟨j.val + i.val, hij⟩
  xConflict := Finset.univ.filter (fun t ↦ suffixLift v j hj t ∈ v.xConflict)
  zero_mem_xConflict := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ?_⟩
    have h0 : suffixLift v j hj 0 = j := Fin.ext (Nat.add_zero j.val)
    rw [h0]
    exact hjx
  anyConflicts := v.anyConflicts.image (fun E ↦
    Finset.univ.filter (fun t ↦ suffixLift v j hj t ∈ E))

/-- The length of `v.suffix j hj hjx` is `v.rels.length - j.val`. -/
theorem suffix_len (v : VisibilityFormula) (j : Fin (v.rels.length + 1))
    (hj : j.val < v.rels.length) (hjx : j ∈ v.xConflict) :
    (v.suffix j hj hjx).rels.length = v.rels.length - j.val := by
  simp [suffix]

/-- Suffix of a simple visibility formula is simple. -/
theorem suffix_isSimple {v : VisibilityFormula} (hv : v.IsSimple)
    (j : Fin (v.rels.length + 1)) (hj : j.val < v.rels.length) (hjx : j ∈ v.xConflict) :
    (v.suffix j hj hjx).IsSimple := by
  rw [isSimple_iff] at hv ⊢
  intro t
  have hlen : (v.suffix j hj hjx).rels.length = v.rels.length - j.val := suffix_len v j hj hjx
  have hij : j.val + t.val < v.rels.length := by omega
  have hget : (v.suffix j hj hjx).rels[t] = v.rels[j.val + t.val]'hij := List.getElem_drop
  rw [hget]
  exact hv ⟨j.val + t.val, hij⟩

/-- If `v.holdsAt ξ x f`, then `(v.suffix j hj hjx).holds ξ x (f j) (f (Fin.last _))`. -/
theorem suffix_holds_of_holdsAt {v : VisibilityFormula}
    {ξ : AbstractExecution Id Rep Op Obj Val} {x : Obj}
    {f : Fin (v.rels.length + 1) → Event Id Rep Op Obj Val} (hf : v.holdsAt ξ x f)
    {j : Fin (v.rels.length + 1)} (hj : j.val < v.rels.length) (hjx : j ∈ v.xConflict) :
    (v.suffix j hj hjx).holds ξ x (f j) (f (Fin.last v.rels.length)) := by
  rw [holdsAt_iff] at hf
  rw [holds_iff]
  let g : Fin ((v.suffix j hj hjx).rels.length + 1) → Event Id Rep Op Obj Val :=
    fun t ↦ f (suffixLift v j hj t)
  refine ⟨g, ?_, ?_, ?_⟩
  · simp [g, suffixLift]
  · simp only [g, suffixLift, Fin.val_last]
    congr 1; ext; simp [suffix_len]; omega
  · rw [holdsAt_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro t
      have hlt : j.val + t.val < v.rels.length := by have := suffix_len v j hj hjx; omega
      have hget : (v.suffix j hj hjx).rels[t] = v.rels[j.val + t.val]'hlt := List.getElem_drop
      rw [hget]
      have hstep := hf.1 ⟨j.val + t.val, hlt⟩
      have h1 : (⟨j.val + t.val, hlt⟩ : Fin v.rels.length).castSucc =
          suffixLift v j hj t.castSucc := by
        ext; simp [suffixLift]
      have h2 : (⟨j.val + t.val, hlt⟩ : Fin v.rels.length).succ =
          suffixLift v j hj t.succ := by
        ext; simp [suffixLift]; omega
      rw [h1, h2] at hstep
      exact hstep
    · intro t ht
      let t' : Fin ((v.rels.drop j.val).length + 1) := t
      have ht' : t' ∈ Finset.univ.filter (fun u ↦ suffixLift v j hj u ∈ v.xConflict) := ht
      exact hf.2.1 _ (Finset.mem_filter.mp ht').2
    · intro E' hE'
      let E'' : Finset (Fin ((v.rels.drop j.val).length + 1)) := E'
      have hE'' : E'' ∈ v.anyConflicts.image (fun E ↦
          Finset.univ.filter (fun t ↦ suffixLift v j hj t ∈ E)) := hE'
      obtain ⟨E, hE, hEq⟩ := Finset.mem_image.mp hE''
      obtain ⟨y, hy⟩ := hf.2.2 E hE
      refine ⟨y, fun t ht ↦ ?_⟩
      let t' : Fin ((v.rels.drop j.val).length + 1) := t
      have ht' : t' ∈ Finset.univ.filter (fun u ↦ suffixLift v j hj u ∈ E) := hEq ▸ ht
      exact hy _ (Finset.mem_filter.mp ht').2

/-- Subsumption between simple visibility formulas of the same length (Definition 7.2):
`v'` subsumes `u` when every step relation of `v'` is at least as strong as `u`'s,
`v'.xConflict ⊆ u.xConflict`, and every conflict set of `v'` is contained in a conflict set of
`u` (or `u.xConflict`). -/
def Subsumes (v' u : VisibilityFormula) : Prop :=
  ∃ (hv' : v'.IsSimple) (hu : u.IsSimple) (hlen : v'.rels.length = u.rels.length),
    (∀ i : Fin v'.rels.length,
      (u.baseRelAt hu ⟨i.val, hlen ▸ i.isLt⟩).Le (v'.baseRelAt hv' i)) ∧
    (∀ i ∈ v'.xConflict, ⟨i.val, by omega⟩ ∈ u.xConflict) ∧
    (∀ E' ∈ v'.anyConflicts,
      (∃ E ∈ u.anyConflicts, ∀ i ∈ E', ⟨i.val, by omega⟩ ∈ E) ∨
      (∀ i ∈ E', ⟨i.val, by omega⟩ ∈ u.xConflict))

/-- Subsumed formulas have equal lengths. -/
theorem Subsumes.length_eq {v' u : VisibilityFormula} (hsub : v'.Subsumes u) :
    v'.rels.length = u.rels.length := by
  obtain ⟨_, _, hlen, _, _, _⟩ := hsub
  exact hlen

/-- If `v'.Subsumes u`, then `u.holds ξ x e₀ eₙ → v'.holds ξ x e₀ eₙ`. -/
theorem holds_of_subsumes {v' u : VisibilityFormula} (hsub : v'.Subsumes u)
    {ξ : AbstractExecution Id Rep Op Obj Val} {x : Obj} {e₀ eₙ : Event Id Rep Op Obj Val}
    (h : u.holds ξ x e₀ eₙ) : v'.holds ξ x e₀ eₙ := by
  obtain ⟨hv', hu, hlen, hrel, hxC, hanyC⟩ := hsub
  rw [holds_iff] at h ⊢
  obtain ⟨f, rfl, rfl, hfAt⟩ := h
  rw [holdsAt_iff] at hfAt
  obtain ⟨hsteps, hfx, hfany⟩ := hfAt
  let g : Fin (v'.rels.length + 1) → Event Id Rep Op Obj Val :=
    fun i ↦ f ⟨i.val, by omega⟩
  refine ⟨g, rfl, by simp [g, Fin.last, hlen], ?_⟩
  rw [holdsAt_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [rels_eq_baseRelAt hv' i, RelExpr.eval_base]
    have hs := hsteps ⟨i.val, hlen ▸ i.isLt⟩
    rw [rels_eq_baseRelAt hu ⟨i.val, hlen ▸ i.isLt⟩, RelExpr.eval_base] at hs
    exact BaseRel.eval_mono (hrel i) hs
  · intro i hi
    exact hfx _ (hxC i hi)
  · intro E' hE'
    rcases hanyC E' hE' with ⟨E, hE, hsubE⟩ | hsubX
    · obtain ⟨y, hy⟩ := hfany E hE
      exact ⟨y, fun i hi ↦ hy _ (hsubE i hi)⟩
    · exact ⟨x, fun i hi ↦ hfx _ (hsubX i hi)⟩

/-- Set of indices `j ∈ v.xConflict` giving arbitration-free suffixes of `v`
(`d_v ≤ j < len(v)`). -/
noncomputable def arFreeSuffixIndices (v : VisibilityFormula) (hv : v.IsSimple)
    (har : ¬ v.IsArbitrationFree) : Finset (Fin (v.rels.length + 1)) :=
  v.xConflict.filter (fun j ↦ v.lastArIdx hv har ≤ j.val ∧ j.val < v.rels.length)

/-- Characterization of membership in `arFreeSuffixIndices`. -/
theorem mem_arFreeSuffixIndices_iff {v : VisibilityFormula} {hv : v.IsSimple}
    {har : ¬ v.IsArbitrationFree} {j : Fin (v.rels.length + 1)} :
    j ∈ v.arFreeSuffixIndices hv har ↔
      j ∈ v.xConflict ∧ v.lastArIdx hv har ≤ j.val ∧ j.val < v.rels.length := by
  simp [arFreeSuffixIndices]

/-- Number of arbitration-free suffixes of a simple non-arbitration-free visibility formula `v`. -/
noncomputable def numArFreeSuffixes (v : VisibilityFormula) (hv : v.IsSimple)
    (har : ¬ v.IsArbitrationFree) : ℕ :=
  (v.arFreeSuffixIndices hv har).card

/-- `numArFreeSuffixes` equals the cardinality of `arFreeSuffixIndices`. -/
theorem numArFreeSuffixes_eq_card (v : VisibilityFormula) (hv : v.IsSimple)
    (har : ¬ v.IsArbitrationFree) :
    v.numArFreeSuffixes hv har = (v.arFreeSuffixIndices hv har).card := by rfl

/-- The set of simple visibility formulas of a fixed length `n` is finite. -/
theorem finite_simple_of_len (n : ℕ) :
    { v : VisibilityFormula | v.IsSimple ∧ v.rels.length = n }.Finite := by
  let enc : { v : VisibilityFormula // v.IsSimple ∧ v.rels.length = n } →
      (Fin n → BaseRel) × Finset (Fin (n + 1)) × Finset (Finset (Fin (n + 1))) :=
    fun ⟨v, hv, hlen⟩ ↦
      let emb : Fin (v.rels.length + 1) ↪ Fin (n + 1) :=
        (Fin.castOrderIso (by omega)).toEquiv.toEmbedding
      (fun i ↦ v.baseRelAt hv ⟨i.val, hlen.symm ▸ i.isLt⟩,
       v.xConflict.map emb,
       v.anyConflicts.map (Finset.mapEmbedding emb).toEmbedding)
  have hinj : Function.Injective enc := by
    rintro ⟨v₁, hv₁, hlen₁⟩ ⟨v₂, hv₂, hlen₂⟩ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun p ↦ p.2.1) heq
    have h3 := congrArg (fun p ↦ p.2.2) heq
    have hrels : v₁.rels = v₂.rels := by
      apply List.ext_getElem (hlen₁.trans hlen₂.symm)
      intro i hi₁ hi₂
      have hfi := congrFun h1 ⟨i, hlen₁ ▸ hi₁⟩
      have hr₁ : v₁.rels[i]'hi₁ = RelExpr.base (v₁.baseRelAt hv₁ ⟨i, hi₁⟩) :=
        VisibilityFormula.rels_eq_baseRelAt hv₁ ⟨i, hi₁⟩
      have hr₂ : v₂.rels[i]'hi₂ = RelExpr.base (v₂.baseRelAt hv₂ ⟨i, hi₂⟩) :=
        VisibilityFormula.rels_eq_baseRelAt hv₂ ⟨i, hi₂⟩
      rw [hr₁, hr₂]
      exact congrArg RelExpr.base hfi
    apply Subtype.ext
    dsimp only
    rcases v₁ with ⟨r₁, hne₁, hs₁, x₁, h0₁, a₁⟩
    rcases v₂ with ⟨r₂, hne₂, hs₂, x₂, h0₂, a₂⟩
    dsimp only at hrels h2 h3 hlen₁ hlen₂
    subst hrels
    congr 1
    · ext j
      have hj := Finset.ext_iff.mp h2 ⟨j.val, by omega⟩
      simpa [enc] using hj
    · ext S
      have hS := Finset.ext_iff.mp h3
        (S.map (Fin.castOrderIso (by omega)).toEquiv.toEmbedding)
      simpa [enc] using hS
  exact Set.finite_coe_iff.mp (Finite.of_injective enc hinj)

end VisibilityFormula

/-- A consistency model `CMod` is a set of visibility formulas (Sections 4.1 & 7.1). -/
abbrev ConsistencyModel := Set VisibilityFormula

namespace ConsistencyModel

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- The visibility context set `ctxt_x(e, [ξ, CMod])`: `Event.init` (for every non-initial event
`e ∈ ξ.events`) together with all events `w ∈ ξ.events` linked to `e` on object `x` by some
visibility formula `v ∈ CMod`. -/
def ctxtSet (C : ConsistencyModel) (ξ : AbstractExecution Id Rep Op Obj Val)
    (x : Obj) (e : Event Id Rep Op Obj Val) : Set (Event Id Rep Op Obj Val) :=
  { w ∈ ξ.events | (w = Event.init ∧ e ∈ ξ.events ∧ e ≠ Event.init) ∨ ∃ v ∈ C, v.holds ξ x w e }

/-- Characterization of membership in `ctxtSet`. -/
theorem mem_ctxtSet_iff {C : ConsistencyModel} {ξ : AbstractExecution Id Rep Op Obj Val}
    {x : Obj} {w e : Event Id Rep Op Obj Val} :
    w ∈ ctxtSet C ξ x e ↔
      w ∈ ξ.events ∧
      ((w = Event.init ∧ e ∈ ξ.events ∧ e ≠ Event.init) ∨ ∃ v ∈ C, v.holds ξ x w e) := by rfl

/-- `Event.init` belongs to `ctxtSet C ξ x e` for every non-initial `e ∈ ξ.events` and every `C`. -/
theorem init_mem_ctxtSet (C : ConsistencyModel) {ξ : AbstractExecution Id Rep Op Obj Val}
    (x : Obj) {e : Event Id Rep Op Obj Val} (he : e ∈ ξ.events) (hne : e ≠ Event.init) :
    Event.init ∈ ctxtSet C ξ x e :=
  ⟨ξ.init_mem, Or.inl ⟨rfl, he, hne⟩⟩

/-- The context structure `ctxt_x(e, [ξ, CMod])` induced by `C` on `ξ` at `(x, e)`. -/
def ctxt (C : ConsistencyModel) (ξ : AbstractExecution Id Rep Op Obj Val)
    (x : Obj) (e : Event Id Rep Op Obj Val) : Context Id Rep Op Obj Val :=
  ξ.toContext (ctxtSet C ξ x e) (fun _ h ↦ h.1)

/-- The event set of `ctxt C ξ x e` is `ctxtSet C ξ x e`. -/
@[simp]
theorem ctxt_events (C : ConsistencyModel) (ξ : AbstractExecution Id Rep Op Obj Val)
    (x : Obj) (e : Event Id Rep Op Obj Val) :
    (ctxt C ξ x e).events = ctxtSet C ξ x e :=
  ξ.toContext_events _ _

/-- The `rbTrans` relation of `ctxt C ξ x e` is `Relation.TransGen ξ.rb`. -/
@[simp]
theorem ctxt_rbTrans (C : ConsistencyModel) (ξ : AbstractExecution Id Rep Op Obj Val)
    (x : Obj) (e : Event Id Rep Op Obj Val) :
    (ctxt C ξ x e).rbTrans = Relation.TransGen ξ.rb :=
  ξ.toContext_rbTrans _ _

/-- The `ar` relation of `ctxt C ξ x e` is `ξ.ar`. -/
@[simp]
theorem ctxt_ar (C : ConsistencyModel) (ξ : AbstractExecution Id Rep Op Obj Val)
    (x : Obj) (e : Event Id Rep Op Obj Val) :
    (ctxt C ξ x e).ar = ξ.ar :=
  ξ.toContext_ar _ _

/-- Contexts with equal underlying `ctxtSet` are equal. -/
theorem ctxt_eq_of_ctxtSet_eq {C₁ C₂ : ConsistencyModel}
    {ξ : AbstractExecution Id Rep Op Obj Val} {x : Obj} {e : Event Id Rep Op Obj Val}
    (h : ctxtSet C₁ ξ x e = ctxtSet C₂ ξ x e) :
    ctxt C₁ ξ x e = ctxt C₂ ξ x e := by
  ext a
  · rw [ctxt_events, ctxt_events, h]
  · rw [ctxt_rbTrans, ctxt_rbTrans]
  · rw [ctxt_ar, ctxt_ar]

/-- Strength ordering between consistency models (`C₁ ≼ C₂`): `C₁` is weaker than `C₂` iff for
every abstract execution, event, and object, `ctxt_x(e, [ξ, C₁]) ⊆ ctxt_x(e, [ξ, C₂])`. -/
def WeakerThan (C₁ C₂ : ConsistencyModel) : Prop :=
  ∀ {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}
    (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj) (e : Event Id Rep Op Obj Val),
    ctxtSet C₁ ξ x e ⊆ ctxtSet C₂ ξ x e

/-- Unfold `WeakerThan` at an execution, object, and event. -/
theorem WeakerThan.subset {C₁ C₂ : ConsistencyModel}
    (h : WeakerThan.{u₁, u₂, u₃, u₄, u₅} C₁ C₂)
    (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj) (e : Event Id Rep Op Obj Val) :
    ctxtSet C₁ ξ x e ⊆ ctxtSet C₂ ξ x e := h ξ x e

/-- Reflexivity of `WeakerThan`. -/
theorem weakerThan_refl (C : ConsistencyModel) : WeakerThan.{u₁, u₂, u₃, u₄, u₅} C C :=
  fun _ _ _ _ h ↦ h

/-- Transitivity of `WeakerThan`. -/
theorem weakerThan_trans {C₁ C₂ C₃ : ConsistencyModel}
    (h₁₂ : WeakerThan.{u₁, u₂, u₃, u₄, u₅} C₁ C₂)
    (h₂₃ : WeakerThan.{u₁, u₂, u₃, u₄, u₅} C₂ C₃) :
    WeakerThan.{u₁, u₂, u₃, u₄, u₅} C₁ C₃ :=
  fun ξ x e ↦ (h₁₂ ξ x e).trans (h₂₃ ξ x e)

/-- Dot-notation transitivity of `WeakerThan`. -/
theorem WeakerThan.trans {C₁ C₂ C₃ : ConsistencyModel}
    (h₁₂ : WeakerThan.{u₁, u₂, u₃, u₄, u₅} C₁ C₂)
    (h₂₃ : WeakerThan.{u₁, u₂, u₃, u₄, u₅} C₂ C₃) :
    WeakerThan.{u₁, u₂, u₃, u₄, u₅} C₁ C₃ :=
  weakerThan_trans h₁₂ h₂₃

/-- Subset inclusion of formula sets implies `WeakerThan`. -/
theorem weakerThan_of_subset {C₁ C₂ : ConsistencyModel} (h : C₁ ⊆ C₂) :
    WeakerThan.{u₁, u₂, u₃, u₄, u₅} C₁ C₂ := by
  rintro _ _ _ _ _ ξ x e w ⟨he, hinit | ⟨v, hv, hholds⟩⟩
  · exact ⟨he, Or.inl hinit⟩
  · exact ⟨he, Or.inr ⟨v, h hv, hholds⟩⟩

/-- The single visibility formula for Return-Value Consistency (`RVC`): `so ∪ wr` (Figure 4a). -/
def rvcFormula : VisibilityFormula :=
  VisibilityFormula.basicSingle (RelExpr.union (.base .so) (.base .wr))
    (RelExpr.nil_not_mem_words_union (RelExpr.nil_not_mem_words_base _)
      (RelExpr.nil_not_mem_words_base _))

/-- Return-Value Consistency (`RVC`, Figure 4a): the weakest consistency model in the framework. -/
def RVC : ConsistencyModel := {rvcFormula}

/-- The single visibility formula for Causal Consistency (`CC`): `rb⁺` (Figure 4b). -/
def ccFormula : VisibilityFormula :=
  VisibilityFormula.basicSingle (RelExpr.trans (.base .rb))
    (RelExpr.nil_not_mem_words_trans (RelExpr.nil_not_mem_words_base _))

/-- Causal Consistency (`CC`, Figure 4b). -/
def CC : ConsistencyModel := {ccFormula}

/-- The single visibility formula for Prefix Consistency (`PC`): `ar* ; (so ∪ wr)` (Figure 4c). -/
def pcFormula : VisibilityFormula :=
  VisibilityFormula.basicSingle
    (RelExpr.comp (RelExpr.reflTrans (.base .ar)) (RelExpr.union (.base .so) (.base .wr)))
    (RelExpr.nil_not_mem_words_comp_right _
      (RelExpr.nil_not_mem_words_union (RelExpr.nil_not_mem_words_base _)
        (RelExpr.nil_not_mem_words_base _)))

/-- Prefix Consistency (`PC`, Figure 4c). -/
def PC : ConsistencyModel := {pcFormula}

/-- The single visibility formula for Sequential Consistency (`SC`, Figure 4d): `ar`. -/
def scFormula : VisibilityFormula :=
  VisibilityFormula.basicSingle (.base .ar) (RelExpr.nil_not_mem_words_base _)

/-- Sequential Consistency (`SC`, Figure 4d). -/
def SC : ConsistencyModel := {scFormula}

/-- `k`-Bounded Staleness visibility formula (`k ≥ 1`, Section 2 & 7.1): `k` consecutive `ar`
steps with all `k` source events writing `x`. -/
def bsFormula (k : ℕ) (hk : 0 < k) : VisibilityFormula :=
  VisibilityFormula.ofBaseRels (List.replicate k BaseRel.ar)
    (by simp [List.replicate_eq_nil_iff]; omega)
    (Finset.univ.filter (fun i : Fin ((List.replicate k BaseRel.ar).length + 1) ↦ i.val < k))
    (by simp [hk])
    ∅

/-- `k`-Bounded Staleness (`BS k`, Section 2 & 7.1): `RVC` plus `bsFormula k`. -/
def BS (k : ℕ) (hk : 0 < k) : ConsistencyModel := RVC ∪ {bsFormula k hk}

/-- A consistency model includes `RVC` when `RVC ≼ C`. -/
def IncludesRVC (C : ConsistencyModel) : Prop :=
  WeakerThan.{u₁, u₂, u₃, u₄, u₅} RVC C

/-- Characterization of `IncludesRVC`. -/
theorem includesRVC_iff {C : ConsistencyModel} :
    IncludesRVC.{u₁, u₂, u₃, u₄, u₅} C ↔ WeakerThan.{u₁, u₂, u₃, u₄, u₅} RVC C := by rfl

/-- Unfold `IncludesRVC` at an execution, object, and event. -/
theorem IncludesRVC.subset {C : ConsistencyModel}
    (h : IncludesRVC.{u₁, u₂, u₃, u₄, u₅} C)
    (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj) (e : Event Id Rep Op Obj Val) :
    ctxtSet RVC ξ x e ⊆ ctxtSet C ξ x e := h ξ x e

/-- Membership in `RVC`. -/
theorem mem_RVC_iff {v : VisibilityFormula} : v ∈ RVC ↔ v = rvcFormula := by rfl

/-- Membership in `CC`. -/
theorem mem_CC_iff {v : VisibilityFormula} : v ∈ CC ↔ v = ccFormula := by rfl

/-- Membership in `PC`. -/
theorem mem_PC_iff {v : VisibilityFormula} : v ∈ PC ↔ v = pcFormula := by rfl

/-- Membership in `SC`. -/
theorem mem_SC_iff {v : VisibilityFormula} : v ∈ SC ↔ v = scFormula := by rfl

/-- `rvcFormula` is arbitration-free. -/
theorem rvcFormula_isArbitrationFree : rvcFormula.IsArbitrationFree := by
  rw [rvcFormula, VisibilityFormula.basicSingle_isArbitrationFree_iff, RelExpr.usesAr_union,
    RelExpr.usesAr_base, RelExpr.usesAr_base]
  rintro (h | h) <;> cases h

/-- `ccFormula` is arbitration-free. -/
theorem ccFormula_isArbitrationFree : ccFormula.IsArbitrationFree := by
  rw [ccFormula, VisibilityFormula.basicSingle_isArbitrationFree_iff, RelExpr.usesAr_trans,
    RelExpr.usesAr_base]
  intro h; cases h

/-- `scFormula` is simple. -/
theorem scFormula_isSimple : scFormula.IsSimple := by
  exact VisibilityFormula.basicSingle_isSimple_base .ar _

/-- `scFormula` is basic. -/
theorem scFormula_isBasic : scFormula.IsBasic := by
  exact VisibilityFormula.isBasic_basicSingle _ _

/-- `scFormula` is not arbitration-free. -/
theorem scFormula_not_isArbitrationFree : ¬ scFormula.IsArbitrationFree := by
  rw [scFormula, VisibilityFormula.basicSingle_isArbitrationFree_iff, RelExpr.usesAr_base]
  exact not_not.mpr rfl

/-- `scFormula` has relation list length `1`. -/
theorem scFormula_rels_length : scFormula.rels.length = 1 := by
  rw [scFormula, VisibilityFormula.basicSingle_rels]; rfl

/-- Under `RVC`, `w ∈ ctxtSet RVC ξ x e` iff `w ∈ ξ.events`, `w.writes x`, and
`ξ.so w e ∨ ξ.wrRel w e`. -/
theorem mem_ctxtSet_RVC_iff {ξ : AbstractExecution Id Rep Op Obj Val} {x : Obj}
    {w e : Event Id Rep Op Obj Val} :
    w ∈ ctxtSet RVC ξ x e ↔ w ∈ ξ.events ∧ w.writes x ∧ (ξ.so w e ∨ ξ.wrRel w e) := by
  simp only [ctxtSet, RVC, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left,
    rvcFormula, VisibilityFormula.holds_basicSingle_iff, RelExpr.eval_union_iff, RelExpr.eval_base,
    BaseRel.eval_so, BaseRel.eval_wr]
  constructor
  · rintro ⟨hwE, ⟨rfl, heE, hne⟩ | ⟨hrel, hwr⟩⟩
    · exact ⟨hwE, Event.writes_init x, Or.inl (ξ.so_init e heE hne)⟩
    · exact ⟨hwE, hwr, hrel⟩
  · rintro ⟨hwE, hwr, hrel⟩
    exact ⟨hwE, Or.inr ⟨hrel, hwr⟩⟩

/-- Under `CC`, `w ∈ ctxtSet CC ξ x e` iff `w ∈ ξ.events`, `w.writes x`, and
`Relation.TransGen ξ.rb w e`. -/
theorem mem_ctxtSet_CC_iff {ξ : AbstractExecution Id Rep Op Obj Val} {x : Obj}
    {w e : Event Id Rep Op Obj Val} :
    w ∈ ctxtSet CC ξ x e ↔ w ∈ ξ.events ∧ w.writes x ∧ Relation.TransGen ξ.rb w e := by
  simp only [ctxtSet, CC, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left,
    ccFormula, VisibilityFormula.holds_basicSingle_iff, RelExpr.eval_trans_iff]
  have hrb : (RelExpr.base BaseRel.rb).eval ξ = ξ.rb := by
    funext a b
    exact propext ((RelExpr.eval_base ξ BaseRel.rb a b).trans (BaseRel.eval_rb ξ a b))
  rw [hrb]
  constructor
  · rintro ⟨hwE, ⟨rfl, heE, hne⟩ | ⟨hrel, hwr⟩⟩
    · exact ⟨hwE, Event.writes_init x, Relation.TransGen.single (ξ.init_rb heE hne)⟩
    · exact ⟨hwE, hwr, hrel⟩
  · rintro ⟨hwE, hwr, hrel⟩
    exact ⟨hwE, Or.inr ⟨hrel, hwr⟩⟩

/-- Under `SC`, `w ∈ ctxtSet SC ξ x e` iff `w ∈ ξ.events`, `w.writes x`, and `ξ.ar w e`. -/
theorem mem_ctxtSet_SC_iff {ξ : AbstractExecution Id Rep Op Obj Val} {x : Obj}
    {w e : Event Id Rep Op Obj Val} :
    w ∈ ctxtSet SC ξ x e ↔ w ∈ ξ.events ∧ w.writes x ∧ ξ.ar w e := by
  simp only [ctxtSet, SC, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left,
    scFormula, VisibilityFormula.holds_basicSingle_iff, RelExpr.eval_base, BaseRel.eval_ar]
  constructor
  · rintro ⟨hwE, ⟨rfl, heE, hne⟩ | ⟨hrel, hwr⟩⟩
    · exact ⟨hwE, Event.writes_init x, ξ.init_ar heE hne⟩
    · exact ⟨hwE, hwr, hrel⟩
  · rintro ⟨hwE, hwr, hrel⟩
    exact ⟨hwE, Or.inr ⟨hrel, hwr⟩⟩

/-- `RVC ≼ CC`. -/
theorem rvc_weakerThan_cc : WeakerThan.{u₁, u₂, u₃, u₄, u₅} RVC CC := by
  intro _ _ _ _ _ ξ x e w hw
  rw [mem_ctxtSet_RVC_iff] at hw
  rw [mem_ctxtSet_CC_iff]
  refine ⟨hw.1, hw.2.1, Relation.TransGen.single ?_⟩
  rcases hw.2.2 with hso | hwr
  · exact ξ.so_sub_rb w e hso
  · rw [History.wrRel_iff] at hwr
    obtain ⟨y, hy⟩ := hwr
    exact ξ.wr_sub_rb y w e hy

/-- `CC ≼ SC`. -/
theorem cc_weakerThan_sc : WeakerThan.{u₁, u₂, u₃, u₄, u₅} CC SC := by
  intro _ _ _ _ _ ξ x e w hw
  rw [mem_ctxtSet_CC_iff] at hw
  rw [mem_ctxtSet_SC_iff]
  exact ⟨hw.1, hw.2.1, ξ.rb_transGen_sub_ar hw.2.2⟩

/-- `RVC ≼ PC`. -/
theorem rvc_weakerThan_pc : WeakerThan.{u₁, u₂, u₃, u₄, u₅} RVC PC := by
  intro _ _ _ _ _ ξ x e w hw
  rw [mem_ctxtSet_RVC_iff] at hw
  refine ⟨hw.1, Or.inr ⟨pcFormula, rfl, ?_⟩⟩
  rw [pcFormula, VisibilityFormula.holds_basicSingle_iff, RelExpr.eval_comp_iff]
  refine ⟨⟨w, ?_, ?_⟩, hw.2.1⟩
  · rw [RelExpr.eval_reflTrans_iff]
    exact Or.inl ⟨rfl, hw.1⟩
  · rw [RelExpr.eval_union_iff, RelExpr.eval_base, RelExpr.eval_base, BaseRel.eval_so,
      BaseRel.eval_wr]
    exact hw.2.2

/-- `PC ≼ SC`. -/
theorem pc_weakerThan_sc : WeakerThan.{u₁, u₂, u₃, u₄, u₅} PC SC := by
  intro _ _ _ _ _ ξ x e w hw
  rcases hw with ⟨hwE, ⟨rfl, heE, hne⟩ | ⟨v, rfl, hholds⟩⟩
  · exact (mem_ctxtSet_SC_iff).mpr ⟨hwE, Event.writes_init x, ξ.init_ar heE hne⟩
  · have hfacts := VisibilityFormula.holds_basic_facts hholds
    rw [mem_ctxtSet_SC_iff]
    exact ⟨hwE, hfacts.2.2.1, hfacts.2.2.2⟩

/-- `RVC ≼ BS k`. -/
theorem rvc_weakerThan_bs (k : ℕ) (hk : 0 < k) :
    WeakerThan.{u₁, u₂, u₃, u₄, u₅} RVC (BS k hk) :=
  weakerThan_of_subset Set.subset_union_left

/-- `BS k ≼ SC`. -/
theorem bs_weakerThan_sc (k : ℕ) (hk : 0 < k) :
    WeakerThan.{u₁, u₂, u₃, u₄, u₅} (BS k hk) SC := by
  rintro _ _ _ _ _ ξ x e w ⟨hwE, hinit | ⟨v, _, hholds⟩⟩
  · rcases hinit with ⟨rfl, heE, hne⟩
    exact (mem_ctxtSet_SC_iff).mpr ⟨hwE, Event.writes_init x, ξ.init_ar heE hne⟩
  · have hfacts := VisibilityFormula.holds_basic_facts hholds
    rw [mem_ctxtSet_SC_iff]
    exact ⟨hwE, hfacts.2.2.1, hfacts.2.2.2⟩

/-- **Lemma 6.4 (Arbitration-free formulas are weaker than `CC`)**: any consistency model whose
formulas are all arbitration-free satisfies `C ≼ CC`. -/
theorem weakerThan_cc_of_all_arFree {C : ConsistencyModel}
    (haf : ∀ v ∈ C, v.IsArbitrationFree) :
    WeakerThan.{u₁, u₂, u₃, u₄, u₅} C CC := by
  rintro _ _ _ _ _ ξ x e w ⟨hwE, hinit | ⟨v, hv, hholds⟩⟩
  · rcases hinit with ⟨rfl, heE, hne⟩
    exact (mem_ctxtSet_CC_iff).mpr
      ⟨hwE, Event.writes_init x, Relation.TransGen.single (ξ.init_rb heE hne)⟩
  · rw [mem_ctxtSet_CC_iff]
    exact ⟨hwE, (VisibilityFormula.holds_basic_facts hholds).2.2.1,
      VisibilityFormula.holds_sub_rb_transGen_of_arFree (haf v hv) hholds⟩

/-- If `IncludesRVC C`, then every `w ∈ ξ.wr x e` belongs to `ctxtSet C ξ x e`. -/
theorem wr_subset_ctxtSet_of_includesRVC {C : ConsistencyModel}
    (hRVC : IncludesRVC.{u₁, u₂, u₃, u₄, u₅} C)
    (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj) (e : Event Id Rep Op Obj Val) :
    ξ.wr x e ⊆ ctxtSet C ξ x e := by
  intro w hw
  apply hRVC ξ x e
  rw [mem_ctxtSet_RVC_iff]
  exact ⟨ξ.wr_subset x e hw, ξ.wr_writes x e w hw, Or.inr ((History.wrRel_iff _ _ _).mpr ⟨x, hw⟩)⟩

/-- If `IncludesRVC C`, then every `w` writing `x` with `ξ.so w e` belongs to `ctxtSet C ξ x e`. -/
theorem so_mem_ctxtSet_of_includesRVC {C : ConsistencyModel}
    (hRVC : IncludesRVC.{u₁, u₂, u₃, u₄, u₅} C)
    {ξ : AbstractExecution Id Rep Op Obj Val} {x : Obj} {w e : Event Id Rep Op Obj Val}
    (hso : ξ.so w e) (hwr : w.writes x) : w ∈ ctxtSet C ξ x e := by
  apply hRVC ξ x e
  rw [mem_ctxtSet_RVC_iff]
  exact ⟨(ξ.so_domain w e hso).1, hwr, Or.inl hso⟩

/-- If `IncludesRVC C`, then `Event.init ∈ ctxtSet C ξ x e` for every non-initial `e ∈ ξ.events`. -/
theorem init_mem_ctxtSet_of_includesRVC {C : ConsistencyModel}
    (hRVC : IncludesRVC.{u₁, u₂, u₃, u₄, u₅} C)
    {ξ : AbstractExecution Id Rep Op Obj Val} {x : Obj} {e : Event Id Rep Op Obj Val}
    (he : e ∈ ξ.events) (hne : e ≠ Event.init) : Event.init ∈ ctxtSet C ξ x e :=
  so_mem_ctxtSet_of_includesRVC hRVC (ξ.so_init e he hne) (Event.writes_init x)

/-- Unfolding every formula in `C` to simple formulas yields a consistency model with identical
visibility contexts on every execution. -/
def unfoldAll (C : ConsistencyModel) : ConsistencyModel :=
  ⋃ v ∈ C, v.unfoldSimple

/-- Characterization of membership in `unfoldAll C`. -/
theorem mem_unfoldAll_iff {C : ConsistencyModel} {u : VisibilityFormula} :
    u ∈ unfoldAll C ↔ ∃ v ∈ C, u ∈ v.unfoldSimple := by
  simp [unfoldAll]

/-- `unfoldAll C` induces the exact same visibility context set as `C`. -/
theorem ctxtSet_unfoldAll (C : ConsistencyModel) (ξ : AbstractExecution Id Rep Op Obj Val)
    (x : Obj) (e : Event Id Rep Op Obj Val) :
    ctxtSet (unfoldAll C) ξ x e = ctxtSet C ξ x e := by
  ext w
  simp only [ctxtSet, unfoldAll, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hw, hinit | ⟨u, ⟨v, hv, hu⟩, hholds⟩⟩
    · exact ⟨hw, Or.inl hinit⟩
    · exact ⟨hw, Or.inr ⟨v, hv,
        VisibilityFormula.holds_iff_exists_unfoldSimple.mpr ⟨u, hu, hholds⟩⟩⟩
  · rintro ⟨hw, hinit | ⟨v, hv, hholds⟩⟩
    · exact ⟨hw, Or.inl hinit⟩
    · obtain ⟨u, hu, huholds⟩ := VisibilityFormula.holds_iff_exists_unfoldSimple.mp hholds
      exact ⟨hw, Or.inr ⟨u, ⟨v, hv, hu⟩, huholds⟩⟩

/-- Causal-suffix closure of a consistency model `C` (Definition 7.2 of `arXiv:2510.21304`):
for every simple non-arbitration-free formula `v ∈ C` and every arbitration-free suffix index
`j ∈ v.arFreeSuffixIndices`, `C` contains a formula subsuming `v.suffix j`. -/
def CausalSuffixClosed (C : ConsistencyModel) : Prop :=
  ∀ v ∈ C, ∀ (hv : v.IsSimple) (har : ¬ v.IsArbitrationFree),
    ∀ (j : Fin (v.rels.length + 1)) (hj : j ∈ v.arFreeSuffixIndices hv har),
      ∃ v' ∈ C, v'.Subsumes (v.suffix j (Finset.mem_filter.mp hj).2.2
        (Finset.mem_filter.mp hj).1)

/-- Semantic causal-suffix closure of `C`: for every simple non-arbitration-free `v ∈ C`,
every arbitration-free suffix index `j ∈ v.arFreeSuffixIndices`, and every witness `f` of
`v.holdsAt ξ x f`, `f j` already belongs to `ctxtSet (C \ {v}) ξ x (f (Fin.last _))`. -/
def SemCausalSuffixClosed (C : ConsistencyModel) : Prop :=
  ∀ {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}
    (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj)
    (v : VisibilityFormula), v ∈ C → ∀ (hsimp : v.IsSimple) (har : ¬ v.IsArbitrationFree)
    (f : Fin (v.rels.length + 1) → Event Id Rep Op Obj Val),
    v.holdsAt ξ x f →
    ∀ (j : Fin (v.rels.length + 1)), j ∈ v.arFreeSuffixIndices hsimp har →
      f j ∈ ctxtSet (C \ {v}) ξ x (f (Fin.last v.rels.length))

/-- Unfold `SemCausalSuffixClosed` at an execution, object, formula, and suffix index. -/
theorem SemCausalSuffixClosed.mem {C : ConsistencyModel}
    (h : SemCausalSuffixClosed.{u₁, u₂, u₃, u₄, u₅} C)
    (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj)
    {v : VisibilityFormula} (hv : v ∈ C) (hsimp : v.IsSimple) (har : ¬ v.IsArbitrationFree)
    {f : Fin (v.rels.length + 1) → Event Id Rep Op Obj Val} (hf : v.holdsAt ξ x f)
    {j : Fin (v.rels.length + 1)} (hj : j ∈ v.arFreeSuffixIndices hsimp har) :
    f j ∈ ctxtSet (C \ {v}) ξ x (f (Fin.last v.rels.length)) :=
  h ξ x v hv hsimp har f hf j hj

/-- Characterization of `SemCausalSuffixClosed`. -/
theorem semCausalSuffixClosed_iff {C : ConsistencyModel} :
    SemCausalSuffixClosed.{u₁, u₂, u₃, u₄, u₅} C ↔
      ∀ {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}
        (ξ : AbstractExecution Id Rep Op Obj Val) (x : Obj)
        (v : VisibilityFormula), v ∈ C → ∀ (hsimp : v.IsSimple) (har : ¬ v.IsArbitrationFree)
        (f : Fin (v.rels.length + 1) → Event Id Rep Op Obj Val),
        v.holdsAt ξ x f →
        ∀ (j : Fin (v.rels.length + 1)), j ∈ v.arFreeSuffixIndices hsimp har →
          f j ∈ ctxtSet (C \ {v}) ξ x (f (Fin.last v.rels.length)) := by rfl

/-- Syntactic `CausalSuffixClosed` implies `SemCausalSuffixClosed`. -/
theorem CausalSuffixClosed.toSem {C : ConsistencyModel} (h : CausalSuffixClosed C) :
    SemCausalSuffixClosed.{u₁, u₂, u₃, u₄, u₅} C := by
  intro _ _ _ _ _ ξ x v hv hsimp har f hfAt j hj
  obtain ⟨v', hv'C, hv'Sub⟩ := h v hv hsimp har j hj
  have hjm := VisibilityFormula.mem_arFreeSuffixIndices_iff.mp hj
  have hjd : v.lastArIdx hsimp har ≤ j.val := hjm.2.1
  have hjlt : j.val < v.rels.length := hjm.2.2
  have hjx : j ∈ v.xConflict := hjm.1
  have hd1 : 1 ≤ v.lastArIdx hsimp har := VisibilityFormula.lastArIdx_pos hsimp har
  have hv'ne : v' ≠ v := by
    intro heq
    subst heq
    have hlen := hv'Sub.length_eq
    rw [VisibilityFormula.suffix_len] at hlen
    omega
  have hsuf := VisibilityFormula.suffix_holds_of_holdsAt hfAt hjlt hjx
  have hv'holds := VisibilityFormula.holds_of_subsumes hv'Sub hsuf
  exact mem_ctxtSet_iff.mpr
    ⟨VisibilityFormula.holdsAt_mem_events hfAt j, Or.inr ⟨v', ⟨hv'C, hv'ne⟩, hv'holds⟩⟩

/-- Every basic consistency model is vacuously causal-suffix closed because `xConflict = {0}`
contains no index `j ≥ d_v ≥ 1`. -/
theorem causalSuffixClosed_of_basic {C : ConsistencyModel} (hb : ∀ v ∈ C, v.IsBasic) :
    CausalSuffixClosed C := by
  intro v hv hsimp har j hj
  have hjx : j ∈ v.xConflict := (Finset.mem_filter.mp hj).1
  have hjd : v.lastArIdx hsimp har ≤ j.val := (Finset.mem_filter.mp hj).2.1
  have hd1 : 1 ≤ v.lastArIdx hsimp har := VisibilityFormula.lastArIdx_pos hsimp har
  have hvb := VisibilityFormula.isBasic_iff.mp (hb v hv)
  rw [hvb.1, Finset.mem_singleton] at hjx
  subst hjx
  simp at hjd
  omega

end ConsistencyModel

end Papers.arxiv_2510_21304
