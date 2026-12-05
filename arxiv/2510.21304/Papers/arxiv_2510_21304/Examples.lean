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

public import Papers.arxiv_2510_21304.AFC

import Mathlib.Tactic.Basic

/-!
# Concrete Storage Specifications and Non-Vacuity Witnesses

This module instantiates the generalized distributed storage framework of Attiya, Enea, and
Román-Calvo, *Arbitration-Free Consistency is Available (and Vice Versa)* (`arXiv:2510.21304`) on
five concrete storage specifications over `Id := ℕ`, `Rep := Bool`, `Obj := ℕ`, `Val := ℕ`:

- `lwwKVSpec`: Last-Writer-Wins Key-Value store (`PUT`/`GET`, `layerOrder := .ar`,
  `layerBound := 1`).
- `mvrSpec`: Multi-Value Register Key-Value store (`PUT`/`GET`, `layerOrder := .rbTrans`,
  `layerBound := 1`).
- `faaSpec`: Fetch-and-Add store (`FAA`, read-write, `layerOrder := .ar`, `layerBound := 1`).
- `counterSpec`: Increment-Read Counter (`inc`/`rd`, `layerOrder := .rbTrans`,
  `layerBound := ⊤`).
- `multiObjKVSpec`: Multi-object Key-Value store (`MultiOp`, `layerOrder := .ar`,
  `layerBound := 1`).

For these specifications we prove `ObjSymmetry`, `UnconditionalWrites` (hence
`HasExecutionCorrectors`), `WrCovered` invariance across `O`-equivalent consistency models, and
concrete availability / unavailability corollaries together with unconditional joint-hypothesis
non-vacuity witnesses for `no_available_impl_with_ar`, `afc_theorem`,
`arbitrationFree_invariant_across_normalForms`, and `cc_strongest_available`.

## Main definitions

- `KVOp`, `lwwKVSpec`, `mvrSpec`: key-value operations and LWW / MVR operation specifications.
- `FAAOp`, `faaSpec`: fetch-and-add operation specification.
- `CounterOp`, `counterSpec`: increment-read counter operation specification.
- `MultiOp`, `multiObjKVSpec`: multi-object key-value operation specification.

## Main results

- `lwwKVSpec_sym`, `mvrSpec_sym`, `faaSpec_sym`, `counterSpec_sym`, `multiObjKVSpec_sym`:
  `ObjSymmetry` instances.
- `lwwKVSpec_correctors`, `mvrSpec_correctors`, `faaSpec_correctors`, `counterSpec_correctors`,
  `multiObjKVSpec_correctors`: `HasExecutionCorrectors` instances.
- `lww_cc_available`, `lww_rvc_available`, `lww_sc_not_available`, `mvr_cc_available`,
  `mvr_sc_not_available`, `faa_cc_available`, `counter_cc_available`, `multiObj_cc_available`:
  concrete Section 2 availability and impossibility results.
- `lww_afc_sc`, `lww_sc_not_arbitrationFree`, `lww_cc_arbitrationFree`,
  `lww_rvc_arbitrationFree`, `lww_cc_strongest`: unconditional joint-hypothesis witnesses for
  Theorem 8.1 (`afc_theorem`), Lemma 8.2 (`no_available_impl_with_ar`), and Corollary 8.3
  (`cc_strongest_available`).
-/

public section

namespace Papers.arxiv_2510_21304

section ConcreteSpecs

/-- Single-object key-value store operations (`PUT(x, v)` and `GET(x)`). -/
inductive KVOp where
  /-- Write value `v` to key `x`. -/
  | put (x : ℕ) (v : ℕ)
  /-- Read key `x`. -/
  | get (x : ℕ)
  deriving DecidableEq, Repr

/-- Last-Writer-Wins Key-Value store (`LWW-KV`, Section 3 & Section 6): `layerOrder := .ar`,
`layerBound := 1`, initial value `0` on every key. -/
noncomputable def lwwKVSpec : OpSpec ℕ Bool KVOp ℕ ℕ where
  allowedOps := Set.univ
  initVal := fun _ ↦ 0
  readsOp := fun op x ↦ match op with
    | .put _ _ => False
    | .get y => y = x
  layerOrder := LayerOrder.ar
  layerBound := 1
  extract := fun _ _ P ↦ by
    classical
    exact if h : ∃ p ∈ P, True then some h.choose.2 else none
  wspec := fun op x _ ↦ match op with
    | .put y v => if y = x then some v else none
    | .get _ => none

/-- Multi-Value Register Key-Value store (`MVR`, Section 2 & 7): `layerOrder := .rbTrans`,
`layerBound := 1`. -/
noncomputable def mvrSpec : OpSpec ℕ Bool KVOp ℕ ℕ where
  allowedOps := Set.univ
  initVal := fun _ ↦ 0
  readsOp := fun op x ↦ match op with
    | .put _ _ => False
    | .get y => y = x
  layerOrder := LayerOrder.rbTrans
  layerBound := 1
  extract := fun _ _ P ↦ by
    classical
    exact if h : ∃ p ∈ P, True then some h.choose.2 else none
  wspec := fun op x _ ↦ match op with
    | .put y v => if y = x then some v else none
    | .get _ => none

/-- Fetch-and-Add operation `FAA(x, delta)` (both reads and writes key `x`). -/
structure FAAOp where
  /-- Target key. -/
  key : ℕ
  /-- Increment amount. -/
  delta : ℕ
  deriving DecidableEq, Repr

/-- Fetch-and-Add operation specification (`FAA`, Section 2 & 7): read-write operation with
`layerOrder := .ar`, `layerBound := 1`. -/
noncomputable def faaSpec : OpSpec ℕ Bool FAAOp ℕ ℕ where
  allowedOps := Set.univ
  initVal := fun _ ↦ 0
  readsOp := fun op x ↦ op.key = x
  layerOrder := LayerOrder.ar
  layerBound := 1
  extract := fun _ _ P ↦ by
    classical
    exact if h : ∃ p ∈ P, True then some h.choose.2 else none
  wspec := fun op x ov ↦
    if op.key = x then some (ov.getD 0 + op.delta) else none

/-- Counter operations (`inc(x, delta)` and `rd(x)`). -/
inductive CounterOp where
  /-- Increment counter `x` by `delta`. -/
  | inc (x : ℕ) (delta : ℕ)
  /-- Read counter `x`. -/
  | rd (x : ℕ)
  deriving DecidableEq, Repr

/-- Increment-Read Counter specification (`Counter`, Section 2 & 7): `layerOrder := .rbTrans`,
`layerBound := ⊤` (reads all visible increments). -/
noncomputable def counterSpec : OpSpec ℕ Bool CounterOp ℕ ℕ where
  allowedOps := Set.univ
  initVal := fun _ ↦ 0
  readsOp := fun op x ↦ match op with
    | .inc _ _ => False
    | .rd y => y = x
  layerOrder := LayerOrder.rbTrans
  layerBound := ⊤
  extract := fun _ _ P ↦ by
    classical
    exact if h : P.Finite then some (h.toFinset.sum Prod.snd) else none
  wspec := fun op x _ ↦ match op with
    | .inc y d => if y = x then some d else none
    | .rd _ => none

/-- Multi-object key-value operation reading a finite key set `reads` and unconditionally writing
`val` to a finite key set `writes`. -/
structure MultiOp where
  /-- Finite set of keys read. -/
  reads : Finset ℕ
  /-- Finite set of keys written. -/
  writes : Finset ℕ
  /-- Value written to every key in `writes`. -/
  val : ℕ
  deriving DecidableEq

/-- Multi-object LWW key-value store specification (`MultiObj-KV`, Section 7):
`layerOrder := .ar`, `layerBound := 1`. -/
noncomputable def multiObjKVSpec : OpSpec ℕ Bool MultiOp ℕ ℕ where
  allowedOps := Set.univ
  initVal := fun _ ↦ 0
  readsOp := fun op x ↦ x ∈ op.reads
  layerOrder := LayerOrder.ar
  layerBound := 1
  extract := fun _ _ P ↦ by
    classical
    exact if h : ∃ p ∈ P, True then some h.choose.2 else none
  wspec := fun op x _ ↦ if x ∈ op.writes then some op.val else none

/-- `ObjSymmetry` for `lwwKVSpec`. -/
def lwwKVSpec_sym : ObjSymmetry lwwKVSpec where
  actOp := fun σ op ↦ match op with
    | .put x v => .put (σ x) v
    | .get x => .get (σ x)
  actOp_one := fun op ↦ by cases op <;> rfl
  actOp_allowed := fun _ _ _ ↦ trivial
  readsOp_actOp := fun σ op x ↦ by
    cases op with
    | put y v => simp [lwwKVSpec]
    | get y => simp [lwwKVSpec]
  footprint := fun op ↦ match op with
    | .put x _ => {x}
    | .get x => {x}
  readsOp_mem_footprint := by
    intro op x h
    cases op with
    | put y v => simp [lwwKVSpec] at h
    | get y => simp [lwwKVSpec] at h; simp [h]
  wspec_none_of_not_mem_footprint := by
    intro op x P h
    cases op with
    | put y v =>
      have hne : y ≠ x := by simpa [eq_comm] using h
      simp [lwwKVSpec, hne]
    | get y => simp [lwwKVSpec]
  footprint_actOp := fun σ op ↦ by cases op <;> simp
  wspec_isSome_actOp := fun σ op x P ↦ by
    cases op with
    | put y v => simp [lwwKVSpec]
    | get y => simp [lwwKVSpec]

/-- `lwwKVSpec` has unconditional writes. -/
theorem lwwKVSpec_unconditional : UnconditionalWrites lwwKVSpec := by
  rw [unconditionalWrites_iff]
  intro op x P₁ P₂
  cases op <;> simp [lwwKVSpec]

/-- `HasExecutionCorrectors` for `lwwKVSpec`. -/
theorem lwwKVSpec_correctors : HasExecutionCorrectors lwwKVSpec lwwKVSpec_sym :=
  HasExecutionCorrectors.of_unconditional lwwKVSpec_sym lwwKVSpec_unconditional

/-- `ObjSymmetry` for `mvrSpec`. -/
def mvrSpec_sym : ObjSymmetry mvrSpec where
  actOp := fun σ op ↦ match op with
    | .put x v => .put (σ x) v
    | .get x => .get (σ x)
  actOp_one := fun op ↦ by cases op <;> rfl
  actOp_allowed := fun _ _ _ ↦ trivial
  readsOp_actOp := fun σ op x ↦ by
    cases op with
    | put y v => simp [mvrSpec]
    | get y => simp [mvrSpec]
  footprint := fun op ↦ match op with
    | .put x _ => {x}
    | .get x => {x}
  readsOp_mem_footprint := by
    intro op x h
    cases op with
    | put y v => simp [mvrSpec] at h
    | get y => simp [mvrSpec] at h; simp [h]
  wspec_none_of_not_mem_footprint := by
    intro op x P h
    cases op with
    | put y v =>
      have hne : y ≠ x := by simpa [eq_comm] using h
      simp [mvrSpec, hne]
    | get y => simp [mvrSpec]
  footprint_actOp := fun σ op ↦ by cases op <;> simp
  wspec_isSome_actOp := fun σ op x P ↦ by
    cases op with
    | put y v => simp [mvrSpec]
    | get y => simp [mvrSpec]

/-- `HasExecutionCorrectors` for `mvrSpec`. -/
theorem mvrSpec_correctors : HasExecutionCorrectors mvrSpec mvrSpec_sym :=
  HasExecutionCorrectors.of_unconditional mvrSpec_sym
    (unconditionalWrites_iff.mpr fun op _ _ _ ↦ by cases op <;> simp [mvrSpec])

/-- `ObjSymmetry` for `faaSpec`. -/
def faaSpec_sym : ObjSymmetry faaSpec where
  actOp := fun σ op ↦ ⟨σ op.key, op.delta⟩
  actOp_one := fun op ↦ by cases op; rfl
  actOp_allowed := fun _ _ _ ↦ trivial
  readsOp_actOp := fun σ op x ↦ by simp [faaSpec]
  footprint := fun op ↦ {op.key}
  readsOp_mem_footprint := by intro op x h; simp [faaSpec] at h; simp [h]
  wspec_none_of_not_mem_footprint := by
    intro op x P h
    have hne : op.key ≠ x := by simpa [eq_comm] using h
    simp [faaSpec, hne]
  footprint_actOp := fun σ op ↦ by simp
  wspec_isSome_actOp := fun σ op x P ↦ by
    by_cases h : op.key = x <;> simp [faaSpec, h]

/-- `HasExecutionCorrectors` for `faaSpec`. -/
theorem faaSpec_correctors : HasExecutionCorrectors faaSpec faaSpec_sym :=
  HasExecutionCorrectors.of_unconditional faaSpec_sym
    (unconditionalWrites_iff.mpr fun op x _ _ ↦ by
      by_cases h : op.key = x <;> simp [faaSpec, h])

/-- `ObjSymmetry` for `counterSpec`. -/
def counterSpec_sym : ObjSymmetry counterSpec where
  actOp := fun σ op ↦ match op with
    | .inc x d => .inc (σ x) d
    | .rd x => .rd (σ x)
  actOp_one := fun op ↦ by cases op <;> rfl
  actOp_allowed := fun _ _ _ ↦ trivial
  readsOp_actOp := fun σ op x ↦ by
    cases op with
    | inc y d => simp [counterSpec]
    | rd y => simp [counterSpec]
  footprint := fun op ↦ match op with
    | .inc x _ => {x}
    | .rd x => {x}
  readsOp_mem_footprint := by
    intro op x h
    cases op with
    | inc y d => simp [counterSpec] at h
    | rd y => simp [counterSpec] at h; simp [h]
  wspec_none_of_not_mem_footprint := by
    intro op x P h
    cases op with
    | inc y d =>
      have hne : y ≠ x := by simpa [eq_comm] using h
      simp [counterSpec, hne]
    | rd y => simp [counterSpec]
  footprint_actOp := fun σ op ↦ by cases op <;> simp
  wspec_isSome_actOp := fun σ op x P ↦ by
    cases op with
    | inc y d => simp [counterSpec]
    | rd y => simp [counterSpec]

/-- `HasExecutionCorrectors` for `counterSpec`. -/
theorem counterSpec_correctors : HasExecutionCorrectors counterSpec counterSpec_sym :=
  HasExecutionCorrectors.of_unconditional counterSpec_sym
    (unconditionalWrites_iff.mpr fun op _ _ _ ↦ by cases op <;> simp [counterSpec])

/-- `ObjSymmetry` for `multiObjKVSpec`. -/
def multiObjKVSpec_sym : ObjSymmetry multiObjKVSpec where
  actOp := fun σ op ↦ ⟨op.reads.map σ.toEmbedding, op.writes.map σ.toEmbedding, op.val⟩
  actOp_one := fun op ↦ by
    cases op with
    | mk r w v =>
      congr 1
      · ext x; simp [Equiv.Perm.one_def]
      · ext x; simp [Equiv.Perm.one_def]
  actOp_allowed := fun _ _ _ ↦ trivial
  readsOp_actOp := fun σ op x ↦ by simp [multiObjKVSpec]
  footprint := fun op ↦ op.reads ∪ op.writes
  readsOp_mem_footprint := by intro op x h; exact Finset.mem_union_left _ h
  wspec_none_of_not_mem_footprint := by
    intro op x P h
    have hw : x ∉ op.writes := fun hw ↦ h (Finset.mem_union_right _ hw)
    simp [multiObjKVSpec, hw]
  footprint_actOp := fun σ op ↦ by simp [Finset.map_union]
  wspec_isSome_actOp := fun σ op x P ↦ by
    by_cases h : x ∈ op.writes <;> simp [multiObjKVSpec, h]

/-- `HasExecutionCorrectors` for `multiObjKVSpec`. -/
theorem multiObjKVSpec_correctors : HasExecutionCorrectors multiObjKVSpec multiObjKVSpec_sym :=
  HasExecutionCorrectors.of_unconditional multiObjKVSpec_sym
    (unconditionalWrites_iff.mpr fun op x _ _ ↦ by
      by_cases h : x ∈ op.writes <;> simp [multiObjKVSpec, h])

end ConcreteSpecs

section WitnessesAndCorollaries

private abbrev kvPut0 : Event ℕ Bool KVOp ℕ ℕ :=
  Event.invoke 0 false (KVOp.put 0 1) (fun x ↦ if 0 = x then some 1 else none)

private abbrev kvGet0 : Event ℕ Bool KVOp ℕ ℕ :=
  Event.invoke 1 true (KVOp.get 0) (fun _ ↦ none)

private theorem kv_distinct :
    Event.init ≠ kvPut0 ∧ Event.init ≠ kvGet0 ∧ kvPut0 ≠ kvGet0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

/-- Concrete 3-event execution `{init, put(0, 1)@false, get(0)@true}` where `get(0)` reads
`put(0, 1)` across replicas (`put <_{wr} get`, `put <_{rb} get`, `put <_{ar} get`). -/
private def kvCrossExec : AbstractExecution ℕ Bool KVOp ℕ ℕ where
  events := {Event.init, kvPut0, kvGet0}
  events_finite := (Set.finite_singleton _).insert _ |>.insert _
  init_mem := Or.inl rfl
  unique_id := by
    rintro e₁ (rfl | rfl | rfl) e₂ (rfl | rfl | rfl) hid <;>
      simp [Event.id?_init, Event.id?_invoke] at hid ⊢
  so := fun a b ↦ a = Event.init ∧ (b = kvPut0 ∨ b = kvGet0)
  so_domain := by
    rintro a b ⟨rfl, rfl | rfl⟩ <;> simp
  so_irrefl := by
    rintro a ⟨h1, h2 | h2⟩
    · exact kv_distinct.1 (h1.symm.trans h2)
    · exact kv_distinct.2.1 (h1.symm.trans h2)
  so_trans := by
    rintro a b c ⟨rfl, hb | hb⟩ ⟨h2, _⟩
    · exact (kv_distinct.1 (h2.symm.trans hb)).elim
    · exact (kv_distinct.2.1 (h2.symm.trans hb)).elim
  so_init := by
    rintro e (rfl | rfl | rfl) hne
    · exact (hne rfl).elim
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩
  so_same_rep := fun _ _ h hne ↦ (hne h.1).elim
  so_total_rep := by
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) ha hb hne hrep
    · exact (ha rfl).elim
    · exact (ha rfl).elim
    · exact (ha rfl).elim
    · exact (hb rfl).elim
    · exact (hne rfl).elim
    · simp [Event.rep?_invoke] at hrep
    · exact (hb rfl).elim
    · simp [Event.rep?_invoke] at hrep
    · exact (hne rfl).elim
  wr := fun x e ↦ { w | x = 0 ∧ e = kvGet0 ∧ w = kvPut0 }
  wr_subset := by
    rintro x e w ⟨_, _, rfl⟩; exact Or.inr (Or.inl rfl)
  wr_target_mem := by
    rintro x e w ⟨_, rfl, _⟩; exact Or.inr (Or.inr rfl)
  wr_writes := by
    rintro x e w ⟨rfl, _, rfl⟩; simp [Event.writes_invoke]
  wr_init := by
    intro x; ext w
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, h, _⟩; exact kv_distinct.2.1 h
  so_wr_acyclic := by
    constructor
    intro a htg
    have hord : ∀ b, Relation.TransGen
        (fun u v ↦ (u = Event.init ∧ (v = kvPut0 ∨ v = kvGet0)) ∨
          ∃ x, u ∈ ({ w | x = 0 ∧ v = kvGet0 ∧ w = kvPut0 } : Set _)) a b →
        (a = Event.init ∧ (b = kvPut0 ∨ b = kvGet0)) ∨ (a = kvPut0 ∧ b = kvGet0) := by
      intro b h
      induction h with
      | single hs =>
        rcases hs with hso | ⟨_, _, hb, ha⟩
        · exact Or.inl hso
        · exact Or.inr ⟨ha, hb⟩
      | tail _ hs ih =>
        rcases ih with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
        · rcases hs with ⟨h0, _⟩ | ⟨_, _, hb, _⟩
          · exact (kv_distinct.1 h0.symm).elim
          · exact Or.inl ⟨rfl, Or.inr hb⟩
        · rcases hs with ⟨h0, _⟩ | ⟨_, _, _, ha⟩
          · exact (kv_distinct.2.1 h0.symm).elim
          · exact (kv_distinct.2.2 ha.symm).elim
        · rcases hs with ⟨h0, _⟩ | ⟨_, _, _, ha⟩
          · exact (kv_distinct.2.1 h0.symm).elim
          · exact (kv_distinct.2.2 ha.symm).elim
    rcases hord a htg with ⟨h1, h2 | h2⟩ | ⟨h1, h2⟩
    · exact kv_distinct.1 (h1.symm.trans h2)
    · exact kv_distinct.2.1 (h1.symm.trans h2)
    · exact kv_distinct.2.2 (h1.symm.trans h2)
  rb := fun a b ↦ (a = Event.init ∧ (b = kvPut0 ∨ b = kvGet0)) ∨ (a = kvPut0 ∧ b = kvGet0)
  rb_domain := by
    rintro a b (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rb_asymm := by
    rintro a b (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2 | h2⟩ | ⟨h1, h2⟩)
    · exact kv_distinct.1 h1.symm
    · exact kv_distinct.1 h1.symm
    · exact kv_distinct.2.1 h2
    · exact kv_distinct.2.1 h1.symm
    · exact kv_distinct.2.1 h1.symm
    · exact kv_distinct.2.1 h2
    · exact kv_distinct.2.1 h1.symm
    · exact kv_distinct.2.1 h1.symm
    · exact kv_distinct.2.2 h1.symm
  rb_so_closed := by
    rintro a b c (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) ⟨h1, _⟩
    · exact (kv_distinct.1 h1.symm).elim
    · exact (kv_distinct.2.1 h1.symm).elim
    · exact (kv_distinct.2.1 h1.symm).elim
  so_sub_rb := fun _ _ h ↦ Or.inl h
  wr_sub_rb := by
    rintro x w e ⟨_, rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
  ar := fun a b ↦ (a = Event.init ∧ (b = kvPut0 ∨ b = kvGet0)) ∨ (a = kvPut0 ∧ b = kvGet0)
  ar_domain := by
    rintro a b (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  ar_irrefl := by
    rintro a (⟨h1, h2 | h2⟩ | ⟨h1, h2⟩)
    · exact kv_distinct.1 (h1.symm.trans h2)
    · exact kv_distinct.2.1 (h1.symm.trans h2)
    · exact kv_distinct.2.2 (h1.symm.trans h2)
  ar_trans := by
    rintro a b c (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2 | h2⟩ | ⟨h1, h2⟩)
    · exact (kv_distinct.1 h1.symm).elim
    · exact (kv_distinct.1 h1.symm).elim
    · exact Or.inl ⟨rfl, Or.inr h2⟩
    · exact (kv_distinct.2.1 h1.symm).elim
    · exact (kv_distinct.2.1 h1.symm).elim
    · exact (kv_distinct.2.2 h1.symm).elim
    · exact (kv_distinct.2.1 h1.symm).elim
    · exact (kv_distinct.2.1 h1.symm).elim
    · exact (kv_distinct.2.2 h1.symm).elim
  ar_total := by
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hne
    · exact (hne rfl).elim
    · exact Or.inl (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact Or.inl (Or.inl ⟨rfl, Or.inr rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact (hne rfl).elim
    · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact (hne rfl).elim
  rb_sub_ar := fun _ _ h ↦ h

/-- Concrete 3-event execution `{init, put(0, 1)@false, get(0)@true}` with NO cross-replica
receive (`rb = so`, `wr 0 (get 0) = {init}`, `init <_{ar} put(0, 1) <_{ar} get(0)`). Valid under
`CC` and `RVC`, but NOT valid under `SC`. -/
private def kvSplitExec : AbstractExecution ℕ Bool KVOp ℕ ℕ where
  events := {Event.init, kvPut0, kvGet0}
  events_finite := (Set.finite_singleton _).insert _ |>.insert _
  init_mem := Or.inl rfl
  unique_id := kvCrossExec.unique_id
  so := fun a b ↦ a = Event.init ∧ (b = kvPut0 ∨ b = kvGet0)
  so_domain := kvCrossExec.so_domain
  so_irrefl := kvCrossExec.so_irrefl
  so_trans := kvCrossExec.so_trans
  so_init := kvCrossExec.so_init
  so_same_rep := kvCrossExec.so_same_rep
  so_total_rep := kvCrossExec.so_total_rep
  wr := fun x e ↦ { w | x = 0 ∧ e = kvGet0 ∧ w = Event.init }
  wr_subset := by
    rintro x e w ⟨_, _, rfl⟩; exact Or.inl rfl
  wr_target_mem := by
    rintro x e w ⟨_, rfl, _⟩; exact Or.inr (Or.inr rfl)
  wr_writes := by
    rintro x e w ⟨_, _, rfl⟩; exact Event.writes_init x
  wr_init := by
    intro x; ext w
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, h, _⟩; exact kv_distinct.2.1 h
  so_wr_acyclic := by
    constructor
    intro a htg
    have hord : ∀ b, Relation.TransGen
        (fun u v ↦ (u = Event.init ∧ (v = kvPut0 ∨ v = kvGet0)) ∨
          ∃ x, u ∈ ({ w | x = 0 ∧ v = kvGet0 ∧ w = Event.init } : Set _)) a b →
        a = Event.init ∧ (b = kvPut0 ∨ b = kvGet0) := by
      intro b h
      induction h with
      | single hs =>
        rcases hs with hso | ⟨_, _, hb, ha⟩
        · exact hso
        · exact ⟨ha, Or.inr hb⟩
      | tail _ hs ih =>
        rcases ih with ⟨rfl, rfl | rfl⟩
        · rcases hs with ⟨h0, _⟩ | ⟨_, _, _, ha⟩
          · exact (kv_distinct.1 h0.symm).elim
          · exact (kv_distinct.1 ha.symm).elim
        · rcases hs with ⟨h0, _⟩ | ⟨_, _, _, ha⟩
          · exact (kv_distinct.2.1 h0.symm).elim
          · exact (kv_distinct.2.1 ha.symm).elim
    rcases hord a htg with ⟨h1, h2 | h2⟩
    · exact kv_distinct.1 (h1.symm.trans h2)
    · exact kv_distinct.2.1 (h1.symm.trans h2)
  rb := fun a b ↦ a = Event.init ∧ (b = kvPut0 ∨ b = kvGet0)
  rb_domain := kvCrossExec.so_domain
  rb_asymm := fun a b hab hba ↦ kvCrossExec.so_irrefl a (kvCrossExec.so_trans a b a hab hba)
  rb_so_closed := fun a b c hab hbc ↦ kvCrossExec.so_trans a b c hab hbc
  so_sub_rb := fun _ _ h ↦ h
  wr_sub_rb := by
    rintro x w e ⟨_, rfl, rfl⟩; exact ⟨rfl, Or.inr rfl⟩
  ar := kvCrossExec.ar
  ar_domain := kvCrossExec.ar_domain
  ar_irrefl := kvCrossExec.ar_irrefl
  ar_trans := kvCrossExec.ar_trans
  ar_total := kvCrossExec.ar_total
  rb_sub_ar := fun _ _ h ↦ Or.inl h

/-- Helper: `topLayers {Event.init, kvPut0} R 1 = {kvPut0}` when `R Event.init kvPut0` is a
strict order on `{Event.init, kvPut0}`. -/
private theorem topLayers_pair_one {R : Event ℕ Bool KVOp ℕ ℕ → Event ℕ Bool KVOp ℕ ℕ → Prop}
    (hIrrefl : ∀ a, ¬ R a a) (hRel : R Event.init kvPut0) (hNotRev : ¬ R kvPut0 Event.init)
    (hTrans : ∀ a b c, R a b → R b c → R a c) :
    topLayers ({Event.init, kvPut0} : Set _) R 1 = {kvPut0} := by
  have hFin : ({Event.init, kvPut0} : Set (Event ℕ Bool KVOp ℕ ℕ)).Finite :=
    (Set.finite_singleton _).insert _
  ext u
  rw [mem_topLayers_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hu | hu, hlay⟩
    · subst hu
      have h1 : 1 ≤ layer ({Event.init, kvPut0} : Set _) R kvPut0 :=
        one_le_layer hFin (fun a _ ↦ hIrrefl a) (fun a _ b _ c _ ↦ hTrans a b c) (Or.inr rfl)
      have h2 := layer_lt_of_rel hFin (fun a _ ↦ hIrrefl a) (fun a _ b _ c _ ↦ hTrans a b c)
        (Or.inl rfl) (Or.inr rfl) hRel
      have hle : layer ({Event.init, kvPut0} : Set _) R Event.init ≤ 1 := by exact_mod_cast hlay
      omega
    · exact hu
  · rintro rfl
    refine ⟨Or.inr rfl, ?_⟩
    have hmax : ∀ b ∈ ({Event.init, kvPut0} : Set (Event ℕ Bool KVOp ℕ ℕ)), ¬ R kvPut0 b := by
      rintro b (rfl | rfl)
      · exact hNotRev
      · exact hIrrefl _
    rw [layer_eq_one_of_maximal hFin (fun a _ ↦ hIrrefl a) (fun a _ b _ c _ ↦ hTrans a b c)
      (Or.inr rfl) hmax]
    exact le_rfl

/-- `kvCrossExec` is valid under `(C, lwwKVSpec)` for any `C` with `RVC ≼ C ≼ SC`. -/
private theorem kvCrossExec_valid_lww {C : ConsistencyModel}
    (hRVC : ConsistencyModel.IncludesRVC.{0, 0, 0, 0, 0} C)
    (hSC : ConsistencyModel.WeakerThan.{0, 0, 0, 0, 0} C ConsistencyModel.SC) :
    OpSpec.IsValidExec C lwwKVSpec kvCrossExec := by
  rw [OpSpec.isValidExec_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro e (rfl | rfl | rfl)
    · exact OpSpec.memEvent_init _
    · exact (OpSpec.memEvent_invoke _ _ _ _ _).mpr trivial
    · exact (OpSpec.memEvent_invoke _ _ _ _ _).mpr trivial
  · rintro e (rfl | rfl | rfl) x
    · rw [OpSpec.rspec_init]; exact kvCrossExec.wr_init x
    · rw [OpSpec.rspec_invoke_of_not_reads lwwKVSpec (by simp [lwwKVSpec])]
      ext w; simp only [kvCrossExec, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, h, _⟩; exact kv_distinct.2.2 h
    · by_cases hx : x = 0
      · subst hx
        rw [OpSpec.rspec_invoke_of_reads lwwKVSpec (by simp [lwwKVSpec]),
          OpSpec.layerOrder_rel_ctxt, ConsistencyModel.ctxt_events]
        have hctxt : ConsistencyModel.ctxtSet C kvCrossExec 0 kvGet0 = {Event.init, kvPut0} := by
          apply Set.Subset.antisymm
          · intro w hw
            have hwSC := hSC.subset kvCrossExec 0 kvGet0 hw
            rw [ConsistencyModel.mem_ctxtSet_SC_iff] at hwSC
            rcases hwSC.1 with rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (kvCrossExec.ar_irrefl kvGet0 hwSC.2.2).elim
          · rintro w (rfl | rfl)
            · exact ConsistencyModel.init_mem_ctxtSet C 0 (Or.inr (Or.inr rfl))
                kv_distinct.2.1.symm
            · apply hRVC.subset kvCrossExec 0 kvGet0
              rw [ConsistencyModel.mem_ctxtSet_RVC_iff]
              refine ⟨Or.inr (Or.inl rfl), by simp [Event.writes_invoke], Or.inr ?_⟩
              rw [History.wrRel_iff]
              exact ⟨0, rfl, rfl, rfl⟩
        rw [hctxt]
        change ({ w | (0 : ℕ) = 0 ∧ kvGet0 = kvGet0 ∧ w = kvPut0 } : Set _) =
          topLayers {Event.init, kvPut0} (OpSpec.execRel kvCrossExec LayerOrder.ar) 1
        rw [OpSpec.execRel_ar, topLayers_pair_one kvCrossExec.ar_irrefl
          (Or.inl ⟨rfl, Or.inl rfl⟩)
          (by rintro (⟨h1, _⟩ | ⟨_, h2⟩)
              · exact kv_distinct.1 h1.symm
              · exact kv_distinct.2.1 h2)
          kvCrossExec.ar_trans]
        ext w; simp
      · rw [OpSpec.rspec_invoke_of_not_reads lwwKVSpec (by simp [lwwKVSpec, Ne.symm hx])]
        ext w; simp [kvCrossExec, hx]
  · rintro e (rfl | rfl | rfl) x
    · rw [Event.wvalOf_init, OpSpec.expectedWval_init]
    · simp [Event.wvalOf_invoke, OpSpec.expectedWval_invoke, lwwKVSpec]
    · simp [Event.wvalOf_invoke, OpSpec.expectedWval_invoke, lwwKVSpec]

/-- `kvCrossExec` is valid under `(SC, mvrSpec)`. -/
private theorem kvCrossExec_valid_mvr_sc :
    OpSpec.IsValidExec ConsistencyModel.SC mvrSpec kvCrossExec := by
  rw [OpSpec.isValidExec_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro e (rfl | rfl | rfl)
    · exact OpSpec.memEvent_init _
    · exact (OpSpec.memEvent_invoke _ _ _ _ _).mpr trivial
    · exact (OpSpec.memEvent_invoke _ _ _ _ _).mpr trivial
  · rintro e (rfl | rfl | rfl) x
    · rw [OpSpec.rspec_init]; exact kvCrossExec.wr_init x
    · rw [OpSpec.rspec_invoke_of_not_reads mvrSpec (by simp [mvrSpec])]
      ext w; simp only [kvCrossExec, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, h, _⟩; exact kv_distinct.2.2 h
    · by_cases hx : x = 0
      · subst hx
        rw [OpSpec.rspec_invoke_of_reads mvrSpec (by simp [mvrSpec]),
          OpSpec.layerOrder_rel_ctxt, ConsistencyModel.ctxt_events]
        have hctxt : ConsistencyModel.ctxtSet ConsistencyModel.SC kvCrossExec 0 kvGet0 =
            {Event.init, kvPut0} := by
          ext w
          rw [ConsistencyModel.mem_ctxtSet_SC_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, _, har⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact (kvCrossExec.ar_irrefl kvGet0 har).elim
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, Event.writes_init 0, Or.inl ⟨rfl, Or.inr rfl⟩⟩
            · exact ⟨Or.inr (Or.inl rfl), by simp [Event.writes_invoke], Or.inr ⟨rfl, rfl⟩⟩
        rw [hctxt]
        change ({ w | (0 : ℕ) = 0 ∧ kvGet0 = kvGet0 ∧ w = kvPut0 } : Set _) =
          topLayers {Event.init, kvPut0} (OpSpec.execRel kvCrossExec LayerOrder.rbTrans) 1
        rw [OpSpec.execRel_rbTrans, topLayers_pair_one
          (fun a h ↦ kvCrossExec.ar_irrefl a (kvCrossExec.rb_transGen_sub_ar h))
          (Relation.TransGen.single (Or.inl ⟨rfl, Or.inl rfl⟩))
          (fun h ↦ by
            have har := kvCrossExec.rb_transGen_sub_ar h
            rcases har with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact kv_distinct.1 h1.symm
            · exact kv_distinct.2.1 h2)
          (fun _ _ _ ↦ Relation.TransGen.trans)]
        ext w; simp
      · rw [OpSpec.rspec_invoke_of_not_reads mvrSpec (by simp [mvrSpec, Ne.symm hx])]
        ext w; simp [kvCrossExec, hx]
  · rintro e (rfl | rfl | rfl) x
    · rw [Event.wvalOf_init, OpSpec.expectedWval_init]
    · simp [Event.wvalOf_invoke, OpSpec.expectedWval_invoke, mvrSpec]
    · simp [Event.wvalOf_invoke, OpSpec.expectedWval_invoke, mvrSpec]

/-- Any model `C'` equivalent w.r.t. `lwwKVSpec` to a model `C` with `RVC ≼ C ≼ SC` contains a
length-1 formula holding on `(kvCrossExec, 0, kvPut0, kvGet0)`, and therefore satisfies
`lwwKVSpec.WrCovered C'`. -/
theorem lwwKVSpec_wrCovered_of_equiv {C C' : ConsistencyModel}
    (hRVC : ConsistencyModel.IncludesRVC.{0, 0, 0, 0, 0} C)
    (hSC : ConsistencyModel.WeakerThan.{0, 0, 0, 0, 0} C ConsistencyModel.SC)
    (hEq : lwwKVSpec.ModelEquiv C' C) : lwwKVSpec.WrCovered C' := by
  have hValidC' : OpSpec.IsValidExec C' lwwKVSpec kvCrossExec :=
    (hEq.iff kvCrossExec).mpr (kvCrossExec_valid_lww hRVC hSC)
  have hwr0 := (OpSpec.isValidExec_iff.mp hValidC').2.1 kvGet0 (Or.inr (Or.inr rfl)) 0
  have hput_in : kvPut0 ∈ ConsistencyModel.ctxtSet C' kvCrossExec 0 kvGet0 := by
    have hmem : kvPut0 ∈ kvCrossExec.wr 0 kvGet0 := ⟨rfl, rfl, rfl⟩
    rw [hwr0] at hmem
    have hsub := lwwKVSpec.rspec_subset kvGet0 0 _ hmem
    rwa [ConsistencyModel.ctxt_events] at hsub
  rw [ConsistencyModel.mem_ctxtSet_iff] at hput_in
  rcases hput_in.2 with ⟨hInit, _, _⟩ | ⟨u, huC', huHolds⟩
  · exact (kv_distinct.1 hInit.symm).elim
  · obtain ⟨u₀, hu₀Unf, hu₀Holds⟩ := VisibilityFormula.holds_iff_exists_unfoldSimple.mp huHolds
    have hu₀Simple := VisibilityFormula.isSimple_of_mem_unfoldSimple hu₀Unf
    obtain ⟨f, hf0, hflast, hfAt⟩ := VisibilityFormula.holds_iff.mp hu₀Holds
    have hlen1 : u₀.rels.length = 1 := by
      have hpos : 0 < u₀.rels.length := by simpa [VisibilityFormula.len_eq] using u₀.len_pos
      by_contra hne
      have hge2 : 2 ≤ u₀.rels.length := by omega
      have h01 : kvCrossExec.ar (f 0) (f ⟨1, by omega⟩) :=
        VisibilityFormula.holdsAt_ar_of_lt hfAt (by change (0 : ℕ) < 1; omega)
      have h1n : kvCrossExec.ar (f ⟨1, by omega⟩) (f (Fin.last u₀.rels.length)) :=
        VisibilityFormula.holdsAt_ar_of_lt hfAt (by change 1 < u₀.rels.length; omega)
      rw [hf0] at h01
      rw [hflast] at h1n
      have hm1 : f ⟨1, by omega⟩ ∈ kvCrossExec.events :=
        VisibilityFormula.holdsAt_mem_events hfAt ⟨1, by omega⟩
      rcases hm1 with h1 | h1 | h1
      · rw [h1] at h01
        rcases h01 with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact kv_distinct.1 ha.symm
        · exact kv_distinct.2.1 hb
      · rw [h1] at h01; exact kvCrossExec.ar_irrefl _ h01
      · rw [h1] at h1n; exact kvCrossExec.ar_irrefl _ h1n
    have hb_ne_so : u₀.baseRelAt hu₀Simple ⟨0, by omega⟩ ≠ BaseRel.so := by
      intro hso
      have hstep := (VisibilityFormula.holdsAt_iff.mp hfAt).1 ⟨0, by omega⟩
      rw [VisibilityFormula.rels_eq_baseRelAt hu₀Simple ⟨0, by omega⟩, hso, RelExpr.eval_base,
        BaseRel.eval_so] at hstep
      have hc0 : (⟨0, by omega⟩ : Fin u₀.rels.length).castSucc = 0 := Fin.ext rfl
      rw [hc0, hf0] at hstep
      exact kv_distinct.1 hstep.1.symm
    have hxC_zero : ∀ j ∈ u₀.xConflict, j = 0 := by
      intro j hj
      by_contra hne
      have hjVal : j.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      have hjLast : j = Fin.last u₀.rels.length := Fin.ext (by
        have := j.isLt; simp [Fin.val_last]; omega)
      rw [hjLast] at hj
      have hW := (VisibilityFormula.holdsAt_iff.mp hfAt).2.1 _ hj
      rw [hflast] at hW
      simp [Event.writes_invoke] at hW
    have hany_zero : ∀ E ∈ u₀.anyConflicts, ∀ j ∈ E, j = 0 := by
      intro E hE j hj
      obtain ⟨y, hy⟩ := (VisibilityFormula.holdsAt_iff.mp hfAt).2.2 E hE
      by_contra hne
      have hjVal : j.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      have hjLast : j = Fin.last u₀.rels.length := Fin.ext (by
        have := j.isLt; simp [Fin.val_last]; omega)
      rw [hjLast] at hj
      have hW := hy _ hj
      rw [hflast] at hW
      simp [Event.writes_invoke] at hW
    rw [OpSpec.wrCovered_iff]
    intro ξ _ _ e he x w hw
    by_cases hwInit : w = Event.init
    · subst hwInit
      have hene : e ≠ Event.init := by
        intro hEq; subst hEq; rw [ξ.wr_init x] at hw; exact hw
      exact ConsistencyModel.init_mem_ctxtSet C' x he hene
    · refine ConsistencyModel.mem_ctxtSet_iff.mpr ⟨ξ.wr_subset x e hw, Or.inr ⟨u, huC', ?_⟩⟩
      apply VisibilityFormula.holds_iff_exists_unfoldSimple.mpr
      refine ⟨u₀, hu₀Unf, VisibilityFormula.holds_iff.mpr ?_⟩
      let g : Fin (u₀.rels.length + 1) → Event ℕ Bool KVOp ℕ ℕ := fun j ↦
        if j.val = 0 then w else e
      refine ⟨g, rfl, by simp [g, hlen1], VisibilityFormula.holdsAt_iff.mpr ⟨?_, ?_, ?_⟩⟩
      · intro i
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
        subst hi0
        rw [VisibilityFormula.rels_eq_baseRelAt hu₀Simple ⟨0, by omega⟩, RelExpr.eval_base]
        have hg0 : g (⟨0, by omega⟩ : Fin u₀.rels.length).castSucc = w := by simp [g]
        have hg1 : g (⟨0, by omega⟩ : Fin u₀.rels.length).succ = e := by simp [g]
        rw [hg0, hg1]
        cases hb : u₀.baseRelAt hu₀Simple ⟨0, by omega⟩ with
        | so => exact (hb_ne_so hb).elim
        | wr => rw [BaseRel.eval_wr, History.wrRel_iff]; exact ⟨x, hw⟩
        | rb => rw [BaseRel.eval_rb]; exact ξ.wr_sub_rb x w e hw
        | ar => rw [BaseRel.eval_ar]; exact ξ.rb_sub_ar _ _ (ξ.wr_sub_rb x w e hw)
      · intro j hj
        rw [hxC_zero j hj]
        simpa [g] using ξ.wr_writes x e w hw
      · intro E hE
        refine ⟨x, fun j hj ↦ ?_⟩
        rw [hany_zero E hE j hj]
        simpa [g] using ξ.wr_writes x e w hw

/-- `SC = {scFormula}` is in conflict-maximal normal form w.r.t. `lwwKVSpec`. -/
theorem lwwKVSpec_sc_isNormalForm : lwwKVSpec.IsNormalForm ConsistencyModel.SC := by
  rw [OpSpec.isNormalForm_iff]
  intro v hv
  have hvEq : v = ConsistencyModel.scFormula := ConsistencyModel.mem_SC_iff.mp hv
  subst hvEq
  have hValidSC : OpSpec.IsValidExec ConsistencyModel.SC lwwKVSpec kvCrossExec :=
    kvCrossExec_valid_lww
      (ConsistencyModel.includesRVC_iff.mpr
        (ConsistencyModel.rvc_weakerThan_cc.trans ConsistencyModel.cc_weakerThan_sc))
      (ConsistencyModel.weakerThan_refl _)
  refine ⟨ConsistencyModel.scFormula_isSimple, ?_, ?_⟩
  · -- Conflict-maximality of `scFormula` in `SC` on `lwwKVSpec`.
    rw [OpSpec.isConflictMaximal_iff]
    intro hEq
    have hValidC' := (hEq.iff kvCrossExec).mp hValidSC
    have hwr0 := (OpSpec.isValidExec_iff.mp hValidC').2.1 kvGet0 (Or.inr (Or.inr rfl)) 0
    have hput_in : kvPut0 ∈ ConsistencyModel.ctxtSet
        ((ConsistencyModel.SC \ {ConsistencyModel.scFormula}) ∪
          ConsistencyModel.scFormula.strictXStrengthenings) kvCrossExec 0 kvGet0 := by
      have hmem : kvPut0 ∈ kvCrossExec.wr 0 kvGet0 := ⟨rfl, rfl, rfl⟩
      rw [hwr0] at hmem
      have hsub := lwwKVSpec.rspec_subset kvGet0 0 _ hmem
      rwa [ConsistencyModel.ctxt_events] at hsub
    rw [ConsistencyModel.mem_ctxtSet_iff] at hput_in
    rcases hput_in.2 with ⟨hInit, _, _⟩ | ⟨u, hu, huHolds⟩
    · exact kv_distinct.1 hInit.symm
    · rcases hu with ⟨huSC, huNe⟩ | huStr
      · exact huNe (ConsistencyModel.mem_SC_iff.mp huSC)
      · obtain ⟨j, hjNot, rfl⟩ := VisibilityFormula.mem_strictXStrengthenings_iff.mp huStr
        obtain ⟨f, _, hflast, hfAt⟩ := VisibilityFormula.holds_iff.mp huHolds
        have hjLast : j = Fin.last ConsistencyModel.scFormula.rels.length := by
          have hjne0 : j.val ≠ 0 := fun h ↦
            hjNot ((Fin.ext h : j = 0) ▸ ConsistencyModel.scFormula.zero_mem_xConflict)
          have hlen := ConsistencyModel.scFormula_rels_length
          have hlt := j.isLt
          apply Fin.ext; simp [Fin.val_last]; omega
        have hjMem : j ∈ (ConsistencyModel.scFormula.addXConflict j).xConflict :=
          Finset.mem_insert_self j _
        have hW := (VisibilityFormula.holdsAt_iff.mp hfAt).2.1 j hjMem
        have hW' :
            (f (Fin.last (ConsistencyModel.scFormula.addXConflict j).rels.length)).writes 0 :=
          hjLast ▸ hW
        rw [hflast] at hW'
        simp [Event.writes_invoke] at hW'
  · -- Non-vacuity of `scFormula` in `SC` on `lwwKVSpec`.
    rw [OpSpec.isVacuous_iff]
    intro hVac
    have hValidEmpty := (hVac.iff kvCrossExec).mp hValidSC
    have hwr0 := (OpSpec.isValidExec_iff.mp hValidEmpty).2.1 kvGet0 (Or.inr (Or.inr rfl)) 0
    have hput_in : kvPut0 ∈ ConsistencyModel.ctxtSet
        (ConsistencyModel.SC \ {ConsistencyModel.scFormula}) kvCrossExec 0 kvGet0 := by
      have hmem : kvPut0 ∈ kvCrossExec.wr 0 kvGet0 := ⟨rfl, rfl, rfl⟩
      rw [hwr0] at hmem
      have hsub := lwwKVSpec.rspec_subset kvGet0 0 _ hmem
      rwa [ConsistencyModel.ctxt_events] at hsub
    rw [ConsistencyModel.mem_ctxtSet_iff] at hput_in
    rcases hput_in.2 with ⟨hInit, _, _⟩ | ⟨u, ⟨huSC, huNe⟩, _⟩
    · exact kv_distinct.1 hInit.symm
    · exact huNe (ConsistencyModel.mem_SC_iff.mp huSC)

/-- `SC = {scFormula}` is in conflict-maximal normal form w.r.t. `mvrSpec`. -/
theorem mvrSpec_sc_isNormalForm : mvrSpec.IsNormalForm ConsistencyModel.SC := by
  rw [OpSpec.isNormalForm_iff]
  intro v hv
  have hvEq : v = ConsistencyModel.scFormula := ConsistencyModel.mem_SC_iff.mp hv
  subst hvEq
  refine ⟨ConsistencyModel.scFormula_isSimple, ?_, ?_⟩
  · rw [OpSpec.isConflictMaximal_iff]
    intro hEq
    have hValidC' := (hEq.iff kvCrossExec).mp kvCrossExec_valid_mvr_sc
    have hwr0 := (OpSpec.isValidExec_iff.mp hValidC').2.1 kvGet0 (Or.inr (Or.inr rfl)) 0
    have hput_in : kvPut0 ∈ ConsistencyModel.ctxtSet
        ((ConsistencyModel.SC \ {ConsistencyModel.scFormula}) ∪
          ConsistencyModel.scFormula.strictXStrengthenings) kvCrossExec 0 kvGet0 := by
      have hmem : kvPut0 ∈ kvCrossExec.wr 0 kvGet0 := ⟨rfl, rfl, rfl⟩
      rw [hwr0] at hmem
      have hsub := mvrSpec.rspec_subset kvGet0 0 _ hmem
      rwa [ConsistencyModel.ctxt_events] at hsub
    rw [ConsistencyModel.mem_ctxtSet_iff] at hput_in
    rcases hput_in.2 with ⟨hInit, _, _⟩ | ⟨u, hu, huHolds⟩
    · exact kv_distinct.1 hInit.symm
    · rcases hu with ⟨huSC, huNe⟩ | huStr
      · exact huNe (ConsistencyModel.mem_SC_iff.mp huSC)
      · obtain ⟨j, hjNot, rfl⟩ := VisibilityFormula.mem_strictXStrengthenings_iff.mp huStr
        obtain ⟨f, _, hflast, hfAt⟩ := VisibilityFormula.holds_iff.mp huHolds
        have hjLast : j = Fin.last ConsistencyModel.scFormula.rels.length := by
          have hjne0 : j.val ≠ 0 := fun h ↦
            hjNot ((Fin.ext h : j = 0) ▸ ConsistencyModel.scFormula.zero_mem_xConflict)
          have hlen := ConsistencyModel.scFormula_rels_length
          have hlt := j.isLt
          apply Fin.ext; simp [Fin.val_last]; omega
        have hW := (VisibilityFormula.holdsAt_iff.mp hfAt).2.1 j (Finset.mem_insert_self j _)
        have hW' :
            (f (Fin.last (ConsistencyModel.scFormula.addXConflict j).rels.length)).writes 0 :=
          hjLast ▸ hW
        rw [hflast] at hW'
        simp [Event.writes_invoke] at hW'
  · rw [OpSpec.isVacuous_iff]
    intro hVac
    have hValidEmpty := (hVac.iff kvCrossExec).mp kvCrossExec_valid_mvr_sc
    have hwr0 := (OpSpec.isValidExec_iff.mp hValidEmpty).2.1 kvGet0 (Or.inr (Or.inr rfl)) 0
    have hput_in : kvPut0 ∈ ConsistencyModel.ctxtSet
        (ConsistencyModel.SC \ {ConsistencyModel.scFormula}) kvCrossExec 0 kvGet0 := by
      have hmem : kvPut0 ∈ kvCrossExec.wr 0 kvGet0 := ⟨rfl, rfl, rfl⟩
      rw [hwr0] at hmem
      have hsub := mvrSpec.rspec_subset kvGet0 0 _ hmem
      rwa [ConsistencyModel.ctxt_events] at hsub
    rw [ConsistencyModel.mem_ctxtSet_iff] at hput_in
    rcases hput_in.2 with ⟨hInit, _, _⟩ | ⟨u, ⟨huSC, huNe⟩, _⟩
    · exact kv_distinct.1 hInit.symm
    · exact huNe (ConsistencyModel.mem_SC_iff.mp huSC)

/-- `SC` is vacuously causal-suffix closed because `scFormula` has length `1` (`d_v = 1`), so it
has no arbitration-free suffix indices. -/
theorem sc_causalSuffixClosed : ConsistencyModel.CausalSuffixClosed ConsistencyModel.SC := by
  apply ConsistencyModel.causalSuffixClosed_of_basic
  intro v hv
  have hvEq : v = ConsistencyModel.scFormula := ConsistencyModel.mem_SC_iff.mp hv
  subst hvEq
  exact ConsistencyModel.scFormula_isBasic

/-- Every normal form `C'` of `SC` w.r.t. `lwwKVSpec` is semantically causal-suffix closed
(indeed, `C'` consists solely of a single length-1 `ar` formula equivalent to `scFormula`). -/
theorem lwwKVSpec_sc_normalForm_semCSC {C' : ConsistencyModel}
    (hNF : lwwKVSpec.IsNormalFormOf C' ConsistencyModel.SC) :
    ConsistencyModel.SemCausalSuffixClosed.{0, 0, 0, 0, 0} C' := by
  obtain ⟨hNF', hEq⟩ := OpSpec.isNormalFormOf_iff.mp hNF
  have hNotValidSC : ¬ OpSpec.IsValidExec ConsistencyModel.SC lwwKVSpec kvSplitExec := by
    intro hV
    have hwr0 := (OpSpec.isValidExec_iff.mp hV).2.1 kvGet0 (Or.inr (Or.inr rfl)) 0
    rw [OpSpec.rspec_invoke_of_reads lwwKVSpec (by simp [lwwKVSpec]),
      OpSpec.layerOrder_rel_ctxt, ConsistencyModel.ctxt_events] at hwr0
    dsimp only [lwwKVSpec] at hwr0
    rw [OpSpec.execRel_ar] at hwr0
    have hctxt : ConsistencyModel.ctxtSet ConsistencyModel.SC kvSplitExec 0 kvGet0 =
        {Event.init, kvPut0} := by
      ext w
      rw [ConsistencyModel.mem_ctxtSet_SC_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, _, har⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (kvSplitExec.ar_irrefl kvGet0 har).elim
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, Event.writes_init 0, Or.inl ⟨rfl, Or.inr rfl⟩⟩
        · exact ⟨Or.inr (Or.inl rfl), by simp [Event.writes_invoke], Or.inr ⟨rfl, rfl⟩⟩
    rw [hctxt, topLayers_pair_one kvSplitExec.ar_irrefl (Or.inl ⟨rfl, Or.inl rfl⟩)
      (by rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact kv_distinct.1 h1.symm
          · exact kv_distinct.2.1 h2)
      kvSplitExec.ar_trans] at hwr0
    have hmem : Event.init ∈ kvSplitExec.wr 0 kvGet0 := ⟨rfl, rfl, rfl⟩
    rw [hwr0, Set.mem_singleton_iff] at hmem
    exact kv_distinct.1 hmem
  have hNotValidC' : ¬ OpSpec.IsValidExec C' lwwKVSpec kvSplitExec :=
    fun h ↦ hNotValidSC ((hEq.iff kvSplitExec).mp h)
  have hput_in : kvPut0 ∈ ConsistencyModel.ctxtSet C' kvSplitExec 0 kvGet0 := by
    by_contra hnot
    apply hNotValidC'
    rw [OpSpec.isValidExec_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro e (rfl | rfl | rfl)
      · exact OpSpec.memEvent_init _
      · exact (OpSpec.memEvent_invoke _ _ _ _ _).mpr trivial
      · exact (OpSpec.memEvent_invoke _ _ _ _ _).mpr trivial
    · rintro e (rfl | rfl | rfl) x
      · rw [OpSpec.rspec_init]; exact kvSplitExec.wr_init x
      · rw [OpSpec.rspec_invoke_of_not_reads lwwKVSpec (by simp [lwwKVSpec])]
        ext w; simp only [kvSplitExec, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, h, _⟩; exact kv_distinct.2.2 h
      · by_cases hx : x = 0
        · subst hx
          rw [OpSpec.rspec_invoke_of_reads lwwKVSpec (by simp [lwwKVSpec]),
            OpSpec.layerOrder_rel_ctxt, ConsistencyModel.ctxt_events]
          dsimp only [lwwKVSpec]
          rw [OpSpec.execRel_ar]
          have hctxt1 : ConsistencyModel.ctxtSet C' kvSplitExec 0 kvGet0 = {Event.init} := by
            ext w
            constructor
            · intro hw
              rw [ConsistencyModel.mem_ctxtSet_iff] at hw
              rcases hw.1 with rfl | rfl | rfl
              · exact Set.mem_singleton _
              · exact (hnot (ConsistencyModel.mem_ctxtSet_iff.mpr hw)).elim
              · rcases hw.2 with ⟨hInit, _, _⟩ | ⟨u, _, huH⟩
                · exact (kv_distinct.2.1 hInit.symm).elim
                · exact (kvSplitExec.ar_irrefl kvGet0
                    (VisibilityFormula.holds_basic_facts huH).2.2.2).elim
            · rintro rfl
              exact ConsistencyModel.init_mem_ctxtSet C' 0 (Or.inr (Or.inr rfl))
                kv_distinct.2.1.symm
          rw [hctxt1]
          have htop1 : topLayers ({Event.init} : Set (Event ℕ Bool KVOp ℕ ℕ)) kvSplitExec.ar 1 =
              {Event.init} := by
            ext a
            rw [mem_topLayers_iff, Set.mem_singleton_iff]
            constructor
            · exact fun h ↦ h.1
            · rintro rfl
              refine ⟨rfl, ?_⟩
              have hlay := layer_eq_one_of_maximal (Set.finite_singleton Event.init)
                (fun x _ ↦ kvSplitExec.ar_irrefl x) (fun x _ y _ z _ ↦ kvSplitExec.ar_trans x y z)
                rfl (by rintro b rfl; exact kvSplitExec.ar_irrefl _)
              rw [hlay]; exact le_rfl
          rw [htop1]
          ext w; simp [kvSplitExec]
        · rw [OpSpec.rspec_invoke_of_not_reads lwwKVSpec (by simp [lwwKVSpec, Ne.symm hx])]
          ext w; simp [kvSplitExec, hx]
    · rintro e (rfl | rfl | rfl) x
      · rw [Event.wvalOf_init, OpSpec.expectedWval_init]
      · simp [Event.wvalOf_invoke, OpSpec.expectedWval_invoke, lwwKVSpec]
      · simp [Event.wvalOf_invoke, OpSpec.expectedWval_invoke, lwwKVSpec]
  rw [ConsistencyModel.mem_ctxtSet_iff] at hput_in
  rcases hput_in.2 with ⟨hInit, _, _⟩ | ⟨u, huC', huHolds⟩
  · exact (kv_distinct.1 hInit.symm).elim
  · have huSimple := ((OpSpec.isNormalForm_iff.mp hNF') u huC').1
    obtain ⟨f, hf0, hflast, hfAt⟩ := VisibilityFormula.holds_iff.mp huHolds
    have hulen1 : u.rels.length = 1 := by
      have hpos : 0 < u.rels.length := by simpa [VisibilityFormula.len_eq] using u.len_pos
      by_contra hne
      have hge2 : 2 ≤ u.rels.length := by omega
      have h01 : kvSplitExec.ar (f 0) (f ⟨1, by omega⟩) :=
        VisibilityFormula.holdsAt_ar_of_lt hfAt (by change (0 : ℕ) < 1; omega)
      have h1n : kvSplitExec.ar (f ⟨1, by omega⟩) (f (Fin.last u.rels.length)) :=
        VisibilityFormula.holdsAt_ar_of_lt hfAt (by change 1 < u.rels.length; omega)
      rw [hf0] at h01; rw [hflast] at h1n
      rcases VisibilityFormula.holdsAt_mem_events hfAt ⟨1, by omega⟩ with h1 | h1 | h1
      · rw [h1] at h01
        rcases h01 with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact kv_distinct.1 ha.symm
        · exact kv_distinct.2.1 hb
      · rw [h1] at h01; exact kvSplitExec.ar_irrefl _ h01
      · rw [h1] at h1n; exact kvSplitExec.ar_irrefl _ h1n
    have hub_ar : u.baseRelAt huSimple ⟨0, by omega⟩ = BaseRel.ar := by
      have hstep := (VisibilityFormula.holdsAt_iff.mp hfAt).1 ⟨0, by omega⟩
      rw [VisibilityFormula.rels_eq_baseRelAt huSimple ⟨0, by omega⟩, RelExpr.eval_base] at hstep
      have hc0 : (⟨0, by omega⟩ : Fin u.rels.length).castSucc = 0 := Fin.ext rfl
      have hc1 : (⟨0, by omega⟩ : Fin u.rels.length).succ = Fin.last u.rels.length :=
        Fin.ext (by simp [Fin.val_last]; omega)
      rw [hc0, hc1, hf0, hflast] at hstep
      cases hb : u.baseRelAt huSimple ⟨0, by omega⟩ with
      | ar => rfl
      | so => rw [hb, BaseRel.eval_so] at hstep; exact (kv_distinct.1 hstep.1.symm).elim
      | rb => rw [hb, BaseRel.eval_rb] at hstep; exact (kv_distinct.1 hstep.1.symm).elim
      | wr =>
        rw [hb, BaseRel.eval_wr, History.wrRel_iff] at hstep
        obtain ⟨x, _, _, hInit⟩ := hstep
        exact (kv_distinct.1 hInit.symm).elim
    have huxC : ∀ j ∈ u.xConflict, j = 0 := by
      intro j hj
      by_contra hne
      have hjVal : j.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      have hjLast : j = Fin.last u.rels.length := Fin.ext (by
        have := j.isLt; simp [Fin.val_last]; omega)
      rw [hjLast] at hj
      have hW := (VisibilityFormula.holdsAt_iff.mp hfAt).2.1 _ hj
      rw [hflast] at hW; simp [Event.writes_invoke] at hW
    have huAny : ∀ E ∈ u.anyConflicts, ∀ j ∈ E, j = 0 := by
      intro E hE j hj
      obtain ⟨y, hy⟩ := (VisibilityFormula.holdsAt_iff.mp hfAt).2.2 E hE
      by_contra hne
      have hjVal : j.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      have hjLast : j = Fin.last u.rels.length := Fin.ext (by
        have := j.isLt; simp [Fin.val_last]; omega)
      rw [hjLast] at hj
      have hW := hy _ hj
      rw [hflast] at hW; simp [Event.writes_invoke] at hW
    have hu_holds_all : ∀ {Id' Rep' Op' Obj' Val' : Type}
        (ξ : AbstractExecution Id' Rep' Op' Obj' Val') (x : Obj')
        (w e : Event Id' Rep' Op' Obj' Val'),
        w.writes x → ξ.ar w e → u.holds ξ x w e := by
      intro Id' Rep' Op' Obj' Val' ξ x w e hwW har
      rw [VisibilityFormula.holds_iff]
      let g : Fin (u.rels.length + 1) → Event Id' Rep' Op' Obj' Val' :=
        fun j ↦ if j.val = 0 then w else e
      refine ⟨g, rfl, by simp [g, hulen1], VisibilityFormula.holdsAt_iff.mpr ⟨?_, ?_, ?_⟩⟩
      · intro i
        have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by have := i.isLt; omega)
        subst hi0
        rw [VisibilityFormula.rels_eq_baseRelAt huSimple ⟨0, by omega⟩, hub_ar, RelExpr.eval_base,
          BaseRel.eval_ar]
        simpa [g] using har
      · intro j hj; rw [huxC j hj]; simpa [g] using hwW
      · intro E hE; exact ⟨x, fun j hj ↦ by rw [huAny E hE j hj]; simpa [g] using hwW⟩
    rw [ConsistencyModel.semCausalSuffixClosed_iff]
    intro Id' Rep' Op' Obj' Val' ξ x v hvC' hsimp har f' _ j hj
    have hv_eq_u : v = u := by
      by_contra hvne
      have hvNonVac := ((OpSpec.isNormalForm_iff.mp hNF') v hvC').2.2
      rw [OpSpec.isVacuous_iff] at hvNonVac
      apply hvNonVac
      apply OpSpec.modelEquiv_of_ctxtSet_eq
      intro ξ₁ x₁ e₁
      ext w₁
      simp only [ConsistencyModel.mem_ctxtSet_iff]
      constructor
      · rintro ⟨hwE, hinit | ⟨w', hw', hwH⟩⟩
        · exact ⟨hwE, Or.inl hinit⟩
        · have hfacts := VisibilityFormula.holds_basic_facts hwH
          exact ⟨hwE, Or.inr ⟨u, ⟨huC', Ne.symm hvne⟩,
            hu_holds_all ξ₁ x₁ w₁ e₁ hfacts.2.2.1 hfacts.2.2.2⟩⟩
      · rintro ⟨hwE, hinit | ⟨w', hw', hwH⟩⟩
        · exact ⟨hwE, Or.inl hinit⟩
        · exact ⟨hwE, Or.inr ⟨w', hw'.1, hwH⟩⟩
    subst hv_eq_u
    have hjm := VisibilityFormula.mem_arFreeSuffixIndices_iff.mp hj
    have hd1 : 1 ≤ v.lastArIdx hsimp har := VisibilityFormula.lastArIdx_pos hsimp har
    omega

/-- **Concrete Corollary (`CC` on `LWW-KV`)**: `LWW-KV` admits an available `CC`-implementation. -/
theorem lww_cc_available : ∃ I, IsAvailableImpl ConsistencyModel.CC lwwKVSpec I :=
  ⟨ccImpl lwwKVSpec, ccImpl_isAvailableImpl_cc lwwKVSpec⟩

/-- **Concrete Corollary (`RVC` on `LWW-KV`)**: `LWW-KV` admits an available
`RVC`-implementation. -/
theorem lww_rvc_available : ∃ I, IsAvailableImpl ConsistencyModel.RVC lwwKVSpec I :=
  ⟨ccImpl lwwKVSpec, isAvailableImpl_iff.mpr
    ⟨(ccImpl_isValid_cc lwwKVSpec).of_weaker
      (ConsistencyModel.includesRVC_iff.mpr (ConsistencyModel.weakerThan_refl _))
      ConsistencyModel.rvc_weakerThan_cc, ccImpl_isAvailable lwwKVSpec⟩⟩

/-- **Concrete Corollary & Joint Witness for Lemma 8.2 (`SC` on `LWW-KV`)**:
`LWW-KV` admits NO available `SC`-implementation. -/
theorem lww_sc_not_available : ¬ ∃ I, IsAvailableImpl ConsistencyModel.SC lwwKVSpec I :=
  no_available_impl_with_ar_of_causalSuffixClosed lwwKVSpec_sym lwwKVSpec_correctors
    (ConsistencyModel.includesRVC_iff.mpr
      (ConsistencyModel.rvc_weakerThan_cc.trans ConsistencyModel.cc_weakerThan_sc))
    sc_causalSuffixClosed
    (ConsistencyModel.mem_SC_iff.mpr rfl)
    ConsistencyModel.scFormula_isSimple
    ((OpSpec.isNormalForm_iff.mp lwwKVSpec_sc_isNormalForm) _
      (ConsistencyModel.mem_SC_iff.mpr rfl)).2.1
    ((OpSpec.isNormalForm_iff.mp lwwKVSpec_sc_isNormalForm) _
      (ConsistencyModel.mem_SC_iff.mpr rfl)).2.2
    ConsistencyModel.scFormula_not_isArbitrationFree

/-- **Joint-Hypothesis Non-Vacuity Witness for Theorem 8.1 (`afc_theorem`) on `(SC, LWW-KV)`**:
all hypotheses of `afc_theorem` hold unconditionally on `(SC, lwwKVSpec)`. -/
theorem lww_afc_sc :
    lwwKVSpec.IsArbitrationFree ConsistencyModel.SC ↔
      ∃ I, IsAvailableImpl ConsistencyModel.SC lwwKVSpec I :=
  afc_theorem lwwKVSpec_sym lwwKVSpec_correctors
    (ConsistencyModel.includesRVC_iff.mpr
      (ConsistencyModel.rvc_weakerThan_cc.trans ConsistencyModel.cc_weakerThan_sc))
    (fun _ hEq ↦ lwwKVSpec_wrCovered_of_equiv
      (ConsistencyModel.includesRVC_iff.mpr
        (ConsistencyModel.rvc_weakerThan_cc.trans ConsistencyModel.cc_weakerThan_sc))
      (ConsistencyModel.weakerThan_refl _) hEq)
    (fun _ hNF ↦ lwwKVSpec_sc_normalForm_semCSC hNF)

/-- `SC` is NOT arbitration-free w.r.t. `lwwKVSpec` (direct consequence of `lww_afc_sc` and
`lww_sc_not_available`). -/
theorem lww_sc_not_arbitrationFree : ¬ lwwKVSpec.IsArbitrationFree ConsistencyModel.SC :=
  fun h ↦ lww_sc_not_available (lww_afc_sc.mp h)

/-- `CC` IS arbitration-free w.r.t. `lwwKVSpec`. -/
theorem lww_cc_arbitrationFree : lwwKVSpec.IsArbitrationFree ConsistencyModel.CC := by
  obtain ⟨C', hNF, hAF⟩ := lwwKVSpec.exists_normalForm (C := ConsistencyModel.CC) (fun _ hEq ↦
    lwwKVSpec_wrCovered_of_equiv
      (ConsistencyModel.includesRVC_iff.mpr ConsistencyModel.rvc_weakerThan_cc)
      ConsistencyModel.cc_weakerThan_sc hEq)
  refine OpSpec.isArbitrationFree_iff.mpr ⟨C', hNF, hAF ?_⟩
  intro v hv
  rw [ConsistencyModel.mem_CC_iff.mp hv]
  exact ConsistencyModel.ccFormula_isArbitrationFree

/-- `RVC` IS arbitration-free w.r.t. `lwwKVSpec`. -/
theorem lww_rvc_arbitrationFree : lwwKVSpec.IsArbitrationFree ConsistencyModel.RVC := by
  obtain ⟨C', hNF, hAF⟩ := lwwKVSpec.exists_normalForm (C := ConsistencyModel.RVC) (fun _ hEq ↦
    lwwKVSpec_wrCovered_of_equiv
      (ConsistencyModel.includesRVC_iff.mpr (ConsistencyModel.weakerThan_refl _))
      (ConsistencyModel.rvc_weakerThan_cc.trans ConsistencyModel.cc_weakerThan_sc) hEq)
  refine OpSpec.isArbitrationFree_iff.mpr ⟨C', hNF, hAF ?_⟩
  intro v hv
  rw [ConsistencyModel.mem_RVC_iff.mp hv]
  exact ConsistencyModel.rvcFormula_isArbitrationFree

/-- **Joint-Hypothesis Witness for Corollary 8.3 (`cc_strongest_available`) on `LWW-KV`**:
`CC` admits an available implementation and is the strongest available consistency model for
`lwwKVSpec`. -/
theorem lww_cc_strongest :
    (∃ I, IsAvailableImpl ConsistencyModel.CC lwwKVSpec I) ∧
    (∀ C : ConsistencyModel,
      ConsistencyModel.IncludesRVC.{0, 0, 0, 0, 0} C →
      (∀ C', lwwKVSpec.ModelEquiv C' C → lwwKVSpec.WrCovered C') →
      (∀ C', lwwKVSpec.IsNormalFormOf C' C →
        ConsistencyModel.SemCausalSuffixClosed.{0, 0, 0, 0, 0} C') →
      (∃ I, IsAvailableImpl C lwwKVSpec I) →
      (∃ C', lwwKVSpec.IsNormalFormOf C' C ∧
        ConsistencyModel.WeakerThan.{0, 0, 0, 0, 0} C' ConsistencyModel.CC) ∧
      (∀ ξ : AbstractExecution ℕ Bool KVOp ℕ ℕ,
        OpSpec.IsValidExec ConsistencyModel.CC lwwKVSpec ξ →
        OpSpec.IsValidExec C lwwKVSpec ξ)) :=
  cc_strongest_available lwwKVSpec_sym lwwKVSpec_correctors

/-- **Concrete Corollary (`CC` on `MVR`)**: `MVR` admits an available `CC`-implementation. -/
theorem mvr_cc_available : ∃ I, IsAvailableImpl ConsistencyModel.CC mvrSpec I :=
  ⟨ccImpl mvrSpec, ccImpl_isAvailableImpl_cc mvrSpec⟩

/-- **Concrete Corollary (`SC` on `MVR`)**: `MVR` admits NO available `SC`-implementation. -/
theorem mvr_sc_not_available : ¬ ∃ I, IsAvailableImpl ConsistencyModel.SC mvrSpec I :=
  no_available_impl_with_ar_of_causalSuffixClosed mvrSpec_sym mvrSpec_correctors
    (ConsistencyModel.includesRVC_iff.mpr
      (ConsistencyModel.rvc_weakerThan_cc.trans ConsistencyModel.cc_weakerThan_sc))
    sc_causalSuffixClosed
    (ConsistencyModel.mem_SC_iff.mpr rfl)
    ConsistencyModel.scFormula_isSimple
    ((OpSpec.isNormalForm_iff.mp mvrSpec_sc_isNormalForm) _
      (ConsistencyModel.mem_SC_iff.mpr rfl)).2.1
    ((OpSpec.isNormalForm_iff.mp mvrSpec_sc_isNormalForm) _
      (ConsistencyModel.mem_SC_iff.mpr rfl)).2.2
    ConsistencyModel.scFormula_not_isArbitrationFree

/-- **Concrete Corollary (`CC` on `FAA`)**: `FAA` admits an available `CC`-implementation. -/
theorem faa_cc_available : ∃ I, IsAvailableImpl ConsistencyModel.CC faaSpec I :=
  ⟨ccImpl faaSpec, ccImpl_isAvailableImpl_cc faaSpec⟩

/-- **Concrete Corollary (`CC` on `Counter`)**: `Counter` admits an available
`CC`-implementation. -/
theorem counter_cc_available : ∃ I, IsAvailableImpl ConsistencyModel.CC counterSpec I :=
  ⟨ccImpl counterSpec, ccImpl_isAvailableImpl_cc counterSpec⟩

/-- **Concrete Corollary (`CC` on `MultiObj-KV`)**: `MultiObj-KV` admits an available
`CC`-implementation. -/
theorem multiObj_cc_available : ∃ I, IsAvailableImpl ConsistencyModel.CC multiObjKVSpec I :=
  ⟨ccImpl multiObjKVSpec, ccImpl_isAvailableImpl_cc multiObjKVSpec⟩

end WitnessesAndCorollaries

end Papers.arxiv_2510_21304
