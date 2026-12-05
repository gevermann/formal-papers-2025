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

public import Papers.arxiv_2510_21304.CausalStorage
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Basic

/-!
# Operational Symmetry, Execution Correctors, and Two-Replica Dekker Schedules

This module formalizes the Section 7.2 operational assumptions on `OpSpec` and the two-replica
client program construction used in the proof of Lemma 8.2 (`lemma:cons-available:3-1`) of
Attiya, Enea, and Román-Calvo, *Arbitration-Free Consistency is Available (and Vice Versa)*
(`arXiv:2510.21304`):

- Deterministic single-replica causal execution `localRun O r ids ops` and its agreement with any
  receive-free `CC`-valid abstract execution (`localRun_eq_of_cc_valid`).
- `ObjSymmetry O`: object-permutation equivariance and finite object footprints (Section 7.2).
- `UnconditionalWrites O` and `HasExecutionCorrectors O sym`: execution-corrector schedules
  (`A_i^{x_l}` in `main.tex:1199`), with `HasExecutionCorrectors.of_unconditional` for all
  unconditional operation specifications.
- `exists_disjoint_perm`: existence of an object permutation separating any finite footprint from
  itself over an infinite object domain.
- `twoReplicaProgram`: finite, output-receptive, unique-ID two-replica `Program O` executing
  prescribed operation schedules on two distinct replicas `r₀ ≠ r₁`, together with the structural
  characterization of any `CC`-valid abstract execution induced by a receive-free terminal trace.

## Main definitions

- `localRun`: deterministic sequential single-replica execution under causal consistency.
- `ObjSymmetry`: object-permutation symmetry and finite footprints for an `OpSpec`.
- `UnconditionalWrites`, `HasExecutionCorrectors`: write unconditionality and execution correctors.
- `twoReplicaProgram`: two-replica finite program running schedules `sched₀` and `sched₁`.

## Main results

- `localRun_eq_of_cc_valid`: receive-free `CC`-valid executions match `localRun` on each replica.
- `HasExecutionCorrectors.of_unconditional`: unconditional specs admit trivial empty correctors.
- `exists_disjoint_perm`: finite object sets admit disjointly-shifting permutations.
- `twoReplicaProgram_terminal_exec`: exact event, session-order, and `wr` characterization of
  receive-free terminal executions of `twoReplicaProgram`.
-/

public section

namespace Papers.arxiv_2510_21304

universe u₁ u₂ u₃ u₄ u₅

section LocalRun

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- Chronological order on a replica's executed event list `l` with `Event.init` as minimum. -/
def localOrd (l : List (Event Id Rep Op Obj Val))
    (a b : Event Id Rep Op Obj Val) : Prop :=
  (a = Event.init ∧ b ∈ l) ∨
  ∃ (i j : Fin l.length), i.val < j.val ∧ l[i] = a ∧ l[j] = b

/-- Local write set on object `x` for a replica prefix `l`. -/
def localWriteSet (l : List (Event Id Rep Op Obj Val)) (x : Obj) :
    Set (Event Id Rep Op Obj Val) :=
  { w | (w = Event.init ∨ w ∈ l) ∧ w.writes x }

/-- Local `wr` set computed for operation `op` after replica prefix `l`. -/
def localWrMap (O : OpSpec Id Rep Op Obj Val) (l : List (Event Id Rep Op Obj Val))
    (op : Op) (x : Obj) : Set (Event Id Rep Op Obj Val) :=
  { w | O.readsOp op x ∧ w ∈ topLayers (localWriteSet l x) (localOrd l) O.layerBound }

/-- Local written-value function computed for operation `op` after replica prefix `l`. -/
def localWval (O : OpSpec Id Rep Op Obj Val) (l : List (Event Id Rep Op Obj Val))
    (op : Op) (x : Obj) : Option Val :=
  O.wspec op x (O.extract op x
    { p | p.1 ∈ localWrMap O l op x ∧ p.1.wvalOf O.initVal x = some p.2 })

/-- Single deterministic local execution step on replica `r`. -/
def localStep (O : OpSpec Id Rep Op Obj Val) (r : Rep) (id : Id) (op : Op)
    (acc : List (Event Id Rep Op Obj Val)) : Event Id Rep Op Obj Val :=
  Event.invoke id r op (localWval O acc op)

/-- Tail-recursive accumulator for `localRun`. -/
def localRunFrom (O : OpSpec Id Rep Op Obj Val) (r : Rep) (ids : ℕ → Id) :
    ℕ → List (Event Id Rep Op Obj Val) → List Op → List (Event Id Rep Op Obj Val)
  | _, acc, [] => acc
  | idx, acc, op :: rest =>
    localRunFrom O r ids (idx + 1) (acc ++ [localStep O r (ids idx) op acc]) rest

/-- Deterministic sequential single-replica execution of `ops` on replica `r` with IDs `ids`
under causal consistency (where each event sees only its own replica's prefix). -/
def localRun (O : OpSpec Id Rep Op Obj Val) (r : Rep) (ids : ℕ → Id) (ops : List Op) :
    List (Event Id Rep Op Obj Val) :=
  localRunFrom O r ids 0 [] ops

private theorem localRunFrom_length (O : OpSpec Id Rep Op Obj Val) (r : Rep) (ids : ℕ → Id) :
    ∀ (idx : ℕ) (acc : List (Event Id Rep Op Obj Val)) (ops : List Op),
      (localRunFrom O r ids idx acc ops).length = acc.length + ops.length := by
  intro idx acc ops
  induction ops generalizing idx acc with
  | nil => simp [localRunFrom]
  | cons op rest ih =>
    simp only [localRunFrom, List.length_cons]
    rw [ih, List.length_append, List.length_singleton]
    omega

/-- `localRun` produces exactly one event per operation in `ops`. -/
@[simp]
theorem localRun_length (O : OpSpec Id Rep Op Obj Val) (r : Rep) (ids : ℕ → Id) (ops : List Op) :
    (localRun O r ids ops).length = ops.length := by
  simpa [localRun] using localRunFrom_length O r ids 0 [] ops

private theorem localRunFrom_prefix (O : OpSpec Id Rep Op Obj Val) (r : Rep) (ids : ℕ → Id) :
    ∀ (idx : ℕ) (acc : List (Event Id Rep Op Obj Val)) (ops : List Op)
      (k : ℕ) (hk : k < acc.length),
      (localRunFrom O r ids idx acc ops)[k]'(by rw [localRunFrom_length]; omega) = acc[k]'hk := by
  intro idx acc ops
  induction ops generalizing idx acc with
  | nil => intro k hk; rfl
  | cons op rest ih =>
    intro k hk
    have hk' : k < (acc ++ [localStep O r (ids idx) op acc]).length := by
      rw [List.length_append, List.length_singleton]; omega
    simp only [localRunFrom]
    rw [ih (idx + 1) (acc ++ [localStep O r (ids idx) op acc]) k hk', List.getElem_append_left hk]

private theorem localRunFrom_getElem (O : OpSpec Id Rep Op Obj Val) (r : Rep) (ids : ℕ → Id) :
    ∀ (idx : ℕ) (acc : List (Event Id Rep Op Obj Val)) (ops : List Op)
      (k : ℕ) (hk : k < ops.length),
      (localRunFrom O r ids idx acc ops)[acc.length + k]'(by rw [localRunFrom_length]; omega) =
      Event.invoke (ids (idx + k)) r (ops[k]'hk)
        (localWval O ((localRunFrom O r ids idx acc ops).take (acc.length + k)) (ops[k]'hk)) := by
  intro idx acc ops
  induction ops generalizing idx acc with
  | nil => intro k hk; exact (Nat.not_lt_zero _ hk).elim
  | cons op rest ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero, localRunFrom]
      have hlen : acc.length < (acc ++ [localStep O r (ids idx) op acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [localRunFrom_prefix O r ids (idx + 1) (acc ++ [localStep O r (ids idx) op acc]) rest
        acc.length hlen]
      have hget : (acc ++ [localStep O r (ids idx) op acc])[acc.length]'hlen =
          localStep O r (ids idx) op acc := by
        rw [List.getElem_append_right le_rfl]; simp
      rw [hget]
      have htake : (localRunFrom O r ids (idx + 1) (acc ++ [localStep O r (ids idx) op acc])
          rest).take acc.length = acc := by
        apply List.ext_getElem
        · rw [List.length_take, localRunFrom_length, List.length_append, List.length_singleton]
          omega
        · intro j hj₁ hj₂
          rw [List.getElem_take]
          have hj' : j < (acc ++ [localStep O r (ids idx) op acc]).length := by
            rw [List.length_append, List.length_singleton]; omega
          rw [localRunFrom_prefix O r ids (idx + 1) (acc ++ [localStep O r (ids idx) op acc]) rest
            j hj', List.getElem_append_left hj₂]
      rw [htake]
      rfl
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      have hEq1 :
          acc.length + (k' + 1) = (acc ++ [localStep O r (ids idx) op acc]).length + k' := by
        rw [List.length_append, List.length_singleton]; omega
      have hEq2 : idx + (k' + 1) = (idx + 1) + k' := by omega
      simp only [localRunFrom, List.getElem_cons_succ]
      have hih := ih (idx + 1) (acc ++ [localStep O r (ids idx) op acc]) k' hk'
      convert hih using 1
      · congr 1
      · rw [hEq2, hEq1]

/-- Explicit characterization of the `k`-th event of `localRun O r ids ops`. -/
theorem localRun_getElem (O : OpSpec Id Rep Op Obj Val) (r : Rep) (ids : ℕ → Id) (ops : List Op)
    (k : ℕ) (hk : k < ops.length) :
    (localRun O r ids ops)[k]'(by rw [localRun_length]; exact hk) =
      Event.invoke (ids k) r (ops[k]'hk)
        (localWval O ((localRun O r ids ops).take k) (ops[k]'hk)) := by
  simpa [localRun] using localRunFrom_getElem O r ids 0 [] ops k hk

/-- Every event in `localRun O r ids ops` is an invocation on replica `r`. -/
theorem localRun_rep_eq (O : OpSpec Id Rep Op Obj Val) (r : Rep) (ids : ℕ → Id) (ops : List Op)
    {e : Event Id Rep Op Obj Val} (he : e ∈ localRun O r ids ops) : e.rep? = some r := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  have hk' : k < ops.length := by rwa [localRun_length] at hk
  rw [localRun_getElem O r ids ops k hk', Event.rep?_invoke]

/-- Every event in `localRun O r ids ops` is non-initial. -/
theorem localRun_ne_init (O : OpSpec Id Rep Op Obj Val) (r : Rep) (ids : ℕ → Id) (ops : List Op)
    {e : Event Id Rep Op Obj Val} (he : e ∈ localRun O r ids ops) : e ≠ Event.init := by
  intro hEq
  have hrep := localRun_rep_eq O r ids ops he
  rw [hEq, Event.rep?_init] at hrep
  cases hrep

/-- In any receive-free `CC`-valid execution `ξ`, the chronological list `E` of all events on
replica `r` coincides identically with `localRun O r ids ops`. -/
theorem localRun_eq_of_cc_valid {O : OpSpec Id Rep Op Obj Val}
    {ξ : AbstractExecution Id Rep Op Obj Val}
    (hCC : OpSpec.IsValidExec ConsistencyModel.CC O ξ) (hrb : ξ.rb = ξ.so)
    (r : Rep) (ids : ℕ → Id) (ops : List Op) (E : List (Event Id Rep Op Obj Val))
    (hlen : E.length = ops.length)
    (hmem : ∀ e, e ∈ E ↔ e ∈ ξ.events ∧ e.rep? = some r)
    (hso : ∀ (i j : Fin E.length), i.val < j.val ↔ ξ.so E[i] E[j])
    (hinv : ∀ (k : ℕ) (hk : k < ops.length),
      ∃ w : Obj → Option Val, E[k]'(hlen ▸ hk) = Event.invoke (ids k) r (ops[k]'hk) w) :
    E = localRun O r ids ops := by
  have htg_so : ∀ {a b}, Relation.TransGen ξ.so a b → ξ.so a b := by
    intro a b h
    induction h with
    | single h' => exact h'
    | tail _ h' ih => exact ξ.so_trans _ _ _ ih h'
  apply List.ext_getElem (by rw [hlen, localRun_length])
  intro k hk₁ hk₂
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk_ops : k < ops.length := hlen ▸ hk₁
    obtain ⟨w, hEk⟩ := hinv k hk_ops
    have htake : E.take k = (localRun O r ids ops).take k := by
      apply List.ext_getElem
      · rw [List.length_take, List.length_take, hlen, localRun_length]
      · intro j hj₁ hj₂
        have hjlt : j < k := lt_of_lt_of_le hj₁ (List.length_take_le _ _)
        rw [List.getElem_take, List.getElem_take]
        exact ih j hjlt (lt_trans hjlt hk₁) (lt_trans hjlt hk₂)
    rw [hEk, localRun_getElem O r ids ops k hk_ops, ← htake]
    congr 1
    funext x
    have hEk_mem : Event.invoke (ids k) r (ops[k]'hk_ops) w ∈ ξ.events :=
      ((hmem _).mp (hEk ▸ List.getElem_mem hk₁)).1
    have hCC' := OpSpec.isValidExec_iff.mp hCC
    have hwval := hCC'.2.2 _ hEk_mem x
    rw [Event.wvalOf_invoke, OpSpec.expectedWval_invoke] at hwval
    rw [hwval, localWval]
    congr 2
    ext p
    rw [OpSpec.mem_readPairs_iff]
    suffices hwrEq : ξ.wr x (Event.invoke (ids k) r (ops[k]'hk_ops) w) =
        localWrMap O (E.take k) (ops[k]'hk_ops) x by
      rw [hwrEq]; rfl
    rw [hCC'.2.1 _ hEk_mem x]
    by_cases hread : O.readsOp (ops[k]'hk_ops) x
    · rw [OpSpec.rspec_invoke_of_reads O hread, OpSpec.layerOrder_rel_ctxt,
        ConsistencyModel.ctxt_events]
      have hccEq : localWrMap O (E.take k) (ops[k]'hk_ops) x =
          topLayers (localWriteSet (E.take k) x) (localOrd (E.take k)) O.layerBound := by
        ext u; simp [localWrMap, hread]
      rw [hccEq]
      have hset : ConsistencyModel.ctxtSet ConsistencyModel.CC ξ x
          (Event.invoke (ids k) r (ops[k]'hk_ops) w) = localWriteSet (E.take k) x := by
        ext u
        rw [ConsistencyModel.mem_ctxtSet_CC_iff]
        constructor
        · rintro ⟨huE, huw, htg⟩
          have hso_u : ξ.so u (Event.invoke (ids k) r (ops[k]'hk_ops) w) := htg_so (hrb ▸ htg)
          refine ⟨?_, huw⟩
          by_cases huInit : u = Event.init
          · exact Or.inl huInit
          · right
            have hrep_u : u.rep? = some r := by
              have hsr := ξ.so_same_rep u _ hso_u huInit
              rw [Event.rep?_invoke] at hsr
              exact hsr
            have hu_in_E : u ∈ E := (hmem u).mpr ⟨huE, hrep_u⟩
            obtain ⟨j, hjE, rfl⟩ := List.getElem_of_mem hu_in_E
            have hjlt : j < k := by
              rw [← hEk] at hso_u
              exact (hso ⟨j, hjE⟩ ⟨k, hk₁⟩).mpr hso_u
            have hj_take : j < (E.take k).length := by rw [List.length_take]; omega
            rw [← List.getElem_take (h := hj_take)]
            exact List.getElem_mem hj_take
        · rintro ⟨rfl | hu_take, huw⟩
          · refine ⟨ξ.init_mem, huw, Relation.TransGen.single ?_⟩
            rw [hrb]
            exact ξ.so_init _ hEk_mem (fun h ↦ by cases h)
          · obtain ⟨j, hj_take, rfl⟩ := List.getElem_of_mem hu_take
            have hjlt : j < k := lt_of_lt_of_le hj_take (List.length_take_le _ _)
            have hjE : j < E.length := lt_trans hjlt hk₁
            rw [List.getElem_take (h := hj_take)] at huw ⊢
            have hmem_j : E[j]'hjE ∈ ξ.events := ((hmem _).mp (List.getElem_mem hjE)).1
            have hso_jk : ξ.so (E[j]'hjE) (Event.invoke (ids k) r (ops[k]'hk_ops) w) := by
              rw [← hEk]
              exact (hso ⟨j, hjE⟩ ⟨k, hk₁⟩).mp hjlt
            exact ⟨hmem_j, huw, Relation.TransGen.single (hrb.symm ▸ hso_jk)⟩
      rw [hset]
      apply topLayers_congr _ O.layerBound
      intro a ha b hb
      have hrel_so : ∀ {u v}, u ∈ localWriteSet (E.take k) x → v ∈ localWriteSet (E.take k) x →
          (OpSpec.execRel ξ O.layerOrder u v ↔ ξ.so u v) := by
        intro u v hu hv
        have hu_mem : u ∈ ξ.events := by
          rcases hu.1 with rfl | h'
          · exact ξ.init_mem
          · exact ((hmem u).mp (List.mem_of_mem_take h')).1
        have hv_mem : v ∈ ξ.events := by
          rcases hv.1 with rfl | h'
          · exact ξ.init_mem
          · exact ((hmem v).mp (List.mem_of_mem_take h')).1
        cases O.layerOrder with
        | rbTrans =>
          rw [OpSpec.execRel_rbTrans, hrb]
          exact ⟨htg_so, Relation.TransGen.single⟩
        | ar =>
          rw [OpSpec.execRel_ar]
          constructor
          · intro har_uv
            by_cases huInit : u = Event.init
            · subst huInit
              exact ξ.so_init v hv_mem (fun h ↦ by subst h; exact ξ.ar_irrefl _ har_uv)
            · by_cases hvInit : v = Event.init
              · subst hvInit
                exact (ξ.ar_irrefl Event.init
                  (ξ.ar_trans _ _ _ (ξ.init_ar hu_mem huInit) har_uv)).elim
              · have hur : u.rep? = some r := ((hmem u).mp (List.mem_of_mem_take
                  (hu.1.resolve_left huInit))).2
                have hvr : v.rep? = some r := ((hmem v).mp (List.mem_of_mem_take
                  (hv.1.resolve_left hvInit))).2
                have hne : u ≠ v := fun h ↦ ξ.ar_irrefl u (h ▸ har_uv)
                rcases ξ.so_total_rep u hu_mem v hv_mem huInit hvInit hne (hur.trans hvr.symm) with
                    h1 | h2
                · exact h1
                · exact (ξ.ar_irrefl u (ξ.ar_trans _ _ _ har_uv
                    (ξ.rb_sub_ar _ _ (ξ.so_sub_rb _ _ h2)))).elim
          · intro hso_uv
            exact ξ.rb_sub_ar _ _ (ξ.so_sub_rb _ _ hso_uv)
      rw [hrel_so ha hb]
      unfold localOrd
      constructor
      · intro hso_ab
        by_cases haInit : a = Event.init
        · left
          refine ⟨haInit, hb.1.resolve_left ?_⟩
          intro hbInit
          rw [haInit, hbInit] at hso_ab
          exact ξ.so_irrefl _ hso_ab
        · right
          have ha_take : a ∈ E.take k := ha.1.resolve_left haInit
          have hbInit : b ≠ Event.init := by
            intro hbInit
            rw [hbInit] at hso_ab
            have ha_mem := ((hmem a).mp (List.mem_of_mem_take ha_take)).1
            exact ξ.so_irrefl Event.init (ξ.so_trans _ _ _ (ξ.so_init a ha_mem haInit) hso_ab)
          have hb_take : b ∈ E.take k := hb.1.resolve_left hbInit
          obtain ⟨j₁, hj₁, rfl⟩ := List.getElem_of_mem ha_take
          obtain ⟨j₂, hj₂, rfl⟩ := List.getElem_of_mem hb_take
          have hj₁E : j₁ < E.length := lt_trans (lt_of_lt_of_le hj₁ (List.length_take_le _ _)) hk₁
          have hj₂E : j₂ < E.length := lt_trans (lt_of_lt_of_le hj₂ (List.length_take_le _ _)) hk₁
          rw [List.getElem_take (h := hj₁), List.getElem_take (h := hj₂)] at hso_ab
          refine ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩, (hso ⟨j₁, hj₁E⟩ ⟨j₂, hj₂E⟩).mpr hso_ab, rfl, rfl⟩
      · rintro (⟨rfl, hb_take⟩ | ⟨j₁, j₂, hlt, hj₁, hj₂⟩)
        · have hb_in_E : b ∈ E := List.mem_of_mem_take hb_take
          have hb_mem : b ∈ ξ.events := ((hmem b).mp hb_in_E).1
          have hbne : b ≠ Event.init := by
            intro h; have hrep := ((hmem b).mp hb_in_E).2; rw [h, Event.rep?_init] at hrep
            cases hrep
          exact ξ.so_init b hb_mem hbne
        · have hj₁E : j₁.val < E.length :=
            lt_trans (lt_of_lt_of_le j₁.isLt (List.length_take_le _ _)) hk₁
          have hj₂E : j₂.val < E.length :=
            lt_trans (lt_of_lt_of_le j₂.isLt (List.length_take_le _ _)) hk₁
          rw [← hj₁, ← hj₂]
          simp only [Fin.getElem_fin, List.getElem_take (h := j₁.isLt),
            List.getElem_take (h := j₂.isLt)]
          exact (hso ⟨j₁.val, hj₁E⟩ ⟨j₂.val, hj₂E⟩).mp hlt
    · rw [OpSpec.rspec_invoke_of_not_reads O hread]
      ext u; simp [localWrMap, hread]

/-- In any receive-free `CC`-valid execution `ξ` with `1 ≤ O.layerBound`, if `evs` is the
`so`-ordered list of replica-`r` events, `a < b`, `evs[a]` writes `z`, `evs[b]` reads `z`, and no
intermediate `evs[j]` (`a < j < b`) writes `z`, then `evs[a] ∈ ξ.wr z evs[b]`. -/
theorem local_wr_of_last_write {O : OpSpec Id Rep Op Obj Val}
    {ξ : AbstractExecution Id Rep Op Obj Val}
    (hCC : OpSpec.IsValidExec ConsistencyModel.CC O ξ) (hrb : ξ.rb = ξ.so)
    (hLayerPos : 1 ≤ O.layerBound) (r : Rep) (evs : List (Event Id Rep Op Obj Val))
    (hmem : ∀ e, e ∈ evs ↔ e ∈ ξ.events ∧ e.rep? = some r)
    (hso : ∀ (i j : Fin evs.length), i.val < j.val ↔ ξ.so evs[i] evs[j])
    {a b : Fin evs.length} (hab : a.val < b.val) {z : Obj}
    {idb : Id} {opb : Op} {wb : Obj → Option Val}
    (hbEq : evs[b] = Event.invoke idb r opb wb) (hread : O.readsOp opb z)
    (haW : evs[a].writes z)
    (hnoMid : ∀ j : Fin evs.length, a.val < j.val → j.val < b.val → ¬ evs[j].writes z) :
    evs[a] ∈ ξ.wr z evs[b] := by
  have htg_so : ∀ {u v}, Relation.TransGen ξ.so u v → ξ.so u v := by
    intro u v h
    induction h with
    | single h' => exact h'
    | tail _ h' ih => exact ξ.so_trans _ _ _ ih h'
  have hbMem : evs[b] ∈ ξ.events := ((hmem _).mp (List.getElem_mem b.isLt)).1
  have haMem : evs[a] ∈ ξ.events := ((hmem _).mp (List.getElem_mem a.isLt)).1
  have haRep : evs[a].rep? = some r := ((hmem _).mp (List.getElem_mem a.isLt)).2
  have haNeInit : evs[a] ≠ Event.init := by
    intro h; rw [h, Event.rep?_init] at haRep; cases haRep
  rw [(OpSpec.isValidExec_iff.mp hCC).2.1 _ hbMem z, hbEq, OpSpec.rspec_invoke_of_reads O hread,
    OpSpec.layerOrder_rel_ctxt, ConsistencyModel.ctxt_events, ← hbEq]
  have haCtxt : evs[a] ∈ ConsistencyModel.ctxtSet ConsistencyModel.CC ξ z evs[b] := by
    rw [ConsistencyModel.mem_ctxtSet_CC_iff]
    exact ⟨haMem, haW, Relation.TransGen.single (hrb.symm ▸ (hso a b).mp hab)⟩
  have hmax : ∀ u ∈ ConsistencyModel.ctxtSet ConsistencyModel.CC ξ z evs[b],
      ¬ OpSpec.execRel ξ O.layerOrder evs[a] u := by
    intro u hu hrel
    have har : ξ.ar evs[a] u := by
      cases hlo : O.layerOrder with
      | ar => rw [hlo, OpSpec.execRel_ar] at hrel; exact hrel
      | rbTrans => rw [hlo, OpSpec.execRel_rbTrans] at hrel; exact ξ.rb_transGen_sub_ar hrel
    rw [ConsistencyModel.mem_ctxtSet_CC_iff] at hu
    have hso_ub : ξ.so u evs[b] := htg_so (hrb ▸ hu.2.2)
    by_cases huInit : u = Event.init
    · subst huInit
      exact ξ.ar_irrefl Event.init (ξ.ar_trans _ _ _ (ξ.init_ar haMem haNeInit) har)
    · have huRep : u.rep? = some r := by
        have hsr := ξ.so_same_rep u evs[b] hso_ub huInit
        rw [hbEq, Event.rep?_invoke] at hsr
        exact hsr
      obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem ((hmem u).mpr ⟨hu.1, huRep⟩)
      have hjb : j < b.val := (hso ⟨j, hjlt⟩ b).mpr hso_ub
      have haj : a.val < j := by
        by_contra hle
        rcases lt_or_eq_of_le (Nat.le_of_not_lt hle) with hja | hEq
        · have hso_ja : ξ.so evs[j] evs[a] := (hso ⟨j, hjlt⟩ a).mp hja
          exact ξ.ar_irrefl _ (ξ.ar_trans _ _ _ har (ξ.rb_sub_ar _ _ (ξ.so_sub_rb _ _ hso_ja)))
        · have hEq' : (⟨j, hjlt⟩ : Fin evs.length) = a := Fin.ext hEq
          subst hEq'
          exact ξ.ar_irrefl _ har
      exact hnoMid ⟨j, hjlt⟩ haj hjb hu.2.1
  have hfin : (ConsistencyModel.ctxtSet ConsistencyModel.CC ξ z evs[b]).Finite := by
    rw [← ConsistencyModel.ctxt_events ConsistencyModel.CC]
    exact (ConsistencyModel.ctxt ConsistencyModel.CC ξ z evs[b]).events_finite
  have hIrrefl : ∀ u ∈ ConsistencyModel.ctxtSet ConsistencyModel.CC ξ z evs[b],
      ¬ OpSpec.execRel ξ O.layerOrder u u := by
    intro u _
    rw [← OpSpec.layerOrder_rel_ctxt O ConsistencyModel.CC ξ z evs[b]]
    exact O.layerOrder.rel_irrefl _ u
  have hTrans : ∀ u ∈ ConsistencyModel.ctxtSet ConsistencyModel.CC ξ z evs[b],
      ∀ v ∈ ConsistencyModel.ctxtSet ConsistencyModel.CC ξ z evs[b],
      ∀ w ∈ ConsistencyModel.ctxtSet ConsistencyModel.CC ξ z evs[b],
      OpSpec.execRel ξ O.layerOrder u v → OpSpec.execRel ξ O.layerOrder v w →
      OpSpec.execRel ξ O.layerOrder u w := by
    intro u _ v _ w _
    rw [← OpSpec.layerOrder_rel_ctxt O ConsistencyModel.CC ξ z evs[b]]
    exact O.layerOrder.rel_trans _
  have hlay := layer_eq_one_of_maximal hfin hIrrefl hTrans haCtxt hmax
  rw [mem_topLayers_iff, hlay]
  exact ⟨haCtxt, hLayerPos⟩

end LocalRun

section OperationalAssumptions

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- Object-permutation symmetry and finite object footprints of an operation specification `O`
(Section 7.2 of `arXiv:2510.21304`). -/
structure ObjSymmetry (O : OpSpec Id Rep Op Obj Val) where
  /-- Permutation action on operations induced by renaming objects via `σ`. -/
  actOp : Equiv.Perm Obj → Op → Op
  /-- Identity permutation fixes every operation. -/
  actOp_one : ∀ op, actOp 1 op = op
  /-- Action preserves `O.allowedOps`. -/
  actOp_allowed : ∀ (σ : Equiv.Perm Obj) {op : Op},
    op ∈ O.allowedOps → actOp σ op ∈ O.allowedOps
  /-- `readsOp` is equivariant under `σ`. -/
  readsOp_actOp : ∀ (σ : Equiv.Perm Obj) (op : Op) (x : Obj),
    O.readsOp (actOp σ op) (σ x) ↔ O.readsOp op x
  /-- Finite object footprint containing every object that `op` can read or write. -/
  footprint : Op → Finset Obj
  /-- Every object read by `op` lies in `footprint op`. -/
  readsOp_mem_footprint : ∀ {op : Op} {x : Obj}, O.readsOp op x → x ∈ footprint op
  /-- Objects outside `footprint op` are never written by `op`. -/
  wspec_none_of_not_mem_footprint : ∀ (op : Op) {x : Obj}
      (P : Set (Event Id Rep Op Obj Val × Val)),
      x ∉ footprint op → O.wspec op x (O.extract op x P) = none
  /-- Footprint is equivariant under object permutations. -/
  footprint_actOp : ∀ (σ : Equiv.Perm Obj) (op : Op),
    footprint (actOp σ op) = (footprint op).map σ.toEmbedding
  /-- Write existence (`isSome`) is equivariant under object permutations. -/
  wspec_isSome_actOp : ∀ (σ : Equiv.Perm Obj) (op : Op) (x : Obj)
      (P : Set (Event Id Rep Op Obj Val × Val)),
      (O.wspec (actOp σ op) (σ x) (O.extract (actOp σ op) (σ x) P)).isSome ↔
      (O.wspec op x (O.extract op x P)).isSome

/-- An event produced by `localRun` never writes an object outside its operation's footprint. -/
theorem ObjSymmetry.localRun_not_writes_of_not_mem_footprint {O : OpSpec Id Rep Op Obj Val}
    (sym : ObjSymmetry O) (r : Rep) (ids : ℕ → Id) (ops : List Op)
    {k : ℕ} (hk : k < ops.length) {x : Obj} (hx : x ∉ sym.footprint (ops[k]'hk)) :
    ¬ ((localRun O r ids ops)[k]'(by rw [localRun_length]; exact hk)).writes x := by
  rw [localRun_getElem O r ids ops k hk, Event.writes_invoke, localWval,
    sym.wspec_none_of_not_mem_footprint _ _ hx]
  simp

/-- Unconditional-writes property: whether `op` writes `x` depends only on `(op, x)` and not on
the read-pair set `P` (satisfied by LWW-KV, MVR, FAA, Counters, and unconditional multi-object
key-value stores). -/
def UnconditionalWrites (O : OpSpec Id Rep Op Obj Val) : Prop :=
  ∀ (op : Op) (x : Obj) (P₁ P₂ : Set (Event Id Rep Op Obj Val × Val)),
    (O.wspec op x (O.extract op x P₁)).isSome ↔ (O.wspec op x (O.extract op x P₂)).isSome

/-- Characterization of `UnconditionalWrites`. -/
theorem unconditionalWrites_iff {O : OpSpec Id Rep Op Obj Val} :
    UnconditionalWrites O ↔
      ∀ (op : Op) (x : Obj) (P₁ P₂ : Set (Event Id Rep Op Obj Val × Val)),
        (O.wspec op x (O.extract op x P₁)).isSome ↔ (O.wspec op x (O.extract op x P₂)).isSome := by
  rfl

/-- Execution-corrector assumption (Section 7.2, `main.tex:1199`): any finite sequence of allowed
target operations `(ops k, P k)` can be embedded into a finite single-replica schedule `sched` at
strictly increasing positions `pos k` so that under any deterministic local `CC`-run:
1. the event at `pos k` writes `y` iff `ops k` writes `y` under `P k`;
2. no inserted corrector event writes any forbidden object `x ∈ F` (e.g. `x₀, x₁`);
3. no inserted corrector event between `pos k` and `pos (k + 1)` writes any protected object
   `z ∈ Z k` (preserving `wr` edges between consecutive target operations). -/
structure HasExecutionCorrectors (O : OpSpec Id Rep Op Obj Val)
    (_sym : ObjSymmetry O) where
  /-- Construct a corrected single-replica schedule and strictly increasing target positions. -/
  correct : ∀ (m : ℕ)
      (ops : Fin m → Op)
      (_hAllow : ∀ k, ops k ∈ O.allowedOps)
      (P : Fin m → Obj → Set (Event Id Rep Op Obj Val × Val))
      (F : Finset Obj)
      (Z : Fin m → Finset Obj),
      ∃ (sched : List Op) (pos : Fin m → Fin sched.length),
        (∀ op ∈ sched, op ∈ O.allowedOps) ∧
        StrictMono pos ∧
        (∀ k, sched[pos k] = ops k) ∧
        (∀ (r : Rep) (ids : ℕ → Id), Function.Injective ids →
          let evs := localRun O r ids sched
          (∀ (k : Fin m) (y : Obj),
            (evs[(pos k).val]'(by rw [localRun_length]; exact (pos k).isLt)).writes y ↔
              (O.wspec (ops k) y (O.extract (ops k) y (P k y))).isSome) ∧
          (∀ (j : Fin sched.length), (∀ k, pos k ≠ j) →
            ∀ x ∈ F,
              ¬ (evs[j.val]'(by rw [localRun_length]; exact j.isLt)).writes x) ∧
          (∀ (k : Fin m) (hk : k.val + 1 < m) (j : Fin sched.length),
            (pos k).val < j.val → j.val < (pos ⟨k.val + 1, hk⟩).val →
            ∀ z ∈ Z k,
              ¬ (evs[j.val]'(by rw [localRun_length]; exact j.isLt)).writes z))

/-- Every operation specification with unconditional writes automatically admits empty execution
correctors (`sched := List.ofFn ops`, `pos := id`). -/
theorem HasExecutionCorrectors.of_unconditional {O : OpSpec Id Rep Op Obj Val}
    (sym : ObjSymmetry O) (hUnc : UnconditionalWrites O) : HasExecutionCorrectors O sym := by
  refine ⟨?_⟩
  intro m ops hAllow P F Z
  let sched : List Op := List.ofFn ops
  let pos : Fin m → Fin sched.length := fun k ↦ ⟨k.val, by simp [sched]⟩
  refine ⟨sched, pos, ?_, ?_, ?_, ?_⟩
  · intro op hop
    rw [List.mem_ofFn] at hop
    obtain ⟨k, rfl⟩ := hop
    exact hAllow k
  · intro a b hab
    exact hab
  · intro k
    simp [sched, pos]
  · intro r ids _
    refine ⟨?_, ?_, ?_⟩
    · intro k y
      have hget :
          (localRun O r ids sched)[(pos k).val]'(by rw [localRun_length]; exact (pos k).isLt) =
            Event.invoke (ids k.val) r (ops k)
              (localWval O ((localRun O r ids sched).take k.val) (ops k)) := by
        have h1 := localRun_getElem O r ids sched (pos k).val (pos k).isLt
        have hopEq : sched[(pos k).val]'(pos k).isLt = ops k := by simp [sched, pos]
        simpa [pos, hopEq] using h1
      rw [hget, Event.writes_invoke]
      exact hUnc (ops k) y _ (P k y)
    · intro j hj
      have hlt : j.val < m := by simpa [sched] using j.isLt
      exact (hj ⟨j.val, hlt⟩ (Fin.ext rfl)).elim
    · intro k hk j h1 h2
      change k.val < j.val at h1
      change j.val < k.val + 1 at h2
      omega

/-- Over an infinite object type `Obj`, every finite set `S : Finset Obj` admits a permutation
`σ : Equiv.Perm Obj` shifting `S` completely off itself (`Disjoint S (S.map σ.toEmbedding)`). -/
theorem exists_disjoint_perm [Infinite Obj] (S : Finset Obj) :
    ∃ σ : Equiv.Perm Obj, Disjoint S (S.map σ.toEmbedding) := by
  classical
  have hexSet : ∀ (n : ℕ), ∃ T : Finset Obj, Disjoint S T ∧ T.card = n := by
    intro n
    induction n with
    | zero => exact ⟨∅, Finset.disjoint_empty_right S, rfl⟩
    | succ k ih =>
      obtain ⟨T, hdisj, hcard⟩ := ih
      obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (S ∪ T)
      rw [Finset.mem_union, not_or] at hb
      refine ⟨insert b T, Finset.disjoint_insert_right.mpr ⟨hb.1, hdisj⟩, ?_⟩
      rw [Finset.card_insert_of_notMem hb.2, hcard]
  obtain ⟨T, hdisj, hcard⟩ := hexSet S.card
  suffices hperm : ∀ (A B : Finset Obj), Disjoint A B → A.card = B.card →
      ∃ σ : Equiv.Perm Obj, (∀ a ∈ A, σ a ∈ B) ∧ (∀ x, x ∉ A → x ∉ B → σ x = x) by
    obtain ⟨σ, hmap, _⟩ := hperm S T hdisj hcard.symm
    refine ⟨σ, Finset.disjoint_left.mpr ?_⟩
    intro x hxS hxMap
    rw [Finset.mem_map] at hxMap
    obtain ⟨a, haS, rfl⟩ := hxMap
    exact Finset.disjoint_left.mp hdisj hxS (hmap a haS)
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro B _ hcardB
    exact ⟨Equiv.refl Obj, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ _ _ ↦ rfl⟩
  | @insert a A₀ haA₀ ih =>
    intro B hdisjAB hcardAB
    have hBne : B.Nonempty := by
      rw [← Finset.card_pos, ← hcardAB, Finset.card_insert_of_notMem haA₀]
      exact Nat.succ_pos _
    obtain ⟨b, hbB⟩ := hBne
    let B₀ := B.erase b
    have hdisj₀ : Disjoint A₀ B₀ := by
      apply Finset.disjoint_left.mpr
      intro x hxA₀ hxB₀
      exact Finset.disjoint_left.mp hdisjAB (Finset.mem_insert_of_mem hxA₀)
        (Finset.mem_of_mem_erase hxB₀)
    have hcard₀ : A₀.card = B₀.card := by
      have h1 : (insert a A₀).card = A₀.card + 1 := Finset.card_insert_of_notMem haA₀
      have h2 : B₀.card + 1 = B.card := Finset.card_erase_add_one hbB
      omega
    obtain ⟨σ₀, hmap₀, hfix₀⟩ := ih B₀ hdisj₀ hcard₀
    have haB : a ∉ B := Finset.disjoint_left.mp hdisjAB (Finset.mem_insert_self a A₀)
    have haB₀ : a ∉ B₀ := fun h ↦ haB (Finset.mem_of_mem_erase h)
    have hbA₀ : b ∉ A₀ := fun h ↦
      Finset.disjoint_left.mp hdisjAB (Finset.mem_insert_of_mem h) hbB
    have hbB₀ : b ∉ B₀ := Finset.notMem_erase b B
    have hab : a ≠ b := fun h ↦ haB (h ▸ hbB)
    refine ⟨σ₀.trans (Equiv.swap a b), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxA₀
      · simp only [Equiv.trans_apply, hfix₀ x haA₀ haB₀, Equiv.swap_apply_left]
        exact hbB
      · have hσx : σ₀ x ∈ B₀ := hmap₀ x hxA₀
        have hne_a : σ₀ x ≠ a := fun h ↦ haB₀ (h ▸ hσx)
        have hne_b : σ₀ x ≠ b := fun h ↦ hbB₀ (h ▸ hσx)
        simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
        exact Finset.mem_of_mem_erase hσx
    · intro x hxA hxB
      rw [Finset.mem_insert, not_or] at hxA
      have hxB₀ : x ∉ B₀ := fun h ↦ hxB (Finset.mem_of_mem_erase h)
      have hxb : x ≠ b := fun h ↦ hxB (h ▸ hbB)
      simp only [Equiv.trans_apply, hfix₀ x hxA.2 hxB₀, Equiv.swap_apply_of_ne_of_ne hxA.1 hxb]

end OperationalAssumptions

section TwoReplicaProgram

variable {Id : Type u₁} {Rep : Type u₂} {Op : Type u₃} {Obj : Type u₄} {Val : Type u₅}

/-- Control state of `twoReplicaProgram`: pair of instruction pointers `(a, b)` lifted to a
universe `u`. -/
abbrev TwoRepState.{u} (m₀ m₁ : ℕ) : Type u :=
  ULift.{u} (Fin (m₀ + 1) × Fin (m₁ + 1))

/-- Underlying `Cslib.LTS` of `twoReplicaProgram`. -/
def twoReplicaLTS (r₀ r₁ : Rep) (ids₀ ids₁ : ℕ → Id) (sched₀ sched₁ : List Op) :
    Cslib.LTS (TwoRepState.{max u₁ u₂ u₃ u₄ u₅} sched₀.length sched₁.length)
      (Event Id Rep Op Obj Val) where
  Tr := fun s e s' ↦
    (∃ (ha : s.down.1.val < sched₀.length) (w : Obj → Option Val),
      e = Event.invoke (ids₀ s.down.1.val) r₀ (sched₀[s.down.1.val]'ha) w ∧
      s' = ULift.up (⟨s.down.1.val + 1, by omega⟩, s.down.2)) ∨
    (∃ (hb : s.down.2.val < sched₁.length) (w : Obj → Option Val),
      e = Event.invoke (ids₁ s.down.2.val) r₁ (sched₁[s.down.2.val]'hb) w ∧
      s' = ULift.up (s.down.1, ⟨s.down.2.val + 1, by omega⟩))

/-- Invariant of `twoReplicaLTS` along any multi-step trace `ts` from `(0, 0)` to `(a, b)`. -/
private theorem twoReplicaLTS_mtr_inv [DecidableEq Rep]
    {r₀ r₁ : Rep} (hr : r₀ ≠ r₁) {ids₀ ids₁ : ℕ → Id}
    (hInj₀ : Function.Injective ids₀) (hInj₁ : Function.Injective ids₁)
    (hDisjIds : ∀ i j, ids₀ i ≠ ids₁ j)
    {sched₀ sched₁ : List Op}
    {ts : List (Event Id Rep Op Obj Val)}
    {s : TwoRepState.{max u₁ u₂ u₃ u₄ u₅} sched₀.length sched₁.length}
    (hmtr : (twoReplicaLTS r₀ r₁ ids₀ ids₁ sched₀ sched₁).MTr (ULift.up (0, 0)) ts s) :
    ts.length = s.down.1.val + s.down.2.val ∧
    (ts.map Event.id?).Nodup ∧
    (∀ e ∈ ts, e.rep? = some r₀ ∨ e.rep? = some r₁) ∧
    (ts.filter (fun e ↦ decide (e.rep? = some r₀))).length = s.down.1.val ∧
    (ts.filter (fun e ↦ decide (e.rep? = some r₁))).length = s.down.2.val ∧
    (∀ (k : ℕ) (hk : k < (ts.filter (fun e ↦ decide (e.rep? = some r₀))).length)
      (hks : k < sched₀.length),
      ∃ w, (ts.filter (fun e ↦ decide (e.rep? = some r₀)))[k]'hk =
        Event.invoke (ids₀ k) r₀ (sched₀[k]'hks) w) ∧
    (∀ (k : ℕ) (hk : k < (ts.filter (fun e ↦ decide (e.rep? = some r₁))).length)
      (hks : k < sched₁.length),
      ∃ w, (ts.filter (fun e ↦ decide (e.rep? = some r₁)))[k]'hk =
        Event.invoke (ids₁ k) r₁ (sched₁[k]'hks) w) := by
  suffices hgen : ∀ (ts₁ ts₂ : List (Event Id Rep Op Obj Val))
      (s₁ s₂ : TwoRepState.{max u₁ u₂ u₃ u₄ u₅} sched₀.length sched₁.length),
      (twoReplicaLTS r₀ r₁ ids₀ ids₁ sched₀ sched₁).MTr s₁ ts₂ s₂ →
      ts₁.length = s₁.down.1.val + s₁.down.2.val →
      (ts₁.map Event.id?).Nodup →
      (∀ e ∈ ts₁, (∃ k < s₁.down.1.val, e.id? = some (ids₀ k)) ∨
        (∃ k < s₁.down.2.val, e.id? = some (ids₁ k))) →
      (∀ e ∈ ts₁, e.rep? = some r₀ ∨ e.rep? = some r₁) →
      (ts₁.filter (fun e ↦ decide (e.rep? = some r₀))).length = s₁.down.1.val →
      (ts₁.filter (fun e ↦ decide (e.rep? = some r₁))).length = s₁.down.2.val →
      (∀ (k : ℕ) (hk : k < (ts₁.filter (fun e ↦ decide (e.rep? = some r₀))).length)
        (hks : k < sched₀.length),
        ∃ w, (ts₁.filter (fun e ↦ decide (e.rep? = some r₀)))[k]'hk =
          Event.invoke (ids₀ k) r₀ (sched₀[k]'hks) w) →
      (∀ (k : ℕ) (hk : k < (ts₁.filter (fun e ↦ decide (e.rep? = some r₁))).length)
        (hks : k < sched₁.length),
        ∃ w, (ts₁.filter (fun e ↦ decide (e.rep? = some r₁)))[k]'hk =
          Event.invoke (ids₁ k) r₁ (sched₁[k]'hks) w) →
      (ts₁ ++ ts₂).length = s₂.down.1.val + s₂.down.2.val ∧
      ((ts₁ ++ ts₂).map Event.id?).Nodup ∧
      (∀ e ∈ ts₁ ++ ts₂, e.rep? = some r₀ ∨ e.rep? = some r₁) ∧
      ((ts₁ ++ ts₂).filter (fun e ↦ decide (e.rep? = some r₀))).length = s₂.down.1.val ∧
      ((ts₁ ++ ts₂).filter (fun e ↦ decide (e.rep? = some r₁))).length = s₂.down.2.val ∧
      (∀ (k : ℕ) (hk : k < ((ts₁ ++ ts₂).filter (fun e ↦ decide (e.rep? = some r₀))).length)
        (hks : k < sched₀.length),
        ∃ w, ((ts₁ ++ ts₂).filter (fun e ↦ decide (e.rep? = some r₀)))[k]'hk =
          Event.invoke (ids₀ k) r₀ (sched₀[k]'hks) w) ∧
      (∀ (k : ℕ) (hk : k < ((ts₁ ++ ts₂).filter (fun e ↦ decide (e.rep? = some r₁))).length)
        (hks : k < sched₁.length),
        ∃ w, ((ts₁ ++ ts₂).filter (fun e ↦ decide (e.rep? = some r₁)))[k]'hk =
          Event.invoke (ids₁ k) r₁ (sched₁[k]'hks) w) by
    have hres := hgen [] ts (ULift.up (0, 0)) s hmtr rfl List.nodup_nil
      (fun _ h ↦ (List.not_mem_nil h).elim) (fun _ h ↦ (List.not_mem_nil h).elim)
      rfl rfl (fun _ hk _ ↦ (Nat.not_lt_zero _ hk).elim) (fun _ hk _ ↦ (Nat.not_lt_zero _ hk).elim)
    simpa only [List.nil_append] using hres
  intro ts₁ ts₂ s₁ s₂ hmtr
  induction hmtr generalizing ts₁ with
  | refl =>
    intro hlen hnd _ hrep hf₀ hf₁ hg₀ hg₁
    rw [List.append_nil]
    exact ⟨hlen, hnd, hrep, hf₀, hf₁, hg₀, hg₁⟩
  | @stepL s₁ e s₂ t' s₃ htr hrest ih =>
    intro hlen hnd hids hrep hf₀ hf₁ hg₀ hg₁
    rcases htr with ⟨ha, w, rfl, rfl⟩ | ⟨hb, w, rfl, rfl⟩
    · let e₀ := Event.invoke (ids₀ s₁.down.1.val) r₀ (sched₀[s₁.down.1.val]'ha) w
      have hnotMem : e₀.id? ∉ ts₁.map Event.id? := by
        rw [List.mem_map]
        rintro ⟨e', he', hidEq⟩
        rw [Event.id?_invoke] at hidEq
        rcases hids e' he' with ⟨k, hk, hkEq⟩ | ⟨k, hk, hkEq⟩
        · rw [hkEq] at hidEq
          have := hInj₀ (Option.some.inj hidEq)
          omega
        · rw [hkEq] at hidEq
          exact hDisjIds _ _ (Option.some.inj hidEq).symm
      have hf₀' : ((ts₁ ++ [e₀]).filter (fun e ↦ decide (e.rep? = some r₀))) =
          ts₁.filter (fun e ↦ decide (e.rep? = some r₀)) ++ [e₀] := by
        rw [List.filter_append]
        simp [e₀, Event.rep?_invoke]
      have hf₁' : ((ts₁ ++ [e₀]).filter (fun e ↦ decide (e.rep? = some r₁))) =
          ts₁.filter (fun e ↦ decide (e.rep? = some r₁)) := by
        rw [List.filter_append]
        simp [e₀, Event.rep?_invoke, hr]
      have hstep := ih (ts₁ ++ [e₀])
        (by simp [hlen]; omega)
        (by
          rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, ?_⟩
          intro x hx y hy hxy
          rw [List.mem_singleton] at hy; subst hy; subst hxy
          exact hnotMem hx)
        (by
          intro e' he'
          rcases List.mem_append.mp he' with h1 | h2
          · rcases hids e' h1 with ⟨k, hk, hkEq⟩ | ⟨k, hk, hkEq⟩
            · exact Or.inl ⟨k, by dsimp; omega, hkEq⟩
            · exact Or.inr ⟨k, hk, hkEq⟩
          · rw [List.mem_singleton] at h2; subst h2
            exact Or.inl ⟨s₁.down.1.val, by dsimp; omega, Event.id?_invoke _ _ _ _⟩)
        (by
          intro e' he'
          rcases List.mem_append.mp he' with h1 | h2
          · exact hrep e' h1
          · rw [List.mem_singleton] at h2; subst h2
            exact Or.inl (Event.rep?_invoke _ _ _ _))
        (by rw [hf₀', List.length_append, List.length_singleton, hf₀])
        (by rw [hf₁', hf₁])
        (by
          intro k hk hks
          have hk_len : k < (ts₁.filter (fun e ↦ decide (e.rep? = some r₀))).length + 1 := by
            simpa [hf₀'] using hk
          by_cases hlt : k < (ts₁.filter (fun e ↦ decide (e.rep? = some r₀))).length
          · obtain ⟨w', hw'⟩ := hg₀ k hlt hks
            refine ⟨w', ?_⟩
            have hget : ((ts₁ ++ [e₀]).filter (fun e ↦ decide (e.rep? = some r₀)))[k]'hk =
                (ts₁.filter (fun e ↦ decide (e.rep? = some r₀)))[k]'hlt := by
              simp only [hf₀', List.getElem_append_left hlt]
            exact hget.trans hw'
          · have hkEq : k = s₁.down.1.val := by omega
            refine ⟨w, ?_⟩
            have hget : ((ts₁ ++ [e₀]).filter (fun e ↦ decide (e.rep? = some r₀)))[k]'hk = e₀ := by
              simp only [hf₀']
              rw [List.getElem_append_right (by omega)]
              simp [hf₀, hkEq]
            rw [hget]
            simp only [e₀, hkEq])
        (by
          intro k hk hks
          have hk' : k < (ts₁.filter (fun e ↦ decide (e.rep? = some r₁))).length := by
            simpa [hf₁'] using hk
          obtain ⟨w', hw'⟩ := hg₁ k hk' hks
          refine ⟨w', ?_⟩
          simpa [hf₁'] using hw')
      have hassoc : (ts₁ ++ [e₀]) ++ t' = ts₁ ++ e₀ :: t' := by simp [List.append_assoc]
      rw [hassoc] at hstep
      exact hstep
    · let e₁ := Event.invoke (ids₁ s₁.down.2.val) r₁ (sched₁[s₁.down.2.val]'hb) w
      have hnotMem : e₁.id? ∉ ts₁.map Event.id? := by
        rw [List.mem_map]
        rintro ⟨e', he', hidEq⟩
        rw [Event.id?_invoke] at hidEq
        rcases hids e' he' with ⟨k, hk, hkEq⟩ | ⟨k, hk, hkEq⟩
        · rw [hkEq] at hidEq
          exact hDisjIds _ _ (Option.some.inj hidEq)
        · rw [hkEq] at hidEq
          have := hInj₁ (Option.some.inj hidEq)
          omega
      have hf₀' : ((ts₁ ++ [e₁]).filter (fun e ↦ decide (e.rep? = some r₀))) =
          ts₁.filter (fun e ↦ decide (e.rep? = some r₀)) := by
        rw [List.filter_append]
        simp [e₁, Event.rep?_invoke, Ne.symm hr]
      have hf₁' : ((ts₁ ++ [e₁]).filter (fun e ↦ decide (e.rep? = some r₁))) =
          ts₁.filter (fun e ↦ decide (e.rep? = some r₁)) ++ [e₁] := by
        rw [List.filter_append]
        simp [e₁, Event.rep?_invoke]
      have hstep := ih (ts₁ ++ [e₁])
        (by simp [hlen]; omega)
        (by
          rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, ?_⟩
          intro x hx y hy hxy
          rw [List.mem_singleton] at hy; subst hy; subst hxy
          exact hnotMem hx)
        (by
          intro e' he'
          rcases List.mem_append.mp he' with h1 | h2
          · rcases hids e' h1 with ⟨k, hk, hkEq⟩ | ⟨k, hk, hkEq⟩
            · exact Or.inl ⟨k, hk, hkEq⟩
            · exact Or.inr ⟨k, by dsimp; omega, hkEq⟩
          · rw [List.mem_singleton] at h2; subst h2
            exact Or.inr ⟨s₁.down.2.val, by dsimp; omega, Event.id?_invoke _ _ _ _⟩)
        (by
          intro e' he'
          rcases List.mem_append.mp he' with h1 | h2
          · exact hrep e' h1
          · rw [List.mem_singleton] at h2; subst h2
            exact Or.inr (Event.rep?_invoke _ _ _ _))
        (by rw [hf₀', hf₀])
        (by rw [hf₁', List.length_append, List.length_singleton, hf₁])
        (by
          intro k hk hks
          have hk' : k < (ts₁.filter (fun e ↦ decide (e.rep? = some r₀))).length := by
            simpa [hf₀'] using hk
          obtain ⟨w', hw'⟩ := hg₀ k hk' hks
          refine ⟨w', ?_⟩
          simpa [hf₀'] using hw')
        (by
          intro k hk hks
          have hk_len : k < (ts₁.filter (fun e ↦ decide (e.rep? = some r₁))).length + 1 := by
            simpa [hf₁'] using hk
          by_cases hlt : k < (ts₁.filter (fun e ↦ decide (e.rep? = some r₁))).length
          · obtain ⟨w', hw'⟩ := hg₁ k hlt hks
            refine ⟨w', ?_⟩
            have hget : ((ts₁ ++ [e₁]).filter (fun e ↦ decide (e.rep? = some r₁)))[k]'hk =
                (ts₁.filter (fun e ↦ decide (e.rep? = some r₁)))[k]'hlt := by
              simp only [hf₁', List.getElem_append_left hlt]
            exact hget.trans hw'
          · have hkEq : k = s₁.down.2.val := by omega
            refine ⟨w, ?_⟩
            have hget : ((ts₁ ++ [e₁]).filter (fun e ↦ decide (e.rep? = some r₁)))[k]'hk = e₁ := by
              simp only [hf₁']
              rw [List.getElem_append_right (by omega)]
              simp [hf₁, hkEq]
            rw [hget]
            simp only [e₁, hkEq])
      have hassoc : (ts₁ ++ [e₁]) ++ t' = ts₁ ++ e₁ :: t' := by simp [List.append_assoc]
      rw [hassoc] at hstep
      exact hstep

/-- A well-formed finite two-replica `Program O` running `sched₀` on `r₀` and `sched₁` on `r₁`. -/
def twoReplicaProgram (O : OpSpec Id Rep Op Obj Val)
    (r₀ r₁ : Rep) (hr : r₀ ≠ r₁) (ids₀ ids₁ : ℕ → Id)
    (hInj₀ : Function.Injective ids₀) (hInj₁ : Function.Injective ids₁)
    (hDisjIds : ∀ i j, ids₀ i ≠ ids₁ j)
    (sched₀ sched₁ : List Op)
    (hAllow₀ : ∀ op ∈ sched₀, op ∈ O.allowedOps)
    (hAllow₁ : ∀ op ∈ sched₁, op ∈ O.allowedOps) : Program O where
  State := TwoRepState.{max u₁ u₂ u₃ u₄ u₅} sched₀.length sched₁.length
  lts := twoReplicaLTS r₀ r₁ ids₀ ids₁ sched₀ sched₁
  init := ULift.up (0, 0)
  only_invoke := by
    rintro s e s' (⟨ha, w, rfl, _⟩ | ⟨hb, w, rfl, _⟩)
    · exact ⟨ids₀ s.down.1.val, r₀, sched₀[s.down.1.val]'ha, w, rfl,
        hAllow₀ _ (List.getElem_mem ha)⟩
    · exact ⟨ids₁ s.down.2.val, r₁, sched₁[s.down.2.val]'hb, w, rfl,
        hAllow₁ _ (List.getElem_mem hb)⟩
  receptive := by
    rintro s i r op w s' (⟨ha, w₀, hEq, hs'⟩ | ⟨hb, w₀, hEq, hs'⟩) w'
    · injection hEq with hi hr' hop _
      subst hi hr' hop
      exact ⟨s', Or.inl ⟨ha, w', rfl, hs'⟩⟩
    · injection hEq with hi hr' hop _
      subst hi hr' hop
      exact ⟨s', Or.inr ⟨hb, w', rfl, hs'⟩⟩
  unique_ids := by
    classical
    intro ts ⟨s, hmtr⟩
    exact (twoReplicaLTS_mtr_inv hr hInj₀ hInj₁ hDisjIds hmtr).2.1
  isFinite := by
    classical
    refine ⟨sched₀.length + sched₁.length, ?_⟩
    intro ts ⟨s, hmtr⟩
    have hlen := (twoReplicaLTS_mtr_inv hr hInj₀ hInj₁ hDisjIds hmtr).1
    have h1 := s.down.1.isLt
    have h2 := s.down.2.isLt
    omega

/-- Helper: chronological order in `(execEvents t).filter (rep? = some r)` matches `traceSo t`. -/
private theorem filtered_execEvents_ord_iff_traceSo [DecidableEq Rep]
    {Msg : Type (max u₁ u₂ u₃ u₄ u₅)}
    {t : List (ImplAction Id Rep Op Obj Val Msg)} (ht : TraceWellFormed t) (r : Rep)
    (i j : Fin ((ImplAction.execEvents t).filter (fun e ↦ decide (e.rep? = some r))).length) :
    i.val < j.val ↔
      traceSo t
        (((ImplAction.execEvents t).filter (fun e ↦ decide (e.rep? = some r)))[i])
        (((ImplAction.execEvents t).filter (fun e ↦ decide (e.rep? = some r)))[j]) := by
  have hsub : ∀ (u : List (ImplAction Id Rep Op Obj Val Msg)) (p : Event Id Rep Op Obj Val → Bool)
      (hnd : ∀ (i₁ i₂ : Fin u.length) (e₁ e₂ : Event Id Rep Op Obj Val)
        (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)),
        u[i₁] = .exec e₁ w₁ → u[i₂] = .exec e₂ w₂ → e₁ = e₂ → i₁ = i₂)
      (x y : Event Id Rep Op Obj Val) (L : List (Event Id Rep Op Obj Val))
      (hL : L = (ImplAction.execEvents u).filter p),
      (∃ (k₁ k₂ : Fin L.length), k₁.val < k₂.val ∧ L[k₁] = x ∧ L[k₂] = y) ↔
      (p x = true ∧ p y = true ∧
        ∃ (j₁ j₂ : Fin u.length) (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)),
          j₁.val < j₂.val ∧ u[j₁] = .exec x w₁ ∧ u[j₂] = .exec y w₂) := by
    intro u p
    induction u with
    | nil =>
      intro _ x y L hL
      rw [ImplAction.execEvents_nil, List.filter_nil] at hL; subst hL
      exact ⟨fun ⟨k₁, _⟩ ↦ Fin.elim0 k₁, fun ⟨_, _, j₁, _⟩ ↦ Fin.elim0 j₁⟩
    | cons act us ih =>
      intro hnd x y L hL
      have hnd_tail : ∀ (i₁ i₂ : Fin us.length) (e₁ e₂ : Event Id Rep Op Obj Val)
          (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)),
          us[i₁] = .exec e₁ w₁ → us[i₂] = .exec e₂ w₂ → e₁ = e₂ → i₁ = i₂ :=
        fun i₁ i₂ e₁ e₂ w₁ w₂ h₁ h₂ heq ↦
          Fin.succ_injective _ (hnd i₁.succ i₂.succ e₁ e₂ w₁ w₂ h₁ h₂ heq)
      cases act with
      | send r' m =>
        rw [ImplAction.execEvents_cons_send] at hL
        refine (ih hnd_tail x y L hL).trans ⟨?_, ?_⟩
        · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
          exact ⟨px, py, j₁.succ, j₂.succ, w₁, w₂, Nat.succ_lt_succ hlt, hj₁, hj₂⟩
        · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
          cases j₁ using Fin.cases with
          | zero => cases hj₁
          | succ j₁' =>
            cases j₂ using Fin.cases with
            | zero => simp only [Fin.val_zero, Fin.val_succ] at hlt; omega
            | succ j₂' => exact ⟨px, py, j₁', j₂', w₁, w₂, Nat.lt_of_succ_lt_succ hlt, hj₁, hj₂⟩
      | recv r' m =>
        rw [ImplAction.execEvents_cons_recv] at hL
        refine (ih hnd_tail x y L hL).trans ⟨?_, ?_⟩
        · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
          exact ⟨px, py, j₁.succ, j₂.succ, w₁, w₂, Nat.succ_lt_succ hlt, hj₁, hj₂⟩
        · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
          cases j₁ using Fin.cases with
          | zero => cases hj₁
          | succ j₁' =>
            cases j₂ using Fin.cases with
            | zero => simp only [Fin.val_zero, Fin.val_succ] at hlt; omega
            | succ j₂' => exact ⟨px, py, j₁', j₂', w₁, w₂, Nat.lt_of_succ_lt_succ hlt, hj₁, hj₂⟩
      | internal r' =>
        rw [ImplAction.execEvents_cons_internal] at hL
        refine (ih hnd_tail x y L hL).trans ⟨?_, ?_⟩
        · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
          exact ⟨px, py, j₁.succ, j₂.succ, w₁, w₂, Nat.succ_lt_succ hlt, hj₁, hj₂⟩
        · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
          cases j₁ using Fin.cases with
          | zero => cases hj₁
          | succ j₁' =>
            cases j₂ using Fin.cases with
            | zero => simp only [Fin.val_zero, Fin.val_succ] at hlt; omega
            | succ j₂' => exact ⟨px, py, j₁', j₂', w₁, w₂, Nat.lt_of_succ_lt_succ hlt, hj₁, hj₂⟩
      | exec e₀ w₀ =>
        rw [ImplAction.execEvents_cons_exec, List.filter_cons] at hL
        by_cases hpe₀ : p e₀ = true
        · simp only [hpe₀, ↓reduceIte] at hL; subst hL
          constructor
          · rintro ⟨k₁, k₂, hlt, hk₁, hk₂⟩
            cases k₁ using Fin.cases with
            | zero =>
              cases k₂ using Fin.cases with
              | zero => simp only [Fin.val_zero] at hlt; omega
              | succ k₂' =>
                change e₀ = x at hk₁
                change ((ImplAction.execEvents us).filter p)[k₂'] = y at hk₂
                subst hk₁
                have hymem : y ∈ (ImplAction.execEvents us).filter p := by
                  rw [← hk₂]; exact List.getElem_mem k₂'.isLt
                rw [List.mem_filter] at hymem
                obtain ⟨j₂', w₂, hj₂'⟩ := ImplAction.mem_execEvents_iff.mp hymem.1
                exact ⟨hpe₀, hymem.2, 0, j₂'.succ, w₀, w₂, Nat.zero_lt_succ _, rfl, hj₂'⟩
            | succ k₁' =>
              cases k₂ using Fin.cases with
              | zero => simp only [Fin.val_zero, Fin.val_succ] at hlt; omega
              | succ k₂' =>
                obtain ⟨px, py, j₁', j₂', w₁, w₂, hlt', hj₁', hj₂'⟩ :=
                  (ih hnd_tail x y _ rfl).mp ⟨k₁', k₂', Nat.lt_of_succ_lt_succ hlt, hk₁, hk₂⟩
                exact ⟨px, py, j₁'.succ, j₂'.succ, w₁, w₂, Nat.succ_lt_succ hlt', hj₁', hj₂'⟩
          · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
            cases j₁ using Fin.cases with
            | zero =>
              cases j₂ using Fin.cases with
              | zero => simp only [Fin.val_zero] at hlt; omega
              | succ j₂' =>
                change ImplAction.exec e₀ w₀ = ImplAction.exec x w₁ at hj₁
                change us[j₂'] = ImplAction.exec y w₂ at hj₂
                have hx := (ImplAction.exec.inj hj₁).1; subst hx
                have hymem : y ∈ (ImplAction.execEvents us).filter p :=
                  List.mem_filter.mpr ⟨ImplAction.mem_execEvents_iff.mpr ⟨j₂', w₂, hj₂⟩, py⟩
                obtain ⟨k₂', hk₂'lt, hk₂'eq⟩ := List.getElem_of_mem hymem
                exact ⟨0, ⟨k₂' + 1, Nat.succ_lt_succ hk₂'lt⟩, Nat.zero_lt_succ _, rfl, hk₂'eq⟩
            | succ j₁' =>
              cases j₂ using Fin.cases with
              | zero => simp only [Fin.val_zero, Fin.val_succ] at hlt; omega
              | succ j₂' =>
                obtain ⟨k₁', k₂', hlt', hk₁', hk₂'⟩ := (ih hnd_tail x y _ rfl).mpr
                  ⟨px, py, j₁', j₂', w₁, w₂, Nat.lt_of_succ_lt_succ hlt, hj₁, hj₂⟩
                exact ⟨k₁'.succ, k₂'.succ, Nat.succ_lt_succ hlt', hk₁', hk₂'⟩
        · simp only [hpe₀] at hL
          refine (ih hnd_tail x y L hL).trans ⟨?_, ?_⟩
          · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
            exact ⟨px, py, j₁.succ, j₂.succ, w₁, w₂, Nat.succ_lt_succ hlt, hj₁, hj₂⟩
          · rintro ⟨px, py, j₁, j₂, w₁, w₂, hlt, hj₁, hj₂⟩
            cases j₁ using Fin.cases with
            | zero =>
              change ImplAction.exec e₀ w₀ = ImplAction.exec x w₁ at hj₁
              have := (ImplAction.exec.inj hj₁).1; subst this
              exact (hpe₀ px).elim
            | succ j₁' =>
              cases j₂ using Fin.cases with
              | zero => simp only [Fin.val_zero, Fin.val_succ] at hlt; omega
              | succ j₂' => exact ⟨px, py, j₁', j₂', w₁, w₂, Nat.lt_of_succ_lt_succ hlt, hj₁, hj₂⟩
  let L := (ImplAction.execEvents t).filter (fun e ↦ decide (e.rep? = some r))
  have hnd_t : ∀ (i₁ i₂ : Fin t.length) (e₁ e₂ : Event Id Rep Op Obj Val)
      (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)),
      t[i₁] = .exec e₁ w₁ → t[i₂] = .exec e₂ w₂ → e₁ = e₂ → i₁ = i₂ :=
    fun i₁ i₂ e₁ e₂ w₁ w₂ h₁ h₂ hEq ↦ ht.unique_ids i₁ i₂ e₁ e₂ w₁ w₂ h₁ h₂ (congrArg Event.id? hEq)
  have hnd_L : L.Nodup := by
    have hnd_ex : (ImplAction.execEvents t).Nodup := by
      have hgen : ∀ (u : List (ImplAction Id Rep Op Obj Val Msg)),
          (∀ (i₁ i₂ : Fin u.length) (e₁ e₂ : Event Id Rep Op Obj Val)
            (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)),
            u[i₁] = .exec e₁ w₁ → u[i₂] = .exec e₂ w₂ → e₁ = e₂ → i₁ = i₂) →
          (ImplAction.execEvents u).Nodup := by
        intro u
        induction u with
        | nil => intro _; rw [ImplAction.execEvents_nil]; exact List.nodup_nil
        | cons act us ih =>
          intro hnd
          have hnd_tail : ∀ (i₁ i₂ : Fin us.length) (e₁ e₂ : Event Id Rep Op Obj Val)
              (w₁ w₂ : Obj → Set (Event Id Rep Op Obj Val)),
              us[i₁] = .exec e₁ w₁ → us[i₂] = .exec e₂ w₂ → e₁ = e₂ → i₁ = i₂ :=
            fun i₁ i₂ e₁ e₂ w₁ w₂ h₁ h₂ heq ↦
              Fin.succ_injective _ (hnd i₁.succ i₂.succ e₁ e₂ w₁ w₂ h₁ h₂ heq)
          cases act with
          | send _ _ => rw [ImplAction.execEvents_cons_send]; exact ih hnd_tail
          | recv _ _ => rw [ImplAction.execEvents_cons_recv]; exact ih hnd_tail
          | internal _ => rw [ImplAction.execEvents_cons_internal]; exact ih hnd_tail
          | exec e₀ w₀ =>
            rw [ImplAction.execEvents_cons_exec, List.nodup_cons]
            refine ⟨?_, ih hnd_tail⟩
            intro hmem
            obtain ⟨j, w', hj⟩ := ImplAction.mem_execEvents_iff.mp hmem
            have hEq := hnd 0 j.succ e₀ e₀ w₀ w' rfl hj rfl
            exact Fin.succ_ne_zero j hEq.symm
      exact hgen t hnd_t
    exact List.Nodup.filter _ hnd_ex
  rw [traceSo_iff]
  constructor
  · intro hlt
    obtain ⟨px, py, j₁, j₂, w₁, w₂, hjlt, hj₁, hj₂⟩ :=
      (hsub t (fun e ↦ decide (e.rep? = some r)) hnd_t L[i] L[j] L rfl).mp ⟨i, j, hlt, rfl, rfl⟩
    exact Or.inr ⟨j₁, j₂, w₁, w₂, r, hjlt, hj₁, hj₂, of_decide_eq_true px, of_decide_eq_true py⟩
  · rintro (⟨hinit, _, _⟩ | ⟨j₁, j₂, w₁, w₂, r', hjlt, hj₁, hj₂, hr₁, hr₂⟩)
    · have hiMem : L[i] ∈ ImplAction.execEvents t :=
        (List.mem_filter.mp (List.getElem_mem i.isLt)).1
      obtain ⟨j₀, w₀, hj₀⟩ := ImplAction.mem_execEvents_iff.mp hiMem
      exact (ht.no_init j₀ L[i] w₀ hj₀ hinit).elim
    · have hrEq : r' = r := by
        have hiF := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem i.isLt)).2
        change L[i.val].rep? = some r' at hr₁
        rw [hiF] at hr₁
        exact (Option.some.inj hr₁).symm
      subst r'
      obtain ⟨k₁, k₂, hklt, hk₁, hk₂⟩ :=
        (hsub t (fun e ↦ decide (e.rep? = some r)) hnd_t L[i] L[j] L rfl).mpr
          ⟨decide_eq_true hr₁, decide_eq_true hr₂, j₁, j₂, w₁, w₂, hjlt, hj₁, hj₂⟩
      have h1 : k₁ = i := Fin.ext ((List.Nodup.getElem_inj_iff hnd_L).mp hk₁)
      have h2 : k₂ = j := Fin.ext ((List.Nodup.getElem_inj_iff hnd_L).mp hk₂)
      subst h1 h2
      exact hklt

/-- Exact structural characterization of any `CC`-valid abstract execution `ξ` induced by a
receive-free terminal trace of `I ∥ twoReplicaProgram`: the events on `r₀` and `r₁` coincide with
`localRun O r₀ ids₀ sched₀` and `localRun O r₁ ids₁ sched₁`, exhaust all non-initial events of `ξ`,
and are ordered strictly by `ξ.so`. -/
theorem twoReplicaProgram_terminal_exec {O : OpSpec Id Rep Op Obj Val}
    {I : StorageImpl Id Rep Op Obj Val}
    {r₀ r₁ : Rep} (hr : r₀ ≠ r₁) {ids₀ ids₁ : ℕ → Id}
    (hInj₀ : Function.Injective ids₀) (hInj₁ : Function.Injective ids₁)
    (hDisjIds : ∀ i j, ids₀ i ≠ ids₁ j)
    {sched₀ sched₁ : List Op}
    (hAllow₀ : ∀ op ∈ sched₀, op ∈ O.allowedOps)
    (hAllow₁ : ∀ op ∈ sched₁, op ∈ O.allowedOps)
    {t : List (ImplAction Id Rep Op Obj Val I.Msg)}
    {s : I.State}
    {q : (twoReplicaProgram O r₀ r₁ hr ids₀ ids₁ hInj₀ hInj₁ hDisjIds
      sched₀ sched₁ hAllow₀ hAllow₁).State}
    (hmtr : (asymmetricParallel I.lts (twoReplicaProgram O r₀ r₁ hr ids₀ ids₁ hInj₀ hInj₁ hDisjIds
      sched₀ sched₁ hAllow₀ hAllow₁).lts).MTr (I.init, (twoReplicaProgram O r₀ r₁ hr ids₀ ids₁ hInj₀
        hInj₁ hDisjIds sched₀ sched₁ hAllow₀ hAllow₁).init) t (s, q))
    (hterm : (twoReplicaProgram O r₀ r₁ hr ids₀ ids₁ hInj₀ hInj₁ hDisjIds
      sched₀ sched₁ hAllow₀ hAllow₁).lts.IsTerminal q)
    (hnr : ∀ a ∈ t, ¬ a.isRecv)
    {ξ : AbstractExecution Id Rep Op Obj Val}
    (hind : IsInducedExec t (traceWellFormed_of_parallel I _ ⟨(s, q), hmtr⟩) ξ)
    (hCC : OpSpec.IsValidExec ConsistencyModel.CC O ξ) :
    let evs₀ := localRun O r₀ ids₀ sched₀
    let evs₁ := localRun O r₁ ids₁ sched₁
    (∀ e, e ∈ evs₀ ↔ e ∈ ξ.events ∧ e.rep? = some r₀) ∧
    (∀ e, e ∈ evs₁ ↔ e ∈ ξ.events ∧ e.rep? = some r₁) ∧
    (∀ e ∈ ξ.events, e = Event.init ∨ e ∈ evs₀ ∨ e ∈ evs₁) ∧
    (∀ (i j : Fin evs₀.length), i.val < j.val ↔ ξ.so evs₀[i] evs₀[j]) ∧
    (∀ (i j : Fin evs₁.length), i.val < j.val ↔ ξ.so evs₁[i] evs₁[j]) := by
  classical
  let P := twoReplicaProgram O r₀ r₁ hr ids₀ ids₁ hInj₀ hInj₁ hDisjIds
    sched₀ sched₁ hAllow₀ hAllow₁
  have hPmtr : (twoReplicaLTS r₀ r₁ ids₀ ids₁ sched₀ sched₁).MTr (ULift.up (0, 0))
      (ImplAction.execEvents t) q := asymmetricParallel_proj_program hmtr
  obtain ⟨_, _, hrepAll, hf₀Len, hf₁Len, hg₀, hg₁⟩ :=
    twoReplicaLTS_mtr_inv hr hInj₀ hInj₁ hDisjIds hPmtr
  have hq0 : q.down.1.val = sched₀.length := by
    by_contra hne
    have hlt : q.down.1.val < sched₀.length := by have := q.down.1.isLt; omega
    exact hterm _ _ (Or.inl ⟨hlt, fun _ ↦ none, rfl, rfl⟩)
  have hq1 : q.down.2.val = sched₁.length := by
    by_contra hne
    have hlt : q.down.2.val < sched₁.length := by have := q.down.2.isLt; omega
    exact hterm _ _ (Or.inr ⟨hlt, fun _ ↦ none, rfl, rfl⟩)
  let hwf := traceWellFormed_of_parallel I P ⟨(s, q), hmtr⟩
  have hrb : ξ.rb = ξ.so := hind.rb_eq_so_of_no_recv hnr
  have hind' := isInducedExec_iff.mp hind
  have hev_eq : ξ.events = traceEvents t := by
    rw [← traceHistory_events t hwf, ← hind'.1]
  have hso_eq : ξ.so = traceSo t := by
    rw [← traceHistory_so t hwf, ← hind'.1]
  let E₀ := (ImplAction.execEvents t).filter (fun e ↦ decide (e.rep? = some r₀))
  let E₁ := (ImplAction.execEvents t).filter (fun e ↦ decide (e.rep? = some r₁))
  have hE₀_mem : ∀ e, e ∈ E₀ ↔ e ∈ ξ.events ∧ e.rep? = some r₀ := by
    intro e
    rw [hev_eq, mem_traceEvents_iff, List.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr h1, of_decide_eq_true h2⟩
    · rintro ⟨rfl | h1, h2⟩
      · rw [Event.rep?_init] at h2; cases h2
      · exact ⟨h1, decide_eq_true h2⟩
  have hE₁_mem : ∀ e, e ∈ E₁ ↔ e ∈ ξ.events ∧ e.rep? = some r₁ := by
    intro e
    rw [hev_eq, mem_traceEvents_iff, List.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Or.inr h1, of_decide_eq_true h2⟩
    · rintro ⟨rfl | h1, h2⟩
      · rw [Event.rep?_init] at h2; cases h2
      · exact ⟨h1, decide_eq_true h2⟩
  have hE₀_so : ∀ (i j : Fin E₀.length), i.val < j.val ↔ ξ.so E₀[i] E₀[j] := by
    intro i j; rw [hso_eq]; exact filtered_execEvents_ord_iff_traceSo hwf r₀ i j
  have hE₁_so : ∀ (i j : Fin E₁.length), i.val < j.val ↔ ξ.so E₁[i] E₁[j] := by
    intro i j; rw [hso_eq]; exact filtered_execEvents_ord_iff_traceSo hwf r₁ i j
  have hE₀_len : E₀.length = sched₀.length := hf₀Len.trans hq0
  have hE₁_len : E₁.length = sched₁.length := hf₁Len.trans hq1
  have hE₀_eq : E₀ = localRun O r₀ ids₀ sched₀ :=
    localRun_eq_of_cc_valid hCC hrb r₀ ids₀ sched₀ E₀ hE₀_len hE₀_mem hE₀_so (fun k hk ↦
      hg₀ k (hE₀_len.symm ▸ hk) hk)
  have hE₁_eq : E₁ = localRun O r₁ ids₁ sched₁ :=
    localRun_eq_of_cc_valid hCC hrb r₁ ids₁ sched₁ E₁ hE₁_len hE₁_mem hE₁_so (fun k hk ↦
      hg₁ k (hE₁_len.symm ▸ hk) hk)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [← hE₀_eq] using hE₀_mem
  · simpa [← hE₁_eq] using hE₁_mem
  · intro e he
    rw [hev_eq, mem_traceEvents_iff] at he
    rcases he with rfl | heEx
    · exact Or.inl rfl
    · rcases hrepAll e heEx with hr₀ | hr₁
      · exact Or.inr (Or.inl (hE₀_eq ▸ List.mem_filter.mpr ⟨heEx, decide_eq_true hr₀⟩))
      · exact Or.inr (Or.inr (hE₁_eq ▸ List.mem_filter.mpr ⟨heEx, decide_eq_true hr₁⟩))
  · intro i j
    have hi : i.val < E₀.length := by rw [hE₀_eq]; exact i.isLt
    have hj : j.val < E₀.length := by rw [hE₀_eq]; exact j.isLt
    have h := hE₀_so ⟨i.val, hi⟩ ⟨j.val, hj⟩
    have hget_i : E₀[i.val]'hi = (localRun O r₀ ids₀ sched₀)[i.val]'i.isLt := by
      simp [hE₀_eq]
    have hget_j : E₀[j.val]'hj = (localRun O r₀ ids₀ sched₀)[j.val]'j.isLt := by
      simp [hE₀_eq]
    simpa only [Fin.getElem_fin, hget_i, hget_j] using h
  · intro i j
    have hi : i.val < E₁.length := by rw [hE₁_eq]; exact i.isLt
    have hj : j.val < E₁.length := by rw [hE₁_eq]; exact j.isLt
    have h := hE₁_so ⟨i.val, hi⟩ ⟨j.val, hj⟩
    have hget_i : E₁[i.val]'hi = (localRun O r₁ ids₁ sched₁)[i.val]'i.isLt := by
      simp [hE₁_eq]
    have hget_j : E₁[j.val]'hj = (localRun O r₁ ids₁ sched₁)[j.val]'j.isLt := by
      simp [hE₁_eq]
    simpa only [Fin.getElem_fin, hget_i, hget_j] using h

end TwoReplicaProgram

end Papers.arxiv_2510_21304
