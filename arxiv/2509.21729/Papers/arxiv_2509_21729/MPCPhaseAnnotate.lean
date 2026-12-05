module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21729.MPCPhaseHelpers
public import Papers.arxiv_2509_21729.MPCPhases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# MPC Phase State, Partition Sums, and Edge-Mask Annotation

Foundational data structures and graph-annotation primitives for the parallel Algorithm 2 MPC
protocol (`MPCPhaseStageAB.lean`, `MPCPhaseProtocol.lean`, `MPCBinarySearch.lean`):

* `PhaseMachineState` / `phaseStateCodec`: per-machine state carried across Algorithm 2 phases.
* `leftSetOf` / `rightSetOf` and `EdgePartitionRep` graph-sum lemmas (`sum_left`, `sum_right`,
  `sum_all`, `card_filter_left_eq_degLeft`, `card_filter_right_eq_degRight`,
  `card_filter_all_eq_edgesBetween`).
* `mpcAnnotateMaskPair` / `mpcAnnotateMaskPair_spec`: attaches both left (`e.1`) and right
  (`n_V + e.2`) vertex payloads to every edge across all machines.
* `StageABOut` / `stageABCodec`: interface between Stage AB and Stage CDE.
-/

public section

namespace Papers.arxiv_2509_21729

section PhaseStateAndPartition

/-- Per-machine state carried across phases of a fixed `D`-test in the MPC protocol. -/
@[ext]
structure PhaseMachineState where
  /-- Outer binary-search carry words (preserved untouched through every phase). -/
  bsCarry : List ℕ
  /-- Original directed edges `(u, v)` assigned to this machine. -/
  edges : List (ℕ × ℕ)
  /-- Packed `K_z`-bit active vertex mask (for vertex machines `p < 2 * n_V`). -/
  activeBits : List ℕ
  /-- Packed `K_z`-bit potential-set vertex mask (for vertex machines `p < 2 * n_V`). -/
  potActiveBits : List ℕ
  /-- Packed `K_z`-bit flag indicating which guesses already recorded a potential pair. -/
  potFoundBits : List ℕ

/-- `WordCodec` for `PhaseMachineState`. -/
def phaseStateCodec : WordCodec PhaseMachineState where
  encode s := encWordLists
    [s.bsCarry, encNatPairs s.edges, s.activeBits, s.potActiveBits, s.potFoundBits]
  decode raw :=
    let xs := decWordLists raw
    ⟨xs.getD 0 [], decNatPairs (xs.getD 1 []), xs.getD 2 [], xs.getD 3 [], xs.getD 4 []⟩
  left_inv s := by
    cases s with
    | mk bs es act pot pf =>
      simp only [decWordLists_encWordLists, List.getD_eq_getElem?_getD]
      simp [decNatPairs_encNatPairs]

/-- Word-length upper bound for `phaseStateCodec`. -/
theorem phaseStateCodec_length_le (W_ext E_cap W_mask : ℕ) (s : PhaseMachineState)
    (hbs : s.bsCarry.length ≤ W_ext) (he : s.edges.length ≤ E_cap)
    (ha : s.activeBits.length ≤ W_mask) (hp : s.potActiveBits.length ≤ W_mask)
    (hf : s.potFoundBits.length ≤ W_mask) :
    (phaseStateCodec.encode s).length ≤ W_ext + 2 * E_cap + 3 * W_mask + 5 := by
  dsimp only [phaseStateCodec]
  rw [encWordLists_length]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, encNatPairs_length]
  omega

/-- Left vertex subset `S_g ⊆ V` encoded by packed bitmasks on machines `0 .. n_V - 1`. -/
def leftSetOf {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V) (hn : 2 * n_V ≤ N)
    (b : ℕ) (bits : Fin N → List ℕ) (g : ℕ) : Finset V :=
  (Finset.univ.filter fun u : Fin n_V ↦
    testPackedBit b (bits ⟨u.val, by omega⟩) g = true).map eV.symm.toEmbedding

/-- Right vertex subset `T_g ⊆ V` encoded by packed bitmasks on machines `n_V .. 2 * n_V - 1`. -/
def rightSetOf {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V) (hn : 2 * n_V ≤ N)
    (b : ℕ) (bits : Fin N → List ℕ) (g : ℕ) : Finset V :=
  (Finset.univ.filter fun v : Fin n_V ↦
    testPackedBit b (bits ⟨n_V + v.val, by omega⟩) g = true).map eV.symm.toEmbedding

/-- Membership characterization for `leftSetOf`. -/
theorem mem_leftSetOf_iff {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V) (hn : 2 * n_V ≤ N)
    (b : ℕ) (bits : Fin N → List ℕ) (g : ℕ) (u : V) :
    u ∈ leftSetOf eV hn b bits g ↔
      testPackedBit b (bits ⟨(eV u).val, by omega⟩) g = true := by
  dsimp only [leftSetOf]
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    simpa [Equiv.apply_symm_apply] using hi.2
  · intro h
    refine ⟨eV u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
    simp

/-- Membership characterization for `rightSetOf`. -/
theorem mem_rightSetOf_iff {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V) (hn : 2 * n_V ≤ N)
    (b : ℕ) (bits : Fin N → List ℕ) (g : ℕ) (v : V) :
    v ∈ rightSetOf eV hn b bits g ↔
      testPackedBit b (bits ⟨n_V + (eV v).val, by omega⟩) g = true := by
  dsimp only [rightSetOf]
  rw [Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    simpa [Equiv.apply_symm_apply] using hi.2
  · intro h
    refine ⟨eV v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
    simp

/-- Cardinality of `leftSetOf` equals the sum of indicator bits over all `N` machines. -/
theorem leftSetOf_card_eq_sum {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V) (hn : 2 * n_V ≤ N)
    (b : ℕ) (bits : Fin N → List ℕ) (g : ℕ) :
    (leftSetOf eV hn b bits g).card =
      ((List.finRange N).map fun p ↦
        if p.val < n_V && testPackedBit b (bits p) g then 1 else 0).sum := by
  dsimp only [leftSetOf]
  rw [Finset.card_map]
  have hgen : ∀ (l : List (Fin N)) (Q : Fin N → Bool),
      (l.map fun p ↦ if Q p then 1 else 0).sum = (l.filter Q).length := by
    intro l Q
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons]
      cases Q a <;> simp [ih, Nat.add_comm]
  rw [hgen, ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  refine Finset.card_bij (fun (u : Fin n_V) _ ↦ (⟨u.val, by omega⟩ : Fin N)) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨List.mem_finRange _, by simp [u.isLt, hu.2]⟩
  · intro u₁ _ u₂ _ h
    exact Fin.ext (show u₁.val = u₂.val from congrArg (Fin.val (n := N)) h)
  · intro p hp
    rw [List.mem_toFinset, List.mem_filter] at hp
    have hlt : p.val < n_V := by simpa using (Bool.and_eq_true_iff.mp hp.2).1
    have htb : testPackedBit b (bits p) g = true := (Bool.and_eq_true_iff.mp hp.2).2
    refine ⟨⟨p.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htb⟩, Fin.ext rfl⟩

/-- Cardinality of `rightSetOf` equals the sum of indicator bits over all `N` machines. -/
theorem rightSetOf_card_eq_sum {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V) (hn : 2 * n_V ≤ N)
    (b : ℕ) (bits : Fin N → List ℕ) (g : ℕ) :
    (rightSetOf eV hn b bits g).card =
      ((List.finRange N).map fun p ↦
        if decide (n_V ≤ p.val ∧ p.val < 2 * n_V) && testPackedBit b (bits p) g then 1
        else 0).sum := by
  dsimp only [rightSetOf]
  rw [Finset.card_map]
  have hgen : ∀ (l : List (Fin N)) (Q : Fin N → Bool),
      (l.map fun p ↦ if Q p then 1 else 0).sum = (l.filter Q).length := by
    intro l Q
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons]
      cases Q a <;> simp [ih, Nat.add_comm]
  rw [hgen, ← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _)]
  refine Finset.card_bij (fun (v : Fin n_V) _ ↦ (⟨n_V + v.val, by omega⟩ : Fin N)) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv
    rw [List.mem_toFinset, List.mem_filter]
    refine ⟨List.mem_finRange _, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨Nat.le_add_right _ _, show n_V + v.val < 2 * n_V by omega⟩, hv.2⟩
  · intro v₁ _ v₂ _ h
    have hv : n_V + v₁.val = n_V + v₂.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro p hp
    rw [List.mem_toFinset, List.mem_filter] at hp
    rw [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hlt : p.val - n_V < n_V := by omega
    have hadd : n_V + (p.val - n_V) = p.val := by omega
    have hfin : (⟨n_V + (p.val - n_V), by omega⟩ : Fin N) = p := Fin.ext hadd
    refine ⟨⟨p.val - n_V, hlt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hfin⟩
    simpa [hfin] using hp.2.2

/-- Predicate stating that `edges : Fin N → List (ℕ × ℕ)` faithfully partitions all directed
edges of `G` (via `eV : V ≃ Fin n_V`) with no duplicates across machines. -/
structure EdgePartitionRep {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V) (G : Digraph V)
    (edges : Fin N → List (ℕ × ℕ)) : Prop where
  /-- All stored endpoints lie in `0 .. n_V - 1`. -/
  edges_lt : ∀ p, ∀ e ∈ edges p, e.1 < n_V ∧ e.2 < n_V
  /-- Global flattened edge list has no duplicates. -/
  nodup : ((List.finRange N).flatMap edges).Nodup
  /-- Membership in the global edge list matches adjacency in `G`. -/
  mem_iff : ∀ (u v : Fin n_V),
    (u.val, v.val) ∈ (List.finRange N).flatMap edges ↔ G.Adj (eV.symm u) (eV.symm v)

/-- Sum of an indicator over all edges leaving `u` in an `EdgePartitionRep` equals the cardinality
of the matching out-neighbors of `eV.symm u` in `G`. -/
theorem EdgePartitionRep.sum_left {V : Type*} {N n_V : ℕ} {eV : V ≃ Fin n_V} {G : Digraph V}
    {edges : Fin N → List (ℕ × ℕ)} (hrep : EdgePartitionRep eV G edges)
    (u : Fin n_V) (P : Fin n_V → Bool) :
    let flat := (List.finRange N).flatMap edges
    ((flat.filter fun e ↦ e.1 == u.val).map fun e ↦
      if h : e.2 < n_V then if P ⟨e.2, h⟩ then 1 else 0 else 0).sum =
      (@Finset.filter (Fin n_V) (fun v ↦ G.Adj (eV.symm u) (eV.symm v) ∧ P v = true)
        (Classical.decPred _) Finset.univ).card := by
  classical
  intro flat
  let Q (e : ℕ × ℕ) : Bool :=
    (e.1 == u.val) && if h : e.2 < n_V then P ⟨e.2, h⟩ else false
  have hsum_len :
      ((flat.filter fun e ↦ e.1 == u.val).map fun e ↦
        if h : e.2 < n_V then if P ⟨e.2, h⟩ then 1 else 0 else 0).sum =
      (flat.filter Q).length := by
    have hgen : ∀ l : List (ℕ × ℕ),
        ((l.filter fun e ↦ e.1 == u.val).map fun e ↦
          if h : e.2 < n_V then if P ⟨e.2, h⟩ then 1 else 0 else 0).sum =
        (l.filter Q).length := by
      intro l
      induction l with
      | nil => simp
      | cons e es ih =>
        rw [List.filter_cons, List.filter_cons]
        by_cases he : e.1 = u.val
        · have hb : (e.1 == u.val) = true := beq_iff_eq.mpr he
          simp only [hb, ite_true, List.map_cons, List.sum_cons]
          by_cases hv : e.2 < n_V
          · simp only [dite_eq_left hv]
            cases hp : P ⟨e.2, hv⟩ <;> simp [Q, hb, hv, hp, ih, Nat.add_comm]
          · simp [Q, hb, hv, ih]
        · have hb : (e.1 == u.val) = false := beq_eq_false_iff_ne.mpr he
          simp [Q, hb, ih]
    exact hgen flat
  rw [hsum_len, ← List.toFinset_card_of_nodup (hrep.nodup.filter Q)]
  refine Finset.card_bij (fun (e : ℕ × ℕ) _ ↦
      if h : e.2 < n_V then (⟨e.2, h⟩ : Fin n_V) else u) ?_ ?_ ?_
  · intro e he
    rw [List.mem_toFinset, List.mem_filter] at he
    have hlt : e.1 < n_V ∧ e.2 < n_V := by
      obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp he.1
      exact hrep.edges_lt p e hp
    rw [dite_eq_left hlt.2]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hq := Bool.and_eq_true_iff.mp he.2
    have hu : e.1 = u.val := beq_iff_eq.mp hq.1
    rw [dite_eq_left hlt.2] at hq
    refine ⟨?_, hq.2⟩
    rw [← hrep.mem_iff]
    have heq : (u.val, e.2) = e := Prod.ext hu.symm rfl
    rw [heq]; exact he.1
  · intro e₁ he₁ e₂ he₂ heq
    rw [List.mem_toFinset, List.mem_filter] at he₁ he₂
    have h1 := (List.mem_flatMap.mp he₁.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e₁ hp
    have h2 := (List.mem_flatMap.mp he₂.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e₂ hp
    rw [dite_eq_left h1.2, dite_eq_left h2.2] at heq
    have hu1 : e₁.1 = u.val := beq_iff_eq.mp (Bool.and_eq_true_iff.mp he₁.2).1
    have hu2 : e₂.1 = u.val := beq_iff_eq.mp (Bool.and_eq_true_iff.mp he₂.2).1
    exact Prod.ext (hu1.trans hu2.symm) (congrArg Fin.val heq)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨(u.val, v.val), ?_, by simp [v.isLt]⟩
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨(hrep.mem_iff u v).mpr hv.1, by simp [Q, v.isLt, hv.2]⟩

/-- Sum of an indicator over all edges entering `v` in an `EdgePartitionRep` equals the cardinality
of the matching in-neighbors of `eV.symm v` in `G`. -/
theorem EdgePartitionRep.sum_right {V : Type*} {N n_V : ℕ} {eV : V ≃ Fin n_V} {G : Digraph V}
    {edges : Fin N → List (ℕ × ℕ)} (hrep : EdgePartitionRep eV G edges)
    (v : Fin n_V) (P : Fin n_V → Bool) :
    let flat := (List.finRange N).flatMap edges
    ((flat.filter fun e ↦ e.2 == v.val).map fun e ↦
      if h : e.1 < n_V then if P ⟨e.1, h⟩ then 1 else 0 else 0).sum =
      (@Finset.filter (Fin n_V) (fun u ↦ G.Adj (eV.symm u) (eV.symm v) ∧ P u = true)
        (Classical.decPred _) Finset.univ).card := by
  classical
  intro flat
  let Q (e : ℕ × ℕ) : Bool :=
    (e.2 == v.val) && if h : e.1 < n_V then P ⟨e.1, h⟩ else false
  have hsum_len :
      ((flat.filter fun e ↦ e.2 == v.val).map fun e ↦
        if h : e.1 < n_V then if P ⟨e.1, h⟩ then 1 else 0 else 0).sum =
      (flat.filter Q).length := by
    have hgen : ∀ l : List (ℕ × ℕ),
        ((l.filter fun e ↦ e.2 == v.val).map fun e ↦
          if h : e.1 < n_V then if P ⟨e.1, h⟩ then 1 else 0 else 0).sum =
        (l.filter Q).length := by
      intro l
      induction l with
      | nil => simp
      | cons e es ih =>
        rw [List.filter_cons, List.filter_cons]
        by_cases he : e.2 = v.val
        · have hb : (e.2 == v.val) = true := beq_iff_eq.mpr he
          simp only [hb, ite_true, List.map_cons, List.sum_cons]
          by_cases hu : e.1 < n_V
          · simp only [dite_eq_left hu]
            cases hp : P ⟨e.1, hu⟩ <;> simp [Q, hb, hu, hp, ih, Nat.add_comm]
          · simp [Q, hb, hu, ih]
        · have hb : (e.2 == v.val) = false := beq_eq_false_iff_ne.mpr he
          simp [Q, hb, ih]
    exact hgen flat
  rw [hsum_len, ← List.toFinset_card_of_nodup (hrep.nodup.filter Q)]
  refine Finset.card_bij (fun (e : ℕ × ℕ) _ ↦
      if h : e.1 < n_V then (⟨e.1, h⟩ : Fin n_V) else v) ?_ ?_ ?_
  · intro e he
    rw [List.mem_toFinset, List.mem_filter] at he
    have hlt : e.1 < n_V ∧ e.2 < n_V := by
      obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp he.1
      exact hrep.edges_lt p e hp
    rw [dite_eq_left hlt.1]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hq := Bool.and_eq_true_iff.mp he.2
    have hv : e.2 = v.val := beq_iff_eq.mp hq.1
    rw [dite_eq_left hlt.1] at hq
    refine ⟨?_, hq.2⟩
    rw [← hrep.mem_iff]
    have heq : (e.1, v.val) = e := Prod.ext rfl hv.symm
    rw [heq]; exact he.1
  · intro e₁ he₁ e₂ he₂ heq
    rw [List.mem_toFinset, List.mem_filter] at he₁ he₂
    have h1 := (List.mem_flatMap.mp he₁.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e₁ hp
    have h2 := (List.mem_flatMap.mp he₂.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e₂ hp
    rw [dite_eq_left h1.1, dite_eq_left h2.1] at heq
    have hv1 : e₁.2 = v.val := beq_iff_eq.mp (Bool.and_eq_true_iff.mp he₁.2).1
    have hv2 : e₂.2 = v.val := beq_iff_eq.mp (Bool.and_eq_true_iff.mp he₂.2).1
    exact Prod.ext (congrArg Fin.val heq) (hv1.trans hv2.symm)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨(u.val, v.val), ?_, by simp [u.isLt]⟩
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨(hrep.mem_iff u v).mpr hu.1, by simp [Q, u.isLt, hu.2]⟩

/-- Sum of an indicator over all edges in an `EdgePartitionRep` equals the cardinality of the
matching directed edges in `G`. -/
theorem EdgePartitionRep.sum_all {V : Type*} {N n_V : ℕ} {eV : V ≃ Fin n_V} {G : Digraph V}
    {edges : Fin N → List (ℕ × ℕ)} (hrep : EdgePartitionRep eV G edges)
    (P : Fin n_V → Fin n_V → Bool) :
    let flat := (List.finRange N).flatMap edges
    (flat.map fun e ↦
      if h : e.1 < n_V ∧ e.2 < n_V then if P ⟨e.1, h.1⟩ ⟨e.2, h.2⟩ then 1 else 0
      else 0).sum =
      (@Finset.filter (Fin n_V × Fin n_V)
        (fun uv ↦ G.Adj (eV.symm uv.1) (eV.symm uv.2) ∧ P uv.1 uv.2 = true)
        (Classical.decPred _) Finset.univ).card := by
  classical
  intro flat
  let Q (e : ℕ × ℕ) : Bool :=
    if h : e.1 < n_V ∧ e.2 < n_V then P ⟨e.1, h.1⟩ ⟨e.2, h.2⟩ else false
  have hsum_len : (flat.map fun e ↦ if Q e then 1 else 0).sum = (flat.filter Q).length := by
    have hgen : ∀ l : List (ℕ × ℕ),
        (l.map fun e ↦ if Q e then 1 else 0).sum = (l.filter Q).length := by
      intro l
      induction l with
      | nil => simp
      | cons e es ih =>
        rw [List.map_cons, List.sum_cons, List.filter_cons]
        cases Q e <;> simp [ih, Nat.add_comm]
    exact hgen flat
  have hmap_eq : (flat.map fun e ↦
      if h : e.1 < n_V ∧ e.2 < n_V then if P ⟨e.1, h.1⟩ ⟨e.2, h.2⟩ then 1 else 0 else 0) =
      flat.map fun e ↦ if Q e then 1 else 0 := by
    apply List.map_congr_left
    intro e _
    dsimp only [Q]
    by_cases h : e.1 < n_V ∧ e.2 < n_V
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h]; rfl
  rw [hmap_eq, hsum_len, ← List.toFinset_card_of_nodup (hrep.nodup.filter Q)]
  rcases Nat.eq_zero_or_pos n_V with rfl | hpos
  · have hnil : flat = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro e he
      obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp he
      exact Nat.not_lt_zero _ (hrep.edges_lt p e hp).1
    have hempty : (@Finset.filter (Fin 0 × Fin 0)
        (fun uv ↦ G.Adj (eV.symm uv.1) (eV.symm uv.2) ∧ P uv.1 uv.2 = true)
        (Classical.decPred _) Finset.univ) = ∅ := Finset.eq_empty_of_isEmpty _
    change (List.filter Q flat).toFinset.card = _
    rw [hnil, hempty]; rfl
  · refine Finset.card_bij (fun (e : ℕ × ℕ) _ ↦
        if h : e.1 < n_V ∧ e.2 < n_V then (⟨e.1, h.1⟩, ⟨e.2, h.2⟩)
        else (⟨0, hpos⟩, ⟨0, hpos⟩))
      ?_ ?_ ?_
    · intro e he
      rw [List.mem_toFinset, List.mem_filter] at he
      have hlt : e.1 < n_V ∧ e.2 < n_V :=
        (List.mem_flatMap.mp he.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e hp
      rw [dite_eq_left hlt]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hq := he.2
      dsimp only [Q] at hq
      rw [dite_eq_left hlt] at hq
      exact ⟨(hrep.mem_iff ⟨e.1, hlt.1⟩ ⟨e.2, hlt.2⟩).mp he.1, hq⟩
    · intro e₁ he₁ e₂ he₂ heq
      rw [List.mem_toFinset, List.mem_filter] at he₁ he₂
      have h1 := (List.mem_flatMap.mp he₁.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e₁ hp
      have h2 := (List.mem_flatMap.mp he₂.1).elim fun p ⟨_, hp⟩ ↦ hrep.edges_lt p e₂ hp
      rw [dite_eq_left h1, dite_eq_left h2] at heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (congrArg Fin.val heq.1) (congrArg Fin.val heq.2)
    · rintro ⟨u, v⟩ huv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
      refine ⟨(u.val, v.val), ?_, by simp [u.isLt, v.isLt]⟩
      rw [List.mem_toFinset, List.mem_filter]
      exact ⟨(hrep.mem_iff u v).mpr huv.1, by simp [Q, u.isLt, v.isLt, huv.2]⟩

/-- Converting `Finset.univ.filter` count over `Fin n_V` to `degLeft G T (eV.symm u)`. -/
theorem card_filter_left_eq_degLeft {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V)
    (hn : 2 * n_V ≤ N) (G : Digraph V) (b : ℕ) (bits : Fin N → List ℕ)
    (g : ℕ) (u : Fin n_V) :
    (@Finset.filter (Fin n_V)
      (fun v ↦ G.Adj (eV.symm u) (eV.symm v) ∧
        testPackedBit b (bits ⟨n_V + v.val, by omega⟩) g = true)
      (Classical.decPred _) Finset.univ).card =
      degLeft G (rightSetOf eV hn b bits g) (eV.symm u) := by
  classical
  rw [degLeft_eq_card_filter]
  refine Finset.card_bij (fun (v : Fin n_V) _ ↦ eV.symm v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine ⟨(mem_rightSetOf_iff eV hn b bits g (eV.symm v)).mpr ?_, hv.1⟩
    simpa [Equiv.apply_symm_apply] using hv.2
  · intro v₁ _ v₂ _ h; exact eV.symm.injective h
  · intro y hy
    simp only [Finset.mem_filter] at hy
    refine ⟨eV y, ?_, eV.symm_apply_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by simpa [eV.symm_apply_apply] using hy.2,
      (mem_rightSetOf_iff eV hn b bits g y).mp hy.1⟩

/-- Converting `Finset.univ.filter` count over `Fin n_V` to `degRight G S (eV.symm v)`. -/
theorem card_filter_right_eq_degRight {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V)
    (hn : 2 * n_V ≤ N) (G : Digraph V) (b : ℕ) (bits : Fin N → List ℕ)
    (g : ℕ) (v : Fin n_V) :
    (@Finset.filter (Fin n_V)
      (fun u ↦ G.Adj (eV.symm u) (eV.symm v) ∧
        testPackedBit b (bits ⟨u.val, by omega⟩) g = true)
      (Classical.decPred _) Finset.univ).card =
      degRight G (leftSetOf eV hn b bits g) (eV.symm v) := by
  classical
  rw [degRight_eq_card_filter]
  refine Finset.card_bij (fun (u : Fin n_V) _ ↦ eV.symm u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    refine ⟨(mem_leftSetOf_iff eV hn b bits g (eV.symm u)).mpr ?_, hu.1⟩
    simpa [Equiv.apply_symm_apply] using hu.2
  · intro u₁ _ u₂ _ h; exact eV.symm.injective h
  · intro x hx
    simp only [Finset.mem_filter] at hx
    refine ⟨eV x, ?_, eV.symm_apply_apply x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by simpa [eV.symm_apply_apply] using hx.2,
      (mem_leftSetOf_iff eV hn b bits g x).mp hx.1⟩

/-- Converting `Finset.univ.filter` count over `Fin n_V × Fin n_V` to `(edgesBetween G S T).card`.
-/
theorem card_filter_all_eq_edgesBetween {V : Type*} {N n_V : ℕ} (eV : V ≃ Fin n_V)
    (hn : 2 * n_V ≤ N) (G : Digraph V) (b : ℕ) (bits : Fin N → List ℕ) (g : ℕ) :
    (@Finset.filter (Fin n_V × Fin n_V)
      (fun uv ↦ G.Adj (eV.symm uv.1) (eV.symm uv.2) ∧
        (testPackedBit b (bits ⟨uv.1.val, by omega⟩) g &&
          testPackedBit b (bits ⟨n_V + uv.2.val, by omega⟩) g) = true)
      (Classical.decPred _) Finset.univ).card =
      (edgesBetween G (leftSetOf eV hn b bits g) (rightSetOf eV hn b bits g)).card := by
  classical
  refine Finset.card_bij (fun (uv : Fin n_V × Fin n_V) _ ↦ (eV.symm uv.1, eV.symm uv.2))
    ?_ ?_ ?_
  · rintro ⟨u, v⟩ huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at huv
    rw [mem_edgesBetween]
    refine ⟨(mem_leftSetOf_iff eV hn b bits g (eV.symm u)).mpr (by simpa using huv.2.1),
      (mem_rightSetOf_iff eV hn b bits g (eV.symm v)).mpr (by simpa using huv.2.2), huv.1⟩
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (eV.symm.injective h.1) (eV.symm.injective h.2)
  · rintro ⟨x, y⟩ hxy
    rw [mem_edgesBetween] at hxy
    refine ⟨(eV x, eV y), ?_,
      Prod.ext (eV.symm_apply_apply x) (eV.symm_apply_apply y)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
    exact ⟨by simpa [eV.symm_apply_apply] using hxy.2.2,
      (mem_leftSetOf_iff eV hn b bits g x).mp hxy.1,
      (mem_rightSetOf_iff eV hn b bits g y).mp hxy.2.1⟩

/-- Helper rewriting `(List.finRange l.length).flatMap (fun i ↦ f l[i])` to `l.flatMap f`. -/
theorem flatMap_finRange_getElem {α β : Type*} (f : α → List β) :
    ∀ l : List α,
      (List.finRange l.length).flatMap (fun i ↦ f (l[i.val]'i.isLt)) = l.flatMap f
  | [] => rfl
  | a :: as => by
      dsimp only [List.length_cons]
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_cons, List.flatMap_map]
      exact congrArg (f a ++ ·) (flatMap_finRange_getElem f as)

end PhaseStateAndPartition

section AnnotateMaskPair

/-- Attach both left (`e.1`) and right (`n_V + e.2`) vertex payloads `hdrVal` to every edge `e`
on every machine in `2 * (D_key * (2 H + 1) + 2 H + 1)` rounds. -/
def mpcAnnotateMaskPair {N S : ℕ} (H B D_key n_V E_cap W_val : ℕ) :
    MPCProtocol N S
      ((D_key * (H + H + 1) + (H + H) + 1) + (D_key * (H + H + 1) + (H + H) + 1))
      (Fin N → List ℕ) :=
  let prep1 : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let p1 := decPair raw
      encPair raw p1.2
  let lookL := mpcVertexToEdgeLookup (N := N) (S := S) H B D_key n_V E_cap W_val false
  let mid : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let p1 := decPair raw
      let orig := decPair p1.1
      encPair (encPair orig.1 p1.2) orig.2
  let lookR := mpcVertexToEdgeLookup (N := N) (S := S) H B D_key n_V E_cap W_val true
  let fin : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let p1 := decPair raw
      let p0 := decPair p1.1
      encPair p0.1 (encPair p0.2 p1.2)
  ((((prep1.seq lookL).seq mid).seq lookR).seq fin).castRounds (by omega)

/-- Full specification of `mpcAnnotateMaskPair`: strict `ValidOn` and exact attachment of
`(valsL, valsR)` to every edge on every machine. -/
theorem mpcAnnotateMaskPair_spec {N S H B D_key n_V E_cap W_val W_carry : ℕ}
    (hH : 1 ≤ H) (hB : 2 ≤ B) (hN : N ≤ B ^ H) (hn_V : 2 * n_V ≤ N)
    (hkey_bound : 4 * n_V ≤ B ^ D_key)
    (carry : Fin N → List ℕ) (edges : Fin N → List (ℕ × ℕ)) (hdrVal : Fin N → List ℕ)
    (hcarry : ∀ p, (carry p).length ≤ W_carry)
    (hedges_len : ∀ p, (edges p).length ≤ E_cap)
    (hedges_lt : ∀ p, ∀ e ∈ edges p, e.1 < n_V ∧ e.2 < n_V)
    (hhdr_len : ∀ p, (hdrVal p).length ≤ W_val)
    (hS1 :
      let W_c2 := W_carry + 4 + 4 * E_cap + 2 * W_val + E_cap * (W_val + 1)
      let R_cap := E_cap + 1
      let W_pay := max 3 (W_val + 1)
      W_c2 + 2 + R_cap * (W_pay + W_val + 6) + (3 + H * B) * max (B + 1) (W_val + 4) ≤ S)
    (hS2 : B * (2 * max B (W_val + 3) + 2) ≤ S)
    (hS3 : (E_cap + 1) * (max 3 (W_val + 1) + 3) ≤ S) :
    let input := fun p ↦ encPair (carry p) (encPair (encNatPairs (edges p)) (hdrVal p))
    let P := mpcAnnotateMaskPair (N := N) (S := S) H B D_key n_V E_cap W_val
    let valsL := fun p ↦ (edges p).map fun e ↦ if h : e.1 < N then hdrVal ⟨e.1, h⟩ else []
    let valsR := fun p ↦ (edges p).map fun e ↦
      if h : n_V + e.2 < N then hdrVal ⟨n_V + e.2, h⟩ else []
    P.ValidOn input ∧
    ∀ q : Fin N,
      P.finalState input q =
        encPair (carry q) (encPair (encWordLists (valsL q)) (encWordLists (valsR q))) := by
  intro input P valsL valsR
  set W_in0 := W_carry + 2 + 2 * E_cap + W_val
  set W_c1 := W_in0
  set W_c2 := W_carry + 1 + E_cap * (W_val + 1)
  set R_cap := E_cap + 1
  set W_pay := max 3 (W_val + 1)
  change W_carry + 4 + 4 * E_cap + 2 * W_val + E_cap * (W_val + 1) + 2 +
    R_cap * (W_pay + W_val + 6) + (3 + H * B) * max (B + 1) (W_val + 4) ≤ S at hS1
  have hin0_le : ∀ p, (input p).length ≤ W_in0 := fun p ↦ by
    dsimp only [input]
    rw [encPair_length, encPair_length, encNatPairs_length]
    have := hcarry p; have := hedges_len p; have := hhdr_len p; omega
  have hvals_len : ∀ (f : ℕ × ℕ → List ℕ), (∀ e, (f e).length ≤ W_val) →
      ∀ p, (encWordLists ((edges p).map f)).length ≤ E_cap * (W_val + 1) := by
    intro f hf p
    rw [encWordLists_length]
    have hgen : ∀ l : List (ℕ × ℕ),
        ((l.map f).map fun w ↦ w.length + 1).sum ≤ l.length * (W_val + 1) := by
      intro l
      induction l with
      | nil => simp
      | cons e es ih =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have := hf e; omega
    exact (hgen (edges p)).trans (Nat.mul_le_mul_right _ (hedges_len p))
  have hvalsL_le : ∀ p, (encWordLists (valsL p)).length ≤ E_cap * (W_val + 1) :=
    hvals_len (fun e ↦ if h : e.1 < N then hdrVal ⟨e.1, h⟩ else []) fun e ↦ by
      by_cases h : e.1 < N
      · rw [dite_eq_left h]; exact hhdr_len _
      · rw [dite_eq_right h]; simp
  have hvalsR_le : ∀ p, (encWordLists (valsR p)).length ≤ E_cap * (W_val + 1) :=
    hvals_len (fun e ↦ if h : n_V + e.2 < N then hdrVal ⟨n_V + e.2, h⟩ else []) fun e ↦ by
      by_cases h : n_V + e.2 < N
      · rw [dite_eq_left h]; exact hhdr_len _
      · rw [dite_eq_right h]; simp
  -- Step 1: `prep1`
  let prep1 : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦ encPair raw (decPair raw).2
  set st1 : Fin N → List ℕ := fun p ↦
    encPair (input p) (encPair (encNatPairs (edges p)) (hdrVal p))
  have hprep1_st : prep1.finalState input = st1 := by
    funext p; rw [MPCProtocol.localStep_finalState]
    dsimp only [prep1, st1, input]; rw [decPair_encPair]
  have hprep1_valid : prep1.ValidOn input := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ (hin0_le p).trans (by omega))
    intro p
    have hst := congrFun hprep1_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]; dsimp only [st1]
    simp only [encPair_length, encNatPairs_length]
    have := hin0_le p; have := hedges_len p; have := hhdr_len p; omega
  -- Step 2: `lookL`
  let lookL := mpcVertexToEdgeLookup (N := N) (S := S) H B D_key n_V E_cap W_val false
  have hlookL_S1 : (W_c1 + 2 + 2 * E_cap + W_val) + 2 + R_cap * (W_pay + W_val + 6) +
      (3 + H * B) * max (B + 1) (W_val + 4) ≤ S := by omega
  obtain ⟨hlookL_valid, hlookL_fin⟩ :=
    mpcVertexToEdgeLookup_spec (N := N) (S := S) false hH hB hN hn_V hkey_bound
      input edges hdrVal hin0_le hedges_len hedges_lt hhdr_len hlookL_S1 hS2 hS3
  set st2 : Fin N → List ℕ := fun p ↦ encPair (input p) (encWordLists (valsL p))
  have hlookL_eq : lookL.finalState st1 = st2 := by
    funext p
    have h := hlookL_fin p
    simpa [lookL, st1, st2, valsL] using h
  -- Step 3: `mid`
  let mid : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let p1 := decPair raw
      let orig := decPair p1.1
      encPair (encPair orig.1 p1.2) orig.2
  set carry2 : Fin N → List ℕ := fun p ↦ encPair (carry p) (encWordLists (valsL p))
  set st3 : Fin N → List ℕ := fun p ↦
    encPair (carry2 p) (encPair (encNatPairs (edges p)) (hdrVal p))
  have hcarry2_le : ∀ p, (carry2 p).length ≤ W_c2 := fun p ↦ by
    dsimp only [carry2]; rw [encPair_length]
    have := hcarry p; have := hvalsL_le p; omega
  have hmid_st : mid.finalState st2 = st3 := by
    funext p; rw [MPCProtocol.localStep_finalState]
    dsimp only [mid, st2, st3, carry2, input]
    rw [decPair_encPair, decPair_encPair]
  have hmid_valid : mid.ValidOn st2 := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ by
      rw [← hlookL_eq]; exact hlookL_valid.finalState_le p)
    intro p
    have hst := congrFun hmid_st p
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst]; dsimp only [st3]
    simp only [encPair_length, encNatPairs_length]
    have h1 := hcarry2_le p
    have := hedges_len p; have := hhdr_len p; omega
  -- Step 4: `lookR`
  let lookR := mpcVertexToEdgeLookup (N := N) (S := S) H B D_key n_V E_cap W_val true
  have hlookR_S1 : (W_c2 + 2 + 2 * E_cap + W_val) + 2 + R_cap * (W_pay + W_val + 6) +
      (3 + H * B) * max (B + 1) (W_val + 4) ≤ S := by omega
  obtain ⟨hlookR_valid, hlookR_fin⟩ :=
    mpcVertexToEdgeLookup_spec (N := N) (S := S) true hH hB hN hn_V hkey_bound
      carry2 edges hdrVal hcarry2_le hedges_len hedges_lt hhdr_len hlookR_S1 hS2 hS3
  set st4 : Fin N → List ℕ := fun p ↦ encPair (carry2 p) (encWordLists (valsR p))
  have hlookR_eq : lookR.finalState st3 = st4 := by
    funext p
    have h := hlookR_fin p
    simpa [lookR, st3, st4, valsR] using h
  -- Step 5: `fin`
  let fin : MPCProtocol N S 0 (Fin N → List ℕ) :=
    MPCProtocol.localStep fun _ raw ↦
      let p1 := decPair raw
      let p0 := decPair p1.1
      encPair p0.1 (encPair p0.2 p1.2)
  have hfin_st : ∀ q, fin.finalState st4 q =
      encPair (carry q) (encPair (encWordLists (valsL q)) (encWordLists (valsR q))) := by
    intro q; rw [MPCProtocol.localStep_finalState]
    dsimp only [fin, st4, carry2]
    rw [decPair_encPair, decPair_encPair]
  have hfin_valid : fin.ValidOn st4 := by
    apply MPCProtocol.localStep_validOn _ _ (fun p ↦ by
      rw [← hlookR_eq]; exact hlookR_valid.finalState_le p)
    intro q
    have hst := hfin_st q
    rw [MPCProtocol.localStep_finalState] at hst; dsimp only at hst
    rw [hst, encPair_length, encPair_length]
    have := hcarry q; have := hvalsL_le q; have := hvalsR_le q
    have h2e : 2 * (E_cap * (W_val + 1)) ≤ R_cap * (W_pay + W_val + 6) := by
      have : E_cap * (2 * (W_val + 1)) ≤ R_cap * (W_pay + W_val + 6) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hring : 2 * (E_cap * (W_val + 1)) = E_cap * (2 * (W_val + 1)) := by ring
      omega
    omega
  have hP_eq : P = ((((prep1.seq lookL).seq mid).seq lookR).seq fin).castRounds (by omega) := rfl
  refine ⟨?_, ?_⟩
  · rw [hP_eq]
    apply MPCProtocol.castRounds_validOn
    apply MPCProtocol.seq_validOn
    · apply MPCProtocol.seq_validOn
      · apply MPCProtocol.seq_validOn
        · apply MPCProtocol.seq_validOn hprep1_valid
          rw [hprep1_st]; exact hlookL_valid
        · rw [MPCProtocol.seq_finalState, hprep1_st, hlookL_eq]; exact hmid_valid
      · rw [MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, hprep1_st, hlookL_eq, hmid_st]
        exact hlookR_valid
    · rw [MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, MPCProtocol.seq_finalState,
        hprep1_st, hlookL_eq, hmid_st, hlookR_eq]
      exact hfin_valid
  · intro q
    rw [hP_eq, MPCProtocol.castRounds_finalState, MPCProtocol.seq_finalState,
      MPCProtocol.seq_finalState, MPCProtocol.seq_finalState, MPCProtocol.seq_finalState,
      hprep1_st, hlookL_eq, hmid_st, hlookR_eq]
    exact hfin_st q

end AnnotateMaskPair

section StageABInterface

/-- Per-machine output of Stage AB of one Algorithm 2 MPC phase. -/
@[ext]
structure StageABOut where
  /-- Encoded original `PhaseMachineState` on this machine. -/
  phaseRaw : List ℕ
  /-- Left-endpoint active bitmasks for this machine's edges. -/
  edgeActL : List (List ℕ)
  /-- Right-endpoint active bitmasks for this machine's edges. -/
  edgeActR : List (List ℕ)
  /-- Frozen vertex bitmask on this machine (non-trivial for `p < 2 * n_V`). -/
  frzBits : List ℕ
  /-- Global `K_z`-bit mask of guesses triggering `mpcFrozenEarlyCond`. -/
  frzEarlyBits : List ℕ
  /-- Global frozen left cardinalities `|F₁(g)|` for all `g : Fin K_z`. -/
  f1Cards : List ℕ
  /-- Global frozen right cardinalities `|F₂(g)|` for all `g : Fin K_z`. -/
  f2Cards : List ℕ
  /-- Left-endpoint frozen bitmasks for this machine's edges. -/
  edgeFrzL : List (List ℕ)
  /-- Right-endpoint frozen bitmasks for this machine's edges. -/
  edgeFrzR : List (List ℕ)

/-- `WordCodec` for `StageABOut`. -/
def stageABCodec : WordCodec StageABOut where
  encode o := encWordLists
    [o.phaseRaw, encWordLists o.edgeActL, encWordLists o.edgeActR, o.frzBits, o.frzEarlyBits,
      o.f1Cards, o.f2Cards, encWordLists o.edgeFrzL, encWordLists o.edgeFrzR]
  decode raw :=
    let xs := decWordLists raw
    ⟨xs.getD 0 [], decWordLists (xs.getD 1 []), decWordLists (xs.getD 2 []), xs.getD 3 [],
      xs.getD 4 [], xs.getD 5 [], xs.getD 6 [], decWordLists (xs.getD 7 []),
      decWordLists (xs.getD 8 [])⟩
  left_inv o := by
    cases o with
    | mk a b c d e f g h i =>
      simp only [decWordLists_encWordLists, List.getD_eq_getElem?_getD]
      simp [decWordLists_encWordLists]

/-- Helper bounding `encWordLists` of a list of at most `E_cap` words of length `≤ W_val`. -/
theorem encWordLists_length_le_mul (E_cap W_val : ℕ) (ls : List (List ℕ))
    (hl : ls.length ≤ E_cap) (hw : ∀ w ∈ ls, w.length ≤ W_val) :
    (encWordLists ls).length ≤ E_cap * (W_val + 1) := by
  rw [encWordLists_length]
  have hgen : ∀ l : List (List ℕ), (∀ w ∈ l, w.length ≤ W_val) →
      (l.map fun w ↦ w.length + 1).sum ≤ l.length * (W_val + 1) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons w ws ih =>
      intro h
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have := h w (List.mem_cons_self ..)
      have := ih fun x hx ↦ h x (List.mem_cons_of_mem w hx)
      omega
  exact (hgen ls hw).trans (Nat.mul_le_mul_right _ hl)

/-- Word-length upper bound for `stageABCodec`. -/
theorem stageABCodec_length_le (W_phase E_cap W_mask K_z : ℕ) (o : StageABOut)
    (hraw : o.phaseRaw.length ≤ W_phase)
    (haL : o.edgeActL.length ≤ E_cap ∧ ∀ w ∈ o.edgeActL, w.length ≤ W_mask)
    (haR : o.edgeActR.length ≤ E_cap ∧ ∀ w ∈ o.edgeActR, w.length ≤ W_mask)
    (hfb : o.frzBits.length ≤ W_mask) (hfeb : o.frzEarlyBits.length ≤ W_mask)
    (hf1 : o.f1Cards.length ≤ K_z) (hf2 : o.f2Cards.length ≤ K_z)
    (hfL : o.edgeFrzL.length ≤ E_cap ∧ ∀ w ∈ o.edgeFrzL, w.length ≤ W_mask)
    (hfR : o.edgeFrzR.length ≤ E_cap ∧ ∀ w ∈ o.edgeFrzR, w.length ≤ W_mask) :
    (stageABCodec.encode o).length ≤
      W_phase + 4 * (E_cap * (W_mask + 1)) + 2 * W_mask + 2 * K_z + 9 := by
  dsimp only [stageABCodec]
  rw [encWordLists_length]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 := encWordLists_length_le_mul E_cap W_mask o.edgeActL haL.1 haL.2
  have h2 := encWordLists_length_le_mul E_cap W_mask o.edgeActR haR.1 haR.2
  have h3 := encWordLists_length_le_mul E_cap W_mask o.edgeFrzL hfL.1 hfL.2
  have h4 := encWordLists_length_le_mul E_cap W_mask o.edgeFrzR hfR.1 hfR.2
  omega

end StageABInterface

end Papers.arxiv_2509_21729

end
