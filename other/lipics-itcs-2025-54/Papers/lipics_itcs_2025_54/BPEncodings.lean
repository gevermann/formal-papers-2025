module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludmila Glinskih and Artur Riazanov, "Partial
   Minimum Branching Program Size Problem Is ETH-Hard", lipics-itcs-2025-54, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2025.54. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2025_54.ETHLowerBounds
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

/-!
# Binary-Pointer Encodings and `ofFn` Builders for Branching Programs

This module supplies:
* `PartialBPCompressionInstance` and `BPCompressionInstance`, together with their injective
  canonical binary-pointer encodings `encPartialBPInstance` and `encBPInstance`, and the
  total-to-partial raw-list bridge `partialOfTotal_toRaw`.
* `PartialBP.Nodes.ofFn` evaluation and `stepLt` lemmas, raw-list map lemmas
  `partialNodesToList_ofFn_eq_map` and `bpNodesToList_ofFn_eq_map`, and the general topological
  read-`k` bound `count_route_le_card_queries` for `BranchingProgram.Nodes`.
-/

namespace Papers.lipics_itcs_2025_54

open Cslib (BitString)
open Cslib.BranchingPrograms Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Branching Program Compression Instances and Encodings -/

/-- Instance of partial branching-program compression (`(arity, partial program, threshold)`). -/
structure PartialBPCompressionInstance where
  /-- Input arity `m` of the partial branching program. -/
  arity : ℕ
  /-- Partial branching program over `Fin arity`. -/
  program : PartialBP (Fin arity)
  /-- Target non-sink size bound `s`. -/
  threshold : ℕ

/-- Instance of total branching-program compression (`(arity, total program, threshold)`). -/
structure BPCompressionInstance where
  /-- Input arity `m` of the total branching program. -/
  arity : ℕ
  /-- Total branching program over `Fin arity`. -/
  program : BranchingProgram (Fin arity) Bool
  /-- Target non-sink size bound `s`. -/
  threshold : ℕ

/-- Canonical 5-tuple raw representation of a `PartialBP.Step`. -/
@[expose] def partialStepToRaw {arity n : ℕ} :
    PartialBP.Step (Fin arity) (Fin n) → Bool × Option Bool × ℕ × ℕ × ℕ
  | .sink out => (true, out, 0, 0, 0)
  | .branch i next => (false, none, i.1, (next false).1, (next true).1)

@[simp] theorem partialStepToRaw_sink {arity n : ℕ} (out : Option Bool) :
    partialStepToRaw (arity := arity) (n := n) (.sink out) = (true, out, 0, 0, 0) := rfl

@[simp] theorem partialStepToRaw_branch {arity n : ℕ} (i : Fin arity) (next : Bool → Fin n) :
    partialStepToRaw (.branch i next) = (false, none, i.1, (next false).1, (next true).1) := rfl

/-- Canonical raw node list (head = highest-index node) for `PartialBP.Nodes`. -/
@[expose] def partialNodesToList {arity : ℕ} :
    {n : ℕ} → PartialBP.Nodes (Fin arity) n → List (Bool × Option Bool × ℕ × ℕ × ℕ)
  | _, .empty => []
  | _, .node P step => partialStepToRaw step :: partialNodesToList P

@[simp] theorem partialNodesToList_length {arity : ℕ} :
    ∀ {n : ℕ} (P : PartialBP.Nodes (Fin arity) n), (partialNodesToList P).length = n
  | _, .empty => rfl
  | _, .node P _ => by simp [partialNodesToList, partialNodesToList_length P]

private theorem partialNodesToList_injective {arity : ℕ} :
    ∀ {n : ℕ} {P Q : PartialBP.Nodes (Fin arity) n},
      partialNodesToList P = partialNodesToList Q → P = Q
  | 0, .empty, .empty, _ => rfl
  | _ + 1, .node P sp, .node Q sq, h => by
    simp only [partialNodesToList, List.cons.injEq] at h
    obtain ⟨hs, htail⟩ := h
    obtain rfl := partialNodesToList_injective htail
    congr 1
    cases sp with
    | sink out₁ =>
      cases sq with
      | sink out₂ =>
        simp only [partialStepToRaw, Prod.mk.injEq] at hs
        obtain ⟨_, hout, _⟩ := hs; subst hout; rfl
      | branch _ _ =>
        simp only [partialStepToRaw, Prod.mk.injEq] at hs
        exact absurd hs.1 (by decide)
    | branch i₁ next₁ =>
      cases sq with
      | sink _ =>
        simp only [partialStepToRaw, Prod.mk.injEq] at hs
        exact absurd hs.1 (by decide)
      | branch i₂ next₂ =>
        simp only [partialStepToRaw, Prod.mk.injEq] at hs
        obtain ⟨_, _, hi, hf, ht⟩ := hs
        obtain rfl : i₁ = i₂ := Fin.ext hi
        have hnext : next₁ = next₂ := funext fun b => by
          cases b <;> exact Fin.ext (by first | exact hf | exact ht)
        subst hnext
        rfl

/-- Canonical 5-tuple raw representation of a `BranchingProgram.Step`. -/
@[expose] def bpStepToRaw {arity n : ℕ} :
    BranchingProgram.Step (Fin arity) Bool (Fin n) → Bool × Bool × ℕ × ℕ × ℕ
  | .sink b => (true, b, 0, 0, 0)
  | .branch i next => (false, false, i.1, (next false).1, (next true).1)

@[simp] theorem bpStepToRaw_sink {arity n : ℕ} (b : Bool) :
    bpStepToRaw (arity := arity) (n := n) (.sink b) = (true, b, 0, 0, 0) := rfl

@[simp] theorem bpStepToRaw_branch {arity n : ℕ} (i : Fin arity) (next : Bool → Fin n) :
    bpStepToRaw (.branch i next) = (false, false, i.1, (next false).1, (next true).1) := rfl

/-- Canonical raw node list (head = highest-index node) for `BranchingProgram.Nodes`. -/
@[expose] def bpNodesToList {arity : ℕ} :
    {n : ℕ} → BranchingProgram.Nodes (Fin arity) Bool n → List (Bool × Bool × ℕ × ℕ × ℕ)
  | _, .empty => []
  | _, .node P step => bpStepToRaw step :: bpNodesToList P

@[simp] theorem bpNodesToList_length {arity : ℕ} :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes (Fin arity) Bool n), (bpNodesToList P).length = n
  | _, .empty => rfl
  | _, .node P _ => by simp [bpNodesToList, bpNodesToList_length P]

private theorem bpNodesToList_injective {arity : ℕ} :
    ∀ {n : ℕ} {P Q : BranchingProgram.Nodes (Fin arity) Bool n},
      bpNodesToList P = bpNodesToList Q → P = Q
  | 0, .empty, .empty, _ => rfl
  | _ + 1, .node P sp, .node Q sq, h => by
    simp only [bpNodesToList, List.cons.injEq] at h
    obtain ⟨hs, htail⟩ := h
    obtain rfl := bpNodesToList_injective htail
    congr 1
    cases sp with
    | sink b₁ =>
      cases sq with
      | sink b₂ =>
        simp only [bpStepToRaw, Prod.mk.injEq] at hs
        obtain ⟨_, hb, _⟩ := hs; subst hb; rfl
      | branch _ _ =>
        simp only [bpStepToRaw, Prod.mk.injEq] at hs
        exact absurd hs.1 (by decide)
    | branch i₁ next₁ =>
      cases sq with
      | sink _ =>
        simp only [bpStepToRaw, Prod.mk.injEq] at hs
        exact absurd hs.1 (by decide)
      | branch i₂ next₂ =>
        simp only [bpStepToRaw, Prod.mk.injEq] at hs
        obtain ⟨_, _, hi, hf, ht⟩ := hs
        obtain rfl : i₁ = i₂ := Fin.ext hi
        have hnext : next₁ = next₂ := funext fun b => by
          cases b <;> exact Fin.ext (by first | exact hf | exact ht)
        subst hnext
        rfl

/-- Injective raw data embedding of `PartialBPCompressionInstance`. -/
@[expose] def PartialBPCompressionInstance.toRaw :
    PartialBPCompressionInstance ↪
      (ℕ × ℕ × ℕ) × List (Bool × Option Bool × ℕ × ℕ × ℕ) where
  toFun x := ((x.arity, x.program.start.1, x.threshold), partialNodesToList x.program.nodes)
  inj' := by
    rintro ⟨a₁, ⟨nodes₁, s₁⟩, t₁⟩ ⟨a₂, ⟨nodes₂, s₂⟩, t₂⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, hs, rfl⟩, hnodes⟩ := h
    rename_i sz₁ sz₂
    have hsz : sz₁ = sz₂ := by
      have := congrArg List.length hnodes
      simpa using this
    subst hsz
    obtain rfl := Fin.ext hs
    obtain rfl := partialNodesToList_injective hnodes
    rfl

theorem PartialBPCompressionInstance.toRaw_apply (x : PartialBPCompressionInstance) :
    x.toRaw = ((x.arity, x.program.start.1, x.threshold), partialNodesToList x.program.nodes) :=
  rfl

/-- Encoding for raw `PartialBP.Step` tuples. -/
@[expose] def encRawPartialStep : (Bool × Option Bool × ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encBool (encPair (encOption encBool) (encPair encNat (encPair encNat encNat)))

theorem encRawPartialStep_eq :
    encRawPartialStep =
      encPair encBool (encPair (encOption encBool) (encPair encNat (encPair encNat encNat))) :=
  rfl

/-- Standard binary-pointer encoding of `PartialBPCompressionInstance`. -/
@[expose] def encPartialBPInstance : PartialBPCompressionInstance ↪ List Bool :=
  PartialBPCompressionInstance.toRaw.trans
    (encPair (encPair encNat (encPair encNat encNat)) (encList encRawPartialStep))

theorem encPartialBPInstance_apply (x : PartialBPCompressionInstance) :
    encPartialBPInstance x =
      encPair (encPair encNat (encPair encNat encNat)) (encList encRawPartialStep) x.toRaw :=
  rfl

/-- Injective raw data embedding of `BPCompressionInstance`. -/
@[expose] def BPCompressionInstance.toRaw :
    BPCompressionInstance ↪ (ℕ × ℕ × ℕ) × List (Bool × Bool × ℕ × ℕ × ℕ) where
  toFun x := ((x.arity, x.program.start.1, x.threshold), bpNodesToList x.program.nodes)
  inj' := by
    rintro ⟨a₁, ⟨nodes₁, s₁⟩, t₁⟩ ⟨a₂, ⟨nodes₂, s₂⟩, t₂⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, hs, rfl⟩, hnodes⟩ := h
    rename_i sz₁ sz₂
    have hsz : sz₁ = sz₂ := by
      have := congrArg List.length hnodes
      simpa using this
    subst hsz
    obtain rfl := Fin.ext hs
    obtain rfl := bpNodesToList_injective hnodes
    rfl

theorem BPCompressionInstance.toRaw_apply (x : BPCompressionInstance) :
    x.toRaw = ((x.arity, x.program.start.1, x.threshold), bpNodesToList x.program.nodes) :=
  rfl

/-- Encoding for raw `BranchingProgram.Step` tuples. -/
@[expose] def encRawBPStep : (Bool × Bool × ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encBool (encPair encBool (encPair encNat (encPair encNat encNat)))

theorem encRawBPStep_eq :
    encRawBPStep =
      encPair encBool (encPair encBool (encPair encNat (encPair encNat encNat))) :=
  rfl

/-- Standard binary-pointer encoding of `BPCompressionInstance`. -/
@[expose] def encBPInstance : BPCompressionInstance ↪ List Bool :=
  BPCompressionInstance.toRaw.trans
    (encPair (encPair encNat (encPair encNat encNat)) (encList encRawBPStep))

theorem encBPInstance_apply (x : BPCompressionInstance) :
    encBPInstance x =
      encPair (encPair encNat (encPair encNat encNat)) (encList encRawBPStep) x.toRaw :=
  rfl

private theorem partialNodesToList_ofTotalGo {arity : ℕ} :
    ∀ {n : ℕ} (Q : BranchingProgram.Nodes (Fin arity) Bool n),
      partialNodesToList (PartialBP.ofTotalGo Q) =
        (bpNodesToList Q).map fun s => (s.1, if s.1 then some s.2.1 else none, s.2.2)
  | _, .empty => rfl
  | _, .node Q step => by
    cases step <;> simp [PartialBP.ofTotalGo, partialNodesToList, bpNodesToList,
      partialStepToRaw, bpStepToRaw, partialNodesToList_ofTotalGo Q]

theorem partialOfTotal_toRaw (x : BPCompressionInstance) :
    PartialBPCompressionInstance.toRaw
      ⟨x.arity, PartialBP.ofTotal x.program, x.threshold⟩ =
      (x.toRaw.1, x.toRaw.2.map fun s => (s.1, if s.1 then some s.2.1 else none, s.2.2)) := by
  simp only [PartialBPCompressionInstance.toRaw, BPCompressionInstance.toRaw]
  exact congrArg (Prod.mk _) (partialNodesToList_ofTotalGo x.program.nodes)

/-! ### `PartialBP.Nodes.ofFn` & General Topological Read-`k` Bound -/

/-- Build `PartialBP.Nodes` of size `n` where node `k < n` acts by `f k hk`. -/
@[expose] def PartialBP.Nodes.ofFn {ι : Type*} :
    {n : ℕ} → ((k : ℕ) → k < n → PartialBP.Step ι (Fin k)) → PartialBP.Nodes ι n
  | 0, _ => .empty
  | n + 1, f =>
    .node (PartialBP.Nodes.ofFn fun k hk => f k (Nat.lt_succ_of_lt hk))
      (f n (Nat.lt_succ_self n))

theorem PartialBP.Nodes.eval_ofFn_sink {ι : Type*} (x : ι → Bool) :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → PartialBP.Step ι (Fin k)) (k : ℕ) (hk : k < n)
      {out : Option Bool}, f k hk = .sink out → (ofFn f).eval x ⟨k, hk⟩ = out
  | 0, _, _, hk, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, f, k, hk, out, hf => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact (eval_node_castSucc _ _ x ⟨k, hlt⟩).trans
        (eval_ofFn_sink x (fun k hk => f k (Nat.lt_succ_of_lt hk)) k hlt hf)
    · rw [ofFn, hf]
      exact eval_node_last_sink _ out x

theorem PartialBP.Nodes.eval_ofFn_branch {ι : Type*} (x : ι → Bool) :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → PartialBP.Step ι (Fin k)) (k : ℕ) (hk : k < n)
      {i : ι} {next : Bool → Fin k}, f k hk = .branch i next →
        (ofFn f).eval x ⟨k, hk⟩ = (ofFn f).eval x ((next (x i)).castLE hk.le)
  | 0, _, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, f, k, hk, i, next, hf => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact (eval_node_castSucc _ _ x ⟨k, hlt⟩).trans
        ((eval_ofFn_branch x (fun k hk => f k (Nat.lt_succ_of_lt hk)) k hlt hf).trans
          (eval_node_castSucc _ _ x _).symm)
    · rw [ofFn, hf]
      exact (eval_node_last_branch _ i next x).trans (eval_node_castSucc _ _ x _).symm

theorem PartialBP.Nodes.stepLt_ofFn {ι : Type*} :
    ∀ {n : ℕ} (f : (k : ℕ) → k < n → PartialBP.Step ι (Fin k)) (k : ℕ) (hk : k < n),
      (ofFn f).stepLt ⟨k, hk⟩ = f k hk
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, f, k, hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · change stepLt (.node (ofFn fun k hk => f k (Nat.lt_succ_of_lt hk)) _)
        (Fin.castSucc ⟨k, hlt⟩) = f k hk
      rw [stepLt, Fin.lastCases_castSucc]
      exact stepLt_ofFn (fun k hk => f k (Nat.lt_succ_of_lt hk)) k hlt
    · change stepLt (.node (ofFn fun k hk => f k (Nat.lt_succ_of_lt hk)) _)
        (Fin.last k) = f k _
      rw [stepLt, Fin.lastCases_last]

theorem partialNodesToList_ofFn_eq_map {arity : ℕ} (N : ℕ)
    (f : (k : ℕ) → k < N → PartialBP.Step (Fin arity) (Fin k))
    (g : ℕ → Bool × Option Bool × ℕ × ℕ × ℕ)
    (hg : ∀ k (hk : k < N), g k = partialStepToRaw (f k hk)) :
    partialNodesToList (PartialBP.Nodes.ofFn f) = ((List.range N).map g).reverse := by
  induction N with
  | zero => simp [PartialBP.Nodes.ofFn, partialNodesToList]
  | succ m ih =>
    rw [PartialBP.Nodes.ofFn, partialNodesToList, List.range_succ, List.map_append,
      List.map_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append]
    congr 1
    · exact (hg m (Nat.lt_succ_self m)).symm
    · exact ih _ fun k hk => hg k (Nat.lt_succ_of_lt hk)

theorem bpNodesToList_ofFn_eq_map {arity : ℕ} (N : ℕ)
    (f : (k : ℕ) → k < N → BranchingProgram.Step (Fin arity) Bool (Fin k))
    (g : ℕ → Bool × Bool × ℕ × ℕ × ℕ)
    (hg : ∀ k (hk : k < N), g k = bpStepToRaw (f k hk)) :
    bpNodesToList (BranchingProgram.Nodes.ofFn f) = ((List.range N).map g).reverse := by
  induction N with
  | zero => simp [BranchingProgram.Nodes.ofFn, bpNodesToList]
  | succ m ih =>
    rw [BranchingProgram.Nodes.ofFn, bpNodesToList, List.range_succ, List.map_append,
      List.map_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append]
    congr 1
    · exact (hg m (Nat.lt_succ_self m)).symm
    · exact ih _ fun k hk => hg k (Nat.lt_succ_of_lt hk)

/-- Decidable check for whether node `v` queries coordinate `i`. -/
@[expose] def queriesAtBool {ι α : Type*} [DecidableEq ι] {n : ℕ}
    (P : BranchingProgram.Nodes ι α n) (v : Fin n) (i : ι) : Bool :=
  match nodesStepLt P v with
  | .sink _ => false
  | .branch j _ => decide (j = i)

theorem queriesAtBool_eq_true_iff {ι α : Type*} [DecidableEq ι] {n : ℕ}
    (P : BranchingProgram.Nodes ι α n) (v : Fin n) (i : ι) :
    queriesAtBool P v i = true ↔ QueriesAt P v i := by
  dsimp only [queriesAtBool]
  rw [queriesAt_iff_exists]
  cases nodesStepLt P v with
  | sink _ => simp
  | branch j next =>
    simp only [decide_eq_true_eq, BranchingProgram.Step.branch.injEq]
    constructor
    · rintro rfl; exact ⟨next, rfl, rfl⟩
    · rintro ⟨_, h, _⟩; exact h

/-- Along any syntactic route `HasRoute P v r`, every queried variable corresponds to a
distinct node `≤ v` querying it, so `r.count i` is bounded by the count of query nodes `≤ v`. -/
theorem count_route_le_card_queries {ι α : Type*} [DecidableEq ι] :
    ∀ {n : ℕ} (P : BranchingProgram.Nodes ι α n) (v : Fin n) (r : List ι),
      HasRoute P v r → ∀ i : ι,
        r.count i ≤ ((Finset.univ : Finset (Fin n)).filter
          fun w => decide (w.1 ≤ v.1) && queriesAtBool P w i).card
  | _, P, v, [], _, i => Nat.zero_le _
  | _, P, v, j :: r, hr, i => by
    cases hr with
    | branch v j next a r hstep hnext =>
      have ih := count_route_le_card_queries P _ r hnext i
      have hlt : ((next a).castLE (Nat.le_of_lt v.isLt)).1 < v.1 := (next a).isLt
      have hsub : (Finset.univ.filter fun w : Fin _ =>
            decide (w.1 ≤ ((next a).castLE (Nat.le_of_lt v.isLt)).1) && queriesAtBool P w i) ⊆
          (Finset.univ.filter fun w : Fin _ => decide (w.1 ≤ v.1) && queriesAtBool P w i) := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, decide_eq_true_eq,
          true_and] at hw ⊢
        exact ⟨hw.1.trans hlt.le, hw.2⟩
      rw [List.count_cons]
      by_cases hji : j = i
      · subst hji
        simp only [beq_self_eq_true, ↓reduceIte]
        have hv_mem : v ∈ Finset.univ.filter fun w : Fin _ =>
            decide (w.1 ≤ v.1) && queriesAtBool P w j := by
          simp only [Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, decide_eq_true_eq,
            queriesAtBool_eq_true_iff, true_and]
          exact ⟨le_rfl, next, hstep⟩
        have hv_not : v ∉ Finset.univ.filter fun w : Fin _ =>
            decide (w.1 ≤ ((next a).castLE (Nat.le_of_lt v.isLt)).1) &&
              queriesAtBool P w j := by
          intro hmem
          simp only [Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true, decide_eq_true_eq,
            true_and] at hmem
          omega
        have hss : (Finset.univ.filter fun w : Fin _ =>
              decide (w.1 ≤ ((next a).castLE (Nat.le_of_lt v.isLt)).1) &&
                queriesAtBool P w j) ⊂
            (Finset.univ.filter fun w : Fin _ =>
              decide (w.1 ≤ v.1) && queriesAtBool P w j) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hv_not (heq ▸ hv_mem)⟩
        exact Nat.succ_le_of_lt (ih.trans_lt (Finset.card_lt_card hss))
      · simp only [beq_false_of_ne hji, Bool.false_eq_true, ↓reduceIte]
        exact ih.trans (Finset.card_le_card hsub)

end

end Papers.lipics_itcs_2025_54
