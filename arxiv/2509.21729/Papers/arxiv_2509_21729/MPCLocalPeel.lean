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


public import Papers.arxiv_2509_21729.MPCModel
public import Papers.arxiv_2509_21729.MPCAlgorithm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded Ball Codecs, Dependency Reachability, and Local Peeling Equivalence

Defines `BallEntry`, `ballCodec`, `dedupByVid`, `mergeBalls`, directed `r`-hop
reachability `DepReach`, the local ball peeling simulator `localAliveAt`, and proves exact
equivalence (`localPeelSim_eq_global`, `firstEarlyStop_eq_algMPCIterDet`) with deterministic
`t`-step Algorithm 2 (`algMPCIterDet`), plus `card_depReach_le`.
-/

public section

namespace Papers.arxiv_2509_21729

section BallData


/-- Encode a list of pairs of natural numbers into `2 * l.length` words. -/
def encNatPairs : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (a, b) :: rest => a :: b :: encNatPairs rest

/-- Inverse of `encNatPairs`. -/
def decNatPairs : List ℕ → List (ℕ × ℕ)
  | a :: b :: rest => (a, b) :: decNatPairs rest
  | _ => []

/-- `decNatPairs` is a left inverse to `encNatPairs`. -/
theorem decNatPairs_encNatPairs : ∀ l : List (ℕ × ℕ), decNatPairs (encNatPairs l) = l
  | [] => rfl
  | (_, _) :: rest => by simp [encNatPairs, decNatPairs, decNatPairs_encNatPairs rest]

/-- Exact word length of `encNatPairs`. -/
theorem encNatPairs_length : ∀ l : List (ℕ × ℕ), (encNatPairs l).length = 2 * l.length
  | [] => rfl
  | _ :: rest => by simp [encNatPairs, encNatPairs_length rest]; omega

/-- Per-vertex record inside a graph-exponentiation ball: vertex ID `vid`, per-step frozen
neighbor counts `frozenCounts`, and 1-hop non-frozen adjacency list `adj` of `(neighbor, mask)`
pairs. -/
@[ext]
structure BallEntry where
  /-- Global vertex identifier in `[0, 2 * n_V)`. -/
  vid : ℕ
  /-- Sampled degree to frozen opposite neighbors for each step `r < t`. -/
  frozenCounts : List ℕ
  /-- Non-frozen 1-hop sampled out-neighbors `(neighborVid, stepBitmask)`. -/
  adj : List (ℕ × ℕ)
  deriving DecidableEq

/-- `WordCodec` for `BallEntry` (`2 + frozenCounts.length + 2 * adj.length` words). -/
def ballEntryCodec : WordCodec BallEntry where
  encode e := e.vid :: encPair e.frozenCounts (encNatPairs e.adj)
  decode
    | [] => ⟨0, [], []⟩
    | v :: rest =>
      let p := decPair rest
      ⟨v, p.1, decNatPairs p.2⟩
  left_inv e := by
    cases e
    simp [decPair_encPair, decNatPairs_encNatPairs]

/-- Exact word length of `ballEntryCodec.encode`. -/
theorem ballEntryCodec_length (e : BallEntry) :
    (ballEntryCodec.encode e).length = 2 + e.frozenCounts.length + 2 * e.adj.length := by
  simp only [ballEntryCodec, List.length_cons, encPair_length, encNatPairs_length]
  omega

/-- Truncate a `BallEntry` to fit within `(t, d_cap)` so memory bounds hold unconditionally. -/
def trimBallEntry (t d_cap : ℕ) (e : BallEntry) : BallEntry :=
  ⟨e.vid, e.frozenCounts.take t, e.adj.take d_cap⟩

/-- Length bounds on a trimmed `BallEntry`. -/
theorem trimBallEntry_length_le (t d_cap : ℕ) (e : BallEntry) :
    (trimBallEntry t d_cap e).frozenCounts.length ≤ t ∧
      (trimBallEntry t d_cap e).adj.length ≤ d_cap := by
  exact ⟨List.length_take_le t e.frozenCounts, List.length_take_le d_cap e.adj⟩

/-- `trimBallEntry` is the identity on entries already within `(t, d_cap)`. -/
theorem trimBallEntry_eq_self {t d_cap : ℕ} {e : BallEntry}
    (h1 : e.frozenCounts.length ≤ t) (h2 : e.adj.length ≤ d_cap) :
    trimBallEntry t d_cap e = e := by
  cases e with
  | mk vid fc adj =>
    simp [trimBallEntry, List.take_of_length_le h1, List.take_of_length_le h2]

/-- Word length of a trimmed `BallEntry`. -/
theorem ballEntryCodec_trim_length_le (t d_cap : ℕ) (e : BallEntry) :
    (ballEntryCodec.encode (trimBallEntry t d_cap e)).length ≤ t + 2 * d_cap + 2 := by
  rw [ballEntryCodec_length]
  simp only [trimBallEntry]
  have h1 := List.length_take_le t e.frozenCounts
  have h2 := List.length_take_le d_cap e.adj
  omega

/-- `WordCodec` for a graph-exponentiation ball `List BallEntry`. -/
def ballCodec : WordCodec (List BallEntry) where
  encode b := encWordLists (b.map ballEntryCodec.encode)
  decode raw := (decWordLists raw).map ballEntryCodec.decode
  left_inv b := by
    simp only [decWordLists_encWordLists, List.map_map]
    induction b with
    | nil => rfl
    | cons e es ih =>
      rw [List.map_cons, Function.comp_apply, ballEntryCodec.left_inv, ih]

/-- Empty ball encodes to the empty word list. -/
theorem ballCodec_encode_nil : ballCodec.encode [] = [] :=
  List.eq_nil_of_length_eq_zero (by dsimp [ballCodec]; rw [encWordLists_length]; simp)

/-- Word-length upper bound for a ball of at most `M_cap` trimmed entries. -/
theorem ballCodec_length_le (M_cap t d_cap : ℕ) (b : List BallEntry)
    (hlen : b.length ≤ M_cap)
    (he : ∀ e ∈ b, e.frozenCounts.length ≤ t ∧ e.adj.length ≤ d_cap) :
    (ballCodec.encode b).length ≤ M_cap * (t + 2 * d_cap + 3) := by
  dsimp only [ballCodec]
  rw [encWordLists_length]
  have hsum : ∀ l : List BallEntry,
      (∀ e ∈ l, e.frozenCounts.length ≤ t ∧ e.adj.length ≤ d_cap) →
      ((l.map ballEntryCodec.encode).map fun w ↦ w.length + 1).sum ≤
        l.length * (t + 2 * d_cap + 3) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons e es ih =>
      intro hl
      rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := ballEntryCodec_length e
      have h2 := hl e (List.mem_cons_self ..)
      have h3 := ih fun x hx ↦ hl x (List.mem_cons_of_mem e hx)
      omega
  exact (hsum b he).trans (Nat.mul_le_mul_right _ hlen)

/-- Deduplicate `BallEntry` items by `vid`, keeping the first occurrence of each vertex ID. -/
def dedupByVid : List BallEntry → List BallEntry
  | [] => []
  | e :: es => e :: (dedupByVid es).filter fun e' ↦ e'.vid != e.vid

/-- Every element of `dedupByVid l` belongs to `l`. -/
theorem mem_of_mem_dedupByVid : ∀ {l : List BallEntry} {e : BallEntry},
    e ∈ dedupByVid l → e ∈ l
  | [], _, h => h
  | a :: as, e, h => by
      simp only [dedupByVid, List.mem_cons, List.mem_filter] at h
      rcases h with rfl | ⟨hm, _⟩
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (mem_of_mem_dedupByVid hm)

/-- `dedupByVid l` preserves the set of occurring vertex IDs. -/
theorem exists_vid_mem_dedupByVid_iff : ∀ (l : List BallEntry) (v : ℕ),
    (∃ e ∈ dedupByVid l, e.vid = v) ↔ (∃ e ∈ l, e.vid = v)
  | [], _ => by simp [dedupByVid]
  | a :: as, v => by
      constructor
      · rintro ⟨e, he, rfl⟩
        exact ⟨e, mem_of_mem_dedupByVid he, rfl⟩
      · rintro ⟨e, he, rfl⟩
        rcases List.mem_cons.mp he with rfl | hmem
        · exact ⟨e, List.mem_cons_self .., rfl⟩
        · by_cases hve : e.vid = a.vid
          · exact ⟨a, List.mem_cons_self .., hve.symm⟩
          · obtain ⟨e', he', hv'⟩ := (exists_vid_mem_dedupByVid_iff as e.vid).mpr ⟨e, hmem, rfl⟩
            refine ⟨e', List.mem_cons_of_mem a (List.mem_filter.mpr ⟨he', ?_⟩), hv'⟩
            simp [hv', hve]

/-- Vertex IDs in `dedupByVid l` are pairwise distinct. -/
theorem nodup_vid_dedupByVid : ∀ l : List BallEntry, ((dedupByVid l).map BallEntry.vid).Nodup
  | [] => List.nodup_nil
  | a :: as => by
      simp only [dedupByVid, List.map_cons, List.nodup_cons]
      refine ⟨?_, ?_⟩
      · intro hmem
        obtain ⟨e', he', hv⟩ := List.mem_map.mp hmem
        have hne := (List.mem_filter.mp he').2
        simp [hv] at hne
      · have hnd := nodup_vid_dedupByVid as
        have hsub : ((dedupByVid as).filter fun e' ↦ e'.vid != a.vid).Sublist (dedupByVid as) :=
          List.filter_sublist
        exact hnd.sublist (hsub.map BallEntry.vid)

/-- Bounded merge of `base` with received balls `extras`: deduplicate by `vid`, trim entries, and
cap at `M_cap`. -/
def mergeBalls (M_cap t d_cap : ℕ) (base : List BallEntry) (extras : List (List BallEntry)) :
    List BallEntry :=
  ((dedupByVid (base ++ extras.flatten)).map (trimBallEntry t d_cap)).take M_cap

/-- Explicit formula for `mergeBalls`. -/
theorem mergeBalls_eq (M_cap t d_cap : ℕ) (base : List BallEntry) (extras : List (List BallEntry)) :
    mergeBalls M_cap t d_cap base extras =
      ((dedupByVid (base ++ extras.flatten)).map (trimBallEntry t d_cap)).take M_cap := by rfl

/-- Directed `r`-hop reachability in a dependency graph `trueEntry : Fin n_tot → BallEntry`. -/
def DepReach {n_tot : ℕ} (trueEntry : Fin n_tot → BallEntry) :
    ℕ → Fin n_tot → Fin n_tot → Prop
  | 0, x, y => x = y
  | r + 1, x, y =>
    DepReach trueEntry r x y ∨
      ∃ z : Fin n_tot, DepReach trueEntry r x z ∧ ∃ mask : ℕ, (y.val, mask) ∈ (trueEntry z).adj

/-- `0`-hop reachability is equality. -/
theorem depReach_zero_iff {n_tot : ℕ} {trueEntry : Fin n_tot → BallEntry} {x y : Fin n_tot} :
    DepReach trueEntry 0 x y ↔ x = y := by rfl

/-- One-step unfolding of `DepReach`. -/
theorem depReach_succ_iff {n_tot : ℕ} {trueEntry : Fin n_tot → BallEntry} {r : ℕ}
    {x y : Fin n_tot} :
    DepReach trueEntry (r + 1) x y ↔
      DepReach trueEntry r x y ∨
        ∃ z : Fin n_tot, DepReach trueEntry r x z ∧ ∃ mask : ℕ, (y.val, mask) ∈ (trueEntry z).adj :=
  by rfl

/-- Reachability is monotone in the hop bound. -/
theorem depReach_mono {n_tot : ℕ} {trueEntry : Fin n_tot → BallEntry} {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) {x y : Fin n_tot} (hr : DepReach trueEntry r₁ x y) :
    DepReach trueEntry r₂ x y := by
  induction h with
  | refl => exact hr
  | step _ ih => exact Or.inl ih

/-- Triangle composition for directed reachability: `r₁` hops + `r₂` hops = `r₁ + r₂` hops. -/
theorem depReach_trans {n_tot : ℕ} {trueEntry : Fin n_tot → BallEntry} :
    ∀ {r₁ r₂ : ℕ} {x y z : Fin n_tot},
      DepReach trueEntry r₁ x y → DepReach trueEntry r₂ y z →
      DepReach trueEntry (r₁ + r₂) x z
  | r₁, 0, _, _, _, h1, h2 => by simpa [DepReach] using h2 ▸ h1
  | r₁, r₂ + 1, x, y, z, h1, h2 => by
      rcases h2 with h2' | ⟨w, hw, mask, hadj⟩
      · exact Or.inl (depReach_trans h1 h2')
      · exact Or.inr ⟨w, depReach_trans h1 hw, mask, hadj⟩

/-- Splitting a `(r₁ + r₂)`-hop path into an `r₁`-hop prefix and an `r₂`-hop suffix. -/
theorem depReach_add_iff {n_tot : ℕ} {trueEntry : Fin n_tot → BallEntry} :
    ∀ {r₁ r₂ : ℕ} {x z : Fin n_tot},
      DepReach trueEntry (r₁ + r₂) x z ↔
        ∃ y : Fin n_tot, DepReach trueEntry r₁ x y ∧ DepReach trueEntry r₂ y z
  | r₁, 0, x, z => ⟨fun h ↦ ⟨z, h, rfl⟩, fun ⟨_, h1, h2⟩ ↦ h2 ▸ h1⟩
  | r₁, r₂ + 1, x, z => by
      constructor
      · intro h
        rcases h with h' | ⟨w, hw, mask, hadj⟩
        · obtain ⟨y, h1, h2⟩ := (depReach_add_iff (r₁ := r₁) (r₂ := r₂)).mp h'
          exact ⟨y, h1, Or.inl h2⟩
        · obtain ⟨y, h1, h2⟩ := (depReach_add_iff (r₁ := r₁) (r₂ := r₂)).mp hw
          exact ⟨y, h1, Or.inr ⟨w, h2, mask, hadj⟩⟩
      · rintro ⟨y, h1, h2⟩
        exact depReach_trans h1 h2

end BallData

section LocalPeelingEquivalence

/-- Local `r`-step peeling simulator executed purely inside a vertex's bounded out-ball `ball`:
returns `true` iff vertex `y` remains alive after `r` unstopped peeling steps. -/
def localAliveAt (n_V thrL thrR : ℕ) (ball : List BallEntry) : ℕ → ℕ → Bool
  | 0, y => ball.any fun e ↦ e.vid == y
  | r + 1, y =>
    if !localAliveAt n_V thrL thrR ball r y then false
    else
      match ball.find? fun e ↦ e.vid == y with
      | none => false
      | some e =>
        let thr := if y < n_V then thrL else thrR
        let deg := e.frozenCounts.getD r 0 +
          (e.adj.filter fun p ↦ p.2.testBit r && localAliveAt n_V thrL thrR ball r p.1).length
        decide (thr ≤ deg)

/-- Deterministic global unstopped `r`-step peeling sequence given sampled subgraphs
`(G₁, G₂ : ℕ → Digraph V)`. -/
noncomputable def globalUnstopped {V : Type*} (F₁ F₂ : Finset V)
    (G₁ G₂ : ℕ → Digraph V) (p₁ p₂ kS kT : ℝ) (S₀ T₀ : Finset V) : ℕ → Finset V × Finset V
  | 0 => (S₀, T₀)
  | r + 1 =>
    let _ : DecidableEq V := Classical.decEq V
    let (Sr, Tr) := globalUnstopped F₁ F₂ G₁ G₂ p₁ p₂ kS kT S₀ T₀ r
    (Sr \ mpcPeelLeft (G₁ r) Sr Tr F₁ p₁ kS, Tr \ mpcPeelRight (G₂ r) Sr Tr F₂ p₂ kT)

/-- Deterministic `t`-step Algorithm 2 iteration driven by concrete sampled subgraphs
`(G₁, G₂ : ℕ → Digraph V)`. -/
noncomputable def algMPCIterDet {V : Type*} (F₁ F₂ : Finset V)
    (G₁ G₂ : ℕ → Digraph V) (ε D z p₁ p₂ : ℝ) : ℕ → MPCAlgResult V → MPCAlgResult V
  | 0, st => st
  | r + 1, st =>
    let prev := algMPCIterDet F₁ F₂ G₁ G₂ ε D z p₁ p₂ r st
    if prev.returnedEarly then prev
    else algMPCStepDet prev.left prev.right F₁ F₂ (G₁ r) (G₂ r) ε D z p₁ p₂

/-- Monotonicity and frozen-set preservation of `globalUnstopped`. -/
theorem globalUnstopped_invariants {V : Type*} {F₁ F₂ S₀ T₀ : Finset V}
    (hF₁ : F₁ ⊆ S₀) (hF₂ : F₂ ⊆ T₀) (G₁ G₂ : ℕ → Digraph V) (p₁ p₂ kS kT : ℝ) :
    ∀ r,
      let (Sr, Tr) := globalUnstopped F₁ F₂ G₁ G₂ p₁ p₂ kS kT S₀ T₀ r
      Sr ⊆ S₀ ∧ Tr ⊆ T₀ ∧ F₁ ⊆ Sr ∧ F₂ ⊆ Tr
  | 0 => ⟨Finset.Subset.rfl, Finset.Subset.rfl, hF₁, hF₂⟩
  | r + 1 => by
      classical
      obtain ⟨hS, hT, hF1', hF2'⟩ := globalUnstopped_invariants hF₁ hF₂ G₁ G₂ p₁ p₂ kS kT r
      dsimp only [globalUnstopped]
      refine ⟨Finset.sdiff_subset.trans hS, Finset.sdiff_subset.trans hT, ?_, ?_⟩
      · intro u hu
        exact Finset.mem_sdiff.mpr ⟨hF1' hu, fun h ↦ (mem_mpcPeelLeft.mp h).2.1 hu⟩
      · intro v hv
        exact Finset.mem_sdiff.mpr ⟨hF2' hv, fun h ↦ (mem_mpcPeelRight.mp h).2.1 hv⟩

/-- **Local-Global Peeling Equivalence**: if `ball` contains the exact `t`-hop out-ball of `x` in
the union dependency graph `trueEntry` (for non-frozen active vertices `(S₀ \ F₁) ⊕ (T₀ \ F₂)`),
then for every `r ≤ t` and every `y` reachable from `x` in `≤ t - r` hops, `localAliveAt` agrees
exactly with `globalUnstopped`! -/
theorem localPeelSim_eq_global {V : Type*} [DecidableEq V]
    {n_V t : ℕ} (eV : V ≃ Fin n_V)
    {S₀ T₀ F₁ F₂ : Finset V} (hF₁ : F₁ ⊆ S₀) (hF₂ : F₂ ⊆ T₀)
    (G₁ G₂ : ℕ → Digraph V) (p₁ p₂ kS kT : ℝ)
    (trueEntry : Fin (2 * n_V) → BallEntry)
    (hvid : ∀ y, (trueEntry y).vid = y.val)
    (hnodup : ∀ y, ((trueEntry y).adj.map Prod.fst).Nodup)
    (hleft_spec : ∀ (u : Fin n_V),
      let uV := eV.symm u
      let y : Fin (2 * n_V) := ⟨u.val, by omega⟩
      uV ∈ S₀ \ F₁ →
        (∀ r < t, (trueEntry y).frozenCounts.getD r 0 = degLeft (G₁ r) F₂ uV) ∧
        (∀ w msk, (w, msk) ∈ (trueEntry y).adj →
          ∃ v : Fin n_V, w = n_V + v.val ∧ eV.symm v ∈ T₀ \ F₂ ∧
            ∀ r < t, msk.testBit r = true ↔ (G₁ r).Adj uV (eV.symm v)) ∧
        (∀ v : Fin n_V, eV.symm v ∈ T₀ \ F₂ → (∃ r < t, (G₁ r).Adj uV (eV.symm v)) →
          ∃ msk, (n_V + v.val, msk) ∈ (trueEntry y).adj))
    (hright_spec : ∀ (v : Fin n_V),
      let vV := eV.symm v
      let y : Fin (2 * n_V) := ⟨n_V + v.val, by omega⟩
      vV ∈ T₀ \ F₂ →
        (∀ r < t, (trueEntry y).frozenCounts.getD r 0 = degRight (G₂ r) F₁ vV) ∧
        (∀ w msk, (w, msk) ∈ (trueEntry y).adj →
          ∃ u : Fin n_V, w = u.val ∧ eV.symm u ∈ S₀ \ F₁ ∧
            ∀ r < t, msk.testBit r = true ↔ (G₂ r).Adj (eV.symm u) vV) ∧
        (∀ u : Fin n_V, eV.symm u ∈ S₀ \ F₁ → (∃ r < t, (G₂ r).Adj (eV.symm u) vV) →
          ∃ msk, (u.val, msk) ∈ (trueEntry y).adj))
    (x : Fin (2 * n_V))
    (hx_nf : (∃ h : x.val < n_V, eV.symm ⟨x.val, h⟩ ∈ S₀ \ F₁) ∨
      (∃ h : n_V ≤ x.val, eV.symm ⟨x.val - n_V, by omega⟩ ∈ T₀ \ F₂))
    (ball : List BallEntry)
    (hball_sub : ∀ e ∈ ball, ∃ y : Fin (2 * n_V), e = trueEntry y)
    (hball_cov : ∀ y : Fin (2 * n_V), DepReach trueEntry t x y → trueEntry y ∈ ball) :
    ∀ r ≤ t, ∀ y : Fin (2 * n_V), DepReach trueEntry (t - r) x y →
      (∀ hy : y.val < n_V,
        localAliveAt n_V ⌈p₁ * kS⌉₊ ⌈p₂ * kT⌉₊ ball r y.val = true ↔
          eV.symm ⟨y.val, hy⟩ ∈ (globalUnstopped F₁ F₂ G₁ G₂ p₁ p₂ kS kT S₀ T₀ r).1) ∧
      (∀ hy : n_V ≤ y.val,
        localAliveAt n_V ⌈p₁ * kS⌉₊ ⌈p₂ * kT⌉₊ ball r y.val = true ↔
          eV.symm ⟨y.val - n_V, by omega⟩ ∈
            (globalUnstopped F₁ F₂ G₁ G₂ p₁ p₂ kS kT S₀ T₀ r).2) := by
  set thrL := ⌈p₁ * kS⌉₊
  set thrR := ⌈p₂ * kT⌉₊
  -- Every vertex reachable from `x` is active and non-frozen!
  have hreach_nf : ∀ k (y : Fin (2 * n_V)), DepReach trueEntry k x y →
      (∀ hy : y.val < n_V, eV.symm ⟨y.val, hy⟩ ∈ S₀ \ F₁) ∧
      (∀ hy : n_V ≤ y.val, eV.symm ⟨y.val - n_V, by omega⟩ ∈ T₀ \ F₂) := by
    intro k
    induction k with
    | zero =>
      intro y hxy
      subst hxy
      rcases hx_nf with ⟨h1, hm1⟩ | ⟨h2, hm2⟩
      · exact ⟨fun _ ↦ hm1, fun h ↦ absurd h (by omega)⟩
      · exact ⟨fun h ↦ absurd h (by omega), fun _ ↦ hm2⟩
    | succ k ihk =>
      intro y hxy
      rcases hxy with hprev | ⟨z, hz, msk, hadj⟩
      · exact ihk y hprev
      · obtain ⟨hzL, hzR⟩ := ihk z hz
        by_cases hzn : z.val < n_V
        · obtain ⟨_, h_out, _⟩ := hleft_spec ⟨z.val, hzn⟩ (hzL hzn)
          obtain ⟨v, hvy, hv_nf, _⟩ := h_out y.val msk hadj
          exact ⟨fun h ↦ absurd h (by omega), fun _ ↦ by
            have : (⟨y.val - n_V, by omega⟩ : Fin n_V) = v := Fin.ext (by dsimp only; omega)
            rw [this]; exact hv_nf⟩
        · have hzn' : n_V ≤ z.val := by omega
          have hz_eq : (⟨n_V + (z.val - n_V), by omega⟩ : Fin (2 * n_V)) = z :=
            Fin.ext (by dsimp only; omega)
          obtain ⟨_, h_out, _⟩ := hright_spec ⟨z.val - n_V, by omega⟩ (hzR hzn')
          rw [hz_eq] at h_out
          obtain ⟨u, huy, hu_nf, _⟩ := h_out y.val msk hadj
          exact ⟨fun _ ↦ by
            have : (⟨y.val, by omega⟩ : Fin n_V) = u := Fin.ext (by dsimp only; omega)
            rw [this]; exact hu_nf, fun h ↦ absurd h (by omega)⟩
  -- `ball.find? (·.vid == y.val)` returns `some (trueEntry y)` whenever `trueEntry y ∈ ball`
  have hfind : ∀ y : Fin (2 * n_V), trueEntry y ∈ ball →
      ball.find? (fun e ↦ e.vid == y.val) = some (trueEntry y) := by
    intro y hy
    have h1 : ∃ e ∈ ball, (e.vid == y.val) = true := ⟨trueEntry y, hy, by simp [hvid y]⟩
    obtain ⟨e, he_find⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr h1)
    have he_mem := List.mem_of_find?_eq_some he_find
    have he_eq := beq_iff_eq.mp (List.find?_some (p := fun e : BallEntry ↦ e.vid == y.val) he_find)
    obtain ⟨y', rfl⟩ := hball_sub e he_mem
    have hyy' : y' = y := Fin.ext ((hvid y').symm.trans he_eq)
    rw [hyy'] at he_find
    exact he_find
  intro r
  induction r with
  | zero =>
    intro _ y hy
    have hmem : trueEntry y ∈ ball := hball_cov y (by simpa using hy)
    have hany : (ball.any fun e ↦ e.vid == y.val) = true :=
      List.any_eq_true.mpr ⟨trueEntry y, hmem, by simp [hvid y]⟩
    obtain ⟨hL, hR⟩ := hreach_nf (t - 0) y hy
    exact ⟨fun hy' ↦ by
        simp [localAliveAt, hany, globalUnstopped, (Finset.mem_sdiff.mp (hL hy')).1],
      fun hy' ↦ by
        simp [localAliveAt, hany, globalUnstopped, (Finset.mem_sdiff.mp (hR hy')).1]⟩
  | succ r ihr =>
    intro hr y hy
    have hrt : r < t := by omega
    have hy_prev : DepReach trueEntry (t - r) x y := depReach_mono (by omega) hy
    have hy_t : DepReach trueEntry t x y := depReach_mono (by omega) hy
    obtain ⟨ihL, ihR⟩ := ihr (by omega) y hy_prev
    obtain ⟨hynfL, hynfR⟩ := hreach_nf (t - (r + 1)) y hy
    obtain ⟨hSr_sub, hTr_sub, hF1_sub, hF2_sub⟩ :=
      globalUnstopped_invariants hF₁ hF₂ G₁ G₂ p₁ p₂ kS kT r
    set Sr := (globalUnstopped F₁ F₂ G₁ G₂ p₁ p₂ kS kT S₀ T₀ r).1
    set Tr := (globalUnstopped F₁ F₂ G₁ G₂ p₁ p₂ kS kT S₀ T₀ r).2
    have hfind_y := hfind y (hball_cov y hy_t)
    constructor
    · intro hy_lt
      set u : Fin n_V := ⟨y.val, hy_lt⟩
      set uV := eV.symm u
      have hu_nf : uV ∈ S₀ \ F₁ := hynfL hy_lt
      have hu_notF : uV ∉ F₁ := (Finset.mem_sdiff.mp hu_nf).2
      obtain ⟨hfc, hadj_out, hadj_in⟩ := hleft_spec u hu_nf
      have hdeg_eq' : (trueEntry y).frozenCounts.getD r 0 +
          ((trueEntry y).adj.filter fun p ↦
            p.2.testBit r && localAliveAt n_V thrL thrR ball r p.1).length =
          degLeft (G₁ r) Tr uV := by
        have hdeg_split : degLeft (G₁ r) Tr uV =
            degLeft (G₁ r) F₂ uV + degLeft (G₁ r) (Tr \ F₂) uV := by
          classical
          have hdisj : Disjoint (F₂.filter fun v ↦ (G₁ r).Adj uV v)
              ((Tr \ F₂).filter fun v ↦ (G₁ r).Adj uV v) :=
            Finset.disjoint_left.mpr fun v h1 h2 ↦
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
          have hunion : F₂.filter (fun v ↦ (G₁ r).Adj uV v) ∪
              (Tr \ F₂).filter (fun v ↦ (G₁ r).Adj uV v) =
              Tr.filter fun v ↦ (G₁ r).Adj uV v := by
            ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro (⟨h1, ha⟩ | ⟨⟨h1, _⟩, ha⟩)
              · exact ⟨hF2_sub h1, ha⟩
              · exact ⟨h1, ha⟩
            · rintro ⟨h1, ha⟩
              by_cases hv : v ∈ F₂
              · exact Or.inl ⟨hv, ha⟩
              · exact Or.inr ⟨⟨h1, hv⟩, ha⟩
          rw [degLeft_eq_card_filter, degLeft_eq_card_filter, degLeft_eq_card_filter,
            ← hunion, Finset.card_union_of_disjoint hdisj]
        rw [hdeg_split, ← hfc r hrt]
        congr 1
        classical
        set flist := (trueEntry y).adj.filter fun p ↦
          p.2.testBit r && localAliveAt n_V thrL thrR ball r p.1
        have hnd_f : (flist.map Prod.fst).Nodup :=
          (hnodup y).sublist (List.filter_sublist.map Prod.fst)
        rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_f]
        symm
        rw [degLeft_eq_card_filter]
        refine Finset.card_bij (fun v _ ↦ n_V + (eV v).val) ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter, Finset.mem_sdiff] at hv
          have hv_nf0 : eV.symm (eV v) ∈ T₀ \ F₂ := by
            rw [Equiv.symm_apply_apply]; exact Finset.mem_sdiff.mpr ⟨hTr_sub hv.1.1, hv.1.2⟩
          obtain ⟨msk, hmsk⟩ := hadj_in (eV v) hv_nf0 ⟨r, hrt, by simpa using hv.2⟩
          obtain ⟨v', hveq, _, hbit⟩ := hadj_out _ _ hmsk
          have hv' : v' = eV v := Fin.ext (by omega)
          have hbit_t : msk.testBit r = true := (hbit r hrt).mpr (by simpa [hv'] using hv.2)
          let wFin : Fin (2 * n_V) := ⟨n_V + (eV v).val, by omega⟩
          have hw_reach : DepReach trueEntry (t - r) x wFin := by
            have h1 : DepReach trueEntry (t - (r + 1) + 1) x wFin := Or.inr ⟨y, hy, msk, hmsk⟩
            exact depReach_mono (by omega) h1
          have halive_w : localAliveAt n_V thrL thrR ball r wFin.val = true := by
            rw [(ihr (by omega) wFin hw_reach).2 (by dsimp only [wFin]; omega)]
            have : (⟨wFin.val - n_V, by dsimp only [wFin]; omega⟩ : Fin n_V) = eV v :=
              Fin.ext (by dsimp only [wFin]; omega)
            rw [this, Equiv.symm_apply_apply]
            exact hv.1.1
          dsimp only [wFin] at halive_w
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨(n_V + (eV v).val, msk),
            List.mem_filter.mpr ⟨hmsk, by simp [hbit_t, halive_w]⟩, rfl⟩
        · intro v₁ _ v₂ _ heq
          exact eV.injective (Fin.ext (by omega))
        · intro w hw
          rw [List.mem_toFinset, List.mem_map] at hw
          obtain ⟨⟨w', msk⟩, hm_f, rfl⟩ := hw
          obtain ⟨hm_adj, hcond⟩ := List.mem_filter.mp hm_f
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨v, rfl, hv_nf, hbit⟩ := hadj_out w' msk hm_adj
          let wFin : Fin (2 * n_V) := ⟨n_V + v.val, by omega⟩
          have hw_reach : DepReach trueEntry (t - r) x wFin := by
            have h1 : DepReach trueEntry (t - (r + 1) + 1) x wFin := Or.inr ⟨y, hy, msk, hm_adj⟩
            exact depReach_mono (by omega) h1
          have hv_Tr : eV.symm v ∈ Tr := by
            have h1 := (ihr (by omega) wFin hw_reach).2 (by dsimp only [wFin]; omega)
            have h2 : (⟨wFin.val - n_V, by dsimp only [wFin]; omega⟩ : Fin n_V) = v :=
              Fin.ext (by dsimp only [wFin]; omega)
            rw [h2] at h1
            exact h1.mp hcond.2
          refine ⟨eV.symm v, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨hv_Tr, (Finset.mem_sdiff.mp hv_nf).2⟩, (hbit r hrt).mp hcond.1⟩, by simp⟩
      -- Now match `localAliveAt (r + 1)` with `Sr \ mpcPeelLeft`!
      dsimp only [localAliveAt, globalUnstopped]
      rw [hfind_y, ite_eq_left hy_lt]
      dsimp only
      rw [hdeg_eq']
      have hsd_eq : ∀ s a : Finset V,
          @SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) s a = s \ a := by
        intro s a; ext z; simp [Finset.mem_sdiff]
      rw [hsd_eq]
      by_cases hal : localAliveAt n_V thrL thrR ball r y.val = true
      · rw [hal]
        have huSr : uV ∈ Sr := (ihL hy_lt).mp hal
        change (if (!true) = true then false else decide (thrL ≤ degLeft (G₁ r) Tr uV)) = true ↔
          uV ∈ Sr \ mpcPeelLeft (G₁ r) Sr Tr F₁ p₁ kS
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
          Finset.mem_sdiff, mem_mpcPeelLeft, huSr, hu_notF, not_false_eq_true, true_and]
        rw [not_lt]
        exact Nat.ceil_le
      · have hbf : localAliveAt n_V thrL thrR ball r y.val = false := Bool.eq_false_iff.mpr hal
        rw [hbf]
        have huNotSr : uV ∉ Sr := fun h ↦ hal ((ihL hy_lt).mpr h)
        change (if (!false) = true then false else _) = true ↔
          uV ∈ Sr \ mpcPeelLeft (G₁ r) Sr Tr F₁ p₁ kS
        simp [huNotSr]
    · intro hy_ge
      set v : Fin n_V := ⟨y.val - n_V, by omega⟩
      set vV := eV.symm v
      have hv_nf : vV ∈ T₀ \ F₂ := hynfR hy_ge
      have hv_notF : vV ∉ F₂ := (Finset.mem_sdiff.mp hv_nf).2
      have hy_eq : (⟨n_V + v.val, by omega⟩ : Fin (2 * n_V)) = y :=
        Fin.ext (by dsimp only [v]; omega)
      obtain ⟨hfc, hadj_out, hadj_in⟩ := hright_spec v hv_nf
      rw [hy_eq] at hfc hadj_out hadj_in
      have hdeg_eq' : (trueEntry y).frozenCounts.getD r 0 +
          ((trueEntry y).adj.filter fun p ↦
            p.2.testBit r && localAliveAt n_V thrL thrR ball r p.1).length =
          degRight (G₂ r) Sr vV := by
        have hdeg_split : degRight (G₂ r) Sr vV =
            degRight (G₂ r) F₁ vV + degRight (G₂ r) (Sr \ F₁) vV := by
          classical
          have hdisj : Disjoint (F₁.filter fun u ↦ (G₂ r).Adj u vV)
              ((Sr \ F₁).filter fun u ↦ (G₂ r).Adj u vV) :=
            Finset.disjoint_left.mpr fun u h1 h2 ↦
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
          have hunion : F₁.filter (fun u ↦ (G₂ r).Adj u vV) ∪
              (Sr \ F₁).filter (fun u ↦ (G₂ r).Adj u vV) =
              Sr.filter fun u ↦ (G₂ r).Adj u vV := by
            ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
            constructor
            · rintro (⟨h1, ha⟩ | ⟨⟨h1, _⟩, ha⟩)
              · exact ⟨hF1_sub h1, ha⟩
              · exact ⟨h1, ha⟩
            · rintro ⟨h1, ha⟩
              by_cases hu : u ∈ F₁
              · exact Or.inl ⟨hu, ha⟩
              · exact Or.inr ⟨⟨h1, hu⟩, ha⟩
          rw [degRight_eq_card_filter, degRight_eq_card_filter, degRight_eq_card_filter,
            ← hunion, Finset.card_union_of_disjoint hdisj]
        rw [hdeg_split, ← hfc r hrt]
        congr 1
        classical
        set flist := (trueEntry y).adj.filter fun p ↦
          p.2.testBit r && localAliveAt n_V thrL thrR ball r p.1
        have hnd_f : (flist.map Prod.fst).Nodup :=
          (hnodup y).sublist (List.filter_sublist.map Prod.fst)
        rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnd_f]
        symm
        rw [degRight_eq_card_filter]
        refine Finset.card_bij (fun u _ ↦ (eV u).val) ?_ ?_ ?_
        · intro u hu
          rw [Finset.mem_filter, Finset.mem_sdiff] at hu
          have hu_nf0 : eV.symm (eV u) ∈ S₀ \ F₁ := by
            rw [Equiv.symm_apply_apply]; exact Finset.mem_sdiff.mpr ⟨hSr_sub hu.1.1, hu.1.2⟩
          obtain ⟨msk, hmsk⟩ := hadj_in (eV u) hu_nf0 ⟨r, hrt, by simpa using hu.2⟩
          obtain ⟨u', hueq, _, hbit⟩ := hadj_out _ _ hmsk
          have hu' : u' = eV u := Fin.ext (by omega)
          have hbit_t : msk.testBit r = true := (hbit r hrt).mpr (by simpa [hu'] using hu.2)
          let wFin : Fin (2 * n_V) := ⟨(eV u).val, by omega⟩
          have hw_reach : DepReach trueEntry (t - r) x wFin := by
            have h1 : DepReach trueEntry (t - (r + 1) + 1) x wFin := Or.inr ⟨y, hy, msk, hmsk⟩
            exact depReach_mono (by omega) h1
          have halive_w : localAliveAt n_V thrL thrR ball r wFin.val = true := by
            rw [(ihr (by omega) wFin hw_reach).1 (eV u).isLt]
            simpa [wFin] using hu.1.1
          dsimp only [wFin] at halive_w
          rw [List.mem_toFinset, List.mem_map]
          exact ⟨((eV u).val, msk),
            List.mem_filter.mpr ⟨hmsk, by simp [hbit_t, halive_w]⟩, rfl⟩
        · intro u₁ _ u₂ _ heq
          exact eV.injective (Fin.ext heq)
        · intro w hw
          rw [List.mem_toFinset, List.mem_map] at hw
          obtain ⟨⟨w', msk⟩, hm_f, rfl⟩ := hw
          obtain ⟨hm_adj, hcond⟩ := List.mem_filter.mp hm_f
          simp only [Bool.and_eq_true] at hcond
          obtain ⟨u, rfl, hu_nf, hbit⟩ := hadj_out w' msk hm_adj
          let wFin : Fin (2 * n_V) := ⟨u.val, by omega⟩
          have hw_reach : DepReach trueEntry (t - r) x wFin := by
            have h1 : DepReach trueEntry (t - (r + 1) + 1) x wFin := Or.inr ⟨y, hy, msk, hm_adj⟩
            exact depReach_mono (by omega) h1
          have hu_Sr : eV.symm u ∈ Sr := by
            have h1 := (ihr (by omega) wFin hw_reach).1 u.isLt
            exact h1.mp hcond.2
          refine ⟨eV.symm u, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨hu_Sr, (Finset.mem_sdiff.mp hu_nf).2⟩, (hbit r hrt).mp hcond.1⟩, by simp⟩
      dsimp only [localAliveAt, globalUnstopped]
      rw [hfind_y, ite_eq_right (by omega : ¬(y.val < n_V))]
      dsimp only
      rw [hdeg_eq']
      have hsd_eq : ∀ s a : Finset V,
          @SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) s a = s \ a := by
        intro s a; ext z; simp [Finset.mem_sdiff]
      rw [hsd_eq]
      by_cases hal : localAliveAt n_V thrL thrR ball r y.val = true
      · rw [hal]
        have hvTr : vV ∈ Tr := (ihR hy_ge).mp hal
        change (if (!true) = true then false else decide (thrR ≤ degRight (G₂ r) Sr vV)) = true ↔
          vV ∈ Tr \ mpcPeelRight (G₂ r) Sr Tr F₂ p₂ kT
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq,
          Finset.mem_sdiff, mem_mpcPeelRight, hvTr, hv_notF, not_false_eq_true, true_and]
        rw [not_lt]
        exact Nat.ceil_le
      · have hbf : localAliveAt n_V thrL thrR ball r y.val = false := Bool.eq_false_iff.mpr hal
        rw [hbf]
        have hvNotTr : vV ∉ Tr := fun h ↦ hal ((ihR hy_ge).mpr h)
        change (if (!false) = true then false else _) = true ↔
          vV ∈ Tr \ mpcPeelRight (G₂ r) Sr Tr F₂ p₂ kT
        simp [hvNotTr]

/-- Find the first step `r < t` satisfying a boolean predicate `earlyCond r`, if any. -/
def firstEarlyStep (t : ℕ) (earlyCond : ℕ → Bool) : Option ℕ :=
  (List.range t).find? earlyCond

/-- **Early-Stop Equivalence**: evaluating `algMPCIterDet` for `t` steps gives the exact state
`(S_{r*}, T_{r*}, true)` at the first step `r* < t` where `mpcStepEarlyCond` fires on the
unstopped sequence, or `(S_t, T_t, false)` if no step `r < t` fires! -/
theorem firstEarlyStop_eq_algMPCIterDet {V : Type*}
    (S₀ T₀ F₁ F₂ : Finset V) (G₁ G₂ : ℕ → Digraph V) (ε D z p₁ p₂ : ℝ)
    (earlyCond : ℕ → Bool)
    (hcond : ∀ r, earlyCond r = true ↔
      let (Sr, Tr) := globalUnstopped F₁ F₂ G₁ G₂ p₁ p₂ (D / (2 * z)) (D * z / 2) S₀ T₀ r
      mpcStepEarlyCond Sr Tr (mpcPeelLeft (G₁ r) Sr Tr F₁ p₁ (D / (2 * z)))
        (mpcPeelRight (G₂ r) Sr Tr F₂ p₂ (D * z / 2)) F₁.card F₂.card ε z) :
    let unstop := globalUnstopped F₁ F₂ G₁ G₂ p₁ p₂ (D / (2 * z)) (D * z / 2) S₀ T₀
    ∀ t : ℕ,
      algMPCIterDet F₁ F₂ G₁ G₂ ε D z p₁ p₂ t ⟨S₀, T₀, false⟩ =
        match firstEarlyStep t earlyCond with
        | some r => ⟨(unstop r).1, (unstop r).2, true⟩
        | none => ⟨(unstop t).1, (unstop t).2, false⟩ := by
  intro unstop t
  induction t with
  | zero => simp [algMPCIterDet, firstEarlyStep, unstop, globalUnstopped]
  | succ t ih =>
    dsimp only [algMPCIterDet]
    rw [ih]
    have hrange : List.range (t + 1) = List.range t ++ [t] := List.range_succ
    unfold firstEarlyStep at *
    rw [hrange, List.find?_append]
    rcases Option.eq_none_or_eq_some ((List.range t).find? earlyCond) with hfind | ⟨r, hfind⟩
    · rw [hfind]
      simp only [Option.none_or, List.find?_cons, List.find?_nil, Bool.false_eq_true, ↓reduceIte]
      by_cases hc : earlyCond t = true
      · rw [hc]
        exact algMPCStepDet_of_early _ _ _ _ _ _ _ _ _ _ _ ((hcond t).mp hc)
      · have hbf : earlyCond t = false := Bool.eq_false_iff.mpr hc
        have hnot : ¬mpcStepEarlyCond (unstop t).1 (unstop t).2
            (mpcPeelLeft (G₁ t) (unstop t).1 (unstop t).2 F₁ p₁ (D / (2 * z)))
            (mpcPeelRight (G₂ t) (unstop t).1 (unstop t).2 F₂ p₂ (D * z / 2))
            F₁.card F₂.card ε z := fun h ↦ hc ((hcond t).mpr h)
        rw [hbf]
        classical
        rw [algMPCStepDet_of_not_early _ _ _ _ _ _ _ _ _ _ _ hnot]
        rfl
    · rw [hfind]; simp

/-- Cardinality upper bound on `r`-hop out-balls when every vertex has out-degree `≤ d`:
`|{y | DepReach trueEntry r x y}| ≤ (d + 1) ^ r`. -/
theorem card_depReach_le {n_tot d : ℕ} (trueEntry : Fin n_tot → BallEntry)
    (hdeg : ∀ z : Fin n_tot, (trueEntry z).adj.length ≤ d) :
    ∀ r (x : Fin n_tot),
      (@Finset.filter (Fin n_tot) (DepReach trueEntry r x) (Classical.decPred _)
        Finset.univ).card ≤ (d + 1) ^ r := by
  intro r
  induction r with
  | zero =>
    intro x
    have heq : @Finset.filter (Fin n_tot) (DepReach trueEntry 0 x) (Classical.decPred _)
        Finset.univ = {x} := by
      let _ : DecidablePred (DepReach trueEntry 0 x) := Classical.decPred _
      ext y
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp [DepReach, eq_comm]
    rw [heq]; simp
  | succ r ih =>
    intro x
    classical
    set Br := Finset.univ.filter fun z : Fin n_tot ↦ DepReach trueEntry r x z
    set nextOf : Fin n_tot → Finset (Fin n_tot) := fun z ↦
      Finset.univ.filter fun y : Fin n_tot ↦ y = z ∨ ∃ msk, (y.val, msk) ∈ (trueEntry z).adj
    have hsub : (Finset.univ.filter fun y : Fin n_tot ↦ DepReach trueEntry (r + 1) x y) ⊆
        Br.biUnion nextOf := by
      intro y hy
      rw [Finset.mem_filter] at hy
      rw [Finset.mem_biUnion]
      rcases hy.2 with hprev | ⟨z, hz, msk, hadj⟩
      · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
      · exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨msk, hadj⟩⟩⟩
    have hcard_next : ∀ z : Fin n_tot, (nextOf z).card ≤ d + 1 := by
      intro z
      have hsub_z : (nextOf z).image Fin.val ⊆
          insert z.val ((trueEntry z).adj.map Prod.fst).toFinset := by
        intro v hv
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        rw [Finset.mem_filter] at hy
        rw [Finset.mem_insert, List.mem_toFinset, List.mem_map]
        rcases hy.2 with rfl | ⟨msk, hadj⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨(y.val, msk), hadj, rfl⟩
      calc (nextOf z).card
          = ((nextOf z).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (insert z.val ((trueEntry z).adj.map Prod.fst).toFinset).card :=
            Finset.card_le_card hsub_z
        _ ≤ ((trueEntry z).adj.map Prod.fst).toFinset.card + 1 := Finset.card_insert_le _ _
        _ ≤ ((trueEntry z).adj.map Prod.fst).length + 1 :=
            Nat.add_le_add_right (List.toFinset_card_le _) 1
        _ = (trueEntry z).adj.length + 1 := by rw [List.length_map]
        _ ≤ d + 1 := Nat.add_le_add_right (hdeg z) 1
    calc (Finset.univ.filter fun y : Fin n_tot ↦ DepReach trueEntry (r + 1) x y).card
        ≤ (Br.biUnion nextOf).card := Finset.card_le_card hsub
      _ ≤ ∑ z ∈ Br, (nextOf z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Br, (d + 1) := Finset.sum_le_sum fun z _ ↦ hcard_next z
      _ = Br.card * (d + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (d + 1) ^ r * (d + 1) := Nat.mul_le_mul_right _ (by simpa [Br] using ih x)
      _ = (d + 1) ^ (r + 1) := by rw [pow_succ]

/-- Unfolding of `globalUnstopped` at step `r + 1`. -/
theorem globalUnstopped_succ {V : Type*} [DecidableEq V] (F₁ F₂ : Finset V)
    (G₁ G₂ : ℕ → Digraph V) (p₁ p₂ kS kT : ℝ) (S₀ T₀ : Finset V) (r : ℕ) :
    let cur := globalUnstopped F₁ F₂ G₁ G₂ p₁ p₂ kS kT S₀ T₀ r
    globalUnstopped F₁ F₂ G₁ G₂ p₁ p₂ kS kT S₀ T₀ (r + 1) =
      (cur.1 \ mpcPeelLeft (G₁ r) cur.1 cur.2 F₁ p₁ kS,
       cur.2 \ mpcPeelRight (G₂ r) cur.1 cur.2 F₂ p₂ kT) := by
  dsimp only [globalUnstopped]
  exact Prod.ext (by ext u; simp [Finset.mem_sdiff]) (by ext v; simp [Finset.mem_sdiff])

/-- Unfolding of `algMPCIterDet` at `0`. -/
theorem algMPCIterDet_zero {V : Type*} (F₁ F₂ : Finset V)
    (G₁ G₂ : ℕ → Digraph V) (ε D z p₁ p₂ : ℝ) (st : MPCAlgResult V) :
    algMPCIterDet F₁ F₂ G₁ G₂ ε D z p₁ p₂ 0 st = st := by rfl

/-- Unfolding of `algMPCIterDet` at `r + 1`. -/
theorem algMPCIterDet_succ {V : Type*} (F₁ F₂ : Finset V)
    (G₁ G₂ : ℕ → Digraph V) (ε D z p₁ p₂ : ℝ) (r : ℕ) (st : MPCAlgResult V) :
    let prev := algMPCIterDet F₁ F₂ G₁ G₂ ε D z p₁ p₂ r st
    algMPCIterDet F₁ F₂ G₁ G₂ ε D z p₁ p₂ (r + 1) st =
      if prev.returnedEarly then prev
      else algMPCStepDet prev.left prev.right F₁ F₂ (G₁ r) (G₂ r) ε D z p₁ p₂ := by rfl

/-- Bounded-horizon version of `firstEarlyStop_eq_algMPCIterDet` requiring `hcond` only on
`r < t`. -/
theorem range_find?_eq_algMPCIterDet {V : Type*}
    (S₀ T₀ F₁ F₂ : Finset V) (G₁ G₂ : ℕ → Digraph V) (ε D z p₁ p₂ : ℝ)
    (earlyCond : ℕ → Bool) (t : ℕ)
    (hcond : ∀ r < t, earlyCond r = true ↔
      let (Sr, Tr) := globalUnstopped F₁ F₂ G₁ G₂ p₁ p₂ (D / (2 * z)) (D * z / 2) S₀ T₀ r
      mpcStepEarlyCond Sr Tr (mpcPeelLeft (G₁ r) Sr Tr F₁ p₁ (D / (2 * z)))
        (mpcPeelRight (G₂ r) Sr Tr F₂ p₂ (D * z / 2)) F₁.card F₂.card ε z) :
    let unstop := globalUnstopped F₁ F₂ G₁ G₂ p₁ p₂ (D / (2 * z)) (D * z / 2) S₀ T₀
    algMPCIterDet F₁ F₂ G₁ G₂ ε D z p₁ p₂ t ⟨S₀, T₀, false⟩ =
      match (List.range t).find? earlyCond with
      | some r => ⟨(unstop r).1, (unstop r).2, true⟩
      | none => ⟨(unstop t).1, (unstop t).2, false⟩ := by
  intro unstop
  have hgen : ∀ k ≤ t,
      algMPCIterDet F₁ F₂ G₁ G₂ ε D z p₁ p₂ k ⟨S₀, T₀, false⟩ =
        match (List.range k).find? earlyCond with
        | some r => ⟨(unstop r).1, (unstop r).2, true⟩
        | none => ⟨(unstop k).1, (unstop k).2, false⟩ := by
    intro k
    induction k with
    | zero => intro _; simp [algMPCIterDet, unstop, globalUnstopped]
    | succ k ih =>
      intro hk
      dsimp only [algMPCIterDet]
      rw [ih (Nat.le_of_succ_le hk), List.range_succ, List.find?_append]
      rcases Option.eq_none_or_eq_some ((List.range k).find? earlyCond) with hfind | ⟨r, hfind⟩
      · rw [hfind]
        simp only [Option.none_or, List.find?_cons, List.find?_nil, Bool.false_eq_true, ↓reduceIte]
        by_cases hc : earlyCond k = true
        · rw [hc]
          exact algMPCStepDet_of_early _ _ _ _ _ _ _ _ _ _ _ ((hcond k hk).mp hc)
        · have hbf : earlyCond k = false := Bool.eq_false_iff.mpr hc
          have hnot : ¬mpcStepEarlyCond (unstop k).1 (unstop k).2
              (mpcPeelLeft (G₁ k) (unstop k).1 (unstop k).2 F₁ p₁ (D / (2 * z)))
              (mpcPeelRight (G₂ k) (unstop k).1 (unstop k).2 F₂ p₂ (D * z / 2))
              F₁.card F₂.card ε z := fun h ↦ hc ((hcond k hk).mpr h)
          rw [hbf]
          classical
          rw [algMPCStepDet_of_not_early _ _ _ _ _ _ _ _ _ _ _ hnot]
          rfl
      · rw [hfind]; simp
  exact hgen t le_rfl

end LocalPeelingEquivalence

end Papers.arxiv_2509_21729

end
