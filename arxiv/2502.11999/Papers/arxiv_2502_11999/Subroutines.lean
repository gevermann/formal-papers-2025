module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Cassis, Andreas Karrenbauer,
   André Nusser, Paolo Luigi Rinaldi, "Algorithm Engineering of SSSP With Negative Edge
   Weights", arXiv:2502.11999, https://arxiv.org/abs/2502.11999. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11999.Johnson
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.Linarith

/-!
# Subroutines and Main Algorithm (`LazyDijkstra`, `FixDAGEdges`, `Decompose`, `RestrictedSSSP`)

Formalization of Algorithms 1–4 and their correctness claims in Sections 2.3 and 3.1 of
*Algorithm Engineering of SSSP With Negative Edge Weights* (`arXiv:2502.11999`,
`main.tex:241-444`), reusing Kosaraju's SCC algorithm `Cslib.Algorithms.Lean.DFS.sccs`
(`main.tex:400`) and `Cslib.Algorithms.Lean.BellmanFord` walk/shortest-path infrastructure.

## Main definitions

* `Papers.arxiv_2502_11999.fixDAGEdges`: Algorithm 2 (`FixDAGEdges`, `main.tex:292-304`).
* `Papers.arxiv_2502_11999.dijkstraPhase`, `lazyDijkstra`: Algorithm 1 (`LazyDijkstra`,
  `main.tex:267-283`) with negative-cycle detection (`main.tex:426-428`).
* `Papers.arxiv_2502_11999.lightVertices`, `decomposeWithRadii`: Algorithm 3 (`Decompose`,
  `main.tex:323-344`).
* `Papers.arxiv_2502_11999.restrictedSSSP`: Algorithm 4 (`RestrictedSSSP`, `main.tex:346-363`,
  including the generalized base-case threshold of Section 3.1, `main.tex:420`).

## Main results

* `Papers.arxiv_2502_11999.fixDAGEdges_isValidPotential`,
  `fixDAGEdges_sccs_isValidPotential`, `fixDAGEdges_acyclic_isValidPotential`: exact correctness
  of `FixDAGEdges` (Algorithm 2, `main.tex:292-304, 397-400, 514`).
* `Papers.arxiv_2502_11999.lazyDijkstra_eq_none_iff`, `lazyDijkstra_spec`,
  `lazyDijkstra_terminates_in_kappa_rounds`: correctness, valid-potential output even on
  non-restricted graphs (`main.tex:241`), negative-cycle detection (`main.tex:426-428`), and
  `κ(G) + 1`-round termination bound (`main.tex:263, 385`) for `LazyDijkstra` (Algorithm 1).
* `Papers.arxiv_2502_11999.decomposeWithRadii_spec`: SCC condensation invariant of `Decompose`
  (Algorithm 3).
* `Papers.arxiv_2502_11999.restrictedSSSP_eq_none_iff`, `restrictedSSSP_spec`: termination via
  the progress rule (`main.tex:355, 372`) and full correctness of `RestrictedSSSP` (Algorithm 4),
  including on non-restricted graphs (`main.tex:241`).
-/

public section

namespace Papers.arxiv_2502_11999

open Cslib.Algorithms.Lean.BellmanFord Cslib.Algorithms.Lean.DFS

universe u

variable {V : Type*}

/-! ### Algorithm 2: `FixDAGEdges` (`main.tex:292-304`) -/

/-- Minimum of `0` and all `φ`-reweighted edge weights emanating from vertices in `vs`
(`main.tex:297`). -/
def minReweighted (adj : V → List (V × ℤ)) (vs : List V) (φ : V → ℤ) : ℤ :=
  vs.foldl (fun acc u => (adj u).foldl (fun acc e => min acc (e.2 + φ u - φ e.1)) acc) 0

private theorem foldl_min_le_init {α : Type*} (f : α → ℤ) :
    ∀ (l : List α) (init : ℤ), l.foldl (fun acc x => min acc (f x)) init ≤ init
  | [], _ => le_rfl
  | _ :: l, _ => (foldl_min_le_init f l _).trans (min_le_left _ _)

private theorem foldl_min_le_of_mem {α : Type*} (f : α → ℤ) :
    ∀ (l : List α) (init : ℤ) {x : α}, x ∈ l → l.foldl (fun acc y => min acc (f y)) init ≤ f x
  | [], _, _, h => by simp at h
  | y :: l, init, x, h => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | hx
    · exact (foldl_min_le_init f l _).trans (min_le_right _ _)
    · exact foldl_min_le_of_mem f l _ hx

private theorem foldl_vs_min_le_init (adj : V → List (V × ℤ)) (φ : V → ℤ) :
    ∀ (vs : List V) (init : ℤ),
      vs.foldl (fun acc u => (adj u).foldl (fun acc e => min acc (e.2 + φ u - φ e.1)) acc)
        init ≤ init
  | [], _ => le_rfl
  | u :: vs, init =>
    (foldl_vs_min_le_init adj φ vs _).trans (foldl_min_le_init _ (adj u) init)

private theorem foldl_vs_min_le_edge (adj : V → List (V × ℤ)) (φ : V → ℤ) :
    ∀ (vs : List V) (init : ℤ) {u v : V} {w : ℤ}, u ∈ vs → (v, w) ∈ adj u →
      vs.foldl (fun acc u => (adj u).foldl (fun acc e => min acc (e.2 + φ u - φ e.1)) acc)
        init ≤ w + φ u - φ v
  | [], _, _, _, _, hu, _ => by simp at hu
  | x :: vs, init, u, v, w, hu, he => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hu with rfl | hu'
    · exact (foldl_vs_min_le_init adj φ vs _).trans
        (foldl_min_le_of_mem (fun e : V × ℤ => e.2 + φ u - φ e.1) (adj u) init he)
    · exact foldl_vs_min_le_edge adj φ vs _ hu' he

/-- `minReweighted adj vs φ ≤ 0`. -/
theorem minReweighted_le_zero (adj : V → List (V × ℤ)) (vs : List V) (φ : V → ℤ) :
    minReweighted adj vs φ ≤ 0 :=
  foldl_vs_min_le_init adj φ vs 0

/-- `minReweighted adj vs φ` lies below every `φ`-reweighted edge emanating from `vs`. -/
theorem minReweighted_le_edge {adj : V → List (V × ℤ)} {vs : List V} {φ : V → ℤ}
    {u v : V} {w : ℤ} (hu : u ∈ vs) (he : (v, w) ∈ adj u) :
    minReweighted adj vs φ ≤ w + φ u - φ v :=
  foldl_vs_min_le_edge adj φ vs 0 hu he

/-- **Algorithm 2 (`FixDAGEdges`, `main.tex:292-304`)**: given topologically sorted SCCs `comps`
and a potential `φ` that is non-negative within each SCC, set
`M := min_{(u, v) ∈ E} {w(u, v) + φ(u) - φ(v), 0} - 1` and shift vertices in component `i` by
`i · M`. -/
def fixDAGEdges [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V)
    (comps : List (List V)) (φ : V → ℤ) : V → ℤ :=
  let M : ℤ := minReweighted adj vs φ - 1
  fun v => φ v + ((indexComponents comps v + 1 : ℕ) : ℤ) * M

/-- **Correctness of Algorithm 2 (`FixDAGEdges`, `main.tex:287-304`)**: if `comps` is a
topological SCC condensation of `G` and every intra-SCC edge is non-negative w.r.t. `φ`, then
`fixDAGEdges` returns a valid potential making all intra-SCC edges unchanged and all inter-SCC
edges strictly positive (`≥ 1`). -/
theorem fixDAGEdges_spec [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    {comps : List (List V)} {φ : V → ℤ} (hvs : ∀ v, v ∈ vs)
    (hcond : IsSCCCondensation (unweightedAdj adj) comps)
    (hintra : ∀ u v w, (v, w) ∈ adj u →
      StronglyConnected (unweightedAdj adj) u v → 0 ≤ w + φ u - φ v) :
    IsValidPotential adj (fixDAGEdges adj vs comps φ) ∧
      (∀ u v w, (v, w) ∈ adj u → ¬ StronglyConnected (unweightedAdj adj) u v →
        1 ≤ w + fixDAGEdges adj vs comps φ u - fixDAGEdges adj vs comps φ v) := by
  have hMneg : minReweighted adj vs φ - 1 ≤ -1 := by
    have := minReweighted_le_zero adj vs φ
    omega
  have hinter : ∀ u v w, (v, w) ∈ adj u → ¬ StronglyConnected (unweightedAdj adj) u v →
      1 ≤ w + fixDAGEdges adj vs comps φ u - fixDAGEdges adj vs comps φ v := by
    intro u v w huv hnotsc
    have hedge : Edge (unweightedAdj adj) u v := edge_unweightedAdj_iff.2 ⟨w, huv⟩
    have hlt : indexComponents comps u < indexComponents comps v :=
      hcond.indexComponents_lt_of_edge hedge hnotsc
    have hle : minReweighted adj vs φ ≤ w + φ u - φ v := minReweighted_le_edge (hvs u) huv
    set M : ℤ := minReweighted adj vs φ - 1
    have hdiff : ((indexComponents comps v : ℤ) - (indexComponents comps u : ℤ)) ≥ 1 := by omega
    have hmul : 1 * (-M) ≤ ((indexComponents comps v : ℤ) - (indexComponents comps u : ℤ)) * (-M) :=
      mul_le_mul_of_nonneg_right hdiff (by omega)
    unfold fixDAGEdges
    push_cast
    nlinarith
  refine ⟨?_, hinter⟩
  rw [isValidPotential_iff]
  intro u v w huv
  by_cases hsc : StronglyConnected (unweightedAdj adj) u v
  · have heq : indexComponents comps u = indexComponents comps v :=
      (hcond.indexComponents_eq_iff u v).2 hsc
    unfold fixDAGEdges
    rw [heq]
    have := hintra u v w huv hsc
    linarith
  · have := hinter u v w huv hsc
    omega

/-- Convenience corollary: `fixDAGEdges` produces a valid potential. -/
theorem fixDAGEdges_isValidPotential [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    {comps : List (List V)} {φ : V → ℤ} (hvs : ∀ v, v ∈ vs)
    (hcond : IsSCCCondensation (unweightedAdj adj) comps)
    (hintra : ∀ u v w, (v, w) ∈ adj u →
      StronglyConnected (unweightedAdj adj) u v → 0 ≤ w + φ u - φ v) :
    IsValidPotential adj (fixDAGEdges adj vs comps φ) :=
  (fixDAGEdges_spec hvs hcond hintra).1

/-- Composing Kosaraju's algorithm `Cslib.Algorithms.Lean.DFS.sccs` with `FixDAGEdges`
(`main.tex:397-400`). -/
theorem fixDAGEdges_sccs_isValidPotential [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    {φ : V → ℤ} (hvs : ∀ v, v ∈ vs)
    (hintra : ∀ u v w, (v, w) ∈ adj u →
      StronglyConnected (unweightedAdj adj) u v → 0 ≤ w + φ u - φ v) :
    IsValidPotential adj (fixDAGEdges adj vs (sccs (unweightedAdj adj) vs) φ) :=
  fixDAGEdges_isValidPotential hvs (isSCCCondensation_sccs hvs) hintra

/-- On any DAG (acyclic graph), Kosaraju SCCs are singletons and `FixDAGEdges` directly yields a
valid potential from the zero potential (`main.tex:514`). -/
theorem fixDAGEdges_acyclic_isValidPotential [DecidableEq V] {adj : V → List (V × ℤ)}
    {vs : List V} (hvs : ∀ v, v ∈ vs) (hacyc : Relation.Acyclic (Edge (unweightedAdj adj))) :
    IsValidPotential adj (fixDAGEdges adj vs (sccs (unweightedAdj adj) vs) (fun _ => 0)) := by
  refine fixDAGEdges_sccs_isValidPotential hvs fun u v w huv hsc => ?_
  have hcyc : Relation.TransGen (Edge (unweightedAdj adj)) u u :=
    Relation.TransGen.head' (edge_unweightedAdj_iff.2 ⟨w, huv⟩) hsc.2
  exact absurd hcyc (hacyc.irrefl u)

/-! ### Algorithm 1: `LazyDijkstra` (`main.tex:267-283`, `241`, `426-428`) -/

/-- Edges of `G_φ` with non-negative reweighted cost (`main.tex:275`). -/
@[expose] def nonnegEdges (adj : V → List (V × ℤ)) (φ : V → ℤ) : V → List (V × ℤ) :=
  fun u => (reweight adj φ u).filter fun e => decide (0 ≤ e.2)

theorem mem_nonnegEdges_iff {adj : V → List (V × ℤ)} {φ : V → ℤ} {u v : V} {w : ℤ} :
    (v, w) ∈ nonnegEdges adj φ u ↔ (v, w) ∈ reweight adj φ u ∧ 0 ≤ w := by
  simp [nonnegEdges]

/-- Lift a walk in `nonnegEdges adj φ` to a walk in `reweight adj φ` of equal weight. -/
private def liftNonnegEdgeWalk {adj : V → List (V × ℤ)} {φ : V → ℤ} {u : V} :
    {v : V} → Walk (nonnegEdges adj φ) u v → Walk (reweight adj φ) u v
  | _, .nil => .nil
  | _, .cons q e => Walk.snoc (liftNonnegEdgeWalk q) (mem_nonnegEdges_iff.1 e.2).1

private theorem walkWeight_liftNonnegEdgeWalk {adj : V → List (V × ℤ)} {φ : V → ℤ} {u v : V}
    (p : Walk (nonnegEdges adj φ) u v) : walkWeight (liftNonnegEdgeWalk p) = walkWeight p := by
  induction p using Walk.induction with
  | nil => simp [liftNonnegEdgeWalk]
  | snoc q h ih =>
    change walkWeight (Walk.snoc (liftNonnegEdgeWalk q) (mem_nonnegEdges_iff.1 h).1) =
      walkWeight (Walk.snoc q h)
    rw [walkWeight_snoc, walkWeight_snoc, ih]

/-- A walk in `reweight adj φ` with zero negative edges lives in `nonnegEdges adj φ`. -/
private theorem exists_nonnegEdgeWalk_of_zero_neg {adj : V → List (V × ℤ)} {φ : V → ℤ} :
    ∀ {u v : V} (p : Walk (reweight adj φ) u v), negEdgeCount p = 0 →
      ∃ q : Walk (nonnegEdges adj φ) u v, walkWeight q = walkWeight p := by
  intro u v p
  induction p using Walk.induction with
  | nil => intro _; exact ⟨.nil, by simp⟩
  | @snoc b c w q h ih =>
    intro h0
    rw [negEdgeCount_snoc] at h0
    have hwnn : 0 ≤ w := by
      by_contra hneg
      push Not at hneg
      simp [hneg] at h0
    have hq0 : negEdgeCount q = 0 := by
      have hnot : ¬ w < 0 := not_lt.2 hwnn
      simpa [hnot] using h0
    obtain ⟨q', hq'⟩ := ih hq0
    exact ⟨Walk.snoc q' (mem_nonnegEdges_iff.2 ⟨h, hwnn⟩),
      by rw [walkWeight_snoc, walkWeight_snoc, hq']⟩

/-- Relax one integer-valued edge `(u, v, w)` in `d : V → ℤ`. -/
def relaxInt [DecidableEq V] (d : V → ℤ) (u v : V) (w : ℤ) : V → ℤ :=
  if d u + w < d v then Function.update d v (d u + w) else d

theorem relaxInt_le [DecidableEq V] (d : V → ℤ) (u v : V) (w : ℤ) (x : V) :
    relaxInt d u v w x ≤ d x := by
  unfold relaxInt
  split_ifs with h
  · rcases eq_or_ne x v with rfl | hxv
    · simp only [Function.update_self]; omega
    · simp [Function.update_of_ne hxv]
  · exact le_rfl

theorem relaxInt_apply_le [DecidableEq V] (d : V → ℤ) (u v : V) (w : ℤ) :
    relaxInt d u v w v ≤ d u + w := by
  unfold relaxInt
  split_ifs with h
  · simp
  · omega

/-- Relax all outgoing edges of `u` in `adj` on distance array `d : V → ℤ`. -/
def relaxOut [DecidableEq V] (adj : V → List (V × ℤ)) (u : V) (d : V → ℤ) : V → ℤ :=
  (adj u).foldl (fun d e => relaxInt d u e.1 e.2) d

private theorem foldl_relaxOut_le [DecidableEq V] (u : V) :
    ∀ (l : List (V × ℤ)) (d : V → ℤ) (x : V),
      l.foldl (fun d e => relaxInt d u e.1 e.2) d x ≤ d x
  | [], _, _ => le_rfl
  | e :: l, d, x => (foldl_relaxOut_le u l _ x).trans (relaxInt_le d u e.1 e.2 x)

theorem relaxOut_le [DecidableEq V] (adj : V → List (V × ℤ)) (u : V) (d : V → ℤ) (x : V) :
    relaxOut adj u d x ≤ d x :=
  foldl_relaxOut_le u (adj u) d x

private theorem foldl_relaxOut_apply_le [DecidableEq V] (u : V) :
    ∀ (l : List (V × ℤ)) {v : V} {w : ℤ}, (v, w) ∈ l →
      ∀ (d : V → ℤ) (c : ℤ), d u ≤ c →
        l.foldl (fun d e => relaxInt d u e.1 e.2) d v ≤ c + w
  | [], _, _, h, _, _, _ => by simp at h
  | e :: l, v, w, h, d, c, hc => by
    rw [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · exact (foldl_relaxOut_le u l _ v).trans ((relaxInt_apply_le d u v w).trans (by omega))
    · exact foldl_relaxOut_apply_le u l h' _ c ((relaxInt_le d u e.1 e.2 u).trans hc)

theorem relaxOut_apply_le [DecidableEq V] {adj : V → List (V × ℤ)} {u v : V} {w : ℤ}
    (h : (v, w) ∈ adj u) (d : V → ℤ) : relaxOut adj u d v ≤ d u + w :=
  foldl_relaxOut_apply_le u (adj u) h d (d u) le_rfl

/-- Pick a vertex in a nonempty list `l` minimizing `d`. -/
private def extractMin (d : V → ℤ) : (u : V) → List V → V
  | u, [] => u
  | u, v :: rest => extractMin d (if d v < d u then v else u) rest

private theorem extractMin_mem (d : V → ℤ) :
    ∀ (u : V) (l : List V), extractMin d u l ∈ u :: l
  | u, [] => by simp [extractMin]
  | u, v :: rest => by
    unfold extractMin
    split_ifs
    · have h := extractMin_mem d v rest
      rcases List.mem_cons.1 h with heq | hr
      · rw [heq]; exact List.mem_cons_of_mem u List.mem_cons_self
      · exact List.mem_cons_of_mem u (List.mem_cons_of_mem v hr)
    · have h := extractMin_mem d u rest
      rcases List.mem_cons.1 h with heq | hr
      · rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem u (List.mem_cons_of_mem v hr)

private theorem extractMin_le (d : V → ℤ) :
    ∀ (u : V) (l : List V) {x : V}, x ∈ u :: l → d (extractMin d u l) ≤ d x
  | u, [], x, hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    exact le_rfl
  | u, v :: rest, x, hx => by
    unfold extractMin
    split_ifs with hlt
    · rcases List.mem_cons.1 hx with hxu | hx'
      · rw [hxu]; exact (extractMin_le d v rest List.mem_cons_self).trans hlt.le
      · exact extractMin_le d v rest hx'
    · rcases List.mem_cons.1 hx with hxu | hx'
      · rw [hxu]; exact extractMin_le d u rest List.mem_cons_self
      · rcases List.mem_cons.1 hx' with hxv | hr
        · rw [hxv]; exact (extractMin_le d u rest List.mem_cons_self).trans (not_lt.1 hlt)
        · exact extractMin_le d u rest (List.mem_cons_of_mem u hr)

/-- Executable Dijkstra loop settling vertices in `unsettled` in non-decreasing order of `d`
over a non-negative edge list `adjPos` (`main.tex:275`). -/
def dijkstraLoop [DecidableEq V] (adjPos : V → List (V × ℤ)) :
    ℕ → List V → (V → ℤ) → V → ℤ
  | 0, _, d => d
  | _, [], d => d
  | k + 1, x :: rest, d =>
    let u := extractMin d x rest
    let d' := relaxOut adjPos u d
    let remaining := (x :: rest).filter fun y => decide (y ≠ u)
    dijkstraLoop adjPos k remaining d'

/-- Dijkstra phase of `LazyDijkstra` on non-negative edges `adjPos` starting from labels `d`
(`main.tex:275`). -/
def dijkstraPhase [DecidableEq V] (adjPos : V → List (V × ℤ)) (vs : List V) (d : V → ℤ) :
    V → ℤ :=
  dijkstraLoop adjPos vs.length vs d

/-- Soundness invariant relative to initial labels `d₀`: every `d v` is realized by a walk in
`adjPos` starting from some `u₀` with offset `d₀ u₀`. -/
private def DijkstraSound (adjPos : V → List (V × ℤ)) (d₀ d : V → ℤ) : Prop :=
  ∀ v : V, ∃ (u₀ : V) (p : Walk adjPos u₀ v), d v = d₀ u₀ + walkWeight p

private theorem dijkstraSound_refl (adjPos : V → List (V × ℤ)) (d₀ : V → ℤ) :
    DijkstraSound adjPos d₀ d₀ :=
  fun v => ⟨v, .nil, by simp⟩

private theorem dijkstraSound_relaxInt [DecidableEq V] {adjPos : V → List (V × ℤ)}
    {d₀ d : V → ℤ} (hs : DijkstraSound adjPos d₀ d) {u v : V} {w : ℤ} (huv : (v, w) ∈ adjPos u) :
    DijkstraSound adjPos d₀ (relaxInt d u v w) := by
  intro x
  unfold relaxInt
  split_ifs with hlt
  · rcases eq_or_ne x v with rfl | hxv
    · obtain ⟨u₀, p, hp⟩ := hs u
      refine ⟨u₀, Walk.snoc p huv, ?_⟩
      simp only [Function.update_self, walkWeight_snoc, hp, add_assoc]
    · simp only [Function.update_of_ne hxv]
      exact hs x
  · exact hs x

private theorem dijkstraSound_relaxOut [DecidableEq V] {adjPos : V → List (V × ℤ)}
    {d₀ d : V → ℤ} (hs : DijkstraSound adjPos d₀ d) (u : V) :
    DijkstraSound adjPos d₀ (relaxOut adjPos u d) := by
  unfold relaxOut
  exact List.foldlRecOn (motive := DijkstraSound adjPos d₀) (adjPos u) _ hs
    fun _ hb _ he => dijkstraSound_relaxInt hb he

/-- Non-negative walk weight when all edges in `adjPos` have weight `≥ 0`. -/
private theorem walkWeight_nonneg_of_forall {adjPos : V → List (V × ℤ)}
    (hnn : ∀ u v w, (v, w) ∈ adjPos u → 0 ≤ w) {u v : V} (p : Walk adjPos u v) :
    0 ≤ walkWeight p := by
  induction p using Walk.induction with
  | nil => simp
  | snoc _ h ih =>
    rw [walkWeight_snoc]
    exact add_nonneg ih (hnn _ _ _ h)

/-- Invariant of `dijkstraLoop` with remaining unsettled list `rem`. -/
private structure DijkstraInv (adjPos : V → List (V × ℤ)) (d₀ : V → ℤ)
    (rem : List V) (d : V → ℤ) : Prop where
  le_init : ∀ x, d x ≤ d₀ x
  sound : DijkstraSound adjPos d₀ d
  settled_opt : ∀ v, v ∉ rem → ∀ u₀ (p : Walk adjPos u₀ v), d v ≤ d₀ u₀ + walkWeight p
  frontier : ∀ a, a ∉ rem → ∀ b w, (b, w) ∈ adjPos a → d b ≤ d a + w
  cut_min : ∀ a, a ∉ rem → ∀ b, b ∈ rem → d a ≤ d b

/-- Key Dijkstra step lemma: for any walk ending at a minimum unsettled vertex `u`, its cost from
`d₀` is at least `d u`. -/
private theorem dijkstra_min_opt {adjPos : V → List (V × ℤ)}
    (hnn : ∀ u v w, (v, w) ∈ adjPos u → 0 ≤ w) {d₀ d : V → ℤ} {rem : List V}
    (hinv : DijkstraInv adjPos d₀ rem d) {u : V} (hu_min : ∀ x ∈ rem, d u ≤ d x)
    {u₀ : V} (p : Walk adjPos u₀ u) : d u ≤ d₀ u₀ + walkWeight p := by
  -- Prove a stronger statement for any target `y`: if `y ∈ rem`, then `d u ≤ d₀ u₀ + walkWeight p`.
  suffices hgen : ∀ {y : V} (q : Walk adjPos u₀ y), y ∈ rem → d u ≤ d₀ u₀ + walkWeight q from
    by_cases (fun hurem : u ∈ rem => hgen p hurem) (fun hnot => hinv.settled_opt u hnot u₀ p)
  intro y q
  induction q using Walk.induction with
  | nil =>
    intro hu₀
    rw [walkWeight_nil, add_zero]
    exact (hu_min u₀ hu₀).trans (hinv.le_init u₀)
  | @snoc b c w q' h ih =>
    intro hc
    by_cases hb : b ∈ rem
    · have hw : 0 ≤ w := hnn b c w h
      have := ih hb
      rw [walkWeight_snoc]
      linarith
    · have hopt := hinv.settled_opt b hb u₀ q'
      have hfr := hinv.frontier b hb c w h
      have hmin := hu_min c hc
      rw [walkWeight_snoc]
      linarith

/-- One step of `dijkstraLoop` preserves `DijkstraInv`. -/
private theorem dijkstraInv_step [DecidableEq V] {adjPos : V → List (V × ℤ)}
    (hnn : ∀ u v w, (v, w) ∈ adjPos u → 0 ≤ w) {d₀ d : V → ℤ} {x : V} {rest : List V}
    (hinv : DijkstraInv adjPos d₀ (x :: rest) d) :
    let u := extractMin d x rest
    DijkstraInv adjPos d₀ ((x :: rest).filter fun y => decide (y ≠ u)) (relaxOut adjPos u d) := by
  intro u
  have hu_mem : u ∈ x :: rest := extractMin_mem d x rest
  have hu_min : ∀ y ∈ x :: rest, d u ≤ d y := fun y hy => extractMin_le d x rest hy
  have hu_opt : ∀ u₀ (p : Walk adjPos u₀ u), d u ≤ d₀ u₀ + walkWeight p :=
    fun u₀ p => dijkstra_min_opt hnn hinv hu_min p
  have hd'_le : ∀ y, relaxOut adjPos u d y ≤ d y := relaxOut_le adjPos u d
  have hsound' : DijkstraSound adjPos d₀ (relaxOut adjPos u d) :=
    dijkstraSound_relaxOut hinv.sound u
  -- Settled vertices (including `u`) cannot have their distance lowered below optimal.
  have hsettled_eq : ∀ v, (v ∉ x :: rest ∨ v = u) → relaxOut adjPos u d v = d v := by
    intro v hv
    refine le_antisymm (hd'_le v) ?_
    obtain ⟨u₀, p, hp⟩ := hsound' v
    rw [hp]
    rcases hv with hnot | rfl
    · exact hinv.settled_opt v hnot u₀ p
    · exact hu_opt u₀ p
  -- Every vertex `y` gets `d' y ≥ d u` when `y ∈ x :: rest`.
  have hge_u : ∀ y ∈ x :: rest, d u ≤ relaxOut adjPos u d y := by
    intro y hy
    obtain ⟨u₀, p, hp⟩ := hsound' y
    rw [hp]
    -- Re-use the exact walk argument: walk `p : u₀ → y` with `y ∈ x :: rest`.
    have hwalk : ∀ {z : V} (q : Walk adjPos u₀ z), z ∈ x :: rest → d u ≤ d₀ u₀ + walkWeight q := by
      intro z q
      induction q using Walk.induction with
      | nil =>
        intro hz
        rw [walkWeight_nil, add_zero]
        exact (hu_min u₀ hz).trans (hinv.le_init u₀)
      | @snoc b c w q' h ih =>
        intro hc
        by_cases hb : b ∈ x :: rest
        · have := ih hb; have := hnn b c w h; rw [walkWeight_snoc]; linarith
        · have := hinv.settled_opt b hb u₀ q'
          have := hinv.frontier b hb c w h
          have := hu_min c hc
          rw [walkWeight_snoc]; linarith
    exact hwalk p hy
  refine ⟨fun y => (hd'_le y).trans (hinv.le_init y), hsound', ?_, ?_, ?_⟩
  · intro v hv u₀ p
    simp only [List.mem_filter, decide_eq_true_eq, not_and, not_not] at hv
    by_cases hvrem : v ∈ x :: rest
    · have rfl_v : v = u := hv hvrem
      subst rfl_v
      rw [hsettled_eq u (Or.inr rfl)]
      exact hu_opt u₀ p
    · exact (hd'_le v).trans (hinv.settled_opt v hvrem u₀ p)
  · intro a ha b w hab
    simp only [List.mem_filter, decide_eq_true_eq, not_and, not_not] at ha
    by_cases harem : a ∈ x :: rest
    · have rfl_a : a = u := ha harem
      subst rfl_a
      rw [hsettled_eq u (Or.inr rfl)]
      exact relaxOut_apply_le hab d
    · rw [hsettled_eq a (Or.inl harem)]
      exact (hd'_le b).trans (hinv.frontier a harem b w hab)
  · intro a ha b hb
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    by_cases harem : a ∈ x :: rest
    · have rfl_a : a = u := by tauto
      subst rfl_a
      rw [hsettled_eq u (Or.inr rfl)]
      exact hge_u b hb.1
    · rw [hsettled_eq a (Or.inl harem)]
      exact (hinv.cut_min a harem u hu_mem).trans (hge_u b hb.1)

/-- Filtering out a member strictly decreases list length. -/
private theorem length_filter_ne_lt [DecidableEq V] {u : V} {l : List V} (hu : u ∈ l) :
    (l.filter fun y => decide (y ≠ u)).length < l.length := by
  induction l with
  | nil => simp at hu
  | cons a t ih =>
    rcases List.mem_cons.1 hu with rfl | ht
    · simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · simp only [List.filter_cons, List.length_cons]
      split_ifs
      · simp only [List.length_cons]
        exact Nat.succ_lt_succ (ih ht)
      · exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem dijkstraLoop_inv [DecidableEq V] {adjPos : V → List (V × ℤ)}
    (hnn : ∀ u v w, (v, w) ∈ adjPos u → 0 ≤ w) {d₀ : V → ℤ} :
    ∀ (k : ℕ) (rem : List V) (d : V → ℤ),
      rem.length ≤ k → DijkstraInv adjPos d₀ rem d →
      DijkstraInv adjPos d₀ [] (dijkstraLoop adjPos k rem d)
  | 0, [], _, _, hinv => hinv
  | 0, _ :: _, _, hk, _ => by simp at hk
  | _ + 1, [], _, _, hinv => hinv
  | k + 1, x :: rest, d, hk, hinv => by
    unfold dijkstraLoop
    dsimp only
    have hlt := length_filter_ne_lt (extractMin_mem d x rest)
    exact dijkstraLoop_inv hnn k _ _ (by omega) (dijkstraInv_step hnn hinv)

/-- **Correctness of `dijkstraPhase`**: on any non-negative edge list `adjPos` and vertex cover
`vs`, `dijkstraPhase adjPos vs d₀` returns distances that are `≤ d₀`, realized by walks in
`adjPos` from `d₀`, and optimal over all walks in `adjPos` (`main.tex:275`). -/
theorem dijkstraPhase_spec [DecidableEq V] {adjPos : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) (hnn : ∀ u v w, (v, w) ∈ adjPos u → 0 ≤ w) (d₀ : V → ℤ) :
    let d := dijkstraPhase adjPos vs d₀
    (∀ v, d v ≤ d₀ v) ∧
    (∀ v, ∃ (u₀ : V) (p : Walk adjPos u₀ v), d v = d₀ u₀ + walkWeight p) ∧
    (∀ u₀ v (p : Walk adjPos u₀ v), d v ≤ d₀ u₀ + walkWeight p) := by
  have hinit : DijkstraInv adjPos d₀ vs d₀ :=
    ⟨fun _ => le_rfl, dijkstraSound_refl adjPos d₀,
     fun v hv => absurd (hvs v) hv, fun a ha => absurd (hvs a) ha,
     fun a ha => absurd (hvs a) ha⟩
  have hfin := dijkstraLoop_inv hnn vs.length vs d₀ le_rfl hinit
  exact ⟨hfin.le_init, hfin.sound, fun u₀ v p => hfin.settled_opt v (by simp) u₀ p⟩

/-- One round of Bellman–Ford relaxations from an active vertex list `active` (`main.tex:277`). -/
def bfFromActive [DecidableEq V] (adjφ : V → List (V × ℤ)) (active : List V)
    (d : V → ℤ) : V → ℤ :=
  active.foldl (fun d u => relaxOut adjφ u d) d

theorem bfFromActive_le [DecidableEq V] (adjφ : V → List (V × ℤ)) :
    ∀ (active : List V) (d : V → ℤ) (x : V), bfFromActive adjφ active d x ≤ d x
  | [], _, _ => le_rfl
  | u :: rest, d, x => (bfFromActive_le adjφ rest _ x).trans (relaxOut_le adjφ u d x)

theorem bfFromActive_apply_le [DecidableEq V] {adjφ : V → List (V × ℤ)} {u v : V} {w : ℤ}
    (he : (v, w) ∈ adjφ u) :
    ∀ (active : List V), u ∈ active → ∀ (d : V → ℤ) (c : ℤ), d u ≤ c →
      bfFromActive adjφ active d v ≤ c + w
  | [], hu, _, _, _ => by simp at hu
  | x :: rest, hu, d, c, hc => by
    unfold bfFromActive
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hu with rfl | hu'
    · exact (bfFromActive_le adjφ rest _ v).trans ((relaxOut_apply_le he d).trans (by omega))
    · exact bfFromActive_apply_le he rest hu' _ c ((relaxOut_le adjφ x d u).trans hc)

/-- Soundness for `LazyDijkstra`: every distance label `d v` is realized by an actual walk in `G`
shifted by `-φ u₀` (equivalently `φ v + d v = walkWeight p`). -/
private def LazySound (adj : V → List (V × ℤ)) (φ d : V → ℤ) : Prop :=
  ∀ v : V, ∃ (u₀ : V) (p : Walk adj u₀ v), φ v + d v = walkWeight p

private theorem lazySound_init (adj : V → List (V × ℤ)) (φ : V → ℤ) :
    LazySound adj φ (fun v => -φ v) :=
  fun v => ⟨v, .nil, by simp⟩

private theorem lazySound_dijkstraPhase [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {φ d : V → ℤ} (hs : LazySound adj φ d) :
    LazySound adj φ (dijkstraPhase (nonnegEdges adj φ) vs d) := by
  have hnn : ∀ u v w, (v, w) ∈ nonnegEdges adj φ u → 0 ≤ w :=
    fun _ _ _ h => (mem_nonnegEdges_iff.1 h).2
  have hspec := dijkstraPhase_spec hvs hnn d
  intro v
  obtain ⟨u₁, p, hp⟩ := hspec.2.1 v
  obtain ⟨u₀, q₀, hq₀⟩ := hs u₁
  obtain ⟨q₁, _, hq₁⟩ := exists_walk_of_reweight (liftNonnegEdgeWalk p)
  refine ⟨u₀, q₀.comp q₁, ?_⟩
  rw [walkWeight_comp, ← hq₀, hp, ← walkWeight_liftNonnegEdgeWalk p, hq₁]
  linarith

private theorem lazySound_relaxInt [DecidableEq V] {adj : V → List (V × ℤ)} {φ d : V → ℤ}
    (hs : LazySound adj φ d) {u v : V} {w' : ℤ} (huv : (v, w') ∈ reweight adj φ u) :
    LazySound adj φ (relaxInt d u v w') := by
  intro x
  unfold relaxInt
  split_ifs with hlt
  · rcases eq_or_ne x v with rfl | hxv
    · obtain ⟨u₀, p, hp⟩ := hs u
      obtain ⟨w, hw, rfl⟩ := mem_reweight_iff.1 huv
      refine ⟨u₀, Walk.snoc p hw, ?_⟩
      simp only [Function.update_self, walkWeight_snoc, ← hp]
      linarith
    · simp only [Function.update_of_ne hxv]
      exact hs x
  · exact hs x

private theorem lazySound_bfFromActive [DecidableEq V] {adj : V → List (V × ℤ)} {φ d : V → ℤ}
    (hs : LazySound adj φ d) (active : List V) :
    LazySound adj φ (bfFromActive (reweight adj φ) active d) := by
  unfold bfFromActive
  refine List.foldlRecOn (motive := LazySound adj φ) active _ hs fun _ hb u _ => ?_
  unfold relaxOut
  exact List.foldlRecOn (motive := LazySound adj φ) (reweight adj φ u) _ hb
    fun _ hb' _ he => lazySound_relaxInt hb' he

/-- Recursive `while Q ≠ ∅` loop of **Algorithm 1 (`LazyDijkstra`, `main.tex:274-280`)** with
iteration budget `fuel` for negative-cycle detection (`main.tex:426-428`). -/
def lazyDijkstraLoop [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) (φ : V → ℤ) :
    ℕ → List V → (V → ℤ) → Option (V → ℤ)
  | _, [], d => some fun v => φ v + d v
  | 0, _ :: _, _ => none
  | fuel + 1, q, d =>
    let d₁ := dijkstraPhase (nonnegEdges adj φ) vs d
    let active := vs.filter fun u => decide (u ∈ q ∨ d₁ u < d u)
    let d₂ := bfFromActive (reweight adj φ) active d₁
    let q' := vs.filter fun v => decide (d₂ v < d₁ v)
    lazyDijkstraLoop adj vs φ fuel q' d₂

/-- **Algorithm 1 (`LazyDijkstra`, `main.tex:267-283`)**: initializes `d(v) = -φ(v)` and
`Q = V`, interleaves Dijkstra on non-negative edges w.r.t. `φ` with one Bellman–Ford round from
improved vertices, returning `some (φ + d)` on termination or `none` if any vertex still improves
after `|V|` iterations (detecting a negative cycle, `main.tex:426-428`). -/
def lazyDijkstra [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V) (φ : V → ℤ) :
    Option (V → ℤ) :=
  lazyDijkstraLoop adj vs φ vs.length vs (fun v => -φ v)

/-- Loop invariant of `lazyDijkstraLoop` after `t` completed rounds. -/
private structure LazyInv (adj : V → List (V × ℤ)) (φ : V → ℤ) (t : ℕ)
    (q : List V) (d : V → ℤ) : Prop where
  sound : LazySound adj φ d
  le_init : ∀ v, d v ≤ -φ v
  settled : ∀ u, u ∉ q → ∀ v w', (v, w') ∈ reweight adj φ u → d v ≤ d u + w'
  bound_le : ∀ u₀ v (p : Walk (reweight adj φ) u₀ v),
    negEdgeCount p < t → d v ≤ -φ u₀ + walkWeight p
  bound_snoc : ∀ u₀ b v w' (p : Walk (reweight adj φ) u₀ b),
    (v, w') ∈ reweight adj φ b → negEdgeCount p < t → d v ≤ -φ u₀ + walkWeight p + w'

/-- Split a walk with at least one negative edge at its LAST negative edge. -/
private theorem split_at_last_negEdge {adjφ : V → List (V × ℤ)} :
    ∀ {u₀ v : V} (p : Walk adjφ u₀ v), 0 < negEdgeCount p →
      ∃ (b x : V) (w : ℤ) (p₁ : Walk adjφ u₀ b), (x, w) ∈ adjφ b ∧
        ∃ (p₂ : Walk adjφ x v),
        w < 0 ∧
        negEdgeCount p₁ + 1 = negEdgeCount p ∧
        negEdgeCount p₂ = 0 ∧
        walkWeight p = walkWeight p₁ + w + walkWeight p₂ := by
  intro u₀ v p
  induction p using Walk.induction with
  | nil => intro h; simp at h
  | @snoc b c w q h ih =>
    intro hpos
    by_cases hneg : w < 0
    · refine ⟨b, c, w, q, h, .nil, hneg, ?_, rfl, ?_⟩
      · simp [hneg]
      · simp
    · simp only [negEdgeCount_snoc, hneg, ↓reduceIte, Nat.add_zero] at hpos
      obtain ⟨b', x', w', p₁, h', p₂, hneg', hcnt₁, hcnt₂, hwt⟩ := ih hpos
      refine ⟨b', x', w', p₁, h', Walk.snoc p₂ h, hneg', ?_, ?_, ?_⟩
      · simp [hneg, hcnt₁]
      · simp [hneg, hcnt₂]
      · rw [walkWeight_snoc, walkWeight_snoc, hwt]
        linarith

/-- One iteration of `lazyDijkstraLoop` advances `LazyInv` from `t` to `t + 1`. -/
private theorem lazyInv_step [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {φ d : V → ℤ} {t : ℕ} {q : List V}
    (hinv : LazyInv adj φ t q d) :
    let d₁ := dijkstraPhase (nonnegEdges adj φ) vs d
    let active := vs.filter fun u => decide (u ∈ q ∨ d₁ u < d u)
    let d₂ := bfFromActive (reweight adj φ) active d₁
    let q' := vs.filter fun v => decide (d₂ v < d₁ v)
    LazyInv adj φ (t + 1) q' d₂ := by
  intro d₁ active d₂ q'
  have hnn : ∀ u v w, (v, w) ∈ nonnegEdges adj φ u → 0 ≤ w :=
    fun _ _ _ h => (mem_nonnegEdges_iff.1 h).2
  have hdijk := dijkstraPhase_spec hvs hnn d
  have hd₁_le_d : ∀ v, d₁ v ≤ d v := hdijk.1
  have hd₂_le_d₁ : ∀ v, d₂ v ≤ d₁ v := bfFromActive_le (reweight adj φ) active d₁
  -- First establish `d₁ v ≤ -φ u₀ + walkWeight p` whenever `negEdgeCount p ≤ t`.
  have hd₁_bound : ∀ u₀ v (p : Walk (reweight adj φ) u₀ v),
      negEdgeCount p ≤ t → d₁ v ≤ -φ u₀ + walkWeight p := by
    intro u₀ v p hcnt
    by_cases h0 : negEdgeCount p = 0
    · obtain ⟨p', hp'⟩ := exists_nonnegEdgeWalk_of_zero_neg p h0
      calc d₁ v ≤ d u₀ + walkWeight p' := hdijk.2.2 u₀ v p'
        _ ≤ -φ u₀ + walkWeight p := by rw [hp']; linarith [hinv.le_init u₀]
    · obtain ⟨b, x, w, p₁, he, p₂, _, hcnt₁, hcnt₂, hwt⟩ :=
        split_at_last_negEdge p (Nat.pos_of_ne_zero h0)
      have hp₁_lt : negEdgeCount p₁ < t := by omega
      have hdx : d x ≤ -φ u₀ + walkWeight p₁ + w := hinv.bound_snoc u₀ b x w p₁ he hp₁_lt
      obtain ⟨p₂', hp₂'⟩ := exists_nonnegEdgeWalk_of_zero_neg p₂ hcnt₂
      calc d₁ v ≤ d x + walkWeight p₂' := hdijk.2.2 x v p₂'
        _ ≤ -φ u₀ + walkWeight p := by rw [hp₂', hwt]; linarith
  -- Relaxation guarantee across `d₁ → d₂` for every edge `(u, v, w')`.
  have hrelax_all : ∀ u v w', (v, w') ∈ reweight adj φ u → d₂ v ≤ d₁ u + w' := by
    intro u v w' huv
    by_cases hact : u ∈ active
    · exact bfFromActive_apply_le huv active hact d₁ (d₁ u) le_rfl
    · have hu_not_q : u ∉ q := by
        intro hq
        exact hact (List.mem_filter.2 ⟨hvs u, decide_eq_true (Or.inl hq)⟩)
      have hu_eq : d₁ u = d u := by
        have hnotlt : ¬ d₁ u < d u := by
          intro hlt
          exact hact (List.mem_filter.2 ⟨hvs u, decide_eq_true (Or.inr hlt)⟩)
        exact le_antisymm (hd₁_le_d u) (not_lt.1 hnotlt)
      calc d₂ v ≤ d₁ v := hd₂_le_d₁ v
        _ ≤ d v := hd₁_le_d v
        _ ≤ d u + w' := hinv.settled u hu_not_q v w' huv
        _ = d₁ u + w' := by rw [hu_eq]
  refine ⟨lazySound_bfFromActive (lazySound_dijkstraPhase hvs hinv.sound) active,
    fun v => (hd₂_le_d₁ v).trans ((hd₁_le_d v).trans (hinv.le_init v)), ?_, ?_, ?_⟩
  · intro u hu v w' huv
    have hu_eq : d₂ u = d₁ u := by
      have hnotlt : ¬ d₂ u < d₁ u := by
        intro hlt
        exact hu (List.mem_filter.2 ⟨hvs u, decide_eq_true hlt⟩)
      exact le_antisymm (hd₂_le_d₁ u) (not_lt.1 hnotlt)
    rw [hu_eq]
    exact hrelax_all u v w' huv
  · intro u₀ v p hlt
    exact (hd₂_le_d₁ v).trans (hd₁_bound u₀ v p (Nat.lt_succ_iff.1 hlt))
  · intro u₀ b v w' p huv hlt
    have hb := hd₁_bound u₀ b p (Nat.lt_succ_iff.1 hlt)
    exact (hrelax_all b v w' huv).trans (by omega)

/-- When `LazyInv` holds with `q = []`, `φ + d` is a valid potential and equals exact
implicit-source shortest distances. -/
private theorem validPotential_of_lazyInv_nil {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {φ d : V → ℤ} {t : ℕ} (hinv : LazyInv adj φ t [] d) :
    IsValidPotential adj (fun v => φ v + d v) ∧
      ∀ v : V, IsShortestDist (superSourceAdj adj vs) none (some v)
        (((φ v + d v : ℤ) : WithTop ℤ)) := by
  have hval : IsValidPotential adj (fun v => φ v + d v) := by
    rw [isValidPotential_iff]
    intro u v w huv
    have h := hinv.settled u (by simp) v (w + φ u - φ v) (mem_reweight_iff.2 ⟨w, huv, rfl⟩)
    linarith
  refine ⟨hval, fun v => ⟨?_, ?_⟩⟩
  · right
    obtain ⟨u₀, p, hp⟩ := hinv.sound v
    have h0 : (some u₀, (0 : ℤ)) ∈ superSourceAdj adj vs none :=
      mem_superSourceAdj_none_iff.2 ⟨u₀, hvs u₀, rfl, rfl⟩
    refine ⟨(Walk.snoc .nil h0).comp (liftSuperWalk p), ?_⟩
    dsimp only
    simp [walkWeight_comp, walkWeight_snoc, walkWeight_nil, walkWeight_liftSuperWalk, hp]
  · rintro x (rfl | ⟨p, rfl⟩)
    · exact le_top
    · have hsuper : ∀ {y : Option V} (q : Walk (superSourceAdj adj vs) none y),
          ∀ v', y = some v' → φ v' + d v' ≤ walkWeight q := by
        intro y q
        induction q using Walk.induction with
        | nil => intro _ h; cases h
        | @snoc b c w q' h ih =>
          intro v' hv'
          subst hv'
          cases b with
          | none =>
            obtain ⟨u, _, hu_eq, rfl⟩ := mem_superSourceAdj_none_iff.1 h
            cases hu_eq
            have hq0 : walkWeight q' = 0 := by
              have hnoin : ∀ {z : Option V} (r : Walk (superSourceAdj adj vs) none z),
                  z = none → walkWeight r = 0 := by
                intro z r
                induction r using Walk.induction with
                | nil => intro _; simp
                | @snoc x y' wy r' hr' _ =>
                  intro hy'
                  subst hy'
                  exact absurd hr' (not_mem_superSourceAdj_none x wy)
              exact hnoin q' rfl
            rw [walkWeight_snoc, hq0, zero_add]
            linarith [hinv.le_init v']
          | some u =>
            obtain ⟨v'', hv'', huv⟩ := mem_superSourceAdj_some_iff.1 h
            cases hv''
            have ihu := ih u rfl
            have hval_e := isValidPotential_iff.1 hval u v' w huv
            rw [walkWeight_snoc]
            linarith
      exact WithTop.coe_le_coe.2 (hsuper p v rfl)

/-- Reweighting by the zero potential preserves the negative-edge count of any walk. -/
private theorem negEdgeCount_reweightWalk_zero {adj : V → List (V × ℤ)} {u v : V}
    (p : Walk adj u v) : negEdgeCount (reweightWalk (fun _ => 0) p) = negEdgeCount p := by
  induction p using Walk.induction with
  | nil => rw [reweightWalk_nil]; rfl
  | snoc r _ ih =>
    rw [reweightWalk_snoc, negEdgeCount_snoc, negEdgeCount_snoc, ih]
    simp

/-- If `LazyInv` holds at round `t` and `q = [] ∨ 0 < fuel`, then `lazyDijkstraLoop` returns a
valid potential whenever `G` has no negative cycle and `vs.length ≤ t + fuel`. -/
private theorem lazyDijkstraLoop_spec_aux [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {φ : V → ℤ} :
    ∀ (fuel t : ℕ) (q : List V) (d : V → ℤ),
      LazyInv adj φ t q d →
      (∀ φ', lazyDijkstraLoop adj vs φ fuel q d = some φ' →
        IsValidPotential adj φ' ∧
          ∀ v : V, IsShortestDist (superSourceAdj adj vs) none (some v) (φ' v : WithTop ℤ)) ∧
      (¬ HasNegCycle adj → vs.length ≤ t + fuel → (q = [] ∨ 0 < fuel) →
        ∃ φ', lazyDijkstraLoop adj vs φ fuel q d = some φ')
  | fuel, t, [], d, hinv => by
    refine ⟨fun φ' h => ?_, fun _ _ _ => ?_⟩
    · unfold lazyDijkstraLoop at h
      cases h
      exact validPotential_of_lazyInv_nil hvs hinv
    · cases fuel <;> exact ⟨fun v => φ v + d v, rfl⟩
  | 0, _, x :: rest, _, _ => by
    refine ⟨fun _ h => by simp [lazyDijkstraLoop] at h, fun _ _ hq => ?_⟩
    simp at hq
  | fuel + 1, t, x :: rest, d, hinv => by
    have hstep := lazyInv_step hvs hinv
    have ih := lazyDijkstraLoop_spec_aux hvs fuel (t + 1) _ _ hstep
    refine ⟨fun φ' h => ih.1 φ' h, fun hnoneg hlen _ => ?_⟩
    by_cases hfuel : fuel = 0
    · subst hfuel
      set d₁ := dijkstraPhase (nonnegEdges adj φ) vs d
      set active := vs.filter fun u => decide (u ∈ x :: rest ∨ d₁ u < d u)
      set d₂ := bfFromActive (reweight adj φ) active d₁
      have hq'_nil : (vs.filter fun v => decide (d₂ v < d₁ v)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro v _
        simp only [decide_eq_true_eq, not_lt]
        obtain ⟨u₀, p, hp⟩ := hstep.sound v
        have hnoneg_u₀ : ¬ NegCycleReachable adj u₀ := by
          rintro ⟨z, _, c, hc⟩
          exact hnoneg (hasNegCycle_iff.2 ⟨z, c, hc⟩)
        obtain ⟨p', hp'nd, hp'le⟩ := exists_nodup_walk_le hnoneg_u₀ p
        have hlen_p' : p'.length < vs.length := Walk.length_lt_of_nodup hvs p' hp'nd
        have hneg_lt : negEdgeCount (reweightWalk φ p') ≤ t := by
          have h1 := negEdgeCount_le_length (reweightWalk φ p')
          rw [length_reweightWalk] at h1
          omega
        have hnn : ∀ a b w, (b, w) ∈ nonnegEdges adj φ a → 0 ≤ w :=
          fun _ _ _ h => (mem_nonnegEdges_iff.1 h).2
        have hdijk := dijkstraPhase_spec hvs hnn d
        have hd₁_le : d₁ v ≤ -φ u₀ + walkWeight (reweightWalk φ p') := by
          by_cases h0 : negEdgeCount (reweightWalk φ p') = 0
          · obtain ⟨q', hq'⟩ := exists_nonnegEdgeWalk_of_zero_neg (reweightWalk φ p') h0
            calc d₁ v ≤ d u₀ + walkWeight q' := hdijk.2.2 u₀ v q'
              _ ≤ -φ u₀ + walkWeight (reweightWalk φ p') := by
                rw [hq']; linarith [hinv.le_init u₀]
          · obtain ⟨b, y, w, p₁, he, p₂, _, hcnt₁, hcnt₂, hwt⟩ :=
              split_at_last_negEdge (reweightWalk φ p') (Nat.pos_of_ne_zero h0)
            have hdy := hinv.bound_snoc u₀ b y w p₁ he (by omega)
            obtain ⟨p₂', hp₂'⟩ := exists_nonnegEdgeWalk_of_zero_neg p₂ hcnt₂
            calc d₁ v ≤ d y + walkWeight p₂' := hdijk.2.2 y v p₂'
              _ ≤ -φ u₀ + walkWeight (reweightWalk φ p') := by rw [hp₂', hwt]; linarith
        rw [walkWeight_reweightWalk] at hd₁_le
        linarith
      unfold lazyDijkstraLoop
      dsimp only
      rw [hq'_nil]
      exact ⟨fun v => φ v + d₂ v, rfl⟩
    · exact ih.2 hnoneg (by omega) (Or.inr (Nat.pos_of_ne_zero hfuel))

/-- **Correctness of Algorithm 1 (`LazyDijkstra`, `main.tex:241, 267-283`)**: whenever
`lazyDijkstra` returns `some φ'`, `φ'` is a valid potential (even on non-restricted graphs) and
equals the exact shortest-path distance from the implicit super-source. -/
theorem lazyDijkstra_spec [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) {φ φ' : V → ℤ} (h : lazyDijkstra adj vs φ = some φ') :
    IsValidPotential adj φ' ∧
      ∀ v : V, IsShortestDist (superSourceAdj adj vs) none (some v) (φ' v : WithTop ℤ) := by
  have hinit : LazyInv adj φ 0 vs (fun v => -φ v) :=
    ⟨lazySound_init adj φ, fun _ => le_rfl, fun u hu => absurd (hvs u) hu,
     fun _ _ _ hlt => absurd hlt (Nat.not_lt_zero _),
     fun _ _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  exact (lazyDijkstraLoop_spec_aux hvs vs.length 0 vs (fun v => -φ v) hinit).1 φ' h

/-- **Negative-cycle detection of Algorithm 1 (`LazyDijkstra`, `main.tex:243, 426-428`)**:
`lazyDijkstra adj vs φ` returns `none` if and only if `G` contains a negative cycle. -/
theorem lazyDijkstra_eq_none_iff [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) (φ : V → ℤ) :
    lazyDijkstra adj vs φ = none ↔ HasNegCycle adj := by
  have hinit : LazyInv adj φ 0 vs (fun v => -φ v) :=
    ⟨lazySound_init adj φ, fun _ => le_rfl, fun u hu => absurd (hvs u) hu,
     fun _ _ _ hlt => absurd hlt (Nat.not_lt_zero _),
     fun _ _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  have haux := lazyDijkstraLoop_spec_aux hvs vs.length 0 vs (fun v => -φ v) hinit
  constructor
  · intro hnone
    by_contra hnoneg
    have hq0 : vs = [] ∨ 0 < vs.length := by
      cases vs with
      | nil => exact Or.inl rfl
      | cons _ _ => exact Or.inr (Nat.succ_pos _)
    obtain ⟨φ', hsome⟩ := haux.2 hnoneg (by omega) hq0
    unfold lazyDijkstra at hnone
    rw [hnone] at hsome
    cases hsome
  · intro hneg
    cases hres : lazyDijkstra adj vs φ with
    | none => rfl
    | some φ' =>
      have hval := (lazyDijkstra_spec hvs hres).1
      have _ : Fintype V := Fintype.ofList vs hvs
      exact absurd hneg ((exists_validPotential_iff_not_hasNegCycle adj).1 ⟨φ', hval⟩)

/-- **Round bound in terms of `κ(G)` (`main.tex:263, 385`)**: starting from `φ = 0` on a
negative-cycle-free graph, `lazyDijkstraLoop` terminates in at most `κ(G) + 1` iterations. -/
theorem lazyDijkstra_terminates_in_kappa_rounds [DecidableEq V] {adj : V → List (V × ℤ)}
    {vs : List V} (hvs : ∀ v, v ∈ vs) (hnoneg : ¬ HasNegCycle adj) :
    ∃ φ', lazyDijkstraLoop adj vs (fun _ => 0) (kappa adj + 1) vs (fun _ => 0) = some φ' := by
  have _ : Fintype V := Fintype.ofList vs hvs
  have hinit : LazyInv adj (fun _ => 0) 0 vs (fun _ => 0) :=
    ⟨lazySound_init adj (fun _ => 0), fun _ => le_rfl, fun u hu => absurd (hvs u) hu,
     fun _ _ _ hlt => absurd hlt (Nat.not_lt_zero _),
     fun _ _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  suffices hgen : ∀ (fuel t : ℕ) (q : List V) (d : V → ℤ),
      LazyInv adj (fun _ => 0) t q d → kappa adj + 1 ≤ t + fuel → (q = [] ∨ 0 < fuel) →
      ∃ φ', lazyDijkstraLoop adj vs (fun _ => 0) fuel q d = some φ' from
    hgen (kappa adj + 1) 0 vs (fun _ => 0) hinit (by omega) (Or.inr (Nat.succ_pos _))
  intro fuel
  induction fuel with
  | zero =>
    intro t q d _ _ hq
    cases q with
    | nil => exact ⟨fun v => 0 + d v, rfl⟩
    | cons _ _ => simp at hq
  | succ fuel ih =>
    intro t q d hinv hle _
    cases q with
    | nil => exact ⟨fun v => 0 + d v, rfl⟩
    | cons x rest =>
      have hstep := lazyInv_step hvs hinv
      by_cases hfuel : fuel = 0
      · subst hfuel
        set d₁ := dijkstraPhase (nonnegEdges adj (fun _ => 0)) vs d
        set active := vs.filter fun u => decide (u ∈ x :: rest ∨ d₁ u < d u)
        set d₂ := bfFromActive (reweight adj (fun _ => 0)) active d₁
        have hq'_nil : (vs.filter fun v => decide (d₂ v < d₁ v)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro v _
          simp only [decide_eq_true_eq, not_lt]
          obtain ⟨u₀, p, hp⟩ := hstep.sound v
          have hnoneg_u₀ : ¬ NegCycleReachable adj u₀ := by
            rintro ⟨z, _, c, hc⟩
            exact hnoneg (hasNegCycle_iff.2 ⟨z, c, hc⟩)
          obtain ⟨p', hp'nd, hp'le⟩ := exists_nodup_walk_le hnoneg_u₀ p
          have hwp'_le0 : walkWeight p' ≤ 0 := by
            have := hstep.le_init v
            linarith
          have hkap : negEdgeCount p' ≤ kappa adj := negEdgeCount_le_kappa p' hp'nd hwp'_le0
          have hneg_rw : negEdgeCount (reweightWalk (fun _ => 0) p') = negEdgeCount p' :=
            negEdgeCount_reweightWalk_zero p'
          have hnn : ∀ a b w, (b, w) ∈ nonnegEdges adj (fun _ => 0) a → 0 ≤ w :=
            fun _ _ _ h => (mem_nonnegEdges_iff.1 h).2
          have hdijk := dijkstraPhase_spec hvs hnn d
          have hd₁_le : d₁ v ≤ walkWeight (reweightWalk (fun _ => 0) p') := by
            by_cases h0 : negEdgeCount (reweightWalk (fun _ => 0) p') = 0
            · obtain ⟨q', hq'⟩ :=
                exists_nonnegEdgeWalk_of_zero_neg (reweightWalk (fun _ => 0) p') h0
              calc d₁ v ≤ d u₀ + walkWeight q' := hdijk.2.2 u₀ v q'
                _ ≤ walkWeight (reweightWalk (fun _ => 0) p') := by
                  rw [hq']; linarith [hinv.le_init u₀]
            · obtain ⟨b, y, w, p₁, he, p₂, _, hcnt₁, hcnt₂, hwt⟩ :=
                split_at_last_negEdge (reweightWalk (fun _ => 0) p') (Nat.pos_of_ne_zero h0)
              have hdy := hinv.bound_snoc u₀ b y w p₁ he (by omega)
              obtain ⟨p₂', hp₂'⟩ := exists_nonnegEdgeWalk_of_zero_neg p₂ hcnt₂
              calc d₁ v ≤ d y + walkWeight p₂' := hdijk.2.2 y v p₂'
                _ ≤ walkWeight (reweightWalk (fun _ => 0) p') := by rw [hp₂', hwt]; linarith
          rw [walkWeight_reweightWalk] at hd₁_le
          linarith
        unfold lazyDijkstraLoop
        dsimp only
        rw [hq'_nil]
        exact ⟨fun v => 0 + d₂ v, rfl⟩
      · exact ih (t + 1) _ _ hstep (by omega) (Or.inr (Nat.pos_of_ne_zero hfuel))

/-! ### Algorithm 3 (`Decompose`) and Algorithm 4 (`RestrictedSSSP`) (`main.tex:323-363`) -/

/-- Remove all cut edges marked by `inCut` from `adj`, yielding `G \ S` (`main.tex:340`). -/
@[expose] def removeCutEdges (adj : V → List (V × ℤ)) (inCut : V → V → ℤ → Bool) :
    V → List (V × ℤ) :=
  fun u => (adj u).filter fun e => !inCut u e.1 e.2

theorem mem_removeCutEdges_iff {adj : V → List (V × ℤ)} {inCut : V → V → ℤ → Bool}
    {u v : V} {w : ℤ} :
    (v, w) ∈ removeCutEdges adj inCut u ↔ (v, w) ∈ adj u ∧ inCut u v w = false := by
  simp [removeCutEdges]

/-- Output of a `Decompose` step (Algorithm 3, `main.tex:341`): a cut-edge predicate `inCut`
defining `S ⊆ E` and topologically sorted SCCs `comps` of `G \ S`. -/
@[ext] structure DecomposeOutput (V : Type*) where
  /-- Predicate identifying cut edges in `S`. -/
  inCut : V → V → ℤ → Bool
  /-- Topologically ordered strongly connected components `C_1, ..., C_ℓ` of `G \ S`. -/
  comps : List (List V)

/-- Estimated set of light vertices `L` from a sample list `samples` and radius `r` in opposite
direction `dir.flip`: vertices marked strictly fewer than `3/5` of `k = samples.length` times
(`main.tex:329-334`). -/
noncomputable def lightVertices [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V)
    (dir : Direction) (samples : List V) (r : ℕ∞) : Set V :=
  {u : V | 5 * (samples.filter fun v =>
      @decide (u ∈ nonnegBall adj vs dir.flip v r) (Classical.propDecidable _)).length <
      3 * samples.length}

/-- Deterministic ball-peeling pass of **Algorithm 3 (`Decompose`, `main.tex:335-338`)** given an
explicit list of ball vertex-sets `balls : List (List V)` realized by the geometric draws:
adds `∂B` of each ball to `S` and runs Kosaraju's SCC algorithm on `G \ S`. -/
def decomposeFromBalls [DecidableEq V] (adj : V → List (V × ℤ)) (vs : List V)
    (balls : List (List V)) : DecomposeOutput V :=
  let inCut : V → V → ℤ → Bool :=
    fun u v _ => balls.any fun b => decide (u ∈ b ∧ v ∉ b)
  let adj' := removeCutEdges adj inCut
  ⟨inCut, sccs (unweightedAdj adj') vs⟩

/-- **Structural invariant of Algorithm 3 (`Decompose`, `main.tex:340-341`)**: for any realization
of peeled balls, `decomposeFromBalls` returns a valid topological SCC condensation of `G \ S`. -/
theorem decomposeFromBalls_spec [DecidableEq V] {adj : V → List (V × ℤ)} {vs : List V}
    (hvs : ∀ v, v ∈ vs) (balls : List (List V)) :
    let out := decomposeFromBalls adj vs balls
    IsSCCCondensation (unweightedAdj (removeCutEdges adj out.inCut)) out.comps :=
  isSCCCondensation_sccs hvs

/-- A nodup list whose elements all lie in `vs` has length at most `vs.length`. -/
private theorem nodup_length_le_of_subset {c vs : List V}
    (hnd : c.Nodup) (hsub : ∀ v ∈ c, v ∈ vs) : c.length ≤ vs.length :=
  (hnd.subperm hsub).length_le

/-- Every component of a nodup-flattened list is itself nodup. -/
private theorem nodup_of_mem_flatten_nodup {comps : List (List V)}
    (hnd : comps.flatten.Nodup) {c : List V} (hc : c ∈ comps) : c.Nodup := by
  induction comps with
  | nil => simp at hc
  | cons a rest ih =>
    rw [List.flatten_cons, List.nodup_append] at hnd
    rcases List.mem_cons.1 hc with rfl | hrest
    · exact hnd.1
    · exact ih hnd.2.1 hrest

/-- Every component in `comps.attach` stays strictly within `vs.length + κ` under the progress
rule `l:progress` (`main.tex:355`) when `κ > 2`. -/
private theorem progress_measure_lt {c vs : List V} {κ : ℕ}
    (hκ : ¬ κ ≤ 2) (hnd : c.Nodup) (hsub : ∀ v ∈ c, v ∈ vs) :
    let κ' := if 4 * c.length ≥ 3 * vs.length then κ / 2 else κ
    c.attach.length + κ' < vs.length + κ := by
  have hle : c.length ≤ vs.length := nodup_length_le_of_subset hnd hsub
  rw [List.length_attach]
  dsimp only
  split_ifs with hbig <;> omega

/-- Run recursive `RestrictedSSSP` over a list of components `cs`, threading the updated
potential `φ` and aborting with `none` if any component contains a negative cycle
(`main.tex:354-357`). -/
private def runComponents {V : Type u} [DecidableEq V]
    (solveComp : (c : List V) → (hc : c.Nodup) → (φ : V → ℤ) → Option ({v : V // v ∈ c} → ℤ)) :
    (cs : List (List V)) → (hnd : ∀ c ∈ cs, c.Nodup) → (φ : V → ℤ) → Option (V → ℤ)
  | [], _, φ => some φ
  | c :: rest, hnd, φ =>
    match solveComp c (hnd c List.mem_cons_self) φ with
    | none => none
    | some φC =>
      let φ' : V → ℤ := fun v => if hv : v ∈ c then φC ⟨v, hv⟩ else φ v
      runComponents solveComp rest (fun c' hc' => hnd c' (List.mem_cons_of_mem c hc')) φ'

/-- **Algorithm 4 (`RestrictedSSSP`, `main.tex:346-363`, generalized with base-case predicate from
Section 3.1, `main.tex:420`)**:
1. Base case (`κ ≤ 2` or `extraBase vs.length κ`): invoke `LazyDijkstra(G, φ)`.
2. Call `Decompose(G, κ)` via `chooseBalls` to obtain cut `S` and topological SCCs `C_1, ..., C_ℓ`
   of `G \ S`.
3. Recurse on each `G[C_i]` with `κ_i = κ / 2` if `|C_i| ≥ (3/4)|G|` else `κ` (`l:progress`).
4. Call `FixDAGEdges(G \ S, C_1, ..., C_ℓ, φ)` to make all edges of `G \ S` non-negative.
5. Call `LazyDijkstra(G, φ)` to make all edges of `G` (including `S`) non-negative or detect a
   negative cycle (`l:lazy_dijkstra_call`). -/
def restrictedSSSP {V : Type u} [DecidableEq V]
    (chooseBalls : ∀ {W : Type u} [DecidableEq W],
      (W → List (W × ℤ)) → List W → ℕ → List (List W))
    (extraBase : ℕ → ℕ → Bool := fun _ _ => false)
    (adj : V → List (V × ℤ)) (vs : List V) (hvs : ∀ v, v ∈ vs)
    (φ : V → ℤ) (κ : ℕ) : Option (V → ℤ) :=
  if hbase : κ ≤ 2 ∨ extraBase vs.length κ = true then
    lazyDijkstra adj vs φ
  else
    let out := decomposeFromBalls adj vs (chooseBalls adj vs κ)
    let hcond : IsSCCCondensation (unweightedAdj (removeCutEdges adj out.inCut)) out.comps :=
      decomposeFromBalls_spec hvs (chooseBalls adj vs κ)
    let hκ : ¬ κ ≤ 2 := fun h => hbase (Or.inl h)
    let solveComp : (c : List V) → (hc : c.Nodup) → (φ : V → ℤ) → Option ({v : V // v ∈ c} → ℤ) :=
      fun c hc φcur =>
        let κ' := if 4 * c.length ≥ 3 * vs.length then κ / 2 else κ
        have _hterm : c.attach.length + κ' < vs.length + κ :=
          progress_measure_lt hκ hc (fun v _ => hvs v)
        restrictedSSSP chooseBalls extraBase
          (inducedSubgraph adj {v : V | v ∈ c}) c.attach (List.mem_attach c)
          (fun x => φcur x.1) κ'
    match runComponents solveComp out.comps
        (fun c hc => nodup_of_mem_flatten_nodup hcond.nodup_flatten hc) φ with
    | none => none
    | some φ₁ =>
      let adj' := removeCutEdges adj out.inCut
      let φ₂ := fixDAGEdges adj' vs out.comps φ₁
      lazyDijkstra adj vs φ₂
termination_by vs.length + κ
decreasing_by simpa [List.length_attach, κ'] using _hterm

/-- If an induced subgraph `G[C]` contains a negative cycle, then so does `G`. -/
theorem hasNegCycle_of_inducedSubgraph {adj : V → List (V × ℤ)} {C : Set V}
    [DecidablePred (· ∈ C)] (h : HasNegCycle (inducedSubgraph adj C)) :
    HasNegCycle adj := by
  obtain ⟨v, c, hc⟩ := hasNegCycle_iff.1 h
  refine hasNegCycle_iff.2 ⟨v.1, liftInducedWalk c, ?_⟩
  rwa [walkWeight_liftInducedWalk]

/-- Disjointness between head `c` and elements of `rest` from `nodup_flatten`. -/
private theorem disjoint_of_nodup_flatten {c : List V} {rest : List (List V)}
    (hnd : (c :: rest).flatten.Nodup) {c' : List V} (hc' : c' ∈ rest) {v : V}
    (hv : v ∈ c) : v ∉ c' := by
  rw [List.flatten_cons, List.nodup_append] at hnd
  intro hv'
  exact hnd.2.2 v hv v (List.mem_flatten.2 ⟨c', hc', hv'⟩) rfl

/-- Stage-1 invariant of `runComponents`: if every component solver returns a valid potential on
`G[C_i]` (and returns `none` iff `G[C_i]` has a negative cycle), then `runComponents` either
detects a negative cycle in `G` or produces a potential making all edges within every `C_i`
non-negative (`main.tex:354-357`). -/
private theorem runComponents_spec {V : Type u} [DecidableEq V]
    {adj : V → List (V × ℤ)}
    {solveComp : (c : List V) → (hc : c.Nodup) → (φ : V → ℤ) → Option ({v : V // v ∈ c} → ℤ)}
    (hsolve_none : ∀ c hc φ, solveComp c hc φ = none ↔
      HasNegCycle (inducedSubgraph adj {v : V | v ∈ c}))
    (hsolve_some : ∀ c hc φ φC, solveComp c hc φ = some φC →
      IsValidPotential (inducedSubgraph adj {v : V | v ∈ c}) φC) :
    ∀ (cs : List (List V)) (hflat : cs.flatten.Nodup) (φ : V → ℤ),
      (runComponents solveComp cs (fun _ hc => nodup_of_mem_flatten_nodup hflat hc) φ = none ↔
        ∃ c ∈ cs, HasNegCycle (inducedSubgraph adj {v : V | v ∈ c})) ∧
      (∀ φ₁, runComponents solveComp cs (fun _ hc => nodup_of_mem_flatten_nodup hflat hc) φ =
          some φ₁ →
        ∀ c ∈ cs, ∀ u v w, u ∈ c → v ∈ c → (v, w) ∈ adj u → 0 ≤ w + φ₁ u - φ₁ v)
  | [], _, φ => by
    simp [runComponents]
  | c :: rest, hflat, φ => by
    have hnd_c : c.Nodup := nodup_of_mem_flatten_nodup hflat List.mem_cons_self
    have hflat_rest : rest.flatten.Nodup := by
      rw [List.flatten_cons, List.nodup_append] at hflat
      exact hflat.2.1
    cases hres : solveComp c hnd_c φ with
    | none =>
      have hneg_c : HasNegCycle (inducedSubgraph adj {v : V | v ∈ c}) :=
        (hsolve_none c hnd_c φ).1 hres
      constructor
      · simp only [runComponents, hres, true_iff]
        exact ⟨c, List.mem_cons_self, hneg_c⟩
      · intro φ₁ h
        simp [runComponents, hres] at h
    | some φC =>
      have hval_c := hsolve_some c hnd_c φ φC hres
      have hnoneg_c : ¬ HasNegCycle (inducedSubgraph adj {v : V | v ∈ c}) := by
        intro hneg
        have hnone := (hsolve_none c hnd_c φ).2 hneg
        rw [hres] at hnone
        cases hnone
      let φ' : V → ℤ := fun v => if hv : v ∈ c then φC ⟨v, hv⟩ else φ v
      have ih := runComponents_spec hsolve_none hsolve_some rest hflat_rest φ'
      -- Running `runComponents` over `rest` does not modify values on `c` (disjointness).
      have hpres_c : ∀ (ds : List (List V)) (hds : ∀ d ∈ ds, d.Nodup) (ψ : V → ℤ) (ψ' : V → ℤ),
          (∀ d ∈ ds, ∀ v ∈ c, v ∉ d) →
          runComponents solveComp ds hds ψ = some ψ' → ∀ v ∈ c, ψ' v = ψ v := by
        intro ds
        induction ds with
        | nil =>
          intro _ ψ ψ' _ h v _
          simp only [runComponents, Option.some.injEq] at h
          rw [← h]
        | cons d ds' ihds =>
          intro hds ψ ψ' hdisj h v hv
          unfold runComponents at h
          cases hd : solveComp d (hds d List.mem_cons_self) ψ with
          | none => simp [hd] at h
          | some φD =>
            simp only [hd] at h
            have hstep := ihds (fun d' hd' => hds d' (List.mem_cons_of_mem d hd'))
              (fun x => if hx : x ∈ d then φD ⟨x, hx⟩ else ψ x) ψ'
              (fun d' hd' x hx => hdisj d' (List.mem_cons_of_mem d hd') x hx) h v hv
            have hv_not_d : v ∉ d := hdisj d List.mem_cons_self v hv
            simpa [hv_not_d] using hstep
      constructor
      · simp only [runComponents, hres]
        rw [ih.1]
        constructor
        · rintro ⟨d, hd, hneg⟩
          exact ⟨d, List.mem_cons_of_mem c hd, hneg⟩
        · rintro ⟨d, hd, hneg⟩
          rcases List.mem_cons.1 hd with rfl | hd'
          · exact absurd hneg hnoneg_c
          · exact ⟨d, hd', hneg⟩
      · intro φ₁ h d hd u v w hu hv huv
        simp only [runComponents, hres] at h
        rcases List.mem_cons.1 hd with rfl | hd'
        · have hu_eq := hpres_c rest _ φ' φ₁
            (fun d' hd' x hx => disjoint_of_nodup_flatten hflat hd' hx) h u hu
          have hv_eq := hpres_c rest _ φ' φ₁
            (fun d' hd' x hx => disjoint_of_nodup_flatten hflat hd' hx) h v hv
          rw [hu_eq, hv_eq]
          simp only [φ', hu, hv, ↓reduceDIte]
          exact isValidPotential_iff.1 hval_c ⟨u, hu⟩ ⟨v, hv⟩ w
            (mem_inducedSubgraph_iff.2 huv)
        · exact ih.2 φ₁ h d hd' u v w hu hv huv

/-- **Main correctness & negative-cycle detection theorem for Algorithm 4 (`RestrictedSSSP`,
`main.tex:241-243, 346-363`)**: for any ball-selection strategy and optional base-case threshold,
`restrictedSSSP` terminates and:
1. returns `none` iff `G` contains a negative cycle;
2. whenever it returns `some φ'`, `φ'` is a valid potential for `G` equal to the exact
   implicit-source shortest-path distances — even when `G` is not restricted (`main.tex:241`). -/
theorem restrictedSSSP_spec_full {V : Type u} [DecidableEq V]
    (chooseBalls : ∀ {W : Type u} [DecidableEq W],
      (W → List (W × ℤ)) → List W → ℕ → List (List W))
    (extraBase : ℕ → ℕ → Bool := fun _ _ => false)
    (adj : V → List (V × ℤ)) (vs : List V) (hvs : ∀ v, v ∈ vs)
    (φ : V → ℤ) (κ : ℕ) :
    (restrictedSSSP chooseBalls extraBase adj vs hvs φ κ = none ↔ HasNegCycle adj) ∧
    (∀ φ', restrictedSSSP chooseBalls extraBase adj vs hvs φ κ = some φ' →
      IsValidPotential adj φ' ∧
        ∀ v : V, IsShortestDist (superSourceAdj adj vs) none (some v) (φ' v : WithTop ℤ)) := by
  rw [restrictedSSSP]
  split_ifs with hbase
  · exact ⟨lazyDijkstra_eq_none_iff hvs φ, fun φ' h => lazyDijkstra_spec hvs h⟩
  · set out := decomposeFromBalls adj vs (chooseBalls adj vs κ)
    have hcond : IsSCCCondensation (unweightedAdj (removeCutEdges adj out.inCut)) out.comps :=
      decomposeFromBalls_spec hvs (chooseBalls adj vs κ)
    have hκ : ¬ κ ≤ 2 := fun h => hbase (Or.inl h)
    let solveComp : (c : List V) → (hc : c.Nodup) → (φ : V → ℤ) → Option ({v : V // v ∈ c} → ℤ) :=
      fun c hc φcur =>
        let κ' := if 4 * c.length ≥ 3 * vs.length then κ / 2 else κ
        restrictedSSSP chooseBalls extraBase
          (inducedSubgraph adj {v : V | v ∈ c}) c.attach (List.mem_attach c)
          (fun x => φcur x.1) κ'
    have hsolve_none : ∀ c hc φcur, solveComp c hc φcur = none ↔
        HasNegCycle (inducedSubgraph adj {v : V | v ∈ c}) := fun c hc φcur => by
      have _hterm : c.attach.length + (if 4 * c.length ≥ 3 * vs.length then κ / 2 else κ) <
          vs.length + κ := progress_measure_lt hκ hc (fun v _ => hvs v)
      exact (restrictedSSSP_spec_full chooseBalls extraBase
        (inducedSubgraph adj {v : V | v ∈ c}) c.attach (List.mem_attach c)
        (fun x => φcur x.1) (if 4 * c.length ≥ 3 * vs.length then κ / 2 else κ)).1
    have hsolve_some : ∀ c hc φcur φC, solveComp c hc φcur = some φC →
        IsValidPotential (inducedSubgraph adj {v : V | v ∈ c}) φC := fun c hc φcur φC h => by
      have _hterm : c.attach.length + (if 4 * c.length ≥ 3 * vs.length then κ / 2 else κ) <
          vs.length + κ := progress_measure_lt hκ hc (fun v _ => hvs v)
      exact ((restrictedSSSP_spec_full chooseBalls extraBase
        (inducedSubgraph adj {v : V | v ∈ c}) c.attach (List.mem_attach c)
        (fun x => φcur x.1) (if 4 * c.length ≥ 3 * vs.length then κ / 2 else κ)).2 φC h).1
    have hrun := runComponents_spec hsolve_none hsolve_some out.comps hcond.nodup_flatten φ
    cases hrc : runComponents solveComp out.comps
        (fun _ hc => nodup_of_mem_flatten_nodup hcond.nodup_flatten hc) φ with
    | none =>
      obtain ⟨c, _, hneg_c⟩ := hrun.1.1 hrc
      have hneg : HasNegCycle adj := hasNegCycle_of_inducedSubgraph hneg_c
      have hrc' : runComponents
          (fun c hc φcur =>
            let κ' := if 4 * c.length ≥ 3 * vs.length then κ / 2 else κ
            restrictedSSSP chooseBalls extraBase
              (inducedSubgraph adj {v : V | v ∈ c}) c.attach (List.mem_attach c)
              (fun x => φcur x.1) κ')
          out.comps (fun _ hc => nodup_of_mem_flatten_nodup hcond.nodup_flatten hc) φ = none :=
        hrc
      change ((match runComponents _ out.comps _ φ with
        | none => none
        | some φ₁ => lazyDijkstra adj vs
            (fixDAGEdges (removeCutEdges adj out.inCut) vs out.comps φ₁)) = none ↔ _) ∧
        (∀ φ', (match runComponents _ out.comps _ φ with
        | none => none
        | some φ₁ => lazyDijkstra adj vs
            (fixDAGEdges (removeCutEdges adj out.inCut) vs out.comps φ₁)) = some φ' → _)
      rw [hrc']
      exact ⟨by simp [hneg], fun φ' h => by cases h⟩
    | some φ₁ =>
      have hrc' : runComponents
          (fun c hc φcur =>
            let κ' := if 4 * c.length ≥ 3 * vs.length then κ / 2 else κ
            restrictedSSSP chooseBalls extraBase
              (inducedSubgraph adj {v : V | v ∈ c}) c.attach (List.mem_attach c)
              (fun x => φcur x.1) κ')
          out.comps (fun _ hc => nodup_of_mem_flatten_nodup hcond.nodup_flatten hc) φ = some φ₁ :=
        hrc
      change ((match runComponents _ out.comps _ φ with
        | none => none
        | some φ₁ => lazyDijkstra adj vs
            (fixDAGEdges (removeCutEdges adj out.inCut) vs out.comps φ₁)) = none ↔ _) ∧
        (∀ φ', (match runComponents _ out.comps _ φ with
        | none => none
        | some φ₁ => lazyDijkstra adj vs
            (fixDAGEdges (removeCutEdges adj out.inCut) vs out.comps φ₁)) = some φ' → _)
      rw [hrc']
      exact ⟨lazyDijkstra_eq_none_iff hvs _, fun φ' h => lazyDijkstra_spec hvs h⟩
termination_by vs.length + κ
decreasing_by all_goals simpa [List.length_attach] using _hterm

/-- Stage-2 invariant of Algorithm 4 (`main.tex:358`): after recursively obtaining valid
potentials on every SCC `C_i` of `G \ S`, `FixDAGEdges` yields a valid potential on all of
`G \ S`. -/
theorem fixDAGEdges_after_recursive_sccs [DecidableEq V] {adj : V → List (V × ℤ)}
    {vs : List V} (hvs : ∀ v, v ∈ vs) (inCut : V → V → ℤ → Bool) {comps : List (List V)}
    (hcond : IsSCCCondensation (unweightedAdj (removeCutEdges adj inCut)) comps) {φ₁ : V → ℤ}
    (hintra : ∀ c ∈ comps, ∀ u v w, u ∈ c → v ∈ c → (v, w) ∈ adj u → 0 ≤ w + φ₁ u - φ₁ v) :
    IsValidPotential (removeCutEdges adj inCut)
      (fixDAGEdges (removeCutEdges adj inCut) vs comps φ₁) := by
  refine fixDAGEdges_isValidPotential hvs hcond fun u v w huv hsc => ?_
  obtain ⟨c, hc, hu, hv⟩ := (hcond.same_comp_iff u v).2 hsc
  exact hintra c hc u v w hu hv (mem_removeCutEdges_iff.1 huv).1

/-- `restrictedSSSP` returns `none` iff `G` contains a negative cycle (`main.tex:243`). -/
theorem restrictedSSSP_eq_none_iff {V : Type u} [DecidableEq V]
    (chooseBalls : ∀ {W : Type u} [DecidableEq W],
      (W → List (W × ℤ)) → List W → ℕ → List (List W))
    (extraBase : ℕ → ℕ → Bool := fun _ _ => false)
    (adj : V → List (V × ℤ)) (vs : List V) (hvs : ∀ v, v ∈ vs)
    (φ : V → ℤ) (κ : ℕ) :
    restrictedSSSP chooseBalls extraBase adj vs hvs φ κ = none ↔ HasNegCycle adj :=
  (restrictedSSSP_spec_full chooseBalls extraBase adj vs hvs φ κ).1

/-- Whenever `restrictedSSSP` returns `some φ'`, `φ'` is a valid potential for `G` equal to the
exact implicit-source shortest-path distances (`main.tex:241, 346-363`). -/
theorem restrictedSSSP_spec {V : Type u} [DecidableEq V]
    (chooseBalls : ∀ {W : Type u} [DecidableEq W],
      (W → List (W × ℤ)) → List W → ℕ → List (List W))
    (extraBase : ℕ → ℕ → Bool := fun _ _ => false)
    (adj : V → List (V × ℤ)) (vs : List V) (hvs : ∀ v, v ∈ vs)
    (φ : V → ℤ) (κ : ℕ) {φ' : V → ℤ}
    (h : restrictedSSSP chooseBalls extraBase adj vs hvs φ κ = some φ') :
    IsValidPotential adj φ' ∧
      ∀ v : V, IsShortestDist (superSourceAdj adj vs) none (some v) (φ' v : WithTop ℤ) :=
  (restrictedSSSP_spec_full chooseBalls extraBase adj vs hvs φ κ).2 φ' h

end Papers.arxiv_2502_11999
