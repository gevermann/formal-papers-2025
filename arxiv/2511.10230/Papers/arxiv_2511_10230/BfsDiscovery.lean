module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samuel Humeau, Mamadou Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny,
"Testing H-freeness on sparse graphs, the case of bounded expansion", arXiv:2511.10230 (v1),
https://arxiv.org/abs/2511.10230. Original paper copyright (c) 2025 Samuel Humeau, Mamadou
Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_10230.Defs
public import Papers.arxiv_2511_10230.BfsModel
public import Papers.arxiv_2511_10230.UniformLayering
public import Papers.arxiv_2511_10230.ParallelParts

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BFS Discovery Probabilities for Inner Vertices, Sources, and Parallel Parts

Formalizes Section 4.3 (Lemmas 4.12, 4.13, and 4.14) of Humeau, Kanté, Mock, Picavet, and Vigny,
*"Testing $H$-freeness on sparse graphs, the case of bounded expansion"* (`arXiv:2511.10230v1`,
`4-td-algorithm.tex`, lines 337–403), together with explicit
counterexamples to the two Section 4.3 proof/step-index slips (Lemma 4.15 is formalized downstream
in `ComponentDiscovery.lean`).

## Main declarations

* `Papers.arxiv_2511_10230.BfsState.visitedVertices`: union of seen and current vertices in a
  BFS state, with initial and transition API lemmas.
* `Papers.arxiv_2511_10230.neighborhoodDiscoveryProb`, `bfsStateProb_one_neighborhood_ge`,
  `bfsStateProb_add_one_neighborhood_ge`: constant-probability full neighborhood discovery from an
  inner-vertex image.
* `Papers.arxiv_2511_10230.sourceDiscoveryProb`, `bfsStateProb_one_source_to_part_ge`,
  `bfsStateProb_add_one_source_to_part_ge`, `counterexample_lemma413_proof_formula`:
  source-to-part discovery probability and $P_3$ counterexample to the literal proof formula.
* `Papers.arxiv_2511_10230.partDiscoveryProb`, `bfsStateProb_part_ge`,
  `bfsStateProb_add_part_ge`, `counterexample_lemma414_step_count`: full parallel-part and
  adjacent-source discovery in `|F|` BFS steps, plus $P_5$ step-count counterexample.

## Source correspondence

* Lemma 4.12 (`\label{lem:proba_neighborhood}`, `4-td-algorithm.tex:337-354`) ↔
  `neighborhoodDiscoveryProb`, `bfsStateProb_one_neighborhood_ge`,
  `bfsStateProb_add_one_neighborhood_ge`.
* Lemma 4.13 (`\label{lem:proba_sources}`, `4-td-algorithm.tex:356-383`) ↔
  `sourceDiscoveryProb`, `bfsStateProb_one_source_to_part_ge`,
  `bfsStateProb_add_one_source_to_part_ge`.
* Lemma 4.14 (`\label{lem:proba_parts1}`, `4-td-algorithm.tex:385-403`) ↔
  `partDiscoveryProb`, `bfsStateProb_part_ge`, `bfsStateProb_add_part_ge`.

## Formalization Notes

* **Factorial typo in Lemma 4.12 proof (`4-td-algorithm.tex:353`)**: the paper writes
  `!(\Delta_H - 1)/\Delta_H^{\Delta_H - 1}` instead of `(\Delta_H - 1)!/\Delta_H^{\Delta_H - 1}`.
* **Complement missing in Lemma 4.13 proof (`4-td-algorithm.tex:382`)**: the proof writes
  `1 - (m_F/\deg^H(u))^{\Delta_H}` instead of `1 - (1 - m_F/\deg^H(s))^{\Delta_H}`.
  `counterexample_lemma413_proof_formula` shows on $P_3$ that the literal expression evaluates to
  `0` whereas the true 1-step discovery probability is `1`.
* **Off-by-one step count in Lemma 4.14 (`4-td-algorithm.tex:394-398`)**: the literal claim
  requires `t > |F|`, `n ≤ t - (|F| - 1)`, and asserts that `h(F)` and its adjacent sources are
  discovered at step `n + |F| - 1`. When `|F| = 1`, `n + |F| - 1 = n` gives zero time for the
  single vertex in `F` to query its adjacent sources (`counterexample_lemma414_step_count` on
  $P_5$). Requiring `n + |F| ≤ t` reaches `h(F)` and all adjacent sources at step `n + |F|`.
-/

public section

namespace Papers.arxiv_2511_10230

open SimpleGraph
open scoped Finset

variable {W V : Type*}

/-! ### 1. Visited Vertices and General BFS Transition Helpers -/

section VisitedAndHelpers

variable [DecidableEq V]

/-- The finset of all vertices visited so far in a BFS state (both already processed and in the
current frontier). -/
def BfsState.visitedVertices (st : BfsState V) : Finset V := st.seenVertices ∪ st.currentVertices

theorem BfsState.visitedVertices_def (st : BfsState V) :
    st.visitedVertices = st.seenVertices ∪ st.currentVertices := by
  unfold BfsState.visitedVertices; rfl
@[simp] theorem BfsState.mem_visitedVertices {st : BfsState V} {v : V} :
    v ∈ st.visitedVertices ↔ v ∈ st.seenVertices ∨ v ∈ st.currentVertices := by
  rw [BfsState.visitedVertices_def, Finset.mem_union]
theorem BfsState.currentVertices_subset_visitedVertices (st : BfsState V) :
    st.currentVertices ⊆ st.visitedVertices :=
  BfsState.visitedVertices_def st ▸ Finset.subset_union_right
theorem BfsState.seenVertices_subset_visitedVertices (st : BfsState V) :
    st.seenVertices ⊆ st.visitedVertices :=
  BfsState.visitedVertices_def st ▸ Finset.subset_union_left
@[simp] theorem bfsInitState_visitedVertices (v : V) :
    (bfsInitState v).visitedVertices = {v} := by simp [BfsState.visitedVertices_def]
theorem bfsNextState_seenVertices_eq_visitedVertices (d : ℕ) (st : BfsState V)
    (q : st.currentVertices → Fin d → Option V) :
    (bfsNextState d st q).seenVertices = st.visitedVertices := by
  rw [bfsNextState_seenVertices, BfsState.visitedVertices_def]
@[simp] theorem bfsNextState_visitedVertices (d : ℕ) (st : BfsState V)
    (q : st.currentVertices → Fin d → Option V) :
    (bfsNextState d st q).visitedVertices = st.visitedVertices ∪ bfsQueriedNeighbors d st q := by
  rw [BfsState.visitedVertices_def, bfsNextState_seenVertices, bfsNextState_currentVertices,
    Finset.union_sdiff_self_eq_union, BfsState.visitedVertices_def]
theorem visitedVertices_subset_bfsNextState (d : ℕ) (st : BfsState V)
    (q : st.currentVertices → Fin d → Option V) :
    st.visitedVertices ⊆ (bfsNextState d st q).visitedVertices :=
  (bfsNextState_visitedVertices d st q).symm ▸ Finset.subset_union_left
theorem disjoint_seenVertices_currentVertices_bfsNextState (d : ℕ) (st : BfsState V)
    (q : st.currentVertices → Fin d → Option V) :
    Disjoint (bfsNextState d st q).seenVertices (bfsNextState d st q).currentVertices :=
  Finset.disjoint_left.mpr fun _ hv hmem ↦ (Finset.mem_sdiff.mp
    (bfsNextState_currentVertices d st q ▸ hmem)).2 (bfsNextState_seenVertices d st q ▸ hv)
theorem mem_currentVertices_bfsNextState_of_not_mem {d : ℕ} {st : BfsState V}
    {q : st.currentVertices → Fin d → Option V} {v : V}
    (hvis : v ∈ (bfsNextState d st q).visitedVertices) (hnvis : v ∉ st.visitedVertices) :
    v ∈ (bfsNextState d st q).currentVertices := by
  rw [bfsNextState_visitedVertices, Finset.mem_union] at hvis
  rw [bfsNextState_currentVertices, Finset.mem_sdiff, ← BfsState.visitedVertices_def]
  exact ⟨hvis.resolve_left hnvis, hnvis⟩

theorem bfsStateProb_eq_one_of_bfsNextState_mono [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t d : ℕ) (st : BfsState V) {E : BfsState V → Prop} (h0 : E st)
    (hstep : ∀ (s : BfsState V) (q : s.currentVertices → Fin d → Option V),
      E s → E (bfsNextState d s q)) : bfsStateProb G t d st E = 1 := by
  induction t generalizing st with
  | zero => classical simp [bfsStateProb_zero, h0]
  | succ t ih =>
    rw [bfsStateProb_succ, Finset.sum_congr rfl fun q _ ↦ ih _ (hstep st q h0)]
    simp [(card_validLayerQueries_pos G st.currentVertices d).ne']

theorem bfsStateProb_le_bfsStateProb_add_of_bfsNextState_mono [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t₁ t₂ d : ℕ) (st : BfsState V) {E : BfsState V → Prop}
    (hstep : ∀ (s : BfsState V) (q : s.currentVertices → Fin d → Option V),
      E s → E (bfsNextState d s q)) :
    bfsStateProb G t₁ d st E ≤ bfsStateProb G (t₁ + t₂) d st E := by
  simpa only [mul_one] using bfsStateProb_mul_le_bfsStateProb_add G t₁ t₂ d st (p₂ := 1)
    fun s hs ↦ (bfsStateProb_eq_one_of_bfsNextState_mono G t₂ d s hs hstep).ge

/-- A full tuple box of `d` valid neighbor queries at `v` has ratio `1` to `|S_v|^d`. -/
theorem card_piFinset_div_pow [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (d : ℕ) : ((Fintype.piFinset (fun _ : Fin d ↦ validNeighborQueries G v)).card : ℝ) /
      ((validNeighborQueries G v).card : ℝ) ^ d = 1 := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
  exact div_self (pow_pos (Nat.cast_pos.mpr (card_validNeighborQueries_pos G v)) d).ne'

/-- Lower bound on the fraction of valid layer queries lying in a product of per-vertex good
query finsets. -/
theorem layerQueries_piFinset_prob_ge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cur : Finset V) (d : ℕ) (good : cur → Finset (Fin d → Option V))
    (hsub : ∀ x : cur, good x ⊆ Fintype.piFinset (fun _ : Fin d ↦ validNeighborQueries G x.1))
    (p : cur → ℝ) (hp0 : ∀ x : cur, 0 ≤ p x)
    (hp : ∀ x : cur, p x ≤ ((good x).card : ℝ) / ((validNeighborQueries G x.1).card : ℝ) ^ d) :
    Fintype.piFinset good ⊆ validLayerQueries G cur d ∧ (∏ x : cur, p x) ≤
      ((Fintype.piFinset good).card : ℝ) / ((validLayerQueries G cur d).card : ℝ) := by
  refine ⟨fun q hq ↦ mem_validLayerQueries_iff.mpr fun x j ↦
    Fintype.mem_piFinset.mp (hsub x (Fintype.mem_piFinset.mp hq x)) j, ?_⟩
  rw [Fintype.card_piFinset, card_validLayerQueries, Nat.cast_prod, Nat.cast_prod]
  simp only [Nat.cast_pow]; rw [← Finset.prod_div_distrib]
  exact Finset.prod_le_prod₀ (fun x _ ↦ hp0 x) (fun x _ ↦ hp x)

private theorem singleVertex_layerQueries_prob_ge [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cur : Finset V) (d : ℕ) (v₀ : cur) (good₀ : Finset (Fin d → Option V))
    (hsub : good₀ ⊆ Fintype.piFinset (fun _ : Fin d ↦ validNeighborQueries G v₀.1)) :
    let Q := Fintype.piFinset (fun x : cur ↦
      if x = v₀ then good₀ else Fintype.piFinset (fun _ : Fin d ↦ validNeighborQueries G x.1))
    Q ⊆ validLayerQueries G cur d ∧ (good₀.card : ℝ) /
      ((validNeighborQueries G v₀.1).card : ℝ) ^ d ≤ (Q.card : ℝ) /
        ((validLayerQueries G cur d).card : ℝ) := by
  classical
  let g : cur → Finset (Fin d → Option V) := fun x ↦
    if x = v₀ then good₀ else Fintype.piFinset (fun _ : Fin d ↦ validNeighborQueries G x.1)
  let p : cur → ℝ := fun x ↦
    if x = v₀ then (good₀.card : ℝ) / ((validNeighborQueries G v₀.1).card : ℝ) ^ d else 1
  obtain ⟨hQsub, hprod⟩ := layerQueries_piFinset_prob_ge G cur d g
    (fun x ↦ by dsimp [g]; split_ifs with hx <;> [exact hx ▸ hsub; exact Finset.Subset.rfl])
    p (fun x ↦ by dsimp [p]; split_ifs <;> positivity) fun x ↦ by
      dsimp [p, g]; split_ifs with hx <;> [rw [hx]; exact (card_piFinset_div_pow G x.1 d).ge]
  exact ⟨hQsub, (by simp [p] : (∏ x : cur, p x) =
    (good₀.card : ℝ) / ((validNeighborQueries G v₀.1).card : ℝ) ^ d) ▸ hprod⟩

end VisitedAndHelpers

/-! ### 2. Neighborhood Discovery at Inner Vertices -/

section NeighborhoodDiscovery

/-- Constant probability lower bound for discovering the entire neighborhood of an inner vertex in
one BFS layer of breadth `d`: `(d - 1)! / d ^ (d - 1)`. -/
noncomputable def neighborhoodDiscoveryProb (d : ℕ) : ℝ :=
  ((d - 1).factorial : ℝ) / ((d : ℝ) ^ (d - 1))
theorem neighborhoodDiscoveryProb_def (d : ℕ) :
    neighborhoodDiscoveryProb d = ((d - 1).factorial : ℝ) / ((d : ℝ) ^ (d - 1)) := by
  unfold neighborhoodDiscoveryProb; rfl
theorem neighborhoodDiscoveryProb_pos {d : ℕ} (hd : 0 < d) : 0 < neighborhoodDiscoveryProb d := by
  rw [neighborhoodDiscoveryProb_def]; positivity
theorem neighborhoodDiscoveryProb_nonneg (d : ℕ) : 0 ≤ neighborhoodDiscoveryProb d := by
  rw [neighborhoodDiscoveryProb_def]; positivity
private theorem factorial_le_pow (m : ℕ) : m.factorial ≤ (m + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.le_succ _) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ _) m))
theorem neighborhoodDiscoveryProb_le_one (d : ℕ) : neighborhoodDiscoveryProb d ≤ 1 := by
  rw [neighborhoodDiscoveryProb_def]; rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [div_le_one (pow_pos (Nat.cast_pos.mpr hd) _)]
    exact_mod_cast (by simpa [Nat.sub_add_cancel hd] using factorial_le_pow (d - 1))
theorem one_div_pow_le_neighborhoodDiscoveryProb {d : ℕ} (hd : 0 < d) :
    1 / ((d : ℝ) ^ d) ≤ neighborhoodDiscoveryProb d := by
  rw [neighborhoodDiscoveryProb_def]; have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [div_le_div_iff₀ (pow_pos hd_pos d) (pow_pos hd_pos (d - 1)), one_mul]
  exact (by exact_mod_cast Nat.pow_le_pow_right hd (Nat.sub_le d 1) :
    (d : ℝ) ^ (d - 1) ≤ (d : ℝ) ^ d).trans (le_mul_of_one_le_left (pow_nonneg hd_pos.le d)
      (by exact_mod_cast Nat.factorial_pos (d - 1)))
private theorem neighborhoodDiscoveryProb_antitone {k d : ℕ} (hk : 0 < k) (hkd : k ≤ d) :
    neighborhoodDiscoveryProb d ≤ neighborhoodDiscoveryProb k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkd; induction r with
  | zero => simp
  | succ r ih =>
    have hkr : 0 < k + r := by omega
    refine (?_ : neighborhoodDiscoveryProb (k + (r + 1)) ≤
      neighborhoodDiscoveryProb (k + r)).trans (ih (Nat.le_add_right k r))
    rw [neighborhoodDiscoveryProb_def, neighborhoodDiscoveryProb_def,
      div_le_div_iff₀ (pow_pos (by positivity) _) (pow_pos (Nat.cast_pos.mpr hkr) _)]
    exact_mod_cast calc
      (k + (r + 1) - 1).factorial * (k + r) ^ (k + r - 1)
        = (k + r - 1).factorial * (k + r) ^ (k + r) := by
          rw [show k + (r + 1) - 1 = k + r by omega, ← Nat.mul_factorial_pred hkr.ne',
            mul_assoc, mul_left_comm (k + r), ← pow_succ', Nat.sub_add_cancel hkr]
      _ ≤ (k + r - 1).factorial * (k + (r + 1)) ^ (k + r) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
private theorem card_surjective_fin_maps_ge {α : Type*} {S : Finset α}
    {k d : ℕ} (hkd : k ≤ d) (hcard : S.card = k)
    [DecidablePred (fun f : Fin d → α ↦ ∀ y ∈ S, ∃ j : Fin d, f j = y)] :
    k.factorial * k ^ (d - k) ≤ ((Fintype.piFinset (fun _ : Fin d ↦ S)).filter
      (fun f : Fin d → α ↦ ∀ y ∈ S, ∃ j : Fin d, f j = y)).card := by
  classical
  let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let Φ : Equiv.Perm (Fin k) × (Fin (d - k) → Fin k) → (Fin d → α) := fun p j ↦
    if hj : (j : ℕ) < k then (eS (p.1 ⟨j, hj⟩)).1 else (eS (p.2 ⟨(j : ℕ) - k, by omega⟩)).1
  have hΦ_inj : Function.Injective Φ := fun ⟨π₁, τ₁⟩ ⟨π₂, τ₂⟩ heq ↦ Prod.ext
    (Equiv.ext fun i ↦ Fin.ext <| congrArg Fin.val <| eS.injective <| Subtype.ext <| by
      simpa [Φ, i.isLt] using congrFun heq (Fin.castLE hkd i))
    (funext fun r ↦ Fin.ext <| congrArg Fin.val <| eS.injective <| Subtype.ext <| by
      have h1 := congrFun heq ⟨k + r, by omega⟩
      simp only [Φ, show ¬ (k + (r : ℕ) < k) by omega, ↓reduceDIte] at h1
      rwa [show (⟨k + (r : ℕ) - k, by omega⟩ : Fin (d - k)) = r from
        Fin.ext (Nat.add_sub_cancel_left k r)] at h1)
  rw [← show (Finset.univ : Finset (Equiv.Perm (Fin k) × (Fin (d - k) → Fin k))).card =
      k.factorial * k ^ (d - k) by simp [Fintype.card_perm]]
  refine Finset.card_le_card_of_injOn Φ (fun p _ ↦ ?_) (fun _ _ _ _ h ↦ hΦ_inj h)
  rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset]
  exact ⟨fun j ↦ by dsimp only [Φ]; split_ifs <;> exact (eS _).2,
    fun y hy ↦ ⟨Fin.castLE hkd (p.1.symm (eS.symm ⟨y, hy⟩)), by simp [Φ]⟩⟩
/-- Fraction of `Δ(H)`-tuples of neighbor queries at an inner vertex image `h u` hitting every
`H`-neighbor of `u` is at least `neighborhoodDiscoveryProb H.maxDegree`. -/
theorem innerVertex_goodNeighborQueries_ge [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (U : UniformlyLayeredEmbedding ℋ)
    (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W] (hord : U.IsCompatibleOrder)
    {u : W} (hu : IsInnerVertex H u) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ) :
    let d := H.maxDegree; let S₀ := validNeighborQueries (copyUnionGraph ℋ) (h u)
    let good₀ := (Fintype.piFinset (fun _ : Fin d ↦ S₀)).filter
      (fun f ↦ ∀ w ∈ H.neighborFinset u, ∃ j : Fin d, f j = some (h w))
    neighborhoodDiscoveryProb d ≤ (good₀.card : ℝ) / ((S₀.card : ℝ) ^ d) := by
  intro d S₀ good₀
  have hk_pos : 0 < H.degree u := by
    obtain ⟨a, _, hadj⟩ := (isInnerVertex_iff H).mp hu
    exact (H.degree_pos_iff_exists_adj u).mpr ⟨a, hadj.symm⟩
  have hkd : H.degree u ≤ d := H.degree_le_maxDegree u
  have hdegG : (copyUnionGraph ℋ).degree (h u) = H.degree u :=
    U.degree_copyUnionGraph_of_isInnerVertex hdisj hord hu hh
  have hS₀card : S₀.card = H.degree u :=
    hdegG ▸ card_validNeighborQueries_of_degree_pos (hdegG ▸ hk_pos)
  have hgood_eq : good₀ = (Fintype.piFinset (fun _ : Fin d ↦ S₀)).filter
      (fun f ↦ ∀ y ∈ S₀, ∃ j : Fin d, f j = y) := by
    ext f; simp only [good₀, Finset.mem_filter, Fintype.mem_piFinset, and_congr_right_iff]
    intro _; rw [show S₀ = ((H.neighborFinset u).image h).image Option.some from by
      dsimp only [S₀]; rw [validNeighborQueries_of_degree_pos (hdegG ▸ hk_pos),
        U.neighborFinset_copyUnionGraph_of_isInnerVertex hdisj hord hu hh]]
    exact ⟨fun hf y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact hf w hw,
      fun hf w hw ↦ hf _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hw))⟩
  have hcard_ge := hgood_eq ▸ card_surjective_fin_maps_ge hkd hS₀card
  have hk_posR : (0 : ℝ) < H.degree u := Nat.cast_pos.mpr hk_pos
  have heq : ((H.degree u).factorial * (H.degree u) ^ (d - H.degree u) : ℝ) /
      ((H.degree u : ℝ) ^ d) = neighborhoodDiscoveryProb (H.degree u) := by
    rw [neighborhoodDiscoveryProb_def, show ((H.degree u).factorial : ℝ) =
        (H.degree u : ℝ) * ((H.degree u - 1).factorial : ℝ) from by
          exact_mod_cast (Nat.mul_factorial_pred hk_pos.ne').symm,
      show (H.degree u : ℝ) ^ d = (H.degree u : ℝ) * (H.degree u : ℝ) ^ (H.degree u - 1) *
        (H.degree u : ℝ) ^ (d - H.degree u) from by
          rw [← pow_succ', Nat.sub_add_cancel hk_pos, ← pow_add, Nat.add_sub_cancel' hkd]]
    field_simp [hk_posR.ne', (pow_pos hk_posR _).ne']
  exact (neighborhoodDiscoveryProb_antitone hk_pos hkd).trans <| by
    rw [← heq, hS₀card]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_ge) (by positivity)
/-- **Neighborhood discovery in 1 BFS layer**: starting from any BFS state whose current frontier
contains `h u` for an inner vertex `u` of `H`, one step of `RandomBoundedBFS` on `G[ℋ]` with
breadth `Δ(H)` discovers all `H`-edges incident to `u` and all `H`-neighbors of `u` with
probability at least `(Δ(H) - 1)! / Δ(H)^(Δ(H) - 1)`. -/
theorem bfsStateProb_one_neighborhood_ge [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (U : UniformlyLayeredEmbedding ℋ)
    (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W] (hord : U.IsCompatibleOrder)
    {u : W} (hu : IsInnerVertex H u) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ)
    {st : BfsState V} (hcur : h u ∈ st.currentVertices) :
    neighborhoodDiscoveryProb H.maxDegree ≤
      bfsStateProb (copyUnionGraph ℋ) 1 H.maxDegree st
        (fun st' ↦ ∀ w ∈ H.neighborFinset u,
          s(h u, h w) ∈ st'.finalEdges ∧ h w ∈ st'.visitedVertices) := by
  let d := H.maxDegree; let v₀ : st.currentVertices := ⟨h u, hcur⟩
  obtain ⟨hQsub, hQratio⟩ := singleVertex_layerQueries_prob_ge (copyUnionGraph ℋ)
    st.currentVertices d v₀ ((Fintype.piFinset (fun _ : Fin d ↦
      validNeighborQueries (copyUnionGraph ℋ) (h u))).filter
        (fun f ↦ ∀ w ∈ H.neighborFinset u, ∃ j : Fin d, f j = some (h w)))
    (Finset.filter_subset _ _)
  have hbound := le_bfsStateProb_succ_of_subset (copyUnionGraph ℋ) 0 d st
    (fun st' ↦ ∀ w ∈ H.neighborFinset u,
      s(h u, h w) ∈ st'.finalEdges ∧ h w ∈ st'.visitedVertices) _ hQsub (p := 1) fun q hq ↦ by
      have hqv₀ := Fintype.mem_piFinset.mp hq v₀
      simp only [↓reduceIte, Finset.mem_filter] at hqv₀
      have hev : ∀ w ∈ H.neighborFinset u, s(h u, h w) ∈ (bfsNextState d st q).finalEdges ∧
          h w ∈ (bfsNextState d st q).visitedVertices := fun w hw ↦ by
        obtain ⟨j, hj⟩ := hqv₀.2 w hw
        exact ⟨bfsNextState_finalEdges d st q ▸ Finset.mem_union_right _
            (mem_bfsQueriedEdges_iff.mpr ⟨v₀, j, h w, hj, rfl⟩),
          bfsNextState_visitedVertices d st q ▸ Finset.mem_union_right _
            (mem_bfsQueriedNeighbors_iff.mpr ⟨v₀, j, hj⟩)⟩
      classical
      rw [bfsStateProb_zero, ite_eq_left_iff.mpr fun hneg ↦ False.elim (hneg hev)]
  rw [mul_one] at hbound
  exact (innerVertex_goodNeighborQueries_ge U hdisj hord hu hh).trans (hQratio.trans hbound)
/-- **Neighborhood discovery in `rem + 1` BFS layers**: chaining the 1-step lower bound forward
when `n + (rem + 1) = t`. -/
theorem bfsStateProb_add_one_neighborhood_ge [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (U : UniformlyLayeredEmbedding ℋ)
    (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W] (hord : U.IsCompatibleOrder)
    {u : W} (hu : IsInnerVertex H u) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ)
    {st : BfsState V} (hcur : h u ∈ st.currentVertices) (rem : ℕ) :
    neighborhoodDiscoveryProb H.maxDegree ≤
      bfsStateProb (copyUnionGraph ℋ) (rem + 1) H.maxDegree st
        (fun st' ↦ ∀ w ∈ H.neighborFinset u,
          s(h u, h w) ∈ st'.finalEdges ∧ h w ∈ st'.visitedVertices) :=
  add_comm rem 1 ▸ (bfsStateProb_one_neighborhood_ge U hdisj hord hu hh hcur).trans
    (bfsStateProb_le_bfsStateProb_add_of_bfsNextState_mono (copyUnionGraph ℋ) 1 rem
      H.maxDegree st fun s q hs w hw ↦
        ⟨finalEdges_subset_bfsNextState _ s q (hs w hw).1,
          visitedVertices_subset_bfsNextState _ s q (hs w hw).2⟩)
end NeighborhoodDiscovery

/-! ### 3. Source-to-Part Discovery and the $P_3$ Formula Counterexample -/

section SourceDiscovery

/-- Lower bound for discovering at least one vertex of an adjacent parallel part `F` from a source
`s` in one BFS layer of breadth `maxDeg`, when `mF` of the `degS` neighbors of `s` lie in `F`:
`1 - (1 - mF / degS) ^ maxDeg`. -/
noncomputable def sourceDiscoveryProb (mF degS maxDeg : ℕ) : ℝ :=
  1 - (1 - (mF : ℝ) / (degS : ℝ)) ^ maxDeg
theorem sourceDiscoveryProb_def (mF degS maxDeg : ℕ) :
    sourceDiscoveryProb mF degS maxDeg = 1 - (1 - (mF : ℝ) / (degS : ℝ)) ^ maxDeg := by
  unfold sourceDiscoveryProb; rfl
theorem sourceDiscoveryProb_pos {mF degS maxDeg : ℕ} (hmF : 0 < mF) (hle : mF ≤ degS)
    (hmax : 0 < maxDeg) : 0 < sourceDiscoveryProb mF degS maxDeg := by
  rw [sourceDiscoveryProb_def, sub_pos]
  have hdeg : (0 : ℝ) < degS := Nat.cast_pos.mpr (lt_of_lt_of_le hmF hle)
  exact pow_lt_one₀ (sub_nonneg.mpr ((div_le_one hdeg).mpr (by exact_mod_cast hle)))
    (sub_lt_self 1 (div_pos (Nat.cast_pos.mpr hmF) hdeg)) hmax.ne'
theorem sourceDiscoveryProb_nonneg {mF degS maxDeg : ℕ} (hle : mF ≤ degS) :
    0 ≤ sourceDiscoveryProb mF degS maxDeg := by
  rw [sourceDiscoveryProb_def, sub_nonneg]; rcases Nat.eq_zero_or_pos degS with rfl | hdeg
  · simp
  · exact pow_le_one₀ (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hdeg)).mpr
      (by exact_mod_cast hle))) (sub_le_self 1 (by positivity))
theorem sourceDiscoveryProb_le_one {mF degS maxDeg : ℕ} (hle : mF ≤ degS) :
    sourceDiscoveryProb mF degS maxDeg ≤ 1 := by
  rw [sourceDiscoveryProb_def, sub_le_self_iff]; rcases Nat.eq_zero_or_pos degS with rfl | hdeg
  · simp
  · exact pow_nonneg (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr hdeg)).mpr
      (by exact_mod_cast hle))) maxDeg

/-- **Source-to-part discovery in 1 BFS layer**: starting from a state whose frontier contains
`h s` for a source `s` adjacent to parallel part `F`, one step of `RandomBoundedBFS` on `G[ℋ]`
with breadth `Δ(H)` discovers an edge `(h s, h' w)` and vertex `h' w` for some `h' ∈ ℋ` with
`h' s = h s` and `w ∈ F.verts` with probability at least `1 - (1 - m_F / deg^H(s)) ^ Δ(H)`. -/
theorem bfsStateProb_one_source_to_part_ge [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (U : UniformlyLayeredEmbedding ℋ)
    (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W] (hord : U.IsCompatibleOrder)
    {s : W} (hs : IsSource H s) {F : ParallelPart H} (hadjF : AdjToPart H s F)
    {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ) {st : BfsState V}
    (hcur : h s ∈ st.currentVertices) :
    sourceDiscoveryProb (H.neighborFinset s ∩ F.verts).card (H.degree s) H.maxDegree ≤
      bfsStateProb (copyUnionGraph ℋ) 1 H.maxDegree st
        (fun st' ↦ ∃ h' ∈ ℋ, h' s = h s ∧ ∃ w ∈ F.verts, H.Adj s w ∧
          s(h s, h' w) ∈ st'.finalEdges ∧ h' w ∈ st'.visitedVertices) := by
  classical
  let d := H.maxDegree; let mF := (H.neighborFinset s ∩ F.verts).card
  let copiesAtS := ℋ.filter (fun h' ↦ h' s = h s); let M := copiesAtS.card
  have hM_pos : 0 < M := Finset.card_pos.mpr ⟨h, Finset.mem_filter.mpr ⟨hh, rfl⟩⟩
  obtain ⟨w₀, hw₀F, hadjsw₀⟩ := adjToPart_iff_exists_mem_verts.mp hadjF
  have hmF_pos : 0 < mF := Finset.card_pos.mpr
    ⟨w₀, Finset.mem_inter.mpr ⟨(H.mem_neighborFinset s w₀).mpr hadjsw₀, hw₀F⟩⟩
  have hmF_le : mF ≤ H.degree s :=
    H.card_neighborFinset_eq_degree s ▸ Finset.card_le_card Finset.inter_subset_left
  have hdeg_pos : 0 < H.degree s := lt_of_lt_of_le hmF_pos hmF_le
  have hdegG : (copyUnionGraph ℋ).degree (h s) = M * H.degree s :=
    U.degree_copyUnionGraph_of_isSource hdisj hord hs hh
  have hdegG_pos : 0 < (copyUnionGraph ℋ).degree (h s) := hdegG ▸ Nat.mul_pos hM_pos hdeg_pos
  let S₀ := validNeighborQueries (copyUnionGraph ℋ) (h s)
  have hS₀def : S₀ = ((copyUnionGraph ℋ).neighborFinset (h s)).image Option.some :=
    validNeighborQueries_of_degree_pos hdegG_pos
  have hS₀card : S₀.card = M * H.degree s :=
    (card_validNeighborQueries_of_degree_pos hdegG_pos).trans hdegG
  let goodVerts := (copiesAtS ×ˢ (H.neighborFinset s ∩ F.verts)).image
    (fun p : SimpleGraph.Copy H G × W ↦ p.1 p.2)
  let B₀ := ((copyUnionGraph ℋ).neighborFinset (h s) \ goodVerts).image Option.some
  have hB₀card : B₀.card = M * (H.degree s - mF) := by
    rw [Finset.card_image_of_injective _ (Option.some_injective V), Finset.card_sdiff_of_subset
      (U.neighborFinset_copyUnionGraph_of_isSource hh ▸ Finset.image_subset_image
        (Finset.product_subset_product_right Finset.inter_subset_left)),
      SimpleGraph.card_neighborFinset_eq_degree, hdegG,
      U.card_image_prod_source_neighbors hdisj hord hs h Finset.inter_subset_left, Nat.mul_sub]
  let good₀ := Fintype.piFinset (fun _ : Fin d ↦ S₀) \ Fintype.piFinset (fun _ : Fin d ↦ B₀)
  have hgood₀card : good₀.card = (M * H.degree s) ^ d - (M * (H.degree s - mF)) ^ d := by
    rw [Finset.card_sdiff_of_subset fun f hf ↦ Fintype.mem_piFinset.mpr fun j ↦
      (hS₀def ▸ Finset.image_subset_image Finset.sdiff_subset) (Fintype.mem_piFinset.mp hf j)]
    simp [hS₀card, hB₀card]
  let v₀ : st.currentVertices := ⟨h s, hcur⟩
  obtain ⟨hQsub, hQratio⟩ := singleVertex_layerQueries_prob_ge (copyUnionGraph ℋ)
    st.currentVertices d v₀ good₀ Finset.sdiff_subset
  have hbound := le_bfsStateProb_succ_of_subset (copyUnionGraph ℋ) 0 d st
    (fun st' ↦ ∃ h' ∈ ℋ, h' s = h s ∧ ∃ w ∈ F.verts, H.Adj s w ∧
      s(h s, h' w) ∈ st'.finalEdges ∧ h' w ∈ st'.visitedVertices) _ hQsub (p := 1) fun q hq ↦ by
      have hqv₀ := Fintype.mem_piFinset.mp hq v₀; simp only [↓reduceIte] at hqv₀
      rw [Finset.mem_sdiff] at hqv₀
      have hnot : ¬ ∀ j : Fin d, q v₀ j ∈ B₀ := fun hall ↦ hqv₀.2 (Fintype.mem_piFinset.mpr hall)
      push Not at hnot; rcases hnot with ⟨j, hjnot⟩
      have hjS₀ := Fintype.mem_piFinset.mp hqv₀.1 j; rw [hS₀def, Finset.mem_image] at hjS₀
      rcases hjS₀ with ⟨y, hy_nb, hjy⟩
      have hy_good : y ∈ goodVerts := by_contra fun hng ↦
        hjnot (Finset.mem_image.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hy_nb, hng⟩, hjy⟩)
      rcases Finset.mem_image.mp hy_good with ⟨⟨h', w⟩, hhw, rfl⟩
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_inter, H.mem_neighborFinset] at hhw
      have hev : ∃ h' ∈ ℋ, h' s = h s ∧ ∃ w ∈ F.verts, H.Adj s w ∧
          s(h s, h' w) ∈ (bfsNextState d st q).finalEdges ∧
          h' w ∈ (bfsNextState d st q).visitedVertices :=
        ⟨h', hhw.1.1, hhw.1.2, w, hhw.2.2, hhw.2.1, bfsNextState_finalEdges d st q ▸
          Finset.mem_union_right _ (mem_bfsQueriedEdges_iff.mpr ⟨v₀, j, h' w, hjy.symm, rfl⟩),
          bfsNextState_visitedVertices d st q ▸ Finset.mem_union_right _
            (mem_bfsQueriedNeighbors_iff.mpr ⟨v₀, j, hjy.symm⟩)⟩
      classical
      rw [bfsStateProb_zero, ite_eq_left_iff.mpr fun hneg ↦ False.elim (hneg hev)]
  rw [mul_one] at hbound
  have hbound' := hQratio.trans hbound; rw [hgood₀card, hS₀card] at hbound'
  have hdiff : ((M * H.degree s : ℕ) : ℝ) ^ d - ((M * (H.degree s - mF) : ℕ) : ℝ) ^ d =
      (((M * H.degree s) ^ d - (M * (H.degree s - mF)) ^ d : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.mul_le_mul_left M (Nat.sub_le _ _)) d)]
    push_cast; rfl
  have hprob_eq : sourceDiscoveryProb mF (H.degree s) d =
      (((M * H.degree s) ^ d - (M * (H.degree s - mF)) ^ d : ℕ) : ℝ) /
        (((M * H.degree s : ℕ) : ℝ) ^ d) := by
    rw [← hdiff, sourceDiscoveryProb_def, sub_div, div_self (by positivity), ← div_pow]; congr 2
    push_cast [Nat.cast_sub hmF_le]
    field_simp [(Nat.cast_pos.mpr hM_pos).ne', (Nat.cast_pos.mpr hdeg_pos).ne']
  exact hprob_eq ▸ hbound'

/-- **Source-to-part discovery in `rem + 1` BFS layers**: chaining the 1-step source-to-part
bound forward. -/
theorem bfsStateProb_add_one_source_to_part_ge [Fintype W] [Fintype V] [DecidableEq W]
    [DecidableEq V] {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (U : UniformlyLayeredEmbedding ℋ)
    (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W] (hord : U.IsCompatibleOrder)
    {s : W} (hs : IsSource H s) {F : ParallelPart H} (hadjF : AdjToPart H s F)
    {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ) {st : BfsState V}
    (hcur : h s ∈ st.currentVertices) (rem : ℕ) :
    sourceDiscoveryProb (H.neighborFinset s ∩ F.verts).card (H.degree s) H.maxDegree ≤
      bfsStateProb (copyUnionGraph ℋ) (rem + 1) H.maxDegree st
        (fun st' ↦ ∃ h' ∈ ℋ, h' s = h s ∧ ∃ w ∈ F.verts, H.Adj s w ∧
          s(h s, h' w) ∈ st'.finalEdges ∧ h' w ∈ st'.visitedVertices) :=
  add_comm rem 1 ▸ (bfsStateProb_one_source_to_part_ge U hdisj hord hs hadjF hh hcur).trans
    (bfsStateProb_le_bfsStateProb_add_of_bfsNextState_mono (copyUnionGraph ℋ) 1 rem
      H.maxDegree st fun s' q ⟨h', hh', h'eq, w, hwF, hadjsw, hed, hvis⟩ ↦
      ⟨h', hh', h'eq, w, hwF, hadjsw, finalEdges_subset_bfsNextState _ s' q hed,
        visitedVertices_subset_bfsNextState _ s' q hvis⟩)

/-! #### $P_3$ Counterexample to the Literal Source-Discovery Formula -/

private def rankTreeOrder {n : ℕ} (rank : Fin n → ℕ) (hrank : Function.Injective rank) :
    TreeOrder (Fin n) where
  le a b := rank a ≤ rank b; lt a b := rank a < rank b
  le_refl _ := le_rfl; le_trans _ _ _ := le_trans; lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := hrank (le_antisymm h1 h2); le_total_of_le _ _ _ _ _ := le_total _ _

private def rankUniformlyLayered {n : ℕ} (H : SimpleGraph (Fin n)) (rank : Fin n → ℕ)
    (hrank : Function.Injective rank)
    (hbij : ∀ v : Fin n, (Finset.univ.filter (fun u : Fin n ↦ rank u < rank v)).card = rank v) :
    UniformlyLayeredEmbedding ({SimpleGraph.Copy.id H} : Finset (SimpleGraph.Copy H H)) where
  uniformlyColored := IsUniformlyColored.singleton (SimpleGraph.Copy.id H)
  treeOrder := rankTreeOrder rank hrank
  isTreeEmbedding := isTreeEmbedding_iff.mpr fun a b _ ↦ le_total (rank a) (rank b)
  colorLevel := rank
  level_apply h hh a := by
    rw [Finset.mem_singleton] at hh; subst hh; rw [TreeOrder.level_def]
    exact (congrArg Finset.card (by
      ext u; simp only [TreeOrder.mem_ancestors, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle fun heq ↦ hne (hrank heq),
        fun hlt ↦ ⟨hlt.le, fun heq ↦ hlt.ne (congrArg rank heq)⟩⟩)).trans (hbij a)
  colorOrder := LinearOrder.lift' rank hrank; colorLevel_lt_imp_lt _ _ hlt := hlt

/-- The 3-vertex path graph `P_3` on `Fin 3` (`0 - 1 - 2`). -/
def p3Graph : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel (fun a b : Fin 3 ↦ (a : ℕ) + 1 = (b : ℕ))
@[simp] theorem p3Graph_adj {a b : Fin 3} :
    p3Graph.Adj a b ↔ ((a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ)) := by
  unfold p3Graph; rw [fromRel_adj]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
instance instDecidableRelP3GraphAdj : DecidableRel p3Graph.Adj :=
  fun a b ↦ decidable_of_iff ((a : ℕ) + 1 = (b : ℕ) ∨ (b : ℕ) + 1 = (a : ℕ)) p3Graph_adj.symm
private def p3AltRank : Fin 3 → ℕ | 0 => 0 | 1 => 2 | 2 => 1
private theorem p3AltRank_injective : Function.Injective p3AltRank := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [p3AltRank]

/-- **Counterexample to the literal proof formula for source-to-part discovery**: on `P_3`
(`0 - 1 - 2`) ordered `0 < 2 < 1` with `ℋ = {id}`, the source `s = 0` has `deg(0) = 1`,
`m_F = 1` for the unique parallel part `F = {1}`, and `Δ(P_3) = 2`, so the literal formula
`1 - (m_F / deg(0)) ^ Δ(P_3)` evaluates to `0`, whereas the actual 1-step probability is `1`. -/
theorem counterexample_lemma413_proof_formula :
    let ℋ : Finset (SimpleGraph.Copy p3Graph p3Graph) := {SimpleGraph.Copy.id p3Graph}
    ∃ (ord : LinearOrder (Fin 3)) (U : UniformlyLayeredEmbedding ℋ)
      (F : @ParallelPart (Fin 3) ord p3Graph),
      @LT.lt (Fin 3) ord.toLT 0 2 ∧ @LT.lt (Fin 3) ord.toLT 2 1 ∧
      IsEdgeDisjointFamily ℋ ∧
      @UniformlyLayeredEmbedding.IsCompatibleOrder (Fin 3) (Fin 3) _ p3Graph p3Graph ℋ U ord ∧
      @IsSource (Fin 3) p3Graph ord 0 ∧ @IsSource (Fin 3) p3Graph ord 2 ∧
      @AdjToPart (Fin 3) ord p3Graph 0 F ∧
      @ParallelPart.verts (Fin 3) p3Graph ord _ F = ({1} : Finset (Fin 3)) ∧
      (p3Graph.neighborFinset 0 ∩ @ParallelPart.verts (Fin 3) p3Graph ord _ F).card = 1 ∧
      p3Graph.degree 0 = 1 ∧ p3Graph.maxDegree = 2 ∧
      1 - (((p3Graph.neighborFinset 0 ∩
          @ParallelPart.verts (Fin 3) p3Graph ord _ F).card : ℝ) /
        (p3Graph.degree 0 : ℝ)) ^ p3Graph.maxDegree = 0 ∧
      bfsStateProb (copyUnionGraph ℋ) 1 p3Graph.maxDegree (bfsInitState (0 : Fin 3))
        (fun st' ↦ ∃ h' ∈ ℋ, h' 0 = SimpleGraph.Copy.id p3Graph 0 ∧
          ∃ w ∈ @ParallelPart.verts (Fin 3) p3Graph ord _ F, p3Graph.Adj 0 w ∧
            s(SimpleGraph.Copy.id p3Graph 0, h' w) ∈ st'.finalEdges ∧
            h' w ∈ st'.visitedVertices) = 1 := by
  intro ℋ
  let ord := LinearOrder.lift' p3AltRank p3AltRank_injective; let _ : LinearOrder (Fin 3) := ord
  let U := rankUniformlyLayered p3Graph p3AltRank p3AltRank_injective
    fun w ↦ by fin_cases w <;> decide
  have h1_in : IsInnerVertex p3Graph (1 : Fin 3) :=
    (isInnerVertex_iff p3Graph).mpr ⟨0, by decide, by simp⟩
  let F := parallelPartOf p3Graph ⟨1, h1_in⟩
  have hs0 : IsSource p3Graph (0 : Fin 3) := by
    rw [isSource_iff]; intro u hu; fin_cases u <;> revert hu <;> decide
  have hs2 : IsSource p3Graph (2 : Fin 3) := by
    rw [isSource_iff]; intro u hu; fin_cases u <;> revert hu <;> decide
  have hadjF : AdjToPart p3Graph (0 : Fin 3) F := adjToPart_iff.mpr ⟨⟨1, h1_in⟩, rfl, by simp⟩
  have hFverts : F.verts = ({1} : Finset (Fin 3)) := by
    ext x; rw [ParallelPart.mem_verts, Finset.mem_singleton]
    refine ⟨fun ⟨hxin, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨h1_in, rfl⟩⟩
    fin_cases x <;> [exact False.elim (hs0.not_isInnerVertex hxin); rfl;
      exact False.elim (hs2.not_isInnerVertex hxin)]
  have hmF : (p3Graph.neighborFinset 0 ∩ F.verts).card = 1 := by rw [hFverts]; decide
  have hdeg0 : p3Graph.degree 0 = 1 := by decide
  have hmax : p3Graph.maxDegree = 2 := by decide
  have hprob_ge := bfsStateProb_one_source_to_part_ge U (isEdgeDisjointFamily_singleton _)
    U.isCompatibleOrder_colorOrder hs0 hadjF (Finset.mem_singleton_self _)
    (st := bfsInitState (0 : Fin 3)) (by simp)
  have hsrc_eq : sourceDiscoveryProb (p3Graph.neighborFinset 0 ∩ F.verts).card
      (p3Graph.degree 0) p3Graph.maxDegree = 1 := by
    rw [sourceDiscoveryProb_def, hmF, hdeg0, hmax]; norm_num
  exact ⟨ord, U, F, by decide, by decide, isEdgeDisjointFamily_singleton _,
    U.isCompatibleOrder_colorOrder, hs0, hs2, hadjF, hFverts, hmF, hdeg0, hmax,
    by rw [hmF, hdeg0, hmax]; norm_num,
    le_antisymm (bfsStateProb_le_one _ _ _ _ _) (hsrc_eq ▸ hprob_ge)⟩

end SourceDiscovery

/-! ### 4. Parallel-Part Discovery and the $P_5$ Step-Count Counterexample -/

section PartDiscovery

private theorem exists_walk_adj_transition_disc {H : SimpleGraph W} (P : W → Prop) {u v : W}
    (w : H.Walk u v) (hu : P u) (hv : ¬ P v) :
    ∃ x y : W, x ∈ w.support ∧ y ∈ w.support ∧ P x ∧ ¬ P y ∧ H.Adj x y := by
  induction w with
  | nil => exact False.elim (hv hu)
  | @cons a b c hadj w' ih =>
    by_cases hb : P b
    · obtain ⟨x, y, hx, hy, hpx, hny, hxy⟩ := ih hb hv
      exact ⟨x, y, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, hpx, hny, hxy⟩
    · exact ⟨a, b, Walk.start_mem_support _,
        List.mem_cons_of_mem _ (Walk.start_mem_support _), hu, hb, hadj⟩

/-- Constant probability lower bound for discovering an entire parallel part of size `k` and its
adjacent sources across `k` BFS layers of breadth `d`: `((d - 1)! / d ^ (d - 1)) ^ (k ^ 2)`. -/
noncomputable def partDiscoveryProb (d k : ℕ) : ℝ := (neighborhoodDiscoveryProb d) ^ (k ^ 2)

theorem partDiscoveryProb_def (d k : ℕ) :
    partDiscoveryProb d k = (neighborhoodDiscoveryProb d) ^ (k ^ 2) := by
  unfold partDiscoveryProb; rfl
theorem partDiscoveryProb_pos {d : ℕ} (hd : 0 < d) (k : ℕ) : 0 < partDiscoveryProb d k :=
  pow_pos (neighborhoodDiscoveryProb_pos hd) _
theorem partDiscoveryProb_nonneg (d k : ℕ) : 0 ≤ partDiscoveryProb d k :=
  pow_nonneg (neighborhoodDiscoveryProb_nonneg d) _

private def IsGoodPartLayer [Fintype W] [Fintype V] [DecidableEq V] {H : SimpleGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} (ℋ : Finset (SimpleGraph.Copy H G)) [LinearOrder W]
    (F : ParallelPart H) (h : SimpleGraph.Copy H G) (st : BfsState V)
    (q : st.currentVertices → Fin H.maxDegree → Option V) : Prop :=
  q ∈ validLayerQueries (copyUnionGraph ℋ) st.currentVertices H.maxDegree ∧
    ∀ (v : st.currentVertices), ∀ x ∈ F.verts, h x = v.1 →
      ∀ w ∈ H.neighborFinset x, ∃ j : Fin H.maxDegree, q v j = some (h w)

private theorem goodPartLayer_prob_ge [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (U : UniformlyLayeredEmbedding ℋ)
    (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W] (hord : U.IsCompatibleOrder)
    (F : ParallelPart H) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ) (st : BfsState V) :
    let d := H.maxDegree
    ∃ Q ⊆ validLayerQueries (copyUnionGraph ℋ) st.currentVertices d,
      (neighborhoodDiscoveryProb d) ^ F.verts.card ≤
        (Q.card : ℝ) / ((validLayerQueries (copyUnionGraph ℋ) st.currentVertices d).card : ℝ) ∧
      ∀ q ∈ Q, IsGoodPartLayer ℋ F h st q := by
  classical
  intro d
  let good : st.currentVertices → Finset (Fin d → Option V) := fun v ↦
    (Fintype.piFinset (fun _ : Fin d ↦ validNeighborQueries (copyUnionGraph ℋ) v.1)).filter
      (fun f ↦ ∀ x ∈ F.verts, h x = v.1 → ∀ w ∈ H.neighborFinset x, ∃ j : Fin d, f j = some (h w))
  let p : st.currentVertices → ℝ := fun v ↦
    if ∃ x ∈ F.verts, h x = v.1 then neighborhoodDiscoveryProb d else 1
  have hp : ∀ v : st.currentVertices, p v ≤ ((good v).card : ℝ) /
      ((validNeighborQueries (copyUnionGraph ℋ) v.1).card : ℝ) ^ d := by
    intro v; dsimp only [p, good]; split_ifs with hv
    · rcases hv with ⟨x, hxF, hxv⟩
      have hgood_eq : (Fintype.piFinset (fun _ : Fin d ↦
          validNeighborQueries (copyUnionGraph ℋ) v.1)).filter (fun f ↦ ∀ y ∈ F.verts,
            h y = v.1 → ∀ w ∈ H.neighborFinset y, ∃ j : Fin d, f j = some (h w)) =
          (Fintype.piFinset (fun _ : Fin d ↦
            validNeighborQueries (copyUnionGraph ℋ) (h x))).filter
              (fun f ↦ ∀ w ∈ H.neighborFinset x, ∃ j : Fin d, f j = some (h w)) := by
        rw [hxv]; ext f; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
        exact ⟨fun hf w hw ↦ hf x hxF hxv w hw, fun hf y _ hyx w hw ↦ by
          have : y = x := h.injective (hyx.trans hxv.symm); subst this; exact hf w hw⟩
      rw [hgood_eq, ← hxv]
      exact innerVertex_goodNeighborQueries_ge U hdisj hord
        (ParallelPart.isInnerVertex_of_mem_verts hxF) hh
    · change 1 ≤ ((good v).card : ℝ) /
        ((validNeighborQueries (copyUnionGraph ℋ) v.1).card : ℝ) ^ d
      rw [show good v = Fintype.piFinset (fun _ : Fin d ↦
          validNeighborQueries (copyUnionGraph ℋ) v.1) from by
        dsimp only [good]; ext f; simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact fun _ x hxF hxv ↦ False.elim (hv ⟨x, hxF, hxv⟩)]
      exact (card_piFinset_div_pow (copyUnionGraph ℋ) v.1 d).ge
  obtain ⟨hsubQ, hprod_le⟩ := layerQueries_piFinset_prob_ge (copyUnionGraph ℋ)
    st.currentVertices d good (fun _ ↦ Finset.filter_subset _ _) p (fun v ↦ by
      dsimp only [p]; split_ifs <;> [exact neighborhoodDiscoveryProb_nonneg d; positivity]) hp
  let T := (Finset.univ : Finset st.currentVertices).filter
    (fun v : st.currentVertices ↦ ∃ x ∈ F.verts, h x = v.1)
  have hprod_eq : (∏ v : st.currentVertices, p v) = (neighborhoodDiscoveryProb d) ^ T.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun v : st.currentVertices ↦ ∃ x ∈ F.verts, h x = v.1) p]
    have h1 : ∏ v ∈ T, p v = (neighborhoodDiscoveryProb d) ^ T.card := by
      calc ∏ v ∈ T, p v = ∏ _v ∈ T, neighborhoodDiscoveryProb d :=
            Finset.prod_congr rfl fun v hv ↦ by
              dsimp only [p]; simp only [(Finset.mem_filter.mp hv).2, ↓reduceIte]
        _ = (neighborhoodDiscoveryProb d) ^ T.card := by simp
    have h2 : ∏ v ∈ Finset.univ.filter
        (fun v : st.currentVertices ↦ ¬ ∃ x ∈ F.verts, h x = v.1), p v = 1 :=
      Finset.prod_eq_one fun v hv ↦ by
        dsimp only [p]; simp only [(Finset.mem_filter.mp hv).2, ↓reduceIte]
    rw [h1, h2, mul_one]
  have hT_le : T.card ≤ F.verts.card :=
    (Finset.card_image_of_injective T Subtype.val_injective).symm.trans_le <|
      (Finset.card_le_card fun v hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨⟨_, _⟩, hvT, rfl⟩
        rcases (Finset.mem_filter.mp hvT).2 with ⟨x, hxF, rfl⟩
        exact Finset.mem_image_of_mem h hxF).trans Finset.card_image_le
  exact ⟨Fintype.piFinset good, hsubQ, (pow_le_pow_of_le_one (neighborhoodDiscoveryProb_nonneg d)
    (neighborhoodDiscoveryProb_le_one d) hT_le).trans (hprod_eq ▸ hprod_le), fun q hq ↦ ⟨hsubQ hq,
    fun v x hxF hxv w hw ↦
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hq v)).2 x hxF hxv w hw⟩⟩

private theorem partSweep_prob_ge [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (U : UniformlyLayeredEmbedding ℋ)
    (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W] (hord : U.IsCompatibleOrder)
    {F : ParallelPart H} {u : W} (hu : u ∈ F.verts) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ)
    (r : ℕ) (hr : r ≤ F.verts.card) (st : BfsState V)
    (hdisj_sc : Disjoint (F.verts.filter (fun x ↦ h x ∈ st.seenVertices))
      (F.verts.filter (fun x ↦ h x ∈ st.currentVertices)))
    (hseen_ge : F.verts.card - r ≤ (F.verts.filter (fun x ↦ h x ∈ st.seenVertices)).card)
    (hmem : h u ∈ st.visitedVertices)
    (hgood : ∀ x ∈ F.verts, h x ∈ st.seenVertices → ∀ w ∈ H.neighborFinset x,
      s(h x, h w) ∈ st.finalEdges ∧ h w ∈ st.visitedVertices) :
    (neighborhoodDiscoveryProb H.maxDegree) ^ (F.verts.card * r) ≤
      bfsStateProb (copyUnionGraph ℋ) r H.maxDegree st
        (fun st' ↦ (∀ x ∈ F.verts, h x ∈ st'.visitedVertices) ∧
          (∀ x ∈ F.verts, ∀ w ∈ H.neighborFinset x,
            h w ∈ st'.visitedVertices ∧ s(h x, h w) ∈ st'.finalEdges)) := by
  classical
  induction r generalizing st with
  | zero =>
    rw [Nat.mul_zero, pow_zero]; rw [Nat.sub_zero] at hseen_ge
    have hseen_eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ F.verts) hseen_ge
    have hxseen : ∀ x ∈ F.verts, h x ∈ st.seenVertices := fun x hx ↦
      (Finset.mem_filter.mp (show x ∈ F.verts.filter (fun x ↦ h x ∈ st.seenVertices) from
        hseen_eq.symm ▸ hx)).2
    have hev : (∀ x ∈ F.verts, h x ∈ st.visitedVertices) ∧ (∀ x ∈ F.verts,
        ∀ w ∈ H.neighborFinset x, h w ∈ st.visitedVertices ∧ s(h x, h w) ∈ st.finalEdges) :=
      ⟨fun x hx ↦ BfsState.seenVertices_subset_visitedVertices st (hxseen x hx),
        fun x hx w hw ↦ ⟨(hgood x hx (hxseen x hx) w hw).2, (hgood x hx (hxseen x hx) w hw).1⟩⟩
    rw [bfsStateProb_zero, ite_eq_left_iff.mpr fun hneg ↦ False.elim (hneg hev)]
  | succ r ih =>
    obtain ⟨Q, hQsub, hprob_ge, hQgood⟩ := goodPartLayer_prob_ge U hdisj hord F hh st
    let S_old := F.verts.filter (fun x ↦ h x ∈ st.seenVertices)
    let C_old := F.verts.filter (fun x ↦ h x ∈ st.currentVertices)
    have hstep : ∀ q ∈ Q, (neighborhoodDiscoveryProb H.maxDegree) ^ (F.verts.card * r) ≤
        bfsStateProb (copyUnionGraph ℋ) r H.maxDegree (bfsNextState H.maxDegree st q)
          (fun st' ↦ (∀ x ∈ F.verts, h x ∈ st'.visitedVertices) ∧
            (∀ x ∈ F.verts, ∀ w ∈ H.neighborFinset x,
              h w ∈ st'.visitedVertices ∧ s(h x, h w) ∈ st'.finalEdges)) := by
      intro q hq; let st' := bfsNextState H.maxDegree st q
      have hS'eq : F.verts.filter (fun x ↦ h x ∈ st'.seenVertices) = S_old ∪ C_old := by
        ext x; simp only [S_old, C_old, st', Finset.mem_filter, Finset.mem_union,
          bfsNextState_seenVertices]; tauto
      have hgood' : ∀ x ∈ F.verts, h x ∈ st'.seenVertices → ∀ w ∈ H.neighborFinset x,
          s(h x, h w) ∈ st'.finalEdges ∧ h w ∈ st'.visitedVertices := fun x hxF hxS' w hw ↦ by
        rw [show st'.seenVertices = st.seenVertices ∪ st.currentVertices from
          bfsNextState_seenVertices _ _ _, Finset.mem_union] at hxS'
        rcases hxS' with hx_s | hx_c
        · exact ⟨finalEdges_subset_bfsNextState _ _ _ (hgood x hxF hx_s w hw).1,
            visitedVertices_subset_bfsNextState _ _ _ (hgood x hxF hx_s w hw).2⟩
        · obtain ⟨j, hj⟩ := (hQgood q hq).2 ⟨h x, hx_c⟩ x hxF rfl w hw
          exact ⟨bfsNextState_finalEdges H.maxDegree st q ▸ Finset.mem_union_right _
              (mem_bfsQueriedEdges_iff.mpr ⟨⟨h x, hx_c⟩, j, h w, hj, rfl⟩),
            bfsNextState_visitedVertices H.maxDegree st q ▸ Finset.mem_union_right _
              (mem_bfsQueriedNeighbors_iff.mpr ⟨⟨h x, hx_c⟩, j, hj⟩)⟩
      have hseen_ge' :
          F.verts.card - r ≤ (F.verts.filter (fun x ↦ h x ∈ st'.seenVertices)).card := by
        rw [hS'eq]; by_cases hlt : S_old.card < F.verts.card
        · obtain ⟨y, hyF, hyNot⟩ := Finset.exists_of_ssubset
            ((Finset.filter_subset _ F.verts).ssubset_of_ne fun heq ↦
              by dsimp only [S_old] at hlt; rw [heq] at hlt; exact hlt.false)
          obtain ⟨walk, hwalk⟩ := F.exists_walk_subset_verts hu hyF
          have hu_sc : u ∈ S_old ∪ C_old := by
            simpa [S_old, C_old, Finset.mem_union, Finset.mem_filter, hu] using
              BfsState.mem_visitedVertices.mp hmem
          by_cases hcur_ne : C_old.Nonempty
          · rw [Finset.card_union_of_disjoint hdisj_sc]
            exact (show F.verts.card - r ≤ F.verts.card - (r + 1) + 1 by omega).trans
              (Nat.add_le_add hseen_ge hcur_ne.card_pos)
          · rw [Finset.not_nonempty_iff_eq_empty] at hcur_ne
            rw [hcur_ne, Finset.union_empty] at hu_sc
            obtain ⟨a, b, _, hb_sup, haS, hbNS, hadj⟩ := exists_walk_adj_transition_disc
              (fun z ↦ z ∈ F.verts ∧ z ∈ S_old) walk ⟨hu, hu_sc⟩ fun hy ↦ hyNot hy.2
            have hbw := (hgood a haS.1 (Finset.mem_filter.mp haS.2).2 b
              ((H.mem_neighborFinset a b).mpr hadj)).2
            have hbF : b ∈ F.verts := hwalk b hb_sup
            rcases BfsState.mem_visitedVertices.mp hbw with hbs | hbc
            · exact False.elim (hbNS ⟨hbF, Finset.mem_filter.mpr ⟨hbF, hbs⟩⟩)
            · exact False.elim (Finset.notMem_empty b
                (hcur_ne ▸ Finset.mem_filter.mpr ⟨hbF, hbc⟩))
        · exact (Nat.sub_le _ _).trans ((Nat.le_of_not_lt hlt).trans
            (Finset.card_le_card Finset.subset_union_left))
      have hdisj' : Disjoint (F.verts.filter (fun x ↦ h x ∈ st'.seenVertices))
          (F.verts.filter (fun x ↦ h x ∈ st'.currentVertices)) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦ Finset.disjoint_left.mp
          (disjoint_seenVertices_currentVertices_bfsNextState H.maxDegree st q)
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      exact ih (Nat.le_of_succ_le hr) st' hdisj' hseen_ge'
        (visitedVertices_subset_bfsNextState _ _ _ hmem) hgood'
    rw [Nat.mul_succ, add_comm (F.verts.card * r), pow_add]
    exact (mul_le_mul_of_nonneg_right hprob_ge
      (pow_nonneg (neighborhoodDiscoveryProb_nonneg H.maxDegree) _)).trans
      (le_bfsStateProb_succ_of_subset (copyUnionGraph ℋ) r H.maxDegree st _ _ hQsub hstep)

/-- **Parallel-part discovery in `|F|` BFS layers**: starting from a state whose current
frontier contains `h u` (`u ∈ F.verts`) and whose `seenVertices` are disjoint from `h(F.verts)`,
`F.verts.card` layers of `RandomBoundedBFS` on `G[ℋ]` with breadth `Δ(H)` discover all of
`h(F.verts)`, all adjacent sources under `h`, and all edges of `h` incident to `F.verts`, with
probability at least `((Δ(H) - 1)! / Δ(H)^(Δ(H) - 1)) ^ (|F|^2)`. -/
theorem bfsStateProb_part_ge [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (U : UniformlyLayeredEmbedding ℋ)
    (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W] (hord : U.IsCompatibleOrder)
    {F : ParallelPart H} {u : W} (hu : u ∈ F.verts) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ)
    {st : BfsState V} (hcur : h u ∈ st.currentVertices)
    (hdisj_seen : Disjoint st.seenVertices (F.verts.image h)) :
    partDiscoveryProb H.maxDegree F.verts.card ≤
      bfsStateProb (copyUnionGraph ℋ) F.verts.card H.maxDegree st
        (fun st' ↦ (∀ x ∈ F.verts, h x ∈ st'.visitedVertices) ∧
          (∀ x ∈ F.verts, ∀ w ∈ H.neighborFinset x,
            h w ∈ st'.visitedVertices ∧ s(h x, h w) ∈ st'.finalEdges)) := by
  have hseen0 : ∀ x ∈ F.verts, h x ∉ st.seenVertices := fun x hx hxs ↦
    Finset.disjoint_left.mp hdisj_seen hxs (Finset.mem_image_of_mem h hx)
  rw [partDiscoveryProb_def, sq]
  exact partSweep_prob_ge U hdisj hord hu hh F.verts.card le_rfl st
    (Finset.disjoint_left.mpr fun x hx _ ↦
      hseen0 x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2)
    (by simp) (BfsState.currentVertices_subset_visitedVertices st hcur)
    fun x hx hxs ↦ False.elim (hseen0 x hx hxs)

/-- **Parallel-part discovery in `rem + |F|` BFS layers**: chaining the `|F|`-step parallel-part
lower bound forward when `n + |F| ≤ t`. -/
theorem bfsStateProb_add_part_ge [Fintype W] [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V}
    {ℋ : Finset (SimpleGraph.Copy H G)} (U : UniformlyLayeredEmbedding ℋ)
    (hdisj : IsEdgeDisjointFamily ℋ) [LinearOrder W] (hord : U.IsCompatibleOrder)
    {F : ParallelPart H} {u : W} (hu : u ∈ F.verts) {h : SimpleGraph.Copy H G} (hh : h ∈ ℋ)
    {st : BfsState V} (hcur : h u ∈ st.currentVertices)
    (hdisj_seen : Disjoint st.seenVertices (F.verts.image h)) (rem : ℕ) :
    partDiscoveryProb H.maxDegree F.verts.card ≤
      bfsStateProb (copyUnionGraph ℋ) (rem + F.verts.card) H.maxDegree st
        (fun st' ↦ (∀ x ∈ F.verts, h x ∈ st'.visitedVertices) ∧
          (∀ x ∈ F.verts, ∀ w ∈ H.neighborFinset x,
            h w ∈ st'.visitedVertices ∧ s(h x, h w) ∈ st'.finalEdges)) :=
  add_comm rem F.verts.card ▸ (bfsStateProb_part_ge U hdisj hord hu hh hcur hdisj_seen).trans
    (bfsStateProb_le_bfsStateProb_add_of_bfsNextState_mono (copyUnionGraph ℋ)
      F.verts.card rem H.maxDegree st fun s' q ⟨hF, hN⟩ ↦
      ⟨fun x hx ↦ visitedVertices_subset_bfsNextState _ s' q (hF x hx),
        fun x hx w hw ↦ ⟨visitedVertices_subset_bfsNextState _ s' q (hN x hx w hw).1,
          finalEdges_subset_bfsNextState _ s' q (hN x hx w hw).2⟩⟩)

/-! #### $P_5$ Counterexample to the `n + |F| - 1` Step Count -/

private def p5AltRank : Fin 5 → ℕ | 0 => 0 | 2 => 1 | 4 => 2 | 1 => 3 | 3 => 4

private theorem p5AltRank_injective : Function.Injective p5AltRank := by
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [p5AltRank]

/-- **Counterexample to the `n + |F| - 1` step count for parallel-part and adjacent-source
discovery**: on `P_5` (`0 - 1 - 2 - 3 - 4`) ordered `0 < 2 < 4 < 1 < 3` with `ℋ = {id}`, the
parallel part `F = {1}` has `|F| = 1` and adjacent sources `0` and `2`. For `t = 2 > |F|` and
`n = 0 ≤ t - (|F| - 1)` starting from `bfsInitState 1`, running `n + |F| - 1 = 0` steps finds
neither `0` nor `2` (`bfsStateProb = 0`). -/
theorem counterexample_lemma414_step_count :
    let ℋ : Finset (SimpleGraph.Copy p5Graph p5Graph) := {SimpleGraph.Copy.id p5Graph}
    ∃ (ord : LinearOrder (Fin 5)) (U : UniformlyLayeredEmbedding ℋ)
      (F : @ParallelPart (Fin 5) ord p5Graph),
      IsEdgeDisjointFamily ℋ ∧
      @UniformlyLayeredEmbedding.IsCompatibleOrder (Fin 5) (Fin 5) _ p5Graph p5Graph ℋ U ord ∧
      @ParallelPart.verts (Fin 5) p5Graph ord _ F = ({1} : Finset (Fin 5)) ∧
      (@ParallelPart.verts (Fin 5) p5Graph ord _ F).card = 1 ∧
      (1 : Fin 5) ∈ @ParallelPart.verts (Fin 5) p5Graph ord _ F ∧
      @IsSource (Fin 5) p5Graph ord 0 ∧ @AdjToPart (Fin 5) ord p5Graph 0 F ∧
      @IsSource (Fin 5) p5Graph ord 2 ∧ @AdjToPart (Fin 5) ord p5Graph 2 F ∧
      (2 : ℕ) > (@ParallelPart.verts (Fin 5) p5Graph ord _ F).card ∧
      (0 : ℕ) ≤ 2 - ((@ParallelPart.verts (Fin 5) p5Graph ord _ F).card - 1) ∧
      bfsStateProb (copyUnionGraph ℋ)
        (0 + (@ParallelPart.verts (Fin 5) p5Graph ord _ F).card - 1)
        p5Graph.maxDegree (bfsInitState (1 : Fin 5))
        (fun st' ↦ (∀ x ∈ @ParallelPart.verts (Fin 5) p5Graph ord _ F,
            SimpleGraph.Copy.id p5Graph x ∈ st'.visitedVertices) ∧
          (∀ s : Fin 5, @IsSource (Fin 5) p5Graph ord s →
            @AdjToPart (Fin 5) ord p5Graph s F →
            SimpleGraph.Copy.id p5Graph s ∈ st'.visitedVertices)) = 0 := by
  intro ℋ
  let ord := LinearOrder.lift' p5AltRank p5AltRank_injective; let _ : LinearOrder (Fin 5) := ord
  let U := rankUniformlyLayered p5Graph p5AltRank p5AltRank_injective
    fun w ↦ by fin_cases w <;> decide
  have h1_in : IsInnerVertex p5Graph (1 : Fin 5) :=
    (isInnerVertex_iff p5Graph).mpr ⟨0, by decide, by simp⟩
  let F := parallelPartOf p5Graph ⟨1, h1_in⟩
  have hs0 : IsSource p5Graph (0 : Fin 5) := by
    rw [isSource_iff]; intro u hu; fin_cases u <;> revert hu <;> decide
  have hs2 : IsSource p5Graph (2 : Fin 5) := by
    rw [isSource_iff]; intro u hu; fin_cases u <;> revert hu <;> decide
  have hs4 : IsSource p5Graph (4 : Fin 5) := by
    rw [isSource_iff]; intro u hu; fin_cases u <;> revert hu <;> decide
  have hFverts : F.verts = ({1} : Finset (Fin 5)) := by
    ext x; rw [ParallelPart.mem_verts, Finset.mem_singleton]
    refine ⟨fun ⟨hxin, hPx⟩ ↦ ?_, fun h ↦ h ▸ ⟨h1_in, rfl⟩⟩; fin_cases x
    · exact False.elim (hs0.not_isInnerVertex hxin)
    · rfl
    · exact False.elim (hs2.not_isInnerVertex hxin)
    · exfalso; obtain ⟨w⟩ := parallelPartOf_eq_iff.mp hPx; cases w with
      | @cons _ y _ hadj _ =>
        have hyin : IsInnerVertex p5Graph y.1 := y.2
        rw [innerSubgraph_adj] at hadj; rcases y with ⟨y, _⟩
        fin_cases y <;> [simp at hadj; simp at hadj; exact hs2.not_isInnerVertex hyin;
          simp at hadj; exact hs4.not_isInnerVertex hyin]
    · exact False.elim (hs4.not_isInnerVertex hxin)
  have hFcard : F.verts.card = 1 := by rw [hFverts, Finset.card_singleton]
  have hadj0 : AdjToPart p5Graph (0 : Fin 5) F := adjToPart_iff.mpr ⟨⟨1, h1_in⟩, rfl, by simp⟩
  have hadj2 : AdjToPart p5Graph (2 : Fin 5) F := adjToPart_iff.mpr ⟨⟨1, h1_in⟩, rfl, by simp⟩
  have hprob0 : bfsStateProb (copyUnionGraph ℋ) (0 + F.verts.card - 1) p5Graph.maxDegree
      (bfsInitState (1 : Fin 5))
      (fun st' ↦ (∀ x ∈ F.verts, SimpleGraph.Copy.id p5Graph x ∈ st'.visitedVertices) ∧
        (∀ s : Fin 5, IsSource p5Graph s → AdjToPart p5Graph s F →
          SimpleGraph.Copy.id p5Graph s ∈ st'.visitedVertices)) = 0 := by
    rw [hFcard, show (0 + 1 - 1 : ℕ) = 0 from rfl]; classical
    rw [bfsStateProb_zero]; split_ifs with h
    · have h0mem := h.2 0 hs0 hadj0; simp at h0mem
    · rfl
  exact ⟨ord, U, F, isEdgeDisjointFamily_singleton _, U.isCompatibleOrder_colorOrder, hFverts,
    hFcard, hFverts ▸ Finset.mem_singleton_self _, hs0, hadj0, hs2, hadj2, by omega, by omega,
    hprob0⟩

end PartDiscovery

end Papers.arxiv_2511_10230
