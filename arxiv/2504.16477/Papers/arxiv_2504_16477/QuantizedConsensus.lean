module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Wei Jiang, Themistoklis
   Charalambous, Karl H. Johansson, "Distributed Optimization with Efficient Communication,
   Event-Triggered Solution Enhancement, and Operation Stopping", arXiv:2504.16477 (v1),
   https://arxiv.org/abs/2504.16477. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_16477.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Finite-Time Quantized Average Consensus (Algorithm 2)

Formalizes Algorithm 2 (`algorithm_1a`, `main.tex:903-938`): the finite-time quantized average
consensus subroutine invoked between gradient steps in Algorithms 1, 3, and 4.

We define:
- `splitTokens`: exact formalization of the `while c_i^z > 1` token-splitting loop
  (`main.tex:922-925`) together with sum conservation, length, and integer-floor/ceiling bounds;
- `QuantizedConsensusState`, `QuantizedConsensusStep`: deterministic step transitions
  parameterized by valid neighbor routing choices over `closedOutNbrSet G i`;
- `QuantizedConsensusRun`, `QuantizedConsensusOutputs`: valid finite execution traces terminating
  at `steps % D = 0` (`steps > 0`) when `M i - m i ≤ 1`;
- Mass conservation, epoch min/max-consensus propagation across strongly connected digraphs with
  `G.diam ≤ D`, consensus agreement (`∀ i j, out i = out j`), and the `0 ≤ avg - out ≤ Δ`
  average error bound (`main.tex:992`).

Finite-time reachability (`exists_quantizedConsensusRun`) is proved in
`Papers.arxiv_2504_16477.QuantizedConsensusReach`.

## Main declarations

- `Papers.arxiv_2504_16477.splitTokens`, `splitTokens_sum`, `splitTokens_int_bounds`
- `Papers.arxiv_2504_16477.QuantizedConsensusState`, `QuantizedConsensusStep`,
  `QuantizedConsensusRun`, `QuantizedConsensusOutputs`
- `Papers.arxiv_2504_16477.QuantizedConsensusRun.out_eq`,
  `Papers.arxiv_2504_16477.QuantizedConsensusRun.avg_sub_out_bounds`

## Source correspondence

- `main.tex` (`arXiv:2504.16477v1`):
  - Algorithm `\ref{algorithm_1a}` (`main.tex:903-938`): `splitTokens`,
    `QuantizedConsensusState`, `QuantizedConsensusStep`, `QuantizedConsensusRun`.
  - Eq. `\eqref{algorithm1a_ac}` (`main.tex:992`): `QuantizedConsensusRun.avg_sub_out_bounds`.
-/

public section

namespace Papers.arxiv_2504_16477

open Finset

/-! ### Token-Splitting Loop (`while c_i^z > 1`) -/

section SplitTokens

/-- One-node token-splitting loop from Algorithm 2 Step 4 (`main.tex:922-925`):
starting with `(y, z, c)` (`c = z`), while `c > 1` and `z > 1`, emits `⌊y / z⌋`, decrements `y`
by `⌊y / z⌋`, and decrements `z` and `c` by `1`. Returns `(y_kept, z_kept, emitted)`. -/
noncomputable def splitLoop (y : ℝ) (z c : ℕ) : ℝ × ℕ × List ℤ :=
  match c with
  | 0 => (y, z, [])
  | 1 => (y, z, [])
  | c' + 2 =>
    if 1 < z then
      let cy : ℤ := ⌊y / (z : ℝ)⌋
      let res := splitLoop (y - (cy : ℝ)) (z - 1) (c' + 1)
      (res.1, res.2.1, cy :: res.2.2)
    else (y, z, [])

/-- Token splitting applied to node mass `(y, z)` with `c = z`. -/
noncomputable def splitTokens (y : ℝ) (z : ℕ) : ℝ × List ℤ :=
  let res := splitLoop y z z
  (res.1, res.2.2)

/-- Definitional unfolding of `splitTokens`. -/
theorem splitTokens_def (y : ℝ) (z : ℕ) :
    splitTokens y z = ((splitLoop y z z).1, (splitLoop y z z).2.2) := by
  unfold splitTokens; rfl

private lemma splitLoop_length (y : ℝ) (z c : ℕ) :
    ∀ _ : c ≤ z, 1 ≤ c → (splitLoop y z c).2.2.length = c - 1 := by
  induction c generalizing y z with
  | zero => intro _ hc; omega
  | succ c ih =>
    intro hle hc
    cases c with
    | zero => simp [splitLoop]
    | succ c' =>
      simp only [splitLoop]
      split_ifs with hlt
      · simp only [List.length_cons]
        rw [ih (y - (⌊y / (z : ℝ)⌋ : ℤ)) (z - 1) (by omega) (by omega)]
        omega
      · omega

private lemma splitLoop_sum (y : ℝ) {z c : ℕ} :
    (splitLoop y z c).1 + ((splitLoop y z c).2.2.map (Int.cast (R := ℝ))).sum = y := by
  induction c generalizing y z with
  | zero => simp [splitLoop]
  | succ c ih =>
    cases c with
    | zero => simp [splitLoop]
    | succ c' =>
      simp only [splitLoop]
      split_ifs with hlt
      · simp only [List.map_cons, List.sum_cons]
        have hih := ih (y - (⌊y / (z : ℝ)⌋ : ℤ)) (z := z - 1)
        linarith
      · simp

/-- Exact count of emitted tokens: `1 + (splitTokens y z).2.length = z` when `1 ≤ z`. -/
theorem splitTokens_length {y : ℝ} {z : ℕ} (hz : 1 ≤ z) :
    1 + (splitTokens y z).2.length = z := by
  rw [splitTokens_def, splitLoop_length y z z le_rfl hz]
  omega

/-- Exact mass conservation for `splitTokens`:
`(splitTokens y z).1 + ((splitTokens y z).2.map Int.cast).sum = y`. -/
theorem splitTokens_sum (y : ℝ) (z : ℕ) :
    (splitTokens y z).1 + ((splitTokens y z).2.map (Int.cast (R := ℝ))).sum = y := by
  rw [splitTokens_def]
  exact splitLoop_sum y

private lemma splitLoop_int_kept_eq_ceil :
    ∀ (c z : ℕ) (yi : ℤ), 1 ≤ c → c = z →
      ((splitLoop (yi : ℝ) z c).1 = (⌈(yi : ℝ) / (z : ℝ)⌉ : ℤ)) ∧
        (∀ t ∈ (splitLoop (yi : ℝ) z c).2.2,
          ⌊(yi : ℝ) / (z : ℝ)⌋ ≤ t ∧ t ≤ ⌈(yi : ℝ) / (z : ℝ)⌉) := by
  intro c
  induction c with
  | zero => intro _ _ hc _; omega
  | succ c ih =>
    intro z yi _ hcz
    cases c with
    | zero =>
      subst hcz
      simp [splitLoop]
    | succ c' =>
      have hlt : 1 < z := by omega
      simp only [splitLoop]
      split_ifs
      have hzpos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
      have hz1pos : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < z - 1)
      let cy : ℤ := ⌊(yi : ℝ) / (z : ℝ)⌋
      have hsub_cast : (yi : ℝ) - (cy : ℝ) = ((yi - cy : ℤ) : ℝ) := by push_cast; ring
      have hih := ih (z - 1) (yi - cy) (by omega) (by omega)
      have hlo : (cy : ℝ) * z ≤ yi := (le_div_iff₀ hzpos).mp (Int.floor_le ((yi : ℝ) / z))
      have hhi : (yi : ℝ) < ((cy : ℝ) + 1) * z :=
        (div_lt_iff₀ hzpos).mp (Int.lt_floor_add_one ((yi : ℝ) / z))
      have hloZ : cy * (z : ℤ) ≤ yi := by exact_mod_cast hlo
      have hhiZ : yi < (cy + 1) * (z : ℤ) := by exact_mod_cast hhi
      have hz_ge1 : 1 ≤ z := by omega
      have hz_cast : ((z - 1 : ℕ) : ℝ) = (z : ℝ) - 1 := by
        rw [Nat.cast_sub hz_ge1, Nat.cast_one]
      have hceil_eq : ⌈((yi - cy : ℤ) : ℝ) / ((z - 1 : ℕ) : ℝ)⌉ = ⌈(yi : ℝ) / (z : ℝ)⌉ := by
        by_cases hexact : yi = cy * (z : ℤ)
        · have h1 : (yi : ℝ) / (z : ℝ) = (cy : ℝ) := by
            rw [hexact]; push_cast; field_simp [hzpos.ne']
          have h2 : ((yi - cy : ℤ) : ℝ) / ((z - 1 : ℕ) : ℝ) = (cy : ℝ) := by
            rw [hexact, hz_cast]; push_cast
            have hne : (z : ℝ) - 1 ≠ 0 := by linarith
            field_simp [hne]
          rw [h1, h2]
        · have hgt : cy * (z : ℤ) < yi := by omega
          have hq1 : (cy : ℝ) < (yi : ℝ) / (z : ℝ) :=
            (lt_div_iff₀ hzpos).mpr (by exact_mod_cast hgt)
          have hq2 : (yi : ℝ) / (z : ℝ) ≤ (cy : ℝ) + 1 := by
            rw [div_le_iff₀ hzpos]; exact le_of_lt hhi
          have hceil_orig : ⌈(yi : ℝ) / (z : ℝ)⌉ = cy + 1 :=
            Int.ceil_eq_iff.mpr ⟨by push_cast; linarith [hq1], by push_cast; linarith [hq2]⟩
          have hr1 : cy * (z - 1 : ℤ) < yi - cy := by nlinarith
          have hr2 : yi - cy ≤ (cy + 1) * (z - 1 : ℤ) := by nlinarith
          have hp1 : (cy : ℝ) < ((yi - cy : ℤ) : ℝ) / ((z - 1 : ℕ) : ℝ) := by
            rw [lt_div_iff₀ hz1pos, hz_cast]
            exact_mod_cast hr1
          have hp2 : ((yi - cy : ℤ) : ℝ) / ((z - 1 : ℕ) : ℝ) ≤ (cy : ℝ) + 1 := by
            rw [div_le_iff₀ hz1pos, hz_cast]
            exact_mod_cast hr2
          rw [← hsub_cast] at hp1 hp2
          have hceil_rem : ⌈((yi - cy : ℤ) : ℝ) / ((z - 1 : ℕ) : ℝ)⌉ = cy + 1 := by
            rw [← hsub_cast]
            exact Int.ceil_eq_iff.mpr ⟨by push_cast; linarith [hp1], by push_cast; linarith [hp2]⟩
          rw [hceil_orig, hceil_rem]
      have hfloor_ge : ⌊(yi : ℝ) / (z : ℝ)⌋ ≤ ⌊((yi - cy : ℤ) : ℝ) / ((z - 1 : ℕ) : ℝ)⌋ := by
        refine Int.le_floor.mpr ?_
        rw [le_div_iff₀ hz1pos, hz_cast, ← hsub_cast]
        have hZ : cy * ((z : ℤ) - 1) ≤ yi - cy := by nlinarith
        have hR : ((cy * ((z : ℤ) - 1) : ℤ) : ℝ) ≤ ((yi - cy : ℤ) : ℝ) := Int.cast_le.mpr hZ
        push_cast at hR
        exact hR
      refine ⟨?_, fun t ht ↦ ?_⟩
      · change (splitLoop ((yi : ℝ) - (cy : ℝ)) (z - 1) (c' + 1)).1 = _
        rw [hsub_cast, hih.1, hceil_eq]
      · rcases List.mem_cons.mp ht with rfl | ht_mem
        · exact ⟨le_rfl, Int.floor_le_ceil _⟩
        · have ht_mem' : t ∈ (splitLoop ((yi - cy : ℤ) : ℝ) (z - 1) (c' + 1)).2.2 := by
            change t ∈ (splitLoop ((yi : ℝ) - (cy : ℝ)) (z - 1) (c' + 1)).2.2 at ht_mem
            rwa [hsub_cast] at ht_mem
          have ht_bounds := hih.2 t ht_mem'
          rw [hceil_eq] at ht_bounds
          exact ⟨hfloor_ge.trans ht_bounds.1, ht_bounds.2⟩

/-- When `y` is an integer `(yi : ℤ)` and `1 ≤ z`, `splitTokens` keeps `⌈y / z⌉` and every
emitted token lies in `[⌊y / z⌋, ⌈y / z⌉]`. -/
theorem splitTokens_int_bounds {yi : ℤ} {z : ℕ} (hz : 1 ≤ z) :
    (splitTokens (yi : ℝ) z).1 = (⌈(yi : ℝ) / (z : ℝ)⌉ : ℤ) ∧
      ∀ t ∈ (splitTokens (yi : ℝ) z).2,
        ⌊(yi : ℝ) / (z : ℝ)⌋ ≤ t ∧ t ≤ ⌈(yi : ℝ) / (z : ℝ)⌉ := by
  rw [splitTokens_def]
  exact splitLoop_int_kept_eq_ceil z z yi hz rfl

/-- First emitted token from `splitTokens y z` when `2 ≤ z` is `⌊y / z⌋`. -/
theorem splitTokens_head_eq {y : ℝ} {z : ℕ} (hz : 2 ≤ z)
    (hlen : 0 < (splitTokens y z).2.length) :
    (splitTokens y z).2.get ⟨0, hlen⟩ = ⌊y / (z : ℝ)⌋ := by
  obtain ⟨c', hc'⟩ : ∃ c', z = c' + 2 := ⟨z - 2, by omega⟩
  subst hc'
  have heq : (splitTokens y (c' + 2)).2 =
      ⌊y / ((c' + 2 : ℕ) : ℝ)⌋ ::
        (splitLoop (y - (⌊y / ((c' + 2 : ℕ) : ℝ)⌋ : ℤ)) (c' + 2 - 1) (c' + 1)).2.2 := by
    rw [splitTokens_def]
    simp [splitLoop]
  simp [List.get_eq_getElem, heq]

end SplitTokens

/-! ### Quantized Average Consensus State Machine (`algorithm_1a`) -/

section ConsensusProtocol

variable {V : Type*}

/-- State of Algorithm 2 (`algorithm_1a`, `main.tex:903-938`) on vertex set `V`. -/
structure QuantizedConsensusState (V : Type*) where
  /-- Current mass numerator `y_i` at each vertex. -/
  y : V → ℝ
  /-- Current token count `z_i ≥ 1` at each vertex. -/
  z : V → ℕ
  /-- Upper consensus estimator `M_i`. -/
  M : V → ℤ
  /-- Lower consensus estimator `m_i`. -/
  m : V → ℤ

/-- Initial state of Algorithm 2 (`main.tex:915`): `z_i = 2`, `y_i = 2 * ρ_i`,
`M_i = ⌈ρ_i⌉`, `m_i = ⌊ρ_i⌋`. -/
noncomputable def initQuantizedConsensus (ρ : V → ℝ) : QuantizedConsensusState V where
  y i := 2 * ρ i
  z _ := 2
  M i := ⌈ρ i⌉
  m i := ⌊ρ i⌋

/-- Definitional unfolding of `initQuantizedConsensus`. -/
theorem initQuantizedConsensus_def (ρ : V → ℝ) :
    initQuantizedConsensus ρ =
      ⟨fun i ↦ 2 * ρ i, fun _ ↦ 2, fun i ↦ ⌈ρ i⌉, fun i ↦ ⌊ρ i⌋⟩ := by
  unfold initQuantizedConsensus; rfl

/-- Closed in-neighborhood `N_i^- ∪ {v_i}` as a nonempty `Finset V`. -/
noncomputable def closedInNbrFinset [Fintype V] (G : Digraph V) (i : V) :
    Finset V := by
  classical
  exact Finset.univ.filter fun u : V ↦ u ∈ G.closedInNeighborhood i

/-- Self-membership in `closedInNbrFinset`. -/
theorem self_mem_closedInNbrFinset [Fintype V] (G : Digraph V) (i : V) :
    i ∈ closedInNbrFinset G i := by
  classical
  simp [closedInNbrFinset]

/-- Membership characterization for `closedInNbrFinset`. -/
@[simp, grind =]
theorem mem_closedInNbrFinset_iff [Fintype V] {G : Digraph V} {u i : V} :
    u ∈ closedInNbrFinset G i ↔ u = i ∨ G.Adj u i := by
  classical
  simp [closedInNbrFinset, Digraph.mem_closedInNeighborhood_iff]

/-- Single iteration of Algorithm 2 at 0-based step `t : ℕ` (corresponding to `λ = t + 1` in
`main.tex:917-935`, with diameter upper bound `D : ℕ`). -/
def QuantizedConsensusStep [Fintype V] [DecidableEq V] (G : Digraph V) (D t : ℕ)
    (s s' : QuantizedConsensusState V) : Prop :=
  ∃ (route : (i : V) → Fin (splitTokens (s.y i) (s.z i)).2.length → V),
    (∀ i k, route i k ∈ closedOutNbrSet G i) ∧
    (let Mbase : V → ℤ := if t % D = 0 then fun i ↦ ⌈s.y i / (s.z i : ℝ)⌉ else s.M
     let mbase : V → ℤ := if t % D = 0 then fun i ↦ ⌊s.y i / (s.z i : ℝ)⌋ else s.m
     s'.M = (fun i ↦ (closedInNbrFinset G i).sup' ⟨i, self_mem_closedInNbrFinset G i⟩ Mbase) ∧
     s'.m = (fun i ↦ (closedInNbrFinset G i).inf' ⟨i, self_mem_closedInNbrFinset G i⟩ mbase) ∧
     s'.y = (fun j ↦ (splitTokens (s.y j) (s.z j)).1 +
       ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
         if route i k = j then ((splitTokens (s.y i) (s.z i)).2.get k : ℝ) else 0) ∧
     s'.z = (fun j ↦ 1 +
       ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
         if route i k = j then 1 else 0))

/-- Definitional unfolding of `QuantizedConsensusStep`. -/
theorem QuantizedConsensusStep_def [Fintype V] [DecidableEq V] (G : Digraph V) (D t : ℕ)
    (s s' : QuantizedConsensusState V) :
    QuantizedConsensusStep G D t s s' =
      (∃ (route : (i : V) → Fin (splitTokens (s.y i) (s.z i)).2.length → V),
        (∀ i k, route i k ∈ closedOutNbrSet G i) ∧
        (let Mbase : V → ℤ := if t % D = 0 then fun i ↦ ⌈s.y i / (s.z i : ℝ)⌉ else s.M
         let mbase : V → ℤ := if t % D = 0 then fun i ↦ ⌊s.y i / (s.z i : ℝ)⌋ else s.m
         s'.M = (fun i ↦ (closedInNbrFinset G i).sup' ⟨i, self_mem_closedInNbrFinset G i⟩ Mbase) ∧
         s'.m = (fun i ↦ (closedInNbrFinset G i).inf' ⟨i, self_mem_closedInNbrFinset G i⟩ mbase) ∧
         s'.y = (fun j ↦ (splitTokens (s.y j) (s.z j)).1 +
           ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
             if route i k = j then ((splitTokens (s.y i) (s.z i)).2.get k : ℝ) else 0) ∧
         s'.z = (fun j ↦ 1 +
           ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
             if route i k = j then 1 else 0))) := by
  unfold QuantizedConsensusStep; rfl

/-- Equivalence characterization for `QuantizedConsensusStep`. -/
theorem QuantizedConsensusStep_iff [Fintype V] [DecidableEq V] {G : Digraph V} {D t : ℕ}
    {s s' : QuantizedConsensusState V} :
    QuantizedConsensusStep G D t s s' ↔
      ∃ (route : (i : V) → Fin (splitTokens (s.y i) (s.z i)).2.length → V),
        (∀ i k, route i k ∈ closedOutNbrSet G i) ∧
        (let Mbase : V → ℤ := if t % D = 0 then fun i ↦ ⌈s.y i / (s.z i : ℝ)⌉ else s.M
         let mbase : V → ℤ := if t % D = 0 then fun i ↦ ⌊s.y i / (s.z i : ℝ)⌋ else s.m
         s'.M = (fun i ↦ (closedInNbrFinset G i).sup' ⟨i, self_mem_closedInNbrFinset G i⟩ Mbase) ∧
         s'.m = (fun i ↦ (closedInNbrFinset G i).inf' ⟨i, self_mem_closedInNbrFinset G i⟩ mbase) ∧
         s'.y = (fun j ↦ (splitTokens (s.y j) (s.z j)).1 +
           ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
             if route i k = j then ((splitTokens (s.y i) (s.z i)).2.get k : ℝ) else 0) ∧
         s'.z = (fun j ↦ 1 +
           ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
             if route i k = j then 1 else 0)) := by
  rw [QuantizedConsensusStep_def]

/-- Valid execution trace of Algorithm 2 of length `T ≥ 1` terminating at step `T`
(`λ = T`, `T % D = 0`, `∀ i, s_T.M i - s_T.m i ≤ 1`) with outputs `out i = (s_T.m i : ℝ) * Δ`.
-/
structure QuantizedConsensusRun [Fintype V] [DecidableEq V]
    (G : Digraph V) (D : ℕ) (Δ : ℝ) (ρ : V → ℝ) where
  /-- Termination iteration index `T` (so stopping occurs at `λ = T`, `0 < T`). -/
  steps : ℕ
  /-- Positivity of termination time `T`. -/
  steps_pos : 0 < steps
  /-- `T` is a multiple of `D` (`λ mod D = 0`). -/
  steps_mod : steps % D = 0
  /-- Trajectory of states `s_0, ..., s_T`. -/
  traj : ℕ → QuantizedConsensusState V
  /-- Initial condition at `t = 0`. -/
  init_eq : traj 0 = initQuantizedConsensus ρ
  /-- Valid Algorithm 2 step for every `t < T`. -/
  step_valid : ∀ t, t < steps → QuantizedConsensusStep G D t (traj t) (traj (t + 1))
  /-- Stopping condition `M_i - m_i ≤ 1` at `t = T` (`main.tex:934`). -/
  stop_cond : ∀ i : V, (traj steps).M i - (traj steps).m i ≤ 1

/-- Output vector `x_out i = (s_T.m i : ℝ) * Δ` of a terminating Algorithm 2 run. -/
def QuantizedConsensusRun.out [Fintype V] [DecidableEq V] {G : Digraph V} {D : ℕ} {Δ : ℝ}
    {ρ : V → ℝ} (r : QuantizedConsensusRun G D Δ ρ) (i : V) : ℝ :=
  ((r.traj r.steps).m i : ℝ) * Δ

/-- Definitional unfolding of `QuantizedConsensusRun.out`. -/
theorem QuantizedConsensusRun.out_def [Fintype V] [DecidableEq V] {G : Digraph V} {D : ℕ} {Δ : ℝ}
    {ρ : V → ℝ} (r : QuantizedConsensusRun G D Δ ρ) (i : V) :
    r.out i = ((r.traj r.steps).m i : ℝ) * Δ := by
  unfold QuantizedConsensusRun.out; rfl

/-- Characterization of an output vector produced by some terminating run of Algorithm 2. -/
def QuantizedConsensusOutputs [Fintype V] [DecidableEq V] (G : Digraph V) (D : ℕ) (Δ : ℝ)
    (ρ : V → ℝ) (xOut : V → ℝ) : Prop :=
  ∃ r : QuantizedConsensusRun G D Δ ρ, xOut = r.out

/-- Definitional unfolding of `QuantizedConsensusOutputs`. -/
theorem QuantizedConsensusOutputs_def [Fintype V] [DecidableEq V] (G : Digraph V) (D : ℕ)
    (Δ : ℝ) (ρ : V → ℝ) (xOut : V → ℝ) :
    QuantizedConsensusOutputs G D Δ ρ xOut =
      ∃ r : QuantizedConsensusRun G D Δ ρ, xOut = r.out := by
  unfold QuantizedConsensusOutputs; rfl

end ConsensusProtocol

/-! ### Invariants and Soundness Upon Stopping -/

section ConsensusInvariants

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_fin_get_cast (l : List ℤ) :
    (∑ k : Fin l.length, (l.get k : ℝ)) = (l.map (Int.cast (R := ℝ))).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem,
      Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.map_cons, List.sum_cons]
    exact congrArg ((a : ℝ) + ·) (by simp [List.get_eq_getElem] at ih ⊢)

private lemma sum_step_y {G : Digraph V} {D t : ℕ} {s s' : QuantizedConsensusState V}
    (hstep : QuantizedConsensusStep G D t s s') :
    ∑ i : V, s'.y i = ∑ i : V, s.y i := by
  rcases hstep with ⟨route, _, _, _, hy, _⟩
  rw [hy]
  simp only [Finset.sum_add_distrib]
  have hswap : (∑ j : V, ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
      if route i k = j then ((splitTokens (s.y i) (s.z i)).2.get k : ℝ) else 0) =
      ∑ i : V, ((splitTokens (s.y i) (s.z i)).2.map (Int.cast (R := ℝ))).sum := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∀ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
        (∑ j : V, if route i k = j then
          ((splitTokens (s.y i) (s.z i)).2.get k : ℝ) else 0) =
          ((splitTokens (s.y i) (s.z i)).2.get k : ℝ) := fun k ↦ by
      simp
    simp_rw [hinner]
    exact sum_fin_get_cast _
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact splitTokens_sum (s.y i) (s.z i)

/-- Token count sum conservation across a single step of Algorithm 2. -/
theorem QuantizedConsensusStep.sum_z {G : Digraph V} {D t : ℕ} {s s' : QuantizedConsensusState V}
    (hs : ∀ i, 1 ≤ s.z i) (hstep : QuantizedConsensusStep G D t s s') :
    ∑ i : V, s'.z i = ∑ i : V, s.z i := by
  rcases hstep with ⟨route, _, _, _, _, hz⟩
  rw [hz]
  simp only [Finset.sum_add_distrib]
  have hswap : (∑ j : V, ∑ i : V, ∑ k : Fin (splitTokens (s.y i) (s.z i)).2.length,
      if route i k = j then 1 else 0) =
      ∑ i : V, (splitTokens (s.y i) (s.z i)).2.length := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    simp
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact splitTokens_length (hs i)

/-- Every node maintains `1 ≤ z_j` after a step of Algorithm 2. -/
theorem QuantizedConsensusStep.z_pos {G : Digraph V} {D t : ℕ} {s s' : QuantizedConsensusState V}
    (hstep : QuantizedConsensusStep G D t s s') (j : V) : 1 ≤ s'.z j := by
  rcases hstep with ⟨_, _, _, _, _, hz⟩
  rw [hz]
  exact Nat.le_add_right 1 _

/-- Along any `QuantizedConsensusRun`, every vertex has `1 ≤ z i` and global mass `∑ y = 2 ∑ ρ`
and `∑ z = 2 n` are exact invariants. -/
theorem QuantizedConsensusRun.mass_invariants {G : Digraph V} {D : ℕ} {Δ : ℝ} {ρ : V → ℝ}
    (r : QuantizedConsensusRun G D Δ ρ) :
    ∀ t ≤ r.steps,
      (∀ i, 1 ≤ (r.traj t).z i) ∧
      ∑ i : V, (r.traj t).y i = 2 * ∑ i : V, ρ i ∧
      ∑ i : V, (r.traj t).z i = 2 * Fintype.card V := by
  intro t ht
  induction t with
  | zero =>
    rw [r.init_eq]
    refine ⟨fun _ ↦ by norm_num [initQuantizedConsensus], ?_, ?_⟩
    · simp [initQuantizedConsensus, Finset.mul_sum]
    · simp [initQuantizedConsensus, mul_comm]
  | succ t ih =>
    obtain ⟨ihz, ihy, ihzsum⟩ := ih (by omega)
    have hstep := r.step_valid t (by omega)
    refine ⟨hstep.z_pos, ?_, ?_⟩
    · rw [sum_step_y hstep, ihy]
    · rw [hstep.sum_z ihz, ihzsum]

omit [DecidableEq V] in
private lemma mem_closedInNbr_of_dist_le_one {G : Digraph V} (hG : G.IsStronglyConnected)
    {u i : V} (hdist : G.dist u i ≤ 1) : u ∈ closedInNbrFinset G i := by
  obtain ⟨p, hlen⟩ := hG.dist_le_iff_exists_arrowWalk.mp hdist
  rw [mem_closedInNbrFinset_iff]
  cases p with
  | nil => exact Or.inl rfl
  | @cons _ _ p' e =>
    cases p' with
    | nil => exact Or.inr (Digraph.nonempty_adjHom_iff.mp ⟨e⟩)
    | cons _ _ =>
      simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons] at hlen
      omega

private lemma M_prop_along_block {G : Digraph V} (hG : G.IsStronglyConnected)
    {D : ℕ} {traj : ℕ → QuantizedConsensusState V}
    (k : ℕ) (hstep : ∀ r, r < D →
      QuantizedConsensusStep G D (k * D + r) (traj (k * D + r)) (traj (k * D + r + 1))) :
    ∀ d : ℕ, d < D →
      (∀ i u : V, G.dist u i ≤ d + 1 →
        ⌈(traj (k * D)).y u / ((traj (k * D)).z u : ℝ)⌉ ≤ (traj (k * D + d + 1)).M i) ∧
      (∀ i u : V, G.dist u i ≤ d + 1 →
        (traj (k * D + d + 1)).m i ≤ ⌊(traj (k * D)).y u / ((traj (k * D)).z u : ℝ)⌋) ∧
      (∀ i : V, (traj (k * D + d + 1)).M i ≤
        Finset.univ.sup' ⟨i, Finset.mem_univ i⟩
          (fun u ↦ ⌈(traj (k * D)).y u / ((traj (k * D)).z u : ℝ)⌉)) ∧
      (∀ i : V, Finset.univ.inf' ⟨i, Finset.mem_univ i⟩
          (fun u ↦ ⌊(traj (k * D)).y u / ((traj (k * D)).z u : ℝ)⌋) ≤
        (traj (k * D + d + 1)).m i) := by
  intro d
  induction d with
  | zero =>
    intro hd
    have hs := hstep 0 hd
    rcases hs with ⟨_, _, hM, hm, _, _⟩
    simp only [Nat.add_zero, Nat.mul_mod_left, ↓reduceIte] at hM hm ⊢
    refine ⟨fun i u hdist ↦ ?_, fun i u hdist ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [congrFun hM i]
      exact Finset.le_sup' (fun u ↦ ⌈(traj (k * D)).y u / ((traj (k * D)).z u : ℝ)⌉)
        (mem_closedInNbr_of_dist_le_one hG hdist)
    · rw [congrFun hm i]
      exact Finset.inf'_le (fun u ↦ ⌊(traj (k * D)).y u / ((traj (k * D)).z u : ℝ)⌋)
        (mem_closedInNbr_of_dist_le_one hG hdist)
    · rw [congrFun hM i]
      refine Finset.sup'_le _ _ fun u _ ↦
        Finset.le_sup' (fun v ↦ ⌈(traj (k * D)).y v / ((traj (k * D)).z v : ℝ)⌉) (Finset.mem_univ u)
    · rw [congrFun hm i]
      refine Finset.le_inf' _ _ fun u _ ↦
        Finset.inf'_le (fun v ↦ ⌊(traj (k * D)).y v / ((traj (k * D)).z v : ℝ)⌋) (Finset.mem_univ u)
  | succ d ih =>
    intro hd
    obtain ⟨ihM_lo, ihm_hi, ihM_ub, ihm_lb⟩ := ih (by omega)
    have hs := hstep (d + 1) hd
    rcases hs with ⟨_, _, hM, hm, _, _⟩
    have hmod : (k * D + (d + 1)) % D ≠ 0 := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hd]
      omega
    simp only [hmod, ite_false] at hM hm
    have heq : k * D + (d + 1) = k * D + d + 1 := by omega
    refine ⟨fun i u hdist ↦ ?_, fun i u hdist ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rw [congrFun hM i]
      obtain ⟨p, hlen⟩ := hG.dist_le_iff_exists_arrowWalk.mp hdist
      cases p with
      | nil =>
        have hself := ihM_lo i i (by simp)
        rw [← heq] at hself
        exact hself.trans (Finset.le_sup' (traj (k * D + (d + 1))).M
          (self_mem_closedInNbrFinset G i))
      | @cons v _ p' e =>
        simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons] at hlen
        have hdist_v : G.dist u v ≤ d + 1 :=
          hG.dist_le_iff_exists_arrowWalk.mpr ⟨p', by dsimp [TauCeti.ArrowWalk.length]; omega⟩
        have hv_mem : v ∈ closedInNbrFinset G i :=
          mem_closedInNbrFinset_iff.mpr (Or.inr (Digraph.nonempty_adjHom_iff.mp ⟨e⟩))
        have ihv := ihM_lo v u hdist_v
        rw [← heq] at ihv
        exact ihv.trans (Finset.le_sup' (traj (k * D + (d + 1))).M hv_mem)
    · rw [congrFun hm i]
      obtain ⟨p, hlen⟩ := hG.dist_le_iff_exists_arrowWalk.mp hdist
      cases p with
      | nil =>
        have hself := ihm_hi i i (by simp)
        rw [← heq] at hself
        exact (Finset.inf'_le (traj (k * D + (d + 1))).m
          (self_mem_closedInNbrFinset G i)).trans hself
      | @cons v _ p' e =>
        simp only [TauCeti.ArrowWalk.length, Quiver.Path.length_cons] at hlen
        have hdist_v : G.dist u v ≤ d + 1 :=
          hG.dist_le_iff_exists_arrowWalk.mpr ⟨p', by dsimp [TauCeti.ArrowWalk.length]; omega⟩
        have hv_mem : v ∈ closedInNbrFinset G i :=
          mem_closedInNbrFinset_iff.mpr (Or.inr (Digraph.nonempty_adjHom_iff.mp ⟨e⟩))
        have ihv := ihm_hi v u hdist_v
        rw [← heq] at ihv
        exact (Finset.inf'_le (traj (k * D + (d + 1))).m hv_mem).trans ihv
    · rw [congrFun hM i]
      refine Finset.sup'_le _ _ fun u _ ↦ ?_
      have ihu := ihM_ub u
      rw [← heq] at ihu
      exact ihu.trans (Finset.sup'_le _ _ fun v hv ↦
        Finset.le_sup' (fun w ↦ ⌈(traj (k * D)).y w / ((traj (k * D)).z w : ℝ)⌉) hv)
    · rw [congrFun hm i]
      refine Finset.le_inf' _ _ fun u _ ↦ ?_
      have ihu := ihm_lb u
      rw [← heq] at ihu
      exact (Finset.le_inf' _ _ fun v hv ↦
        Finset.inf'_le (fun w ↦ ⌊(traj (k * D)).y w / ((traj (k * D)).z w : ℝ)⌋) hv).trans ihu

/-- At the end of a full `D`-step consensus epoch starting at `k * D`, every node's `M_i` and `m_i`
equal the global max-ceiling and min-floor of `y_u / z_u` at `t = k * D`. -/
theorem epoch_end_consensus {G : Digraph V} (hG : G.IsStronglyConnected)
    {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {traj : ℕ → QuantizedConsensusState V} (k : ℕ)
    (hstep : ∀ r, r < D →
      QuantizedConsensusStep G D (k * D + r) (traj (k * D + r)) (traj (k * D + r + 1))) :
    ∀ i : V,
      (traj ((k + 1) * D)).M i =
        Finset.univ.sup' ⟨i, Finset.mem_univ i⟩
          (fun u ↦ ⌈(traj (k * D)).y u / ((traj (k * D)).z u : ℝ)⌉) ∧
      (traj ((k + 1) * D)).m i =
        Finset.univ.inf' ⟨i, Finset.mem_univ i⟩
          (fun u ↦ ⌊(traj (k * D)).y u / ((traj (k * D)).z u : ℝ)⌋) := by
  have hblk := M_prop_along_block hG k hstep (D - 1) (by omega)
  have heq : k * D + (D - 1) + 1 = (k + 1) * D := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  intro i
  rw [← heq]
  refine ⟨le_antisymm (hblk.2.2.1 i) ?_, le_antisymm ?_ (hblk.2.2.2 i)⟩
  · refine Finset.sup'_le _ _ fun u _ ↦ ?_
    exact hblk.1 i u ((hG.dist_le_diam u i).trans (hDiam.trans (by omega)))
  · refine Finset.le_inf' _ _ fun u _ ↦ ?_
    exact hblk.2.1 i u ((hG.dist_le_diam u i).trans (hDiam.trans (by omega)))

/-- At the termination of any `QuantizedConsensusRun`, all nodes agree on the exact same output
when `G.IsStronglyConnected`, `0 < D`, and `G.diam ≤ D`. -/
theorem QuantizedConsensusRun.out_eq {G : Digraph V} (hG : G.IsStronglyConnected)
    {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D) {Δ : ℝ} {ρ : V → ℝ}
    (r : QuantizedConsensusRun G D Δ ρ) (i j : V) :
    r.out i = r.out j := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero r.steps_mod
  have hk_pos : 0 < k := by
    have := r.steps_pos
    rw [hk] at this
    exact Nat.pos_of_mul_pos_left this
  let k0 := k - 1
  have hr_eq : r.steps = (k0 + 1) * D := by
    rw [hk]
    have : k = k0 + 1 := by omega
    rw [this, mul_comm]
  have hstep : ∀ t, t < D →
      QuantizedConsensusStep G D (k0 * D + t) (r.traj (k0 * D + t)) (r.traj (k0 * D + t + 1)) := by
    intro t ht
    exact r.step_valid (k0 * D + t) (by rw [hr_eq]; nlinarith)
  have hi := (epoch_end_consensus hG hD hDiam k0 hstep i).2
  have hj := (epoch_end_consensus hG hD hDiam k0 hstep j).2
  rw [QuantizedConsensusRun.out_def, QuantizedConsensusRun.out_def, hr_eq, hi, hj]

/-- Exact consensus average error bound upon stopping (`main.tex:992`):
`0 ≤ (1 / n) * ∑ u, symMidRiseQuant Δ (z_in u) - r.out i ≤ Δ` whenever `0 < Δ` and
`ρ u = symMidRiseQuant Δ (z_in u) / Δ`. -/
theorem QuantizedConsensusRun.avg_sub_out_bounds [Nonempty V] {G : Digraph V}
    (hG : G.IsStronglyConnected) {D : ℕ} (hD : 0 < D) (hDiam : G.diam ≤ D)
    {Δ : ℝ} (hΔ : 0 < Δ) (z_in : V → ℝ)
    (r : QuantizedConsensusRun G D Δ (fun u ↦ symMidRiseQuant Δ (z_in u) / Δ)) (i : V) :
    0 ≤ (1 / (Fintype.card V : ℝ)) * (∑ u : V, symMidRiseQuant Δ (z_in u)) - r.out i ∧
      (1 / (Fintype.card V : ℝ)) * (∑ u : V, symMidRiseQuant Δ (z_in u)) - r.out i ≤ Δ := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero r.steps_mod
  have hk_pos : 0 < k := by
    have := r.steps_pos
    rw [hk] at this
    exact Nat.pos_of_mul_pos_left this
  let k0 := k - 1
  have hr_eq : r.steps = (k0 + 1) * D := by
    rw [hk]
    have : k = k0 + 1 := by omega
    rw [this, mul_comm]
  have hstep : ∀ t, t < D →
      QuantizedConsensusStep G D (k0 * D + t) (r.traj (k0 * D + t)) (r.traj (k0 * D + t + 1)) :=
    fun t ht ↦ r.step_valid (k0 * D + t) (by rw [hr_eq]; nlinarith)
  have hcons := epoch_end_consensus hG hD hDiam k0 hstep i
  have hstop := r.stop_cond i
  rw [hr_eq] at hstop
  set mVal := (r.traj ((k0 + 1) * D)).m i
  set MVal := (r.traj ((k0 + 1) * D)).M i
  have hM_le : MVal ≤ mVal + 1 := by omega
  have hinv := r.mass_invariants (k0 * D) (by rw [hr_eq]; nlinarith)
  obtain ⟨hz_pos, hy_sum, hz_sum⟩ := hinv
  have hbounds : ∀ u : V,
      (mVal : ℝ) * ((r.traj (k0 * D)).z u : ℝ) ≤ (r.traj (k0 * D)).y u ∧
      (r.traj (k0 * D)).y u ≤ ((mVal + 1 : ℤ) : ℝ) * ((r.traj (k0 * D)).z u : ℝ) := by
    intro u
    have hz_u : (0 : ℝ) < ((r.traj (k0 * D)).z u : ℝ) := Nat.cast_pos.mpr (hz_pos u)
    have hm_u : mVal ≤ ⌊(r.traj (k0 * D)).y u / ((r.traj (k0 * D)).z u : ℝ)⌋ := by
      rw [hcons.2]
      exact Finset.inf'_le (fun v ↦ ⌊(r.traj (k0 * D)).y v / ((r.traj (k0 * D)).z v : ℝ)⌋)
        (Finset.mem_univ u)
    have hM_u : ⌈(r.traj (k0 * D)).y u / ((r.traj (k0 * D)).z u : ℝ)⌉ ≤ MVal := by
      rw [hcons.1]
      exact Finset.le_sup' (fun v ↦ ⌈(r.traj (k0 * D)).y v / ((r.traj (k0 * D)).z v : ℝ)⌉)
        (Finset.mem_univ u)
    have h1 : (mVal : ℝ) ≤ (r.traj (k0 * D)).y u / ((r.traj (k0 * D)).z u : ℝ) :=
      (Int.cast_le.mpr hm_u).trans (Int.floor_le _)
    have h2 : (r.traj (k0 * D)).y u / ((r.traj (k0 * D)).z u : ℝ) ≤ ((mVal + 1 : ℤ) : ℝ) :=
      Int.ceil_le.mp (hM_u.trans hM_le)
    exact ⟨(le_div_iff₀ hz_u).mp h1, (div_le_iff₀ hz_u).mp h2⟩
  have hsum_lo : (mVal : ℝ) * (∑ u : V, ((r.traj (k0 * D)).z u : ℝ)) ≤
      ∑ u : V, (r.traj (k0 * D)).y u := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ ↦ (hbounds u).1
  have hsum_hi : ∑ u : V, (r.traj (k0 * D)).y u ≤
      ((mVal + 1 : ℤ) : ℝ) * (∑ u : V, ((r.traj (k0 * D)).z u : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ ↦ (hbounds u).2
  have hz_sumR : (∑ u : V, ((r.traj (k0 * D)).z u : ℝ)) = 2 * (Fintype.card V : ℝ) := by
    exact_mod_cast hz_sum
  rw [hz_sumR, hy_sum] at hsum_lo hsum_hi
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h2n_pos : (0 : ℝ) < 2 * (Fintype.card V : ℝ) := by positivity
  have havg_sum : (∑ u : V, symMidRiseQuant Δ (z_in u)) =
      (∑ u : V, symMidRiseQuant Δ (z_in u) / Δ) * Δ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [div_mul_cancel₀ _ hΔ.ne']
  have hrho_lo : (mVal : ℝ) ≤ (1 / (Fintype.card V : ℝ)) *
      (∑ u : V, symMidRiseQuant Δ (z_in u) / Δ) := by
    have : (mVal : ℝ) * (2 * Fintype.card V) ≤ 2 * ∑ u : V, symMidRiseQuant Δ (z_in u) / Δ :=
      hsum_lo
    have hdiv := (le_div_iff₀ h2n_pos).mpr this
    convert hdiv using 1
    field_simp [hn_pos.ne']
  have hrho_hi : (1 / (Fintype.card V : ℝ)) * (∑ u : V, symMidRiseQuant Δ (z_in u) / Δ) ≤
      (mVal : ℝ) + 1 := by
    have : 2 * ∑ u : V, symMidRiseQuant Δ (z_in u) / Δ ≤
        ((mVal : ℝ) + 1) * (2 * Fintype.card V) := by
      push_cast at hsum_hi; exact hsum_hi
    have hdiv := (div_le_iff₀ h2n_pos).mpr this
    convert hdiv using 1
    field_simp [hn_pos.ne']
  have hout_eq : r.out i = (mVal : ℝ) * Δ := by
    rw [QuantizedConsensusRun.out_def, hr_eq]
  rw [hout_eq, havg_sum, ← mul_assoc, mul_comm (1 / (Fintype.card V : ℝ)) _, mul_assoc]
  have hmul_lo := mul_le_mul_of_nonneg_right hrho_lo hΔ.le
  have hmul_hi := mul_le_mul_of_nonneg_right hrho_hi hΔ.le
  constructor <;> linarith

end ConsensusInvariants

end Papers.arxiv_2504_16477
