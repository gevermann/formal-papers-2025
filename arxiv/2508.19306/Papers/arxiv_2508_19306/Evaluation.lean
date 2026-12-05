module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeroen Gardeyn, Tony Wauters, "A
   goal-driven ruin and recreate heuristic for the 2D variable-sized bin packing problem with
   guillotine constraints", arXiv:2508.19306, https://arxiv.org/abs/2508.19306, DOI:
   https://doi.org/10.1016/j.ejor.2021.11.031. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19306.Recreate
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evaluation, Late-Acceptance Hill-Climbing, GDRR Main Loop, and Non-Vacuity Witnesses

Formalization of Sections 4.4–4.5, Equation (4), Algorithm 3 (`alg:GDRR`, `main.tex:451-589`),
and Section 5.1 parameter admissibility (`main.tex:599-640`) of `arXiv:2508.19306`, together with
concrete non-degenerate intended-domain witnesses.

## Main definitions

* `Solution.leftoverValueSum`, `compareSolutions`: Total leftover value `v_l(S)` and five-branch
  solution comparison `compare(S₁, S₂) ∈ {-1, 0, 1}` (Equation 4, `main.tex:461-479`).
* `LAHCState`, `LAHCState.init`, `LAHCState.step`: Circular-buffer Late-Acceptance Hill-Climbing
  state and acceptance/update rule (`main.tex:516-531`).
* `GDRRState`, `GDRRState.initEmpty`, `gdrrIteration`: Goal-driven tightening outer state and
  full Algorithm 3 iteration (`main.tex:505-569`).
* `MultiThreadState`, `multiThreadRecordFeasible`: Shared global bin-area limit across multiple
  threads (`main.tex:571-589`).
* `witnessInstance`, `witnessSolution1`, `witnessSolution2`: Non-degenerate `2VSBP|R|G` witness
  instance and solutions.

## Main results

* `compareSolutions_antisymm`, `compareSolutions_le_trans`, `compareSolutions_total`,
  `compareSolutions_feasible_beats_infeasible`: Equation (4) defines a total preorder in which
  every feasible solution strictly beats every infeasible solution (`main.tex:458, 482-484`).
* `compareSolutions_scale` and `LAHCState.scale_step`: Exact scale invariance of both solution
  comparison and LAHC acceptance/fitness-array updates (`main.tex:494-496`).
* `LAHCState.history_monotone`, `LAHCState.acceptedCount_step`: Every circular-buffer slot in
  LAHC is monotonically non-increasing in `compareSolutions`, and counter `i` advances iff a
  candidate is accepted (`main.tex:527-531, 556-560`).
* `gdrrIteration_preserves_invariant`, `gdrrIteration_strict_limit_drop`: Algorithm 3 preserves
  solution validity and strictly lowers the bin-area limit whenever a feasible solution is
  reached (`main.tex:128, 228, 532-537`).
* `achievableBinAreas_finite`, `no_infinite_strictly_decreasing_binAreas`: Only finitely many
  distinct total bin areas exist below any finite bound, so Algorithm 3 admits at most finitely
  many strict goal improvements.
* `multiThreadRecordFeasible_le`: Multithreaded global-limit monotonicity (`main.tex:573-579`).
* `paperDefaultParameters_admissible` and `witness_gdrr_goal_improvement`: Verification of
  Section 5.1 default parameters and joint non-vacuity of the main theorems.
-/

public section

namespace Papers.arxiv_2508_19306

/-! ### Solution quality and comparison (Equation 4, `main.tex:456-488`) -/

namespace Solution

/-- Total leftover value `v_l(S) = ∑_{n ∈ N^l_S} value(n)` across all cutting patterns in `S`
(`main.tex:467`). -/
@[expose] public noncomputable def leftoverValueSum (α : ℝ) (s : Solution) : ℝ :=
  ((s.patterns.flatMap CuttingPattern.leftovers).map (leftoverValue α)).sum

private lemma list_sum_map_mul_left_eval (a : ℝ) :
    ∀ l : List ℝ, (l.map fun x ↦ a * x).sum = a * l.sum
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, list_sum_map_mul_left_eval a xs]
    ring

/-- Uniformly scaling all lengths by `c > 0` multiplies `v_l(S)` by `(c ^ 2) ^ α`. -/
public theorem leftoverValueSum_scale (α c : ℝ) (hc : 0 < c) (s : Solution) :
    (s.scale c hc).leftoverValueSum α = (c ^ 2) ^ α * s.leftoverValueSum α := by
  unfold leftoverValueSum scale
  have hflat : (s.patterns.map (CuttingPattern.scale c hc)).flatMap CuttingPattern.leftovers =
      (s.patterns.flatMap CuttingPattern.leftovers).map (Rect.scale c hc) := by
    rw [List.flatMap_map, List.map_flatMap]
    congr 1
    funext pat
    exact PatternNode.leftovers_scale c hc pat.root
  rw [hflat, List.map_map]
  have hmap : (s.patterns.flatMap CuttingPattern.leftovers).map
      (leftoverValue α ∘ Rect.scale c hc) =
      ((s.patterns.flatMap CuttingPattern.leftovers).map (leftoverValue α)).map
        (fun x ↦ (c ^ 2) ^ α * x) := by
    rw [List.map_map]
    exact List.map_congr_left fun r _ ↦ leftoverValue_scale α c hc r
  rw [hmap, list_sum_map_mul_left_eval]

end Solution

/-- Five-branch solution comparison `compare(S₁, S₂) ∈ {-1, 0, 1}` (Equation 4,
`main.tex:469-477`): `-1` means `S₁` is strictly superior, `1` means `S₂` is strictly superior,
and `0` means equal quality. -/
@[expose] public noncomputable def compareSolutions (α : ℝ) (s₁ s₂ : Solution) : ℤ := by
  classical
  exact if s₁.excludedArea < s₂.excludedArea then -1
    else if s₂.excludedArea < s₁.excludedArea then 1
    else if s₂.leftoverValueSum α < s₁.leftoverValueSum α then -1
    else if s₁.leftoverValueSum α < s₂.leftoverValueSum α then 1
    else 0

public theorem compareSolutions_self (α : ℝ) (s : Solution) :
    compareSolutions α s s = 0 := by
  classical
  simp [compareSolutions]

public theorem compareSolutions_antisymm (α : ℝ) (s₁ s₂ : Solution) :
    compareSolutions α s₁ s₂ = - compareSolutions α s₂ s₁ := by
  classical
  unfold compareSolutions
  split_ifs <;> linarith

public theorem compareSolutions_lt_zero_iff (α : ℝ) (s₁ s₂ : Solution) :
    compareSolutions α s₁ s₂ < 0 ↔
      s₁.excludedArea < s₂.excludedArea ∨
      (s₁.excludedArea = s₂.excludedArea ∧ s₂.leftoverValueSum α < s₁.leftoverValueSum α) := by
  classical
  unfold compareSolutions
  split_ifs with h1 h2 h3 h4
  · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ by norm_num⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ by
      rcases h with hlt | ⟨heq, _⟩ <;> linarith⟩
  · have heq : s₁.excludedArea = s₂.excludedArea := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    exact ⟨fun _ ↦ Or.inr ⟨heq, h3⟩, fun _ ↦ by norm_num⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ by
      rcases h with hlt | ⟨_, hlv⟩ <;> linarith⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ by
      rcases h with hlt | ⟨_, hlv⟩ <;> linarith⟩

public theorem compareSolutions_le_zero_iff (α : ℝ) (s₁ s₂ : Solution) :
    compareSolutions α s₁ s₂ ≤ 0 ↔
      s₁.excludedArea < s₂.excludedArea ∨
      (s₁.excludedArea = s₂.excludedArea ∧ s₂.leftoverValueSum α ≤ s₁.leftoverValueSum α) := by
  classical
  unfold compareSolutions
  split_ifs with h1 h2 h3 h4
  · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ by norm_num⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ by
      rcases h with hlt | ⟨heq, _⟩ <;> linarith⟩
  · have heq : s₁.excludedArea = s₂.excludedArea := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    exact ⟨fun _ ↦ Or.inr ⟨heq, le_of_lt h3⟩, fun _ ↦ by norm_num⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ by
      rcases h with hlt | ⟨_, hlv⟩ <;> linarith⟩
  · have heq : s₁.excludedArea = s₂.excludedArea := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
    have hlv : s₂.leftoverValueSum α ≤ s₁.leftoverValueSum α := not_lt.mp h4
    exact ⟨fun _ ↦ Or.inr ⟨heq, hlv⟩, fun _ ↦ by norm_num⟩

public theorem compareSolutions_lt_trans {α : ℝ} {s₁ s₂ s₃ : Solution}
    (h12 : compareSolutions α s₁ s₂ < 0) (h23 : compareSolutions α s₂ s₃ < 0) :
    compareSolutions α s₁ s₃ < 0 := by
  rw [compareSolutions_lt_zero_iff] at h12 h23 ⊢
  rcases h12 with h1 | ⟨he1, hv1⟩ <;> rcases h23 with h2 | ⟨he2, hv2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨he1.trans he2, lt_trans hv2 hv1⟩

public theorem compareSolutions_le_trans {α : ℝ} {s₁ s₂ s₃ : Solution}
    (h12 : compareSolutions α s₁ s₂ ≤ 0) (h23 : compareSolutions α s₂ s₃ ≤ 0) :
    compareSolutions α s₁ s₃ ≤ 0 := by
  rw [compareSolutions_le_zero_iff] at h12 h23 ⊢
  rcases h12 with h1 | ⟨he1, hv1⟩ <;> rcases h23 with h2 | ⟨he2, hv2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨he1.trans he2, le_trans hv2 hv1⟩

public theorem compareSolutions_total (α : ℝ) (s₁ s₂ : Solution) :
    compareSolutions α s₁ s₂ ≤ 0 ∨ compareSolutions α s₂ s₁ ≤ 0 := by
  have h := compareSolutions_antisymm α s₁ s₂
  omega

/-- Every feasible solution strictly beats every infeasible solution (`main.tex:458, 482`). -/
public theorem compareSolutions_feasible_beats_infeasible (α : ℝ) {s₁ s₂ : Solution}
    (hf₁ : s₁.IsFeasible) (hnf₂ : ¬ s₂.IsFeasible) :
    compareSolutions α s₁ s₂ = -1 := by
  have h1 : s₁.excludedArea = 0 := (Solution.excludedArea_eq_zero_iff s₁).mpr hf₁
  have h2 : 0 < s₂.excludedArea := Solution.excludedArea_pos_of_not_feasible hnf₂
  have hlt : s₁.excludedArea < s₂.excludedArea := by linarith
  classical
  unfold compareSolutions
  simp only [hlt, ↓reduceIte]

/-- Exact scale invariance of `compareSolutions` (`main.tex:494-496`):
uniformly scaling all rectangle dimensions by any `c > 0` leaves `compare(S₁, S₂)` unchanged. -/
public theorem compareSolutions_scale (α c : ℝ) (hc : 0 < c) (s₁ s₂ : Solution) :
    compareSolutions α (s₁.scale c hc) (s₂.scale c hc) = compareSolutions α s₁ s₂ := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hca : 0 < (c ^ 2) ^ α := Real.rpow_pos_of_pos hc2 α
  classical
  unfold compareSolutions
  simp only [Solution.excludedArea_scale, Solution.leftoverValueSum_scale,
    mul_lt_mul_iff_right₀ hc2, mul_lt_mul_iff_right₀ hca]

/-! ### Late-Acceptance Hill-Climbing (LAHC, `main.tex:489-560`) -/

/-- State of the circular-buffer Late-Acceptance Hill-Climbing search (`alg:GDRR` lines 2-13,
`main.tex:516-531`). -/
@[ext]
public structure LAHCState (L : ℕ) where
  /-- Current local solution `S*`. -/
  current : Solution
  /-- Circular fitness history buffer `S_0, ..., S_{L-1}`. -/
  history : Fin L → Solution
  /-- Accepted-move counter `i` (incremented only upon acceptance, `main.tex:530, 558`). -/
  acceptedCount : ℕ

namespace LAHCState

/-- Initialize the LAHC fitness buffer with `S` everywhere and `i = 0` (`main.tex:516-520`). -/
@[expose] public def init (L : ℕ) (s : Solution) : LAHCState L where
  current := s
  history := fun _ ↦ s
  acceptedCount := 0

/-- Current circular buffer index `v = i mod L` (`main.tex:524`). -/
@[expose] public def slot {L : ℕ} (hL : 0 < L) (st : LAHCState L) : Fin L :=
  ⟨st.acceptedCount % L, Nat.mod_lt st.acceptedCount hL⟩

/-- Acceptance criterion (`main.tex:525`): `compare(S', S_v) ≤ 0 ∨ compare(S', S*) ≤ 0`. -/
@[expose] public def Accepts {L : ℕ} (α : ℝ) (hL : 0 < L) (st : LAHCState L)
    (cand : Solution) : Prop :=
  compareSolutions α cand (st.history (st.slot hL)) ≤ 0 ∨
    compareSolutions α cand st.current ≤ 0

/-- Execute lines 8-13 of Algorithm 3 (`main.tex:524-531`) on candidate solution `cand`. -/
@[expose] public noncomputable def step {L : ℕ} (α : ℝ) (hL : 0 < L) (st : LAHCState L)
    (cand : Solution) : LAHCState L := by
  classical
  let v := st.slot hL
  exact if st.Accepts α hL cand then
    let hist' := if compareSolutions α cand (st.history v) < 0 then
        Function.update st.history v cand
      else st.history
    ⟨cand, hist', st.acceptedCount + 1⟩
  else st

/-- Uniformly scale all solutions stored in an LAHC state by `c > 0`. -/
@[expose] public def scale {L : ℕ} (c : ℝ) (hc : 0 < c) (st : LAHCState L) : LAHCState L where
  current := st.current.scale c hc
  history := fun k ↦ (st.history k).scale c hc
  acceptedCount := st.acceptedCount

/-- Fitness-array monotonicity (`main.tex:527-528, 556`):
no entry of the LAHC history buffer ever worsens in `compareSolutions`. -/
public theorem history_monotone {L : ℕ} (α : ℝ) (hL : 0 < L) (st : LAHCState L)
    (cand : Solution) (k : Fin L) :
    compareSolutions α ((st.step α hL cand).history k) (st.history k) ≤ 0 := by
  classical
  unfold step
  dsimp only
  split_ifs with hacc hlt
  · by_cases hk : k = st.slot hL
    · subst hk
      simp only [Function.update_self]
      exact le_of_lt hlt
    · simp only [Function.update_of_ne hk, compareSolutions_self, le_refl]
  · simp only [compareSolutions_self, le_refl]
  · simp only [compareSolutions_self, le_refl]

/-- Counter-increment invariant (`main.tex:530, 558-560`):
counter `i` increments by 1 upon acceptance and the entire state stays fixed upon rejection. -/
public theorem acceptedCount_step {L : ℕ} (α : ℝ) (hL : 0 < L) (st : LAHCState L)
    (cand : Solution) :
    (st.Accepts α hL cand → (st.step α hL cand).acceptedCount = st.acceptedCount + 1 ∧
      (st.step α hL cand).current = cand) ∧
    (¬ st.Accepts α hL cand → st.step α hL cand = st) := by
  classical
  refine ⟨fun hacc ↦ ?_, fun hrej ↦ ?_⟩
  · unfold step
    dsimp only
    simp only [hacc, ↓reduceIte, and_self]
  · unfold step
    dsimp only
    simp only [hrej, ↓reduceIte]

/-- Exact scale invariance of the LAHC transition (`main.tex:494-496`):
uniformly scaling all rectangle dimensions commutes with `LAHCState.step`. -/
public theorem scale_step {L : ℕ} (α c : ℝ) (hc : 0 < c) (hL : 0 < L) (st : LAHCState L)
    (cand : Solution) :
    (st.scale c hc).step α hL (cand.scale c hc) = (st.step α hL cand).scale c hc := by
  classical
  have hslot : (st.scale c hc).slot hL = st.slot hL := rfl
  have hacc : (st.scale c hc).Accepts α hL (cand.scale c hc) ↔ st.Accepts α hL cand := by
    rw [Accepts, Accepts, hslot]
    simp only [scale, compareSolutions_scale]
  unfold step
  dsimp only
  rw [hacc, hslot]
  by_cases ha : st.Accepts α hL cand
  · simp only [ha, ↓reduceIte, scale, compareSolutions_scale]
    split_ifs with hlt
    · apply LAHCState.ext
      · rfl
      · funext k
        by_cases hk : k = st.slot hL
        · subst hk; simp
        · simp [Function.update_of_ne hk]
      · rfl
    · rfl
  · simp only [ha, ↓reduceIte]

/-- Preservation of validity, non-empty patterns, and strict bin-area limit across LAHC steps. -/
public theorem step_preserves_valid {inst : Instance} {aLim : WithTop ℝ} {L : ℕ}
    (α : ℝ) (hL : 0 < L) {st : LAHCState L} {cand : Solution}
    (hcur : st.current.ValidFor inst ∧ st.current.AllNonEmpty ∧
      (st.current.totalBinArea : WithTop ℝ) < aLim)
    (hhist : ∀ k : Fin L, (st.history k).ValidFor inst ∧ (st.history k).AllNonEmpty ∧
      ((st.history k).totalBinArea : WithTop ℝ) < aLim)
    (hcand : cand.ValidFor inst ∧ cand.AllNonEmpty ∧ (cand.totalBinArea : WithTop ℝ) < aLim) :
    ((st.step α hL cand).current.ValidFor inst ∧ (st.step α hL cand).current.AllNonEmpty ∧
      ((st.step α hL cand).current.totalBinArea : WithTop ℝ) < aLim) ∧
    (∀ k : Fin L, ((st.step α hL cand).history k).ValidFor inst ∧
      ((st.step α hL cand).history k).AllNonEmpty ∧
      (((st.step α hL cand).history k).totalBinArea : WithTop ℝ) < aLim) := by
  classical
  unfold step
  dsimp only
  split_ifs with hacc hlt
  · refine ⟨hcand, fun k ↦ ?_⟩
    by_cases hk : k = st.slot hL
    · subst hk; simpa only [Function.update_self] using hcand
    · simpa only [Function.update_of_ne hk] using hhist k
  · exact ⟨hcand, hhist⟩
  · exact ⟨hcur, hhist⟩

end LAHCState

/-! ### Goal-driven tightening and Algorithm 3 (`alg:GDRR`, `main.tex:505-570`) -/

/-- Full outer state of Algorithm 3 (`alg:GDRR`, `main.tex:505-542`):
the active LAHC state, the current bin-area limit `A_lim : WithTop ℝ` (initialized to `⊤ = ∞`
per `main.tex:568`), and the best complete solution `S_best` discovered so far. -/
@[ext]
public structure GDRRState (L : ℕ) where
  /-- Current LAHC search state. -/
  lahc : LAHCState L
  /-- Current upper bound `A_lim` on allowed total bin area (`⊤` represents `∞`). -/
  areaLimit : WithTop ℝ
  /-- Best feasible solution found so far (`none` before the first complete solution). -/
  best : Option Solution

namespace GDRRState

/-- Initial GDRR state starting from the empty solution `S = (∅, items)` with `A_lim = ∞`
(`main.tex:568-569`). -/
@[expose] public def initEmpty (inst : Instance) (L : ℕ) : GDRRState L where
  lahc := LAHCState.init L (Solution.emptySolution inst)
  areaLimit := ⊤
  best := none

/-- Global invariant maintained across every iteration of Algorithm 3 (`main.tex:521-539`):
active solutions in `lahc` are valid, have non-empty patterns, and stay strictly below
`areaLimit` (unless `areaLimit = 0`, which occurs only when `inst.items = []`), and any
recorded `best` solution is valid, feasible, and achieves `totalBinArea = areaLimit`. -/
public structure Invariant (inst : Instance) {L : ℕ} (st : GDRRState L) : Prop where
  /-- Current limit is nonnegative (always strictly positive whenever `inst.items ≠ []`). -/
  limit_nonneg : (0 : WithTop ℝ) ≤ st.areaLimit
  /-- If `best` is recorded, it is valid, feasible, and its bin area equals `areaLimit`. -/
  best_spec : ∀ sb, st.best = some sb →
    sb.ValidFor inst ∧ sb.IsFeasible ∧ (sb.totalBinArea : WithTop ℝ) = st.areaLimit
  /-- Current LAHC solution is valid with non-empty patterns. -/
  current_valid : st.lahc.current.ValidFor inst ∧ st.lahc.current.AllNonEmpty
  /-- Every history entry is valid with non-empty patterns. -/
  history_valid : ∀ k, (st.lahc.history k).ValidFor inst ∧ (st.lahc.history k).AllNonEmpty
  /-- Whenever `areaLimit > 0`, all solutions in `lahc` satisfy `totalBinArea < areaLimit`. -/
  below_limit : (0 : WithTop ℝ) < st.areaLimit →
    (st.lahc.current.totalBinArea : WithTop ℝ) < st.areaLimit ∧
    ∀ k, ((st.lahc.history k).totalBinArea : WithTop ℝ) < st.areaLimit

/-- Starting Algorithm 3 from the empty solution with `A_lim = ∞` satisfies `Invariant`
without needing a separate constructive initialization phase (`main.tex:568-569`). -/
public theorem initEmpty_invariant (inst : Instance) (L : ℕ) :
    (initEmpty inst L).Invariant inst := by
  refine ⟨le_top, fun _ h ↦ by simp [initEmpty] at h, ?_, ?_, ?_⟩
  · exact ⟨Solution.emptySolution_validFor inst, Solution.allNonEmpty_emptySolution inst⟩
  · intro _
    exact ⟨Solution.emptySolution_validFor inst, Solution.allNonEmpty_emptySolution inst⟩
  · intro _
    exact ⟨WithTop.coe_lt_top _, fun _ ↦ WithTop.coe_lt_top _⟩

/-- One full iteration of Algorithm 3 (`alg:GDRR` lines 6-18, `main.tex:522-537`):
ruin `S*`, recreate under `A_lim`, apply LAHC acceptance/history update, and if the resulting
`S*` is feasible (`E* = ∅`), record `S_best`, tighten `A'_lim ← ∑_{c ∈ C*} A_c`, ruin with
`μ = 0` (`i = 0`), and reinitialize LAHC for the tighter goal. -/
public noncomputable def iteration {inst : Instance} {L : ℕ}
    (α : ℝ) (hL : 0 < L)
    (ruinOracle : Solution.RuinOracle)
    (recreateOracle : ∀ aLim, RecreateOracle inst aLim)
    (removeBudget : ℕ)
    (st : GDRRState L) (hne : st.lahc.current.AllNonEmpty) : GDRRState L := by
  classical
  exact if (0 : WithTop ℝ) < st.areaLimit then
    let sRuin := Solution.ruinLoop ruinOracle st.areaLimit removeBudget st.lahc.current hne
    let sCand := recreate (recreateOracle st.areaLimit) sRuin
    let lahc' := st.lahc.step α hL sCand
    if lahc'.current.IsFeasible then
      let sBest := lahc'.current
      let aLim' : WithTop ℝ := (sBest.totalBinArea : WithTop ℝ)
      let sNext := if hne' : sBest.AllNonEmpty then
          Solution.ruinLoop ruinOracle aLim' 0 sBest hne'
        else sBest
      ⟨LAHCState.init L sNext, aLim', some sBest⟩
    else
      ⟨lahc', st.areaLimit, st.best⟩
  else st

/-- Every iteration of Algorithm 3 preserves `GDRRState.Invariant inst` (`main.tex:521-539`):
recorded best solutions are always valid feasible guillotine packings achieving `areaLimit`,
and active solutions remain valid, non-empty, and strictly below any positive `areaLimit`. -/
public theorem iteration_preserves_invariant {inst : Instance} {L : ℕ}
    (α : ℝ) (hL : 0 < L)
    (ruinOracle : Solution.RuinOracle)
    (recreateOracle : ∀ aLim, RecreateOracle inst aLim)
    (removeBudget : ℕ)
    {st : GDRRState L} (hinv : st.Invariant inst) :
    (st.iteration α hL ruinOracle recreateOracle removeBudget hinv.current_valid.2).Invariant
      inst := by
  classical
  by_cases hlim : (0 : WithTop ℝ) < st.areaLimit
  · unfold iteration
    simp only [hlim, ↓reduceIte]
    set sRuin := Solution.ruinLoop ruinOracle st.areaLimit removeBudget st.lahc.current
      hinv.current_valid.2
    have hruin_v : sRuin.ValidFor inst :=
      Solution.ruinLoop_validFor ruinOracle st.areaLimit removeBudget st.lahc.current
        hinv.current_valid.2 hinv.current_valid.1
    have hruin_ne : sRuin.AllNonEmpty :=
      Solution.ruinLoop_allNonEmpty ruinOracle st.areaLimit removeBudget st.lahc.current
        hinv.current_valid.2
    have hruin_lt : (sRuin.totalBinArea : WithTop ℝ) < st.areaLimit :=
      Solution.ruinLoop_totalBinArea_lt ruinOracle hlim removeBudget st.lahc.current
        hinv.current_valid.2
    have hrec := recreate_invariants (recreateOracle st.areaLimit) hruin_v hruin_ne hruin_lt
    set sCand := recreate (recreateOracle st.areaLimit) sRuin
    have hbelow := hinv.below_limit hlim
    have hlahc := LAHCState.step_preserves_valid α hL
      ⟨hinv.current_valid.1, hinv.current_valid.2, hbelow.1⟩
      (fun k ↦ ⟨(hinv.history_valid k).1, (hinv.history_valid k).2, hbelow.2 k⟩)
      ⟨hrec.1, hrec.2.1, hrec.2.2.1⟩
    set lahc' := st.lahc.step α hL sCand
    by_cases hfeas : lahc'.current.IsFeasible
    · simp only [hfeas, ↓reduceIte]
      have hne' : lahc'.current.AllNonEmpty := hlahc.1.2.1
      simp only [hne', ↓reduceDIte]
      set aLim' : WithTop ℝ := (lahc'.current.totalBinArea : WithTop ℝ)
      set sNext := Solution.ruinLoop ruinOracle aLim' 0 lahc'.current hne'
      have hnext_v : sNext.ValidFor inst :=
        Solution.ruinLoop_validFor ruinOracle aLim' 0 lahc'.current hne' hlahc.1.1
      have hnext_ne : sNext.AllNonEmpty :=
        Solution.ruinLoop_allNonEmpty ruinOracle aLim' 0 lahc'.current hne'
      refine ⟨?_, ?_, ⟨hnext_v, hnext_ne⟩, fun _ ↦ ⟨hnext_v, hnext_ne⟩, ?_⟩
      · exact WithTop.coe_le_coe.mpr lahc'.current.totalBinArea_nonneg
      · intro sb hsb
        simp only [Option.some.injEq] at hsb
        subst hsb
        exact ⟨hlahc.1.1, hfeas, rfl⟩
      · intro hpos'
        have hlt' : (sNext.totalBinArea : WithTop ℝ) < aLim' :=
          Solution.ruinLoop_totalBinArea_lt ruinOracle hpos' 0 lahc'.current hne'
        exact ⟨hlt', fun _ ↦ hlt'⟩
    · simp only [hfeas, ↓reduceIte]
      exact ⟨hinv.limit_nonneg, hinv.best_spec,
        ⟨hlahc.1.1, hlahc.1.2.1⟩, fun k ↦ ⟨(hlahc.2 k).1, (hlahc.2 k).2.1⟩,
        fun _ ↦ ⟨hlahc.1.2.2, fun k ↦ (hlahc.2 k).2.2⟩⟩
  · unfold iteration
    simp only [hlim, ↓reduceIte]
    exact hinv

/-- Goal-driven strict improvement theorem (`main.tex:128, 228, 532-537`):
whenever Algorithm 3 reaches a complete solution (`E* = ∅`) under a positive bin-area limit,
the tightened bin-area limit is strictly smaller than the previous limit and is achieved by the
newly recorded best feasible guillotine solution. -/
public theorem iteration_strict_limit_drop {inst : Instance} {L : ℕ}
    (α : ℝ) (hL : 0 < L)
    (ruinOracle : Solution.RuinOracle)
    (recreateOracle : ∀ aLim, RecreateOracle inst aLim)
    (removeBudget : ℕ)
    {st : GDRRState L} (hinv : st.Invariant inst)
    (hlim : (0 : WithTop ℝ) < st.areaLimit)
    (hfeas : (st.lahc.step α hL
      (recreate (recreateOracle st.areaLimit)
        (Solution.ruinLoop ruinOracle st.areaLimit removeBudget st.lahc.current
          hinv.current_valid.2))).current.IsFeasible) :
    (st.iteration α hL ruinOracle recreateOracle removeBudget hinv.current_valid.2).areaLimit <
      st.areaLimit ∧
    ∃ sb,
      (st.iteration α hL ruinOracle recreateOracle removeBudget hinv.current_valid.2).best =
        some sb ∧
      sb.ValidFor inst ∧ sb.IsFeasible ∧
      (sb.totalBinArea : WithTop ℝ) =
        (st.iteration α hL ruinOracle recreateOracle removeBudget
          hinv.current_valid.2).areaLimit := by
  classical
  let sRuin := Solution.ruinLoop ruinOracle st.areaLimit removeBudget st.lahc.current
    hinv.current_valid.2
  have hruin_v := Solution.ruinLoop_validFor ruinOracle st.areaLimit removeBudget st.lahc.current
    hinv.current_valid.2 hinv.current_valid.1
  have hruin_ne := Solution.ruinLoop_allNonEmpty ruinOracle st.areaLimit removeBudget
    st.lahc.current hinv.current_valid.2
  have hruin_lt := Solution.ruinLoop_totalBinArea_lt ruinOracle hlim removeBudget st.lahc.current
    hinv.current_valid.2
  have hrec := recreate_invariants (recreateOracle st.areaLimit) hruin_v hruin_ne hruin_lt
  have hbelow := hinv.below_limit hlim
  have hlahc := LAHCState.step_preserves_valid α hL
    ⟨hinv.current_valid.1, hinv.current_valid.2, hbelow.1⟩
    (fun k ↦ ⟨(hinv.history_valid k).1, (hinv.history_valid k).2, hbelow.2 k⟩)
    ⟨hrec.1, hrec.2.1, hrec.2.2.1⟩
  unfold iteration
  simp only [hlim, hfeas, ↓reduceIte]
  exact ⟨hlahc.1.2.2, _, rfl, hlahc.1.1, hfeas, rfl⟩

/-- The bin-area limit is monotonically non-increasing across every iteration of Algorithm 3. -/
public theorem iteration_areaLimit_le {inst : Instance} {L : ℕ}
    (α : ℝ) (hL : 0 < L)
    (ruinOracle : Solution.RuinOracle)
    (recreateOracle : ∀ aLim, RecreateOracle inst aLim)
    (removeBudget : ℕ)
    {st : GDRRState L} (hinv : st.Invariant inst) :
    (st.iteration α hL ruinOracle recreateOracle removeBudget hinv.current_valid.2).areaLimit ≤
      st.areaLimit := by
  classical
  by_cases hlim : (0 : WithTop ℝ) < st.areaLimit
  · by_cases hfeas : (st.lahc.step α hL
        (recreate (recreateOracle st.areaLimit)
          (Solution.ruinLoop ruinOracle st.areaLimit removeBudget st.lahc.current
            hinv.current_valid.2))).current.IsFeasible
    · exact le_of_lt (iteration_strict_limit_drop α hL ruinOracle recreateOracle removeBudget
        hinv hlim hfeas).1
    · unfold iteration
      simp only [hlim, ↓reduceIte, hfeas, le_refl]
  · unfold iteration
    simp only [hlim, ↓reduceIte, le_refl]

end GDRRState

/-! ### Finiteness of achievable total bin areas (finite strict goal improvements) -/

/-- Set of total bin areas `≤ M` achievable by finite combinations of bins drawn from
`inst.binTypes`. -/
@[expose] public def achievableBinAreas (inst : Instance) (M : ℝ) : Set ℝ :=
  { a : ℝ | ∃ bs : List Rect, (∀ b ∈ bs, b ∈ inst.binTypes) ∧ (bs.map Rect.area).sum = a ∧
      a ≤ M }

private lemma exists_min_bin_area (inst : Instance) :
    ∃ aMin : ℝ, 0 < aMin ∧ ∀ b ∈ inst.binTypes, aMin ≤ b.area := by
  have haux : ∀ (bs : List Rect), bs ≠ [] → ∃ m : ℝ, 0 < m ∧ ∀ b ∈ bs, m ≤ b.area := by
    intro bs hbs
    induction bs with
    | nil => exact absurd rfl hbs
    | cons b rest ih =>
      cases rest with
      | nil =>
        exact ⟨b.area, b.area_pos, fun x hx ↦ by rw [List.mem_singleton.mp hx]⟩
      | cons b₂ rs =>
        rcases ih (List.cons_ne_nil _ _) with ⟨m, hm, hle⟩
        refine ⟨min b.area m, lt_min b.area_pos hm, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (hle x hmem)
  exact haux inst.binTypes inst.binTypes_nonempty

private lemma length_mul_le_sum_area (aMin : ℝ) :
    ∀ (bs : List Rect), (∀ b ∈ bs, aMin ≤ b.area) →
      (bs.length : ℝ) * aMin ≤ (bs.map Rect.area).sum
  | [], _ => by simp
  | b :: rest, hle => by
    have hb := hle b (List.mem_cons_self ..)
    have ih := length_mul_le_sum_area aMin rest (fun x hx ↦ hle x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    linarith

private lemma fin_sum_getElem_area :
    ∀ (bs : List Rect), (∑ i : Fin bs.length, (bs[i.1]'i.2).area) = (bs.map Rect.area).sum
  | [] => by simp
  | b :: rest => by
    change (∑ i : Fin (rest.length + 1), ((b :: rest)[i.1]'i.2).area) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
      List.map_cons, List.sum_cons, fin_sum_getElem_area rest]

/-- Only finitely many distinct total bin areas are achievable below any finite upper bound `M`
using bins from `inst.binTypes`. -/
public theorem achievableBinAreas_finite (inst : Instance) (M : ℝ) :
    (achievableBinAreas inst M).Finite := by
  classical
  rcases exists_min_bin_area inst with ⟨aMin, haMin, hmin⟩
  let N : ℕ := Nat.floor (max M 0 / aMin)
  have hsub : achievableBinAreas inst M ⊆
      ⋃ k ∈ Finset.range (N + 1),
        Set.range (fun f : Fin k → { b : Rect // b ∈ inst.binTypes } ↦
          ∑ i : Fin k, (f i).1.area) := by
    intro a ha
    rcases ha with ⟨bs, hbs, rfl, hleM⟩
    have hmul := length_mul_le_sum_area aMin bs (fun b hb ↦ hmin b (hbs b hb))
    have hlen_real : (bs.length : ℝ) ≤ max M 0 / aMin := by
      rw [le_div_iff₀ haMin]
      exact le_trans hmul (le_trans hleM (le_max_left M 0))
    have hlen_le : bs.length ≤ N := Nat.le_floor hlen_real
    refine Set.mem_iUnion₂.mpr ⟨bs.length, Finset.mem_range.mpr (by omega), ?_⟩
    refine ⟨fun i ↦ ⟨bs[i.1]'i.2, hbs _ (List.getElem_mem i.2)⟩, ?_⟩
    exact fin_sum_getElem_area bs
  have hfin_union : (⋃ k ∈ Finset.range (N + 1),
      Set.range (fun f : Fin k → { b : Rect // b ∈ inst.binTypes } ↦
        ∑ i : Fin k, (f i).1.area)).Finite := by
    refine (Finset.finite_toSet (Finset.range (N + 1))).biUnion fun k _ ↦ ?_
    have : Finite { b : Rect // b ∈ inst.binTypes } :=
      Finite.of_injective
        (f := fun x : { b : Rect // b ∈ inst.binTypes } ↦
          (⟨x.1, List.mem_toFinset.mpr x.2⟩ : { b : Rect // b ∈ inst.binTypes.toFinset }))
        (fun x y h ↦ Subtype.ext (by
          have hval := congrArg Subtype.val h
          exact hval))
    exact Set.finite_range _
  exact hfin_union.subset hsub

/-- No infinite strictly decreasing sequence of total bin areas can be generated by valid
solutions of an instance `inst` (Algorithm 3 can tighten its finite goal at most finitely many
times). -/
public theorem no_infinite_strictly_decreasing_binAreas (inst : Instance)
    (seq : ℕ → Solution) (hvalid : ∀ n, (seq n).ValidFor inst) :
    ¬ StrictAnti (fun n ↦ (seq n).totalBinArea) := by
  intro hanti
  have hrange : Set.range (fun n ↦ (seq n).totalBinArea) ⊆
      achievableBinAreas inst (seq 0).totalBinArea := by
    rintro _ ⟨n, rfl⟩
    refine ⟨(seq n).patterns.map CuttingPattern.bin, ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_map.mp hb with ⟨c, hc, rfl⟩
      exact (hvalid n).bins_allowed c hc
    · exact (Solution.totalBinArea_eq_map_bin_area (seq n)).symm
    · exact hanti.antitone (Nat.zero_le n)
  have hfin : (Set.range (fun n ↦ (seq n).totalBinArea)).Finite :=
    (achievableBinAreas_finite inst (seq 0).totalBinArea).subset hrange
  have hinf : (Set.range (fun n ↦ (seq n).totalBinArea)).Infinite :=
    Set.infinite_range_of_injective hanti.injective
  exact hinf hfin

/-! ### Multithreading shared global bin-area limit (`main.tex` Section 4.5, lines 571-589) -/

/-- Multithreaded GDRR state (`main.tex:571-589`): `T` independent worker threads running
separate LAHC trajectories while sharing a single global bin-area limit `globalLimit` and
global best solution `globalBest`. -/
@[ext]
public structure MultiThreadState (T L : ℕ) where
  /-- Independent per-thread LAHC states (solutions are not shared between threads). -/
  threads : Fin T → LAHCState L
  /-- Shared global bin-area limit lowered whenever any thread finds a better complete solution. -/
  globalLimit : WithTop ℝ
  /-- Best feasible solution discovered across all threads. -/
  globalBest : Option Solution

/-- Update the shared global limit and global best solution when thread `t` discovers a feasible
solution `cand` strictly improving `globalLimit` (`main.tex:573-579`). -/
@[expose] public noncomputable def multiThreadRecordFeasible {T L : ℕ}
    (st : MultiThreadState T L) (cand : Solution) : MultiThreadState T L := by
  classical
  exact if cand.IsFeasible ∧ (cand.totalBinArea : WithTop ℝ) < st.globalLimit then
    ⟨st.threads, (cand.totalBinArea : WithTop ℝ), some cand⟩
  else st

/-- Recording a feasible solution from any thread never increases `globalLimit`, strictly lowers
`globalLimit` whenever `cand` beats it, and preserves validity/optimality of `globalBest`. -/
public theorem multiThreadRecordFeasible_spec {inst : Instance} {T L : ℕ}
    {st : MultiThreadState T L} {cand : Solution} (hvc : cand.ValidFor inst)
    (hbest : ∀ sb, st.globalBest = some sb →
      sb.ValidFor inst ∧ sb.IsFeasible ∧ (sb.totalBinArea : WithTop ℝ) = st.globalLimit) :
    (multiThreadRecordFeasible st cand).globalLimit ≤ st.globalLimit ∧
    (cand.IsFeasible →
      (multiThreadRecordFeasible st cand).globalLimit ≤ (cand.totalBinArea : WithTop ℝ)) ∧
    (∀ sb, (multiThreadRecordFeasible st cand).globalBest = some sb →
      sb.ValidFor inst ∧ sb.IsFeasible ∧
      (sb.totalBinArea : WithTop ℝ) = (multiThreadRecordFeasible st cand).globalLimit) := by
  classical
  unfold multiThreadRecordFeasible
  split_ifs with h
  · refine ⟨le_of_lt h.2, fun _ ↦ le_rfl, fun sb hsb ↦ ?_⟩
    simp only [Option.some.injEq] at hsb
    subst hsb
    exact ⟨hvc, h.1, rfl⟩
  · refine ⟨le_rfl, fun hf ↦ ?_, hbest⟩
    push Not at h
    exact h hf

/-! ### Section 5.1 default parameters & joint non-vacuity witnesses (`main.tex:608-639`) -/

/-- All empirical default parameters from Section 5.1 (`main.tex:608-639`) satisfy the
theoretical preconditions of our theorems:
`α = 1.2 > 1`, `β = 0.05 ∈ (0, 1)` (with expected selected rank `20 / 19`),
`L_h ∈ {2000, 1000, 500}` all positive, and `μ ∈ {8, 6, 4}` all `≥ 1`. -/
public theorem paperDefaultParameters_admissible :
    (1 : ℝ) < (1.2 : ℝ) ∧
    (0 : ℝ) < (0.05 : ℝ) ∧ (0.05 : ℝ) < 1 ∧
    (1 - (0.05 : ℝ))⁻¹ = (20 : ℝ) / 19 ∧
    0 < 2000 ∧ 0 < 1000 ∧ 0 < 500 ∧
    1 ≤ 8 ∧ 1 ≤ 6 ∧ 1 ≤ 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Larger bin type `4 × 3` (area 12) for the non-degenerate `2VSBP|R|G` witness instance. -/
@[expose] public def witnessBinLarge : Rect := ⟨4, 3, by norm_num, by norm_num⟩

/-- Smaller bin type `3 × 2` (area 6) for the non-degenerate `2VSBP|R|G` witness instance. -/
@[expose] public def witnessBinSmall : Rect := ⟨3, 2, by norm_num, by norm_num⟩

/-- Item A (`2 × 3`, area 6) of the non-degenerate witness instance. -/
@[expose] public def witnessItemA : Rect := ⟨2, 3, by norm_num, by norm_num⟩

/-- Item B (`2 × 1`, area 2) of the non-degenerate witness instance. -/
@[expose] public def witnessItemB : Rect := ⟨2, 1, by norm_num, by norm_num⟩

/-- Item C (`2 × 2`, area 4) of the non-degenerate witness instance. -/
@[expose] public def witnessItemC : Rect := ⟨2, 2, by norm_num, by norm_num⟩

/-- Non-degenerate `2VSBP|R|G` instance with 2 distinct bin sizes (`4 × 3`, `3 × 2`) and
3 distinct items (`2 × 3`, `2 × 1`, `2 × 2`, total area 12). -/
@[expose] public def witnessInstance : Instance where
  items := [witnessItemA, witnessItemB, witnessItemC]
  binTypes := [witnessBinLarge, witnessBinSmall]
  variant := twoVSBP_R_G
  binTypes_nonempty := List.cons_ne_nil _ _
  identical_card h := by cases h

/-- First feasible solution for `witnessInstance` using two bins (`4 × 3` and `3 × 2`, total bin
area 18, utilization `66.67%`). -/
@[expose] public def witnessSolution1 : Solution where
  patterns :=
    [ ⟨witnessBinLarge,
        .cut .vertical witnessBinLarge
          [ .item witnessItemA false,
            .cut .horizontal ⟨2, 3, by norm_num, by norm_num⟩
              [ .item witnessItemB false,
                .leftover ⟨2, 2, by norm_num, by norm_num⟩ ] ]⟩,
      ⟨witnessBinSmall,
        .cut .vertical witnessBinSmall
          [ .item witnessItemC false,
            .leftover ⟨1, 2, by norm_num, by norm_num⟩ ]⟩ ]
  excluded := []

/-- Improved feasible solution for `witnessInstance` packing all three items tightly into a
single `4 × 3` bin via a depth-2 alternating V/H tree (total bin area 12, utilization `100%`). -/
@[expose] public def witnessSolution2 : Solution where
  patterns :=
    [ ⟨witnessBinLarge,
        .cut .vertical witnessBinLarge
          [ .item witnessItemA false,
            .cut .horizontal ⟨2, 3, by norm_num, by norm_num⟩
              [ .item witnessItemB false,
                .item witnessItemC false ] ]⟩ ]
  excluded := []

/-- Joint intended-domain non-vacuity witness for `witnessInstance`, `witnessSolution1`, and
`witnessSolution2`:
both solutions are valid, non-empty, feasible guillotine packings with alternating depth-2 trees;
`witnessSolution2` strictly improves total bin area from `18` to `12`, achieves `100%`
utilization, and realizes a geometrically feasible multi-bin guillotine packing. -/
public theorem witness_solutions_valid_and_improving :
    witnessSolution1.ValidFor witnessInstance ∧
    witnessSolution1.AllNonEmpty ∧
    witnessSolution1.IsFeasible ∧
    witnessSolution2.ValidFor witnessInstance ∧
    witnessSolution2.AllNonEmpty ∧
    witnessSolution2.IsFeasible ∧
    witnessSolution2.totalBinArea < witnessSolution1.totalBinArea ∧
    witnessSolution2.utilization = 100 := by
  have hv1 : witnessSolution1.ValidFor witnessInstance := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      simp only [witnessSolution1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> simp [witnessInstance]
    · intro c hc
      simp only [witnessSolution1, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · refine ⟨rfl, fun _ h ↦ by simp at h, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
        · refine ⟨fun h ↦ (nomatch h), ⟨fun _ h ↦ by injection h, List.cons_ne_nil _ _,
            ⟨fun h ↦ (nomatch h), trivial, trivial⟩, ?_, ?_⟩, trivial⟩
          · simp [witnessItemB]; norm_num
          · intro x hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl <;> rfl
        · simp [witnessItemA, witnessBinLarge]; norm_num
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> rfl
      · refine ⟨rfl, fun _ h ↦ by simp at h, List.cons_ne_nil _ _,
          ⟨fun h ↦ (nomatch h), trivial, trivial⟩, ?_, ?_⟩
        · simp [witnessItemC, witnessBinSmall]; norm_num
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> rfl
    · simp only [witnessSolution1, witnessInstance, List.flatMap_cons, List.flatMap_nil,
        CuttingPattern.items_mk, PatternNode.items_cut, PatternNode.items_item,
        PatternNode.items_leftover, List.append_nil]
      exact List.Perm.refl _
  have hv2 : witnessSolution2.ValidFor witnessInstance := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      simp only [witnessSolution2, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      simp [witnessInstance]
    · intro c hc
      simp only [witnessSolution2, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl
      refine ⟨rfl, fun _ h ↦ by simp at h, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
      · refine ⟨fun h ↦ (nomatch h), ⟨fun _ h ↦ by injection h, List.cons_ne_nil _ _,
          ⟨fun h ↦ (nomatch h), fun h ↦ (nomatch h), trivial⟩, ?_, ?_⟩, trivial⟩
        · simp [witnessItemB, witnessItemC]; norm_num
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> rfl
      · simp [witnessItemA, witnessBinLarge]; norm_num
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> rfl
    · simp only [witnessSolution2, witnessInstance, List.flatMap_cons, List.flatMap_nil,
        CuttingPattern.items_mk, PatternNode.items_cut, PatternNode.items_item,
        List.append_nil]
      exact List.Perm.refl _
  have hne1 : witnessSolution1.AllNonEmpty := by
    intro c hc
    simp only [witnessSolution1, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simp
  have hne2 : witnessSolution2.AllNonEmpty := by
    intro c hc
    simp only [witnessSolution2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    simp
  have harea : witnessSolution2.totalBinArea < witnessSolution1.totalBinArea := by
    simp only [witnessSolution1, witnessSolution2, Solution.totalBinArea_mk, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, witnessBinLarge, witnessBinSmall,
      Rect.area_mk]
    norm_num
  have hutil : witnessSolution2.utilization = 100 := by
    have hbounds := hv2.utilization_bounds (by simp [witnessSolution2])
    refine hbounds.2.2.mpr ?_
    intro c hc
    simp only [witnessSolution2, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl
    simp
  exact ⟨hv1, hne1, rfl, hv2, hne2, rfl, harea, hutil⟩

/-- Starting GDRR state for the concrete goal-improvement witness on `witnessInstance`. -/
@[expose] public def witnessStartState : GDRRState 2 :=
  ⟨LAHCState.init 2 (witnessSolution1.ruinRemoveStep 1 []), (18 : ℝ), some witnessSolution1⟩

/-- Concrete non-vacuity witness of an Algorithm 3 (`GDRRState.iteration`) goal-tightening
transition on `witnessInstance`: starting with `areaLimit = 18` (from `witnessSolution1`),
ruining pattern 1 (`witnessBinSmall`) and recreating `witnessItemC` into the `2 × 2` leftover
of pattern 0 (`witnessBinLarge`) yields `witnessSolution2` and strictly drops `areaLimit`
from `18` to `12`. -/
public theorem witness_gdrr_goal_improvement :
    witnessStartState.Invariant witnessInstance ∧
    ∃ (ro : Solution.RuinOracle) (rco : ∀ aLim, RecreateOracle witnessInstance aLim),
      (witnessStartState.iteration 1.2 (by omega) ro rco 0
        (Solution.ruinRemoveStep_allNonEmpty
          witness_solutions_valid_and_improving.2.1 1 [])).Invariant witnessInstance ∧
      (witnessStartState.iteration 1.2 (by omega) ro rco 0
        (Solution.ruinRemoveStep_allNonEmpty
          witness_solutions_valid_and_improving.2.1 1 [])).areaLimit =
        ((12 : ℝ) : WithTop ℝ) ∧
      (witnessStartState.iteration 1.2 (by omega) ro rco 0
        (Solution.ruinRemoveStep_allNonEmpty
          witness_solutions_valid_and_improving.2.1 1 [])).areaLimit <
        witnessStartState.areaLimit := by
  classical
  have hw := witness_solutions_valid_and_improving
  let sHalf := witnessSolution1.ruinRemoveStep 1 []
  have hHalf_v : sHalf.ValidFor witnessInstance :=
    Solution.ruinRemoveStep_validFor hw.1 1 []
  have hHalf_ne : sHalf.AllNonEmpty :=
    Solution.ruinRemoveStep_allNonEmpty hw.2.1 1 []
  have hsHalf_eq : sHalf =
      ⟨[⟨witnessBinLarge,
          .cut .vertical witnessBinLarge
            [ .item witnessItemA false,
              .cut .horizontal ⟨2, 3, by norm_num, by norm_num⟩
                [ .item witnessItemB false,
                  .leftover ⟨2, 2, by norm_num, by norm_num⟩ ] ]⟩],
        [witnessItemC]⟩ := by
    simp only [sHalf, witnessSolution1, Solution.ruinRemoveStep_succ_patterns,
      Solution.ruinRemoveStep_zero_root, CuttingPattern.items_mk, PatternNode.items_cut,
      PatternNode.items_item, PatternNode.items_leftover, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.nil_append]
  have hHalf_area : sHalf.totalBinArea = 12 := by
    rw [hsHalf_eq]
    simp only [Solution.totalBinArea_mk, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, witnessBinLarge, Rect.area_mk]
    norm_num
  have hSol1_area : witnessSolution1.totalBinArea = 18 := by
    simp only [witnessSolution1, Solution.totalBinArea_mk, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, witnessBinLarge, witnessBinSmall, Rect.area_mk]
    norm_num
  have hinv0 : witnessStartState.Invariant witnessInstance := by
    refine ⟨WithTop.coe_le_coe.mpr (by norm_num), ?_, ⟨hHalf_v, hHalf_ne⟩,
      fun _ ↦ ⟨hHalf_v, hHalf_ne⟩, ?_⟩
    · intro sb hsb
      simp only [witnessStartState, Option.some.injEq] at hsb
      subst hsb
      exact ⟨hw.1, hw.2.2.1, by rw [hSol1_area]; rfl⟩
    · intro _
      have h12 : (sHalf.totalBinArea : WithTop ℝ) < ((18 : ℝ) : WithTop ℝ) := by
        rw [hHalf_area]
        exact WithTop.coe_lt_coe.mpr (by norm_num)
      exact ⟨h12, fun _ ↦ h12⟩
  refine ⟨hinv0, Solution.RuinOracle.rootFirst, ?_⟩
  let actC : RecreateAction := .insertExisting 0 [1, 1] ⟨false, .vertical⟩
  have hstep_ins : insertIntoPatterns witnessItemC ⟨false, .vertical⟩ 0 [1, 1] sHalf.patterns =
      some witnessSolution2.patterns := by
    have hfitC : (witnessItemC.orient false).FitsOriented ⟨2, 2, by norm_num, by norm_num⟩ :=
      ⟨le_rfl, le_rfl⟩
    have hexact : insertSubtree ⟨2, 2, by norm_num, by norm_num⟩ witnessItemC ⟨false, .vertical⟩ =
        .item witnessItemC false :=
      insertSubtree_exact ⟨2, 2, by norm_num, by norm_num⟩ witnessItemC ⟨false, .vertical⟩ rfl rfl
    rw [hsHalf_eq, insertIntoPatterns_zero]
    simp only [PatternNode.insertAt, PatternNode.insertAtList, hfitC, ↓reduceIte, hexact,
      PatternNode.spliceIntoCut_item,
      PatternNode.spliceIntoCut_cut_ne (by decide : CutOrientation.horizontal ≠ .vertical),
      Option.map_some, List.append_nil, witnessSolution2]
  let rco : ∀ aLim, RecreateOracle witnessInstance aLim := fun aLim ↦
    { pickItem := fun _ _ ↦ 0
      pickItem_lt := fun _ _ hne ↦ List.length_pos_of_ne_nil hne
      chooseAction := fun s e ↦
        if s = sHalf ∧ e = witnessItemC then actC else .skip
      chooseAction_valid := fun s e ↦ by
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩
          exact ⟨fun hfix ↦ (nomatch hfix), witnessSolution2.patterns, hstep_ins⟩
        · trivial }
  refine ⟨rco, ?_⟩
  have hinv1 := GDRRState.iteration_preserves_invariant 1.2 (by omega)
    Solution.RuinOracle.rootFirst rco 0 hinv0
  have hlim0 : (0 : WithTop ℝ) < witnessStartState.areaLimit :=
    WithTop.coe_lt_coe.mpr (by norm_num)
  have hlt18 : (witnessStartState.lahc.current.totalBinArea : WithTop ℝ) <
      witnessStartState.areaLimit := by
    change (sHalf.totalBinArea : WithTop ℝ) < ((18 : ℝ) : WithTop ℝ)
    rw [hHalf_area]
    exact WithTop.coe_lt_coe.mpr (by norm_num)
  have hne0 : witnessStartState.lahc.current.AllNonEmpty := hHalf_ne
  have hruin_eq : Solution.ruinLoop Solution.RuinOracle.rootFirst witnessStartState.areaLimit 0
      witnessStartState.lahc.current hne0 = sHalf :=
    Solution.ruinLoop_zero_of_lt Solution.RuinOracle.rootFirst hne0 hlt18
  have hex_sHalf : sHalf.excluded = [witnessItemC] := by rw [hsHalf_eq]
  have hrec_eq : recreate (rco witnessStartState.areaLimit) sHalf = witnessSolution2 := by
    rw [recreate_singleton (rco witnessStartState.areaLimit) hex_sHalf]
    dsimp only [rco]
    simp only [and_self, ↓reduceIte, actC]
    rw [recreateApply_insertExisting_some hstep_ins, hex_sHalf, eraseFirstRect_singleton]
    rfl
  have hacc : witnessStartState.lahc.Accepts 1.2 (by omega) witnessSolution2 := by
    right
    have hbeat := compareSolutions_feasible_beats_infeasible 1.2 (s₁ := witnessSolution2)
      (s₂ := sHalf) rfl
      (Solution.not_isFeasible_of_excluded_ne_nil (by rw [hex_sHalf]; exact List.cons_ne_nil _ _))
    change compareSolutions 1.2 witnessSolution2 sHalf ≤ 0
    omega
  have hstep_cur : (witnessStartState.lahc.step 1.2 (by omega)
      (recreate (rco witnessStartState.areaLimit)
        (Solution.ruinLoop Solution.RuinOracle.rootFirst witnessStartState.areaLimit 0
          witnessStartState.lahc.current hne0))).current =
      witnessSolution2 := by
    rw [hruin_eq, hrec_eq]
    exact (LAHCState.acceptedCount_step 1.2 (by omega) witnessStartState.lahc
      witnessSolution2).1 hacc |>.2
  have hst1_lim :
      (witnessStartState.iteration 1.2 (by omega) Solution.RuinOracle.rootFirst rco 0
        hne0).areaLimit = ((12 : ℝ) : WithTop ℝ) := by
    unfold GDRRState.iteration
    simp only [hlim0, ↓reduceIte, hstep_cur, hw.2.2.2.2.2.1]
    have h12 : witnessSolution2.totalBinArea = 12 := by
      simp only [witnessSolution2, Solution.totalBinArea_mk, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, witnessBinLarge, Rect.area_mk]
      norm_num
    rw [h12]
  refine ⟨hinv1, hst1_lim, ?_⟩
  rw [hst1_lim]
  exact WithTop.coe_lt_coe.mpr (by norm_num)

end Papers.arxiv_2508_19306
