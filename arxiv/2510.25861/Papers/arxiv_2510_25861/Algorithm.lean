module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Coester, Tze-Yang Poon, "Online
   3-Taxi on General Metrics", arXiv:2510.25861, https://arxiv.org/abs/2510.25861. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25861.Defs
public import Papers.arxiv_2510_25861.Tripod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The `TripodTracker` Algorithm and Interval Invariant

This module formalizes Algorithm 1 (`TripodTracker`, `main.tex:195-233`) and Claim
`cl:intervalInvariant` (`main.tex:244-256`) from Section 3.3 of Christian Coester and
Tze-Yang Poon, *Online 3-Taxi on General Metrics* (`arXiv:2510.25861`).

## Main definitions

- `SpeedParams`: movement speed parameters `a ∈ (0, 1)` and `b > 0`.
- `TrackerState`, `ValidState`, `initState`: online taxi state `(x₁, x₂, x₃, ℓ₂, ℓ₃)` and the
  disjoint-interval invariant `0 ≤ ℓ₂ ∧ 0 ≤ ℓ₃ ∧ ℓ₂ + ℓ₃ ≤ d(x₂, x₃)`.
- `pointOnTripodPath`: canonical placement of interval endpoints `q₂, q₃` along the path from
  `x₂` to `x₃` inside a tripod `B(x₂, x₃, z)`.
- `phaseITraj`, `phaseIStep`, `phaseIITraj2`, `phaseIITraj3`, `phaseIIStep`, `movePhase`:
  exact piecewise-linear continuous movement (Algorithm 1, lines 204–218).
- `reorgIdx`, `reorgPhase`, `relocPhase`: reorganization (lines 219–229) and relocation
  (line 230).
- `tripodTrackerRunner`, `tripodTrackerAlg`: `TripodTracker` as a virtual runner in
  `BoundedContinuousFunction S ℝ` and its deferred deterministic online algorithm on any
  metric space `S`.

## Main results

- `intervalInvariant_tripodPath`: geometric order `x₂ → q₂ → q₃ → x₃` along `B(x₂, x₃)`.
- `phaseITraj_valid`, `phaseIITraj2_valid`, `phaseIITraj3_valid`, `reorgPhase_valid`:
  **Claim `cl:intervalInvariant`** (`main.tex:244-256`) at every instant during continuous
  movement and after reorganization.
- `movePhase_reaches_r`: `movePhase` terminates with a taxi at `r`.
- `movePhase_dist_x₁_r`, `movePhase_tripleDistSum_le`: exact active-taxi progress and arc-length
  cost bound.
-/

public section

namespace Papers.arxiv_2510_25861

universe u

/-! ### Speed Parameters, Tracker State, and Interval Endpoints -/

/-- Movement speed parameters `a ∈ (0, 1)` (active taxi speed) and `b > 0` (fast passive taxi
speed bonus) of `TripodTracker` (Section 3.3, line 192). -/
@[ext]
structure SpeedParams where
  /-- Speed of the active taxi `x₁`. -/
  a : ℝ
  /-- Speed bonus of a passive taxi whose interval contains the branching point `e`. -/
  b : ℝ
  /-- Active taxi speed is positive. -/
  ha_pos : 0 < a
  /-- Active taxi speed is strictly less than `1`. -/
  ha_lt : a < 1
  /-- Passive speed bonus is positive. -/
  hb_pos : 0 < b

/-- Internal state of `TripodTracker`: taxi positions `(x₁, x₂, x₃)` (`x₁` active, `x₂, x₃`
passive) and passive interval lengths `(ℓ₂, ℓ₃)`. -/
@[ext]
structure TrackerState (E : Type u) : Type u where
  /-- Active online taxi location. -/
  x₁ : E
  /-- First passive online taxi location. -/
  x₂ : E
  /-- Second passive online taxi location. -/
  x₃ : E
  /-- Interval length `ℓ₂ = d(x₂, q₂)` for `x₂`. -/
  ℓ₂ : ℝ
  /-- Interval length `ℓ₃ = d(x₃, q₃)` for `x₃`. -/
  ℓ₃ : ℝ

/-- Extract the underlying taxi triple from a `TrackerState`. -/
def TrackerState.toTriple {E : Type u} (st : TrackerState E) : TaxiTriple E :=
  ⟨st.x₁, st.x₂, st.x₃⟩

@[simp]
theorem TrackerState.toTriple_x₁ {E : Type u} (st : TrackerState E) :
    st.toTriple.x₁ = st.x₁ := by rfl

@[simp]
theorem TrackerState.toTriple_x₂ {E : Type u} (st : TrackerState E) :
    st.toTriple.x₂ = st.x₂ := by rfl

@[simp]
theorem TrackerState.toTriple_x₃ {E : Type u} (st : TrackerState E) :
    st.toTriple.x₃ = st.x₃ := by rfl

/-- Disjoint-interval invariant: `0 ≤ ℓ₂`, `0 ≤ ℓ₃`, and `ℓ₂ + ℓ₃ ≤ d(x₂, x₃)`. -/
def ValidState {E : Type u} [PseudoMetricSpace E] (st : TrackerState E) : Prop :=
  0 ≤ st.ℓ₂ ∧ 0 ≤ st.ℓ₃ ∧ st.ℓ₂ + st.ℓ₃ ≤ dist st.x₂ st.x₃

theorem validState_iff {E : Type u} [PseudoMetricSpace E] {st : TrackerState E} :
    ValidState st ↔ 0 ≤ st.ℓ₂ ∧ 0 ≤ st.ℓ₃ ∧ st.ℓ₂ + st.ℓ₃ ≤ dist st.x₂ st.x₃ := Iff.rfl

theorem ValidState.ℓ₂_nonneg {E : Type u} [PseudoMetricSpace E] {st : TrackerState E}
    (hv : ValidState st) : 0 ≤ st.ℓ₂ := hv.1

theorem ValidState.ℓ₃_nonneg {E : Type u} [PseudoMetricSpace E] {st : TrackerState E}
    (hv : ValidState st) : 0 ≤ st.ℓ₃ := hv.2.1

theorem ValidState.sum_le {E : Type u} [PseudoMetricSpace E] {st : TrackerState E}
    (hv : ValidState st) : st.ℓ₂ + st.ℓ₃ ≤ dist st.x₂ st.x₃ := hv.2.2

/-- Initial `TripodTracker` state with `(ℓ₂, ℓ₃) = (0, 0)` (Algorithm 1, line 199). -/
def initState {E : Type u} (t : TaxiTriple E) : TrackerState E :=
  ⟨t.x₁, t.x₂, t.x₃, 0, 0⟩

@[simp]
theorem initState_x₁ {E : Type u} (t : TaxiTriple E) : (initState t).x₁ = t.x₁ := by rfl

@[simp]
theorem initState_x₂ {E : Type u} (t : TaxiTriple E) : (initState t).x₂ = t.x₂ := by rfl

@[simp]
theorem initState_x₃ {E : Type u} (t : TaxiTriple E) : (initState t).x₃ = t.x₃ := by rfl

@[simp]
theorem initState_ℓ₂ {E : Type u} (t : TaxiTriple E) : (initState t).ℓ₂ = 0 := by rfl

@[simp]
theorem initState_ℓ₃ {E : Type u} (t : TaxiTriple E) : (initState t).ℓ₃ = 0 := by rfl

theorem validState_initState {E : Type u} [PseudoMetricSpace E] (t : TaxiTriple E) :
    ValidState (initState t) :=
  ⟨le_rfl, le_rfl, by simp [initState, dist_nonneg]⟩

/-- Point at arc-length distance `s` from `u` along the path `B(u, e) ∪ B(e, v)` inside a tripod
with branching point `e`. -/
noncomputable def pointOnTripodPath {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v e : E) (s : ℝ) : E :=
  if s ≤ dist u e then moveToward u e s else moveToward e v (s - dist u e)

/-- Distance along the tripod path `B(u, e) ∪ B(e, v)` is isometric to `[0, d(u, v)]`. -/
theorem dist_pointOnTripodPath {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v e : E} (huv : dist u v = dist u e + dist v e) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ dist u v) :
    dist (pointOnTripodPath u v e s₁) (pointOnTripodPath u v e s₂) = s₂ - s₁ := by
  unfold pointOnTripodPath
  by_cases h₂ : s₂ ≤ dist u e
  · have h₁ : s₁ ≤ dist u e := le_trans hs₁₂ h₂
    simp only [h₁, h₂, ↓reduceIte]
    rw [dist_moveToward_moveToward u e ⟨hs₁, h₁⟩ ⟨le_trans hs₁ hs₁₂, h₂⟩,
      abs_sub_comm, abs_of_nonneg (by linarith)]
  · push Not at h₂
    by_cases h₁ : s₁ ≤ dist u e
    · simp only [h₁, not_le.2 h₂, ↓reduceIte]
      set p₁ := moveToward u e s₁
      set p₂ := moveToward e v (s₂ - dist u e)
      have hev : dist e v = dist v e := dist_comm e v
      have hsub_le : s₂ - dist u e ≤ dist e v := by linarith
      have hp₁u : dist u p₁ = s₁ := dist_left_moveToward u e hs₁ h₁
      have hp₁e : dist p₁ e = dist u e - s₁ := dist_moveToward_right u e hs₁ h₁
      have hep₂ : dist e p₂ = s₂ - dist u e :=
        dist_left_moveToward e v (by linarith) hsub_le
      have hp₂v : dist p₂ v = dist e v - (s₂ - dist u e) :=
        dist_moveToward_right e v (by linarith) hsub_le
      apply le_antisymm
      · linarith [dist_triangle p₁ e p₂]
      · have htri : dist u v ≤ dist u p₁ + dist p₁ p₂ + dist p₂ v := by
          calc dist u v ≤ dist u p₂ + dist p₂ v := dist_triangle u p₂ v
            _ ≤ dist u p₁ + dist p₁ p₂ + dist p₂ v := by linarith [dist_triangle u p₁ p₂]
        linarith
    · push Not at h₁
      simp only [not_le.2 h₁, not_le.2 h₂, ↓reduceIte]
      have hev : dist e v = dist v e := dist_comm e v
      rw [dist_moveToward_moveToward e v ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩]
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      ring

/-- Geometric form of **Claim `cl:intervalInvariant`** (`main.tex:244-246`): whenever
`ValidState st` holds and `e` is a branching point of `B(x₂, x₃, z)`, placing `q₂` at distance
`ℓ₂` from `x₂` and `q₃` at distance `ℓ₃` from `x₃` along `B(x₂, x₃) ⊆ B(x₂, x₃, z)` yields the
geodesic ordering `x₂ → q₂ → q₃ → x₃` with `d(q₂, q₃) = d(x₂, x₃) - ℓ₂ - ℓ₃`. -/
theorem intervalInvariant_tripodPath {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {st : TrackerState E} (hv : ValidState st) {z e : E}
    (he : IsTripodCenter st.x₂ st.x₃ z e) :
    let q₂ := pointOnTripodPath st.x₂ st.x₃ e st.ℓ₂
    let q₃ := pointOnTripodPath st.x₂ st.x₃ e (dist st.x₂ st.x₃ - st.ℓ₃)
    dist st.x₂ q₂ = st.ℓ₂ ∧
    dist q₂ q₃ = dist st.x₂ st.x₃ - st.ℓ₂ - st.ℓ₃ ∧
    dist q₃ st.x₃ = st.ℓ₃ ∧
    dist st.x₂ q₂ + dist q₂ q₃ + dist q₃ st.x₃ = dist st.x₂ st.x₃ := by
  rcases hv with ⟨hℓ₂, hℓ₃, hsum⟩
  have huv : dist st.x₂ st.x₃ = dist st.x₂ e + dist st.x₃ e := he.dist_xy
  have hp0 : pointOnTripodPath st.x₂ st.x₃ e 0 = st.x₂ := by
    simp [pointOnTripodPath, dist_nonneg, moveToward_zero]
  have hpd : pointOnTripodPath st.x₂ st.x₃ e (dist st.x₂ st.x₃) = st.x₃ := by
    unfold pointOnTripodPath
    split_ifs with h
    · have h3e : dist st.x₃ e = 0 := by linarith [dist_nonneg (x := st.x₃) (y := e)]
      have h2e : dist st.x₂ st.x₃ = dist st.x₂ e := by linarith
      rw [h2e, moveToward_dist]
      exact (dist_eq_zero.1 h3e).symm
    · have hsub : dist st.x₂ st.x₃ - dist st.x₂ e = dist e st.x₃ := by
        rw [dist_comm e st.x₃]; linarith
      rw [hsub, moveToward_dist]
  have h1 := dist_pointOnTripodPath huv (s₁ := 0) (s₂ := st.ℓ₂) le_rfl hℓ₂ (by linarith)
  have h2 := dist_pointOnTripodPath huv (s₁ := st.ℓ₂) (s₂ := dist st.x₂ st.x₃ - st.ℓ₃)
    hℓ₂ (by linarith) (by linarith)
  have h3 := dist_pointOnTripodPath huv (s₁ := dist st.x₂ st.x₃ - st.ℓ₃) (s₂ := dist st.x₂ st.x₃)
    (by linarith) (by linarith) le_rfl
  rw [hp0] at h1
  rw [hpd] at h3
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Continuous Movement Phase (Algorithm 1, lines 204–218) -/

/-- Speed of an unobstructed passive taxi in Phase I (`1 + b` if `ℓ ≥ d > 0`, else `1`;
Algorithm 1, lines 209–212). -/
noncomputable def passiveSpeed (p : SpeedParams) (d ℓ : ℝ) : ℝ :=
  if d ≤ ℓ ∧ 0 < d then 1 + p.b else 1

theorem passiveSpeed_pos (p : SpeedParams) (d ℓ : ℝ) : 0 < passiveSpeed p d ℓ := by
  unfold passiveSpeed
  split_ifs
  · linarith [p.hb_pos]
  · norm_num

theorem passiveSpeed_ge_one (p : SpeedParams) (d ℓ : ℝ) : 1 ≤ passiveSpeed p d ℓ := by
  unfold passiveSpeed
  split_ifs
  · linarith [p.hb_pos]
  · exact le_rfl

theorem passiveSpeed_le (p : SpeedParams) (d ℓ : ℝ) : passiveSpeed p d ℓ ≤ 1 + p.b := by
  unfold passiveSpeed
  split_ifs
  · exact le_rfl
  · linarith [p.hb_pos]

theorem passiveSpeed_of_lt (p : SpeedParams) {d ℓ : ℝ} (h : ℓ < d) :
    passiveSpeed p d ℓ = 1 := by
  simp [passiveSpeed, not_le.2 h]

theorem passiveSpeed_of_le (p : SpeedParams) {d ℓ : ℝ} (h : d ≤ ℓ) (hd : 0 < d) :
    passiveSpeed p d ℓ = 1 + p.b := by
  simp [passiveSpeed, h, hd]

/-- Rate of change of `ℓ_i` during a Phase I linear segment with `d = d(x_i, e) > 0`:
`0` if `ℓ < d`, `-(1 + b)` if `ℓ = d`, and `-(2 + b)` if `ℓ > d`. -/
noncomputable def intervalRate (p : SpeedParams) (d ℓ : ℝ) : ℝ :=
  if ℓ < d then 0 else if ℓ = d then -(1 + p.b) else -(2 + p.b)

theorem intervalRate_of_lt (p : SpeedParams) {d ℓ : ℝ} (h : ℓ < d) :
    intervalRate p d ℓ = 0 := by
  simp [intervalRate, h]

theorem intervalRate_of_eq (p : SpeedParams) {d ℓ : ℝ} (h : ℓ = d) :
    intervalRate p d ℓ = -(1 + p.b) := by
  simp [intervalRate, h]

theorem intervalRate_of_gt (p : SpeedParams) {d ℓ : ℝ} (h : d < ℓ) :
    intervalRate p d ℓ = -(2 + p.b) := by
  simp [intervalRate, not_lt.2 (le_of_lt h), ne_of_gt h]

/-- Continuous trajectory of a single Phase I linear segment (both passive taxis unobstructed,
moving along `B(x₂, e)` and `B(x₃, e)` while `x₁` moves along `B(x₁, r)` at speed `a`). -/
noncomputable def phaseITraj {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) (t : ℝ) : TrackerState E :=
  let c₂ := passiveSpeed p (dist st.x₂ e) st.ℓ₂
  let c₃ := passiveSpeed p (dist st.x₃ e) st.ℓ₃
  let v₂ := intervalRate p (dist st.x₂ e) st.ℓ₂
  let v₃ := intervalRate p (dist st.x₃ e) st.ℓ₃
  ⟨moveToward st.x₁ r (p.a * t),
   moveToward st.x₂ e (c₂ * t),
   moveToward st.x₃ e (c₃ * t),
   st.ℓ₂ + v₂ * t,
   st.ℓ₃ + v₃ * t⟩

@[simp]
theorem phaseITraj_x₁ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) (t : ℝ) :
    (phaseITraj p st r e t).x₁ = moveToward st.x₁ r (p.a * t) := by rfl

@[simp]
theorem phaseITraj_x₂ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) (t : ℝ) :
    (phaseITraj p st r e t).x₂ =
      moveToward st.x₂ e (passiveSpeed p (dist st.x₂ e) st.ℓ₂ * t) := by rfl

@[simp]
theorem phaseITraj_x₃ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) (t : ℝ) :
    (phaseITraj p st r e t).x₃ =
      moveToward st.x₃ e (passiveSpeed p (dist st.x₃ e) st.ℓ₃ * t) := by rfl

@[simp]
theorem phaseITraj_ℓ₂ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) (t : ℝ) :
    (phaseITraj p st r e t).ℓ₂ = st.ℓ₂ + intervalRate p (dist st.x₂ e) st.ℓ₂ * t := by rfl

@[simp]
theorem phaseITraj_ℓ₃ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) (t : ℝ) :
    (phaseITraj p st r e t).ℓ₃ = st.ℓ₃ + intervalRate p (dist st.x₃ e) st.ℓ₃ * t := by rfl

theorem phaseITraj_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) :
    phaseITraj p st r e 0 = st := by
  ext <;> simp [phaseITraj, moveToward_zero]

/-- Duration of one Phase I constant-velocity segment until either `x₁` reaches `r`, a passive
taxi reaches `e`, or some interval endpoint `q_i` reaches `e`. -/
noncomputable def phaseIDur {E : Type u} [PseudoMetricSpace E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) : ℝ :=
  if dist st.x₁ r = 0 ∨ dist st.x₂ e = 0 ∨ dist st.x₃ e = 0 then 0
  else
    let c₂ := passiveSpeed p (dist st.x₂ e) st.ℓ₂
    let c₃ := passiveSpeed p (dist st.x₃ e) st.ℓ₃
    let τ₁ := dist st.x₁ r / p.a
    let τ₂ := dist st.x₂ e / c₂
    let τ₃ := dist st.x₃ e / c₃
    let σ₂ := if st.ℓ₂ = dist st.x₂ e then τ₁ else |dist st.x₂ e - st.ℓ₂|
    let σ₃ := if st.ℓ₃ = dist st.x₃ e then τ₁ else |dist st.x₃ e - st.ℓ₃|
    min τ₁ (min τ₂ (min τ₃ (min σ₂ σ₃)))

theorem phaseIDur_nonneg {E : Type u} [PseudoMetricSpace E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) :
    0 ≤ phaseIDur p st r e := by
  unfold phaseIDur
  by_cases hstop : dist st.x₁ r = 0 ∨ dist st.x₂ e = 0 ∨ dist st.x₃ e = 0
  · simp [hstop]
  · simp only [hstop, ↓reduceIte]
    refine le_min (div_nonneg dist_nonneg (le_of_lt p.ha_pos))
      (le_min (div_nonneg dist_nonneg (le_of_lt (passiveSpeed_pos _ _ _)))
        (le_min (div_nonneg dist_nonneg (le_of_lt (passiveSpeed_pos _ _ _)))
          (le_min ?_ ?_)))
    · by_cases h : st.ℓ₂ = dist st.x₂ e
      · simp [h, div_nonneg dist_nonneg (le_of_lt p.ha_pos)]
      · simp [h, abs_nonneg]
    · by_cases h : st.ℓ₃ = dist st.x₃ e
      · simp [h, div_nonneg dist_nonneg (le_of_lt p.ha_pos)]
      · simp [h, abs_nonneg]

theorem phaseIDur_mul_a_le {E : Type u} [PseudoMetricSpace E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) :
    p.a * phaseIDur p st r e ≤ dist st.x₁ r := by
  by_cases hstop : dist st.x₁ r = 0 ∨ dist st.x₂ e = 0 ∨ dist st.x₃ e = 0
  · have hdur : phaseIDur p st r e = 0 := by unfold phaseIDur; exact ite_eq_left hstop
    rw [hdur, mul_zero]; exact dist_nonneg
  · have hle : phaseIDur p st r e ≤ dist st.x₁ r / p.a := by
      unfold phaseIDur; rw [ite_eq_right hstop]; exact min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt p.ha_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt p.ha_pos)] at hmul

theorem phaseIDur_mul_c₂_le {E : Type u} [PseudoMetricSpace E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) :
    passiveSpeed p (dist st.x₂ e) st.ℓ₂ * phaseIDur p st r e ≤ dist st.x₂ e := by
  by_cases hstop : dist st.x₁ r = 0 ∨ dist st.x₂ e = 0 ∨ dist st.x₃ e = 0
  · have hdur : phaseIDur p st r e = 0 := by unfold phaseIDur; exact ite_eq_left hstop
    rw [hdur, mul_zero]; exact dist_nonneg
  · have hle : phaseIDur p st r e ≤ dist st.x₂ e / passiveSpeed p (dist st.x₂ e) st.ℓ₂ := by
      unfold phaseIDur; rw [ite_eq_right hstop]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hc := passiveSpeed_pos p (dist st.x₂ e) st.ℓ₂
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hc)
    rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at hmul

theorem phaseIDur_mul_c₃_le {E : Type u} [PseudoMetricSpace E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) :
    passiveSpeed p (dist st.x₃ e) st.ℓ₃ * phaseIDur p st r e ≤ dist st.x₃ e := by
  by_cases hstop : dist st.x₁ r = 0 ∨ dist st.x₂ e = 0 ∨ dist st.x₃ e = 0
  · have hdur : phaseIDur p st r e = 0 := by unfold phaseIDur; exact ite_eq_left hstop
    rw [hdur, mul_zero]; exact dist_nonneg
  · have hle : phaseIDur p st r e ≤ dist st.x₃ e / passiveSpeed p (dist st.x₃ e) st.ℓ₃ := by
      unfold phaseIDur; rw [ite_eq_right hstop]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hc := passiveSpeed_pos p (dist st.x₃ e) st.ℓ₃
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hc)
    rwa [mul_div_cancel₀ _ (ne_of_gt hc)] at hmul

theorem phaseIDur_le_gap₂ {E : Type u} [PseudoMetricSpace E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) (hne : st.ℓ₂ ≠ dist st.x₂ e) :
    phaseIDur p st r e ≤ |dist st.x₂ e - st.ℓ₂| := by
  unfold phaseIDur
  by_cases hstop : dist st.x₁ r = 0 ∨ dist st.x₂ e = 0 ∨ dist st.x₃ e = 0
  · simp [hstop, abs_nonneg]
  · simp only [hstop, hne, ↓reduceIte]
    exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))

theorem phaseIDur_le_gap₃ {E : Type u} [PseudoMetricSpace E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) (hne : st.ℓ₃ ≠ dist st.x₃ e) :
    phaseIDur p st r e ≤ |dist st.x₃ e - st.ℓ₃| := by
  unfold phaseIDur
  by_cases hstop : dist st.x₁ r = 0 ∨ dist st.x₂ e = 0 ∨ dist st.x₃ e = 0
  · simp [hstop, abs_nonneg]
  · simp only [hstop, hne, ↓reduceIte]
    exact le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))

theorem phaseIDur_eq_zero_of {E : Type u} [PseudoMetricSpace E]
    (p : SpeedParams) (st : TrackerState E) (r e : E)
    (h : dist st.x₁ r = 0 ∨ dist st.x₂ e = 0 ∨ dist st.x₃ e = 0) :
    phaseIDur p st r e = 0 := by
  unfold phaseIDur
  exact ite_eq_left h

/-- End state of a single Phase I linear segment. -/
noncomputable def phaseIStep {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) : TrackerState E :=
  phaseITraj p st r e (phaseIDur p st r e)

theorem phaseIStep_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) :
    phaseIStep p st r e = phaseITraj p st r e (phaseIDur p st r e) := by rfl

/-- Arc-length movement cost of a single Phase I linear segment. -/
noncomputable def phaseIStepCost {E : Type u} [PseudoMetricSpace E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) : ℝ :=
  (p.a + passiveSpeed p (dist st.x₂ e) st.ℓ₂ + passiveSpeed p (dist st.x₃ e) st.ℓ₃) *
    phaseIDur p st r e

theorem phaseIStepCost_eq {E : Type u} [PseudoMetricSpace E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) :
    phaseIStepCost p st r e =
      (p.a + passiveSpeed p (dist st.x₂ e) st.ℓ₂ + passiveSpeed p (dist st.x₃ e) st.ℓ₃) *
        phaseIDur p st r e := by rfl

theorem phaseIStepCost_nonneg {E : Type u} [PseudoMetricSpace E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) :
    0 ≤ phaseIStepCost p st r e := by
  unfold phaseIStepCost
  have h1 : 0 ≤ p.a + passiveSpeed p (dist st.x₂ e) st.ℓ₂ +
      passiveSpeed p (dist st.x₃ e) st.ℓ₃ := by
    linarith [p.ha_pos, passiveSpeed_pos p (dist st.x₂ e) st.ℓ₂,
      passiveSpeed_pos p (dist st.x₃ e) st.ℓ₃]
  exact mul_nonneg h1 (phaseIDur_nonneg p st r e)

/-- Distance and tripod-center formulas along a Phase I trajectory at any time
`t ∈ [0, phaseIDur p st r e]`. -/
theorem phaseITraj_dists {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) {st : TrackerState E} {r e : E}
    (he : IsTripodCenter st.x₂ st.x₃ r e) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ phaseIDur p st r e) :
    let st' := phaseITraj p st r e t
    let c₂ := passiveSpeed p (dist st.x₂ e) st.ℓ₂
    let c₃ := passiveSpeed p (dist st.x₃ e) st.ℓ₃
    dist st'.x₁ r = dist st.x₁ r - p.a * t ∧
    dist st'.x₂ e = dist st.x₂ e - c₂ * t ∧
    dist st'.x₃ e = dist st.x₃ e - c₃ * t ∧
    dist st.x₁ st'.x₁ = p.a * t ∧
    dist st.x₂ st'.x₂ = c₂ * t ∧
    dist st.x₃ st'.x₃ = c₃ * t ∧
    IsTripodCenter st'.x₂ st'.x₃ r e := by
  have ha_le : p.a * t ≤ dist st.x₁ r :=
    le_trans (mul_le_mul_of_nonneg_left ht (le_of_lt p.ha_pos)) (phaseIDur_mul_a_le p st r e)
  have hc2_pos := passiveSpeed_pos p (dist st.x₂ e) st.ℓ₂
  have hc3_pos := passiveSpeed_pos p (dist st.x₃ e) st.ℓ₃
  have hc2_le : passiveSpeed p (dist st.x₂ e) st.ℓ₂ * t ≤ dist st.x₂ e :=
    le_trans (mul_le_mul_of_nonneg_left ht (le_of_lt hc2_pos)) (phaseIDur_mul_c₂_le p st r e)
  have hc3_le : passiveSpeed p (dist st.x₃ e) st.ℓ₃ * t ≤ dist st.x₃ e :=
    le_trans (mul_le_mul_of_nonneg_left ht (le_of_lt hc3_pos)) (phaseIDur_mul_c₃_le p st r e)
  have ha0 : 0 ≤ p.a * t := mul_nonneg (le_of_lt p.ha_pos) ht0
  have hc20 : 0 ≤ passiveSpeed p (dist st.x₂ e) st.ℓ₂ * t := mul_nonneg (le_of_lt hc2_pos) ht0
  have hc30 : 0 ≤ passiveSpeed p (dist st.x₃ e) st.ℓ₃ * t := mul_nonneg (le_of_lt hc3_pos) ht0
  refine ⟨dist_moveToward_right _ _ ha0 ha_le,
    dist_moveToward_right _ _ hc20 hc2_le,
    dist_moveToward_right _ _ hc30 hc3_le,
    dist_left_moveToward _ _ ha0 ha_le,
    dist_left_moveToward _ _ hc20 hc2_le,
    dist_left_moveToward _ _ hc30 hc3_le,
    isTripodCenter_moveToward_two he hc20 hc2_le hc30 hc3_le⟩

/-- Exact evolution of a single passive interval length `ℓ` relative to `d = d(x_i, e)` during a
Phase I linear segment. -/
theorem phaseITraj_interval_rel {p : SpeedParams} {d ℓ t : ℝ}
    (hd : 0 < d) (hℓ : 0 ≤ ℓ)
    (hct : passiveSpeed p d ℓ * t ≤ d)
    (hgap : ℓ ≠ d → t ≤ |d - ℓ|) :
    let d' := d - passiveSpeed p d ℓ * t
    let ℓ' := ℓ + intervalRate p d ℓ * t
    0 ≤ ℓ' ∧
    (ℓ < d → ℓ' = ℓ ∧ ℓ' ≤ d' ∧ d' - ℓ' = (d - ℓ) - t) ∧
    (ℓ = d → ℓ' = d') ∧
    (d < ℓ → d' ≤ ℓ' ∧ ℓ' - d' = (ℓ - d) - t) := by
  have hb := p.hb_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases h1 : ℓ < d
    · simp only [intervalRate, h1, ↓reduceIte, zero_mul, add_zero]; exact hℓ
    · push Not at h1
      by_cases h2 : ℓ = d
      · have hc : passiveSpeed p d ℓ = 1 + p.b := by
          simp [passiveSpeed, h2, hd]
        simp only [intervalRate, h2, lt_irrefl, ↓reduceIte]
        rw [hc] at hct
        linarith
      · have hgt : d < ℓ := lt_of_le_of_ne h1 (Ne.symm h2)
        have hgap' : t ≤ ℓ - d := by
          have hg := hgap h2
          rwa [abs_sub_comm, abs_of_nonneg (by linarith)] at hg
        have hc : passiveSpeed p d ℓ = 1 + p.b := by
          simp [passiveSpeed, le_of_lt hgt, hd]
        simp only [intervalRate, not_lt.2 (le_of_lt hgt), h2, ↓reduceIte]
        rw [hc] at hct
        linarith
  · intro hlt
    have hc : passiveSpeed p d ℓ = 1 := by simp [passiveSpeed, not_le.2 hlt]
    have hgap' : t ≤ d - ℓ := by
      have hg := hgap (ne_of_lt hlt)
      rwa [abs_of_nonneg (by linarith)] at hg
    simp only [intervalRate, hlt, ↓reduceIte, zero_mul, add_zero, hc, one_mul]
    exact ⟨trivial, by linarith, by ring⟩
  · intro heq
    have hc : passiveSpeed p d ℓ = 1 + p.b := by simp [passiveSpeed, heq, hd]
    rw [hc]
    simp only [intervalRate, heq, lt_irrefl, ↓reduceIte]
    ring
  · intro hgt
    have hne : ℓ ≠ d := ne_of_gt hgt
    have hc : passiveSpeed p d ℓ = 1 + p.b := by simp [passiveSpeed, le_of_lt hgt, hd]
    have hgap' : t ≤ ℓ - d := by
      have hg := hgap hne
      rwa [abs_sub_comm, abs_of_nonneg (by linarith)] at hg
    simp only [intervalRate, not_lt.2 (le_of_lt hgt), hne, ↓reduceIte, hc]
    exact ⟨by linarith, by ring⟩

/-- **Claim `cl:intervalInvariant`** during any Phase I continuous movement segment
(`main.tex:244-250`): `ValidState` holds at every `t ∈ [0, phaseIDur p st r e]`. -/
theorem phaseITraj_valid {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) {st : TrackerState E} {r e : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ phaseIDur p st r e) :
    ValidState (phaseITraj p st r e t) := by
  by_cases hstop : dist st.x₁ r = 0 ∨ dist st.x₂ e = 0 ∨ dist st.x₃ e = 0
  · have hdur : phaseIDur p st r e = 0 := by unfold phaseIDur; exact ite_eq_left hstop
    have ht' : t = 0 := le_antisymm (hdur ▸ ht) ht0
    rw [ht', phaseITraj_zero]
    exact hv
  · push Not at hstop
    rcases hstop with ⟨_, hd2_ne, hd3_ne⟩
    have hd2 : 0 < dist st.x₂ e := lt_of_le_of_ne dist_nonneg (Ne.symm hd2_ne)
    have hd3 : 0 < dist st.x₃ e := lt_of_le_of_ne dist_nonneg (Ne.symm hd3_ne)
    obtain ⟨_, hd2', hd3', _, _, _, he'⟩ := phaseITraj_dists p he ht0 ht
    have hct2 : passiveSpeed p (dist st.x₂ e) st.ℓ₂ * t ≤ dist st.x₂ e :=
      le_trans (mul_le_mul_of_nonneg_left ht (le_of_lt (passiveSpeed_pos _ _ _)))
        (phaseIDur_mul_c₂_le p st r e)
    have hct3 : passiveSpeed p (dist st.x₃ e) st.ℓ₃ * t ≤ dist st.x₃ e :=
      le_trans (mul_le_mul_of_nonneg_left ht (le_of_lt (passiveSpeed_pos _ _ _)))
        (phaseIDur_mul_c₃_le p st r e)
    obtain ⟨hℓ2_nn, h2_lt, h2_eq, h2_gt⟩ := phaseITraj_interval_rel hd2 hv.1 hct2
      (fun hne ↦ le_trans ht (phaseIDur_le_gap₂ p st r e hne))
    obtain ⟨hℓ3_nn, h3_lt, h3_eq, h3_gt⟩ := phaseITraj_interval_rel hd3 hv.2.1 hct3
      (fun hne ↦ le_trans ht (phaseIDur_le_gap₃ p st r e hne))
    refine ⟨hℓ2_nn, hℓ3_nn, ?_⟩
    have hdist' : dist (phaseITraj p st r e t).x₂ (phaseITraj p st r e t).x₃ =
        dist (phaseITraj p st r e t).x₂ e + dist (phaseITraj p st r e t).x₃ e := he'.dist_xy
    rw [hdist', hd2', hd3']
    change (st.ℓ₂ + intervalRate p (dist st.x₂ e) st.ℓ₂ * t) +
        (st.ℓ₃ + intervalRate p (dist st.x₃ e) st.ℓ₃ * t) ≤ _
    have hsum0 : st.ℓ₂ + st.ℓ₃ ≤ dist st.x₂ e + dist st.x₃ e := by linarith [hv.2.2, he.dist_xy]
    rcases lt_trichotomy st.ℓ₂ (dist st.x₂ e) with h2 | h2 | h2 <;>
      rcases lt_trichotomy st.ℓ₃ (dist st.x₃ e) with h3 | h3 | h3
    · linarith [(h2_lt h2).2.1, (h3_lt h3).2.1]
    · linarith [(h2_lt h2).2.1, h3_eq h3]
    · linarith [(h2_lt h2).2.2, (h3_gt h3).2]
    · linarith [h2_eq h2, (h3_lt h3).2.1]
    · linarith [h2_eq h2, h3_eq h3]
    · linarith
    · linarith [(h2_gt h2).2, (h3_lt h3).2.2]
    · linarith
    · linarith

theorem phaseIStep_valid {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) {st : TrackerState E} {r e : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e) :
    ValidState (phaseIStep p st r e) :=
  phaseITraj_valid p hv he (phaseIDur_nonneg p st r e) le_rfl

theorem phaseIStep_isTripodCenter {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) {st : TrackerState E} {r e : E}
    (he : IsTripodCenter st.x₂ st.x₃ r e) :
    IsTripodCenter (phaseIStep p st r e).x₂ (phaseIStep p st r e).x₃ r e :=
  (phaseITraj_dists p he (phaseIDur_nonneg p st r e) le_rfl).2.2.2.2.2.2

private noncomputable def eqCount {E : Type u} [PseudoMetricSpace E]
    (st : TrackerState E) (e : E) : ℕ := by
  classical
  exact (if st.ℓ₂ = dist st.x₂ e then 1 else 0) + (if st.ℓ₃ = dist st.x₃ e then 1 else 0)

private theorem phaseIStep_progress {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) {st : TrackerState E} {r e : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e) :
    let st' := phaseIStep p st r e
    (dist st'.x₁ r = 0 ∨ dist st'.x₂ e = 0 ∨ dist st'.x₃ e = 0) ∨
      eqCount st e < eqCount st' e := by
  by_cases hstop : dist st.x₁ r = 0 ∨ dist st.x₂ e = 0 ∨ dist st.x₃ e = 0
  · left
    have hdur : phaseIDur p st r e = 0 := by unfold phaseIDur; exact ite_eq_left hstop
    simpa [phaseIStep, hdur, phaseITraj_zero] using hstop
  · push Not at hstop
    rcases hstop with ⟨hd1_ne, hd2_ne, hd3_ne⟩
    have hd1 : 0 < dist st.x₁ r := lt_of_le_of_ne dist_nonneg (Ne.symm hd1_ne)
    have hd2 : 0 < dist st.x₂ e := lt_of_le_of_ne dist_nonneg (Ne.symm hd2_ne)
    have hd3 : 0 < dist st.x₃ e := lt_of_le_of_ne dist_nonneg (Ne.symm hd3_ne)
    set τ := phaseIDur p st r e
    have hτ_nn : 0 ≤ τ := phaseIDur_nonneg p st r e
    obtain ⟨hd1', hd2', hd3', _, _, _, _⟩ := phaseITraj_dists p he hτ_nn le_rfl
    obtain ⟨_, h2_lt, h2_eq, h2_gt⟩ := phaseITraj_interval_rel hd2 hv.1
      (phaseIDur_mul_c₂_le p st r e) (phaseIDur_le_gap₂ p st r e)
    obtain ⟨_, h3_lt, h3_eq, h3_gt⟩ := phaseITraj_interval_rel hd3 hv.2.1
      (phaseIDur_mul_c₃_le p st r e) (phaseIDur_le_gap₃ p st r e)
    have hkeep2 : st.ℓ₂ = dist st.x₂ e →
        (phaseIStep p st r e).ℓ₂ = dist (phaseIStep p st r e).x₂ e :=
      fun h ↦ by rw [phaseIStep, hd2']; exact h2_eq h
    have hkeep3 : st.ℓ₃ = dist st.x₃ e →
        (phaseIStep p st r e).ℓ₃ = dist (phaseIStep p st r e).x₃ e :=
      fun h ↦ by rw [phaseIStep, hd3']; exact h3_eq h
    have hτ_def : τ = min (dist st.x₁ r / p.a)
        (min (dist st.x₂ e / passiveSpeed p (dist st.x₂ e) st.ℓ₂)
          (min (dist st.x₃ e / passiveSpeed p (dist st.x₃ e) st.ℓ₃)
            (min (if st.ℓ₂ = dist st.x₂ e then dist st.x₁ r / p.a else |dist st.x₂ e - st.ℓ₂|)
                 (if st.ℓ₃ = dist st.x₃ e then dist st.x₁ r / p.a
                  else |dist st.x₃ e - st.ℓ₃|)))) := by
      simp [τ, phaseIDur, hd1_ne, hd2_ne, hd3_ne]
    rcases min_cases (dist st.x₁ r / p.a) _ with ⟨h1, _⟩ | ⟨h1, _⟩
    · left; left
      rw [phaseIStep, hd1', hτ_def, h1, mul_div_cancel₀ _ (ne_of_gt p.ha_pos), sub_self]
    · rcases min_cases (dist st.x₂ e / passiveSpeed p (dist st.x₂ e) st.ℓ₂) _
        with ⟨h2, _⟩ | ⟨h2, _⟩
      · left; right; left
        rw [phaseIStep, hd2', hτ_def, h1, h2,
          mul_div_cancel₀ _ (ne_of_gt (passiveSpeed_pos _ _ _)), sub_self]
      · rcases min_cases (dist st.x₃ e / passiveSpeed p (dist st.x₃ e) st.ℓ₃) _
          with ⟨h3, _⟩ | ⟨h3, _⟩
        · left; right; right
          rw [phaseIStep, hd3', hτ_def, h1, h2, h3,
            mul_div_cancel₀ _ (ne_of_gt (passiveSpeed_pos _ _ _)), sub_self]
        · rcases min_cases
            (if st.ℓ₂ = dist st.x₂ e then dist st.x₁ r / p.a else |dist st.x₂ e - st.ℓ₂|)
            (if st.ℓ₃ = dist st.x₃ e then dist st.x₁ r / p.a else |dist st.x₃ e - st.ℓ₃|)
            with ⟨h4, _⟩ | ⟨h4, _⟩
          · by_cases heq2 : st.ℓ₂ = dist st.x₂ e
            · left; left
              rw [phaseIStep, hd1', hτ_def, h1, h2, h3, h4, ite_eq_left heq2,
                mul_div_cancel₀ _ (ne_of_gt p.ha_pos), sub_self]
            · right
              have hnew2 : (phaseIStep p st r e).ℓ₂ = dist (phaseIStep p st r e).x₂ e := by
                rw [phaseIStep, hd2']
                dsimp only [phaseITraj]
                have hτ_eq : τ = |dist st.x₂ e - st.ℓ₂| := by
                  rw [hτ_def, h1, h2, h3, h4, ite_eq_right heq2]
                rcases lt_or_gt_of_ne heq2 with hlt | hgt
                · have hτ' : τ = dist st.x₂ e - st.ℓ₂ := by
                    rw [hτ_eq, abs_of_nonneg (by linarith)]
                  have hrel := (h2_lt hlt).2.2
                  linarith
                · have hτ' : τ = st.ℓ₂ - dist st.x₂ e := by
                    rw [hτ_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
                  have hrel := (h2_gt hgt).2
                  linarith
              classical
              unfold eqCount
              by_cases heq3 : st.ℓ₃ = dist st.x₃ e
              · have hnew3 := hkeep3 heq3
                simp [heq2, hnew2, heq3, hnew3]
              · simp [heq2, hnew2, heq3]
          · by_cases heq3 : st.ℓ₃ = dist st.x₃ e
            · left; left
              rw [phaseIStep, hd1', hτ_def, h1, h2, h3, h4, ite_eq_left heq3,
                mul_div_cancel₀ _ (ne_of_gt p.ha_pos), sub_self]
            · right
              have hnew3 : (phaseIStep p st r e).ℓ₃ = dist (phaseIStep p st r e).x₃ e := by
                rw [phaseIStep, hd3']
                dsimp only [phaseITraj]
                have hτ_eq : τ = |dist st.x₃ e - st.ℓ₃| := by
                  rw [hτ_def, h1, h2, h3, h4, ite_eq_right heq3]
                rcases lt_or_gt_of_ne heq3 with hlt | hgt
                · have hτ' : τ = dist st.x₃ e - st.ℓ₃ := by
                    rw [hτ_eq, abs_of_nonneg (by linarith)]
                  have hrel := (h3_lt hlt).2.2
                  linarith
                · have hτ' : τ = st.ℓ₃ - dist st.x₃ e := by
                    rw [hτ_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
                  have hrel := (h3_gt hgt).2
                  linarith
              classical
              unfold eqCount
              by_cases heq2 : st.ℓ₂ = dist st.x₂ e
              · have hnew2 := hkeep2 heq2
                simp [heq2, hnew2, heq3, hnew3]
              · simp [heq2, heq3, hnew3]

private theorem eqCount_le_two {E : Type u} [PseudoMetricSpace E]
    (st : TrackerState E) (e : E) : eqCount st e ≤ 2 := by
  classical
  unfold eqCount
  split_ifs <;> omega

/-- Phase II trajectory when `x₂` is the single unobstructed passive taxi (`x₂ = e`). -/
noncomputable def phaseIITraj2 {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r : E) (t : ℝ) : TrackerState E :=
  ⟨moveToward st.x₁ r (p.a * t), moveToward st.x₂ r t, st.x₃, st.ℓ₂, st.ℓ₃⟩

/-- Phase II trajectory when `x₃` is the single unobstructed passive taxi (`x₃ = e`). -/
noncomputable def phaseIITraj3 {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r : E) (t : ℝ) : TrackerState E :=
  ⟨moveToward st.x₁ r (p.a * t), st.x₂, moveToward st.x₃ r t, st.ℓ₂, st.ℓ₃⟩

@[simp]
theorem phaseIITraj2_x₁ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r : E) (t : ℝ) :
    (phaseIITraj2 p st r t).x₁ = moveToward st.x₁ r (p.a * t) := by rfl

@[simp]
theorem phaseIITraj2_x₂ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r : E) (t : ℝ) :
    (phaseIITraj2 p st r t).x₂ = moveToward st.x₂ r t := by rfl

@[simp]
theorem phaseIITraj2_x₃ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r : E) (t : ℝ) :
    (phaseIITraj2 p st r t).x₃ = st.x₃ := by rfl

@[simp]
theorem phaseIITraj2_ℓ₂ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r : E) (t : ℝ) :
    (phaseIITraj2 p st r t).ℓ₂ = st.ℓ₂ := by rfl

@[simp]
theorem phaseIITraj2_ℓ₃ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r : E) (t : ℝ) :
    (phaseIITraj2 p st r t).ℓ₃ = st.ℓ₃ := by rfl

@[simp]
theorem phaseIITraj3_x₁ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r : E) (t : ℝ) :
    (phaseIITraj3 p st r t).x₁ = moveToward st.x₁ r (p.a * t) := by rfl

@[simp]
theorem phaseIITraj3_x₂ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r : E) (t : ℝ) :
    (phaseIITraj3 p st r t).x₂ = st.x₂ := by rfl

@[simp]
theorem phaseIITraj3_x₃ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r : E) (t : ℝ) :
    (phaseIITraj3 p st r t).x₃ = moveToward st.x₃ r t := by rfl

@[simp]
theorem phaseIITraj3_ℓ₂ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r : E) (t : ℝ) :
    (phaseIITraj3 p st r t).ℓ₂ = st.ℓ₂ := by rfl

@[simp]
theorem phaseIITraj3_ℓ₃ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r : E) (t : ℝ) :
    (phaseIITraj3 p st r t).ℓ₃ = st.ℓ₃ := by rfl

/-- Duration of Phase II when `x₂` is unobstructed (`x₂ = e`). -/
noncomputable def phaseIIDur2 {E : Type u} [PseudoMetricSpace E]
    (p : SpeedParams) (st : TrackerState E) (r : E) : ℝ :=
  min (dist st.x₁ r / p.a) (dist st.x₂ r)

/-- Duration of Phase II when `x₃` is unobstructed (`x₃ = e`). -/
noncomputable def phaseIIDur3 {E : Type u} [PseudoMetricSpace E]
    (p : SpeedParams) (st : TrackerState E) (r : E) : ℝ :=
  min (dist st.x₁ r / p.a) (dist st.x₃ r)

theorem phaseIIDur2_nonneg {E : Type u} [PseudoMetricSpace E]
    (p : SpeedParams) (st : TrackerState E) (r : E) : 0 ≤ phaseIIDur2 p st r :=
  le_min (div_nonneg dist_nonneg (le_of_lt p.ha_pos)) dist_nonneg

theorem phaseIIDur3_nonneg {E : Type u} [PseudoMetricSpace E]
    (p : SpeedParams) (st : TrackerState E) (r : E) : 0 ≤ phaseIIDur3 p st r :=
  le_min (div_nonneg dist_nonneg (le_of_lt p.ha_pos)) dist_nonneg

theorem phaseIITraj2_valid {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) {st : TrackerState E} {r : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r st.x₂)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ phaseIIDur2 p st r) :
    let st' := phaseIITraj2 p st r t
    ValidState st' ∧
    IsTripodCenter st'.x₂ st'.x₃ r st'.x₂ ∧
    dist st'.x₁ r = dist st.x₁ r - p.a * t ∧
    dist st'.x₂ r = dist st.x₂ r - t ∧
    dist st'.x₂ st'.x₃ = dist st.x₂ st.x₃ + t ∧
    dist st.x₁ st'.x₁ = p.a * t ∧
    dist st.x₂ st'.x₂ = t := by
  have ht1 : p.a * t ≤ dist st.x₁ r := by
    have h := le_trans ht (min_le_left _ _)
    have hm := mul_le_mul_of_nonneg_left h (le_of_lt p.ha_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt p.ha_pos)] at hm
  have ht2 : t ≤ dist st.x₂ r := le_trans ht (min_le_right _ _)
  have he' := isTripodCenter_moveToward_one he ht0 ht2
  have h2r' : dist (moveToward st.x₂ r t) r = dist st.x₂ r - t :=
    dist_moveToward_right st.x₂ r ht0 ht2
  have h23' : dist (moveToward st.x₂ r t) st.x₃ = dist st.x₂ st.x₃ + t := by
    have h3r0 : dist st.x₃ r = dist st.x₃ st.x₂ + dist st.x₂ r := he.dist_yz
    have h3r1 : dist st.x₃ r = dist st.x₃ (moveToward st.x₂ r t) +
        dist (moveToward st.x₂ r t) r := he'.dist_yz
    rw [dist_comm (moveToward st.x₂ r t) st.x₃, dist_comm st.x₂ st.x₃]
    linarith
  have ha0 : 0 ≤ p.a * t := mul_nonneg (le_of_lt p.ha_pos) ht0
  refine ⟨⟨hv.1, hv.2.1, by simp only [phaseIITraj2]; linarith [hv.2.2]⟩,
    he', dist_moveToward_right _ _ ha0 ht1, h2r', h23',
    dist_left_moveToward _ _ ha0 ht1, dist_left_moveToward _ _ ht0 ht2⟩

theorem phaseIITraj3_valid {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) {st : TrackerState E} {r : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r st.x₃)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ phaseIIDur3 p st r) :
    let st' := phaseIITraj3 p st r t
    ValidState st' ∧
    IsTripodCenter st'.x₂ st'.x₃ r st'.x₃ ∧
    dist st'.x₁ r = dist st.x₁ r - p.a * t ∧
    dist st'.x₃ r = dist st.x₃ r - t ∧
    dist st'.x₂ st'.x₃ = dist st.x₂ st.x₃ + t ∧
    dist st.x₁ st'.x₁ = p.a * t ∧
    dist st.x₃ st'.x₃ = t := by
  have ht1 : p.a * t ≤ dist st.x₁ r := by
    have h := le_trans ht (min_le_left _ _)
    have hm := mul_le_mul_of_nonneg_left h (le_of_lt p.ha_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt p.ha_pos)] at hm
  have ht3 : t ≤ dist st.x₃ r := le_trans ht (min_le_right _ _)
  have he_symm : IsTripodCenter st.x₃ st.x₂ r st.x₃ := he.symm_xy
  have he'_symm := isTripodCenter_moveToward_one he_symm ht0 ht3
  have he' : IsTripodCenter st.x₂ (moveToward st.x₃ r t) r (moveToward st.x₃ r t) :=
    he'_symm.symm_xy
  have h3r' : dist (moveToward st.x₃ r t) r = dist st.x₃ r - t :=
    dist_moveToward_right st.x₃ r ht0 ht3
  have h23' : dist st.x₂ (moveToward st.x₃ r t) = dist st.x₂ st.x₃ + t := by
    have h2r0 : dist st.x₂ r = dist st.x₂ st.x₃ + dist st.x₃ r := he.dist_xz
    have h2r1 : dist st.x₂ r = dist st.x₂ (moveToward st.x₃ r t) +
        dist (moveToward st.x₃ r t) r := he'.dist_xz
    linarith
  have ha0 : 0 ≤ p.a * t := mul_nonneg (le_of_lt p.ha_pos) ht0
  refine ⟨⟨hv.1, hv.2.1, by simp only [phaseIITraj3]; linarith [hv.2.2]⟩,
    he', dist_moveToward_right _ _ ha0 ht1, h3r', h23',
    dist_left_moveToward _ _ ha0 ht1, dist_left_moveToward _ _ ht0 ht3⟩

/-- Phase II step (single unobstructed passive taxi moving toward `r` at speed `1`, active taxi
at speed `a`, returning the final state, duration, and arc-length cost). -/
noncomputable def phaseIIStep {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) : TrackerState E × ℝ × ℝ :=
  if dist st.x₁ r = 0 then (st, 0, 0)
  else if dist st.x₂ e = 0 then
    let τ := phaseIIDur2 p st r
    (phaseIITraj2 p st r τ, τ, (p.a + 1) * τ)
  else
    let τ := phaseIIDur3 p st r
    (phaseIITraj3 p st r τ, τ, (p.a + 1) * τ)

theorem phaseIIStep_of_x₁ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) (h : dist st.x₁ r = 0) :
    phaseIIStep p st r e = (st, 0, 0) := by
  unfold phaseIIStep; exact ite_eq_left h

theorem phaseIIStep_of_x₂ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r e : E)
    (h1 : dist st.x₁ r ≠ 0) (h2 : dist st.x₂ e = 0) :
    phaseIIStep p st r e =
      (phaseIITraj2 p st r (phaseIIDur2 p st r), phaseIIDur2 p st r,
        (p.a + 1) * phaseIIDur2 p st r) := by
  unfold phaseIIStep; rw [ite_eq_right h1, ite_eq_left h2]

theorem phaseIIStep_of_x₃ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r e : E)
    (h1 : dist st.x₁ r ≠ 0) (h2 : dist st.x₂ e ≠ 0) :
    phaseIIStep p st r e =
      (phaseIITraj3 p st r (phaseIIDur3 p st r), phaseIIDur3 p st r,
        (p.a + 1) * phaseIIDur3 p st r) := by
  unfold phaseIIStep; rw [ite_eq_right h1, ite_eq_right h2]

/-- Full continuous movement phase of `TripodTracker` (Algorithm 1, lines 204–218) with fixed
branching point `e`: three Phase I segments followed by one Phase II segment. Returns
`(finalState, totalTime, totalArcLengthCost)`. -/
noncomputable def movePhaseWith {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) : TrackerState E × ℝ × ℝ :=
  let st₁ := phaseIStep p st r e
  let st₂ := phaseIStep p st₁ r e
  let st₃ := phaseIStep p st₂ r e
  let res₄ := phaseIIStep p st₃ r e
  let T := phaseIDur p st r e + phaseIDur p st₁ r e + phaseIDur p st₂ r e + res₄.2.1
  let C := phaseIStepCost p st r e + phaseIStepCost p st₁ r e + phaseIStepCost p st₂ r e + res₄.2.2
  (res₄.1, T, C)

theorem movePhaseWith_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) (st : TrackerState E) (r e : E) :
    movePhaseWith p st r e =
      let st₁ := phaseIStep p st r e
      let st₂ := phaseIStep p st₁ r e
      let st₃ := phaseIStep p st₂ r e
      let res₄ := phaseIIStep p st₃ r e
      (res₄.1,
       phaseIDur p st r e + phaseIDur p st₁ r e + phaseIDur p st₂ r e + res₄.2.1,
       phaseIStepCost p st r e + phaseIStepCost p st₁ r e + phaseIStepCost p st₂ r e +
         res₄.2.2) := by rfl

/-- Full continuous movement phase in `BoundedContinuousFunction S ℝ`, choosing
`e = tripodCenter st.x₂ st.x₃ r`. -/
noncomputable def movePhase {S : Type u} [TopologicalSpace S]
    (p : SpeedParams) (st : TrackerState (BoundedContinuousFunction S ℝ))
    (r : BoundedContinuousFunction S ℝ) :
    TrackerState (BoundedContinuousFunction S ℝ) × ℝ × ℝ :=
  movePhaseWith p st r (tripodCenter st.x₂ st.x₃ r)

theorem movePhase_eq {S : Type u} [TopologicalSpace S]
    (p : SpeedParams) (st : TrackerState (BoundedContinuousFunction S ℝ))
    (r : BoundedContinuousFunction S ℝ) :
    movePhase p st r = movePhaseWith p st r (tripodCenter st.x₂ st.x₃ r) := by rfl

theorem phaseIStep_three_stop {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) {st : TrackerState E} {r e : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e) :
    let st₁ := phaseIStep p st r e
    let st₂ := phaseIStep p st₁ r e
    let st₃ := phaseIStep p st₂ r e
    dist st₃.x₁ r = 0 ∨ dist st₃.x₂ e = 0 ∨ dist st₃.x₃ e = 0 := by
  dsimp only
  set st₁ := phaseIStep p st r e
  set st₂ := phaseIStep p st₁ r e
  set st₃ := phaseIStep p st₂ r e
  have hv₁ := phaseITraj_valid p hv he (phaseIDur_nonneg p st r e) le_rfl
  have he₁ := (phaseITraj_dists p he (phaseIDur_nonneg p st r e) le_rfl).2.2.2.2.2.2
  have hv₂ := phaseITraj_valid p hv₁ he₁ (phaseIDur_nonneg p st₁ r e) le_rfl
  have he₂ := (phaseITraj_dists p he₁ (phaseIDur_nonneg p st₁ r e) le_rfl).2.2.2.2.2.2
  have hp1 := phaseIStep_progress p hv he
  dsimp only at hp1
  rcases hp1 with h | hc₁
  · have hd1 : phaseIDur p st₁ r e = 0 := phaseIDur_eq_zero_of p st₁ r e h
    have hst2 : st₂ = st₁ := by rw [show st₂ = phaseITraj p st₁ r e (phaseIDur p st₁ r e) from rfl,
      hd1, phaseITraj_zero]
    have hd2 : phaseIDur p st₂ r e = 0 := by rw [hst2]; exact hd1
    have hst3 : st₃ = st₁ := by rw [show st₃ = phaseITraj p st₂ r e (phaseIDur p st₂ r e) from rfl,
      hd2, phaseITraj_zero, hst2]
    rwa [hst3]
  · have hp2 := phaseIStep_progress p hv₁ he₁
    dsimp only at hp2
    rcases hp2 with h | hc₂
    · have hd2 : phaseIDur p st₂ r e = 0 := phaseIDur_eq_zero_of p st₂ r e h
      have hst3 : st₃ = st₂ := by
        rw [show st₃ = phaseITraj p st₂ r e (phaseIDur p st₂ r e) from rfl, hd2, phaseITraj_zero]
      rwa [hst3]
    · have hp3 := phaseIStep_progress p hv₂ he₂
      dsimp only at hp3
      rcases hp3 with h | hc₃
      · exact h
      · exfalso
        have hle := eqCount_le_two st₃ e
        change eqCount st e < eqCount st₁ e at hc₁
        change eqCount st₁ e < eqCount st₂ e at hc₂
        change eqCount st₂ e < eqCount st₃ e at hc₃
        omega

theorem movePhaseWith_spec {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : SpeedParams) {st : TrackerState E} {r e : E}
    (hv : ValidState st) (he : IsTripodCenter st.x₂ st.x₃ r e) :
    let res := movePhaseWith p st r e
    ValidState res.1 ∧
    (res.1.x₁ = r ∨ res.1.x₂ = r ∨ res.1.x₃ = r) ∧
    0 ≤ res.2.1 ∧
    dist res.1.x₁ r = dist st.x₁ r - p.a * res.2.1 ∧
    tripleDistSum st.toTriple res.1.toTriple ≤ res.2.2 := by
  set st₁ := phaseIStep p st r e
  set st₂ := phaseIStep p st₁ r e
  set st₃ := phaseIStep p st₂ r e
  have ht0 := phaseIDur_nonneg p st r e
  have hv₁ := phaseITraj_valid p hv he ht0 le_rfl
  obtain ⟨hd1₁, _, _, hx1₁, hx2₁, hx3₁, he₁⟩ := phaseITraj_dists p he ht0 le_rfl
  have ht1 := phaseIDur_nonneg p st₁ r e
  have hv₂ := phaseITraj_valid p hv₁ he₁ ht1 le_rfl
  obtain ⟨hd1₂, _, _, hx1₂, hx2₂, hx3₂, he₂⟩ := phaseITraj_dists p he₁ ht1 le_rfl
  have ht2 := phaseIDur_nonneg p st₂ r e
  have hv₃ := phaseITraj_valid p hv₂ he₂ ht2 le_rfl
  obtain ⟨hd1₃, _, _, hx1₃, hx2₃, hx3₃, he₃⟩ := phaseITraj_dists p he₂ ht2 le_rfl
  have hstop₃ : dist st₃.x₁ r = 0 ∨ dist st₃.x₂ e = 0 ∨ dist st₃.x₃ e = 0 := by
    have hp1 := phaseIStep_progress p hv he
    dsimp only at hp1
    rcases hp1 with h | hc₁
    · have hd1 : phaseIDur p st₁ r e = 0 := by unfold phaseIDur; exact ite_eq_left h
      have hst2 : st₂ = st₁ := by
        change phaseITraj p st₁ r e (phaseIDur p st₁ r e) = st₁
        rw [hd1, phaseITraj_zero]
      have hd2 : phaseIDur p st₂ r e = 0 := by rw [hst2]; exact hd1
      have hst3 : st₃ = st₁ := by
        change phaseITraj p st₂ r e (phaseIDur p st₂ r e) = st₁
        rw [hd2, phaseITraj_zero, hst2]
      rwa [hst3]
    · have hp2 := phaseIStep_progress p hv₁ he₁
      dsimp only at hp2
      rcases hp2 with h | hc₂
      · have hd2 : phaseIDur p st₂ r e = 0 := by unfold phaseIDur; exact ite_eq_left h
        have hst3 : st₃ = st₂ := by
          change phaseITraj p st₂ r e (phaseIDur p st₂ r e) = st₂
          rw [hd2, phaseITraj_zero]
        rwa [hst3]
      · have hp3 := phaseIStep_progress p hv₂ he₂
        dsimp only at hp3
        rcases hp3 with h | hc₃
        · exact h
        · exfalso
          have hle := eqCount_le_two st₃ e
          change eqCount st e < eqCount st₁ e at hc₁
          change eqCount st₁ e < eqCount st₂ e at hc₂
          change eqCount st₂ e < eqCount st₃ e at hc₃
          omega
  have htri_pre : tripleDistSum st.toTriple st₃.toTriple ≤
      phaseIStepCost p st r e + phaseIStepCost p st₁ r e + phaseIStepCost p st₂ r e := by
    rw [tripleDistSum_eq]
    dsimp only [TrackerState.toTriple]
    unfold phaseIStepCost
    have h1 : dist st.x₁ st₃.x₁ ≤ dist st.x₁ st₁.x₁ + dist st₁.x₁ st₂.x₁ + dist st₂.x₁ st₃.x₁ := by
      calc dist st.x₁ st₃.x₁ ≤ dist st.x₁ st₂.x₁ + dist st₂.x₁ st₃.x₁ := dist_triangle _ _ _
        _ ≤ _ := by linarith [dist_triangle st.x₁ st₁.x₁ st₂.x₁]
    have h2 : dist st.x₂ st₃.x₂ ≤ dist st.x₂ st₁.x₂ + dist st₁.x₂ st₂.x₂ + dist st₂.x₂ st₃.x₂ := by
      calc dist st.x₂ st₃.x₂ ≤ dist st.x₂ st₂.x₂ + dist st₂.x₂ st₃.x₂ := dist_triangle _ _ _
        _ ≤ _ := by linarith [dist_triangle st.x₂ st₁.x₂ st₂.x₂]
    have h3 : dist st.x₃ st₃.x₃ ≤ dist st.x₃ st₁.x₃ + dist st₁.x₃ st₂.x₃ + dist st₂.x₃ st₃.x₃ := by
      calc dist st.x₃ st₃.x₃ ≤ dist st.x₃ st₂.x₃ + dist st₂.x₃ st₃.x₃ := dist_triangle _ _ _
        _ ≤ _ := by linarith [dist_triangle st.x₃ st₁.x₃ st₂.x₃]
    change dist st.x₁ st₁.x₁ = p.a * phaseIDur p st r e at hx1₁
    change dist st.x₂ st₁.x₂ =
      passiveSpeed p (dist st.x₂ e) st.ℓ₂ * phaseIDur p st r e at hx2₁
    change dist st.x₃ st₁.x₃ =
      passiveSpeed p (dist st.x₃ e) st.ℓ₃ * phaseIDur p st r e at hx3₁
    change dist st₁.x₁ st₂.x₁ = p.a * phaseIDur p st₁ r e at hx1₂
    change dist st₁.x₂ st₂.x₂ =
      passiveSpeed p (dist st₁.x₂ e) st₁.ℓ₂ * phaseIDur p st₁ r e at hx2₂
    change dist st₁.x₃ st₂.x₃ =
      passiveSpeed p (dist st₁.x₃ e) st₁.ℓ₃ * phaseIDur p st₁ r e at hx3₂
    change dist st₂.x₁ st₃.x₁ = p.a * phaseIDur p st₂ r e at hx1₃
    change dist st₂.x₂ st₃.x₂ =
      passiveSpeed p (dist st₂.x₂ e) st₂.ℓ₂ * phaseIDur p st₂ r e at hx2₃
    change dist st₂.x₃ st₃.x₃ =
      passiveSpeed p (dist st₂.x₃ e) st₂.ℓ₃ * phaseIDur p st₂ r e at hx3₃
    linarith
  change dist st₁.x₁ r = dist st.x₁ r - p.a * phaseIDur p st r e at hd1₁
  change dist st₂.x₁ r = dist st₁.x₁ r - p.a * phaseIDur p st₁ r e at hd1₂
  change dist st₃.x₁ r = dist st₂.x₁ r - p.a * phaseIDur p st₂ r e at hd1₃
  dsimp only [movePhaseWith, phaseIIStep]
  split_ifs with h1r h2e
  · refine ⟨hv₃, Or.inl (dist_eq_zero.1 h1r), by linarith, by linarith, by linarith⟩
  · have hx2e : st₃.x₂ = e := dist_eq_zero.1 h2e
    have he₃' : IsTripodCenter st₃.x₂ st₃.x₃ r st₃.x₂ := hx2e ▸ he₃
    have hτ := phaseIIDur2_nonneg p st₃ r
    obtain ⟨hv₄, _, hd1₄, hd2r₄, _, hx1₄, hx2₄⟩ := phaseIITraj2_valid p hv₃ he₃' hτ le_rfl
    set st₄ := phaseIITraj2 p st₃ r (phaseIIDur2 p st₃ r)
    change dist st₄.x₁ r = dist st₃.x₁ r - p.a * phaseIIDur2 p st₃ r at hd1₄
    change dist st₄.x₂ r = dist st₃.x₂ r - phaseIIDur2 p st₃ r at hd2r₄
    change dist st₃.x₁ st₄.x₁ = p.a * phaseIIDur2 p st₃ r at hx1₄
    change dist st₃.x₂ st₄.x₂ = phaseIIDur2 p st₃ r at hx2₄
    have hreach : st₄.x₁ = r ∨ st₄.x₂ = r ∨ st₄.x₃ = r := by
      rcases min_cases (dist st₃.x₁ r / p.a) (dist st₃.x₂ r) with ⟨hm, _⟩ | ⟨hm, _⟩
      · left
        apply dist_eq_zero.1
        rw [hd1₄, phaseIIDur2, hm, mul_div_cancel₀ _ (ne_of_gt p.ha_pos), sub_self]
      · right; left
        apply dist_eq_zero.1
        rw [hd2r₄, phaseIIDur2, hm, sub_self]
    refine ⟨hv₄, hreach, by linarith, by linarith, ?_⟩
    have htri4 : tripleDistSum st.toTriple st₄.toTriple ≤
        tripleDistSum st.toTriple st₃.toTriple + (p.a + 1) * phaseIIDur2 p st₃ r := by
      rw [tripleDistSum_eq, tripleDistSum_eq]
      dsimp only [TrackerState.toTriple]
      have hx3eq : st₄.x₃ = st₃.x₃ := rfl
      rw [hx3eq]
      linarith [dist_triangle st.x₁ st₃.x₁ st₄.x₁, dist_triangle st.x₂ st₃.x₂ st₄.x₂]
    linarith
  · have h3e : dist st₃.x₃ e = 0 := by
      rcases hstop₃ with h | h | h
      · exact (h1r h).elim
      · exact (h2e h).elim
      · exact h
    have hx3e : st₃.x₃ = e := dist_eq_zero.1 h3e
    have he₃' : IsTripodCenter st₃.x₂ st₃.x₃ r st₃.x₃ := hx3e ▸ he₃
    have hτ := phaseIIDur3_nonneg p st₃ r
    obtain ⟨hv₄, _, hd1₄, hd3r₄, _, hx1₄, hx3₄⟩ := phaseIITraj3_valid p hv₃ he₃' hτ le_rfl
    set st₄ := phaseIITraj3 p st₃ r (phaseIIDur3 p st₃ r)
    change dist st₄.x₁ r = dist st₃.x₁ r - p.a * phaseIIDur3 p st₃ r at hd1₄
    change dist st₄.x₃ r = dist st₃.x₃ r - phaseIIDur3 p st₃ r at hd3r₄
    change dist st₃.x₁ st₄.x₁ = p.a * phaseIIDur3 p st₃ r at hx1₄
    change dist st₃.x₃ st₄.x₃ = phaseIIDur3 p st₃ r at hx3₄
    have hreach : st₄.x₁ = r ∨ st₄.x₂ = r ∨ st₄.x₃ = r := by
      rcases min_cases (dist st₃.x₁ r / p.a) (dist st₃.x₃ r) with ⟨hm, _⟩ | ⟨hm, _⟩
      · left
        apply dist_eq_zero.1
        rw [hd1₄, phaseIIDur3, hm, mul_div_cancel₀ _ (ne_of_gt p.ha_pos), sub_self]
      · right; right
        apply dist_eq_zero.1
        rw [hd3r₄, phaseIIDur3, hm, sub_self]
    refine ⟨hv₄, hreach, by linarith, by linarith, ?_⟩
    have htri4 : tripleDistSum st.toTriple st₄.toTriple ≤
        tripleDistSum st.toTriple st₃.toTriple + (p.a + 1) * phaseIIDur3 p st₃ r := by
      rw [tripleDistSum_eq, tripleDistSum_eq]
      dsimp only [TrackerState.toTriple]
      have hx2eq : st₄.x₂ = st₃.x₂ := rfl
      rw [hx2eq]
      linarith [dist_triangle st.x₁ st₃.x₁ st₄.x₁, dist_triangle st.x₃ st₃.x₃ st₄.x₃]
    linarith

/-! ### Reorganization and Relocation Phases (Algorithm 1, lines 219–230) -/

/-- Index of the online taxi serving request `r` after `movePhase`. -/
noncomputable def reorgIdx {E : Type u} (st : TrackerState E) (r : E) : TaxiIdx := by
  classical
  exact if st.x₁ = r then .active else if st.x₃ = r then .passive3 else .passive2

theorem reorgIdx_serves {E : Type u} {st : TrackerState E} {r : E}
    (h : st.x₁ = r ∨ st.x₂ = r ∨ st.x₃ = r) :
    st.toTriple.get (reorgIdx st r) = r := by
  classical
  unfold reorgIdx
  split_ifs with h1 h3
  · simpa [TrackerState.toTriple] using h1
  · simpa [TrackerState.toTriple] using h3
  · rcases h with h1' | h2' | h3'
    · exact (h1 h1').elim
    · simpa [TrackerState.toTriple] using h2'
    · exact (h3 h3').elim

theorem reorgIdx_active_iff {E : Type u} (st : TrackerState E) (r : E) :
    reorgIdx st r = .active ↔ st.x₁ = r := by
  classical
  by_cases h1 : st.x₁ = r <;> by_cases h3 : st.x₃ = r <;> simp [reorgIdx, h1, h3]

theorem reorgIdx_passive3_iff {E : Type u} (st : TrackerState E) (r : E) :
    reorgIdx st r = .passive3 ↔ st.x₁ ≠ r ∧ st.x₃ = r := by
  classical
  by_cases h1 : st.x₁ = r <;> by_cases h3 : st.x₃ = r <;> simp [reorgIdx, h1, h3]

theorem reorgIdx_passive2_iff {E : Type u} (st : TrackerState E) (r : E) :
    reorgIdx st r = .passive2 ↔ st.x₁ ≠ r ∧ st.x₃ ≠ r := by
  classical
  by_cases h1 : st.x₁ = r <;> by_cases h3 : st.x₃ = r <;> simp [reorgIdx, h1, h3]

/-- Reorganization update (Algorithm 1, lines 219–229), handling `x₁ = r`, `x₃ = r`, and the
symmetric case `x₂ = r`. -/
noncomputable def reorgPhase {E : Type u} [PseudoMetricSpace E]
    (st : TrackerState E) (r : E) : TrackerState E :=
  match reorgIdx st r with
  | .active => st
  | .passive3 =>
      ⟨st.x₃, st.x₂, st.x₁,
       min (st.ℓ₂ + arm st.x₁ st.x₂ st.x₃) (dist st.x₁ st.x₂),
       max 0 (st.ℓ₃ - dist st.x₁ st.x₃)⟩
  | .passive2 =>
      ⟨st.x₂, st.x₁, st.x₃,
       max 0 (st.ℓ₂ - dist st.x₁ st.x₂),
       min (st.ℓ₃ + arm st.x₁ st.x₃ st.x₂) (dist st.x₁ st.x₃)⟩

theorem reorgPhase_of_active {E : Type u} [PseudoMetricSpace E]
    {st : TrackerState E} {r : E} (h : reorgIdx st r = .active) :
    reorgPhase st r = st := by
  unfold reorgPhase; rw [h]

theorem reorgPhase_of_passive3 {E : Type u} [PseudoMetricSpace E]
    {st : TrackerState E} {r : E} (h : reorgIdx st r = .passive3) :
    reorgPhase st r =
      ⟨st.x₃, st.x₂, st.x₁,
       min (st.ℓ₂ + arm st.x₁ st.x₂ st.x₃) (dist st.x₁ st.x₂),
       max 0 (st.ℓ₃ - dist st.x₁ st.x₃)⟩ := by
  unfold reorgPhase; rw [h]

theorem reorgPhase_of_passive2 {E : Type u} [PseudoMetricSpace E]
    {st : TrackerState E} {r : E} (h : reorgIdx st r = .passive2) :
    reorgPhase st r =
      ⟨st.x₂, st.x₁, st.x₃,
       max 0 (st.ℓ₂ - dist st.x₁ st.x₂),
       min (st.ℓ₃ + arm st.x₁ st.x₃ st.x₂) (dist st.x₁ st.x₃)⟩ := by
  unfold reorgPhase; rw [h]

theorem reorgPhase_toTriple {E : Type u} [PseudoMetricSpace E]
    (st : TrackerState E) (r : E) :
    (reorgPhase st r).toTriple = st.toTriple.reindex (reorgIdx st r) := by
  unfold reorgPhase
  cases reorgIdx st r <;> simp [TrackerState.toTriple]

/-- **Claim `cl:intervalInvariant`** (reorganization part, `main.tex:251-255`): reorganization
preserves `ValidState`. -/
theorem reorgPhase_valid {E : Type u} [PseudoMetricSpace E]
    {st : TrackerState E} (hv : ValidState st) (r : E) :
    ValidState (reorgPhase st r) := by
  rcases hv with ⟨hℓ₂, hℓ₃, hsum⟩
  unfold reorgPhase
  cases reorgIdx st r
  · exact ⟨hℓ₂, hℓ₃, hsum⟩
  · refine ⟨le_max_left _ _, le_min (by linarith [arm_nonneg st.x₁ st.x₃ st.x₂]) dist_nonneg, ?_⟩
    dsimp only
    rcases le_or_gt (st.ℓ₂ - dist st.x₁ st.x₂) 0 with h0 | hpos
    · rw [max_eq_left h0, zero_add]
      exact min_le_right _ _
    · rw [max_eq_right (le_of_lt hpos), arm_comm st.x₁ st.x₃ st.x₂]
      have h1 : min (st.ℓ₃ + arm st.x₁ st.x₂ st.x₃) (dist st.x₁ st.x₃) ≤
          st.ℓ₃ + arm st.x₁ st.x₂ st.x₃ := min_le_left _ _
      have h12 : arm st.x₁ st.x₂ st.x₃ + arm st.x₂ st.x₁ st.x₃ = dist st.x₁ st.x₂ :=
        arm_add_arm_eq_dist st.x₁ st.x₂ st.x₃
      have h23 : arm st.x₂ st.x₁ st.x₃ + arm st.x₃ st.x₁ st.x₂ = dist st.x₂ st.x₃ := by
        rw [arm_comm st.x₂ st.x₁ st.x₃, arm_comm st.x₃ st.x₁ st.x₂]
        exact arm_add_arm_eq_dist st.x₂ st.x₃ st.x₁
      have h13 : arm st.x₃ st.x₁ st.x₂ ≤ dist st.x₁ st.x₃ := by
        rw [dist_comm]; exact arm_le_dist_left st.x₃ st.x₁ st.x₂
      linarith
  · refine ⟨le_min (by linarith [arm_nonneg st.x₁ st.x₂ st.x₃]) dist_nonneg, le_max_left _ _, ?_⟩
    dsimp only
    rcases le_or_gt (st.ℓ₃ - dist st.x₁ st.x₃) 0 with h0 | hpos
    · rw [max_eq_left h0, add_zero, dist_comm]
      exact min_le_right _ _
    · rw [max_eq_right (le_of_lt hpos)]
      have h1 : min (st.ℓ₂ + arm st.x₁ st.x₂ st.x₃) (dist st.x₁ st.x₂) ≤
          st.ℓ₂ + arm st.x₁ st.x₂ st.x₃ := min_le_left _ _
      have h13 : arm st.x₁ st.x₂ st.x₃ + arm st.x₃ st.x₁ st.x₂ = dist st.x₁ st.x₃ := by
        rw [arm_comm st.x₁ st.x₂ st.x₃]
        exact arm_add_arm_eq_dist st.x₁ st.x₃ st.x₂
      have h23 : arm st.x₂ st.x₁ st.x₃ + arm st.x₃ st.x₁ st.x₂ = dist st.x₂ st.x₃ := by
        rw [arm_comm st.x₂ st.x₁ st.x₃, arm_comm st.x₃ st.x₁ st.x₂]
        exact arm_add_arm_eq_dist st.x₂ st.x₃ st.x₁
      have h21 : arm st.x₂ st.x₁ st.x₃ ≤ dist st.x₂ st.x₁ := arm_le_dist_left st.x₂ st.x₁ st.x₃
      linarith

/-- Relocation phase (Algorithm 1, line 230): active taxi moves from `r` to drop-off point `s`. -/
def relocPhase {E : Type u} (st : TrackerState E) (s : E) : TrackerState E :=
  ⟨s, st.x₂, st.x₃, st.ℓ₂, st.ℓ₃⟩

theorem relocPhase_eq {E : Type u} (st : TrackerState E) (s : E) :
    relocPhase st s = ⟨s, st.x₂, st.x₃, st.ℓ₂, st.ℓ₃⟩ := by rfl

theorem relocPhase_valid {E : Type u} [PseudoMetricSpace E]
    {st : TrackerState E} (hv : ValidState st) (s : E) :
    ValidState (relocPhase st s) := hv

theorem relocPhase_toTriple {E : Type u} (st : TrackerState E) (s : E) :
    (relocPhase st s).toTriple = st.toTriple.relocActive s := by
  rw [TaxiTriple.relocActive_eq]
  rfl

/-! ### `TripodTracker` as a Virtual Runner and Real Online Algorithm -/

/-- A `TrackerState` paired with its disjoint-interval invariant `ValidState`. -/
@[ext]
structure ValidTrackerState (E : Type u) [PseudoMetricSpace E] : Type u where
  /-- Underlying tracker state `(x₁, x₂, x₃, ℓ₂, ℓ₃)`. -/
  state : TrackerState E
  /-- Proof of the disjoint-interval invariant. -/
  valid : ValidState state

/-- `TripodTracker` packaged as a `VirtualRunner` on `BoundedContinuousFunction S ℝ`. -/
noncomputable def tripodTrackerRunner {S : Type u} [TopologicalSpace S] (p : SpeedParams) :
    VirtualRunner (BoundedContinuousFunction S ℝ)
      (ValidTrackerState (BoundedContinuousFunction S ℝ)) where
  init t := ⟨initState t, validState_initState t⟩
  pos vst := vst.state.toTriple
  pos_init _ := rfl
  step vst req :=
    let res := movePhase p vst.state req.1
    let idx := reorgIdx res.1 req.1
    let stReorg := reorgPhase res.1 req.1
    let stFinal := relocPhase stReorg req.2
    let hc := isTripodCenter_tripodCenter vst.state.x₂ vst.state.x₃ req.1
    let hvalid := relocPhase_valid
      (reorgPhase_valid (movePhaseWith_spec p vst.valid hc).1 req.1) req.2
    (res.1.toTriple, idx, ⟨stFinal, hvalid⟩)
  step_serves vst req :=
    reorgIdx_serves
      (movePhaseWith_spec p vst.valid
        (isTripodCenter_tripodCenter vst.state.x₂ vst.state.x₃ req.1)).2.1
  step_pos vst req := by
    dsimp only
    rw [relocPhase_toTriple, reorgPhase_toTriple]

theorem tripodTrackerRunner_init {S : Type u} [TopologicalSpace S] (p : SpeedParams)
    (t : TaxiTriple (BoundedContinuousFunction S ℝ)) :
    ((tripodTrackerRunner p).init t).state = initState t := by rfl

theorem tripodTrackerRunner_step_fst {S : Type u} [TopologicalSpace S] (p : SpeedParams)
    (vst : ValidTrackerState (BoundedContinuousFunction S ℝ))
    (req : BoundedContinuousFunction S ℝ × BoundedContinuousFunction S ℝ) :
    ((tripodTrackerRunner p).step vst req).1 = (movePhase p vst.state req.1).1.toTriple := by rfl

theorem tripodTrackerRunner_step_snd_fst {S : Type u} [TopologicalSpace S] (p : SpeedParams)
    (vst : ValidTrackerState (BoundedContinuousFunction S ℝ))
    (req : BoundedContinuousFunction S ℝ × BoundedContinuousFunction S ℝ) :
    ((tripodTrackerRunner p).step vst req).2.1 =
      reorgIdx (movePhase p vst.state req.1).1 req.1 := by rfl

theorem tripodTrackerRunner_step_snd_snd {S : Type u} [TopologicalSpace S] (p : SpeedParams)
    (vst : ValidTrackerState (BoundedContinuousFunction S ℝ))
    (req : BoundedContinuousFunction S ℝ × BoundedContinuousFunction S ℝ) :
    ((tripodTrackerRunner p).step vst req).2.2.state =
      relocPhase (reorgPhase (movePhase p vst.state req.1).1 req.1) req.2 := by rfl

theorem tripodTrackerRunner_pos {S : Type u} [TopologicalSpace S] (p : SpeedParams)
    (vst : ValidTrackerState (BoundedContinuousFunction S ℝ)) :
    (tripodTrackerRunner p).pos vst = vst.state.toTriple := by rfl

/-- Deterministic online algorithm `TripodTracker` on any general metric space `S`, obtained by
running the virtual `TripodTracker` in `BoundedContinuousFunction S ℝ` via the Kuratowski
isometric embedding and deferring movements back to `S`. -/
noncomputable def tripodTrackerAlg (S : Type u) [MetricSpace S] (p : SpeedParams) :
    OnlineAlgorithm S 3 :=
  deferredOnlineAlg
    (E := fun _ ↦ BoundedContinuousFunction S ℝ)
    (State := fun _ ↦ ValidTrackerState (BoundedContinuousFunction S ℝ))
    (fun _ ↦ tripodTrackerRunner p)
    (fun C₀ ↦ TauCeti.kuratowskiEmbedding (chooseTriple C₀).x₁)

theorem tripodTrackerAlg_cost_le_runCost {S : Type u} [MetricSpace S] (p : SpeedParams)
    (C₀ : Config S 3) (reqs : List (S × S)) :
    let u₀ := chooseTriple C₀
    let ι : S → BoundedContinuousFunction S ℝ := TauCeti.kuratowskiEmbedding u₀.x₁
    (tripodTrackerAlg S p).cost C₀ reqs ≤
      (tripodTrackerRunner p).runCost ((tripodTrackerRunner p).init (u₀.map ι))
        (reqs.map (Prod.map ι ι)) :=
  deferredOnlineAlg_cost_le
    (E := fun _ ↦ BoundedContinuousFunction S ℝ)
    (State := fun _ ↦ ValidTrackerState (BoundedContinuousFunction S ℝ))
    (fun _ ↦ tripodTrackerRunner p)
    (fun C ↦ TauCeti.kuratowskiEmbedding (chooseTriple C).x₁)
    C₀ (TauCeti.isometry_kuratowskiEmbedding (chooseTriple C₀).x₁) reqs

end Papers.arxiv_2510_25861
