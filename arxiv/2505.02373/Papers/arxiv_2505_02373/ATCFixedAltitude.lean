module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byeonguk Kang, Hwi Kim, Hee-Kap Ahn,
   "Guarding Terrains with Guards on a Line", arXiv:2505.02373,
   https://arxiv.org/abs/2505.02373. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2505_02373.ATCFixedGeom

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_02373.PiecewiseLinear

/-!
# Linear-Time Fixed-Altitude Guarding (Lemma 9)

This file formalizes **Lemma 9** (`lem:ATC.comparison_time`, `main.tex:583-588`; Theorem 3 in
Daescu et al. 2019): given a terrain $T$ with $n$ vertices and a fixed altitude $h \ge y(T)$, a
minimum-sized set of guards on $L(h)$ covering $T$ can be computed in $O(n)$ time.

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.minGuardsAtAltitudeM`: $O(n)$-time greedy sweep in `TimeM ℕ`
  computing a minimum-sized guard set on $L(h)$ covering $T$.
- `Papers.arxiv_2505_02373.Terrain.checkATCFeasibleM`: $O(n)$-time decision oracle for
  `T.ATCFeasible k h`.

## Main results

- `Papers.arxiv_2505_02373.Terrain.minGuardsAtAltitudeM_spec`, `minGuardsAtAltitudeM_time`:
  exactness, minimum-cardinality optimality, and $90 n$ tick bound (**Lemma 9**).
- `Papers.arxiv_2505_02373.Terrain.atcFeasible_iff_minGuards_le`: exact equivalence between
  `T.ATCFeasible k h` and `⟪T.minGuardsAtAltitudeM h⟫.length ≤ k`.
- `Papers.arxiv_2505_02373.Terrain.checkATCFeasibleM_spec`, `checkATCFeasibleM_time`:
  correctness and $91 n$ tick bound for the $O(n)$ feasibility oracle.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM

namespace Terrain

variable (T : Terrain)

/-! ### Linear-time left-to-right sweep algorithm (`minGuardsAtAltitudeM`) -/

/-- State maintained by the left-to-right greedy sweep on $L(h)$. -/
structure SweepState where
  /-- Guards placed so far (in reverse order, head is rightmost guard). -/
  guards : List ℝ
  /-- Maximum slope from the latest guard `(u_x, h)` to vertices strictly right of `u_x`. -/
  shadowSlope : WithBot ℝ
  /-- Whether the previous vertex `v_{k-1}` is covered by `guards`. -/
  prevVis : Bool
  /-- Current upper bound on the next guard's $x$-coordinate. -/
  R : WithTop ℝ
  /-- Lower convex hull deque of unseen endpoints right of the latest guard. -/
  C : Deque (ℝ × ℝ)

/-- One vertex step of the fixed-altitude greedy sweep at vertex `k` (`1 ≤ k < T.n`). -/
noncomputable def sweepStepM (h : ℝ) (k : ℕ) (hk : k < T.n) (hk1 : 1 ≤ k) (st : SweepState) :
    TimeM ℕ SweepState := do
  let vPrev := T.verts ⟨k - 1, by omega⟩
  let v := T.verts ⟨k, hk⟩
  ✓
  if st.R ≤ (v.1 : WithTop ℝ) then
    let r_x := st.R.untopD v.1
    let sh : WithBot ℝ :=
      if r_x < v.1 then (segSlope (r_x, h) v : WithBot ℝ) else ⊥
    pure ⟨r_x :: st.guards, sh, true, ⊤, Deque.empty⟩
  else
    let (R₁, C₁) ← hullTightenM h v (st.C.fLen + st.C.bLen) st.R st.C
    if R₁ ≤ (v.1 : WithTop ℝ) then
      pure ⟨v.1 :: st.guards, ⊥, true, ⊤, Deque.empty⟩
    else
      match st.guards with
      | [] =>
        let C₂ ← hullPushM h R₁ v C₁
        pure ⟨[], ⊥, false, R₁, C₂⟩
      | u_x :: _ =>
        let s_v := segSlope (u_x, h) v
        if st.shadowSlope ≤ (s_v : WithBot ℝ) then
          if st.prevVis then
            pure ⟨st.guards, (s_v : WithBot ℝ), true, R₁, C₁⟩
          else
            let M := st.shadowSlope.unbotD s_v
            let q := shadowHitPoint u_x h M vPrev v
            let C₂ ← hullPushM h R₁ q C₁
            pure ⟨st.guards, (s_v : WithBot ℝ), true, R₁, C₂⟩
        else
          if st.prevVis then
            let C₂ ← hullPushM h R₁ vPrev C₁
            let C₃ ← hullPushM h R₁ v C₂
            pure ⟨st.guards, st.shadowSlope, false, R₁, C₃⟩
          else
            let C₂ ← hullPushM h R₁ v C₁
            pure ⟨st.guards, st.shadowSlope, false, R₁, C₂⟩

/-- Amortized potential, validity, and guard-count step bound for `sweepStepM`. -/
theorem sweepStepM_pot (h : ℝ) (k : ℕ) (hk : k < T.n) (hk1 : 1 ≤ k) (st : SweepState)
    (hv : st.C.Valid) :
    (T.sweepStepM h k hk hk1 st).time + ⟪T.sweepStepM h k hk hk1 st⟫.C.pot ≤ st.C.pot + 86 ∧
    ⟪T.sweepStepM h k hk hk1 st⟫.C.Valid ∧
    ⟪T.sweepStepM h k hk hk1 st⟫.guards.length ≤ st.guards.length + 1 := by
  unfold sweepStepM
  simp only [time_bind, time_tick, ret_bind]
  by_cases hR : st.R ≤ ((T.verts ⟨k, hk⟩).1 : WithTop ℝ)
  · simp only [hR, ↓reduceIte, time_pure, ret_pure, Deque.empty_pot, List.length_cons]
    exact ⟨by omega, Deque.empty_valid, by omega⟩
  · simp only [hR, ↓reduceIte, time_bind, ret_bind]
    have hpot₁ := hullTightenM_pot h (T.verts ⟨k, hk⟩) (st.C.fLen + st.C.bLen) st.R st.C hv
    have hv₁ := hullTightenM_valid h (T.verts ⟨k, hk⟩) (st.C.fLen + st.C.bLen) st.R st.C hv
    set R₁ := ⟪hullTightenM h (T.verts ⟨k, hk⟩) (st.C.fLen + st.C.bLen) st.R st.C⟫.1
    set C₁ := ⟪hullTightenM h (T.verts ⟨k, hk⟩) (st.C.fLen + st.C.bLen) st.R st.C⟫.2
    by_cases hR₁ : R₁ ≤ ((T.verts ⟨k, hk⟩).1 : WithTop ℝ)
    · simp only [hR₁, ↓reduceIte, time_pure, ret_pure, Deque.empty_pot, List.length_cons]
      exact ⟨by omega, Deque.empty_valid, by omega⟩
    · simp only [hR₁, ↓reduceIte]
      cases hg : st.guards with
      | nil =>
        have hpot₂ := hullPushM_pot h R₁ (T.verts ⟨k, hk⟩) C₁ hv₁
        have hv₂ := hullPushM_valid h R₁ (T.verts ⟨k, hk⟩) C₁ hv₁
        simp only [time_bind, time_pure, ret_bind, ret_pure]
        exact ⟨by omega, hv₂, by omega⟩
      | cons u_x rest =>
        dsimp only
        by_cases hs : st.shadowSlope ≤ (segSlope (u_x, h) (T.verts ⟨k, hk⟩) : WithBot ℝ)
        · simp only [hs, ↓reduceIte]
          cases hpv : st.prevVis with
          | true =>
            simp only [↓reduceIte, time_pure, ret_pure]
            exact ⟨by omega, hv₁, by omega⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, time_bind, time_pure, ret_bind, ret_pure]
            set q := shadowHitPoint u_x h
              (st.shadowSlope.unbotD (segSlope (u_x, h) (T.verts ⟨k, hk⟩)))
              (T.verts ⟨k - 1, by omega⟩) (T.verts ⟨k, hk⟩)
            have hpot₂ := hullPushM_pot h R₁ q C₁ hv₁
            have hv₂ := hullPushM_valid h R₁ q C₁ hv₁
            exact ⟨by omega, hv₂, by omega⟩
        · simp only [hs, ↓reduceIte]
          cases hpv : st.prevVis with
          | true =>
            simp only [↓reduceIte, time_bind, time_pure, ret_bind, ret_pure]
            have hpot₂ := hullPushM_pot h R₁ (T.verts ⟨k - 1, by omega⟩) C₁ hv₁
            have hv₂ := hullPushM_valid h R₁ (T.verts ⟨k - 1, by omega⟩) C₁ hv₁
            set C₂ := ⟪hullPushM h R₁ (T.verts ⟨k - 1, by omega⟩) C₁⟫
            have hpot₃ := hullPushM_pot h R₁ (T.verts ⟨k, hk⟩) C₂ hv₂
            have hv₃ := hullPushM_valid h R₁ (T.verts ⟨k, hk⟩) C₂ hv₂
            exact ⟨by omega, hv₃, by omega⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, time_bind, time_pure, ret_bind, ret_pure]
            have hpot₂ := hullPushM_pot h R₁ (T.verts ⟨k, hk⟩) C₁ hv₁
            have hv₂ := hullPushM_valid h R₁ (T.verts ⟨k, hk⟩) C₁ hv₁
            exact ⟨by omega, hv₂, by omega⟩

/-- Main sweep loop processing vertices `k, k+1, ..., T.n - 1`. -/
noncomputable def sweepLoopM (h : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (st : SweepState) :
    TimeM ℕ SweepState :=
  if hk : k < T.n then do
    let st' ← T.sweepStepM h k hk hk1 st
    sweepLoopM h (k + 1) (by omega) st'
  else
    pure st
termination_by T.n - k

private lemma sweepLoopM_pot (h : ℝ) (k : ℕ) (hk1 : 1 ≤ k) (st : SweepState) (hv : st.C.Valid) :
    (T.sweepLoopM h k hk1 st).time + ⟪T.sweepLoopM h k hk1 st⟫.C.pot ≤
      st.C.pot + 86 * (T.n - k) ∧
    ⟪T.sweepLoopM h k hk1 st⟫.C.Valid ∧
    ⟪T.sweepLoopM h k hk1 st⟫.guards.length ≤ st.guards.length + (T.n - k) := by
  induction hrem : T.n - k generalizing k st with
  | zero =>
    have hnk : ¬ k < T.n := by omega
    rw [sweepLoopM]
    simp only [hnk, ↓reduceDIte, time_pure, ret_pure]
    exact ⟨by omega, hv, by omega⟩
  | succ r ih =>
    have hk : k < T.n := by omega
    rw [sweepLoopM]
    simp only [hk, ↓reduceDIte, time_bind, ret_bind]
    have ⟨hpot1, hv1, hlen1⟩ := T.sweepStepM_pot h k hk hk1 st hv
    have ⟨hpot2, hv2, hlen2⟩ :=
      ih (k + 1) (by omega) ⟪T.sweepStepM h k hk hk1 st⟫ hv1 (by omega)
    exact ⟨by omega, hv2, by omega⟩

/-- **Lemma 9** ($O(n)$-time fixed-altitude algorithm, `lem:ATC.comparison_time`,
`main.tex:583-588`, Theorem 3 in Daescu et al. 2019): computes a minimum-sized list of guard
$x$-coordinates on $L(h)$ covering $T$ in at most `90 * T.n` ticks. -/
noncomputable def minGuardsAtAltitudeM (h : ℝ) : TimeM ℕ (List ℝ) := do
  let v₀ := T.verts ⟨0, by have := T.hn; omega⟩
  let C₀ ← Deque.empty.pushBackM v₀
  let stFinal ← T.sweepLoopM h 1 le_rfl ⟨[], ⊥, false, ⊤, C₀⟩
  let (p1, _) ← stFinal.C.peekFrontM
  match p1 with
  | none => listReverseM stFinal.guards
  | some _ =>
    let gLast := stFinal.R.untopD T.lastVert.1
    listReverseM (gLast :: stFinal.guards)

/-- Running time of `minGuardsAtAltitudeM` is at most $90 n$ ticks ($O(n)$). -/
theorem minGuardsAtAltitudeM_time (h : ℝ) : (T.minGuardsAtAltitudeM h).time ≤ 90 * T.n := by
  unfold minGuardsAtAltitudeM
  set v₀ := T.verts ⟨0, by have := T.hn; omega⟩
  have ⟨hv₀, _⟩ := Deque.empty.pushBackM_spec v₀ Deque.empty_valid
  have hpot₀ := Deque.empty.pushBackM_pot v₀
  rw [Deque.empty_pot] at hpot₀
  simp only [time_bind]
  set C₀ := ⟪Deque.empty.pushBackM v₀⟫
  have ⟨hpot1, hv1, hlen1⟩ := T.sweepLoopM_pot h 1 le_rfl ⟨[], ⊥, false, ⊤, C₀⟩ hv₀
  dsimp only at hpot1 hlen1
  set stF := ⟪T.sweepLoopM h 1 le_rfl ⟨[], ⊥, false, ⊤, C₀⟩⟫
  have hpot2 := stF.C.peekFrontM_pot hv1
  cases hp : ⟪stF.C.peekFrontM⟫.1 with
  | none =>
    simp only [listReverseM_time, List.length_nil, zero_add] at hlen1 ⊢
    have := T.hn
    omega
  | some _ =>
    simp only [listReverseM_time, List.length_cons, List.length_nil, zero_add] at hlen1 ⊢
    have := T.hn
    omega

/-! ### Correctness and minimum-cardinality optimality proof of `minGuardsAtAltitudeM` -/

/-- Exact sweep invariant after processing vertices `0, ..., m - 1` (`1 ≤ m ≤ T.n`). -/
private def SweepInv (h : ℝ) (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ T.n) (st : SweepState) : Prop :=
  let gs := st.guards.reverse
  let xM := (T.verts ⟨m - 1, by omega⟩).1
  gs.Pairwise (· < ·) ∧
  (∀ g ∈ gs, g ≤ xM) ∧
  T.GreedyDominates h gs ∧
  (∀ g, st.guards.head? = some g →
    (∀ p ∈ T.graph, p.1 ≤ g → ∃ u ∈ gs, T.Visible (u, h) p) ∧
    (∀ j : Fin T.n, j.val < m → g < (T.verts j).1 →
      (segSlope (g, h) (T.verts j) : WithBot ℝ) ≤ st.shadowSlope) ∧
    (∀ M : ℝ, st.shadowSlope = (M : WithBot ℝ) →
      ∃ j : Fin T.n, j.val < m ∧ g < (T.verts j).1 ∧ segSlope (g, h) (T.verts j) = M)) ∧
  (st.guards = [] → st.shadowSlope = ⊥) ∧
  (st.prevVis = true ↔ ∃ g ∈ gs, T.Visible (g, h) (T.verts ⟨m - 1, by omega⟩)) ∧
  (xM : WithTop ℝ) < st.R ∧
  ∃ A : List (ℝ × ℝ),
    HullInv h st.R A st.C ∧
    st.C.toList.getLast? = A.head? ∧
    (∀ b, A.head? = some b → ∀ p ∈ A, p.1 ≤ b.1) ∧
    (∀ a ∈ A, a ∈ T.graph ∧ a.1 ≤ xM ∧ ∀ g ∈ gs, g < a.1) ∧
    (∀ a ∈ A, ∀ j : Fin T.n, j.val < m → a.1 < (T.verts j).1 → a.2 < (T.verts j).2 →
      st.R ≤ (rayHitX a (T.verts j) h : WithTop ℝ)) ∧
    (∀ r : ℝ, st.R = (r : WithTop ℝ) →
      ∃ a ∈ A, ∃ j : Fin T.n, j.val < m ∧ a.1 < (T.verts j).1 ∧ a.2 < (T.verts j).2 ∧
        rayHitX a (T.verts j) h = r) ∧
    (∀ p ∈ T.graph, p.1 ≤ xM → (∀ g ∈ gs, ¬ T.Visible (g, h) p) →
      ∃ e : Fin T.numEdges, ∃ a ∈ A, ∃ b ∈ A,
        a ∈ T.edgeSeg e ∧ b ∈ T.edgeSeg e ∧ p ∈ T.edgeSeg e ∧ a.1 ≤ p.1 ∧ p.1 ≤ b.1) ∧
    (∀ a ∈ A, (∀ g ∈ gs, ¬ T.Visible (g, h) a) ∨
      ∀ (j : Fin T.n) (x : ℝ), a.1 < (T.verts j).1 → a.2 < (T.verts j).2 →
        rayHitX a (T.verts j) h < x →
        ∃ p ∈ T.graph, p.1 ≤ xM ∧ (∀ g ∈ gs, ¬ T.Visible (g, h) p) ∧
          T.fPoint p h < (x : WithTop ℝ)) ∧
    (A ≠ [] → ∃ p ∈ T.graph, p.1 ≤ xM ∧ ∀ g ∈ gs, ¬ T.Visible (g, h) p)

/-- Key invariant preservation for one vertex step `sweepStepM`. -/
private lemma sweepStepM_inv {h : ℝ} (hh : T.maxY ≤ h) (k : ℕ) (hk : k < T.n) (hk1 : 1 ≤ k)
    (st : SweepState) (hinv : T.SweepInv h k hk1 (by omega) st) :
    T.SweepInv h (k + 1) (by omega) (by omega) ⟪T.sweepStepM h k hk hk1 st⟫ := by
  obtain ⟨hgs_pw, hgs_le, hdom, hguard_spec, hnil_sh, hprevVis, hxM_R,
    A, hHull, hlastA, hheadMax, hA_mem, hR_bound, hR_wit, hA_cov, hA_cl, hA_ne⟩ := hinv
  set vPrev := T.verts ⟨k - 1, by omega⟩
  set v := T.verts ⟨k, hk⟩
  set e : Fin T.numEdges := ⟨k - 1, by change k - 1 < T.n - 1; omega⟩
  have he_left : T.leftVert e = vPrev := by
    rw [T.leftVert_eq]; congr 1
  have he_right : T.rightVert e = v := by
    rw [T.rightVert_eq]; congr 1; apply Fin.ext; rw [T.rightIdx_val]; change (k - 1) + 1 = k; omega
  have hvv_lt : vPrev.1 < v.1 := T.strictMono_x (by change k - 1 < k; omega)
  have hvh : v.2 ≤ h := (T.vert_y_le_maxY ⟨k, hk⟩).trans hh
  have hv_k1 : T.verts ⟨k + 1 - 1, by omega⟩ = v := by congr 1
  unfold sweepStepM
  simp only [ret_bind]
  by_cases hRv : st.R ≤ ((T.verts ⟨k, hk⟩).1 : WithTop ℝ)
  · -- Step A: place guard at `r_x = st.R` (`vPrev.1 < r_x ≤ v.1`)
    simp only [hRv, ↓reduceIte, ret_pure]
    cases hR_eq : st.R with
    | top =>
      rw [hR_eq] at hRv
      exact (not_le_of_gt (WithTop.coe_lt_top v.1) hRv).elim
    | coe r_x =>
      have hr_gt : vPrev.1 < r_x := WithTop.coe_lt_coe.mp (hR_eq ▸ hxM_R)
      have hr_le : r_x ≤ v.1 := WithTop.coe_le_coe.mp (hR_eq ▸ hRv)
      have huntop : (r_x : WithTop ℝ).untopD (T.verts ⟨k, hk⟩).1 = r_x := rfl
      have hR_bound' : ∀ a ∈ A, ∀ j : Fin T.n, j.val < k → a.1 < (T.verts j).1 →
          a.2 < (T.verts j).2 → r_x ≤ rayHitX a (T.verts j) h :=
        fun a ha j hjk haj hay => WithTop.coe_le_coe.mp (hR_eq ▸ hR_bound a ha j hjk haj hay)
      have ⟨hpw', hdom', hcov'⟩ := T.place_guard_step hk hk1 hh hgs_pw hgs_le hdom
        hA_mem hR_bound' (hR_wit r_x hR_eq) hA_cov hA_cl hA_ne hr_gt hr_le
      have hgs_eq : (r_x :: st.guards).reverse = st.guards.reverse ++ [r_x] := by simp
      dsimp only [SweepInv]
      simp only [huntop, hgs_eq]
      refine ⟨hpw', ?_, hdom', ?_, (fun h => by cases h), ?_,
        WithTop.coe_lt_top _, [], hullInv_empty h ⊤, (by rw [Deque.empty_toList]; rfl),
        (fun _ h => by simp at h), (fun _ h => nomatch h), (fun _ h => nomatch h),
        (fun _ h => by cases h), ?_, (fun _ h => nomatch h), (fun h => (h rfl).elim)⟩
      · intro g hg
        rw [hv_k1]
        rcases List.mem_append.mp hg with hg' | hg'
        · exact (hgs_le g hg').trans hvv_lt.le
        · rcases List.mem_singleton.mp hg' with rfl; exact hr_le
      · intro g hg
        simp only [List.head?_cons, Option.some.injEq] at hg
        subst hg
        refine ⟨hcov', ?_, ?_⟩
        · intro j hj hgj
          have hj_eq : j = ⟨k, hk⟩ := by
            have hlt_j : (⟨k - 1, by omega⟩ : Fin T.n) < j :=
              T.strictMono_x.lt_iff_lt.mp (hr_gt.trans hgj)
            apply Fin.ext
            change k - 1 < j.val at hlt_j
            change j.val = k
            omega
          subst hj_eq
          have hlt_v : r_x < (T.verts ⟨k, hk⟩).1 := hgj
          simp only [hlt_v, ↓reduceIte, le_rfl]
        · intro M hM
          by_cases hlt_v : r_x < (T.verts ⟨k, hk⟩).1
          · simp only [hlt_v, ↓reduceIte] at hM
            exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hlt_v, WithBot.coe_inj.mp hM⟩
          · simp only [hlt_v, ↓reduceIte] at hM
            cases hM
      · simp only [true_iff, hv_k1]
        refine ⟨r_x, List.mem_append_right _ List.mem_cons_self, ?_⟩
        rcases hr_le.eq_or_lt with rfl | hlt_v
        · exact T.visible_vertical_of_maxY hh (T.vert_mem_graph _)
        · rw [T.visible_altitude_iff_left hh (T.vert_mem_graph _) hlt_v]
          intro j hgj hjv
          exfalso
          have h1 : (⟨k - 1, by omega⟩ : Fin T.n) < j :=
            T.strictMono_x.lt_iff_lt.mp (hr_gt.trans_le hgj)
          have h2 : j < ⟨k, hk⟩ := T.strictMono_x.lt_iff_lt.mp hjv
          have h1' : k - 1 < j.val := h1
          have h2' : j.val < k := h2
          omega
      · intro p hp hpk hun
        exfalso
        rw [hv_k1] at hpk
        rcases le_or_gt p.1 r_x with hpr | hrp
        · obtain ⟨u, hu, huv⟩ := hcov' p hp hpr
          exact hun u hu huv
        · apply hun r_x (List.mem_append_right _ List.mem_cons_self)
          rw [T.visible_altitude_iff_left hh hp hrp]
          intro j hgj hjp
          exfalso
          have h1 : (⟨k - 1, by omega⟩ : Fin T.n) < j :=
            T.strictMono_x.lt_iff_lt.mp (hr_gt.trans_le hgj)
          have h2 : j < ⟨k, hk⟩ := T.strictMono_x.lt_iff_lt.mp (hjp.trans_le hpk)
          have h1' : k - 1 < j.val := h1
          have h2' : j.val < k := h2
          omega
  · -- Step B: `(v.1 : WithTop ℝ) < st.R`
    simp only [hRv, ↓reduceIte, ret_bind]
    have hvR : (v.1 : WithTop ℝ) < st.R := not_le.mp hRv
    have hvA : ∀ a ∈ A, a.1 < v.1 := fun a ha => (hA_mem a ha).2.1.trans_lt hvv_lt
    have hv_d := hullInv_valid hHull
    have ⟨hR₁_le, hv_le_R₁, hR₁_v, hR₁_wit, hHull₁⟩ :=
      hullTightenM_spec h v A (st.C.fLen + st.C.bLen) st.R st.C
        (by rw [Deque.toList_length hv_d]) hHull hvA hvR hvh
    have hlast₁ : ⟪hullTightenM h v (st.C.fLen + st.C.bLen) st.R st.C⟫.2.toList.getLast? =
        A.head? := by
      rw [hullTightenM_getLast? h v _ st.R st.C hv_d, hlastA]
    set R₁ := ⟪hullTightenM h v (st.C.fLen + st.C.bLen) st.R st.C⟫.1
    set C₁ := ⟪hullTightenM h v (st.C.fLen + st.C.bLen) st.R st.C⟫.2
    have hR₁_all : ∀ a ∈ A, ∀ j : Fin T.n, j.val < k + 1 → a.1 < (T.verts j).1 →
        a.2 < (T.verts j).2 → R₁ ≤ (rayHitX a (T.verts j) h : WithTop ℝ) := by
      intro a ha j hjk haj hay
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hlt | heq
      · exact hR₁_le.trans (hR_bound a ha j hlt haj hay)
      · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
        subst hj_eq
        exact hR₁_v a ha hay
    have hR₁_wit_full : ∀ r : ℝ, R₁ = (r : WithTop ℝ) →
        ∃ a ∈ A, ∃ j : Fin T.n, j.val < k + 1 ∧ a.1 < (T.verts j).1 ∧ a.2 < (T.verts j).2 ∧
          rayHitX a (T.verts j) h = r := by
      intro r hr
      rcases hR₁_wit with heqR | ⟨a, ha, hay, heqa⟩
      · obtain ⟨a, ha, j, hjk, haj, hay, heq⟩ := hR_wit r (heqR ▸ hr)
        exact ⟨a, ha, j, by omega, haj, hay, heq⟩
      · exact ⟨a, ha, ⟨k, hk⟩, Nat.lt_succ_self k, hvA a ha, hay,
          WithTop.coe_inj.mp (heqa.symm.trans hr)⟩
    by_cases hR₁v : R₁ ≤ ((T.verts ⟨k, hk⟩).1 : WithTop ℝ)
    · -- Place guard at `v.1` (since `v.1 ≤ R₁ ≤ v.1`, so `R₁ = some v.1`)
      simp only [hR₁v, ↓reduceIte, ret_pure]
      have hR₁_eq : R₁ = (v.1 : WithTop ℝ) := le_antisymm hR₁v hv_le_R₁
      have ⟨a₀, ha₀, hay₀, heqa₀⟩ : ∃ a ∈ A, a.2 < v.2 ∧ R₁ = (rayHitX a v h : WithTop ℝ) := by
        rcases hR₁_wit with heqR | wit
        · exfalso; rw [heqR] at hR₁_eq; exact hvR.ne hR₁_eq.symm
        · exact wit
      have hpw' : (st.guards.reverse ++ [v.1]).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        refine ⟨hgs_pw, List.pairwise_singleton _ _, fun g hg y hy => ?_⟩
        rcases List.mem_singleton.mp hy with rfl
        exact (hgs_le g hg).trans_lt hvv_lt
      have hr_fA : ∀ a ∈ A, (v.1 : WithTop ℝ) ≤ T.fPoint a h := by
        intro a ha
        rw [T.le_fPoint_iff]
        intro j haj hay
        rw [WithTop.coe_le_coe]
        by_cases hjk : j.val < k + 1
        · exact WithTop.coe_le_coe.mp (hR₁_eq ▸ hR₁_all a ha j hjk haj hay)
        · have hkj : (⟨k, hk⟩ : Fin T.n) ≤ j := by change k ≤ j.val; omega
          exact (T.strictMono_x.monotone hkj).trans
            (rayHitX_ge_right_x haj hay ((T.vert_y_le_maxY j).trans hh))
      have hle_all : ∀ p ∈ T.graph, (∀ g ∈ st.guards.reverse, ¬ T.Visible (g, h) p) →
          (v.1 : WithTop ℝ) ≤ T.fPoint p h := by
        intro p hp hun
        rcases le_or_gt p.1 vPrev.1 with hp_le | hp_gt
        · obtain ⟨e', a, ha, b, hb, hae, hbe, hpe, hap, hpb⟩ := hA_cov p hp hp_le hun
          exact T.le_fPoint_on_subseg hh hae hbe hpe hap hpb (hr_fA a ha) (hr_fA b hb)
        · rcases le_or_gt p.1 v.1 with hpv | hvp
          · exact (T.visible_right_iff_le_fPoint hh hp hpv).mp (by
              rcases hpv.eq_or_lt with hpeq | hpv_lt
              · rw [← hpeq]; exact T.visible_vertical_of_maxY hh hp
              · rw [T.visible_altitude_iff_right hh hp hpv_lt]
                intro j hjp hjv
                have h1 : (⟨k - 1, by omega⟩ : Fin T.n) < j :=
                  T.strictMono_x.lt_iff_lt.mp (hp_gt.trans hjp)
                have h2 : j ≤ ⟨k, hk⟩ := T.strictMono_x.le_iff_le.mp hjv
                have hj_eq : j = ⟨k, hk⟩ := by
                  apply Fin.ext
                  change k - 1 < j.val at h1
                  change j.val ≤ k at h2
                  change j.val = k
                  omega
                rw [hj_eq]
                nlinarith [sub_pos.mpr hpv_lt])
          · exact (WithTop.coe_le_coe.mpr hvp.le).trans (T.le_fPoint hh)
      have hne_un : ∃ p ∈ T.graph, ∀ g ∈ st.guards.reverse, ¬ T.Visible (g, h) p := by
        obtain ⟨p, hp, _, hun⟩ := hA_ne (List.ne_nil_of_mem ha₀)
        exact ⟨p, hp, hun⟩
      have hsharp : ∀ x, v.1 < x → ∃ p ∈ T.graph,
          (∀ g ∈ st.guards.reverse, ¬ T.Visible (g, h) p) ∧ T.fPoint p h < (x : WithTop ℝ) := by
        intro x hx
        have heq_hit : rayHitX a₀ v h = v.1 := WithTop.coe_inj.mp (heqa₀.symm.trans hR₁_eq)
        rcases hA_cl a₀ ha₀ with ha_un | ha_lim
        · exact ⟨a₀, (hA_mem a₀ ha₀).1, ha_un,
            (T.fPoint_le_rayHitX (hvA a₀ ha₀) hay₀).trans_lt
              (WithTop.coe_lt_coe.mpr (heq_hit.symm ▸ hx))⟩
        · obtain ⟨p, hp, _, hun, hfp⟩ := ha_lim ⟨k, hk⟩ x (hvA a₀ ha₀) hay₀ (heq_hit.symm ▸ hx)
          exact ⟨p, hp, hun, hfp⟩
      have hdom' := T.greedyDominates_append hh hdom hne_un hle_all hsharp
      have hcov' : ∀ p ∈ T.graph, p.1 ≤ v.1 →
          ∃ u ∈ st.guards.reverse ++ [v.1], T.Visible (u, h) p := by
        intro p hp hpv
        by_cases hcov : ∃ g ∈ st.guards.reverse, T.Visible (g, h) p
        · obtain ⟨g, hg, hgv⟩ := hcov
          exact ⟨g, List.mem_append_left _ hg, hgv⟩
        · push Not at hcov
          exact ⟨v.1, List.mem_append_right _ List.mem_cons_self,
            (T.visible_right_iff_le_fPoint hh hp hpv).mpr (hle_all p hp hcov)⟩
      have hgs_eq : ((T.verts ⟨k, hk⟩).1 :: st.guards).reverse = st.guards.reverse ++ [v.1] := by
        simp [v]
      dsimp only [SweepInv]
      simp only [hgs_eq]
      refine ⟨hpw', ?_, hdom', ?_, (fun h => by cases h), ?_,
        WithTop.coe_lt_top _, [], hullInv_empty h ⊤, (by rw [Deque.empty_toList]; rfl),
        (fun _ h => by simp at h), (fun _ h => nomatch h), (fun _ h => nomatch h),
        (fun _ h => by cases h), ?_, (fun _ h => nomatch h), (fun h => (h rfl).elim)⟩
      · intro g hg
        rw [hv_k1]
        rcases List.mem_append.mp hg with hg' | hg'
        · exact (hgs_le g hg').trans hvv_lt.le
        · rcases List.mem_singleton.mp hg' with rfl; exact le_rfl
      · intro g hg
        simp only [List.head?_cons, Option.some.injEq] at hg
        subst hg
        refine ⟨hcov', ?_, (fun _ h => by cases h)⟩
        intro j hj hgj
        exfalso
        have h1 : j ≤ ⟨k, hk⟩ := by change j.val ≤ k; omega
        have h2 := T.strictMono_x.monotone h1
        linarith
      · simp only [true_iff, hv_k1]
        exact ⟨v.1, List.mem_append_right _ List.mem_cons_self,
          T.visible_vertical_of_maxY hh (T.vert_mem_graph _)⟩
      · intro p hp hpk hun
        rw [hv_k1] at hpk
        obtain ⟨u, hu, huv⟩ := hcov' p hp hpk
        exact (hun u hu huv).elim
    · -- `(v.1 : WithTop ℝ) < R₁` strictly!
      simp only [hR₁v, ↓reduceIte]
      have hvR₁ : (v.1 : WithTop ℝ) < R₁ := not_le.mp hR₁v
      have hHull₁' : HullInv h R₁ A C₁ := hHull₁ hvR₁
      cases hg_eq : st.guards with
      | nil =>
        -- Before guard 1: push `v` onto `C₁`
        simp only [ret_bind, ret_pure]
        have hgs_nil : st.guards.reverse = [] := by simp [hg_eq]
        have ⟨hHull₂, hlast₂⟩ := hullPushM_spec_and_last h R₁ A v C₁ hHull₁' hlast₁ hheadMax
          hvR₁ hvh (fun p hp => Or.inl (hvA p hp))
        dsimp only [SweepInv]
        refine ⟨by simp, (fun _ h => by simp at h), by simpa [hgs_nil] using hdom,
          (fun _ h => by simp at h), (fun _ => rfl), by simp, by rwa [hv_k1],
          v :: A, hHull₂, hlast₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro b hb p hp
          simp only [List.head?_cons, Option.some.injEq] at hb
          subst hb
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact le_rfl
          · exact (hvA p hp').le
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨T.vert_mem_graph _, by rw [hv_k1], fun _ hg => by simp at hg⟩
          · obtain ⟨hg', hx', hgt'⟩ := hA_mem a ha'
            exact ⟨hg', hx'.trans (by rw [hv_k1]; exact hvv_lt.le), fun _ hg => by simp at hg⟩
        · intro a ha j hjk haj hay
          rcases List.mem_cons.mp ha with rfl | ha'
          · exfalso
            have hjle : j ≤ ⟨k, hk⟩ := by change j.val ≤ k; omega
            linarith [T.strictMono_x.monotone hjle]
          · exact hR₁_all a ha' j hjk haj hay
        · intro r hr
          obtain ⟨a, ha, j, hjk, haj, hay, heq⟩ := hR₁_wit_full r hr
          exact ⟨a, List.mem_cons_of_mem v ha, j, hjk, haj, hay, heq⟩
        · intro p hp hpk hun
          rw [hv_k1] at hpk
          rcases le_or_gt p.1 vPrev.1 with hp_le | hp_gt
          · obtain ⟨e', a, ha, b, hb, hae, hbe, hpe, hap, hpb⟩ :=
              hA_cov p hp hp_le (fun _ hg => by simp [hgs_nil] at hg)
            exact ⟨e', a, List.mem_cons_of_mem v ha, b, List.mem_cons_of_mem v hb,
              hae, hbe, hpe, hap, hpb⟩
          · have hpe : p ∈ T.edgeSeg e := by
              rw [T.mem_edgeSeg_iff, he_left, he_right]
              refine ⟨hp_gt.le, hpk, ?_⟩
              rw [((T.mem_graph_iff p).mp hp).2.2,
                T.eval_eq_edgeLine (he_left.symm ▸ hp_gt.le) (he_right.symm ▸ hpk)]
            have hvPrev_A : vPrev ∈ A := by
              obtain ⟨_, _, _, b, hb, _, _, _, _, hpb⟩ :=
                hA_cov vPrev (T.vert_mem_graph _) le_rfl (fun _ hg => by simp [hgs_nil] at hg)
              have hbeq : b.1 = vPrev.1 := le_antisymm (hA_mem b hb).2.1 hpb
              have hb_v : b = vPrev :=
                T.eq_of_mem_graph_of_fst_eq (hA_mem b hb).1 (T.vert_mem_graph _) hbeq
              rwa [← hb_v]
            exact ⟨e, vPrev, List.mem_cons_of_mem v hvPrev_A, v, List.mem_cons_self,
              he_left ▸ T.leftVert_mem_edgeSeg e, he_right ▸ T.rightVert_mem_edgeSeg e,
              hpe, hp_gt.le, hpk⟩
        · intro a _
          left
          intro g hg; simp at hg
        · intro _
          exact ⟨v, T.vert_mem_graph _, by rw [hv_k1], fun _ hg => by simp at hg⟩
      | cons u_x rest =>
        -- Existing guard `u_x` (`u_x ≤ vPrev.1 < v.1`)
        have hu_head : st.guards.head? = some u_x := by simp [hg_eq]
        have hu_mem : u_x ∈ st.guards.reverse := by simp [hg_eq]
        have hu_max : ∀ g ∈ st.guards.reverse, g ≤ u_x := by
          intro g hg
          rw [hg_eq, List.reverse_cons] at hg hgs_pw
          rcases List.mem_append.mp hg with hg' | hg'
          · exact ((List.pairwise_append.mp hgs_pw).2.2 g hg' u_x List.mem_cons_self).le
          · rcases List.mem_singleton.mp hg' with rfl; exact le_rfl
        have hu_le_prev : u_x ≤ vPrev.1 := hgs_le u_x hu_mem
        have hu_lt_v : u_x < v.1 := hu_le_prev.trans_lt hvv_lt
        have ⟨hcov_u, hsh_ge, hsh_wit⟩ := hguard_spec u_x hu_head
        set s_v := segSlope (u_x, h) v
        have hv_vis_iff : (∃ g ∈ st.guards.reverse, T.Visible (g, h) v) ↔
            st.shadowSlope ≤ (s_v : WithBot ℝ) := by
          rw [T.covered_right_iff_last hh hu_max hu_mem hu_lt_v.le,
            T.visible_right_of_guard_iff_slope hh (T.vert_mem_graph _) hu_lt_v]
          constructor
          · intro hall
            cases hsh : st.shadowSlope with
            | bot => exact bot_le
            | coe M =>
              obtain ⟨j, hjk, huj, hsj⟩ := hsh_wit M hsh
              have hjv : (T.verts j).1 < v.1 :=
                T.strictMono_x (by change j.val < k; omega)
              exact WithBot.coe_le_coe.mpr (hsj ▸ hall j huj hjv)
          · intro hle j huj hjv
            have hjk : j.val < k := T.strictMono_x.lt_iff_lt.mp hjv
            exact WithBot.coe_le_coe.mp ((hsh_ge j hjk huj).trans hle)
        dsimp only
        by_cases hs_le : st.shadowSlope ≤ (segSlope (u_x, h) (T.verts ⟨k, hk⟩) : WithBot ℝ)
        · simp only [hs_le, ↓reduceIte]
          cases hprev : st.prevVis with
          | true =>
            -- Case A: `vPrev` visible and `v` visible (`e` completely visible!)
            simp only [↓reduceIte, ret_pure]
            have hv_vis : ∃ g ∈ st.guards.reverse, T.Visible (g, h) v := hv_vis_iff.mpr hs_le
            have he_cov : ∀ p ∈ T.edgeSeg e, ∃ g ∈ st.guards.reverse, T.Visible (g, h) p := by
              intro p hp
              rcases le_or_gt p.1 u_x with hpu | hup
              · exact hcov_u p (T.edgeSeg_subset_graph e hp) hpu
              · refine ⟨u_x, hu_mem, ?_⟩
                rw [T.visible_right_of_guard_iff_slope hh (T.edgeSeg_subset_graph e hp) hup]
                intro j huj hjp
                have hp' := (T.mem_edgeSeg_iff e p).mp hp
                have hjk : j.val < k :=
                  T.strictMono_x.lt_iff_lt.mp (hjp.trans_le (he_right ▸ hp'.2.1))
                have hj_le_prev : (T.verts j).1 ≤ vPrev.1 := by
                  have : j ≤ ⟨k - 1, by omega⟩ := by change j.val ≤ k - 1; omega
                  exact T.strictMono_x.monotone this
                have hpvPrev : vPrev.1 ≤ p.1 := he_left ▸ hp'.1
                have hvPrev_vis_u : T.Visible (u_x, h) vPrev := by
                  rcases hu_le_prev.eq_or_lt with heq | hlt_u
                  · exact heq ▸ T.visible_vertical_of_maxY hh (T.vert_mem_graph _)
                  · exact (T.covered_right_iff_last hh hu_max hu_mem hlt_u.le).mp
                      (hprevVis.mp hprev)
                have hu_lt_prev : u_x < vPrev.1 := huj.trans_le hj_le_prev
                have hs_prev : segSlope (u_x, h) (T.verts j) ≤ segSlope (u_x, h) vPrev := by
                  rcases hj_le_prev.eq_or_lt with heq | hlt
                  · have hje : T.verts j = vPrev :=
                      T.eq_of_mem_graph_of_fst_eq (T.vert_mem_graph j) (T.vert_mem_graph _) heq
                    rw [hje]
                  · exact (T.visible_right_of_guard_iff_slope hh (T.vert_mem_graph _) hu_lt_prev).mp
                      hvPrev_vis_u j huj hlt
                have hs_v' : segSlope (u_x, h) (T.verts j) ≤ s_v :=
                  WithBot.coe_le_coe.mp ((hsh_ge j hjk huj).trans hs_le)
                set Mj := segSlope (u_x, h) (T.verts j)
                have d1 : 0 < vPrev.1 - u_x := sub_pos.mpr hu_lt_prev
                have d2 : 0 < v.1 - u_x := sub_pos.mpr hu_lt_v
                have d3 : 0 < p.1 - u_x := sub_pos.mpr hup
                have h1 : h + Mj * (vPrev.1 - u_x) ≤ vPrev.2 := by
                  rw [segSlope_eq, le_div_iff₀ d1] at hs_prev; linarith
                have h2 : h + Mj * (v.1 - u_x) ≤ v.2 := by
                  rw [show s_v = segSlope (u_x, h) v from rfl, segSlope_eq, le_div_iff₀ d2] at hs_v'
                  linarith
                have hp_comb :
                    p.2 = vPrev.2 + (v.2 - vPrev.2) * (p.1 - vPrev.1) / (v.1 - vPrev.1) := by
                  rw [hp'.2.2, T.edgeLine_eq, T.edgeSlope_eq, he_left, he_right]
                  field_simp [(sub_pos.mpr hvv_lt).ne']
                have hge_p : h + Mj * (p.1 - u_x) ≤ p.2 := by
                  have hdx : 0 < v.1 - vPrev.1 := sub_pos.mpr hvv_lt
                  have hmul : (v.1 - vPrev.1) * (p.2 - (h + Mj * (p.1 - u_x))) =
                      (v.1 - p.1) * (vPrev.2 - (h + Mj * (vPrev.1 - u_x))) +
                      (p.1 - vPrev.1) * (v.2 - (h + Mj * (v.1 - u_x))) := by
                    rw [hp_comb]; field_simp [hdx.ne']; ring
                  have hpos_m : 0 ≤ (v.1 - vPrev.1) * (p.2 - (h + Mj * (p.1 - u_x))) := by
                    rw [hmul]; nlinarith [he_right ▸ hp'.2.1]
                  linarith [nonneg_of_mul_nonneg_right hpos_m hdx]
                rw [segSlope_eq, le_div_iff₀ d3]
                linarith
            dsimp only [SweepInv]
            rw [← hg_eq]
            refine ⟨hgs_pw, (fun g hg => (hgs_le g hg).trans (by rw [hv_k1]; exact hvv_lt.le)),
              hdom, ?_, (fun h => by rw [hg_eq] at h; cases h),
              by simpa only [true_iff, hv_k1] using hv_vis,
              by rwa [hv_k1], A, hHull₁', hlast₁, hheadMax, ?_, hR₁_all, hR₁_wit_full, ?_, ?_, ?_⟩
            · intro g hg
              rw [hg_eq] at hg
              simp only [List.head?_cons, Option.some.injEq] at hg
              subst hg
              refine ⟨hcov_u, ?_, ?_⟩
              · intro j hjk huj
                rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hlt | heq
                · exact (hsh_ge j hlt huj).trans hs_le
                · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq; rw [hj_eq]
              · intro M hM
                exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hu_lt_v, WithBot.coe_inj.mp hM⟩
            · intro a ha
              obtain ⟨h1, h2, h3⟩ := hA_mem a ha
              exact ⟨h1, h2.trans (by rw [hv_k1]; exact hvv_lt.le), h3⟩
            · intro p hp hpk hun
              rw [hv_k1] at hpk
              rcases le_or_gt p.1 vPrev.1 with hp_le | hp_gt
              · exact hA_cov p hp hp_le hun
              · exfalso
                have hpe : p ∈ T.edgeSeg e := by
                  rw [T.mem_edgeSeg_iff, he_left, he_right]
                  exact ⟨hp_gt.le, hpk, by
                    rw [((T.mem_graph_iff p).mp hp).2.2,
                      T.eval_eq_edgeLine (he_left.symm ▸ hp_gt.le) (he_right.symm ▸ hpk)]⟩
                obtain ⟨g, hg, hgv⟩ := he_cov p hpe
                exact hun g hg hgv
            · intro a ha
              rcases hA_cl a ha with hl | hr
              · exact Or.inl hl
              · refine Or.inr fun j x haj hay hhit => ?_
                obtain ⟨p, hp, hpx, hun, hfp⟩ := hr j x haj hay hhit
                exact ⟨p, hp, hpx.trans (by rw [hv_k1]; exact hvv_lt.le), hun, hfp⟩
            · intro hneA
              obtain ⟨p, hp, hpx, hun⟩ := hA_ne hneA
              exact ⟨p, hp, hpx.trans (by rw [hv_k1]; exact hvv_lt.le), hun⟩
          | false =>
            -- Case D: `vPrev` NOT visible, `v` IS visible -> push `q = shadowHitPoint`
            simp only [Bool.false_eq_true, ↓reduceIte, ret_bind, ret_pure]
            have hv_vis : ∃ g ∈ st.guards.reverse, T.Visible (g, h) v := hv_vis_iff.mpr hs_le
            have hvPrev_not : ¬ ∃ g ∈ st.guards.reverse, T.Visible (g, h) vPrev := by
              intro hcov; have := hprevVis.mpr hcov; rw [hprev] at this; cases this
            have hu_lt_prev : u_x < vPrev.1 := by
              rcases hu_le_prev.eq_or_lt with heq | hlt
              · exfalso
                exact hvPrev_not ⟨u_x, hu_mem,
                  heq ▸ T.visible_vertical_of_maxY hh (T.vert_mem_graph _)⟩
              · exact hlt
            cases hsh_eq : st.shadowSlope with
            | bot =>
              exfalso
              have := hsh_ge ⟨k - 1, by omega⟩ (by simp; omega) hu_lt_prev
              rw [hsh_eq] at this
              exact not_le_of_gt (WithBot.bot_lt_coe _) this
            | coe M =>
              have hunbot : (M : WithBot ℝ).unbotD (segSlope (u_x, h) (T.verts ⟨k, hk⟩)) = M := rfl
              have hM_le_sv : M ≤ s_v := WithBot.coe_le_coe.mp (hsh_eq ▸ hs_le)
              have hsprev_lt_M : segSlope (u_x, h) vPrev < M := by
                by_contra hge
                have hM_le : M ≤ segSlope (u_x, h) vPrev := not_lt.mp hge
                apply hvPrev_not
                refine ⟨u_x, hu_mem, ?_⟩
                rw [T.visible_right_of_guard_iff_slope hh (T.vert_mem_graph _) hu_lt_prev]
                intro j huj hjp
                have hjk : j.val < k := by
                  have : j < ⟨k - 1, by omega⟩ := T.strictMono_x.lt_iff_lt.mp hjp
                  have : j.val < k - 1 := this; omega
                exact (WithBot.coe_le_coe.mp (hsh_eq ▸ hsh_ge j hjk huj)).trans hM_le
              have ha_lt : (T.leftVert e).2 < h + M * ((T.leftVert e).1 - u_x) := by
                rw [he_left]
                have d1 : 0 < vPrev.1 - u_x := sub_pos.mpr hu_lt_prev
                rw [segSlope_eq, div_lt_iff₀ d1] at hsprev_lt_M
                linarith
              have hb_ge : h + M * ((T.rightVert e).1 - u_x) ≤ (T.rightVert e).2 := by
                rw [he_right]
                have d2 : 0 < v.1 - u_x := sub_pos.mpr hu_lt_v
                rw [show s_v =
                  segSlope (u_x, h) v from rfl, segSlope_eq, le_div_iff₀ d2] at hM_le_sv
                linarith
              set q := shadowHitPoint u_x h M vPrev v
              have ⟨hq_mem, hq_gt, hq_le, _, hq_unseen, hq_vis⟩ :=
                he_left ▸ he_right ▸ T.shadowHitPoint_spec (e := e) ha_lt hb_ge
              have hqR₁ : (q.1 : WithTop ℝ) < R₁ := (WithTop.coe_le_coe.mpr hq_le).trans_lt hvR₁
              have hqh : q.2 ≤ h := (T.point_y_le_maxY (T.edgeSeg_subset_graph e hq_mem)).trans hh
              have hq_gt_A : ∀ p ∈ A, p.1 < q.1 := fun p hp => (hA_mem p hp).2.1.trans_lt hq_gt
              have ⟨hHull₂, hlast₂⟩ := hullPushM_spec_and_last h R₁ A q C₁ hHull₁' hlast₁ hheadMax
                hqR₁ hqh (fun p hp => Or.inl (hq_gt_A p hp))
              have hvPrev_A : vPrev ∈ A := by
                obtain ⟨_, _, _, b, hb, _, _, _, _, hpb⟩ :=
                  hA_cov vPrev (T.vert_mem_graph _) le_rfl (fun g hg hv' => hvPrev_not ⟨g, hg, hv'⟩)
                have hbeq : b.1 = vPrev.1 := le_antisymm (hA_mem b hb).2.1 hpb
                have hbv : b = vPrev :=
                  T.eq_of_mem_graph_of_fst_eq (hA_mem b hb).1 (T.vert_mem_graph _) hbeq
                rwa [← hbv]
              have hq_collinear : ∀ p ∈ T.edgeSeg e, p.1 < q.1 →
                  ∀ g ∈ st.guards.reverse, ¬ T.Visible (g, h) p := by
                intro p hp hpq g hg hgv
                have hp' := (T.mem_edgeSeg_iff e p).mp hp
                have hup : u_x < p.1 := hu_lt_prev.trans_le (he_left ▸ hp'.1)
                have hgv_u : T.Visible (u_x, h) p :=
                  (T.covered_right_iff_last hh hu_max hu_mem hup.le).mp ⟨g, hg, hgv⟩
                obtain ⟨j, hjk, huj, hsj⟩ := hsh_wit M hsh_eq
                have hjp : (T.verts j).1 < p.1 := by
                  have hjle : j ≤ ⟨k - 1, by omega⟩ := by change j.val ≤ k - 1; omega
                  have hje : (T.verts j).1 ≤ vPrev.1 := T.strictMono_x.monotone hjle
                  rcases (he_left ▸ hp'.1 : vPrev.1 ≤ p.1).eq_or_lt with heq | hlt
                  · exfalso
                    have hpe : p = vPrev :=
                      T.eq_of_mem_graph_of_fst_eq (T.edgeSeg_subset_graph e hp) (T.vert_mem_graph _)
                        heq.symm
                    exact hvPrev_not ⟨g, hg, hpe ▸ hgv⟩
                  · exact hje.trans_lt hlt
                have hs_le' := (T.visible_right_of_guard_iff_slope hh
                  (T.edgeSeg_subset_graph e hp) hup).mp hgv_u j huj hjp
                rw [hsj, segSlope_eq, le_div_iff₀ (sub_pos.mpr hup)] at hs_le'
                linarith [hq_unseen p hp hpq]
              have hq_vis_all : ∀ p ∈ T.edgeSeg e, q.1 ≤ p.1 →
                  ∃ g ∈ st.guards.reverse, T.Visible (g, h) p := by
                intro p hp hqp
                have hup : u_x < p.1 := hu_lt_prev.trans (hq_gt.trans_le hqp)
                refine ⟨u_x, hu_mem, ?_⟩
                rw [T.visible_right_of_guard_iff_slope hh (T.edgeSeg_subset_graph e hp) hup]
                intro j huj hjp
                have hp' := (T.mem_edgeSeg_iff e p).mp hp
                have hjk : j.val < k :=
                  T.strictMono_x.lt_iff_lt.mp (hjp.trans_le (he_right ▸ hp'.2.1))
                have hsj_le : segSlope (u_x, h) (T.verts j) ≤ M :=
                  WithBot.coe_le_coe.mp (hsh_eq ▸ hsh_ge j hjk huj)
                have hM_le_p : M ≤ segSlope (u_x, h) p := by
                  rw [segSlope_eq, le_div_iff₀ (sub_pos.mpr hup)]
                  linarith [hq_vis p hp hqp]
                exact hsj_le.trans hM_le_p
              dsimp only [SweepInv]
              rw [hunbot, ← hg_eq]
              refine ⟨hgs_pw, (fun g hg => (hgs_le g hg).trans (by rw [hv_k1]; exact hvv_lt.le)),
                hdom, ?_, (fun h => by rw [hg_eq] at h; cases h),
                by simpa only [true_iff, hv_k1] using hv_vis,
                by rwa [hv_k1], q :: A, hHull₂, hlast₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro g hg
                rw [hg_eq] at hg
                simp only [List.head?_cons, Option.some.injEq] at hg
                subst hg
                refine ⟨hcov_u, ?_, ?_⟩
                · intro j hjk huj
                  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hlt | heq
                  · exact (hsh_ge j hlt huj).trans hs_le
                  · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq; rw [hj_eq]
                · intro M' hM'
                  exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hu_lt_v, WithBot.coe_inj.mp hM'⟩
              · intro b hb p hp
                simp only [List.head?_cons, Option.some.injEq] at hb
                subst hb
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact le_rfl
                · exact (hq_gt_A p hp').le
              · intro a ha
                rcases List.mem_cons.mp ha with rfl | ha'
                · exact ⟨T.edgeSeg_subset_graph e hq_mem, by rw [hv_k1]; exact hq_le,
                    fun g hg => (hu_max g hg).trans_lt (hu_lt_prev.trans hq_gt)⟩
                · obtain ⟨h1, h2, h3⟩ := hA_mem a ha'
                  exact ⟨h1, h2.trans (by rw [hv_k1]; exact hvv_lt.le), h3⟩
              · intro a ha j hjk haj hay
                rcases List.mem_cons.mp ha with rfl | ha'
                · have hj_eq : j = ⟨k, hk⟩ := by
                    have h1 : (⟨k - 1, by omega⟩ : Fin T.n) < j :=
                      T.strictMono_x.lt_iff_lt.mp (hq_gt.trans haj)
                    apply Fin.ext
                    change k - 1 < j.val at h1
                    change j.val = k
                    omega
                  subst hj_eq
                  have hq' := (T.mem_edgeSeg_iff e q).mp hq_mem
                  have hq2 : q.2 =
                    vPrev.2 + (v.2 - vPrev.2) * (q.1 - vPrev.1) / (v.1 - vPrev.1) := by
                    rw [hq'.2.2, T.edgeLine_eq, T.edgeSlope_eq, he_left, he_right]
                    field_simp [(sub_pos.mpr hvv_lt).ne']
                  have hq_sub : v.2 - q.2 = (v.2 - vPrev.2) * (v.1 - q.1) / (v.1 - vPrev.1) := by
                    rw [hq2]; field_simp [(sub_pos.mpr hvv_lt).ne']; ring
                  have hdy_p : 0 < v.2 - vPrev.2 := by
                    have hpos1 : 0 < v.2 - q.2 := sub_pos.mpr hay
                    have hpos2 : 0 < v.1 - q.1 := sub_pos.mpr haj
                    have hpos3 : 0 < v.1 - vPrev.1 := sub_pos.mpr hvv_lt
                    rw [hq_sub] at hpos1
                    have hmul := (div_pos_iff_of_pos_right hpos3).mp hpos1
                    nlinarith
                  have hcol : rayHitX q v h = rayHitX vPrev v h := by
                    rw [rayHitX_eq, rayHitX_eq, hq_sub, hq2]
                    have hne1 : v.1 - vPrev.1 ≠ 0 := (sub_pos.mpr hvv_lt).ne'
                    have hne2 : v.1 - q.1 ≠ 0 := (sub_pos.mpr haj).ne'
                    have hne3 : v.2 - vPrev.2 ≠ 0 := hdy_p.ne'
                    field_simp [hne1, hne2, hne3]
                    ring
                  rw [hcol]
                  exact hR₁_v vPrev hvPrev_A (by linarith)
                · exact hR₁_all a ha' j hjk haj hay
              · intro r hr
                obtain ⟨a, ha, j, hjk, haj, hay, heq⟩ := hR₁_wit_full r hr
                exact ⟨a, List.mem_cons_of_mem q ha, j, hjk, haj, hay, heq⟩
              · intro p hp hpk hun
                rw [hv_k1] at hpk
                rcases le_or_gt p.1 vPrev.1 with hp_le | hp_gt
                · obtain ⟨e', a, ha, b, hb, hae, hbe, hpe, hap, hpb⟩ := hA_cov p hp hp_le hun
                  exact ⟨e', a, List.mem_cons_of_mem q ha, b, List.mem_cons_of_mem q hb,
                    hae, hbe, hpe, hap, hpb⟩
                · have hpe : p ∈ T.edgeSeg e := by
                    rw [T.mem_edgeSeg_iff, he_left, he_right]
                    exact ⟨hp_gt.le, hpk, by
                      rw [((T.mem_graph_iff p).mp hp).2.2,
                        T.eval_eq_edgeLine (he_left.symm ▸ hp_gt.le) (he_right.symm ▸ hpk)]⟩
                  have hp_lt_q : p.1 < q.1 := by
                    by_contra hge
                    obtain ⟨g, hg, hgv⟩ := hq_vis_all p hpe (not_lt.mp hge)
                    exact hun g hg hgv
                  exact ⟨e, vPrev, List.mem_cons_of_mem q hvPrev_A, q, List.mem_cons_self,
                    he_left ▸ T.leftVert_mem_edgeSeg e, hq_mem, hpe, hp_gt.le, hp_lt_q.le⟩
              · intro a ha
                rcases List.mem_cons.mp ha with rfl | ha'
                · refine Or.inr fun j x hqj hqy hhit => ?_
                  obtain ⟨p, hp, _, hpb, hfp⟩ := T.exists_fPoint_lt_on_open_subseg
                    (he_left ▸ T.leftVert_mem_edgeSeg e) hq_mem hq_gt (Or.inr rfl) hqj hqy hhit
                  exact ⟨p, T.edgeSeg_subset_graph e hp,
                    (hpb.le.trans hq_le).trans (by rw [hv_k1]), hq_collinear p hp hpb, hfp⟩
                · rcases hA_cl a ha' with hl | hr
                  · exact Or.inl hl
                  · refine Or.inr fun j x haj hay hhit => ?_
                    obtain ⟨p, hp, hpx, hun, hfp⟩ := hr j x haj hay hhit
                    exact ⟨p, hp, hpx.trans (by rw [hv_k1]; exact hvv_lt.le), hun, hfp⟩
              · intro _
                exact ⟨vPrev, T.vert_mem_graph _, by rw [hv_k1]; exact hvv_lt.le,
                  fun g hg hgv => hvPrev_not ⟨g, hg, hgv⟩⟩
        · simp only [hs_le, ↓reduceIte]
          have hv_not : ¬ ∃ g ∈ st.guards.reverse, T.Visible (g, h) v :=
            fun hcov => hs_le (hv_vis_iff.mp hcov)
          have hlt_sh : (s_v : WithBot ℝ) < st.shadowSlope := not_le.mp hs_le
          cases hprev : st.prevVis with
          | true =>
            -- Case B: `vPrev` visible, `v` NOT visible -> push `vPrev` then `v`
            simp only [↓reduceIte, ret_bind, ret_pure]
            cases hsh_eq : st.shadowSlope with
            | bot =>
              rw [hsh_eq] at hlt_sh
              exact (not_lt_bot hlt_sh).elim
            | coe M =>
              have hsv_lt_M : s_v < M := WithBot.coe_lt_coe.mp (hsh_eq ▸ hlt_sh)
              obtain ⟨jM, _, hu_jM, hsjM⟩ := hsh_wit M hsh_eq
              have hu_lt_prev : u_x < vPrev.1 :=
                hu_jM.trans_le (T.strictMono_x.monotone (by change jM.val ≤ k - 1; omega))
              have hvPrev_vis : T.Visible (u_x, h) vPrev :=
                (T.covered_right_iff_last hh hu_max hu_mem hu_lt_prev.le).mp (hprevVis.mp hprev)
              have hM_le_sprev : M ≤ segSlope (u_x, h) vPrev := by
                rcases (show jM ≤ ⟨k - 1, by omega⟩ by change jM.val ≤ k - 1; omega).eq_or_lt with
                    hjm_eq | hlt
                · rw [hjm_eq] at hsjM; exact hsjM.ge
                · exact hsjM ▸ (T.visible_right_of_guard_iff_slope hh (T.vert_mem_graph _)
                    hu_lt_prev).mp hvPrev_vis jM hu_jM (T.strictMono_x hlt)
              have hsprev_le_M : segSlope (u_x, h) vPrev ≤ M :=
                WithBot.coe_le_coe.mp (hsh_eq ▸ hsh_ge ⟨k -
                  1, by omega⟩ (by simp; omega) hu_lt_prev)
              have hM_eq_sprev : M = segSlope (u_x, h) vPrev := le_antisymm hM_le_sprev hsprev_le_M
              have hv_lt_vPrev_y : v.2 < vPrev.2 := by
                rw [hM_eq_sprev, show s_v = segSlope (u_x, h) v from rfl, segSlope_eq, segSlope_eq,
                  div_lt_div_iff₀ (sub_pos.mpr hu_lt_v) (sub_pos.mpr hu_lt_prev)] at hsv_lt_M
                nlinarith [hvv_lt, (T.vert_y_le_maxY ⟨k - 1, by omega⟩).trans hh]
              have hvPrev_R₁ : (vPrev.1 : WithTop ℝ) < R₁ :=
                (WithTop.coe_lt_coe.mpr hvv_lt).trans hvR₁
              have hvPrev_h : vPrev.2 ≤ h := (T.vert_y_le_maxY _).trans hh
              have hvPrev_ge_A : ∀ p ∈ A, p.1 < vPrev.1 ∨ p = vPrev := by
                intro p hp
                rcases (hA_mem p hp).2.1.lt_or_eq with hlt | heq
                · exact Or.inl hlt
                · exact Or.inr
                    (T.eq_of_mem_graph_of_fst_eq (hA_mem p hp).1 (T.vert_mem_graph _) heq)
              have ⟨hHull₂, hlast₂⟩ := hullPushM_spec_and_last h R₁ A vPrev C₁ hHull₁' hlast₁
                hheadMax hvPrev_R₁ hvPrev_h hvPrev_ge_A
              set C₂ := ⟪hullPushM h R₁ vPrev C₁⟫
              have hheadMax₂ : ∀ b, (vPrev :: A).head? = some b → ∀ p ∈ vPrev :: A, p.1 ≤ b.1 := by
                intro b hb p hp
                simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact le_rfl
                · exact (hA_mem p hp').2.1
              have ⟨hHull₃, hlast₃⟩ := hullPushM_spec_and_last h R₁ (vPrev :: A) v C₂ hHull₂ hlast₂
                hheadMax₂ hvR₁ hvh (fun p hp => Or.inl (by
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact hvv_lt
                  · exact hvA p hp'))
              have hopen_unseen : ∀ p ∈ T.edgeSeg e, vPrev.1 < p.1 →
                  ∀ g ∈ st.guards.reverse, ¬ T.Visible (g, h) p := by
                intro p hp hvp g hg hgv
                have hup : u_x < p.1 := hu_lt_prev.trans hvp
                have hgv_u : T.Visible (u_x, h) p :=
                  (T.covered_right_iff_last hh hu_max hu_mem hup.le).mp ⟨g, hg, hgv⟩
                have hs_ge := (T.visible_right_of_guard_iff_slope hh
                  (T.edgeSeg_subset_graph e hp) hup).mp hgv_u ⟨k - 1, by omega⟩ hu_lt_prev hvp
                rw [← hM_eq_sprev, segSlope_eq, le_div_iff₀ (sub_pos.mpr hup)] at hs_ge
                have hp' := (T.mem_edgeSeg_iff e p).mp hp
                have hp_comb :
                    p.2 = vPrev.2 + (v.2 - vPrev.2) * (p.1 - vPrev.1) / (v.1 - vPrev.1) := by
                  rw [hp'.2.2, T.edgeLine_eq, T.edgeSlope_eq, he_left, he_right]
                  field_simp [(sub_pos.mpr hvv_lt).ne']
                have h1 : vPrev.2 = h + M * (vPrev.1 - u_x) := by
                  rw [hM_eq_sprev, segSlope_eq]
                  field_simp [(sub_pos.mpr hu_lt_prev).ne']; ring
                have h2 : v.2 < h + M * (v.1 - u_x) := by
                  rw [show s_v = segSlope (u_x, h) v from rfl, segSlope_eq,
                    div_lt_iff₀ (sub_pos.mpr hu_lt_v)] at hsv_lt_M
                  linarith
                have hdx : 0 < v.1 - vPrev.1 := sub_pos.mpr hvv_lt
                have hmul : (v.1 - vPrev.1) * (p.2 - (h + M * (p.1 - u_x))) =
                    (p.1 - vPrev.1) * (v.2 - (h + M * (v.1 - u_x))) := by
                  rw [hp_comb, h1]; field_simp [hdx.ne']; ring
                have hneg : (v.1 - vPrev.1) * (p.2 - (h + M * (p.1 - u_x))) < 0 := by
                  rw [hmul]; nlinarith [sub_pos.mpr hvp]
                linarith [neg_of_mul_neg_right hneg hdx.le]
              dsimp only [SweepInv]
              rw [← hg_eq, ← hsh_eq]
              refine ⟨hgs_pw, (fun g hg => (hgs_le g hg).trans (by rw [hv_k1]; exact hvv_lt.le)),
                hdom, ?_, (fun h => by rw [hg_eq] at h; cases h),
                by simpa only [Bool.false_eq_true, false_iff, hv_k1] using hv_not,
                by rwa [hv_k1], v :: vPrev :: A, hHull₃, hlast₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro g hg
                rw [hg_eq] at hg
                simp only [List.head?_cons, Option.some.injEq] at hg
                subst hg
                refine ⟨hcov_u, ?_, ?_⟩
                · intro j hjk huj
                  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hlt | heq
                  · exact hsh_ge j hlt huj
                  · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
                    rw [hj_eq]; exact hlt_sh.le
                · intro M' hM'
                  obtain ⟨j, hjk, huj, hsj⟩ := hsh_wit M' hM'
                  exact ⟨j, by omega, huj, hsj⟩
              · intro b hb p hp
                simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact le_rfl
                · rcases List.mem_cons.mp hp' with rfl | hp''
                  · exact hvv_lt.le
                  · exact (hvA p hp'').le
              · intro a ha
                rcases List.mem_cons.mp ha with rfl | ha'
                · exact ⟨T.vert_mem_graph _, by rw [hv_k1],
                    fun g hg => (hu_max g hg).trans_lt hu_lt_v⟩
                · rcases List.mem_cons.mp ha' with rfl | ha''
                  · exact ⟨T.vert_mem_graph _, by rw [hv_k1]; exact hvv_lt.le,
                      fun g hg => (hu_max g hg).trans_lt hu_lt_prev⟩
                  · obtain ⟨h1, h2, h3⟩ := hA_mem a ha''
                    exact ⟨h1, h2.trans (by rw [hv_k1]; exact hvv_lt.le), h3⟩
              · intro a ha j hjk haj hay
                rcases List.mem_cons.mp ha with rfl | ha'
                · exfalso
                  have hjle : j ≤ ⟨k, hk⟩ := by change j.val ≤ k; omega
                  linarith [T.strictMono_x.monotone hjle]
                · rcases List.mem_cons.mp ha' with rfl | ha''
                  · exfalso
                    have hj_eq : j = ⟨k, hk⟩ := by
                      have h1 : (⟨k - 1, by omega⟩ : Fin T.n) < j :=
                        T.strictMono_x.lt_iff_lt.mp haj
                      apply Fin.ext
                      change k - 1 < j.val at h1
                      change j.val = k
                      omega
                    rw [hj_eq] at hay
                    linarith
                  · exact hR₁_all a ha'' j hjk haj hay
              · intro r hr
                obtain ⟨a, ha, j, hjk, haj, hay, heq⟩ := hR₁_wit_full r hr
                exact ⟨a, List.mem_cons_of_mem v (List.mem_cons_of_mem vPrev ha),
                  j, hjk, haj, hay, heq⟩
              · intro p hp hpk hun
                rw [hv_k1] at hpk
                rcases le_or_gt p.1 vPrev.1 with hp_le | hp_gt
                · obtain ⟨e', a, ha, b, hb, hae, hbe, hpe, hap, hpb⟩ := hA_cov p hp hp_le hun
                  exact ⟨e', a, List.mem_cons_of_mem v (List.mem_cons_of_mem vPrev ha),
                    b, List.mem_cons_of_mem v (List.mem_cons_of_mem vPrev hb),
                    hae, hbe, hpe, hap, hpb⟩
                · have hpe : p ∈ T.edgeSeg e := by
                    rw [T.mem_edgeSeg_iff, he_left, he_right]
                    exact ⟨hp_gt.le, hpk, by
                      rw [((T.mem_graph_iff p).mp hp).2.2,
                        T.eval_eq_edgeLine (he_left.symm ▸ hp_gt.le) (he_right.symm ▸ hpk)]⟩
                  exact ⟨e, vPrev, List.mem_cons_of_mem v List.mem_cons_self, v, List.mem_cons_self,
                    he_left ▸ T.leftVert_mem_edgeSeg e, he_right ▸ T.rightVert_mem_edgeSeg e,
                    hpe, hp_gt.le, hpk⟩
              · intro a ha
                rcases List.mem_cons.mp ha with rfl | ha'
                · exact Or.inl (fun g hg hgv => hv_not ⟨g, hg, hgv⟩)
                · rcases List.mem_cons.mp ha' with rfl | ha''
                  · refine Or.inr fun j x haj hay hhit => ?_
                    obtain ⟨p, hp, hpa, hpb, hfp⟩ := T.exists_fPoint_lt_on_open_subseg
                      (he_left ▸ T.leftVert_mem_edgeSeg e) (he_right ▸ T.rightVert_mem_edgeSeg e)
                      hvv_lt (Or.inl rfl) haj hay hhit
                    exact ⟨p, T.edgeSeg_subset_graph e hp, hpb.le.trans (by rw [hv_k1]),
                      hopen_unseen p hp hpa, hfp⟩
                  · rcases hA_cl a ha'' with hl | hr
                    · exact Or.inl hl
                    · refine Or.inr fun j x haj hay hhit => ?_
                      obtain ⟨p, hp, hpx, hun, hfp⟩ := hr j x haj hay hhit
                      exact ⟨p, hp, hpx.trans (by rw [hv_k1]; exact hvv_lt.le), hun, hfp⟩
              · intro _
                exact ⟨v, T.vert_mem_graph _, by rw [hv_k1], fun g hg hgv => hv_not ⟨g, hg, hgv⟩⟩
          | false =>
            -- Case C: `vPrev` NOT visible, `v` NOT visible -> push `v`
            simp only [Bool.false_eq_true, ↓reduceIte, ret_bind, ret_pure]
            have hvPrev_not : ¬ ∃ g ∈ st.guards.reverse, T.Visible (g, h) vPrev := by
              intro hcov; have := hprevVis.mpr hcov; rw [hprev] at this; cases this
            have hvPrev_A : vPrev ∈ A := by
              obtain ⟨_, _, _, b, hb, _, _, _, _, hpb⟩ :=
                hA_cov vPrev (T.vert_mem_graph _) le_rfl (fun g hg hv' => hvPrev_not ⟨g, hg, hv'⟩)
              have hbeq : b.1 = vPrev.1 := le_antisymm (hA_mem b hb).2.1 hpb
              have hbv : b = vPrev :=
                T.eq_of_mem_graph_of_fst_eq (hA_mem b hb).1 (T.vert_mem_graph _) hbeq
              rwa [← hbv]
            have ⟨hHull₂, hlast₂⟩ := hullPushM_spec_and_last h R₁ A v C₁ hHull₁' hlast₁ hheadMax
              hvR₁ hvh (fun p hp => Or.inl (hvA p hp))
            dsimp only [SweepInv]
            rw [← hg_eq]
            refine ⟨hgs_pw, (fun g hg => (hgs_le g hg).trans (by rw [hv_k1]; exact hvv_lt.le)),
              hdom, ?_, (fun h => by rw [hg_eq] at h; cases h),
              by simpa only [Bool.false_eq_true, false_iff, hv_k1] using hv_not,
              by rwa [hv_k1], v :: A, hHull₂, hlast₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro g hg
              rw [hg_eq] at hg
              simp only [List.head?_cons, Option.some.injEq] at hg
              subst hg
              refine ⟨hcov_u, ?_, ?_⟩
              · intro j hjk huj
                rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hjk) with hlt | heq
                · exact hsh_ge j hlt huj
                · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
                  rw [hj_eq]; exact hlt_sh.le
              · intro M' hM'
                obtain ⟨j, hjk, huj, hsj⟩ := hsh_wit M' hM'
                exact ⟨j, by omega, huj, hsj⟩
            · intro b hb p hp
              simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact le_rfl
              · exact (hvA p hp').le
            · intro a ha
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact ⟨T.vert_mem_graph _, by rw [hv_k1],
                  fun g hg => (hu_max g hg).trans_lt hu_lt_v⟩
              · obtain ⟨h1, h2, h3⟩ := hA_mem a ha'
                exact ⟨h1, h2.trans (by rw [hv_k1]; exact hvv_lt.le), h3⟩
            · intro a ha j hjk haj hay
              rcases List.mem_cons.mp ha with rfl | ha'
              · exfalso
                have hjle : j ≤ ⟨k, hk⟩ := by change j.val ≤ k; omega
                linarith [T.strictMono_x.monotone hjle]
              · exact hR₁_all a ha' j hjk haj hay
            · intro r hr
              obtain ⟨a, ha, j, hjk, haj, hay, heq⟩ := hR₁_wit_full r hr
              exact ⟨a, List.mem_cons_of_mem v ha, j, hjk, haj, hay, heq⟩
            · intro p hp hpk hun
              rw [hv_k1] at hpk
              rcases le_or_gt p.1 vPrev.1 with hp_le | hp_gt
              · obtain ⟨e', a, ha, b, hb, hae, hbe, hpe, hap, hpb⟩ := hA_cov p hp hp_le hun
                exact ⟨e', a, List.mem_cons_of_mem v ha, b, List.mem_cons_of_mem v hb,
                  hae, hbe, hpe, hap, hpb⟩
              · have hpe : p ∈ T.edgeSeg e := by
                  rw [T.mem_edgeSeg_iff, he_left, he_right]
                  exact ⟨hp_gt.le, hpk, by
                    rw [((T.mem_graph_iff p).mp hp).2.2,
                      T.eval_eq_edgeLine (he_left.symm ▸ hp_gt.le) (he_right.symm ▸ hpk)]⟩
                exact ⟨e, vPrev, List.mem_cons_of_mem v hvPrev_A, v, List.mem_cons_self,
                  he_left ▸ T.leftVert_mem_edgeSeg e, he_right ▸ T.rightVert_mem_edgeSeg e,
                  hpe, hp_gt.le, hpk⟩
            · intro a ha
              rcases List.mem_cons.mp ha with rfl | ha'
              · exact Or.inl (fun g hg hgv => hv_not ⟨g, hg, hgv⟩)
              · rcases hA_cl a ha' with hl | hr
                · exact Or.inl hl
                · refine Or.inr fun j x haj hay hhit => ?_
                  obtain ⟨p, hp, hpx, hun, hfp⟩ := hr j x haj hay hhit
                  exact ⟨p, hp, hpx.trans (by rw [hv_k1]; exact hvv_lt.le), hun, hfp⟩
            · intro _
              exact ⟨v, T.vert_mem_graph _, by rw [hv_k1], fun g hg hgv => hv_not ⟨g, hg, hgv⟩⟩

private lemma sweepLoopM_inv {h : ℝ} (hh : T.maxY ≤ h) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ T.n)
    (st : SweepState) (hinv : T.SweepInv h k hk1 hkn st) :
    T.SweepInv h T.n (by have := T.hn; omega) le_rfl ⟪T.sweepLoopM h k hk1 st⟫ := by
  induction hrem : T.n - k generalizing k st with
  | zero =>
    have hkeq : k = T.n := by omega
    subst hkeq
    rw [sweepLoopM]
    simp only [lt_irrefl, ↓reduceDIte, ret_pure]
    exact hinv
  | succ r ih =>
    have hk : k < T.n := by omega
    rw [sweepLoopM]
    simp only [hk, ↓reduceDIte, ret_bind]
    exact ih (k + 1) (by omega) (by omega) ⟪T.sweepStepM h k hk hk1 st⟫
      (T.sweepStepM_inv hh k hk hk1 st hinv) (by omega)

/-- **Lemma 9** (`lem:ATC.comparison_time`, `main.tex:583-588`, Theorem 3 in Daescu et al. 2019):
for any $h \ge y(T)$, `minGuardsAtAltitudeM h` returns a strictly ordered list of guard
$x$-coordinates on $L(h)$ covering $T$ whose cardinality is minimum among all finite guard sets on
$L(h)$ covering $T$. -/
theorem minGuardsAtAltitudeM_spec {h : ℝ} (hh : T.maxY ≤ h) :
    let gs := ⟪T.minGuardsAtAltitudeM h⟫
    gs.Pairwise (· < ·) ∧
    T.Covers (gs.map (fun x => (x, h))).toFinset ∧
    (gs.map (fun x => (x, h))).toFinset.card = gs.length ∧
    ∀ U : Finset (ℝ × ℝ), (∀ u ∈ U, u ∈ altitudeLine h) → T.Covers U →
      gs.length ≤ U.card := by
  unfold minGuardsAtAltitudeM
  set v₀ := T.verts ⟨0, by have := T.hn; omega⟩
  have ⟨hv₀, hlist₀⟩ := Deque.empty.pushBackM_spec v₀ Deque.empty_valid
  have htoList₀ : ⟪Deque.empty.pushBackM v₀⟫.toList = [v₀] := by
    rw [hlist₀, Deque.empty_toList]; rfl
  have hinv₀ : T.SweepInv h 1 le_rfl (by have := T.hn; omega)
      ⟨[], ⊥, false, ⊤, ⟪Deque.empty.pushBackM v₀⟫⟩ := by
    refine ⟨List.Pairwise.nil, (fun _ h => nomatch h), T.greedyDominates_nil h,
      (fun _ h => by simp at h), (fun _ => rfl), (by simp), WithTop.coe_lt_top _, [v₀],
      hullInv_singleton hv₀ htoList₀ ((T.vert_y_le_maxY _).trans hh),
      (by rw [htoList₀]; rfl), ?_, ?_, ?_, (fun _ h => by cases h), ?_, ?_, ?_⟩
    · intro b hb p hp
      simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
      rcases List.mem_singleton.mp hp with rfl; exact le_rfl
    · intro a ha
      rcases List.mem_singleton.mp ha with rfl
      exact ⟨T.vert_mem_graph _, le_rfl, fun _ h => nomatch h⟩
    · intro a ha j hj haj _
      rcases List.mem_singleton.mp ha with rfl
      have hj0 : j = ⟨0, by have := T.hn; omega⟩ := Fin.ext (by simp; omega)
      rw [hj0] at haj
      exact (lt_irrefl _ haj).elim
    · intro p hp hpx _
      have hp' := (T.mem_graph_iff p).mp hp
      have hv0_min : T.xMin = v₀.1 := by rw [T.xMin_eq, T.firstVert_eq]
      have hp0 : p.1 = v₀.1 := le_antisymm hpx (hv0_min ▸ hp'.1)
      have hpv₀ : p = v₀ := T.eq_of_mem_graph_of_fst_eq hp (T.vert_mem_graph _) hp0
      rw [hpv₀]
      have he0 : v₀ ∈ T.edgeSeg ⟨0, T.numEdges_pos⟩ := by
        have : T.leftVert ⟨0, T.numEdges_pos⟩ = v₀ := by rw [T.leftVert_eq]; congr 1
        exact this ▸ T.leftVert_mem_edgeSeg _
      exact ⟨⟨0, T.numEdges_pos⟩, v₀, List.mem_singleton_self _, v₀, List.mem_singleton_self _,
        he0, he0, he0, le_rfl, le_rfl⟩
    · intro a _
      exact Or.inl (fun _ h => nomatch h)
    · intro _
      exact ⟨v₀, T.vert_mem_graph _, le_rfl, fun _ h => nomatch h⟩
  have hinvF := T.sweepLoopM_inv hh 1 le_rfl (by have := T.hn; omega) _ hinv₀
  set stF := ⟪T.sweepLoopM h 1 le_rfl ⟨[], ⊥, false, ⊤, ⟪Deque.empty.pushBackM v₀⟫⟩⟫
  obtain ⟨hgs_pw, _, hdom, _, _, _, hxM_R,
    A, hHull, _, _, hA_mem, hR_bound, _, hA_cov, _, hA_ne⟩ := hinvF
  have ⟨_, _, hp1⟩ := stF.C.peekFrontM_spec (hullInv_valid hHull)
  have hlast_eq : T.verts ⟨T.n - 1, by have := T.hn; omega⟩ = T.lastVert := by
    rw [T.lastVert_eq]
  have hxMax_eq : (T.verts ⟨T.n - 1, by have := T.hn; omega⟩).1 = T.xMax := by
    rw [hlast_eq, T.xMax_eq]
  have to_sorted : ∀ U : Finset (ℝ × ℝ), (∀ u ∈ U, u ∈ altitudeLine h) → T.Covers U →
      ∃ G : List ℝ, G.Pairwise (· < ·) ∧ G.length = U.card ∧
        T.Covers (G.map (fun x => (x, h))).toFinset := by
    intro U hUline hUcov
    set xs : Finset ℝ := U.image Prod.fst
    set G : List ℝ := xs.sort (· ≤ ·)
    have hG_pw : G.Pairwise (· < ·) := by
      have hnd := xs.sort_nodup (· ≤ ·)
      have hle := xs.pairwise_sort (· ≤ ·)
      exact hle.imp₂ (fun _ _ hle hne => lt_of_le_of_ne hle hne) hnd
    have hcard : xs.card = U.card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      ext
      · exact hab
      · rw [(mem_altitudeLine_iff h a).mp (hUline a ha),
          (mem_altitudeLine_iff h b).mp (hUline b hb)]
    have hlen : G.length = U.card := by
      rw [← hcard]; exact xs.length_sort (· ≤ ·)
    have hset : (G.map (fun x => (x, h))).toFinset = U := by
      ext u
      simp only [List.mem_toFinset, List.mem_map, G, Finset.mem_sort, xs, Finset.mem_image]
      constructor
      · rintro ⟨x, ⟨v, hv, rfl⟩, rfl⟩
        have hv2 : v.2 = h := (mem_altitudeLine_iff h v).mp (hUline v hv)
        have : (v.1, h) = v := Prod.ext rfl hv2.symm
        rwa [this]
      · intro hu
        exact ⟨u.1, ⟨u, hu, rfl⟩,
          Prod.ext rfl ((mem_altitudeLine_iff h u).mp (hUline u hu)).symm⟩
    exact ⟨G, hG_pw, hlen, hset ▸ hUcov⟩
  have map_card : ∀ l : List ℝ, l.Pairwise (· < ·) →
      (l.map (fun x => (x, h))).toFinset.card = l.length := by
    intro l hpw
    have hnd : l.Nodup := hpw.imp ne_of_lt
    have hnd' : (l.map (fun x => (x, h))).Nodup :=
      hnd.map (fun a b hab => congrArg Prod.fst hab)
    rw [List.toFinset_card_of_nodup hnd', List.length_map]
  simp only [ret_bind]
  cases hp : ⟪stF.C.peekFrontM⟫.1 with
  | none =>
    simp only [listReverseM_ret]
    have hC0 : stF.C.toList = [] := List.head?_eq_none_iff.mp (hp1 ▸ hp)
    have hA0 : A = [] := (hullInv_nil_iff hHull).mp hC0
    have hcov : T.Covers (stF.guards.reverse.map (fun x => (x, h))).toFinset := by
      rw [T.covers_iff]
      intro p hp
      by_contra hnot
      push Not at hnot
      have hun : ∀ g ∈ stF.guards.reverse, ¬ T.Visible (g, h) p := by
        intro g hg hgv
        exact hnot (g, h) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩)) hgv
      obtain ⟨_, a, ha, _⟩ := hA_cov p hp (hxMax_eq.symm ▸ ((T.mem_graph_iff p).mp hp).2.1) hun
      rw [hA0] at ha
      cases ha
    refine ⟨hgs_pw, hcov, map_card _ hgs_pw, fun U hUline hUcov => ?_⟩
    obtain ⟨G, hGpw, hGlen, hGcov⟩ := to_sorted U hUline hUcov
    rw [← hGlen]
    exact (T.greedyDominates_apply hdom hGpw hGcov).1
  | some c₀ =>
    simp only [listReverseM_ret, List.reverse_cons]
    have hC_ne : stF.C.toList ≠ [] := by
      intro h0; rw [h0] at hp1; rw [hp] at hp1; cases hp1
    have hA_ne' : A ≠ [] := fun h0 => hC_ne ((hullInv_nil_iff hHull).mpr h0)
    set gLast := stF.R.untopD T.lastVert.1
    have hgLast_gt : T.xMax < gLast ∨ (stF.R = ⊤ ∧ gLast = T.xMax) := by
      cases hR_eq : stF.R with
      | top =>
        right
        exact ⟨rfl, by simp [gLast, hR_eq, T.xMax_eq]⟩
      | coe r =>
        left
        have h1 : T.xMax < r := WithTop.coe_lt_coe.mp (hxMax_eq ▸ hR_eq ▸ hxM_R)
        simpa [gLast, hR_eq] using h1
    have hgLast_le_R : (gLast : WithTop ℝ) ≤ stF.R := by
      cases hR_eq : stF.R with
      | top => exact le_top
      | coe r => simp [gLast, hR_eq]
    have hpw' : (stF.guards.reverse ++ [gLast]).Pairwise (· < ·) := by
      rw [List.pairwise_append]
      refine ⟨hgs_pw, List.pairwise_singleton _ _, fun g hg y hy => ?_⟩
      rcases List.mem_singleton.mp hy with rfl
      have hg_lt_max : g < T.xMax := by
        obtain ⟨p, hp, _, hun⟩ := hA_ne hA_ne'
        obtain ⟨_, a, ha, _⟩ := hA_cov p hp (hxMax_eq.symm ▸ ((T.mem_graph_iff p).mp hp).2.1) hun
        exact ((hA_mem a ha).2.2 g hg).trans_le (hxMax_eq ▸ (hA_mem a ha).2.1)
      rcases hgLast_gt with hgt | ⟨_, heq⟩
      · exact hg_lt_max.trans hgt
      · exact heq ▸ hg_lt_max
    have hcov : T.Covers ((stF.guards.reverse ++ [gLast]).map (fun x => (x, h))).toFinset := by
      rw [T.covers_iff]
      intro p hp
      by_cases hpre : ∃ g ∈ stF.guards.reverse, T.Visible (g, h) p
      · obtain ⟨g, hg, hgv⟩ := hpre
        exact ⟨(g, h), List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨g, List.mem_append_left _ hg, rfl⟩), hgv⟩
      · push Not at hpre
        have hp_le_g : p.1 ≤ gLast := by
          have hp_max : p.1 ≤ T.xMax := ((T.mem_graph_iff p).mp hp).2.1
          rcases hgLast_gt with hgt | ⟨_, heq⟩
          · exact hp_max.trans hgt.le
          · exact heq ▸ hp_max
        have hle_fA : ∀ a ∈ A, (gLast : WithTop ℝ) ≤ T.fPoint a h := by
          intro a ha
          refine hgLast_le_R.trans ?_
          rw [T.le_fPoint_iff]
          intro j haj hay
          exact hR_bound a ha j j.isLt haj hay
        obtain ⟨e', a, ha, b, hb, hae, hbe, hpe, hap, hpb⟩ :=
          hA_cov p hp (hxMax_eq.symm ▸ ((T.mem_graph_iff p).mp hp).2.1) hpre
        have hg_fp := T.le_fPoint_on_subseg hh hae hbe hpe hap hpb (hle_fA a ha) (hle_fA b hb)
        exact ⟨(gLast, h), List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨gLast, List.mem_append_right _ List.mem_cons_self, rfl⟩),
          (T.visible_right_iff_le_fPoint hh hp hp_le_g).mpr hg_fp⟩
    refine ⟨hpw', hcov, map_card _ hpw', fun U hUline hUcov => ?_⟩
    obtain ⟨G, hGpw, hGlen, hGcov⟩ := to_sorted U hUline hUcov
    rw [← hGlen, List.length_append, List.length_singleton]
    obtain ⟨hlen, hsub⟩ := T.greedyDominates_apply hdom hGpw hGcov
    rcases hlen.eq_or_lt with heq | hlt
    · exfalso
      obtain ⟨p, hp, _, hun⟩ := hA_ne hA_ne'
      obtain ⟨u, hu, huv⟩ := (T.covers_iff _).mp hGcov p hp
      simp only [List.mem_toFinset, List.mem_map] at hu
      obtain ⟨x, hx, rfl⟩ := hu
      have hx_take : x ∈ G.take stF.guards.reverse.length := by
        rw [heq, List.take_length]; exact hx
      obtain ⟨g, hg, hgv⟩ := hsub p hp ⟨x, hx_take, huv⟩
      exact hun g hg hgv
    · exact Nat.succ_le_of_lt hlt

/-- Exact characterization of `T.ATCFeasible k h` via `minGuardsAtAltitudeM h` for `h ≥ T.maxY`. -/
theorem atcFeasible_iff_minGuards_le {k : ℕ} {h : ℝ} (hh : T.maxY ≤ h) :
    T.ATCFeasible k h ↔ ⟪T.minGuardsAtAltitudeM h⟫.length ≤ k := by
  obtain ⟨_, hcov, hcard, hmin⟩ := T.minGuardsAtAltitudeM_spec hh
  rw [T.atcFeasible_iff]
  constructor
  · rintro ⟨_, G, hGcard, hGline, hGcov⟩
    exact (hmin G hGline hGcov).trans hGcard
  · intro hle
    refine ⟨hh, (⟪T.minGuardsAtAltitudeM h⟫.map (fun x => (x, h))).toFinset,
      hcard.symm ▸ hle, ?_, hcov⟩
    intro u hu
    simp only [List.mem_toFinset, List.mem_map] at hu
    obtain ⟨x, _, rfl⟩ := hu
    exact (mem_altitudeLine_iff h (x, h)).mpr rfl

/-- $O(n)$-time decision oracle for `T.ATCFeasible k h` (**Lemma 9**,
`lem:ATC.comparison_time`, `main.tex:583-588`). -/
noncomputable def checkATCFeasibleM (k : ℕ) (h : ℝ) : TimeM ℕ Bool := do
  let gs ← T.minGuardsAtAltitudeM h
  ✓
  pure (decide (gs.length ≤ k))

/-- Exact correctness of `checkATCFeasibleM`: returns `true` iff `T.ATCFeasible k h` (for
`T.maxY ≤ h`). -/
theorem checkATCFeasibleM_spec {k : ℕ} {h : ℝ} (hh : T.maxY ≤ h) :
    ⟪T.checkATCFeasibleM k h⟫ = true ↔ T.ATCFeasible k h := by
  unfold checkATCFeasibleM
  simp only [ret_bind, ret_pure, decide_eq_true_eq]
  exact (T.atcFeasible_iff_minGuards_le hh).symm

/-- Running time of `checkATCFeasibleM` is at most $91 n$ ticks ($O(n)$). -/
theorem checkATCFeasibleM_time (k : ℕ) (h : ℝ) :
    (T.checkATCFeasibleM k h).time ≤ 91 * T.n := by
  unfold checkATCFeasibleM
  simp only [time_bind, time_tick, time_pure]
  have h1 := T.minGuardsAtAltitudeM_time h
  have := T.hn
  omega

end Terrain

end Papers.arxiv_2505_02373
