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
public import Papers.arxiv_2505_02373.ATCMultiBlockers
public import Papers.arxiv_2505_02373.ATCMultiRefine

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Phase 1 Crossing Polynomials, Shadow-Cutpoint Bridges, and Constant-Blocker Lemmas

This helper module factors the crossing-polynomial builders, blocker evaluation identities,
shadow-cutpoint bridges, constant-blocker proofs, and uncovered-edge characterization used by
`ATCMultiPhase1.lean` (`computeStageFamiliesM`, **Lemma 16** Phase 1 & **Theorem 3**).

## Main definitions

- `Papers.arxiv_2505_02373.Terrain.rayCrossPoly`, `shadowHitPointEval`: shadow-ray crossing
  polynomials and hit-point evaluation.
- `Papers.arxiv_2505_02373.Terrain.gPointVertEval`, `fPointVertEval`: $O(1)$ SPT-parent
  vertex visibility evaluators.
- `Papers.arxiv_2505_02373.Terrain.buildRayCrossPolysM`, `buildDenSignPolysM`: linear-time
  polynomial list builders for Phase 1.

## Main results

- `Papers.arxiv_2505_02373.Terrain.phase1_left_shadow`, `phase1_right_shadow`: shadow-cutpoint
  bridges on `(loA, hiA)`.
- `Papers.arxiv_2505_02373.Terrain.phase1_blocker_left`, `phase1_blocker_right`: constancy of
  right/left blocker vertices on `(loA, hiA)`.
- `Papers.arxiv_2505_02373.Terrain.phase1_uncovered_iff`: exactness of the $O(1)$ uncovered-edge
  test at sample altitude `hsB`.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM Polynomial Filter Topology

namespace Terrain

variable (T : Terrain)

/-! ### Crossing polynomials and $O(1)$ per-edge evaluation helpers -/

/-- Degree-`≤ i - 1` polynomial `β(h) - qx * α(h)` whose zeros are altitudes where the shadow hit
point on edge `e` crosses $x$-coordinate `qx`. -/
noncomputable def rayCrossPoly {i : ℕ} (e : Fin T.numEdges) (u : RatFuncDeg (i - 1) (i - 2))
    (v₁ : Fin T.n) (qx : ℝ) : ℝ[X] :=
  T.shadowHitBeta e u v₁ - C qx * T.shadowHitAlpha e u v₁

/-- Formula for `rayCrossPoly`. -/
theorem rayCrossPoly_eq {i : ℕ} (e : Fin T.numEdges) (u : RatFuncDeg (i - 1) (i - 2))
    (v₁ : Fin T.n) (qx : ℝ) :
    T.rayCrossPoly e u v₁ qx = T.shadowHitBeta e u v₁ - C qx * T.shadowHitAlpha e u v₁ := by rfl

/-- Degree bound for `rayCrossPoly`. -/
lemma rayCrossPoly_natDegree_le {i : ℕ} (hi : 2 ≤ i) (e : Fin T.numEdges)
    (u : RatFuncDeg (i - 1) (i - 2)) (v₁ : Fin T.n) (qx : ℝ) :
    (T.rayCrossPoly e u v₁ qx).natDegree ≤ i - 1 := by
  unfold rayCrossPoly
  have hβ := T.shadowHitBeta_natDegree_le hi e u v₁
  have hα := T.shadowHitAlpha_natDegree_le hi e u v₁
  exact (natDegree_sub_le _ _).trans (max_le hβ
    ((natDegree_mul_le).trans (by rw [natDegree_C, zero_add]; exact hα)))

/-- Evaluate the shadow hit point `(β(h)/α(h), γ(h)/α(h))` cast by `(u.eval h, h)` through `v₁`
onto edge `e`. -/
noncomputable def shadowHitPointEval {i : ℕ} (e : Fin T.numEdges) (u : RatFuncDeg (i - 1) (i - 2))
    (v₁ : Fin T.n) (h : ℝ) : ℝ × ℝ :=
  let α := (T.shadowHitAlpha e u v₁).eval h
  ((T.shadowHitBeta e u v₁).eval h / α, (T.shadowHitGamma e u v₁).eval h / α)

/-- Formula for `shadowHitPointEval`. -/
theorem shadowHitPointEval_eq {i : ℕ} (e : Fin T.numEdges) (u : RatFuncDeg (i - 1) (i - 2))
    (v₁ : Fin T.n) (h : ℝ) :
    T.shadowHitPointEval e u v₁ h =
      ((T.shadowHitBeta e u v₁).eval h / (T.shadowHitAlpha e u v₁).eval h,
       (T.shadowHitGamma e u v₁).eval h / (T.shadowHitAlpha e u v₁).eval h) := by rfl

/-- Exact $O(1)$ evaluator for `T.gPoint (T.verts m) h` from the left-SPT parent table `parL`. -/
noncomputable def gPointVertEval (parL : Fin T.n → Fin T.n) (m : Fin T.n) (h : ℝ) : WithBot ℝ :=
  if 0 < m.val ∧ (T.verts m).2 < (T.verts (parL m)).2 then
    (rayHitX (T.verts m) (T.verts (parL m)) h : WithBot ℝ)
  else ⊥

/-- `gPointVertEval` matches `T.gPoint (T.verts m) h` for `h ≥ T.maxY`. -/
lemma gPointVertEval_eq {parL : Fin T.n → Fin T.n}
    (hpar : ∀ v : Fin T.n, (hv : 0 < v.val) → parL v = T.sptLeftParent v hv)
    (m : Fin T.n) {h : ℝ} (hh : T.maxY ≤ h) :
    T.gPointVertEval parL m h = T.gPoint (T.verts m) h := by
  unfold gPointVertEval
  by_cases hm : 0 < m.val
  · have hp := hpar m hm
    by_cases hy : (T.verts m).2 < (T.verts (parL m)).2
    · simp only [hm, hy, and_self, ↓reduceIte]
      rw [T.gPoint_vert_eq_rayHitX_sptLeft hm hh (hp ▸ hy), hp]
    · simp only [hm, hy, and_false, ↓reduceIte]
      rw [T.gPoint_vert_eq_bot_of_sptLeft_le hm (hp ▸ not_lt.mp hy)]
  · simp only [hm, false_and, ↓reduceIte]
    have h0 : T.verts m = T.firstVert := by
      rw [T.firstVert_eq]; congr 1; exact Fin.ext (by simp; omega)
    rw [h0, T.gPoint_firstVert_eq_bot]

/-- Exact $O(1)$ evaluator for `T.fPoint (T.verts m) h` from the right-SPT parent table `parR`. -/
noncomputable def fPointVertEval (parR : Fin T.n → Fin T.n) (m : Fin T.n) (h : ℝ) : WithTop ℝ :=
  if m.val + 1 < T.n ∧ (T.verts m).2 < (T.verts (parR m)).2 then
    (rayHitX (T.verts m) (T.verts (parR m)) h : WithTop ℝ)
  else ⊤

/-- `fPointVertEval` matches `T.fPoint (T.verts m) h` for `h ≥ T.maxY`. -/
lemma fPointVertEval_eq {parR : Fin T.n → Fin T.n}
    (hpar : ∀ v : Fin T.n, (hv : v.val + 1 < T.n) → parR v = T.sptRightParent v hv)
    (m : Fin T.n) {h : ℝ} (hh : T.maxY ≤ h) :
    T.fPointVertEval parR m h = T.fPoint (T.verts m) h := by
  unfold fPointVertEval
  by_cases hm : m.val + 1 < T.n
  · have hp := hpar m hm
    by_cases hy : (T.verts m).2 < (T.verts (parR m)).2
    · simp only [hm, hy, and_self, ↓reduceIte]
      rw [T.fPoint_vert_eq_rayHitX_sptRight hm hh (hp ▸ hy), hp]
    · simp only [hm, hy, and_false, ↓reduceIte]
      rw [T.fPoint_vert_eq_top_of_sptRight_le hm (hp ▸ not_lt.mp hy)]
  · simp only [hm, false_and, ↓reduceIte]
    have hN : T.verts m = T.lastVert := by
      rw [T.lastVert_eq]; congr 1; exact Fin.ext (by have := m.isLt; simp; omega)
    rw [hN, T.fPoint_lastVert_eq_top]

/-- Build ray-crossing polynomials for a list of `(e, qx)` hits in linear time. -/
noncomputable def buildRayCrossPolysM {i : ℕ} (u : RatFuncDeg (i - 1) (i - 2))
    (peaks : Array (Option (Fin T.n))) (isLeft : Bool) :
    List (Fin T.numEdges × ℝ) → List ℝ[X] → TimeM ℕ (List ℝ[X])
  | [], acc => pure acc
  | (e, qx) :: rest, acc => do
    ✓
    let pk := if isLeft then peaks.getD (T.leftIdx e).val none
      else peaks.getD (T.n - 1 - (T.rightIdx e).val) none
    let acc' := match pk with
      | some v₁ => T.rayCrossPoly e u v₁ qx :: acc
      | none => acc
    buildRayCrossPolysM u peaks isLeft rest acc'

/-- Specification of `buildRayCrossPolysM`: time, output size, degree, and membership. -/
lemma buildRayCrossPolysM_spec {i : ℕ} (hi : 2 ≤ i) (u : RatFuncDeg (i - 1) (i - 2))
    (peaks : Array (Option (Fin T.n))) (isLeft : Bool)
    (hits : List (Fin T.numEdges × ℝ)) (acc : List ℝ[X])
    (hacc_deg : ∀ P ∈ acc, P.natDegree ≤ i - 1) :
    (T.buildRayCrossPolysM u peaks isLeft hits acc).time = hits.length ∧
    ⟪T.buildRayCrossPolysM u peaks isLeft hits acc⟫.length ≤ acc.length + hits.length ∧
    (∀ P ∈ ⟪T.buildRayCrossPolysM u peaks isLeft hits acc⟫, P.natDegree ≤ i - 1) ∧
    (∀ P ∈ acc, P ∈ ⟪T.buildRayCrossPolysM u peaks isLeft hits acc⟫) ∧
    (∀ e qx v₁, (e, qx) ∈ hits →
      (if isLeft then peaks.getD (T.leftIdx e).val none
        else peaks.getD (T.n - 1 - (T.rightIdx e).val) none) = some v₁ →
      T.rayCrossPoly e u v₁ qx ∈ ⟪T.buildRayCrossPolysM u peaks isLeft hits acc⟫) := by
  induction hits generalizing acc with
  | nil =>
    refine ⟨by simp [buildRayCrossPolysM], by simp [buildRayCrossPolysM], hacc_deg,
      fun P hP => hP, fun _ _ _ h => (List.not_mem_nil h).elim⟩
  | cons hd rest ih =>
    obtain ⟨e, qx⟩ := hd
    simp only [buildRayCrossPolysM, time_bind, time_tick, ret_bind, List.length_cons]
    set pk := if isLeft then peaks.getD (T.leftIdx e).val none
      else peaks.getD (T.n - 1 - (T.rightIdx e).val) none
    set acc' := match pk with | some v₁ => T.rayCrossPoly e u v₁ qx :: acc | none => acc
    have hacc'_d : ∀ P ∈ acc', P.natDegree ≤ i - 1 := fun P hP => by
      dsimp only [acc'] at hP
      cases hpk : pk with
      | none => rw [hpk] at hP; exact hacc_deg P hP
      | some v₁ =>
        rw [hpk] at hP
        rcases List.mem_cons.mp hP with rfl | hP'
        · exact T.rayCrossPoly_natDegree_le hi e u v₁ qx
        · exact hacc_deg P hP'
    have hacc'_len : acc'.length ≤ acc.length + 1 := by
      dsimp only [acc']; cases pk <;> simp
    have hsub1 : ∀ P ∈ acc, P ∈ acc' := fun P hP => by
      dsimp only [acc']; cases pk
      · exact hP
      · exact List.mem_cons_of_mem _ hP
    obtain ⟨ht, hl, hdeg, hsub, hmem⟩ := ih acc' hacc'_d
    refine ⟨by omega, by omega, hdeg, fun P hP => hsub P (hsub1 P hP), fun e' qx' v₁ hm hpk' => ?_⟩
    rcases List.mem_cons.mp hm with heq | hmr
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hin : T.rayCrossPoly e' u v₁ qx' ∈ acc' := by
        dsimp only [acc', pk] at hpk' ⊢; rw [hpk']; exact List.mem_cons_self
      exact hsub _ hin
    · exact hmem e' qx' v₁ hmr hpk'

/-- Build denominator-sign polynomials `γ(h) - (T.verts v₂).2 * α(h)` across all edges. -/
noncomputable def buildDenSignPolysM {i : ℕ} (hi : 2 ≤ i) (u : RatFuncDeg (i - 1) (i - 2))
    (peaks : Array (Option (Fin T.n))) (blockers : Array (Fin T.n)) (isLeft : Bool)
    (k : ℕ) (acc : List ℝ[X]) : TimeM ℕ (List ℝ[X]) :=
  if hk : k < T.numEdges then do
    ✓
    let e : Fin T.numEdges := ⟨k, hk⟩
    let pk := if isLeft then peaks.getD (T.leftIdx e).val none
      else peaks.getD (T.n - 1 - (T.rightIdx e).val) none
    let d : Fin T.n := if isLeft then T.lastIdx else ⟨0, by have := T.hn; omega⟩
    let v₂ := blockers.getD k d
    let acc' := match pk with
      | some v₁ => (T.nextGuardRatFunc hi e u v₁ v₂).den :: acc
      | none => acc
    buildDenSignPolysM hi u peaks blockers isLeft (k + 1) acc'
  else pure acc
termination_by T.numEdges - k

/-- Specification of `buildDenSignPolysM`: time, output size, degree, and membership. -/
lemma buildDenSignPolysM_spec {i : ℕ} (hi : 2 ≤ i) (u : RatFuncDeg (i - 1) (i - 2))
    (peaks : Array (Option (Fin T.n))) (blockers : Array (Fin T.n)) (isLeft : Bool)
    (k : ℕ) (acc : List ℝ[X]) (hacc_deg : ∀ P ∈ acc, P.natDegree ≤ i - 1) :
    (T.buildDenSignPolysM hi u peaks blockers isLeft k acc).time = T.numEdges - k ∧
    ⟪T.buildDenSignPolysM hi u peaks blockers isLeft k acc⟫.length ≤ acc.length + (T.numEdges - k) ∧
    (∀ P ∈ ⟪T.buildDenSignPolysM hi u peaks blockers isLeft k acc⟫, P.natDegree ≤ i - 1) ∧
    (∀ P ∈ acc, P ∈ ⟪T.buildDenSignPolysM hi u peaks blockers isLeft k acc⟫) ∧
    (∀ e : Fin T.numEdges, k ≤ e.val → ∀ v₁ : Fin T.n,
      (if isLeft then peaks.getD (T.leftIdx e).val none
        else peaks.getD (T.n - 1 - (T.rightIdx e).val) none) = some v₁ →
      let d : Fin T.n := if isLeft then T.lastIdx else ⟨0, by have := T.hn; omega⟩
      (T.nextGuardRatFunc hi e u v₁ (blockers.getD e.val d)).den ∈
        ⟪T.buildDenSignPolysM hi u peaks blockers isLeft k acc⟫) := by
  induction hrem : T.numEdges - k generalizing k acc with
  | zero =>
    have hnk : ¬ k < T.numEdges := by omega
    rw [buildDenSignPolysM]
    refine ⟨?_, ?_, ?_, ?_, fun e he => by exfalso; have := e.isLt; omega⟩
    · simp only [hnk, ↓reduceDIte, time_pure]
    · simp only [hnk, ↓reduceDIte, ret_pure]; omega
    · simp only [hnk, ↓reduceDIte, ret_pure]; exact hacc_deg
    · simp only [hnk, ↓reduceDIte, ret_pure]; exact fun _ h => h
  | succ r ih =>
    have hk : k < T.numEdges := by omega
    rw [buildDenSignPolysM]; simp only [hk, ↓reduceDIte, time_bind, time_tick, ret_bind]
    set e : Fin T.numEdges := ⟨k, hk⟩
    set pk := if isLeft then peaks.getD (T.leftIdx e).val none
      else peaks.getD (T.n - 1 - (T.rightIdx e).val) none
    set d : Fin T.n := if isLeft then T.lastIdx else ⟨0, by have := T.hn; omega⟩
    set v₂ := blockers.getD k d
    set acc' := match pk with
      | some v₁ => (T.nextGuardRatFunc hi e u v₁ v₂).den :: acc
      | none => acc
    have hacc'_d : ∀ P ∈ acc', P.natDegree ≤ i - 1 := fun P hP => by
      dsimp only [acc'] at hP
      cases hpk : pk with
      | none => rw [hpk] at hP; exact hacc_deg P hP
      | some v₁ =>
        rw [hpk] at hP
        rcases List.mem_cons.mp hP with rfl | hP'
        · exact (T.nextGuardRatFunc hi e u v₁ v₂).den_deg
        · exact hacc_deg P hP'
    have hacc'_len : acc'.length ≤ acc.length + 1 := by dsimp only [acc']; cases pk <;> simp
    have hsub1 : ∀ P ∈ acc, P ∈ acc' := fun P hP => by
      dsimp only [acc']; cases pk
      · exact hP
      · exact List.mem_cons_of_mem _ hP
    obtain ⟨ht, hl, hdeg, hsub, hmem⟩ := ih (k + 1) acc' hacc'_d (by omega)
    refine ⟨by omega, by omega, hdeg, fun P hP => hsub P (hsub1 P hP), fun e' he' v₁ hpk' => ?_⟩
    rcases he'.eq_or_lt with heq | hlt
    · have hee : e' = e := Fin.ext heq.symm
      subst hee
      have hin : (T.nextGuardRatFunc hi e u v₁ v₂).den ∈ acc' := by
        dsimp only [acc', pk] at hpk' ⊢; rw [hpk']; exact List.mem_cons_self
      exact hsub _ hin
    · exact hmem e' hlt v₁ hpk'


/-- Evaluation of `T.fPoint p h` from its slope-maximizing right blocker `v₂`. -/
lemma fPoint_eq_of_blocker {e : Fin T.numEdges} {p : ℝ × ℝ} {h : ℝ} (hh : T.maxY ≤ h)
    (hp : p ∈ T.edgeSeg e) (_hpL : (T.leftVert e).1 < p.1) (hpR : p.1 < (T.rightVert e).1)
    {v₂ : Fin T.n} (hv₂ : T.rightIdx e ≤ v₂)
    (hmax : ∀ w : Fin T.n, T.rightIdx e ≤ w → segSlope p (T.verts w) ≤ segSlope p (T.verts v₂)) :
    (p.2 < (T.verts v₂).2 → T.fPoint p h = (rayHitX p (T.verts v₂) h : WithTop ℝ)) ∧
    ((T.verts v₂).2 ≤ p.2 → T.fPoint p h = ⊤) := by
  have hpv : p.1 < (T.verts v₂).1 :=
    hpR.trans_le (by rw [T.rightVert_eq]; exact T.strictMono_x.monotone hv₂)
  constructor
  · intro hpy
    apply le_antisymm (T.fPoint_le_rayHitX hpv hpy)
    rw [T.le_fPoint_iff]
    intro w hpw hwy
    have hw_ge : T.rightIdx e ≤ w := by
      have hRx := T.rightVert_x_le_of_edge_lt hp hpw
      rw [T.rightVert_eq] at hRx; exact T.strictMono_x.le_iff_le.mp hRx
    have hsl := hmax w hw_ge
    rw [WithTop.coe_le_coe, rayHitX_eq, rayHitX_eq]
    have hdxv : 0 < (T.verts v₂).1 - p.1 := sub_pos.mpr hpv
    have hdxw : 0 < (T.verts w).1 - p.1 := sub_pos.mpr hpw
    have hdyv : 0 < (T.verts v₂).2 - p.2 := sub_pos.mpr hpy
    have hdyw : 0 < (T.verts w).2 - p.2 := sub_pos.mpr hwy
    have hhp : 0 ≤ h - p.2 :=
      sub_nonneg.mpr ((T.point_y_le_maxY (T.edgeSeg_subset_graph e hp)).trans hh)
    rw [segSlope_eq, segSlope_eq, div_le_div_iff₀ hdxw hdxv] at hsl
    have h1 : (h - p.2) * ((T.verts v₂).1 - p.1) / ((T.verts v₂).2 - p.2) ≤
        (h - p.2) * ((T.verts w).1 - p.1) / ((T.verts w).2 - p.2) := by
      rw [div_le_div_iff₀ hdyv hdyw]; nlinarith
    linarith
  · intro hle
    rw [← top_le_iff, T.le_fPoint_iff]
    intro w hpw hwy
    exfalso
    have hw_ge : T.rightIdx e ≤ w := by
      have hRx := T.rightVert_x_le_of_edge_lt hp hpw
      rw [T.rightVert_eq] at hRx; exact T.strictMono_x.le_iff_le.mp hRx
    have hsl := hmax w hw_ge
    have hpos : 0 < segSlope p (T.verts w) := by
      rw [segSlope_eq]; exact div_pos (sub_pos.mpr hwy) (sub_pos.mpr hpw)
    have hnp : segSlope p (T.verts v₂) ≤ 0 := by
      rw [segSlope_eq]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
        (sub_pos.mpr hpv).le
    linarith

/-- Evaluation of `T.gPoint p h` from its slope-maximizing left blocker `v₂`. -/
lemma gPoint_eq_of_blocker {e : Fin T.numEdges} {p : ℝ × ℝ} {h : ℝ} (hh : T.maxY ≤ h)
    (hp : p ∈ T.edgeSeg e) (hpL : (T.leftVert e).1 < p.1) (hpR : p.1 < (T.rightVert e).1)
    {v₂ : Fin T.n} (hv₂ : v₂ ≤ T.leftIdx e)
    (hmax : ∀ w : Fin T.n, w ≤ T.leftIdx e → revSlope p (T.verts w) ≤ revSlope p (T.verts v₂)) :
    (p.2 < (T.verts v₂).2 → T.gPoint p h = (rayHitX p (T.verts v₂) h : WithBot ℝ)) ∧
    ((T.verts v₂).2 ≤ p.2 → T.gPoint p h = ⊥) := by
  have hvp : (T.verts v₂).1 < p.1 :=
    (by rw [T.leftVert_eq]; exact T.strictMono_x.monotone hv₂ :
      (T.verts v₂).1 ≤ (T.leftVert e).1).trans_lt hpL
  constructor
  · intro hpy
    apply le_antisymm _ (T.rayHitX_le_gPoint hvp hpy)
    rw [T.gPoint_le_iff]
    intro w hwp hwy
    have hw_le : w ≤ T.leftIdx e := by
      rcases le_or_gt w.val e.val with hle | hgt
      · exact hle
      · exfalso
        have : (T.rightVert e).1 ≤ (T.verts w).1 := by
          rw [T.rightVert_eq]; exact T.strictMono_x.monotone (by change e.val + 1 ≤ w.val; omega)
        linarith
    have hsl := hmax w hw_le
    rw [WithBot.coe_le_coe, rayHitX_eq, rayHitX_eq]
    have hdxv : 0 < p.1 - (T.verts v₂).1 := sub_pos.mpr hvp
    have hdxw : 0 < p.1 - (T.verts w).1 := sub_pos.mpr hwp
    have hdyv : 0 < (T.verts v₂).2 - p.2 := sub_pos.mpr hpy
    have hdyw : 0 < (T.verts w).2 - p.2 := sub_pos.mpr hwy
    have hhp : 0 ≤ h - p.2 :=
      sub_nonneg.mpr ((T.point_y_le_maxY (T.edgeSeg_subset_graph e hp)).trans hh)
    rw [revSlope_eq, revSlope_eq, div_le_div_iff₀ hdxw hdxv] at hsl
    have h1 : (h - p.2) * ((T.verts w).1 - p.1) / ((T.verts w).2 - p.2) ≤
        (h - p.2) * ((T.verts v₂).1 - p.1) / ((T.verts v₂).2 - p.2) := by
      rw [div_le_div_iff₀ hdyw hdyv]; nlinarith
    linarith
  · intro hle
    rw [← le_bot_iff, T.gPoint_le_iff]
    intro w hwp hwy
    exfalso
    have hw_le : w ≤ T.leftIdx e := by
      rcases le_or_gt w.val e.val with hle' | hgt
      · exact hle'
      · exfalso
        have : (T.rightVert e).1 ≤ (T.verts w).1 := by
          rw [T.rightVert_eq]; exact T.strictMono_x.monotone (by change e.val + 1 ≤ w.val; omega)
        linarith
    have hsl := hmax w hw_le
    have hpos : 0 < revSlope p (T.verts w) := by
      rw [revSlope_eq]; exact div_pos (sub_pos.mpr hwy) (sub_pos.mpr hwp)
    have hnp : revSlope p (T.verts v₂) ≤ 0 := by
      rw [revSlope_eq]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
        (sub_pos.mpr hvp).le
    linarith


/-- Exactness of the $O(1)$ uncovered-edge predicate at sample altitude `hsB`. -/
lemma phase1_uncovered_iff {i : ℕ} (hi1 : 1 ≤ i - 1)
    {Iprev : MultiInterval (i - 1)} (hmax_p : T.maxY ≤ Iprev.lo)
    (hposF_p : Iprev.fnF.PosOn Iprev.lo Iprev.hi) (hposG_p : Iprev.fnG.PosOn Iprev.lo Iprev.hi)
    (hno_cross_p : ∀ h : ℝ, Iprev.lo < h → (h : WithTop ℝ) < Iprev.hi →
      ∀ m : Fin T.n, T.gPoint (T.verts m) h ≠ (Iprev.fnF.eval h : WithBot ℝ) ∧
        T.fPoint (T.verts m) h ≠ (Iprev.fnG.eval h : WithTop ℝ))
    (hconst_p : ∀ h₁ h₂ : ℝ, Iprev.lo < h₁ → (h₁ : WithTop ℝ) < Iprev.hi →
      Iprev.lo < h₂ → (h₂ : WithTop ℝ) < Iprev.hi →
      (∀ v : Fin T.n,
        (Iprev.fnF.eval h₁ < (T.verts v).1 ↔ Iprev.fnF.eval h₂ < (T.verts v).1) ∧
        ((T.verts v).1 < Iprev.fnG.eval h₁ ↔ (T.verts v).1 < Iprev.fnG.eval h₂)) ∧
      (∀ v : Fin T.n,
        (T.gPoint (T.verts v) h₁ ≤ (Iprev.fnF.eval h₁ : WithBot ℝ) ↔
          T.gPoint (T.verts v) h₂ ≤ (Iprev.fnF.eval h₂ : WithBot ℝ)) ∧
        ((Iprev.fnG.eval h₁ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₁ ↔
          (Iprev.fnG.eval h₂ : WithTop ℝ) ≤ T.fPoint (T.verts v) h₂)) ∧
      T.fullVisSet (i - 1) h₁ = T.fullVisSet (i - 1) h₂ ∧
      T.partialLeftSet (i - 1) h₁ = T.partialLeftSet (i - 1) h₂ ∧
      T.partialRightSet (i - 1) h₁ = T.partialRightSet (i - 1) h₂)
    {parL parR : Fin T.n → Fin T.n}
    (hparL_ok : ∀ v : Fin T.n, (hv : 0 < v.val) → parL v = T.sptLeftParent v hv)
    (hparR_ok : ∀ v : Fin T.n, (hv : v.val + 1 < T.n) → parR v = T.sptRightParent v hv)
    {hs0 : ℝ} (hhs0_a : Iprev.lo < hs0) (hhs0_b : (hs0 : WithTop ℝ) < Iprev.hi)
    {peaksL peaksR : Array (Option (Fin T.n))}
    (hpkL : ∀ j < T.n, match peaksL.getD j none with
      | none => ∀ w : Fin T.n, w.val ≤ j → (T.verts w).1 ≤ Iprev.fnF.eval hs0
      | some mb => mb.val ≤ j ∧ Iprev.fnF.eval hs0 < (T.verts mb).1 ∧
          ∀ w : Fin T.n, w.val ≤ j → Iprev.fnF.eval hs0 < (T.verts w).1 →
            segSlope (Iprev.fnF.eval hs0, hs0) (T.verts w) ≤
              segSlope (Iprev.fnF.eval hs0, hs0) (T.verts mb))
    (hpkR : ∀ j < T.n, match peaksR.getD j none with
      | none => ∀ w : Fin T.n, T.n - 1 - j ≤ w.val → Iprev.fnG.eval hs0 ≤ (T.verts w).1
      | some mb => T.n - 1 - j ≤ mb.val ∧ (T.verts mb).1 < Iprev.fnG.eval hs0 ∧
          ∀ w : Fin T.n, T.n - 1 - j ≤ w.val → (T.verts w).1 < Iprev.fnG.eval hs0 →
            revSlope (Iprev.fnG.eval hs0, hs0) (T.verts w) ≤
              revSlope (Iprev.fnG.eval hs0, hs0) (T.verts mb))
    {loB : ℝ} {hiB : WithTop ℝ}
    (hlo_loB : Iprev.lo ≤ loB) (hhiB_hi : hiB ≤ Iprev.hi)
    {hsB : ℝ} (hhsB_a : loB < hsB) (hhsB_b : (hsB : WithTop ℝ) < hiB)
    (hhB : T.maxY ≤ hsB)
    (hfB : T.fFuncI (i - 1) hsB = (Iprev.fnF.eval hsB : WithTop ℝ))
    (hgB : T.gFuncI (i - 1) hsB = (Iprev.fnG.eval hsB : WithBot ℝ))
    (hltB : Iprev.fnF.eval hsB < Iprev.fnG.eval hsB)
    (e : Fin T.numEdges) :
    let fx := Iprev.fnF.eval hsB
    let gx := Iprev.fnG.eval hsB
    let inRange := fx < (T.leftVert e).1 ∧ (T.rightVert e).1 < gx
    let visFL := T.gPointVertEval parL (T.leftIdx e) hsB ≤ (fx : WithBot ℝ)
    let visFR := T.gPointVertEval parL (T.rightIdx e) hsB ≤ (fx : WithBot ℝ)
    let visGL := (gx : WithTop ℝ) ≤ T.fPointVertEval parR (T.leftIdx e) hsB
    let visGR := (gx : WithTop ℝ) ≤ T.fPointVertEval parR (T.rightIdx e) hsB
    let pLx : ℝ :=
      if visFL ∧ visFR then (T.leftVert e).1
      else if ¬ visFR then (T.rightVert e).1
      else match peaksL.getD (T.leftIdx e).val none with
        | some v₁ => (T.shadowHitPointEval e Iprev.fnF v₁ hsB).1
        | none => (T.leftVert e).1
    let pRx : ℝ :=
      if visGL ∧ visGR then (T.rightVert e).1
      else if ¬ visGL then (T.leftVert e).1
      else match peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
        | some v₁ => (T.shadowHitPointEval e Iprev.fnG v₁ hsB).1
        | none => (T.rightVert e).1
    (inRange ∧ pRx < pLx) ↔ e ∉ T.fullVisSet (i - 1) hsB := by
  dsimp only
  set fx := Iprev.fnF.eval hsB
  set gx := Iprev.fnG.eval hsB
  set inRange := fx < (T.leftVert e).1 ∧ (T.rightVert e).1 < gx
  set visFL := T.gPointVertEval parL (T.leftIdx e) hsB ≤ (fx : WithBot ℝ)
  set visFR := T.gPointVertEval parL (T.rightIdx e) hsB ≤ (fx : WithBot ℝ)
  set visGL := (gx : WithTop ℝ) ≤ T.fPointVertEval parR (T.leftIdx e) hsB
  set visGR := (gx : WithTop ℝ) ≤ T.fPointVertEval parR (T.rightIdx e) hsB
  set pLx : ℝ :=
    if visFL ∧ visFR then (T.leftVert e).1
    else if ¬ visFR then (T.rightVert e).1
    else match peaksL.getD (T.leftIdx e).val none with
      | some v₁ => (T.shadowHitPointEval e Iprev.fnF v₁ hsB).1
      | none => (T.leftVert e).1
  set pRx : ℝ :=
    if visGL ∧ visGR then (T.rightVert e).1
    else if ¬ visGL then (T.leftVert e).1
    else match peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
      | some v₁ => (T.shadowHitPointEval e Iprev.fnG v₁ hsB).1
      | none => (T.rightVert e).1
  set uncovered := inRange ∧ pRx < pLx
  have hposF_p' := (RatFuncDeg.posOn_iff Iprev.fnF Iprev.lo Iprev.hi).mp hposF_p
  have hposG_p' := (RatFuncDeg.posOn_iff Iprev.fnG Iprev.lo Iprev.hi).mp hposG_p
  change uncovered ↔ e ∉ T.fullVisSet (i - 1) hsB
  rw [T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1 hhB hfB hgB hltB e,
    T.uncoveredSubSeg_eq]
  by_cases hir : inRange
  · have hnot_out : ¬ ((T.leftVert e).1 ≤ fx ∨ gx ≤ (T.rightVert e).1) := by
      push Not; exact hir
    simp only [hnot_out, ↓reduceIte]
    have hvisFL_iff : visFL ↔ T.Visible (fx, hsB) (T.leftVert e) := by
      dsimp only [visFL]
      rw [T.gPointVertEval_eq hparL_ok (T.leftIdx e) hhB, ← T.leftVert_eq,
        T.visible_left_iff_gPoint_le hhB (T.leftVert_mem_graph e) hir.1.le]
    have hvisFR_iff : visFR ↔ T.Visible (fx, hsB) (T.rightVert e) := by
      dsimp only [visFR]
      rw [T.gPointVertEval_eq hparL_ok (T.rightIdx e) hhB, ← T.rightVert_eq,
        T.visible_left_iff_gPoint_le hhB (T.rightVert_mem_graph e)
          (hir.1.trans (T.leftVert_x_lt_rightVert_x e)).le]
    have hvisGL_iff : visGL ↔ T.Visible (gx, hsB) (T.leftVert e) := by
      dsimp only [visGL]
      rw [T.fPointVertEval_eq hparR_ok (T.leftIdx e) hhB, ← T.leftVert_eq,
        T.visible_right_iff_le_fPoint hhB (T.leftVert_mem_graph e)
          ((T.leftVert_x_lt_rightVert_x e).trans hir.2).le]
    have hvisGR_iff : visGR ↔ T.Visible (gx, hsB) (T.rightVert e) := by
      dsimp only [visGR]
      rw [T.fPointVertEval_eq hparR_ok (T.rightIdx e) hhB, ← T.rightVert_eq,
        T.visible_right_iff_le_fPoint hhB (T.rightVert_mem_graph e) hir.2.le]
    have hpLx_eq : pLx = (T.leftVisCut e fx hsB).1 := by
      dsimp only [pLx]
      by_cases hfv : visFL ∧ visFR
      · simp only [hfv.1, hfv.2, and_self, ↓reduceIte]
        have hfv' : T.FullyVisible (T.edgeSeg e) (fx, hsB) :=
          (T.fullyVisible_edge_iff_endpoints hhB).mpr ⟨hvisFL_iff.mp hfv.1, hvisFR_iff.mp hfv.2⟩
        rw [T.leftVisCut_of_fullyVisible hfv']
      · simp only [hfv, ↓reduceIte]
        by_cases hvr : visFR
        · simp only [hvr, not_true_eq_false, ↓reduceIte]
          have hnf : ¬ T.FullyVisible (T.edgeSeg e) (fx, hsB) := fun hv =>
            hfv ⟨hvisFL_iff.mpr ((T.fullyVisible_edge_iff_endpoints hhB).mp hv).1, hvr⟩
          -- Show `peaksL` has `some v₁` giving the exact `leftVisCut`!
          have hfx0 : Iprev.fnF.eval hs0 < (T.leftVert e).1 := by
            rw [T.leftVert_eq]
            exact ((hconst_p hsB hs0 (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
              hhs0_a hhs0_b).1 (T.leftIdx e)).1.mp (by rw [← T.leftVert_eq]; exact hir.1)
          have hpkL_i := hpkL (T.leftIdx e).val (T.leftIdx e).isLt
          cases hgetL : peaksL.getD (T.leftIdx e).val none with
          | none =>
            rw [hgetL] at hpkL_i; have := hpkL_i (T.leftIdx e) le_rfl
            rw [← T.leftVert_eq] at this; exact (this.not_gt hfx0).elim
          | some v₁ =>
            rw [hgetL] at hpkL_i
            -- Use `T.unique_max_const_on_Ioo` on `(Iprev.lo, Iprev.hi)` to transport `v₁` from
            -- `hs0` to `hsB`!
            have hpk_tr : fx < (T.verts v₁).1 ∧ v₁ ≤ T.leftIdx e ∧
                ∀ w : Fin T.n, fx < (T.verts w).1 → w ≤ T.leftIdx e →
                  segSlope (fx, hsB) (T.verts w) ≤ segSlope (fx, hsB) (T.verts v₁) := by
              set S : Set (Fin T.n) := {w | w ≤ T.leftIdx e}
              set dom : Fin T.n → ℝ → Prop := fun w h => Iprev.fnF.eval h < (T.verts w).1
              set val : Fin T.n → ℝ → ℝ := fun w h => segSlope (Iprev.fnF.eval h, h) (T.verts w)
              have hcontF : ∀ h0, Iprev.lo < h0 → (h0 : WithTop ℝ) < Iprev.hi →
                  ContinuousAt Iprev.fnF.eval h0 :=
                fun h0 a b => Iprev.fnF.continuousAt_of_posOn hposF_p a b
              have hu := T.unique_max_const_on_Ioo (y1 := Iprev.lo) (y1' := Iprev.hi)
                (S := S) (dom := dom) (val := val)
                (fun m _ h0 a b hdm => (hcontF h0 a b).eventually (Iio_mem_nhds hdm))
                (fun m _ h0 a b hdm => by
                  have : val m =
                    fun h => ((T.verts m).2 - h) / ((T.verts m).1 - Iprev.fnF.eval h) := by
                    ext h; simp [val, segSlope_eq]
                  rw [this]
                  exact (continuousAt_const.sub continuousAt_id).div
                    (continuousAt_const.sub (hcontF h0 a b)) (sub_pos.mpr hdm).ne')
                (fun m _ h0 a b ⟨s, hs, _⟩ =>
                  ((hconst_p (s 0) h0 (hs 0).1 (hs 0).2.1 a b).1 m).1.mp (hs 0).2.2.1)
                (fun h a b => by
                  set F : Finset (Fin T.n) := Finset.univ.filter
                    (fun w => Iprev.fnF.eval h < (T.verts w).1 ∧ w ≤ T.leftIdx e)
                  have hFne : F.Nonempty := ⟨T.leftIdx e, by
                    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨((hconst_p hs0 h hhs0_a hhs0_b a b).1 (T.leftIdx e)).1.mp
                      (by rw [← T.leftVert_eq]; exact hfx0), le_rfl⟩⟩
                  obtain ⟨m, hmF, hm_max⟩ := Finset.exists_max_image F (fun w => val w h) hFne
                  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hmF
                  exact ⟨m, hmF.2, hmF.1, fun w hwS hdw =>
                    hm_max w (by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
                                 exact ⟨hdw, hwS⟩)⟩)
                (fun h a b m₁ hm₁ m₂ hm₂ hd1 hd2 hmax1 hmax2 => by
                  by_contra hne
                  have hh_gt : T.maxY < h := hmax_p.trans_lt a
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have heq := le_antisymm (hmax2 m₁ hm₁ hd1) (hmax1 m₂ hm₂ hd2)
                    obtain ⟨hm2_p, h2y, h2eq⟩ := T.tie_implies_sptLeft_event hh_gt hm₂ hd2
                      (fun w hw1 hw2 => hmax2 w hw2 hw1) ⟨m₁, hlt, hd1, heq⟩
                    exact (hno_cross_p h a b m₂).1
                      ((T.gPoint_vert_eq_rayHitX_sptLeft hm2_p hh_gt.le h2y).trans
                        (congrArg _ h2eq.symm))
                  · have heq := le_antisymm (hmax1 m₂ hm₂ hd2) (hmax2 m₁ hm₁ hd1)
                    obtain ⟨hm1_p, h1y, h1eq⟩ := T.tie_implies_sptLeft_event hh_gt hm₁ hd1
                      (fun w hw1 hw2 => hmax1 w hw2 hw1) ⟨m₂, hgt, hd2, heq⟩
                    exact (hno_cross_p h a b m₁).1
                      ((T.gPoint_vert_eq_rayHitX_sptLeft hm1_p hh_gt.le h1y).trans
                        (congrArg _ h1eq.symm)))
              have hres := (hu hs0 hsB hhs0_a hhs0_b (hlo_loB.trans_lt hhsB_a)
                (hhsB_b.trans_le hhiB_hi) v₁ hpkL_i.1).mp
                ⟨hpkL_i.2.1, fun w hwS hdw => hpkL_i.2.2 w hwS hdw⟩
              exact ⟨hres.1, hpkL_i.1, fun w hw1 hw2 => hres.2 w hw2 hw1⟩
            obtain ⟨hslopeL, hL_ray, _⟩ := T.leftVisCut_shadow_ray hhB hir.1 hnf
              (hvisFR_iff.mp hvr) hpk_tr.1 hpk_tr.2.1 hpk_tr.2.2
            have hα_neg := T.shadowHitAlpha_neg_of_left_shadow e Iprev.fnF v₁
              (hposF_p' hsB (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi))
              hpk_tr.1 hslopeL
            have hp' := (T.mem_edgeSeg_iff e _).mp (T.leftVisCut_spec hhB hir.1).1
            have hcol : ((T.leftVisCut e fx hsB).2 - hsB) * ((T.verts v₁).1 - fx) =
                ((T.verts v₁).2 - hsB) * ((T.leftVisCut e fx hsB).1 - fx) := by
              rw [hL_ray, segSlope_eq]
              field_simp [(sub_pos.mpr hpk_tr.1).ne']; ring
            have hαβ : (T.shadowHitAlpha e Iprev.fnF v₁).eval hsB * (T.leftVisCut e fx hsB).1 =
                (T.shadowHitBeta e Iprev.fnF v₁).eval hsB := by
              rw [T.shadowHitAlpha_eq, T.shadowHitBeta_eq]; dsimp only
              simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
              have hu : Iprev.fnF.num.eval hsB = fx * Iprev.fnF.den.eval hsB := by
                dsimp only [fx]; rw [RatFuncDeg.eval_eq]
                field_simp [(hposF_p' hsB (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)).ne']
              rw [hu]
              have hp2 : (T.leftVisCut e fx hsB).2 = T.edgeSlope e * (T.leftVisCut e fx hsB).1 +
                  ((T.leftVert e).2 - T.edgeSlope e * (T.leftVert e).1) := by
                rw [hp'.2.2, T.edgeLine_eq]; ring
              rw [hp2] at hcol
              linear_combination -Iprev.fnF.den.eval hsB * hcol
            unfold shadowHitPointEval
            exact (div_eq_iff hα_neg.ne).mpr (by linarith)
        · simp only [hvr, not_false_eq_true, ↓reduceIte]
          rw [T.leftVisCut_of_not_visible_right (mt hvisFR_iff.mpr hvr)]
    have hpRx_eq : pRx = (T.rightVisCut e gx hsB).1 := by
      dsimp only [pRx]
      by_cases hfv : visGL ∧ visGR
      · simp only [hfv.1, hfv.2, and_self, ↓reduceIte]
        have hfv' : T.FullyVisible (T.edgeSeg e) (gx, hsB) :=
          (T.fullyVisible_edge_iff_endpoints hhB).mpr ⟨hvisGL_iff.mp hfv.1, hvisGR_iff.mp hfv.2⟩
        rw [T.rightVisCut_of_fullyVisible hfv']
      · simp only [hfv, ↓reduceIte]
        by_cases hvl : visGL
        · simp only [hvl, not_true_eq_false, ↓reduceIte]
          have hnf : ¬ T.FullyVisible (T.edgeSeg e) (gx, hsB) := fun hv =>
            hfv ⟨hvl, hvisGR_iff.mpr ((T.fullyVisible_edge_iff_endpoints hhB).mp hv).2⟩
          have hgx0 : (T.rightVert e).1 < Iprev.fnG.eval hs0 := by
            rw [T.rightVert_eq]
            exact ((hconst_p hsB hs0 (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
              hhs0_a hhs0_b).1 (T.rightIdx e)).2.mp (by rw [← T.rightVert_eq]; exact hir.2)
          have hpkR_i := hpkR (T.n - 1 - (T.rightIdx e).val)
            (by have := (T.rightIdx e).isLt; omega)
          cases hgetR : peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
          | none =>
            rw [hgetR] at hpkR_i
            have := hpkR_i (T.rightIdx e) (by have := (T.rightIdx e).isLt; omega)
            rw [← T.rightVert_eq] at this; exact (this.not_gt hgx0).elim
          | some v₁ =>
            rw [hgetR] at hpkR_i
            have hv1_ge : T.rightIdx e ≤ v₁ := by
              change (T.rightIdx e).val ≤ v₁.val; have := (T.rightIdx e).isLt; omega
            have hpk_tr : (T.verts v₁).1 < gx ∧ T.rightIdx e ≤ v₁ ∧
                ∀ w : Fin T.n, (T.verts w).1 < gx → T.rightIdx e ≤ w →
                  revSlope (gx, hsB) (T.verts w) ≤ revSlope (gx, hsB) (T.verts v₁) := by
              set S : Set (Fin T.n) := {w | T.rightIdx e ≤ w}
              set dom : Fin T.n → ℝ → Prop := fun w h => (T.verts w).1 < Iprev.fnG.eval h
              set val : Fin T.n → ℝ → ℝ := fun w h => revSlope (Iprev.fnG.eval h, h) (T.verts w)
              have hcontG : ∀ h0, Iprev.lo < h0 → (h0 : WithTop ℝ) < Iprev.hi →
                  ContinuousAt Iprev.fnG.eval h0 :=
                fun h0 a b => Iprev.fnG.continuousAt_of_posOn hposG_p a b
              have hu := T.unique_max_const_on_Ioo (y1 := Iprev.lo) (y1' := Iprev.hi)
                (S := S) (dom := dom) (val := val)
                (fun m _ h0 a b hdm => (hcontG h0 a b).eventually (Ioi_mem_nhds hdm))
                (fun m _ h0 a b hdm => by
                  have : val m =
                    fun h => ((T.verts m).2 - h) / (Iprev.fnG.eval h - (T.verts m).1) := by
                    ext h; simp [val, revSlope_eq]
                  rw [this]
                  exact (continuousAt_const.sub continuousAt_id).div
                    ((hcontG h0 a b).sub continuousAt_const) (sub_pos.mpr hdm).ne')
                (fun m _ h0 a b ⟨s, hs, _⟩ =>
                  ((hconst_p (s 0) h0 (hs 0).1 (hs 0).2.1 a b).1 m).2.mp (hs 0).2.2.1)
                (fun h a b => by
                  set F : Finset (Fin T.n) := Finset.univ.filter
                    (fun w => (T.verts w).1 < Iprev.fnG.eval h ∧ T.rightIdx e ≤ w)
                  have hFne : F.Nonempty := ⟨T.rightIdx e, by
                    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨((hconst_p hs0 h hhs0_a hhs0_b a b).1 (T.rightIdx e)).2.mp
                      (by rw [← T.rightVert_eq]; exact hgx0), le_rfl⟩⟩
                  obtain ⟨m, hmF, hm_max⟩ := Finset.exists_max_image F (fun w => val w h) hFne
                  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hmF
                  exact ⟨m, hmF.2, hmF.1, fun w hwS hdw =>
                    hm_max w (by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
                                 exact ⟨hdw, hwS⟩)⟩)
                (fun h a b m₁ hm₁ m₂ hm₂ hd1 hd2 hmax1 hmax2 => by
                  by_contra hne
                  have hh_gt : T.maxY < h := hmax_p.trans_lt a
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have heq := le_antisymm (hmax1 m₂ hm₂ hd2) (hmax2 m₁ hm₁ hd1)
                    obtain ⟨hm1_lt, h1y, h1eq⟩ := T.tie_implies_sptRight_event hh_gt hm₁ hd1
                      (fun w hw1 hw2 => hmax1 w hw2 hw1) ⟨m₂, hlt, hd2, heq⟩
                    exact (hno_cross_p h a b m₁).2
                      ((T.fPoint_vert_eq_rayHitX_sptRight hm1_lt hh_gt.le h1y).trans
                        (congrArg _ h1eq.symm))
                  · have heq := le_antisymm (hmax2 m₁ hm₁ hd1) (hmax1 m₂ hm₂ hd2)
                    obtain ⟨hm2_lt, h2y, h2eq⟩ := T.tie_implies_sptRight_event hh_gt hm₂ hd2
                      (fun w hw1 hw2 => hmax2 w hw2 hw1) ⟨m₁, hgt, hd1, heq⟩
                    exact (hno_cross_p h a b m₂).2
                      ((T.fPoint_vert_eq_rayHitX_sptRight hm2_lt hh_gt.le h2y).trans
                        (congrArg _ h2eq.symm)))
              have hres := (hu hs0 hsB hhs0_a hhs0_b (hlo_loB.trans_lt hhsB_a)
                (hhsB_b.trans_le hhiB_hi) v₁ hv1_ge).mp
                ⟨hpkR_i.2.1, fun w hwS hdw => hpkR_i.2.2 w
                  (by have := (T.rightIdx e).isLt; change (T.rightIdx e).val ≤ w.val at hwS; omega)
                  hdw⟩
              exact ⟨hres.1, hv1_ge, fun w hw1 hw2 => hres.2 w hw2 hw1⟩
            obtain ⟨hslopeR, hR_ray, _⟩ := T.rightVisCut_shadow_ray hhB hir.2 hnf
              (hvisGL_iff.mp hvl) hpk_tr.1 hpk_tr.2.1 hpk_tr.2.2
            have hα_neg := T.shadowHitAlpha_neg_of_right_shadow e Iprev.fnG v₁
              (hposG_p' hsB (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi))
              hpk_tr.1 hslopeR
            have hp' := (T.mem_edgeSeg_iff e _).mp (T.rightVisCut_spec hhB hir.2).1
            have hcol : ((T.rightVisCut e gx hsB).2 - hsB) * ((T.verts v₁).1 - gx) =
                ((T.verts v₁).2 - hsB) * ((T.rightVisCut e gx hsB).1 - gx) := by
              rw [hR_ray, revSlope_eq]
              field_simp [(sub_pos.mpr hpk_tr.1).ne']; ring
            have hαβ : (T.shadowHitAlpha e Iprev.fnG v₁).eval hsB * (T.rightVisCut e gx hsB).1 =
                (T.shadowHitBeta e Iprev.fnG v₁).eval hsB := by
              rw [T.shadowHitAlpha_eq, T.shadowHitBeta_eq]; dsimp only
              simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X]
              have hu : Iprev.fnG.num.eval hsB = gx * Iprev.fnG.den.eval hsB := by
                dsimp only [gx]; rw [RatFuncDeg.eval_eq]
                field_simp [(hposG_p' hsB (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)).ne']
              rw [hu]
              have hp2 : (T.rightVisCut e gx hsB).2 = T.edgeSlope e * (T.rightVisCut e gx hsB).1 +
                  ((T.leftVert e).2 - T.edgeSlope e * (T.leftVert e).1) := by
                rw [hp'.2.2, T.edgeLine_eq]; ring
              rw [hp2] at hcol
              linear_combination -Iprev.fnG.den.eval hsB * hcol
            unfold shadowHitPointEval
            exact (div_eq_iff hα_neg.ne).mpr (by linarith)
        · simp only [hvl, not_false_eq_true, ↓reduceIte]
          rw [T.rightVisCut_of_not_visible_left (mt hvisGL_iff.mpr hvl)]
    dsimp only [uncovered]
    rw [hpLx_eq, hpRx_eq]
    by_cases hlt : (T.rightVisCut e gx hsB).1 < (T.leftVisCut e fx hsB).1
    · simp [hir, hlt]
    · simp [hir, hlt]
  · have hout : (T.leftVert e).1 ≤ fx ∨ gx ≤ (T.rightVert e).1 := by
      dsimp only [inRange] at hir; by_contra h; push Not at h; exact hir h
    simp [uncovered, hir, hout]


end Terrain

end Papers.arxiv_2505_02373
