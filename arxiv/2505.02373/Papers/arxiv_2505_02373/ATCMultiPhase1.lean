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
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2505_02373.ATCMultiPhase1Steps

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Multi-Guard Stage Rational Family Construction (Lemma 16 Phase 1 & Theorem 3)

This module formalizes Phase 1 of **Lemma 16** (`main.tex:891-908`), shared by both **Lemma 16**
(even-guard iterative step $I_{i-1} \to I_i$) and **Theorem 3** (odd-guard middle-stage
quasiconvex optimization):
given `2 ≤ i`, `2 * (i - 1) < k`, and a certified stage-`(i - 1)` interval `Iprev` satisfying
`T.ValidMultiInterval k (i - 1) Iprev`, `computeStageFamiliesM` narrows `Iprev` in
$O(i \cdot n \log n)$ time to a subinterval `(loB, hiB]` bracketing $h^*$ together with two
nonempty families `famF, famG : List (ℕ × RatFuncDeg i (i - 1))` of size `≤ T.n`, distinct edge
indices, and strictly positive denominators on `(loB, hiB)`, whose pointwise minimum and maximum
equal `T.fFuncI i h` and `T.gFuncI i h` everywhere on `(loB, hiB)`.

## Main definitions

- `Papers.arxiv_2505_02373.StageFamilies`: output bundle `(lo, hi, famF, famG)` of Phase 1.
- `Papers.arxiv_2505_02373.Terrain.computeStageFamiliesM`: $O(i \cdot n \log n)$ stage family
  constructor.

## Main results

- `Papers.arxiv_2505_02373.Terrain.computeStageFamiliesM_time`:
  `≤ 700 * i * T.n * (Nat.clog 2 (2 * T.n) + 1)` ticks.
- `Papers.arxiv_2505_02373.Terrain.computeStageFamiliesM_spec`: exactness, nonemptiness,
  distinct indices, length `≤ T.n`, positive denominators, and exact representation of
  `T.fFuncI i h` and `T.gFuncI i h` on `(lo, hi)`.
-/

public section

namespace Papers.arxiv_2505_02373

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TimeM Polynomial Filter Topology

/-- Output of Phase 1 (`computeStageFamiliesM`) for stage `i`: narrowed altitude bracket
`(lo, hi]` and rational families `famF, famG` in $\Pi_{i, i-1}$ representing $f_i$ and $g_i$. -/
structure StageFamilies (i : ℕ) where
  /-- Lower endpoint of the narrowed subinterval `(lo, hi]`. -/
  lo : ℝ
  /-- Upper endpoint of the narrowed subinterval `(lo, hi]`. -/
  hi : WithTop ℝ
  /-- Family of $\Pi_{i, i-1}$ candidates whose lower envelope equals $f_i$ on `(lo, hi)`. -/
  famF : List (ℕ × RatFuncDeg i (i - 1))
  /-- Family of $\Pi_{i, i-1}$ candidates whose upper envelope equals $g_i$ on `(lo, hi)`. -/
  famG : List (ℕ × RatFuncDeg i (i - 1))

namespace Terrain

variable (T : Terrain)

/-- $O(1)$-per-edge builder for the rational families `(famF, famG)` at sample altitude `hsB`. -/
private noncomputable def buildStageFamiliesAuxM {i : ℕ} (hi : 2 ≤ i)
    (fnF fnG : RatFuncDeg (i - 1) (i - 2)) (parL parR : Fin T.n → Fin T.n)
    (peaksL peaksR : Array (Option (Fin T.n))) (v2L v2R : Array (Fin T.n)) (hsB : ℝ)
    (k : ℕ) (accF accG : List (ℕ × RatFuncDeg i (i - 1))) :
    TimeM ℕ (List (ℕ × RatFuncDeg i (i - 1)) × List (ℕ × RatFuncDeg i (i - 1))) :=
  if hk : k < T.numEdges then do
    ✓
    let e : Fin T.numEdges := ⟨k, hk⟩
    let fx := fnF.eval hsB
    let gx := fnG.eval hsB
    let inRange := fx < (T.leftVert e).1 ∧ (T.rightVert e).1 < gx
    let visFL := T.gPointVertEval parL (T.leftIdx e) hsB ≤ (fx : WithBot ℝ)
    let visFR := T.gPointVertEval parL (T.rightIdx e) hsB ≤ (fx : WithBot ℝ)
    let visGL := (gx : WithTop ℝ) ≤ T.fPointVertEval parR (T.leftIdx e) hsB
    let visGR := (gx : WithTop ℝ) ≤ T.fPointVertEval parR (T.rightIdx e) hsB
    let pLx : ℝ :=
      if visFL ∧ visFR then (T.leftVert e).1
      else if ¬ visFR then (T.rightVert e).1
      else match peaksL.getD (T.leftIdx e).val none with
        | some v₁ => (T.shadowHitPointEval e fnF v₁ hsB).1
        | none => (T.leftVert e).1
    let pRx : ℝ :=
      if visGL ∧ visGR then (T.rightVert e).1
      else if ¬ visGL then (T.leftVert e).1
      else match peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
        | some v₁ => (T.shadowHitPointEval e fnG v₁ hsB).1
        | none => (T.rightVert e).1
    let uncovered := inRange ∧ pRx < pLx
    let d0 : Fin T.n := ⟨0, by have := T.hn; omega⟩
    let accF' :=
      if uncovered then
        if visFR then
          match peaksL.getD (T.leftIdx e).val none with
          | some v₁ =>
              let r := T.nextGuardRatFunc hi e fnF v₁ (v2L.getD k T.lastIdx)
              if 0 < r.den.eval hsB then (k, r) :: accF else accF
          | none => accF
        else
          match T.fEdgeLine parR e with
          | some l => (k, liftAffineRat (by omega) l) :: accF
          | none => accF
      else accF
    let accG' :=
      if uncovered then
        if visGL then
          match peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
          | some v₁ =>
              let r := T.nextGuardRatFunc hi e fnG v₁ (v2R.getD k d0)
              if 0 < r.den.eval hsB then (k, r) :: accG else accG
          | none => accG
        else
          match T.gEdgeLine parL e with
          | some l => (k, liftAffineRat (by omega) l) :: accG
          | none => accG
      else accG
    buildStageFamiliesAuxM hi fnF fnG parL parR peaksL peaksR v2L v2R hsB (k + 1) accF' accG'
  else pure (accF, accG)
termination_by T.numEdges - k

/-! ### Phase 1 driver `computeStageFamiliesM` -/

/-- Phase 1 of **Lemma 16** (`main.tex:891-908`) and preprocessing for **Theorem 3**:
given a certified stage-`(i - 1)` interval `Iprev` (`2 ≤ i`), computes a narrowed bracket
`(loB, hiB]` and rational families `(famF, famG)` in $\Pi_{i, i-1}$ in $O(i \cdot n \log n)$ time.
-/
noncomputable def computeStageFamiliesM (k i : ℕ) (hi : 2 ≤ i)
    (Iprev : MultiInterval (i - 1)) : TimeM ℕ (StageFamilies i) := do
  let parL ← T.computeSptLeftM
  let parR ← T.computeSptRightM
  let hitsR ← T.computeRightRayHitsM
  let hitsL ← T.computeLeftRayHitsM
  let hs0 := intervalMid Iprev.lo Iprev.hi
  let peaksL ← T.scanLeftPeaksAuxM (Iprev.fnF.eval hs0) hs0 0 none #[]
  let peaksR ← T.scanRightPeaksAuxM (Iprev.fnG.eval hs0) hs0 T.n le_rfl none #[]
  let polysRayR ← T.buildRayCrossPolysM Iprev.fnF peaksL true hitsR []
  let polysRay ← T.buildRayCrossPolysM Iprev.fnG peaksR false hitsL polysRayR
  let evA ← collectPolyRootsM Iprev.lo Iprev.hi polysRay []
  let (loA, hiA) ← T.searchSortedEventsM k Iprev.lo Iprev.hi evA
  let hsA := intervalMid loA hiA
  let qL : Fin T.numEdges → ℝ × ℝ := fun e =>
    let xm := ((T.leftVert e).1 + (T.rightVert e).1) / 2
    match peaksL.getD (T.leftIdx e).val none with
    | some v₁ =>
        let p := T.shadowHitPointEval e Iprev.fnF v₁ hsA
        if (T.leftVert e).1 < p.1 ∧ p.1 < (T.rightVert e).1 then p else (xm, T.edgeLine e xm)
    | none => (xm, T.edgeLine e xm)
  let qR : Fin T.numEdges → ℝ × ℝ := fun e =>
    let xm := ((T.leftVert e).1 + (T.rightVert e).1) / 2
    match peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
    | some v₁ =>
        let p := T.shadowHitPointEval e Iprev.fnG v₁ hsA
        if (T.leftVert e).1 < p.1 ∧ p.1 < (T.rightVert e).1 then p else (xm, T.edgeLine e xm)
    | none => (xm, T.edgeLine e xm)
  let v2L ← T.scanRightBlockersM qL
  let v2R ← T.scanLeftBlockersM qR
  let polysDenL ← T.buildDenSignPolysM hi Iprev.fnF peaksL v2L true 0 []
  let polysDen ← T.buildDenSignPolysM hi Iprev.fnG peaksR v2R false 0 polysDenL
  let evB ← collectPolyRootsM loA hiA polysDen []
  let (loB, hiB) ← T.searchSortedEventsM k loA hiA evB
  let hsB := intervalMid loB hiB
  let (famF, famG) ←
    T.buildStageFamiliesAuxM hi Iprev.fnF Iprev.fnG parL parR peaksL peaksR v2L v2R hsB 0 [] []
  pure ⟨loB, hiB, famF, famG⟩

private lemma buildStageFamiliesAuxM_time {i : ℕ} (hi : 2 ≤ i)
    (fnF fnG : RatFuncDeg (i - 1) (i - 2)) (parL parR : Fin T.n → Fin T.n)
    (peaksL peaksR : Array (Option (Fin T.n))) (v2L v2R : Array (Fin T.n)) (hsB : ℝ)
    (k : ℕ) (accF accG : List (ℕ × RatFuncDeg i (i - 1))) :
    (T.buildStageFamiliesAuxM hi fnF fnG parL parR peaksL peaksR v2L v2R hsB k accF accG).time =
      T.numEdges - k := by
  induction hrem : T.numEdges - k generalizing k accF accG with
  | zero =>
    rw [buildStageFamiliesAuxM]
    simp only [show ¬ k < T.numEdges by omega, ↓reduceDIte, time_pure]
  | succ r ih =>
    have hk : k < T.numEdges := by omega
    rw [buildStageFamiliesAuxM]; simp only [hk, ↓reduceDIte, time_bind, time_tick]
    rw [ih (k + 1) _ _ (by omega)]; omega

/-- Running time of `computeStageFamiliesM`: $O(i \cdot n \log n)$ ticks (specifically
`≤ 700 * i * T.n * (Nat.clog 2 (2 * T.n) + 1)` whenever `2 ≤ i < T.n`). -/
theorem computeStageFamiliesM_time (k i : ℕ) (hi : 2 ≤ i) (hin : i < T.n)
    (Iprev : MultiInterval (i - 1)) :
    (T.computeStageFamiliesM k i hi Iprev).time ≤
      700 * i * T.n * (Nat.clog 2 (2 * T.n) + 1) := by
  unfold computeStageFamiliesM
  simp only [time_bind, time_pure]
  have h1 := T.computeSptLeftM_time
  have h2 := T.computeSptRightM_time
  have h3t := T.computeRightRayHitsM_time
  have h3l := T.computeRightRayHitsM_length_le
  have h4t := T.computeLeftRayHitsM_time
  have h4l := T.computeLeftRayHitsM_length_le
  set hs0 := intervalMid Iprev.lo Iprev.hi
  have h5t := T.scanLeftPeaksAuxM_time (Iprev.fnF.eval hs0) hs0 0 none #[]
  have h6t := T.scanRightPeaksAuxM_time (Iprev.fnG.eval hs0) hs0 T.n le_rfl none #[]
  simp only [Nat.sub_zero] at h5t
  set peaksL := ⟪T.scanLeftPeaksAuxM (Iprev.fnF.eval hs0) hs0 0 none #[]⟫
  set peaksR := ⟪T.scanRightPeaksAuxM (Iprev.fnG.eval hs0) hs0 T.n le_rfl none #[]⟫
  have ⟨h7t, h7l, h7d, _, _⟩ :=
    T.buildRayCrossPolysM_spec hi Iprev.fnF peaksL true ⟪T.computeRightRayHitsM⟫ []
      (fun _ h => by simp at h)
  simp only [List.length_nil, zero_add] at h7l
  set polysRayR := ⟪T.buildRayCrossPolysM Iprev.fnF peaksL true ⟪T.computeRightRayHitsM⟫ []⟫
  have ⟨h8t, h8l, h8d, _, _⟩ :=
    T.buildRayCrossPolysM_spec hi Iprev.fnG peaksR false ⟪T.computeLeftRayHitsM⟫ polysRayR h7d
  set polysRay := ⟪T.buildRayCrossPolysM Iprev.fnG peaksR false ⟪T.computeLeftRayHitsM⟫ polysRayR⟫
  have ⟨h9t, h9l, _, _⟩ := collectPolyRootsM_spec Iprev.lo Iprev.hi (i - 1) polysRay h8d []
  simp only [List.length_nil, zero_add] at h9l
  set evA := ⟪collectPolyRootsM Iprev.lo Iprev.hi polysRay []⟫
  have h10t := T.searchSortedEventsM_time k Iprev.lo Iprev.hi evA
  set loA := ⟪T.searchSortedEventsM k Iprev.lo Iprev.hi evA⟫.1
  set hiA := ⟪T.searchSortedEventsM k Iprev.lo Iprev.hi evA⟫.2
  set hsA := intervalMid loA hiA
  set qL : Fin T.numEdges → ℝ × ℝ := fun e =>
    let xm := ((T.leftVert e).1 + (T.rightVert e).1) / 2
    match peaksL.getD (T.leftIdx e).val none with
    | some v₁ =>
        let p := T.shadowHitPointEval e Iprev.fnF v₁ hsA
        if (T.leftVert e).1 < p.1 ∧ p.1 < (T.rightVert e).1 then p else (xm, T.edgeLine e xm)
    | none => (xm, T.edgeLine e xm)
  set qR : Fin T.numEdges → ℝ × ℝ := fun e =>
    let xm := ((T.leftVert e).1 + (T.rightVert e).1) / 2
    match peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
    | some v₁ =>
        let p := T.shadowHitPointEval e Iprev.fnG v₁ hsA
        if (T.leftVert e).1 < p.1 ∧ p.1 < (T.rightVert e).1 then p else (xm, T.edgeLine e xm)
    | none => (xm, T.edgeLine e xm)
  have h11t := T.scanRightBlockersM_time qL
  have h12t := T.scanLeftBlockersM_time qR
  set v2L := ⟪T.scanRightBlockersM qL⟫
  set v2R := ⟪T.scanLeftBlockersM qR⟫
  have ⟨h13t, h13l, h13d, _, _⟩ :=
    T.buildDenSignPolysM_spec hi Iprev.fnF peaksL v2L true 0 [] (fun _ h => by simp at h)
  simp only [List.length_nil, zero_add, Nat.sub_zero] at h13t h13l
  set polysDenL := ⟪T.buildDenSignPolysM hi Iprev.fnF peaksL v2L true 0 []⟫
  have ⟨h14t, h14l, h14d, _, _⟩ :=
    T.buildDenSignPolysM_spec hi Iprev.fnG peaksR v2R false 0 polysDenL h13d
  simp only [Nat.sub_zero] at h14t h14l
  set polysDen := ⟪T.buildDenSignPolysM hi Iprev.fnG peaksR v2R false 0 polysDenL⟫
  have ⟨h15t, h15l, _, _⟩ := collectPolyRootsM_spec loA hiA (i - 1) polysDen h14d []
  simp only [List.length_nil, zero_add] at h15l
  set evB := ⟪collectPolyRootsM loA hiA polysDen []⟫
  have h16t := T.searchSortedEventsM_time k loA hiA evB
  set loB := ⟪T.searchSortedEventsM k loA hiA evB⟫.1
  set hiB := ⟪T.searchSortedEventsM k loA hiA evB⟫.2
  have h17t := T.buildStageFamiliesAuxM_time hi Iprev.fnF Iprev.fnG ⟪T.computeSptLeftM⟫
    ⟪T.computeSptRightM⟫ peaksL peaksR v2L v2R (intervalMid loB hiB) 0 [] []
  simp only [Nat.sub_zero] at h17t
  have hn2 : 2 ≤ T.n := T.hn
  have hnum : T.numEdges ≤ T.n := by change T.n - 1 ≤ T.n; omega
  have hray_len : polysRay.length ≤ 2 * T.n := by omega
  have hden_len : polysDen.length ≤ 2 * T.n := by omega
  have hevA_len : evA.length ≤ 2 * i * T.n := by
    calc evA.length ≤ (i - 1) * polysRay.length := h9l
      _ ≤ i * (2 * T.n) := Nat.mul_le_mul (Nat.sub_le i 1) hray_len
      _ = 2 * i * T.n := by ring
  have hevB_len : evB.length ≤ 2 * i * T.n := by
    calc evB.length ≤ (i - 1) * polysDen.length := h15l
      _ ≤ i * (2 * T.n) := Nat.mul_le_mul (Nat.sub_le i 1) hden_len
      _ = 2 * i * T.n := by ring
  have h26 : 2 * i * T.n ≤ 6 * i * T.n :=
    Nat.mul_le_mul_right T.n (Nat.mul_le_mul_right i (by omega))
  have hclogA : Nat.clog 2 evA.length ≤ 3 * Nat.clog 2 (2 * T.n) :=
    clog_mul_le_three_clog hn2 hin (hevA_len.trans h26)
  have hclogB : Nat.clog 2 evB.length ≤ 3 * Nat.clog 2 (2 * T.n) :=
    clog_mul_le_three_clog hn2 hin (hevB_len.trans h26)
  have hlogA : Nat.log 2 evA.length ≤ 3 * Nat.clog 2 (2 * T.n) := (Nat.log_le_clog 2 _).trans hclogA
  have hlogB : Nat.log 2 evB.length ≤ 3 * Nat.clog 2 (2 * T.n) := (Nat.log_le_clog 2 _).trans hclogB
  have hlogN : Nat.log 2 T.n ≤ Nat.clog 2 (2 * T.n) :=
    (Nat.log_le_clog 2 _).trans (Nat.clog_mono_right 2 (by omega))
  set C := Nat.clog 2 (2 * T.n) + 1
  have hC_pos : 1 ≤ C := Nat.succ_pos _
  have h1n : T.n ≤ i * T.n := Nat.le_mul_of_pos_left T.n (by omega)
  have h1C : i * T.n ≤ i * T.n * C := Nat.le_mul_of_pos_right _ hC_pos
  have hA1 : evA.length * Nat.clog 2 evA.length ≤ 6 * (i * T.n * C) := by
    calc evA.length * Nat.clog 2 evA.length ≤ (2 * i * T.n) * (3 * C) :=
          Nat.mul_le_mul hevA_len (by omega)
      _ = 6 * (i * T.n * C) := by ring
  have hA2 : 92 * T.n * (Nat.log 2 evA.length + 1) ≤ 276 * (i * T.n * C) := by
    calc 92 * T.n * (Nat.log 2 evA.length + 1) ≤ (92 * (i * T.n)) * (3 * C) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 92 h1n) (by omega)
      _ = 276 * (i * T.n * C) := by ring
  have hB1 : evB.length * Nat.clog 2 evB.length ≤ 6 * (i * T.n * C) := by
    calc evB.length * Nat.clog 2 evB.length ≤ (2 * i * T.n) * (3 * C) :=
          Nat.mul_le_mul hevB_len (by omega)
      _ = 6 * (i * T.n * C) := by ring
  have hB2 : 92 * T.n * (Nat.log 2 evB.length + 1) ≤ 276 * (i * T.n * C) := by
    calc 92 * T.n * (Nat.log 2 evB.length + 1) ≤ (92 * (i * T.n)) * (3 * C) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 92 h1n) (by omega)
      _ = 276 * (i * T.n * C) := by ring
  have h9t' : (collectPolyRootsM Iprev.lo Iprev.hi polysRay []).time ≤ 4 * (i * T.n * C) := by
    calc (collectPolyRootsM Iprev.lo Iprev.hi polysRay []).time ≤ (2 * (i - 1) + 1) * (2 * T.n) :=
          h9t.trans (Nat.mul_le_mul_left _ hray_len)
      _ ≤ (2 * i) * (2 * T.n) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * (i * T.n) := by ring
      _ ≤ 4 * (i * T.n * C) := Nat.mul_le_mul_left 4 h1C
  have h15t' : (collectPolyRootsM loA hiA polysDen []).time ≤ 4 * (i * T.n * C) := by
    calc (collectPolyRootsM loA hiA polysDen []).time ≤ (2 * (i - 1) + 1) * (2 * T.n) :=
          h15t.trans (Nat.mul_le_mul_left _ hden_len)
      _ ≤ (2 * i) * (2 * T.n) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * (i * T.n) := by ring
      _ ≤ 4 * (i * T.n * C) := Nat.mul_le_mul_left 4 h1C
  have h11t' : (T.scanRightBlockersM qL).time ≤ 6 * (i * T.n * C) := by
    calc (T.scanRightBlockersM qL).time ≤ T.n * (Nat.log 2 T.n + 5) := h11t
      _ ≤ (i * T.n) * (6 * C) := Nat.mul_le_mul h1n (by omega)
      _ = 6 * (i * T.n * C) := by ring
  have h12t' : (T.scanLeftBlockersM qR).time ≤ 6 * (i * T.n * C) := by
    calc (T.scanLeftBlockersM qR).time ≤ T.n * (Nat.log 2 T.n + 5) := h12t
      _ ≤ (i * T.n) * (6 * C) := Nat.mul_le_mul h1n (by omega)
      _ = 6 * (i * T.n * C) := by ring
  have h10t' : (T.searchSortedEventsM k Iprev.lo Iprev.hi evA).time ≤ 290 * (i * T.n * C) := by
    have h2e : 2 * evA.length + 1 ≤ 8 * (i * T.n * C) := by
      have : 2 * i * T.n = 2 * (i * T.n) := by ring
      omega
    linarith [h10t, hA1, hA2, h2e]
  have h16t' : (T.searchSortedEventsM k loA hiA evB).time ≤ 290 * (i * T.n * C) := by
    have h2e : 2 * evB.length + 1 ≤ 8 * (i * T.n * C) := by
      have : 2 * i * T.n = 2 * (i * T.n) := by ring
      omega
    linarith [h16t, hB1, hB2, h2e]
  have h17t' : (T.buildStageFamiliesAuxM hi Iprev.fnF Iprev.fnG ⟪T.computeSptLeftM⟫
      ⟪T.computeSptRightM⟫ peaksL peaksR v2L v2R (intervalMid loB hiB) 0 [] []).time ≤
      i * T.n * C := by omega
  have h1nC : T.n ≤ i * T.n * C := h1n.trans h1C
  have h700 : 700 * i * T.n * C = 700 * (i * T.n * C) := by ring
  rw [h700]
  have hsum : (T.computeSptLeftM).time + (T.computeSptRightM).time + (T.computeRightRayHitsM).time +
      (T.computeLeftRayHitsM).time +
      (T.scanLeftPeaksAuxM (Iprev.fnF.eval hs0) hs0 0 none #[]).time +
      (T.scanRightPeaksAuxM (Iprev.fnG.eval hs0) hs0 T.n le_rfl none #[]).time +
      (T.buildRayCrossPolysM Iprev.fnF peaksL true ⟪T.computeRightRayHitsM⟫ []).time +
      (T.buildRayCrossPolysM Iprev.fnG peaksR false ⟪T.computeLeftRayHitsM⟫ polysRayR).time +
      (collectPolyRootsM Iprev.lo Iprev.hi polysRay []).time +
      (T.searchSortedEventsM k Iprev.lo Iprev.hi evA).time +
      (T.scanRightBlockersM qL).time + (T.scanLeftBlockersM qR).time +
      (T.buildDenSignPolysM hi Iprev.fnF peaksL v2L true 0 []).time +
      (T.buildDenSignPolysM hi Iprev.fnG peaksR v2R false 0 polysDenL).time +
      (collectPolyRootsM loA hiA polysDen []).time +
      (T.searchSortedEventsM k loA hiA evB).time +
      (T.buildStageFamiliesAuxM hi Iprev.fnF Iprev.fnG ⟪T.computeSptLeftM⟫ ⟪T.computeSptRightM⟫
        peaksL peaksR v2L v2R (intervalMid loB hiB) 0 [] []).time + 0 ≤
      700 * (i * T.n * C) := by
    have h7' : (T.buildRayCrossPolysM Iprev.fnF peaksL true ⟪T.computeRightRayHitsM⟫ []).time ≤
        T.n := h7t.le.trans h3l
    have h8' : (T.buildRayCrossPolysM Iprev.fnG peaksR false ⟪T.computeLeftRayHitsM⟫
        polysRayR).time ≤ T.n := h8t.le.trans h4l
    have h13' : (T.buildDenSignPolysM hi Iprev.fnF peaksL v2L true 0 []).time ≤ T.n := by omega
    have h14' : (T.buildDenSignPolysM hi Iprev.fnG peaksR v2R false 0 polysDenL).time ≤ T.n := by
      omega
    linarith [h1, h2, h3t, h4t, h5t, h6t, h7', h8', h9t', h10t', h11t', h12t', h13', h14',
      h15t', h16t', h17t', h1nC]
  simpa only [← add_assoc] using hsum

/-- Exact correctness of `computeStageFamiliesM`: for `2 ≤ i`, `2 * (i - 1) < k`, and
`Iprev` satisfying `T.ValidMultiInterval k (i - 1) Iprev`, returns `sf : StageFamilies i` with:
- `Iprev.lo ≤ sf.lo < T.optAltitude k ≤ sf.hi ≤ Iprev.hi`,
- `sf.famF ≠ []`, `sf.famG ≠ []`, lengths `≤ T.n`, distinct edge indices, positive denominators
  on `(sf.lo, sf.hi)`,
- for every `h ∈ (sf.lo, sf.hi)`, `T.fFuncI i h` is the exact minimum of `sf.famF` at `h`, and
  `T.gFuncI i h` is the exact maximum of `sf.famG` at `h`. -/
theorem computeStageFamiliesM_spec {k i : ℕ} (hi : 2 ≤ i) (hik : 2 * (i - 1) < k)
    {Iprev : MultiInterval (i - 1)} (hval : T.ValidMultiInterval k (i - 1) Iprev) :
    let sf := ⟪T.computeStageFamiliesM k i hi Iprev⟫
    Iprev.lo ≤ sf.lo ∧ (sf.lo : WithTop ℝ) < sf.hi ∧ sf.hi ≤ Iprev.hi ∧
    sf.lo < T.optAltitude k ∧ (T.optAltitude k : WithTop ℝ) ≤ sf.hi ∧
    sf.famF ≠ [] ∧ sf.famG ≠ [] ∧
    sf.famF.length ≤ T.n ∧ sf.famG.length ≤ T.n ∧
    (sf.famF.map Prod.fst).Nodup ∧ (sf.famG.map Prod.fst).Nodup ∧
    (∀ q ∈ sf.famF, q.2.PosOn sf.lo sf.hi) ∧ (∀ q ∈ sf.famG, q.2.PosOn sf.lo sf.hi) ∧
    (∀ h : ℝ, sf.lo < h → (h : WithTop ℝ) < sf.hi →
      (∀ q ∈ sf.famF, T.fFuncI i h ≤ (q.2.eval h : WithTop ℝ)) ∧
      (∃ q ∈ sf.famF, T.fFuncI i h = (q.2.eval h : WithTop ℝ)) ∧
      (∀ q ∈ sf.famG, (q.2.eval h : WithBot ℝ) ≤ T.gFuncI i h) ∧
      (∃ q ∈ sf.famG, T.gFuncI i h = (q.2.eval h : WithBot ℝ))) := by
  have hk1 : 1 ≤ k := by omega
  have hi1 : 1 ≤ i - 1 := by omega
  obtain ⟨hmax_p, hlohi_p, hlo_star_p, hstar_hi_p, hposF_p, hposG_p, hFG_p, hno_cross_p,
    hconst_p⟩ :=
    (T.validMultiInterval_iff k (i - 1) Iprev).mp hval
  unfold computeStageFamiliesM
  simp only [ret_bind, ret_pure]
  set parL := ⟪T.computeSptLeftM⟫
  set parR := ⟪T.computeSptRightM⟫
  set hitsR := ⟪T.computeRightRayHitsM⟫
  set hitsL := ⟪T.computeLeftRayHitsM⟫
  set hs0 := intervalMid Iprev.lo Iprev.hi
  have ⟨hhs0_a, hhs0_b⟩ := intervalMid_spec hlohi_p
  set peaksL := ⟪T.scanLeftPeaksAuxM (Iprev.fnF.eval hs0) hs0 0 none #[]⟫
  set peaksR := ⟪T.scanRightPeaksAuxM (Iprev.fnG.eval hs0) hs0 T.n le_rfl none #[]⟫
  have ⟨_, hpkL⟩ := T.scanLeftPeaksAuxM_spec (Iprev.fnF.eval hs0) hs0 0 (Nat.zero_le _) none #[]
    rfl (fun _ hw => by omega) (fun _ h => by omega)
  have ⟨_, hpkR⟩ := T.scanRightPeaksAuxM_spec (Iprev.fnG.eval hs0) hs0 T.n le_rfl none #[]
    (by simp) (fun w hw => by have := w.isLt; omega) (fun _ h => by omega)
  set polysRayR := ⟪T.buildRayCrossPolysM Iprev.fnF peaksL true hitsR []⟫
  set polysRay := ⟪T.buildRayCrossPolysM Iprev.fnG peaksR false hitsL polysRayR⟫
  have ⟨_, _, hrayR_d, _, hrayR_m⟩ :=
    T.buildRayCrossPolysM_spec hi Iprev.fnF peaksL true hitsR [] (fun _ h => by simp at h)
  have ⟨_, _, hray_d, hray_sub, hray_m⟩ :=
    T.buildRayCrossPolysM_spec hi Iprev.fnG peaksR false hitsL polysRayR hrayR_d
  set evA := ⟪collectPolyRootsM Iprev.lo Iprev.hi polysRay []⟫
  have ⟨_, _, _, hEvA_mem⟩ := collectPolyRootsM_spec Iprev.lo Iprev.hi (i - 1) polysRay hray_d []
  obtain ⟨hloA_ge, hloA_hiA, hhiA_le, hloA_star, hstar_hiA, hno_evA⟩ :=
    T.searchSortedEventsM_spec hk1 hmax_p hlo_star_p hstar_hi_p evA
  set loA := ⟪T.searchSortedEventsM k Iprev.lo Iprev.hi evA⟫.1
  set hiA := ⟪T.searchSortedEventsM k Iprev.lo Iprev.hi evA⟫.2
  set hsA := intervalMid loA hiA
  have ⟨hhsA_a, hhsA_b⟩ := intervalMid_spec hloA_hiA
  set qL : Fin T.numEdges → ℝ × ℝ := fun e =>
    let xm := ((T.leftVert e).1 + (T.rightVert e).1) / 2
    match peaksL.getD (T.leftIdx e).val none with
    | some v₁ =>
        let p := T.shadowHitPointEval e Iprev.fnF v₁ hsA
        if (T.leftVert e).1 < p.1 ∧ p.1 < (T.rightVert e).1 then p else (xm, T.edgeLine e xm)
    | none => (xm, T.edgeLine e xm)
  set qR : Fin T.numEdges → ℝ × ℝ := fun e =>
    let xm := ((T.leftVert e).1 + (T.rightVert e).1) / 2
    match peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
    | some v₁ =>
        let p := T.shadowHitPointEval e Iprev.fnG v₁ hsA
        if (T.leftVert e).1 < p.1 ∧ p.1 < (T.rightVert e).1 then p else (xm, T.edgeLine e xm)
    | none => (xm, T.edgeLine e xm)
  have hqL_in : ∀ e : Fin T.numEdges, (qL e).1 < (T.rightVert e).1 := fun e => by
    dsimp only [qL]
    have hlr := T.leftVert_x_lt_rightVert_x e
    cases peaksL.getD (T.leftIdx e).val none with
    | none => dsimp; linarith
    | some v₁ =>
      dsimp; split_ifs with h
      · exact h.2
      · linarith
  have hqR_in : ∀ e : Fin T.numEdges, (T.leftVert e).1 < (qR e).1 := fun e => by
    dsimp only [qR]
    have hlr := T.leftVert_x_lt_rightVert_x e
    cases peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
    | none => dsimp; linarith
    | some v₁ =>
      dsimp; split_ifs with h
      · exact h.1
      · linarith
  set v2L := ⟪T.scanRightBlockersM qL⟫
  set v2R := ⟪T.scanLeftBlockersM qR⟫
  have ⟨_, hv2L_spec⟩ := T.scanRightBlockersM_spec qL hqL_in
  have ⟨_, hv2R_spec⟩ := T.scanLeftBlockersM_spec qR hqR_in
  set polysDenL := ⟪T.buildDenSignPolysM hi Iprev.fnF peaksL v2L true 0 []⟫
  set polysDen := ⟪T.buildDenSignPolysM hi Iprev.fnG peaksR v2R false 0 polysDenL⟫
  have ⟨_, _, hdenL_d, _, hdenL_m⟩ :=
    T.buildDenSignPolysM_spec hi Iprev.fnF peaksL v2L true 0 [] (fun _ h => by simp at h)
  have ⟨_, _, hden_d, hden_sub, hden_m⟩ :=
    T.buildDenSignPolysM_spec hi Iprev.fnG peaksR v2R false 0 polysDenL hdenL_d
  set evB := ⟪collectPolyRootsM loA hiA polysDen []⟫
  have ⟨_, _, _, hEvB_mem⟩ := collectPolyRootsM_spec loA hiA (i - 1) polysDen hden_d []
  obtain ⟨hloB_ge, hloB_hiB, hhiB_le, hloB_star, hstar_hiB, hno_evB⟩ :=
    T.searchSortedEventsM_spec hk1 (hmax_p.trans hloA_ge) hloA_star hstar_hiA evB
  set loB := ⟪T.searchSortedEventsM k loA hiA evB⟫.1
  set hiB := ⟪T.searchSortedEventsM k loA hiA evB⟫.2
  set hsB := intervalMid loB hiB
  have ⟨hhsB_a, hhsB_b⟩ := intervalMid_spec hloB_hiB
  have hlo_loB : Iprev.lo ≤ loB := hloA_ge.trans hloB_ge
  have hhiB_hi : hiB ≤ Iprev.hi := hhiB_le.trans hhiA_le
  have hposF_p' := (RatFuncDeg.posOn_iff Iprev.fnF Iprev.lo Iprev.hi).mp hposF_p
  have hposG_p' := (RatFuncDeg.posOn_iff Iprev.fnG Iprev.lo Iprev.hi).mp hposG_p
  have hparL_ok : ∀ v : Fin T.n, (hv : 0 < v.val) → parL v = T.sptLeftParent v hv :=
    fun v hv => T.computeSptLeftM_correct v hv
  have hparR_ok : ∀ v : Fin T.n, (hv : v.val + 1 < T.n) → parR v = T.sptRightParent v hv :=
    fun v hv => T.computeSptRightM_correct v hv
  -- Shadow-cutpoint bridges and constant blocker vertices on `(loA, hiA)`.
  have hleft_shadow := T.phase1_left_shadow hi hmax_p hposF_p hFG_p hno_cross_p hconst_p
    hhs0_a hhs0_b hpkL hloA_ge hhiA_le hlo_loB hhiB_hi hhsB_a hhsB_b
  have hright_shadow := T.phase1_right_shadow hi hmax_p hposG_p hFG_p hno_cross_p hconst_p
    hhs0_a hhs0_b hpkR hloA_ge hhiA_le hlo_loB hhiB_hi hhsB_a hhsB_b
  have hv2L_const := T.phase1_blocker_left hi1 hmax_p hFG_p hconst_p hloA_ge hhiA_le
    hlo_loB hhiB_hi hhsA_a hhsA_b hhsB_a hhsB_b
    (fun e qx v₁ hm hpk => hrayR_m e qx v₁ hm hpk) hray_sub hEvA_mem hno_evA qL (fun _ => rfl)
    hv2L_spec hleft_shadow
  set d0 : Fin T.n := ⟨0, by have := T.hn; omega⟩
  have hv2R_const := T.phase1_blocker_right hi1 hmax_p hFG_p hconst_p hloA_ge hhiA_le
    hlo_loB hhiB_hi hhsA_a hhsA_b hhsB_a hhsB_b
    (fun e qx v₁ hm hpk => hray_m e qx v₁ hm hpk) hEvA_mem hno_evA qR (fun _ => rfl)
    hv2R_spec hright_shadow
  -- Analyze `buildStageFamiliesAuxM` for all edges `e : Fin T.numEdges`.
  have hloop : ∀ (k0 : ℕ) (hk0_le : k0 ≤ T.numEdges) (accF accG : List (ℕ × RatFuncDeg i (i - 1))),
      (∀ q ∈ accF, q.1 < k0) → (∀ q ∈ accG, q.1 < k0) →
      (accF.map Prod.fst).Nodup → (accG.map Prod.fst).Nodup →
      accF.length ≤ k0 → accG.length ≤ k0 →
      (∀ q ∈ accF, q.2.PosOn loB hiB ∧
        ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB → T.fFuncI i h ≤ (q.2.eval h : WithTop ℝ)) →
      (∀ q ∈ accG, q.2.PosOn loB hiB ∧
        ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB → (q.2.eval h : WithBot ℝ) ≤ T.gFuncI i h) →
      (∀ e : Fin T.numEdges, e.val < k0 → ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB →
        (match T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
         | none => True
         | some (pR, pL) =>
           (T.fSubEdge pR pL h = ⊤ ∨ ∃ q ∈ accF, T.fSubEdge pR pL h = (q.2.eval h : WithTop ℝ)) ∧
           (T.gSubEdge pR pL h = ⊥ ∨ ∃ q ∈ accG, T.gSubEdge pR pL h = (q.2.eval h : WithBot ℝ)))) →
      let res := ⟪T.buildStageFamiliesAuxM hi Iprev.fnF Iprev.fnG parL parR peaksL peaksR v2L v2R
        hsB k0 accF accG⟫
      res.1.length ≤ T.numEdges ∧ res.2.length ≤ T.numEdges ∧
      (res.1.map Prod.fst).Nodup ∧ (res.2.map Prod.fst).Nodup ∧
      (∀ q ∈ res.1, q.2.PosOn loB hiB ∧
        ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB → T.fFuncI i h ≤ (q.2.eval h : WithTop ℝ)) ∧
      (∀ q ∈ res.2, q.2.PosOn loB hiB ∧
        ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB → (q.2.eval h : WithBot ℝ) ≤ T.gFuncI i h) ∧
      (∀ e : Fin T.numEdges, ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB →
        match T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
        | none => True
        | some (pR, pL) =>
          (T.fSubEdge pR pL h = ⊤ ∨ ∃ q ∈ res.1, T.fSubEdge pR pL h = (q.2.eval h : WithTop ℝ)) ∧
          (T.gSubEdge pR pL h = ⊥ ∨
            ∃ q ∈ res.2, T.gSubEdge pR pL h = (q.2.eval h : WithBot ℝ))) := by
    intro k0
    induction hrem : T.numEdges - k0 generalizing k0 with
    | zero =>
      intro hk0_le accF accG _ _ hndF hndG hlF hlG hFok hGok hcov
      rw [buildStageFamiliesAuxM]
      simp only [show ¬ k0 < T.numEdges by omega, ↓reduceDIte, ret_pure]
      have hk0_eq : k0 = T.numEdges := by omega
      exact ⟨by omega, by omega, hndF, hndG, hFok, hGok,
        fun e => hcov e (by have := e.isLt; omega)⟩
    | succ r ih =>
      intro hk0_le accF accG hltF hltG hndF hndG hlF hlG hFok hGok hcov
      have hk : k0 < T.numEdges := by omega
      rw [buildStageFamiliesAuxM]; simp only [hk, ↓reduceDIte, ret_bind]
      set e : Fin T.numEdges := ⟨k0, hk⟩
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
      set accF' :=
        if uncovered then
          if visFR then
            match peaksL.getD (T.leftIdx e).val none with
            | some v₁ =>
                let r := T.nextGuardRatFunc hi e Iprev.fnF v₁ (v2L.getD k0 T.lastIdx)
                if 0 < r.den.eval hsB then (k0, r) :: accF else accF
            | none => accF
          else
            match T.fEdgeLine parR e with
            | some l => (k0, liftAffineRat (by omega) l) :: accF
            | none => accF
        else accF
      set accG' :=
        if uncovered then
          if visGL then
            match peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
            | some v₁ =>
                let r := T.nextGuardRatFunc hi e Iprev.fnG v₁ (v2R.getD k0 d0)
                if 0 < r.den.eval hsB then (k0, r) :: accG else accG
            | none => accG
          else
            match T.gEdgeLine parL e with
            | some l => (k0, liftAffineRat (by omega) l) :: accG
            | none => accG
        else accG
      have hhB : T.maxY ≤ hsB := (hmax_p.trans hlo_loB).trans hhsB_a.le
      have ⟨hfB, hgB, hltB⟩ := hFG_p hsB (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
      have hunc_iff : uncovered ↔ e ∉ T.fullVisSet (i - 1) hsB :=
        T.phase1_uncovered_iff hi1 hmax_p hposF_p hposG_p hno_cross_p hconst_p hparL_ok hparR_ok
          hhs0_a hhs0_b hpkL hpkR hlo_loB hhiB_hi hhsB_a hhsB_b hhB hfB hgB hltB e
      have haccF_cases : accF' = accF ∨ ∃ r, accF' = (k0, r) :: accF := by
        dsimp only [accF']
        by_cases h1 : uncovered
        · simp only [h1, ↓reduceIte]
          by_cases h2 : visFR
          · simp only [h2, ↓reduceIte]
            cases peaksL.getD (T.leftIdx e).val none with
            | none => exact Or.inl rfl
            | some v₁ =>
              dsimp only; split_ifs
              · exact Or.inr ⟨_, rfl⟩
              · exact Or.inl rfl
          · simp only [h2, ↓reduceIte]
            cases T.fEdgeLine parR e with
            | none => exact Or.inl rfl
            | some l => exact Or.inr ⟨_, rfl⟩
        · simp only [h1, ↓reduceIte]; exact Or.inl trivial
      have haccG_cases : accG' = accG ∨ ∃ r, accG' = (k0, r) :: accG := by
        dsimp only [accG']
        by_cases h1 : uncovered
        · simp only [h1, ↓reduceIte]
          by_cases h2 : visGL
          · simp only [h2, ↓reduceIte]
            cases peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
            | none => exact Or.inl rfl
            | some v₁ =>
              dsimp only; split_ifs
              · exact Or.inr ⟨_, rfl⟩
              · exact Or.inl rfl
          · simp only [h2, ↓reduceIte]
            cases T.gEdgeLine parL e with
            | none => exact Or.inl rfl
            | some l => exact Or.inr ⟨_, rfl⟩
        · simp only [h1, ↓reduceIte]; exact Or.inl trivial
      have hsubF : ∀ q ∈ accF, q ∈ accF' := fun q hq => by
        rcases haccF_cases with heq | ⟨_, heq⟩
        · exact heq ▸ hq
        · exact heq ▸ List.mem_cons_of_mem _ hq
      have hsubG : ∀ q ∈ accG, q ∈ accG' := fun q hq => by
        rcases haccG_cases with heq | ⟨_, heq⟩
        · exact heq ▸ hq
        · exact heq ▸ List.mem_cons_of_mem _ hq
      have hlenF' : accF'.length ≤ k0 + 1 := by
        rcases haccF_cases with heq | ⟨_, heq⟩
        · rw [heq]; exact hlF.trans (Nat.le_succ _)
        · rw [heq]; exact Nat.succ_le_succ hlF
      have hlenG' : accG'.length ≤ k0 + 1 := by
        rcases haccG_cases with heq | ⟨_, heq⟩
        · rw [heq]; exact hlG.trans (Nat.le_succ _)
        · rw [heq]; exact Nat.succ_le_succ hlG
      have hltF' : ∀ q ∈ accF', q.1 < k0 + 1 := fun q hq => by
        rcases haccF_cases with heq | ⟨_, heq⟩
        · rw [heq] at hq; exact (hltF q hq).trans (Nat.lt_succ_self _)
        · rw [heq] at hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact Nat.lt_succ_self _
          · exact (hltF q hq').trans (Nat.lt_succ_self _)
      have hltG' : ∀ q ∈ accG', q.1 < k0 + 1 := fun q hq => by
        rcases haccG_cases with heq | ⟨_, heq⟩
        · rw [heq] at hq; exact (hltG q hq).trans (Nat.lt_succ_self _)
        · rw [heq] at hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact Nat.lt_succ_self _
          · exact (hltG q hq').trans (Nat.lt_succ_self _)
      have hndF' : (accF'.map Prod.fst).Nodup := by
        rcases haccF_cases with heq | ⟨_, heq⟩
        · rw [heq]; exact hndF
        · rw [heq, List.map_cons, List.nodup_cons]
          exact ⟨fun hm => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm; exact (hltF q hq).ne rfl, hndF⟩
      have hndG' : (accG'.map Prod.fst).Nodup := by
        rcases haccG_cases with heq | ⟨_, heq⟩
        · rw [heq]; exact hndG
        · rw [heq, List.map_cons, List.nodup_cons]
          exact ⟨fun hm => by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm; exact (hltG q hq).ne rfl, hndG⟩
      have hedge_ok : ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB →
          (∀ q ∈ accF', q.2.PosOn loB hiB ∧ T.fFuncI i h ≤ (q.2.eval h : WithTop ℝ)) ∧
          (∀ q ∈ accG', q.2.PosOn loB hiB ∧ (q.2.eval h : WithBot ℝ) ≤ T.gFuncI i h) ∧
          (match T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
           | none => True
           | some (pR, pL) =>
             (T.fSubEdge pR pL h = ⊤ ∨ ∃ q ∈ accF', T.fSubEdge pR pL h = (q.2.eval h : WithTop ℝ)) ∧
             (T.gSubEdge pR pL h = ⊥ ∨
               ∃ q ∈ accG', T.gSubEdge pR pL h = (q.2.eval h : WithBot ℝ))) := by
        by_cases hunc : uncovered
        · have hnotU : e ∉ T.fullVisSet (i - 1) hsB := hunc_iff.mp hunc
          have hF_case := T.phase1_step_F hi hmax_p hposF_p hFG_p hconst_p hparL_ok hparR_ok
            hloA_ge hhiA_le hloB_ge hhiB_le hhsB_a hhsB_b
            (fun e' v₁ hget => hden_sub _ (hdenL_m e' (Nat.zero_le _) v₁ hget))
            (fun P hP hne x hx x1 x2 => hno_evB x (hEvB_mem P hP hne x hx x1 x2))
            hleft_shadow hv2L_const hnotU hunc.1.1 hFok
          have hG_case := T.phase1_step_G hi hmax_p hposG_p hFG_p hconst_p hparL_ok hparR_ok
            hloA_ge hhiA_le hloB_ge hhiB_le hhsB_a hhsB_b
            (fun e' v₁ hget => hden_m e' (Nat.zero_le _) v₁ hget)
            (fun P hP hne x hx x1 x2 => hno_evB x (hEvB_mem P hP hne x hx x1 x2))
            hright_shadow hv2R_const hnotU hunc.1.2 hGok
          have haccF_un : accF' = if visFR then
              match peaksL.getD (T.leftIdx e).val none with
              | some v₁ =>
                  let r := T.nextGuardRatFunc hi e Iprev.fnF v₁ (v2L.getD k0 T.lastIdx)
                  if 0 < r.den.eval hsB then (k0, r) :: accF else accF
              | none => accF
            else match T.fEdgeLine parR e with
              | some l => (k0, liftAffineRat (by omega) l) :: accF
              | none => accF := by dsimp only [accF']; simp only [hunc, ↓reduceIte]
          have haccG_un : accG' = if visGL then
              match peaksR.getD (T.n - 1 - (T.rightIdx e).val) none with
              | some v₁ =>
                  let r := T.nextGuardRatFunc hi e Iprev.fnG v₁ (v2R.getD k0 d0)
                  if 0 < r.den.eval hsB then (k0, r) :: accG else accG
              | none => accG
            else match T.gEdgeLine parL e with
              | some l => (k0, liftAffineRat (by omega) l) :: accG
              | none => accG := by dsimp only [accG']; simp only [hunc, ↓reduceIte]
          rw [haccF_un, haccG_un]
          intro h h1 h2
          refine ⟨fun q hq => ⟨(hF_case.1 q hq).1, (hF_case.1 q hq).2 h h1 h2⟩,
            fun q hq => ⟨(hG_case.1 q hq).1, (hG_case.1 q hq).2 h h1 h2⟩, ?_⟩
          cases huc : T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
          | none => trivial
          | some pr => exact ⟨hF_case.2 h h1 h2 pr.1 pr.2 huc, hG_case.2 h h1 h2 pr.1 pr.2 huc⟩
        · have hinU : e ∈ T.fullVisSet (i - 1) hsB := by
            by_contra hn; exact hunc (hunc_iff.mpr hn)
          have haccF_eq : accF' = accF := by dsimp only [accF']; simp only [hunc, ↓reduceIte]
          have haccG_eq : accG' = accG := by dsimp only [accG']; simp only [hunc, ↓reduceIte]
          intro h h1 h2
          have ⟨hfh, hgh, hlth⟩ := hFG_p h (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi)
          have hinUh : e ∈ T.fullVisSet (i - 1) h := by
            rw [← (hconst_p hsB h (hlo_loB.trans_lt hhsB_a) (hhsB_b.trans_le hhiB_hi)
              (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi)).2.2.1]; exact hinU
          have hnone := (T.mem_fullVisSet_iff_uncoveredSubSeg_none hi1
            ((hmax_p.trans hlo_loB).trans h1.le) hfh hgh hlth e).mp hinUh
          rw [haccF_eq, haccG_eq, hnone]
          exact ⟨fun q hq => ⟨(hFok q hq).1, (hFok q hq).2 h h1 h2⟩,
            fun q hq => ⟨(hGok q hq).1, (hGok q hq).2 h h1 h2⟩, trivial⟩
      apply ih (k0 + 1) (by omega) (by omega) accF' accG' hltF' hltG' hndF' hndG' hlenF' hlenG'
        (fun q hq => ⟨(hedge_ok hsB hhsB_a hhsB_b).1 q hq |>.1,
          fun h h1 h2 => (hedge_ok h h1 h2).1 q hq |>.2⟩)
        (fun q hq => ⟨(hedge_ok hsB hhsB_a hhsB_b).2.1 q hq |>.1,
          fun h h1 h2 => (hedge_ok h h1 h2).2.1 q hq |>.2⟩)
      intro e' he' h h1 h2
      rcases (Nat.lt_succ_iff.mp he').eq_or_lt with heq | hlt
      · have hee : e' = e := Fin.ext heq; rw [hee]; exact (hedge_ok h h1 h2).2.2
      · have hprev := hcov e' hlt h h1 h2
        cases huc : T.uncoveredSubSeg e' (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
        | none => trivial
        | some pr =>
          rw [huc] at hprev
          exact ⟨hprev.1.imp_right (fun ⟨q, hq, heq⟩ => ⟨q, hsubF q hq, heq⟩),
            hprev.2.imp_right (fun ⟨q, hq, heq⟩ => ⟨q, hsubG q hq, heq⟩)⟩
  obtain ⟨hlF, hlG, hndF, hndG, hFok, hGok, hcov⟩ := hloop 0 (Nat.zero_le _) [] []
    (fun _ h => by simp at h) (fun _ h => by simp at h) List.nodup_nil List.nodup_nil
    (Nat.zero_le _) (Nat.zero_le _) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ h => by omega)
  set famF := ⟪T.buildStageFamiliesAuxM hi Iprev.fnF Iprev.fnG parL parR peaksL peaksR v2L v2R
    hsB 0 [] []⟫.1
  set famG := ⟪T.buildStageFamiliesAuxM hi Iprev.fnF Iprev.fnG parL parR peaksL peaksR v2L v2R
    hsB 0 [] []⟫.2
  -- Show `T.fFuncI i h` is attained by `famF` (and cannot be `⊤` on `(loB, hiB)`!) and `T.gFuncI i
  -- h` by `famG`.
  have hnot_top : ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB → T.fFuncI i h ≠ ⊤ := by
    intro h h1 h2 htop
    set hw := (loB + T.optAltitude k) / 2
    have hwa : loB < hw := by dsimp [hw]; linarith
    have hwb_opt : hw < T.optAltitude k := by dsimp [hw]; linarith
    have hwb : (hw : WithTop ℝ) < hiB := (WithTop.coe_lt_coe.mpr hwb_opt).trans_le hstar_hiB
    have hhw : T.maxY ≤ hw := (hmax_p.trans hlo_loB).trans hwa.le
    --Wait: `fFuncI i h = ⊤` means every `e ∉ U_{i-1}` has `fSubEdge = ⊤`, which means `famF = []`!
    -- Therefore `T.fFuncI i hw = ⊤` TOO!
    have hfamF_nil : famF = [] := by
      cases hF : famF with
      | nil => rfl
      | cons q _ =>
        have hle := (hFok q (hF ▸ List.mem_cons_self)).2 h h1 h2
        rw [htop] at hle; simp at hle
    have htop_w : T.fFuncI i hw = ⊤ := by
      have ⟨hfw, hgw, hltw⟩ := hFG_p hw (hlo_loB.trans_lt hwa) (hwb.trans_le hhiB_hi)
      have hrec := (T.greedyStage_succ_eq hi1 hfw hgw hltw).1
      rw [show i - 1 + 1 = i by omega] at hrec; rw [hrec, Finset.inf_eq_top_iff]
      intro e _
      have hc := hcov e hw hwa hwb
      cases huc : T.uncoveredSubSeg e (Iprev.fnF.eval hw) (Iprev.fnG.eval hw) hw with
      | none => rfl
      | some pr =>
        rw [huc] at hc
        rcases hc.1 with ht | ⟨q, hq, _⟩
        · exact ht
        · rw [hfamF_nil] at hq; cases hq
    -- Now `T.fFuncI i hw = ⊤` gives a `(2 * (i - 1) + 1) ≤ k`-guard cover at `hw < optAltitude k`!
    have hfeas : T.ATCFeasible (2 * (i - 1) + 1) hw := by
      rw [T.atcFeasible_odd_iff_gFuncI_le_fFuncI hi1 hhw, show i - 1 + 1 = i by omega]
      right; refine ⟨(T.lastVert).1, ?_, by rw [htop_w]; exact le_top⟩
      have ⟨hsub, _, _, hg_sh, _, _⟩ := T.greedyStageAux_invariant hhw (i - 1)
      rw [T.gFuncI_eq]
      cases hg : (T.greedyStageAux (i - 1) hw).2.1 with
      | bot => exact bot_le
      | coe gx =>
        rw [WithBot.coe_le_coe]
        by_contra hgt
        obtain ⟨p, hp, hgp⟩ :=
          hg_sh (T.lastVert).1 (by rw [hg]; exact WithBot.coe_lt_coe.mpr (not_le.mp hgt))
        have h1' := T.gPoint_le (p := p) hhw
        have h2' : p.1 ≤ (T.lastVert).1 :=
          T.xMax_eq ▸ ((T.mem_graph_iff p).mp (hsub hp)).2.1
        exact hgp.not_ge (h1'.trans (WithBot.coe_le_coe.mpr h2'))
    exact hwb_opt.not_ge ((T.atcFeasible_iff_optAltitude_le hk1 hw).mp
      (T.atcFeasible_mono_k hfeas (by omega)))
  have hnot_bot : ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB → T.gFuncI i h ≠ ⊥ := by
    intro h h1 h2 hbot
    set hw := (loB + T.optAltitude k) / 2
    have hwa : loB < hw := by dsimp [hw]; linarith
    have hwb_opt : hw < T.optAltitude k := by dsimp [hw]; linarith
    have hwb : (hw : WithTop ℝ) < hiB := (WithTop.coe_lt_coe.mpr hwb_opt).trans_le hstar_hiB
    have hhw : T.maxY ≤ hw := (hmax_p.trans hlo_loB).trans hwa.le
    have hfamG_nil : famG = [] := by
      cases hG : famG with
      | nil => rfl
      | cons q _ =>
        have hle := (hGok q (hG ▸ List.mem_cons_self)).2 h h1 h2
        rw [hbot] at hle; simp at hle
    have hbot_w : T.gFuncI i hw = ⊥ := by
      have ⟨hfw, hgw, hltw⟩ := hFG_p hw (hlo_loB.trans_lt hwa) (hwb.trans_le hhiB_hi)
      have hrec := (T.greedyStage_succ_eq hi1 hfw hgw hltw).2.1
      rw [show i - 1 + 1 = i by omega] at hrec; rw [hrec, Finset.sup_eq_bot_iff]
      intro e _
      have hc := hcov e hw hwa hwb
      cases huc : T.uncoveredSubSeg e (Iprev.fnF.eval hw) (Iprev.fnG.eval hw) hw with
      | none => rfl
      | some pr =>
        rw [huc] at hc
        rcases hc.2 with hb | ⟨q, hq, _⟩
        · exact hb
        · rw [hfamG_nil] at hq; cases hq
    have hfeas : T.ATCFeasible (2 * (i - 1) + 1) hw := by
      rw [T.atcFeasible_odd_iff_gFuncI_le_fFuncI hi1 hhw, show i - 1 + 1 = i by omega]
      right; refine ⟨(T.firstVert).1, by rw [hbot_w]; exact bot_le, ?_⟩
      have ⟨hsub, _, hf_sh, _, _, _⟩ := T.greedyStageAux_invariant hhw (i - 1)
      rw [T.fFuncI_eq]
      cases hf : (T.greedyStageAux (i - 1) hw).1 with
      | top => exact le_top
      | coe fx =>
        rw [WithTop.coe_le_coe]
        by_contra hlt
        obtain ⟨p, hp, hfp⟩ :=
          hf_sh (T.firstVert).1 (by rw [hf]; exact WithTop.coe_lt_coe.mpr (not_le.mp hlt))
        have h1' := T.le_fPoint (p := p) hhw
        have h2' : (T.firstVert).1 ≤ p.1 :=
          T.xMin_eq ▸ ((T.mem_graph_iff p).mp (hsub hp)).1
        exact hfp.not_ge ((WithTop.coe_le_coe.mpr h2').trans h1')
    exact hwb_opt.not_ge ((T.atcFeasible_iff_optAltitude_le hk1 hw).mp
      (T.atcFeasible_mono_k hfeas (by omega)))
  have hattF : ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB →
      ∃ q ∈ famF, T.fFuncI i h = (q.2.eval h : WithTop ℝ) := by
    intro h h1 h2
    have ⟨hfh, hgh, hlth⟩ := hFG_p h (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi)
    have hrec := (T.greedyStage_succ_eq hi1 hfh hgh hlth).1
    rw [show i - 1 + 1 = i by omega] at hrec
    have hne : Finset.univ.Nonempty (α := Fin T.numEdges) :=
      ⟨⟨0, by change 0 < T.n - 1; have := T.hn; omega⟩, Finset.mem_univ _⟩
    obtain ⟨e, _, he_eq0⟩ := Finset.exists_mem_eq_inf Finset.univ hne (fun e : Fin T.numEdges =>
      match T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
      | none => ⊤ | some (pR, pL) => T.fSubEdge pR pL h)
    have he_eq : T.fFuncI i h =
        match T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
        | none => ⊤ | some (pR, pL) => T.fSubEdge pR pL h := by
      rw [hrec]; convert he_eq0; rfl
    have hc := hcov e h h1 h2
    cases huc : T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
    | none => rw [huc] at he_eq; exact (hnot_top h h1 h2 he_eq).elim
    | some pr =>
      rw [huc] at he_eq hc
      rcases hc.1 with ht | ⟨q, hq, hqe⟩
      · exact (hnot_top h h1 h2 (he_eq.trans ht)).elim
      · exact ⟨q, hq, he_eq.trans hqe⟩
  have hattG : ∀ h : ℝ, loB < h → (h : WithTop ℝ) < hiB →
      ∃ q ∈ famG, T.gFuncI i h = (q.2.eval h : WithBot ℝ) := by
    intro h h1 h2
    have ⟨hfh, hgh, hlth⟩ := hFG_p h (hlo_loB.trans_lt h1) (h2.trans_le hhiB_hi)
    have hrec := (T.greedyStage_succ_eq hi1 hfh hgh hlth).2.1
    rw [show i - 1 + 1 = i by omega] at hrec
    have hne : Finset.univ.Nonempty (α := Fin T.numEdges) :=
      ⟨⟨0, by change 0 < T.n - 1; have := T.hn; omega⟩, Finset.mem_univ _⟩
    obtain ⟨e, _, he_eq0⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun e : Fin T.numEdges =>
      match T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
      | none => ⊥ | some (pR, pL) => T.gSubEdge pR pL h)
    have he_eq : T.gFuncI i h =
        match T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
        | none => ⊥ | some (pR, pL) => T.gSubEdge pR pL h := by
      rw [hrec]; convert he_eq0; rfl
    have hc := hcov e h h1 h2
    cases huc : T.uncoveredSubSeg e (Iprev.fnF.eval h) (Iprev.fnG.eval h) h with
    | none => rw [huc] at he_eq; exact (hnot_bot h h1 h2 he_eq).elim
    | some pr =>
      rw [huc] at he_eq hc
      rcases hc.2 with hb | ⟨q, hq, hqe⟩
      · exact (hnot_bot h h1 h2 (he_eq.trans hb)).elim
      · exact ⟨q, hq, he_eq.trans hqe⟩
  have hfamF_ne : famF ≠ [] := by
    obtain ⟨q, hq, _⟩ := hattF hsB hhsB_a hhsB_b; exact List.ne_nil_of_mem hq
  have hfamG_ne : famG ≠ [] := by
    obtain ⟨q, hq, _⟩ := hattG hsB hhsB_a hhsB_b; exact List.ne_nil_of_mem hq
  have hnum : T.numEdges ≤ T.n := by change T.n - 1 ≤ T.n; omega
  exact ⟨hlo_loB, hloB_hiB, hhiB_hi, hloB_star, hstar_hiB, hfamF_ne, hfamG_ne,
    hlF.trans hnum, hlG.trans hnum, hndF, hndG,
    fun q hq => (hFok q hq).1, fun q hq => (hGok q hq).1,
    fun h h1 h2 => ⟨fun q hq => (hFok q hq).2 h h1 h2, hattF h h1 h2,
      fun q hq => (hGok q hq).2 h h1 h2, hattG h h1 h2⟩⟩

end Terrain

end Papers.arxiv_2505_02373
